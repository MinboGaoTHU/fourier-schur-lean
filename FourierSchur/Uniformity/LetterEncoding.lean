import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.Interactions.PhaseLogCalls
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.Hecke.InitialState
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.RepresentationTheory.BottomSwap
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.ExteriorPowers.MomentEstimates

-- TM Letter
section

/-! Finite lookup and dispatch on the typed TM2 interface in A.6.
The alphabet and register size are fixed. Every branch is computed by
a finite machine and the selector is tested only against fixed tapes. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.TMLetter
open Computability Model.Generation Library EffectiveLibraryBits EffectiveLibraryLoop
open EffectiveLibraryTime

variable {G : Alphabet} {n : ℕ}
variable {α β ι : Type} [Data α] [Data β]

instance : Data (Letter G n) := ⟨fun a => unary (index a)⟩

theorem code_eq (a : Letter G n) : code a = unary (index a) := rfl

theorem size_eq (a : Letter G n) : size a = index a := unary_length _

theorem size_lt (a : Letter G n) : size a < Nat.card (Letter G n) := by
  rw [size_eq]
  exact index_lt a

def bound (G : Alphabet) : ℕ := ∑ i : Fin 4, Nat.card (Letter G i.val)

theorem size_bound (hn : n ≤ 3) (a : Letter G n) : size a ≤ bound G := by
  apply (size_lt a).le.trans
  exact Finset.single_le_sum (f := fun i : Fin 4 => Nat.card (Letter G i.val))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨n,by omega⟩ : Fin 4))

theorem code_injective (G : Alphabet) (n : ℕ) :
    Function.Injective (code : Letter G n → Tape) := by
  intro a b h
  apply index_injective G n
  rw [← size_eq,← size_eq,size,size,h]

theorem fast_test {ι : Type} [Data ι] [DecidableEq ι]
    (hc : Function.Injective (code : ι → Tape)) (a : ι) :
    Fast (fun x : ι => decide (x = a)) := by
  have h := Writes.then_apply (fast_id (α := ι)) (poly_test (code a))
  have he (x : ι) : code (decide (x = a)) = [Γ'.bit (decide (code x = code a))] := by
    rw [decide_eq_decide.mpr hc.eq_iff]
    rfl
  unfold Fast
  simp only [he]
  exact h

theorem fast_vacuous [IsEmpty α] (f : α → β) : Fast f := by
  have he : (fun x => code (f x)) = (fun x : α => code x) :=
    funext fun x => isEmptyElim x
  unfold Fast
  rw [he]
  exact fast_id

theorem finite_elim [Data ι] [Finite ι] (hc : Function.Injective (code : ι → Tape))
    {s : α → ι} (hs : Fast s) (f : ι → α → β) (hf : ∀ i, Fast (f i)) :
    Fast (fun x => f (s x) x) := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    let _ : IsEmpty α := ⟨fun x => hi.false (s x)⟩
    exact fast_vacuous _
  | inr hi =>
    let d := Classical.choice hi
    have aux (u : Finset ι) :
        Fast (fun x => if s x ∈ u then f (s x) x else f d x) := by
      induction u using Finset.induction_on with
      | empty => simpa using hf d
      | @insert i u _ ih =>
        have he : (fun x => if s x ∈ insert i u then f (s x) x else f d x) =
            (fun x => if decide (s x = i) then f i x else
              if s x ∈ u then f (s x) x else f d x) := by
          funext x
          by_cases h : s x = i <;> simp [h]
        rw [he]
        exact ((fast_test hc i).comp hs).branch (hf i) ih
    let _ := Fintype.ofFinite ι
    simpa using aux Finset.univ

theorem finite_dispatch [Data ι] [Finite ι] (hc : Function.Injective (code : ι → Tape))
    (f : ι × α → β) (hf : ∀ i, Fast (fun x => f (i,x))) : Fast f :=
  finite_elim hc (fast_id (α := ι × α)).fst (fun i x => f (i,x.2))
    (fun i => (hf i).comp fast_id.snd)

theorem finite_map [Data ι] [Finite ι] (hc : Function.Injective (code : ι → Tape))
    (f : ι → β) : Fast f :=
  finite_elim hc fast_id (fun i _ => f i) (fun i => fast_const (f i))

theorem dispatch (f : Letter G n × α → β) (hf : ∀ a, Fast (fun x => f (a,x))) : Fast f :=
  finite_dispatch (code_injective G n) f hf

theorem fast_map (f : Letter G n → β) : Fast f :=
  finite_map (code_injective G n) f

theorem fast_dagger (hc : Closed G) (n : ℕ) : Fast (dagger (n := n) hc) :=
  fast_map _

/-- The same unary convention for another fixed finite alphabet. -/
structure Unary (ι : Type) where
  val : ι

instance [Finite ι] : Finite (Unary ι) :=
  Finite.of_injective Unary.val (by rintro ⟨a⟩ ⟨b⟩ e; exact congrArg Unary.mk e)

instance [Finite ι] : Data (Unary ι) :=
  ⟨fun a => unary ((Finite.equivFin ι) a.val).val⟩

theorem unary_size [Finite ι] (a : Unary ι) : size a < Nat.card ι := by
  change (unary ((Finite.equivFin ι) a.val).val).length < Nat.card ι
  rw [unary_length]
  exact Fin.isLt _

theorem unary_injective (ι : Type) [Finite ι] : Function.Injective (code : Unary ι → Tape) := by
  rintro ⟨a⟩ ⟨b⟩ e
  apply congrArg Unary.mk
  apply (Finite.equivFin ι).injective
  apply Fin.ext
  change unary ((Finite.equivFin ι) a).val = unary ((Finite.equivFin ι) b).val at e
  simpa only [unary_length] using congrArg List.length e

theorem fast_unary_map {κ : Type} [Finite ι] [Finite κ] (f : ι → κ) :
    Fast (fun x : Unary ι => Unary.mk (f x.val)) :=
  finite_map (unary_injective ι) _

end FourierSchur.TMLetter

end
end

-- TM List Base
section

/-!
# Polynomial-time tagged lists on the TM2 tape

Each record uses the escaped first field of the product encoding.
A comma ends the record. The empty list and the singleton containing
the empty tape therefore have distinct encodings.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMList
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryBits

variable {α β : Type}

structure Rows (α : Type) where
  vals : List α

def store (e : α → Tape) (xs : List α) : Tape := xs.flatMap (fun a => pack (e a) [])

def seq (xs : List Tape) : Tape := store id xs

instance [Data α] : Data (Rows α) := ⟨fun r => store code r.vals⟩

theorem store_cons (e : α → Tape) (a : α) (xs : List α) :
    store e (a :: xs) = pack (e a) (store e xs) := by
  simp [store,pack]

theorem store_append (e : α → Tape) (xs ys : List α) :
    store e (xs ++ ys) = store e xs ++ store e ys := by
  simp [store]

theorem fast_append [Data α] :
    Fast (fun z : Rows α × Rows α => Rows.mk (z.1.vals ++ z.2.vals)) := by
  have h := fast_id (α := Rows α × Rows α)
  have hh := Writes.append h.fst h.snd
  have he (z : Rows α × Rows α) :
      code (Rows.mk (z.1.vals ++ z.2.vals)) = code z.1 ++ code z.2 :=
    store_append _ _ _
  unfold Fast
  simp only [he]
  exact hh

end FourierSchur.TMList

end
end

-- TM Matrix
section

/-! # A.6. Fixed-size dyadic matrices on a TM2 tape

The matrix body is exactly the signed-numerator part of a gate record.
Each signed integer is terminated by a comma. Matrix dimensions are
fixed by the type and are absent from the tape. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMMatrix
open Computability Model Model.Generation
open EffectiveLibraryTime EffectiveLibraryScan EffectiveLibraryBits

variable {α : Type} [Data α] {n : ℕ}

def row (l : List (Bits n)) (a : Bits n → ℤ × ℤ) : Tape :=
  l.flatMap (fun j => signed (a j).1 ++ signed (a j).2)

def body (l : List (Bits n)) (A : Numerators n) : Tape :=
  l.flatMap (fun i => row (bitOrder n) (A i))

instance : Data (Numerators n) := ⟨body (bitOrder n)⟩

theorem code_eq (A : Numerators n) :
    code A = (bitOrder n).flatMap (fun i => (bitOrder n).flatMap
      (fun j => signed (A i j).1 ++ signed (A i j).2)) := rfl

theorem entries_eq (A : Numerators n) :
    EffectiveLibraryOutput.entries A = code A ++ [Γ'.ket] := rfl

theorem record_eq (g : Gate n) (A : Numerators g.active) :
    record g A = EffectiveLibraryOutput.heading g ++ code A ++ [Γ'.ket] := by
  rw [EffectiveLibraryOutput.record_eq,entries_eq,List.append_assoc]

/-- Before the first delimiter extract the current integer's bits.
The complementary mode copies everything following this delimiter,
including all subsequent commas. -/
def fieldReader (after : Bool) : Reader Bool where
  initial := false
  next b s := b || decide (s = Γ'.comma)
  emit b s := if after then (if b then [s] else [])
    else (if b || decide (s = Γ'.comma) then [] else [s])
  finish _ := []

theorem field_rest (b : Bool) (s : Tape) :
    scan (fieldReader b) true s = if b then s else [] := by
  induction s with
  | nil => cases b <;> rfl
  | cons a s ih =>
    cases b
    · exact ih
    · exact congrArg (List.cons a) ih

theorem field_bits (b : Bool) (l : List Bool) (s : Tape) :
    scan (fieldReader b) false (l.map Γ'.bit ++ Γ'.comma :: s) =
      if b then s else l.map Γ'.bit := by
  induction l with
  | nil =>
    cases b
    · exact field_rest false s
    · exact field_rest true s
  | cons x l ih =>
    cases b
    · exact congrArg (List.cons (Γ'.bit x)) ih
    · exact ih

theorem read_signed (b : Bool) (z : ℤ) (s : Tape) :
    read (fieldReader b) (signed z ++ s) = if b then s else code z := by
  unfold signed
  rw [List.cons_append,List.append_assoc,List.singleton_append]
  exact field_bits b (decide (z < 0) :: encodeNat z.natAbs) s

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape}

theorem signed_iff (z : ι → ℤ) (s : ι → Tape) :
    Writes w x (fun a => signed (z a) ++ s a) ↔
      Writes w x (fun a => code (z a)) ∧ Writes w x s := by
  constructor
  · intro h
    have hf := h.then_apply (poly_read (fieldReader false))
    have hs := h.then_apply (poly_read (fieldReader true))
    simp only [read_signed,if_false,if_true,Bool.false_eq_true] at hf hs
    exact ⟨hf,hs⟩
  · rintro ⟨hf,hs⟩
    exact (hf.append (hf.then_apply (Poly.const [.comma]))).append hs

def Components (w : ι → ℕ) (x : ι → Tape) (p : ι → ℤ × ℤ) : Prop :=
  Writes w x (fun a => code (p a).1) ∧ Writes w x (fun a => code (p a).2)

theorem row_iff (l : List (Bits n)) (f : ι → Bits n → ℤ × ℤ) (s : ι → Tape) :
    Writes w x (fun a => row l (f a) ++ s a) ↔
      (∀ j ∈ l, Components w x (fun a => f a j)) ∧ Writes w x s := by
  induction l with
  | nil => simp [row]
  | cons j l ih =>
    have he (a : ι) : row (j::l) (f a) ++ s a =
        signed (f a j).1 ++ (signed (f a j).2 ++ (row l (f a) ++ s a)) := by
      simp only [row,List.flatMap_cons,List.append_assoc]
    simp only [he,List.forall_mem_cons]
    rw [signed_iff,signed_iff,ih]
    simp only [Components,and_assoc]

theorem body_iff (l : List (Bits n)) (f : ι → Numerators n) (s : ι → Tape) :
    Writes w x (fun a => body l (f a) ++ s a) ↔
      (∀ i ∈ l, ∀ j, Components w x (fun a => f a i j)) ∧ Writes w x s := by
  induction l with
  | nil => simp [body]
  | cons i l ih =>
    have he (a : ι) : body (i::l) (f a) ++ s a =
        row (bitOrder n) (f a i) ++ (body l (f a) ++ s a) := by
      simp only [body,List.flatMap_cons,List.append_assoc]
    simp only [he,List.forall_mem_cons]
    rw [row_iff,ih]
    simp only [mem_bitOrder,forall_true_left,and_assoc]

theorem fields_iff (f : ι → Numerators n) (s : ι → Tape) :
    Writes w x (fun a => code (f a) ++ s a) ↔
      (∀ i j, Components w x (fun a => f a i j)) ∧ Writes w x s := by
  change Writes w x (fun a => body (bitOrder n) (f a) ++ s a) ↔ _
  simpa only [mem_bitOrder,forall_true_left] using
    (body_iff (w:=w) (x:=x) (bitOrder n) f s)

theorem writes_iff (f : ι → Numerators n) :
    Writes w x (fun a => code (f a)) ↔ ∀ i j, Components w x (fun a => f a i j) := by
  have h := fields_iff (w:=w) (x:=x) f (fun _ => [])
  simp only [List.append_nil] at h
  rw [h]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  exact (h (fun _ => false) (fun _ => false)).1.then_apply (Poly.const [])

theorem entries_iff {u : ι → Numerators n} :
    Writes w x (fun i => EffectiveLibraryOutput.entries (u i)) ↔
      Writes w x (fun i => code (u i)) := by
  simp only [entries_eq]
  rw [fields_iff,← writes_iff]
  exact ⟨And.left,fun h => ⟨h,h.then_apply (Poly.const [.ket])⟩⟩

theorem fast_iff (f : α → Numerators n) :
    Fast f ↔ ∀ i j, Fast (fun a => f a i j) := by
  change Writes size code (fun a => code (f a)) ↔ _
  rw [writes_iff]
  constructor
  · intro h i j
    have hr : Fast (fun a => (f a i j).1) := (h i j).1
    have hi : Fast (fun a => (f a i j).2) := (h i j).2
    exact hr.pair hi
  · intro h i j
    exact ⟨(h i j).fst,(h i j).snd⟩

theorem coordinate (f : α → Numerators n) (hf : Fast f) (i j : Bits n) :
    Fast (fun a => f a i j) :=
  (fast_iff f).mp hf i j

theorem assemble (f : α → Numerators n)
    (h : ∀ i j, Fast (fun a => f a i j)) : Fast f :=
  (fast_iff f).mpr h

theorem pos_length (m : PosNum) (b : ℕ) (h : (m:ℕ) < 2^b) :
    (encodePosNum m).length ≤ b := by
  induction m generalizing b with
  | one =>
    cases b with
    | zero => simp at h
    | succ b => exact Nat.succ_le_succ (Nat.zero_le _)
  | bit0 m ih =>
    cases b with
    | zero => have hh := PosNum.to_nat_pos (PosNum.bit0 m); rw [pow_zero] at h; omega
    | succ b =>
      rw [pow_succ,PosNum.cast_bit0] at h
      exact Nat.succ_le_succ (ih b (by omega))
  | bit1 m ih =>
    cases b with
    | zero => have hh := PosNum.to_nat_pos (PosNum.bit1 m); rw [pow_zero] at h; omega
    | succ b =>
      rw [pow_succ,PosNum.cast_bit1] at h
      exact Nat.succ_le_succ (ih b (by omega))

theorem nat_length {m b : ℕ} (h : m < 2^b) : (encodeNat m).length ≤ b := by
  have he : ∀ z : Num, (z:ℕ) < 2^b → (encodeNum z).length ≤ b := by
    rintro (_|z) hz
    · exact Nat.zero_le _
    · exact pos_length z b hz
  apply he (m:Num)
  simpa using h

theorem signed_length {z : ℤ} {b : ℕ} (hz : z.natAbs < 2^b) :
    (signed z).length ≤ b+2 := by
  simp only [signed,List.length_cons,List.length_append,List.length_map,List.length_nil]
  have := nat_length hz
  omega

theorem order_length (n : ℕ) : (bitOrder n).length = 2^n := by
  simp [bitOrder,Bits]

theorem flat_length {β : Type} (l : List β) (g : β → Tape) (c : ℕ)
    (h : ∀ a, (g a).length ≤ c) : (l.flatMap g).length ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ c]
    exact Nat.add_le_add (h a) ih

theorem size_le (A : Numerators n) {b : ℕ}
    (h : ∀ i j, (A i j).1.natAbs < 2^b ∧ (A i j).2.natAbs < 2^b) :
    size A ≤ (2^n)^2 * (2*(b+2)) := by
  rw [size,code_eq,sq,Nat.mul_assoc,← order_length n]
  apply flat_length
  intro i
  apply flat_length
  intro j
  rw [List.length_append,two_mul]
  exact Nat.add_le_add (signed_length (h i j).1) (signed_length (h i j).2)

end FourierSchur.TMMatrix

end
end

-- TM Multiply Shift
section

/-! # A.6. Arithmetic shifts on the binary Turing-machine representation

The list argument is a unary shift count. All numbers are little-endian.
The loops below bound tape use at *each* step by a linear polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.TMMultiplyShift
open Computability Model.Generation EffectiveLibraryBits
open FlipTM (value)
open Polynomial

theorem tail_size (s : Digits) (k : ℕ) :
    (List.tail^[k] s).length ≤ s.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', List.length_tail]
    exact (Nat.sub_le ..).trans ih

theorem tail_value (s : Digits) (k : ℕ) :
    value (List.tail^[k] s) = value s >>> k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.shiftRight_succ, ← ih]
    generalize List.tail^[k] s = t
    cases t with
    | nil => rfl
    | cons b t =>
      rw [value_cons,List.tail_cons]
      cases b <;> simp <;> omega

theorem fast_cut : Fast (fun z : Digits × Digits => List.tail^[z.1.length] z.2) := by
  have h : Fast (fun z : Digits × Digits => z) := fast_id
  exact EffectiveLibraryBits.iterate h.fst h.snd (fast_id (α:=Digits)).tail X (by
    rintro ⟨u,v⟩ k _
    rw [eval_X,size_pair,size_list,size_list,size_list]
    exact (tail_size v k).trans (Nat.le_add_left _ _))

theorem unsigned : Fast (fun z : Digits × ℕ => z.2 >>> z.1.length) := by
  have h : Fast (fun z : Digits × ℕ => z) := fast_id
  have hs : Fast encodeNat := fast_id (α:=ℕ)
  have hv : Fast value := fast_normalize
  have hr := hv.comp (fast_cut.comp (h.fst.pair (hs.comp h.snd)))
  have he (n : ℕ) : value (encodeNat n) = n := (FlipTM.value_nat n).1
  simp only [tail_value,he] at hr
  exact hr

theorem zeros_size (k : ℕ) :
    ((List.cons false)^[k] [true]).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',List.length_cons,ih]

theorem zeros_value (k : ℕ) :
    value ((List.cons false)^[k] [true]) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',value_cons,ih,pow_succ]
    simp [mul_comm]

theorem power_nat : Fast (fun z : Digits => (2:ℕ)^z.length) := by
  have hu : Fast (List.cons false) := (fast_const false).cons fast_id
  have hv : Fast value := fast_normalize
  have h := EffectiveLibraryBits.iterate (fast_id (α:=Digits)) (fast_const [true]) hu
    (X+1) (by
      intro x k hk
      rw [size_list,zeros_size,eval_add,eval_X,eval_one,size_list]
      exact Nat.add_le_add_right hk _)
  have hr := hv.comp h
  simp only [zeros_value] at hr
  exact hr

end FourierSchur.TMMultiplyShift

end
end

-- TM Read Tape
section

/-!
# A.6, querying a printed library gate

The input is an arbitrary Boolean string. Only its length is used as the
precision. A unary pass and binary counter form the canonical request.
The finite-state postprocessor removes the fixed record header.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMReadTape
open Computability Model Model.Generation EffectiveLibrary EffectiveLibraryFrame
open EffectiveLibraryTime EffectiveLibraryScan EffectiveLibraryLoop
open EffectiveLibraryBits EffectiveLibraryOutput Polynomial

theorem mask (a : List Bool) :
    (code a).map (fun _ => Γ'.bit false) = unary a.length := by
  change (a.map Γ'.bit).map _ = _
  induction a with
  | nil => rfl
  | cons b a ih => rw [List.map_cons,List.map_cons,List.length_cons,unary_succ,ih]

theorem unary_count : Writes size code (fun a : List Bool => unary a.length) := by
  have h := (poly_map (fun _ => Γ'.bit false)).apply
    (w:=size) (x:=fun a : List Bool => code a) (Q:=X) (fun _ => by rw [eval_X]; exact le_rfl)
  simp only [mask] at h
  exact h

theorem binary_request : Writes size code (fun a : List Bool => request a.length) := by
  exact (unary_count.then_apply (Poly.const [.comma])).append
    (EffectiveLibraryArithmetic.encode (n:=List.length) unary_count)

variable {k : ℕ} {hk : k=1 ∨ k=2} {U : UnitaryOn k} {Y : ℕ → Numerators k}

theorem fast_record (h : SKAccess.Printed hk U Y) :
    Writes size code (fun a : List Bool => unsigned k ++ record (canonical hk U) (Y a.length)) := by
  obtain ⟨M,P,hM,h⟩ := h
  refine binary_request.trans ⟨M, P.comp (1+X) + X + 2,hM,?_⟩
  intro a
  rw [size_list,eval_add,eval_add,eval_comp,eval_add,eval_one,eval_X,eval_ofNat]
  exact ⟨(request_length _).trans (by omega),extend_time (h a.length) (by omega)⟩

theorem fast_entries (h : SKAccess.Printed hk U Y) :
    Writes size code (fun a : List Bool => entries (Y a.length)) := by
  have drop_record (g : Gate k) (A : Numerators g.active) :
      (unsigned k ++ record g A).drop (unsigned k ++ heading g).length = entries A := by
    rw [record_eq,← List.append_assoc,List.drop_left]
  let hdr := unsigned k ++ heading (canonical hk U)
  have he (a : List Bool) :
      (unsigned k ++ record (canonical hk U) (Y a.length)).drop hdr.length =
        entries (Y a.length) := by
    exact drop_record (canonical hk U) (Y a.length)
  have hw := (fast_record h).then_apply (EffectiveLibraryArithmetic.poly_drop hdr.length)
  simp only [he] at hw
  exact hw

end FourierSchur.TMReadTape

end
end

-- Holomorphic Clean
section

/-!
# Explicit forward and inverse schedules with the F.4 hypotheses discharged

The numerical constant in the analytic bound is absorbed by replacing C
with 3000 + C.  Each promised physical query is compared directly to the
real-axis connection product.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.HolomorphicClean

open Set Matrix
open FourierSchur.HolomorphicProduct FourierSchur.HolomorphicPhase
open FourierSchur.HeckeTensor FourierSchur.PhaseLogHecke
open FourierSchur.PhaseLogCalls FourierSchur.PhaseLogClean FourierSchur.PhaseLogInverse
open FourierSchur.Transport (Ω)

variable {k d : ℕ} {T : Realization k d} {P : Connections k d}
variable {A C L K h : ℝ} {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
variable [DecidableEq κ]

theorem local_change {S U : ℝ → Matrix ι ι ℂ} {J : Matrix κ ι ℂ}
    {V : Query → Matrix κ κ ℂ} {δ : ℝ} {l : List Query} {X : Matrix ι α ℂ}
    (he : ∀ t ∈ Icc h 0, S t = U t) (hi : Inside h l) (hp : Local S J V δ l X) :
    Local U J V δ l X := by
  induction l generalizing X with
  | nil => trivial
  | cons q l ih =>
    have hg : gate S q = gate U q := by simp only [gate,he _ (hi q (by simp))]
    rw [Local,hg] at hp
    exact ⟨hp.1,hp.2.1,ih (fun r hr => hi r (List.mem_cons_of_mem q hr)) hp.2.2⟩

theorem matrix_data (hc : 0 ≤ C) (hk : 2 ≤ K) (hl : (P.length:ℝ) ≤ K)
    (hf : ∀ F ∈ P, Factor K F) :
    ∃ S : ℂ → Matrix (Register k d) (Register k d) ℂ, DifferentiableOn ℂ S (Ω K) ∧
      (∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp ((3000+C)*K^3)) ∧
      (∀ t ∈ Icc (-1:ℝ) 0, matrix P t = S t) ∧
      (∀ t ∈ Icc (-1:ℝ) 0, (S t)ᴴ * S t = 1) ∧ S 0 = 1 := by
  obtain ⟨S,hd,hb,hr,h0⟩ := matrix_F_4 hk P hl hf
  have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) : t ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨S,hd,fun z hz => (hb z hz).trans (Real.exp_le_exp.mpr ?_),
    fun t ht => (hr t (hm t ht)).1.symm,fun t ht => (hr t (hm t ht)).2,h0⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem basis {J : Matrix κ (Register k d) ℂ} {V : Query → Matrix κ κ ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0) (hn : (P.length:ℝ) ≤ K) (hf : ∀ F ∈ P, Factor K F)
    (hg : Carries T P) (hj : Jᴴ * J = 1)
    (hp : Local (matrix P) J V (Real.exp (-(A+countFactor A (3000+C) 3+3)*L))
      (schedule A (3000+C) 3 L h) (atParameter T 0)) :
    let l := schedule A (3000+C) 3 L h
    let X := J * atParameter T 0
    let Y := J * atParameter T h
    ‖(Matrix.toEuclideanLin (circuit V l * X - Y)).toContinuousLinearMap‖ ≤ Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * Y - X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by
  obtain ⟨S,hd,hb,hr,hu,h0⟩ := matrix_data hc hk hn hf
  have hcar : CarriesLines T S := by
    intro t ht
    rw [← hr t ht]
    exact hg t ht
  have hc' : 0 ≤ 3000+C := by linarith
  have hK : K ≤ Real.exp ((3000+C)*L) := hk'.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  have hi := (schedule_bounds 3 ha hc' hl hh).2.1
  have hp' := local_change (U:=fun t : ℝ => S t)
    (fun t ht => hr t ⟨hh.1.trans ht.1,ht.2⟩) hi hp
  exact basis_change ha hc' hl hk hK hh hd hb hu h0 hcar hj hp'

end FourierSchur.HolomorphicClean

end
end

-- Init Layout
section

/-! # Algorithm 5.3. Logical indices and physical image lists for all retained lengths -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.InitLayout
open Tableaux

variable {M d : ℕ}

abbrev Index (M : ℕ) := Σ i : Fin (M+1), Perm i.val
abbrev Input (M : ℕ) := {x : Index M → ℂ // ‖WithLp.toLp 2 x‖ = 1}
abbrev Data (M : ℕ) := Fin (M+1) × CosetRoute.V M

def data (z : Index M) : Fin (M+1) × CosetRoute.V M :=
  (z.1,CosetCode.images (CosetPad.perm (Nat.le_of_lt_succ z.1.isLt) z.2))

theorem data_injective (M : ℕ) : Function.Injective (@data M) := by
  rintro ⟨i,g⟩ ⟨j,u⟩ h
  have h1 : i = j := (Prod.mk.inj h).1
  subst j
  have h2 := CosetCode.images_injective M (Prod.mk.inj h).2
  have h3 := CosetPad.perm_injective (Nat.le_of_lt_succ i.isLt) h2
  exact congrArg (Sigma.mk i) h3

end FourierSchur.InitLayout

end
end

-- Init Overlap
section

/-! # Lemma 5.3. The diagonal overlap with the permutation encoder in Appendix D.4 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitOverlap
open Tableaux HeckeEncoding HeckeFactor HeckePermutation Matrix InitSlots InitFlag

variable {k d : ℕ}

def factor (d : ℕ) (a : Shape k) : ℝ :=
  Real.sqrt (((d.choose k:ℝ) * Fintype.card (SYT a) / Fintype.card (SSYT a d)) *
    ((d.choose k:ℝ) * k.factorial / (d:ℝ)^k))

theorem scalar (b m f y z : ℝ) (hb : 0 ≤ b) (hm : 0 < m)
    (hf : 0 ≤ f) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (m*b) * ((Real.sqrt y)⁻¹ * ((Real.sqrt z)⁻¹ * Real.sqrt (f / m))) =
      Real.sqrt ((b*f/z) * (b*m/y)) := by
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  simp only [mul_pow,inv_pow,
    Real.sq_sqrt hy,Real.sq_sqrt hz,Real.sq_sqrt (show 0 ≤ f/m by positivity)]
  field_simp

theorem scale_eq (a : Shape k) :
    (k.factorial * (d.choose k:ℂ)) * (amplitude k d *
      ((Real.sqrt (Fintype.card (SSYT a d)) : ℂ)⁻¹ * scale a)) = (factor d a : ℂ) := by
  unfold scale Orthogonality.weight amplitude factor
  rw [Fintype.card_perm,Fintype.card_fin]
  have hm : 0 < (k.factorial:ℝ) := by positivity
  norm_cast
  push_cast
  apply scalar <;> positivity

def diag (k d : ℕ) : Matrix (Labels k d) (Labels k d) ℂ :=
  Matrix.diagonal fun l => (factor d l.1.val : ℂ)

theorem Fourier_gram (k d : ℕ) :
    (J k d)ᴴ * clean (encode k d 1) = (Q k d)ᴴ * diag k d := by
  ext g p
  rw [constant_column _ _ _ _ (encode_entry p g),diag,Matrix.mul_diagonal,
    Matrix.conjTranspose_apply]
  change _ = star (F k (includeLabel p) g) * _
  rw [real_F,← scale_eq]
  ring

theorem overlap (k d : ℕ) :
    (J k d)ᴴ * clean (V k d) = (Q k d)ᴴ * diag k d * Q k d := by
  rw [V,clean_mul,← Matrix.mul_assoc,Fourier_gram]

theorem height_le_size (a : Shape k) : height a ≤ k :=
  Finset.sup_le fun i _ => i.1.isLt

theorem Q_full (hd : k ≤ d) :
    (Q k d)ᴴ * Q k d = 1 := by
  have h : Function.Bijective (@includeLabel k d) := by
    refine ⟨include_injective,?_⟩
    rintro ⟨a,P,U⟩
    exact ⟨⟨⟨a,(height_le_size a).trans hd⟩,P,U⟩,rfl⟩
  ext g h'
  rw [← (F_iso k).1,Matrix.mul_apply,Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.ofBijective _ h) _ _ fun _ => rfl

theorem clean_iso (hd : k ≤ d) :
    (clean (V k d))ᴴ * clean (V k d) = 1 := by
  rw [clean_gram,V_gram,Q_full hd]

theorem equation_D_4 (hd : k ≤ d) :
    (J k d)ᴴ * clean (V k d) = (F k)ᴴ *
      Matrix.diagonal (fun l : FourierLabel k => (factor d l.1 : ℂ)) * F k := by
  have h : Function.Bijective (@includeLabel k d) := by
    refine ⟨include_injective,?_⟩
    rintro ⟨a,P,U⟩
    exact ⟨⟨⟨a,(height_le_size a).trans hd⟩,P,U⟩,rfl⟩
  rw [overlap,diag]
  ext g h'
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.ofBijective _ h) _ _ fun p => ?_
  rw [Matrix.mul_diagonal,Matrix.mul_diagonal]
  rfl

end FourierSchur.InitOverlap

end
end

-- Init Uniform Base
section

/-! # Algorithm 5.3. Registers for variable-length uniform word preparation -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.InitUniform
open Model BitCircuit NandCompiler RoutingRecord FisherParallel UniformDigitPhase
open Fisher (raw_bits raw_join unroll)
variable {M d l : ℕ}

def w (d : ℕ) := Nat.clog 2 d
def m (b : ℕ) := UniformDigit.steps b
abbrev Digits (M d b : ℕ) := Fin M → Raw (w d + w d + w d + m b)

def row (m : ℕ) (x y : Word l) : Raw (l+l+l+m) := ⟨key x (zeros l) y (zeros m)⟩

theorem row_cost (w m : ℕ) :
    HasCost (fun z : Word w × Word w => row m z.1 z.2) 2 := by
  have hx := HasCost.fst (Word w) (Word w)
  have hy := HasCost.snd (Word w) (Word w)
  have hw := ((raw_bits w).comp hx).pair ((raw_bits w).comp hy)
  have hz := HasCost.const (Word w × Word w) (Raw.mk (zeros w), Raw.mk (zeros m))
  have ht := hw.pair hz
  have h₁ := HasCost.fst (Raw w × Raw w) (Raw w × Raw m)
  have h₂ := HasCost.snd (Raw w × Raw w) (Raw w × Raw m)
  have h₃ := (raw_join w w).comp (((HasCost.fst (Raw w) (Raw w)).comp h₁).pair ((HasCost.fst (Raw w) (Raw m)).comp h₂))
  have h₄ := (raw_join _ _).comp (h₃.pair ((HasCost.snd (Raw w) (Raw w)).comp h₁))
  have h₅ := ((raw_join (w+w+w) m).comp (h₄.pair ((HasCost.snd (Raw w) (Raw m)).comp h₂))).comp ht
  exact h₅

theorem unroll_row (m : ℕ) (x y : Word l) :
    unroll (row m x y) = (x,y) := by
  let e := Equiv.ofBijective bits (bits_bijective l)
  have he (z : Word l) : e.symm (bits z) = z := e.symm_apply_apply z
  simp only [unroll,row,key,join_left,join_right]
  exact Prod.ext (he x) (he y)

def boundDigit (d : ℕ) (k : Fin (M+1)) (i : Fin M) : Word (w d) :=
  if i.val < k.val then Fin.ofNat (2^(w d)) (d-1) else 0

def value (k : Fin (M+1)) (x : Tableaux.Word k.val d) (i : Fin M) : Word (w d) :=
  if h : i.val < k.val then Fin.ofNat (2^(w d)) (x ⟨i.val,h⟩).val else 0

def start (d b : ℕ) (k : Fin (M+1)) : Digits M d b :=
  fun i => row (m b) (boundDigit d k i) 0
def dest (b : ℕ) (k : Fin (M+1)) (x : Tableaux.Word k.val d) : Digits M d b :=
  fun i => row (m b) (boundDigit d k i) (value k x i)

end FourierSchur.InitUniform

end
end

-- Hecke Initial Trace
section

/-! D.5. The trace of a prefix avoiding the maximal letter evaluates
the common compression coefficient for a fixed final row. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeInitialTrace
open Tableaux HeckeTensor HeckeCharacter HeckeEncoding HeckePrefix Matrix
open HeckeInitial (J)
open HeckeUniform (Starts Tail Coefficient)
open AlphabetRestriction (includeWord lengths)
variable {k n d : ℕ} {t : ℝ}

theorem traceSuffix_apply (k n : ℕ) (M : Mat (k+n) d) (x y : Word k d) :
    traceSuffix k n M x y =
      ∑ z : Word n d, M (Fin.append x z) (Fin.append y z) := by
  induction n with
  | zero =>
    simp only [Fin.append_right_nil _ _ rfl, Fintype.sum_unique]
    rfl
  | succ n ih =>
    rw [traceSuffix, ih, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Fin d)),
      Fintype.sum_prod_type, Finset.sum_comm]
    simp [traceLast, Fin.snocEquiv, Fin.append_snoc]

theorem traceSuffix_star (k n : ℕ) (M : Mat (k+n) d) :
    (traceSuffix k n M)ᴴ = traceSuffix k n Mᴴ := by
  ext x y
  simp [traceSuffix_apply]

theorem character_eq (t : ℝ) (s : Shape k) (d : ℕ) :
    character s (powers (d:=d) t) = (Z s (principal t d) : ℂ) := by
  rw [character_cells, Z, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun G _ => ?_)
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  exact congrArg Complex.ofReal (pow_right_comm (t⁻¹) 2 (G.val c).val)

def density (d : ℕ) (t : ℝ) {s : Shape k} (P : SYT s) : Mat k d :=
  D k (powers t) * lift k d t (unit P P)

theorem density_trace (d : ℕ) (ht : 0 < t) {s : Shape k} (P : SYT s) :
    (density d t P).trace = (Z s (principal t d) : ℂ) := by
  rw [density, trace_path ht, character_eq]

theorem density_star (d : ℕ) (ht : 0 < t) {s : Shape k} (P : SYT s) :
    (density d t P)ᴴ = density d t P := by
  have hd : (D k (powers (d:=d) t))ᴴ = D k (powers t) := by
    simp [D, Matrix.diagonal_conjTranspose, Hecke.weight, powers]
  rw [density, Matrix.conjTranspose_mul, HeckeCharacter.unit_star _ ht, hd,
    (D_commute ht _ _).eq]

theorem density_owns (d : ℕ) (ht : 0 < t) {s : Shape k} (P : SYT s) :
    PrefixContents.Owns t ⟨s,P⟩ (density d t P) := by
  intro i
  rw [density, PrefixContents.J, ← Matrix.mul_assoc, ← (D_commute ht _ _).eq,
    Matrix.mul_assoc, ← map_mul, PrefixContents.J_unit, map_smul, Matrix.mul_smul]

variable {s : Shape (k+n)} {r : Shape k}

theorem prefix_density (d : ℕ) (ht : 0 < t) {P : SYT s} {T : SYT r} (hp : Starts P T) :
    ∃ β : ℂ, traceSuffix k n (density d t P) = β • density d t T := by
  have hl := ((density_owns d ht P).initial ht k n).self ht
  unfold Starts at hp
  rw [hp] at hl
  change lift k d t (unit T T) * traceSuffix k n (density d t P) = _ at hl
  have hr := congrArg Matrix.conjTranspose hl
  simp only [Matrix.conjTranspose_mul, traceSuffix_star, density_star _ ht,
    HeckeCharacter.unit_star _ ht] at hr
  obtain ⟨B,hB⟩ := traceSuffix_mem (d:=d) ht k n (unit P P)
  change traceSuffix k n (density d t P) = _ at hB
  refine ⟨B r T T, ?_⟩
  conv_lhs => rw [← hr, ← hl, hB]
  rw [← Matrix.mul_assoc, ← (D_commute ht _ _).eq, Matrix.mul_assoc, Matrix.mul_assoc,
    ← map_mul, ← map_mul, ← mul_assoc, HeckeInitial.sandwich, map_smul, Matrix.mul_smul]
  rfl

theorem elide (ht : 0 < t) {a : Shape k} (T : SYT a) (x : Word k d) :
    density (d+1) t T (includeWord Fin.castSucc x) (includeWord Fin.castSucc x) =
      density d t T x x := by
  have he : StrictMono (Fin.castSucc : Fin d → Fin (d+1)) := fun _ _ h => h
  rw [density, density, D, D, Matrix.diagonal_mul, Matrix.diagonal_mul,
    AlphabetRestriction.entry_restrict he ht]
  rfl

theorem append_eq (x : Word k d) (n : ℕ) :
    Fin.append (includeWord Fin.castSucc x) (fun _ : Fin n => Fin.last d) = J n x := by
  funext i
  obtain ⟨j|j,h⟩ := finSumFinEquiv.surjective i
  · rw [← h]
    exact (Fin.append_left _ _ j).trans (HeckeInitial.J_slot _ _ _).symm
  · rw [← h]
    exact (Fin.append_right _ _ j).trans (HeckeInitial.J_last _ _ _).symm

def Forced (d : ℕ) (t : ℝ) (P : SYT s) : Prop :=
  ∀ x : Word (k+n) (d+1), (∀ i : Fin k, x (Fin.castAdd n i) ≠ Fin.last d) →
    (∃ j : Fin n, x (Fin.natAdd k j) ≠ Fin.last d) →
    lift (k+n) (d+1) t (unit P P) x x = 0

theorem no_max (P : SYT s) (hf : Forced (k:=k) (n:=n) d t P) (x : Word k d) :
    traceSuffix k n (density (d+1) t P) (includeWord Fin.castSucc x) (includeWord Fin.castSucc x) =
      density (d+1) t P (J n x) (J n x) := by
  rw [traceSuffix_apply, Finset.sum_eq_single (fun _ => Fin.last d), append_eq]
  · intro z _ hz
    have h : ∃ j : Fin n, z j ≠ Fin.last d := by
      by_contra! h'
      exact hz (funext h')
    rw [density, D, Matrix.diagonal_mul, hf, mul_zero]
    · intro i
      rw [Fin.append_left]
      exact (Fin.castSucc_lt_last (x i)).ne
    · simpa using h
  · simp

theorem weight_append (n : ℕ) (x : Word k d) (u : ℝ) :
    Hecke.weight (fun i : Fin (d+1) => ((u ^ i.val : ℝ) : ℂ)) (J n x) =
      ((u^(d*n) : ℝ) : ℂ) * Hecke.weight (fun i : Fin d => ((u ^ i.val : ℝ) : ℂ)) x := by
  unfold Hecke.weight
  rw [Fin.prod_univ_add]
  simp [HeckeInitial.J_slot,HeckeInitial.J_last, pow_mul, mul_comm]

theorem compressed_diagonal {P : SYT s} {T : SYT r} {α : ℂ}
    (hc : Coefficient d t P P T T α) (x : Word k d) :
    density (d+1) t P (J n x) (J n x) =
      (α * (((t⁻¹^2)^(d*n) : ℝ) : ℂ)) * density d t T x x := by
  have h := congrArg (fun M : Mat k d => M x x) hc
  change lift (k+n) (d+1) t (unit P P) (J n x) (J n x) = α * lift k d t (unit T T) x x at h
  rw [density, density, D, D, Matrix.diagonal_mul, Matrix.diagonal_mul, h]
  unfold powers
  rw [weight_append]
  ring

theorem trace_ratio (ht : 0 < t) (hr : height r ≤ d) {P : SYT s} {T : SYT r}
    (hp : Starts P T) (hf : Forced (k:=k) (n:=n) d t P) {α : ℂ}
    (hc : Coefficient d t P P T T α) :
    α * (((t⁻¹^2)^(d*n) : ℝ) : ℂ) * (Z r (principal t (d+1)) : ℂ) =
      (Z s (principal t (d+1)) : ℂ) := by
  obtain ⟨β,hβ⟩ := prefix_density (d+1) ht hp
  have h : β = α * (((t⁻¹^2)^(d*n) : ℝ) : ℂ) := by
    have hz : (Z r (principal t d) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Z_pos r hr _ (principal_pos ht d)).ne'
    apply mul_right_cancel₀ hz
    rw [← density_trace d ht T, Matrix.trace, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change β * (density d t T) x x = _ * (density d t T) x x
    rw [← elide ht T x, ← smul_eq_mul, ← Matrix.smul_apply, ← hβ, no_max P hf, compressed_diagonal hc, elide ht]
  rw [← h, ← density_trace (d+1) ht T, ← smul_eq_mul, ← Matrix.trace_smul, ← hβ,
    PrefixContents.traceSuffix_trace, density_trace _ ht]

def alpha (d n : ℕ) (t : ℝ) {a b : ℕ} (s : Shape a) (r : Shape b) : ℝ :=
  Z s (principal t (d+1)) / ((t⁻¹^2)^(d*n) * Z r (principal t (d+1)))

theorem coefficient (ht : 0 < t) (hr : height r ≤ d) {P Q : SYT s} {T V : SYT r}
    (hp : Starts P T) (hq : Starts Q V) (he : Tail k n P Q)
    (hf : Forced (k:=k) (n:=n) d t P) :
    Coefficient d t P Q T V (alpha d n t s r : ℂ) := by
  obtain ⟨α,hα⟩ := HeckeInitial.initial (d:=d) ht P P T T hp hp
  have hc : Coefficient d t P P T T α := hα
  have htr := trace_ratio ht hr hp hf hc
  have h₁ : (t⁻¹^2)^(d*n) ≠ 0 := by positivity
  have h₂ := (Z_pos r (show height r ≤ d+1 by omega) _ (principal_pos ht (d+1))).ne'
  have ha : α = (alpha d n t s r : ℂ) := by
    rw [alpha, Complex.ofReal_div]
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (mul_ne_zero h₁ h₂))).mpr
    rw [Complex.ofReal_mul, ← mul_assoc]
    exact htr
  rw [← ha]
  exact hc.right ht hp hq he

def gamma (d n : ℕ) (t : ℝ) {a b : ℕ} (s : Shape a) (r : Shape b) : ℝ :=
  (Real.sqrt (Z s (principal t (d+1))))⁻¹ * alpha d n t s r *
    (t⁻¹)^(d*n) * Real.sqrt (Z r (principal t d))

theorem gamma_pos (ht : 0 < t) (hs : height s ≤ d+1) (hr : height r ≤ d) :
    0 < gamma d n t s r := by
  have h₁ := Z_pos s hs _ (principal_pos ht (d+1))
  have h₂ := Z_pos r hr _ (principal_pos ht d)
  have h₃ := Z_pos r (show height r ≤ d+1 by omega) _ (principal_pos ht (d+1))
  unfold gamma alpha
  positivity

theorem projected_column (ht : 0 < t) (hs : height s ≤ d+1) (hr : height r ≤ d)
    {P Q : SYT s} {T V : SYT r} (hp : Starts P T) (hq : Starts Q V) (he : Tail k n P Q)
    (hf : Forced (k:=k) (n:=n) d t P) (x y : Word k d) :
    AlphabetRestriction.column t (principal t (d+1)) hs P Q (J n x) (J n y) =
      (gamma d n t s r : ℂ) * AlphabetRestriction.column t (principal t d) hr T V x y := by
  have hc := coefficient ht hr hp hq he hf
  have hxy := congrArg (fun M : Mat k d => M x y) hc
  change lift (k+n) (d+1) t (unit P Q) (J n x) (J n y) =
    (alpha d n t s r : ℂ) * lift k d t (unit T V) x y at hxy
  have hwt := weight_append n y (t⁻¹)
  unfold Hecke.weight at hwt
  have hz : (Real.sqrt (Z r (principal t d)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Z_pos r hr _ (principal_pos ht d))).ne'
  rw [AlphabetRestriction.column_apply, AlphabetRestriction.column_apply, hxy]
  simp only [gamma, Complex.ofReal_mul, Complex.ofReal_inv]
  unfold principal at *
  rw [hwt]
  simp only [mul_assoc, mul_inv_cancel_left₀ hz]
  ring

theorem gamma_square (ht : 0 < t) (hs : height s ≤ d+1) (hr : height r ≤ d) :
    gamma d n t s r ^ 2 =
      (Z r (principal t d) / Z r (principal t (d+1)))^2 /
      ((t⁻¹^2)^(d*n) * Z r (principal t d) / Z s (principal t (d+1))) := by
  have h₁ := Z_pos s hs _ (principal_pos ht (d+1))
  have h₂ := Z_pos r hr _ (principal_pos ht d)
  have h₃ := Z_pos r (show height r ≤ d+1 by omega) _ (principal_pos ht (d+1))
  unfold gamma alpha
  rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le,
    pow_right_comm (t⁻¹) (d*n) 2]
  have hq : 0 < (t⁻¹^2)^(d*n) := by positivity
  field_simp

theorem gamma_product (ht : 1 < t) (hs : height s ≤ d+1) (hr : height r ≤ d)
    (hn : lengths s d = n) (hl : lengths r = RowCut.pad (RowCut.trunc d (lengths s))) :
    gamma d n t s r ^ 2 = ∏ i ∈ Finset.range d,
      RowCut.initialPair (t⁻¹^2) (d-i) (lengths s i) (lengths s d) := by
  have hp : 0 < t := zero_lt_one.trans ht
  have hq : 0 < t⁻¹^2 := by positivity
  have hq' : t⁻¹^2 < 1 :=
    pow_lt_one₀ (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ ht) (by decide)
  have hr' : height r ≤ d+1 := by omega
  have hs₁ := AlphabetRestriction.lengths_mono s
  have hr₁ := AlphabetRestriction.lengths_mono r
  have he : RowCut.Z d (t⁻¹^2) (lengths r) = RowCut.Z d (t⁻¹^2) (lengths s) := by
    rw [← RowCut.principal_specialization d hq hq' hr₁, hl, RowCut.trunc_pad,
      RowCut.principal_specialization d hq hq' hs₁]
  have hb := RowCut.bottom_formula hq hq' hr₁ d
  rw [AlphabetRestriction.lengths_zero r d hr, mul_zero, pow_zero, one_mul] at hb
  have hb' := RowCut.bottom_formula hq hq' hs₁ d
  rw [hn] at hb'
  rw [gamma_square hp hs hr, AlphabetRestriction.Z_principal _ hr ht,
    AlphabetRestriction.Z_principal _ hr' ht, AlphabetRestriction.Z_principal _ hs ht,
    hb, he, hb', hl, RowCut.initial_pair_formula hq.le hq' d hs₁]

end FourierSchur.HeckeInitialTrace

end
end

-- Rect Spec
section

/-! # Lemma 5.2. Coordinates and signed words in the rectangular completion -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RectSpec
open Tableaux

variable {k n d v : ℕ} {r : Shape k}

def rows (P : SYT r) (hd : height r ≤ d) : Word k d :=
  (HighestWeight.highest r hd).val ∘ P.val.symm

def cols (P : SYT r) (hv : width r ≤ v) : Word k v :=
  fun i => ⟨(col (P.val.symm i)).val,
    (Finset.le_sup (f:=fun a : Fin k × Fin k => a.2.val+1) (P.val.symm i).property).trans hv⟩

def schur (P : SYT r) (hd : height r ≤ d) : Word k d → ℂ :=
  Canonical.basis ⟨r,HighestWeight.highest r hd,P⟩

def full (m : Word k v) (x : Word k d) : Prop :=
  Function.Bijective (fun i => (m i,x i))

def sign (π : Perm k) : ℂ := ((Equiv.Perm.sign π:ℤ):ℂ)

abbrev Stab (m : Word k v) := {π : Perm k // m ∘ π = m}

def alt (m : Word k v) (f : Word k d → ℂ) : Prop :=
  ∀ π : Perm k, m ∘ π = m → ∀ x, f (x ∘ π) = sign π * f x

def signed (m : Word k v) (a x : Word k d) : ℂ :=
  ∑ π : Stab m, if x = a ∘ π.val then sign π.val else 0

def kernel (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (y : Word k d) (z : Word n d) : ℂ :=
  signed (Fin.append m u) (Fin.append a b) (Fin.append y z)

def factor (m : Word k v) (u : Word n v) : ℝ :=
  Real.sqrt ((Fintype.card (Stab m):ℝ) * Fintype.card (Stab u))

def hodge (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (f : Word n d → ℂ) (y : Word k d) : ℂ :=
  (∑ z, f z * kernel m u a b y z) / (factor m u:ℂ)

def suffix {α : Type} (x : Fin (k+n) → α) : Fin n → α := x ∘ Fin.natAdd k

/-- S appends the missing cells to P. T reads the entire rectangle in
column order, and C reads the original diagram in column order.
The permutation locates each T-entry in the C + suffix coordinates. -/
structure Layout (n : ℕ) (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) where
  R : Shape (k+n)
  hr : height R ≤ d
  wr : width R ≤ v
  S : SYT R
  T : SYT R
  C : SYT r
  π : Perm (k+n)
  complete : full (cols T wr) (rows T hr)
  starts : HeckeUniform.Starts S P
  cm : Monotone (fun i => col (C.val.symm i))
  tm : Monotone (cols T wr)
  sm : Monotone (suffix (k:=k) (n:=n) (cols S wr))
  columns : (Fin.append (cols C hv) (suffix (k:=k) (n:=n) (cols S wr))) ∘ π = cols T wr
  letters : (Fin.append (rows C hd) (suffix (k:=k) (n:=n) (rows S hr))) ∘ π = rows T hr
  initial : ∀ i : Fin k, rows S hr (Fin.castAdd n i) = rows P hd i

end FourierSchur.RectSpec

end
end

-- Bottom Prefix
section

/-! # Prefix minimum for the largest letter -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomPrefix
open Tableaux HeckeTensor HeckeCharacter Matrix PrefixContents
open BottomSort (rowAt)

variable {m k d : ℕ} {t : ℝ} {s : Shape k}

def insert (x : Word k d) (z : Word m d) : Word k d :=
  fun i => if h : i.val < m then z ⟨i.val,h⟩ else x i

theorem insert_cast (x : Word k d) (z : Word m d) (h : m ≤ k) (i : Fin m) :
    insert x z (Fin.castLE h i) = z i := dif_pos i.isLt

theorem insert_self (x : Word k d) (h : m ≤ k) :
    insert x (x ∘ Fin.castLE h) = x := by
  funext i
  rw [insert]
  split <;> rfl

theorem exchange_insert (x : Word k d) (z : Word m d) (h : m ≤ k) (i j : Fin m) :
    Hecke.exchange (Fin.castLE h i) (Fin.castLE h j) (insert x z) =
      insert x (Hecke.exchange i j z) := by
  funext a
  by_cases ha : a.val < m
  · let b : Fin m := ⟨a.val,ha⟩
    have he (u v : Fin m) : Fin.castLE h u = Fin.castLE h v ↔ u = v :=
      ⟨fun e => Fin.ext (congrArg (@Fin.val k) e),congrArg _⟩
    change insert x z (Equiv.swap (Fin.castLE h i) (Fin.castLE h j) (Fin.castLE h b)) =
      insert x (Hecke.exchange i j z) (Fin.castLE h b)
    rw [insert_cast,Hecke.exchange,Function.comp_apply]
    simp only [Equiv.swap_apply_def,he]
    split_ifs <;> rw [insert_cast]
  have hn (i : Fin m) : a ≠ Fin.castLE h i := by
    intro hi
    subst a
    exact ha i.isLt
  rw [Hecke.exchange,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (hn i) (hn j)]
  simp [insert,ha]

variable (h : m ≤ k) (x : Word k d)

def Compatible (A : Mat k d) (B : Mat m d) : Prop :=
  ∀ f : Word k d → ℂ, (A *ᵥ f) ∘ insert x = B *ᵥ (f ∘ insert x)

theorem Compatible.mul {A U : Mat k d} {B V : Mat m d}
    (ha : Compatible x A B) (hu : Compatible x U V) :
    Compatible x (A*U) (B*V) := by
  intro f
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, hu]

theorem Compatible.add {A U : Mat k d} {B V : Mat m d}
    (ha : Compatible x A B) (hu : Compatible x U V) :
    Compatible x (A+U) (B+V) := by
  intro f
  rw [Matrix.add_mulVec, Matrix.add_mulVec, ← ha, ← hu]
  rfl

theorem compatible_family (t : ℝ) {i j : Fin m} (hij : i.val+1 = j.val) :
    Compatible x (family t k d (Fin.castLE h i).val) (family t m d i.val) := by
  intro f
  have he : (Fin.castLE h i).val+1 = (Fin.castLE h j).val := hij
  rw [family_adj _ _ he,family_adj _ _ hij,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  funext z
  simp [Hecke.tensor_apply,Hecke.diagonal,insert_cast,exchange_insert]

theorem compatible_J (ht : 0 < t) (i : Fin m) :
    Compatible x (J d t (Fin.castLE h i)) (J d t i) := by
  refine YoungIrrep.D_induction (fun i : Fin m =>
    Compatible x (J d t (Fin.castLE h i)) (J d t i)) ?_ ?_ i
  · intro i hi f
    simp [J,HeckeUnits.d_zero hi,HeckeUnits.d_zero (show (Fin.castLE h i).val = 0 from hi)]
  intro a b hab ha
  have he : (Fin.castLE h a).val+1 = (Fin.castLE h b).val := hab
  have hf := compatible_family h x t hab
  simp only [J,HeckeUnits.jucys_step ht he,HeckeUnits.jucys_step ht hab,map_add,map_mul,
    lift_generator _ _ ht]
  exact Compatible.add _ (Compatible.mul _ (Compatible.mul _ hf ha) hf) hf

theorem owns_column (ht : 0 < t) (P Q : SYT s) (y : Word k d) :
    Owns t ⟨_,YoungPrefix.path h P⟩
      (Matrix.of fun u (_ : Word m d) => lift k d t (unit P Q) (insert x u) y) := by
  intro i
  ext u v
  have hf := congrFun (compatible_J h x ht i (fun z => lift k d t (unit P Q) z y)) u
  refine hf.symm.trans ?_
  change (J d t (Fin.castLE h i) * lift k d t (unit P Q)) (insert x u) y = _
  rw [J,← map_mul,J_unit,map_smul]
  rfl

theorem prefix_minimum (ht : 0 < t) (P Q : SYT s) (x y : Word k (d+1))
    (hx : BottomSupport.count (x ∘ Fin.castLE h) (Fin.last d) <
      AlphabetRestriction.lengths (YoungPrefix.shape h P) d) :
    lift k (d+1) t (unit P Q) x y = 0 := by
  have he := (owns_column h x ht P Q y).self ht
  let u := x ∘ Fin.castLE h
  have he' := congrArg (fun M : Mat m (d+1) => M u u) he
  simp only [Matrix.mul_apply, Matrix.of_apply, projector, u, insert_self,
    BottomSupport.minimum ht _ _ _ _ hx, zero_mul, Finset.sum_const_zero] at he'
  exact he'.symm

def Matches (d : ℕ) (P : SYT s) (x : Word k (d+1)) : Prop :=
  ∀ i, x i = Fin.last d ↔ rowAt P i = d

theorem row_swap (P U : SYT s) {i j : Fin k}
    (hu : U.val = P.val.trans (Equiv.swap i j)) (a : Fin k) :
    rowAt U a = rowAt P (Equiv.swap i j a) := by
  simp [rowAt,hu]

theorem matched_cross (ht : 0 < t) (P U Q : SYT s) {i j : Fin k}
    (hij : i.val + 1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d)
    (hu : U.val = P.val.trans (Equiv.swap i j)) (x y : Word k (d+1))
    (hx : Matches d U x) : lift k (d+1) t (unit P Q) x y = 0 := by
  let h : j.val ≤ k := j.isLt.le
  apply prefix_minimum h ht
  change (Finset.univ.filter (fun a : Fin j.val => x (Fin.castLE h a) = Fin.last d)).card <
    BottomSort.count d (YoungPrefix.shape h P)
  rw [BottomSort.count_positions d (YoungPrefix.path h P)]
  change _ < (Finset.univ.filter (fun a : Fin j.val => rowAt P (Fin.castLE h a) = d)).card
  apply Finset.card_lt_card
  have hn : x i ≠ Fin.last d := by
    rw [Ne,hx i,row_swap P U hu,Equiv.swap_apply_left]
    exact hj.ne
  constructor
  · intro a ha
    have e := (Finset.mem_filter.mp ha).2
    have ai : Fin.castLE h a ≠ i := by intro he; exact hn (he ▸ e)
    have aj : Fin.castLE h a ≠ j := by
      intro he
      exact a.isLt.ne (congrArg (@Fin.val k) he)
    rw [hx,row_swap P U hu,Equiv.swap_apply_of_ne_of_ne ai aj] at e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  · intro hs
    let a : Fin j.val := ⟨i.val,by omega⟩
    have ha : rowAt P (Fin.castLE h a) = d := hi
    exact hn ((Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩))).2)

end FourierSchur.BottomPrefix

end
end

-- Bottom Products
section

/-! # The row-pair product in (D.4)

Grouping sorted crossings by their upper row and reindexing by the two
column numbers gives the factors determined by each two-row restriction.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomProducts
open Tableaux BottomSort BottomFactors Finset

variable {k : ℕ} {s : Shape k} {d i : ℕ} {t q : ℝ}

theorem grouped (P : SYT s) (hi : i < d) (ht : 1 < t) :
    (∏ p ∈ inversions d P with (row p.2).val = i,
      Hecke.offDiag t (content p.2 - content p.1) ^ 2) =
    RowCut.crossings (t⁻¹ ^ 2) (d-i) (count i s) (count d s) (time P i) (time P d) := by
  unfold RowCut.crossings
  refine Finset.prod_bij (fun p _ => ((col p.2).val,(col p.1).val)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h,h₂⟩ := mem_filter.mp hp
    obtain ⟨h₁,_,hle⟩ := (mem_inversions d P p).mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩
    · exact (exists_cell s i _).mpr ⟨p.2,h₂,rfl⟩
    · exact (exists_cell s d _).mpr ⟨p.1,h₁,rfl⟩
    · change time P d (col p.1).val < time P i (col p.2).val
      rw [time_cell P _ h₁,time_cell P _ h₂]
      exact hle
  · intro p hp r hr e
    obtain ⟨h,h₂⟩ := mem_filter.mp hp
    obtain ⟨g,g₂⟩ := mem_filter.mp hr
    have h₁ := ((mem_inversions d P p).mp h).1
    have g₁ := ((mem_inversions d P r).mp g).1
    exact Prod.ext
      (Subtype.ext (Prod.ext (Fin.ext (h₁.trans g₁.symm)) (Fin.ext (congrArg Prod.snd e))))
      (Subtype.ext (Prod.ext (Fin.ext (h₂.trans g₂.symm)) (Fin.ext (congrArg Prod.fst e))))
  · rintro ⟨a,b⟩ h
    obtain ⟨hab,htime⟩ := mem_filter.mp h
    have ha := mem_range.mp (mem_product.mp hab).1
    have hb := mem_range.mp (mem_product.mp hab).2
    let x := cell s d b hb
    let y := cell s i a ha
    obtain ⟨hx,ex⟩ := cell_spec s d b hb
    obtain ⟨hy,ey⟩ := cell_spec s i a ha
    refine ⟨(x,y),mem_filter.mpr ⟨(mem_inversions _ _ _).mpr ⟨hx,hy.trans_lt hi,?_⟩,hy⟩,
      Prod.ext ey ex⟩
    change time P d b < time P i a at htime
    rw [time,time,dif_pos hb,dif_pos ha] at htime
    exact htime
  · intro p hp
    obtain ⟨h,h₂⟩ := mem_filter.mp hp
    have h₁ := ((mem_inversions d P p).mp h).1
    have hg := inv_gap P p h
    let D := d - i + (col p.2).val - (col p.1).val
    have he : content p.2 - content p.1 = (D : ℤ) := by
      unfold D content
      omega
    rw [he]
    exact (BottomSwap.crossing ht D (by omega)).2

theorem product_sq (P : SYT s) (d : ℕ) (ht : 1 < t) :
    product t d P ^ 2 =
    ∏ i ∈ range d, RowCut.crossings (t⁻¹ ^ 2) (d-i) (count i s) (count d s)
      (time P i) (time P d) := by
  have hm : ∀ p ∈ inversions d P, (row p.2).val ∈ range d :=
    fun p hp => mem_range.mpr ((mem_inversions d P p).mp hp).2.1
  rw [product,← prod_pow,← prod_fiberwise_of_maps_to (g := fun p => (row p.2).val) hm]
  exact prod_congr rfl fun i hi => grouped P (mem_range.mp hi) ht

def pair (q : ℝ) (d i : ℕ) (P Q : SYT s) : ℝ :=
  RowCut.pairWeight q (d-i) (count i s) (count d s)
    (time P i) (time P d) (time Q i) (time Q d)

theorem pair_count (q : ℝ) (hi : i < d) (P Q : SYT s) :
    ∃ n ≤ 2 + 4 * count i s * count d s, RowCut.Ratio q (d-i) n (pair q d i P Q) :=
  RowCut.pairWeight_count q le_rfl (count_antitone s hi.le)
    (time_mono P i) (time_mono Q i) (time_lt P hi) (time_lt Q hi)

theorem pair_product (P Q : SYT s) (d : ℕ) (ht : 1 < t) :
    (∏ i ∈ range d, pair (t⁻¹ ^ 2) d i P Q) =
      (∏ i ∈ range d, RowCut.initialPair (t⁻¹ ^ 2) (d-i) (count i s) (count d s)) *
        product t d P ^ 2 * product t d Q ^ 2 := by
  simp only [pair,RowCut.pairWeight,prod_mul_distrib,product_sq _ _ ht]

theorem squared (P Q : SYT s) (d : ℕ) (ht : 1 < t) (r : ℝ)
    (hr : r ^ 2 = ∏ i ∈ range d,
      RowCut.initialPair (t⁻¹ ^ 2) (d-i) (count i s) (count d s)) :
    (r * product t d P * product t d Q)^2 = ∏ i ∈ range d, pair (t⁻¹ ^ 2) d i P Q := by
  rw [mul_pow,mul_pow,hr,pair_product P Q d ht]

end FourierSchur.BottomProducts

end
end

-- Linear Occupation Oracle
section

/-! # E.1. Precision, addressing and the success column

The lookup table contains three signed fixed-point words for each label.
Only the evaluator has to be repeated during amplification. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Real
namespace FourierSchur.LinearOccupationOracle
open FourierSchur.Model FourierSchur.Control FourierSchur.BitCircuit
open FourierSchur.ElementaryFixed (cv C)
open FourierSchur.LinearOccupationDAG FourierSchur.LinearOccupationInput
open FourierSchur.LinearOccupationError FourierSchur.LinearOccupationSampling
open FourierSchur.LinearOccupationUniform FourierSchur.OccupationPreparation
open FourierSchur.MPSCoordinates FourierSchur.GridAmplification
open FourierSchur.GridFlagAux (code_pack bitvec bitvec_code bitvec_toNat)
open FourierSchur.ExactThree (ket zeroBits)

def radix (κ : ℕ) : ℝ := 2^(4*(κ+1))
def precision (κ : ℕ) := 1024*(κ+1)
def depth (κ : ℕ) := 64*(κ+1)
def evaluator (κ b : ℕ) : Input (2*κ) b (precision κ) → C (precision κ) :=
  program (depth κ)

def constants (κ b : ℕ) (i : Bits b) : Aux (precision κ) :=
  aux (precision κ) (step κ) (gain κ b) (bitvec b i).toNat

def value (κ b : ℕ) (i : Bits b) (j k : ℕ) : ℂ :=
  cv (evaluator κ b ((BitVec.ofNat (2*κ) j,BitVec.ofNat (2*κ) k),bitvec b i,constants κ b i))

def initial (κ b : ℕ) := uniform (2*κ) (window κ b) (midNo κ)
def image (κ b : ℕ) (i : Bits b) := plane (2*κ) (signal κ b (value κ b i))
def accuracy (κ b : ℕ) : ℝ := (4*π+1)*(error κ b + 80*step κ)+error κ b

variable {κ b : ℕ}

theorem sized (κ : ℕ) : Sized (radix κ) (precision κ) := by
  constructor
  · unfold radix
    exact (show (16:ℝ) ≤ 2^4 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · unfold precision
    omega
  · unfold radix precision
    rw [← pow_mul,show 4*(κ+1)*256=1024*(κ+1) by omega]

theorem enough (κ : ℕ) : 2*κ ≤ precision κ := by unfold precision; omega

theorem bound (κ b : ℕ) : HasCost (evaluator κ b) (budget (precision κ) b (depth κ)) :=
  program_cost b (depth κ) (enough κ)

theorem gain_positive (hκ : 2 ≤ κ) (b : ℕ) : 0 < gain κ b := by
  linarith [(gain_bound hκ b).1]

theorem estimate (hκ : 2 ≤ κ) (fit : Fits κ (2^b))
    (i : Bits b) (x : Point (2*κ)) :
    ‖cv (evaluator κ b (x,bitvec b i,constants κ b i)) -
      (gain κ b:ℂ) * gridValue (step κ) (bitvec b i).toNat x‖ ≤ ((2:ℝ)^(2*κ))⁻¹ ∧
    ‖cv (evaluator κ b (x,bitvec b i,constants κ b i))‖ ≤ 1 := by
  have hl : radix κ ^ 16 = 2^(depth κ) := by
    unfold radix depth
    rw [← pow_mul,show 4*(κ+1)*16=64*(κ+1) by omega]
  have hb := (scale_bound κ b hκ fit).2
  have hu : (2:ℝ)^(4*b) ≤ radix κ := by
    unfold radix
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hg : |gain κ b| ≤ 1/4 := by
    rw [abs_of_pos (gain_positive hκ b)]
    exact (gain_bound hκ b).2
  have hB : (2:ℝ)^(2*κ+1) ≤ radix κ := by
    unfold radix
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨he,hm⟩ := program_error (sized κ) hl hu (enough κ) (by omega)
    hB x (bitvec b i) (positive_step κ).le (GaussianDeficit.spacing_parameters κ hκ).2 hg
  refine ⟨he.trans ?_,hm⟩
  rw [err,radix,← pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem number_code {n : ℕ} (x : BitVec n) : BinaryQFT.number (code x) = x.toNat := by
  rw [← bitvec_toNat,bitvec_code]

theorem image_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖image κ b i - family κ b i‖ ≤ error κ b := by
  apply sample_error hκ (Nat.succ_le_of_lt (BinaryQFT.number_lt i))
  intro j hj k hk
  have he := (estimate hκ fit i (BitVec.ofNat (2*κ) j,BitVec.ofNat (2*κ) k)).1
  rw [gridValue,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,
    bitvec_toNat] at he
  exact he

theorem window_bounds (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    0 < window κ b ∧ window κ b ≤ midNo κ ∧ midNo κ + window κ b ≤ 2^(2*κ) := by
  have hn : Even ((2:ℕ)^(2*κ)) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*κ ≠ 0 by omega)
    rw [ht]
    exact ⟨2^t,by rw [pow_succ]; omega⟩
  have hu : window κ b ≤ midNo κ :=
    GridSampling.width_fits _ _ _ (positive_step κ) (Grid.spacing_radius hn) fit
  have hl := (size_bound hκ b).1
  refine ⟨?_,hu,?_⟩
  · by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_mul] at hl
    exact (not_lt_of_ge hl) (by positivity)
  · unfold midNo at *
    omega

theorem initialize_window (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    ∃ c : Circuit (2*κ+2*κ), c.length ≤ MPS.planeCost (2*κ) 0 ∧
      run c (ket (zeroBits (2*κ+2*κ))) = initial κ b := by
  obtain ⟨hw,h₁,h₂⟩ := window_bounds hκ fit
  exact LinearOccupationUniform.prepare _ _ _ (by omega) h₁ h₂ hw

theorem success (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) (x : Point (2*κ)) :
    initial κ b (code x) * (cv (evaluator κ b (x,bitvec b i,constants κ b i))/2) =
      (Real.sin (angle (count κ b)):ℂ) * image κ b i (code x) := by
  obtain ⟨j,k⟩ := x
  have hw : (window κ b:ℂ) ≠ 0 := by exact_mod_cast (window_bounds hκ fit).1.ne'
  have hg : (gain κ b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gain_positive hκ b).ne'
  have hval : value κ b i j.toNat k.toNat =
      cv (evaluator κ b ((j,k),bitvec b i,constants κ b i)) := by
    simp only [value,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [initial,uniform,image,show code (j,k) =
    pack (flat (2*κ) (2*κ)) (code k) (code j) from code_pack _ _]
  rw [plane_at,plane_at,signal,number_code,number_code,hval]
  field_simp
  unfold gain
  push_cast
  ring

theorem accuracy_nonneg (κ b : ℕ) : 0 ≤ accuracy κ b := by
  have := positive_step κ
  unfold accuracy error
  positivity

theorem amplification_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) :
    (4*π+1)*(error κ b + |1-‖family κ b i‖|)+error κ b ≤ accuracy κ b := by
  have h₁ : (BinaryQFT.number i:ℝ) + 1 ≤ 2^b := by
    exact_mod_cast Nat.succ_le_of_lt (BinaryQFT.number_lt i)
  have h₂ := (scale_bound κ b hκ fit).1
  have hh := positive_step κ
  have hd := deficit κ (BinaryQFT.number i) hκ
  unfold accuracy
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hd.trans ?_))
    (by positivity)) le_rfl
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (step κ)),
    mul_le_mul_of_nonneg_left h₂ hh.le]

end FourierSchur.LinearOccupationOracle

end
end

-- Discrete Gaussian Main Phase
section

/-! Success and input signs for signed one-dimensional state preparation.
The entire tail register is tested. The input sign fixes the global phase. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model SmallReflection GridGroverCircuit
open NandCompiler (ket zeros right)
variable {n t p : ℕ}

def blank (x : Bits n) : Bool := decide (x = zeros n)

def emptyTail (n t : ℕ) (x : Bits (n+t)) : Bool := blank (x ∘ right n t)

theorem tail_sign (n t : ℕ) : Marks n t (phase (emptyTail n t) true) := by
  intro ψ r
  apply PiLp.ext
  intro i
  have h : Control.pack (Control.flat n t) r i ∘ right n t = r :=
    funext (Control.pack_right _ _ _)
  rw [Control.split_pack,phase_apply,emptyTail,h]
  change _ = (if r = zeros t then -split (Control.flat n t) ψ r
      else split (Control.flat n t) ψ r) i
  by_cases e : r = zeros t <;>
    simp [weight,blank,e,Control.split_pack]

theorem source_sign (ψ : Space n) :
    phase blank false ψ = Errors.rayReflection (ExactThree.ket (ExactThree.zeroBits n)) ψ := by
  rw [Errors.rayReflection,ExactThree.ket_inner]
  apply PiLp.ext
  intro i
  rw [phase_apply,PiLp.sub_apply,PiLp.smul_apply,ExactThree.ket,PiLp.single_apply]
  change _ = (2 * ψ (zeros n)) • (if i = zeros n then (1:ℂ) else 0) - ψ i
  by_cases e : i = zeros n
  · subst i
    simp [blank,weight]
    ring
  · simp [blank,weight,e]

theorem iteration (U S D : UnitaryOn n) (x : Space n) (p : ℕ) :
    (SmallAmplify.step U S D)^[p] (U x) = dynamics U S D p x := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply',ih,dynamics]
    rfl

def signal (A : Circuit (n+t)) : Space n :=
  split (Control.flat n t) (run A (ket (zeros (n+t)))) (zeros t)

theorem amplified (ht : 0 < t) (hp : 1 ≤ p) (A : Circuit (n+t))
    (v z : Space n) (δ : ℝ)
    (hs : signal A = (Real.sin (GridAmplification.angle p) : ℂ) • v)
    (hd : ‖v - z‖ ≤ δ) :
    ‖(SmallAmplify.step (run A) (phase (emptyTail n t) true) (phase blank false))^[p]
        (run A (ket (zeros (n+t)))) - clean n t z‖ ≤
      (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by
  rw [iteration]
  exact GridGrover.block_error ht hp _ _ _ (tail_sign n t) source_sign v z δ hs hd

end FourierSchur.DiscreteGaussianMain

end
end

-- Small Reflection Run
section

/-! A.7. The auxiliary wires used to test membership are kept outside
the two reflected subspaces. Every application of a reflection restores
these wires on the whole main register. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallReflection
open Model SmallAmplify BitCircuit SmallBatch
variable {n a b s d g t p : ℕ} {δ : ℝ} {U S D : UnitaryOn n}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X Y : E →ₗᵢ[ℂ] Space n} {f q : Bits n → Bool}

theorem ImplementsOn.pad (h : ImplementsOn U a g) (hab : a ≤ b) :
    ImplementsOn U b g := by
  obtain ⟨c,hc,he⟩ := h
  have H := Nat.add_le_add_left hab n
  obtain ⟨C,hC,hu⟩ := ReachPad_place H c
  refine ⟨C,hC.trans_le hc,fun x => ?_⟩
  have hp (v : Space n) : ReachPad H (clean n a v) = clean n b v := by
    rw [← ReachPad_add, ReachPad_comp, ReachPad_add]
  rw [← hp,hu,he,hp]

theorem ImplementsOn.symm (h : ImplementsOn U a g) : ImplementsOn U.symm a g := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨dagger c,by rwa [dagger_cost],fun x => ?_⟩
  rw [run_dagger,LinearIsometryEquiv.symm_apply_eq]
  rw [he,LinearIsometryEquiv.apply_symm_apply]

theorem ImplementsOn.trans (h : ImplementsOn U a g) (h' : ImplementsOn D a d) :
    ImplementsOn (U.trans D) a (g+d) := by
  obtain ⟨C,hC,e⟩ := h
  obtain ⟨D,hD,u⟩ := h'
  refine ⟨C++D,by rw [List.length_append];omega,fun x => ?_⟩
  rw [run_append,e,u]
  rfl

theorem ImplementsOn.in_place (c : Circuit n) : ImplementsOn (run c) a c.length :=
  ⟨Control.place (Control.flat n a) c,(Control.place_length _ _).le,
    fun v => CountLayout.active (Control.flat n a) c v⟩

theorem ImplementsOn.walk (hu : ImplementsOn U a g) (hs : ImplementsOn S a s)
    (hd : ImplementsOn D a d) (p : ℕ) :
    ∃ C : Circuit (n+a), C.length ≤ (2*p+1)*g + p*(s+d) ∧
      ∀ x, run C (clean n a x) = clean n a ((step U S D)^[p] (U x)) := by
  obtain ⟨c,hc,he⟩ := hu
  obtain ⟨y,hy,hY⟩ := hs
  obtain ⟨z,hz,hZ⟩ := hd
  have hi (v : Space n) : (run c).symm (clean n a v) = clean n a (U.symm v) := by
    rw [LinearIsometryEquiv.symm_apply_eq,he,LinearIsometryEquiv.apply_symm_apply]
  refine ⟨program c y z p,?_,fun x => ?_⟩
  · rw [SmallAmplify.cost]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ (Nat.add_le_add hy hz))
  rw [run_program]
  induction p with
  | zero => exact he x
  | succ p ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp only [step,LinearIsometryEquiv.trans_apply,hY,hi,hZ,he]

theorem amplify (hU : ImplementsOn U a g) (hX : Range X f) (hY : Range Y q)
    (hf : Realizes f b d) (hq : Realizes q t s)
    (hd : 0 ≤ δ) (hp : 1 ≤ p) (hu : Accuracy U X Y p δ) :
    let r := max a (1 + max b t)
    ∃ c : Circuit (n+r), c.length ≤ (2*p+1)*g + p*((2*s+1)+(2*d+1)) ∧
      (∀ x, ‖run c (clean _ r (X x)) - clean _ r (Y x)‖ ≤ 8*p*δ*‖x‖) ∧
      (∀ x, ‖run (dagger c) (clean _ r (Y x)) - clean _ r (X x)‖ ≤ 8*p*δ*‖x‖) := by
  intro r
  have hS := (compile true hq).pad (show 1+t ≤ r by unfold r; omega)
  have hD := (compile false hf).pad (show 1+b ≤ r by unfold r; omega)
  obtain ⟨c,hc,he⟩ := (hU.pad (le_max_left ..)).walk hS hD p
  have h (x : E) : ‖run c (clean _ r (X x)) - clean _ r (Y x)‖ ≤ 8*p*δ*‖x‖ := by
    rw [he,← map_sub,LinearIsometry.norm_map]
    exact hu.amplify hd hY.negative hX.positive hp x
  refine ⟨c,hc,h,fun x => ?_⟩
  rw [run_dagger,← (run c).norm_map (_ - _),map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev]
  exact h x

end FourierSchur.SmallReflection

end
end

-- Schur Wiring Field
section

/-! # Section 3.1. Resizing and selecting fixed-width records at a coherent cut -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open FisherParallel (Raw)
open Tableaux (Word)
open scoped Classical

variable {n a b d e : ℕ} {A X : Type} [Encoding A] {u : X → A}

def field (x : Fin d) : Raw (bits d) := ⟨code x⟩

def resize (b : ℕ) (x : Raw a) : Raw b :=
  ⟨fun j => if h : j.val < a then x.val ⟨j,h⟩ else false⟩

theorem resize_cost (a b : ℕ) : HasCost (resize (a:=a) b) (b*2) := by
  have hr : From (fun x : Raw a => x) (fun x => (resize b x).val) (b*2) := by
    apply From.tab
    intro j
    by_cases h : j.val < a
    · simp only [resize,dif_pos h]
      exact ((From.self (fun x : Raw a => x)).bit (⟨j,h⟩ : Fin a)).weaken (by decide)
    simp only [resize,dif_neg h]
    exact ⟨_,HasCost.const _ false,fun _ => rfl⟩
  obtain ⟨f,hf,he⟩ := hr.map (Fisher.raw_flags b)
  exact (show f = resize (a:=a) b from funext he) ▸ hf

theorem resize_field (x : Fin d) (y : Fin e) (he : x.val = y.val) :
    resize (bits e) (field x) = field y := by
  apply Encoding.inj
  funext j
  change (if h : j.val < bits d then code x ⟨j,h⟩ else false) = code y j
  rw [LabelConversion.code_fin,LabelConversion.code_fin]
  simp only [SchurCode.binary]
  split
  · rw [he]
  next h =>
    rw [← he,Nat.testBit_lt_two_pow (x.isLt.trans_le
      ((Nat.le_pow_clog (by decide : 1<2) d).trans
        (Nat.pow_le_pow_right (by decide) (not_lt.mp h))))]

theorem from_congr {B : Type} [Encoding B] {x y : X → B} {s : ℕ}
    (h : From u x s) (he : ∀ i, x i = y i) : From u y s :=
  funext he ▸ h

theorem from_const (u : X → A) {B : Type} [Encoding B] (z : B) :
    From u (fun _ => z) 2 :=
  ⟨_,HasCost.const _ z,fun _ => rfl⟩

def recordCost (n b : ℕ) : ℕ := 4*bits (n+1)+9+5*b

theorem choose_field {k : X → Fin (n+1)} {r : X → Fin d} {v : X → Fin e}
    (hk : From u k 0) (hr : From u (fun x => field (r x)) 0) (i : Fin n) (z : Fin e)
    (hlo : ∀ x, i.val < (k x).val → (r x).val = (v x).val)
    (hhi : ∀ x, (k x).val ≤ i.val → z.val = (v x).val) :
    From u (fun x => field (v x)) (recordCost n (bits e)) := by
  have htest := (hk.pair (from_const u i.castSucc)).map
    (show HasCost _ _ from fin_compare (n+1))
  have hraw := hr.map (resize_cost (bits d) (bits e))
  have hs := (htest.pair (hraw.pair (from_const u (field z)))).map
    (RoutingCircuit.select (Raw (bits e)))
  have hw : width (Raw (bits e)) = bits e := rfl
  rw [hw] at hs
  refine from_congr (hs.weaken (by unfold recordCost bits; omega)) ?_
  intro x
  simp only [decide_eq_true_eq]
  split
  · next h => exact resize_field _ _ (hlo x h)
  · next h =>
    have hv := hhi x (le_of_not_gt (show ¬i.val < (k x).val from h))
    rw [Fin.ext hv]

def row (k : Fin (n+1)) (x : Word n d) : Fin (n+1) × (Fin n → Raw (bits d)) :=
  (k,fun i => field (x i))

theorem row_code (k : Fin (n+1)) (x : Word n d) :
    code (row k x) = join (code k) (code x) := by
  rw [row,GridFlagAux.code_pair]
  rfl

theorem row_width (n d : ℕ) :
    width (Fin (n+1) × (Fin n → Raw (bits d))) = bits (n+1) + n * bits d := by
  rw [width_product,width_function,Fintype.card_fin]
  rfl

def overhead (n d : ℕ) := n*(bits (d+n)+bits (n+1)+1)

theorem overhead_le (n d : ℕ) (hn : 2 ≤ n) :
    bits (n+1) ≤ overhead n d ∧ n*bits d ≤ overhead n d ∧
    n*bits (d+n) ≤ overhead n d ∧ n*bits (n+1) ≤ overhead n d := by
  have h : n*bits d ≤ n*bits (d+n) := Nat.mul_le_mul_left n
    (Nat.clog_mono_right 2 (Nat.le_add_right _ _))
  have h' : bits (n+1) ≤ n*bits (n+1) := Nat.le_mul_of_pos_left _ (by omega)
  simp only [overhead,Nat.mul_add,Nat.mul_one]
  omega

theorem record_le (n d : ℕ) {b : ℕ} (hb : b ≤ bits (d+n) + bits (n+1)) :
    n*recordCost n b ≤ 9*overhead n d := by
  rw [overhead,Nat.mul_left_comm 9 n]
  exact Nat.mul_le_mul_left _ (by unfold recordCost; omega)

end FourierSchur.SchurFront

end
end

-- Tensor Pair Wire Route
section

/-! # Section 8. Bidirectional table routing with length-independent entries -/
set_option autoImplicit false
set_option maxHeartbeats 220000
noncomputable section
namespace FourierSchur.TensorPairWire
open BitCircuit RoutingCircuit
variable {A X : Type} [Encoding A] [Encoding X] {l a m w : ℕ}

theorem toFin (e : A ≃ Fin m) (ha : width A ≤ w) (hm : width (Fin m) ≤ w)
    (hs : m+l ≤ 8*2^w) {u : X → Fin l → A} (hu : From (fun x : X => x) u 0) :
    From (fun x : X => x) (fun x i => e (u x i)) (charge m l w) := by
  have h : HasCost (fun q : Fin l → A => fun i => e (q i)) (charge m l w) :=
    evaluate e.symm e ha hm hs
  exact (hu.map h).weaken (Nat.zero_add _).le

theorem fromFin (e : A ≃ Fin m) (ha : width A ≤ w) (hm : width (Fin m) ≤ w)
    (hs : m+l ≤ 8*2^w) {u : X → Fin l → A} (hu : From u (fun x : X => x) 0) :
    From (fun x i => e (u x i)) (fun x : X => x) (charge m l w) := by
  have h : HasCost (fun q : Fin l → Fin m => fun i => e.symm (q i)) (charge m l w) :=
    evaluate (Equiv.refl _) e.symm hm ha hs
  have h' : From (fun x i => e (u x i)) u (charge m l w) :=
    ⟨_, h, fun x => funext (fun i => e.symm_apply_apply (u x i))⟩
  exact (h'.trans hu).weaken (Nat.add_zero _).le

theorem forward (hl : l ≤ a^2) :
    From (fun p : Letters l a => p) joinSymbols (charge ((a+1)*a) l (span a)) :=
  toFin (u:=@zip l a) (w:=span a) (X:=Letters l a) (l:=l) (m:=(a+1)*a)
    (A:=Fin (a+1) × Fin a) (finProdFinEquiv (m:=a+1) (n:=a)) le_rfl (joined_width a) (table_size hl) zip_cost

theorem backward (hl : l ≤ a^2) :
    From (@joinSymbols l a) (fun p => p) (charge ((a+1)*a) l (span a)) :=
  fromFin (u:=@zip l a) (w:=span a) (X:=Letters l a) (l:=l) (m:=(a+1)*a)
    (A:=Fin (a+1) × Fin a) (finProdFinEquiv (m:=a+1) (n:=a)) le_rfl (joined_width a) (table_size hl) unzip_cost

end FourierSchur.TensorPairWire

end
end

-- Refine End
section

/-! # Algorithm 4.2, routing the prepared keys and recording cell order -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RefineEnd
open RefineCode Model BitCircuit RoutingCircuit NandCompiler
open GateBounds (bits)
variable {n d h b : ℕ}

theorem forward (f : Label n d → Keys n h → ℂ)
    (hf : Reach (fun l => ket (code (data l))) (fun l => ∑ K, f l K • ket (code (data l,K))) b) :
    Reach source (fun l => ∑ K, f l K • ket (code (RefineMatch.sorted l K))) (b+fee n d h) := by
  let l := fun x : (Σ _ : Label n d, Keys n h) => x.1
  let K := fun x : (Σ _ : Label n d, Keys n h) => x.2
  have hroute := Reach.of_from (RefineSort.forward l K) (RefineSort.inverse l K)
  have h' := Reach.sum (J := fun _ : Label n d => Keys n h) hroute f
  refine ((zero_end.trans hf).trans h').mono ?_
  simp only [width_product,fee,Keys,Tab]
  omega

end FourierSchur.RefineEnd

end
end

-- Rect Shift
section

/-! # Coherent subspace estimates with arbitrary multiplicities and spectators -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.RectShift
open Model Control NandCompiler GridFlagAux ShuffleLift

variable {X Y I : Type} {n m l N t : ℕ} {B C δ ε : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space l}

/-- A single physical circuit on all finite linear combinations. The
indices need not be injective or carry a finite enumeration. -/
structure Move (x : X → Space n) (y : X → Space m) (B δ : ℝ) : Prop where
  iso : ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
    ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖
  circuit : ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, (c.length:ℝ) ≤ B ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
      ‖run c (ReachPad hn (∑ i, a i • x (f i))) - ReachPad hm (∑ i, a i • y (f i))‖ ≤
        δ * ‖∑ i, a i • x (f i)‖

theorem exact_move {K : ℕ} (h : Reach x y K) : Move x y K 0 := by
  obtain ⟨N,hn,hm,_,_,c,hc,he⟩ := h
  have hh {I : Type} [Fintype I] (f : I → X) (a : I → ℂ) :
      run c (ReachPad hn (∑ i, a i • x (f i))) = ReachPad hm (∑ i, a i • y (f i)) := by
    simp only [map_sum,map_smul,he]
  constructor
  · intro I _ f a
    rw [← (ReachPad hn).norm_map, ← (run c).norm_map,hh,(ReachPad hm).norm_map]
  · refine ⟨N,hn,hm,c,by exact_mod_cast hc,?_⟩
    intro I _ f a
    rw [hh,sub_self,norm_zero,zero_mul]

theorem Move.symm (h : Move x y B δ) : Move y x B δ := by
  obtain ⟨N,hn,hm,c,hc,he⟩ := h.circuit
  refine ⟨fun f a => (h.iso f a).symm,N,hm,hn,dagger c,by rw [dagger_cost]; exact hc,?_⟩
  intro I _ f a
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev,← h.iso]
  exact he f a

theorem Move.trans (h : Move x y B δ) (g : Move y z C ε) : Move x z (B+C) (δ+ε) := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := h.circuit
  obtain ⟨M,hy',hz,d,hd,hf⟩ := g.circuit
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  obtain ⟨p,hp,ep⟩ := ReachPad_place hN c
  obtain ⟨q,hq,eq⟩ := ReachPad_place hM d
  refine ⟨fun f a => (h.iso f a).trans (g.iso f a),max N M,hx.trans hN,hz.trans hM,p++q,
    by rw [append_cost,hp,hq,Nat.cast_add]; exact add_le_add hc hd,?_⟩
  intro I _ f a
  rw [run_append,add_mul]
  have hh := dist_triangle (run q (run p (ReachPad (hx.trans hN) (∑ i, a i • x (f i)))))
    (run q (ReachPad (hy.trans hN) (∑ i, a i • y (f i))))
    (ReachPad (hz.trans hM) (∑ i, a i • z (f i)))
  simp only [dist_eq_norm] at hh
  refine hh.trans (add_le_add ?_ ?_)
  · rw [← map_sub,(run q).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
      ← map_sub,LinearIsometry.norm_map]
    exact he f a
  · rw [← ReachPad_comp hy' hM,eq,← ReachPad_comp hz hM,← map_sub,LinearIsometry.norm_map,h.iso]
    exact hf f a

theorem Move.reindex (h : Move x y B δ) (e : Y → X) :
    Move (fun j => x (e j)) (fun j => y (e j)) B δ := by
  obtain ⟨N,hn,hm,c,hc,he⟩ := h.circuit
  exact ⟨fun f a => h.iso (e ∘ f) a,N,hn,hm,c,hc,fun f a => he (e ∘ f) a⟩

theorem Move.superpose (h : Move x y B δ) {J : Y → Type} [∀ j, Fintype (J j)]
    (e : ∀ j, J j → X) (b : ∀ j, J j → ℂ) :
    Move (fun j => ∑ u, b j u • x (e j u)) (fun j => ∑ u, b j u • y (e j u)) B δ := by
  obtain ⟨N,hn,hm,c,hc,he⟩ := h.circuit
  constructor
  · intro I _ f a
    simpa only [Fintype.sum_sigma, Finset.smul_sum, smul_smul] using
      h.iso (fun t : Σ i, J (f i) => e (f t.1) t.2) (fun t => a t.1 * b (f t.1) t.2)
  · refine ⟨N,hn,hm,c,hc,?_⟩
    intro I _ f a
    simpa only [Fintype.sum_sigma, Finset.smul_sum, smul_smul] using
      he (fun t : Σ i, J (f i) => e (f t.1) t.2) (fun t => a t.1 * b (f t.1) t.2)

def keep (u : I → Bits t) (a : I → ℂ) (j : Bits t) (i : I) : ℂ :=
  if u i = j then a i else 0

theorem norm_slots [Fintype I] (e : Layout N n t) (u : I → Bits t)
    (a : I → ℂ) (v : I → Space n) :
    ‖∑ i, a i • slot e (u i) (v i)‖^2 =
    ∑ j, ‖∑ i, keep u a j i • v i‖^2 := by
  rw [← (split e).norm_map,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  simp only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,slot_block]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : u i = j
  · simp [keep,hi]
  · simp [keep,hi,Ne.symm hi]

def front (b : Bits t) (v : Space n) := slot (turn (flat t n)) b v

theorem front_ket (b : Bits t) (a : Bits n) : front b (ket a) = ket (join b a) := by
  rw [front,slot_ket,pack_turn]
  rfl

theorem Move.left (h : Move x y B δ) (hd : 0 ≤ δ) (b : X → Bits t) :
    Move (fun i => front (b i) (x i)) (fun i => front (b i) (y i)) B δ := by
  obtain ⟨N,hn,hm,c,hc,he⟩ := h.circuit
  constructor
  · intro I _ f a
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [front]
    rw [norm_slots,norm_slots]
    exact Finset.sum_congr rfl (fun j _ => congrArg (· ^ 2) (h.iso f (keep (b ∘ f) a j)))
  · refine ⟨t+N,Nat.add_le_add_left hn t,Nat.add_le_add_left hm t,
      place (turn (flat t N)) c,by rw [place_length]; exact hc,?_⟩
    intro I _ f a
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
    simp only [front,map_sum,map_smul,Reach.pad_front hn,Reach.pad_front hm,slot_run,
      ← Finset.sum_sub_distrib,← smul_sub,← map_sub]
    rw [norm_slots,mul_pow,norm_slots,Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mpr
      (he f (keep (b ∘ f) a j))
    simpa only [map_sum,map_smul,smul_sub,Finset.sum_sub_distrib,mul_pow,Function.comp_def]
      using hh

theorem scale {s : Space n} {u : Space m} (hn : n ≤ N) (hm : m ≤ N) (c : Circuit N)
    (hi : ‖s‖ = ‖u‖)
    (h : ∀ z : ℂ, ‖z • s‖ = 1 →
      ‖run c (ReachPad hn (z • s)) - ReachPad hm (z • u)‖ ≤ δ) :
    ‖run c (ReachPad hn s) - ReachPad hm u‖ ≤ δ * ‖s‖ := by
  by_cases hs : ‖s‖ = 0
  · have hu := hi.symm.trans hs
    simp [norm_eq_zero.mp hs,norm_eq_zero.mp hu]
  let z := (‖s‖:ℂ)⁻¹
  have hz : ‖z‖ = ‖s‖⁻¹ := by simp [z]
  have he := h z (by rw [norm_smul,hz,inv_mul_cancel₀ hs])
  rw [map_smul,map_smul,map_smul,← smul_sub,norm_smul,hz] at he
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs))).mp he

theorem group [Fintype I] [Fintype X] (f : I → X) (a : I → ℂ) (x : X → Space n) :
    ∑ j, (∑ i, if j = f i then a i else 0) • x j = ∑ i, a i • x (f i) := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]

abbrev UnitVec (X : Type) [Fintype X] :=
  {a : X → ℂ // ∑ i, ‖a i‖^2 = 1}

theorem normalized [Fintype X]
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (h : Routed (fun a : UnitVec X => ∑ i, a.val i • x i)
      (fun a => ∑ i, a.val i • y i) B δ) :
    Move x y B δ := by
  have hi {I : Type} [Fintype I] (f : I → X) (a : I → ℂ) :
      ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖ := by
    rw [← group f a x, ← group f a y]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hx _).trans (hy _).symm)
  obtain ⟨N,hn,hm,c,hc,he⟩ := h
  refine ⟨hi,N,hn,hm,c,hc,?_⟩
  intro I _ f a
  refine scale hn hm c (hi f a) ?_
  intro z hz
  let b := fun j => ∑ i, if j = f i then z * a i else 0
  have hg {k : ℕ} (v : X → Space k) : ∑ j, b j • v j = z • ∑ i, a i • v (f i) := by
    simp only [b,group,Finset.smul_sum,smul_smul]
  have hb : ∑ i, ‖b i‖^2 = 1 := by rw [← hx,hg,hz,one_pow]
  rw [← hg,← hg]
  exact he ⟨b,hb⟩

end FourierSchur.RectShift

end
end

-- Routed Both
section

/-! # Bidirectional implementation with a single gate budget -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open Model
variable {X : Type} {n m : ℕ} {δ ε B C : ℝ} {x : X → Space n} {y : X → Space m}

def RoutedBoth (x : X → Space n) (y : X → Space m) (B δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, (c.length : ℝ) ≤ B ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ ∧
      ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ

theorem Routed.mono (h : Routed x y B δ) (hc : B ≤ C) (he : δ ≤ ε) :
    Routed x y C ε := by
  obtain ⟨N,hx,hy,c,hb,hd⟩ := h
  exact ⟨N,hx,hy,c,hb.trans hc,fun i => (hd i).trans he⟩

theorem Routed.both (h : Routed x y B δ) : RoutedBoth x y B δ := by
  obtain ⟨N,hx,hy,c,hb,hd⟩ := h
  refine ⟨N,hx,hy,c,hb,fun i => ⟨hd i,?_⟩⟩
  rw [run_dagger, ← LinearIsometryEquiv.norm_map (run c), map_sub,
    LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
  exact hd i

theorem Routed.symm (h : Routed x y B δ) : Routed y x B δ := by
  obtain ⟨N,hx,hy,c,hb,hd⟩ := h.both
  exact ⟨N,hy,hx,dagger c,by rw [dagger_cost]; exact hb,fun i => (hd i).2⟩

end FourierSchur

end
end

-- Small Young Layout
section

/-! A.7. A fixed adjacent pair is addressed directly in the row-column
array of the first tableau. All remaining bits are spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SmallYoung
open Model BitCircuit SmallValid Control Tableaux
variable {k t : ℕ} {i j : Fin k}

def rawFlip (i j : Fin k) (L : Label k) : Label k :=
  (⟨L.1.data ∘ Equiv.swap i j⟩,L.2)

def coord (i j : Fin k) (L : Label k) : Pair k := (L.1.data i,L.1.data j)

theorem coord_flip (L : Label k) : coord i j (rawFlip i j L) = (coord i j L).swap := by
  simp [coord,rawFlip]

theorem flip_injective (i j : Fin k) : Function.Injective (rawFlip i j) := by
  suffices Function.Involutive (rawFlip i j) from this.injective
  intro L
  have e : (L.1.data ∘ Equiv.swap i j) ∘ Equiv.swap i j = L.1.data := by
    funext r
    simp
  unfold rawFlip
  dsimp only
  rw [e]

theorem coord_ax (L : FourierLabel k) :
    ax (coord i j (label L)) = axial L.2.1 i j := rfl

abbrev d (k : ℕ) := width (Coord k)
abbrev u (k : ℕ) := k * d k

def atCell (i : Fin k) (b : Fin (d k)) : Fin (u k + u k) :=
  Fin.castAdd (u k) (finProdFinEquiv (i,b))

def active (i j : Fin k) : Fin (d k + d k) → Fin (u k + u k) :=
  Fin.append (atCell i) (atCell j)

theorem atCell_eq {r r' : Fin k} {b b' : Fin (d k)}
    (e : atCell r b = atCell r' b') : r = r' ∧ b = b' :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.castAdd_injective _ _ e))

theorem active_injective (h : i ≠ j) : Function.Injective (active i j) := by
  intro b b' e
  cases b using Fin.addCases <;> cases b' using Fin.addCases <;>
    simp only [active,Fin.append_left,Fin.append_right] at e
  · exact congrArg _ (atCell_eq e).2
  · exact (h (atCell_eq e).1).elim
  · exact (h (atCell_eq e).1.symm).elim
  · exact congrArg _ (atCell_eq e).2

abbrev Place (k t : ℕ) := Layout (u k + u k) (d k + d k) t
def Targets (i j : Fin k) (e : Place k t) := ∀ b, e (.inl b) = active i j b

theorem layout (h : i ≠ j) : ∃ t, ∃ e : Place k t, Targets i j e := by
  classical
  let S := Set.range (active i j)
  let a := Equiv.ofInjective (active i j) (active_injective h)
  let b := (Fintype.equivFin (Sᶜ : Set _)).symm
  exact ⟨_,(Equiv.sumCongr a b).trans (Equiv.Set.sumCompl S), fun _ => rfl⟩

theorem code_at (L : Label k) (r : Fin k) (b : Fin (d k)) :
    code L (atCell r b) = code (L.1.data r) b := by
  change Fin.append (code L.1) (code L.2) (Fin.castAdd (u k) (finProdFinEquiv (r,b))) = _
  exact (Fin.append_left (code L.1) (code L.2) (finProdFinEquiv (r,b))).trans
    (SchurCode.pack_bit (fun n => code (L.1.data n)) r b)

def rest (e : Place k t) (L : Label k) : Bits t := fun b => code L (e (.inr b))

variable {e : Place k t}

theorem pack_coord (he : Targets i j e) (L : Label k) :
    pack e (rest e L) (code (coord i j L)) = code L := by
  funext b
  obtain ⟨b,rfl⟩ := e.surjective b
  cases b with
  | inr b => exact pack_right _ _ _ _
  | inl b =>
    rw [pack_left,he]
    change Fin.append (code (L.1.data i)) (code (L.1.data j)) b = _
    cases b using Fin.addCases <;> simp only [active,Fin.append_left,Fin.append_right,code_at]

theorem rest_flip (he : Targets i j e) (L : Label k) :
    rest e (rawFlip i j L) = rest e L := by
  funext b
  unfold rest
  have h (c : Fin (d k + d k)) : e (.inr b) ≠ active i j c := by
    rw [← he c]
    intro eq
    cases e.injective eq
  generalize e (.inr b) = v at h ⊢
  cases v using Fin.addCases with
  | right v =>
    change Fin.append (code (rawFlip i j L).1) (code L.2) (Fin.natAdd (u k) v) =
      Fin.append (code L.1) (code L.2) (Fin.natAdd (u k) v)
    exact (Fin.append_right (code (rawFlip i j L).1) (code L.2) v).trans
      (Fin.append_right (code L.1) (code L.2) v).symm
  | left v =>
    obtain ⟨⟨r,c⟩,rfl⟩ := (finProdFinEquiv : Fin k × Fin (d k) ≃ Fin (u k)).surjective v
    have hi : r ≠ i := by
      intro eq
      apply h (Fin.castAdd (d k) c)
      rw [active,Fin.append_left,eq]
      rfl
    have hj : r ≠ j := by
      intro eq
      apply h (Fin.natAdd (d k) c)
      rw [active,Fin.append_right,eq]
      rfl
    change code (rawFlip i j L) (atCell r c) = code L (atCell r c)
    rw [code_at,code_at]
    simp [rawFlip,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem pack_swapped (he : Targets i j e) (L : Label k) :
    pack e (rest e L) (code (coord i j L).swap) = code (rawFlip i j L) := by
  rw [← coord_flip,← rest_flip he L,pack_coord he]

end FourierSchur.SmallYoung

end
end

-- Small Young Local
section

/-! A.7. A single reflection on the two active records. Both output
orientations admit the same exact decoder, even when the swapped record
order does not itself describe a standard tableau. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallYoung
open Model NandCompiler BitCircuit Control GridFlagAux ShuffleLift
variable {k R : ℕ}

abbrev Distinct (k : ℕ) := {q : Pair k // ax q ≠ 0}

def diag (c : BitVec (w k) → ℝ) (q : Pair k) : ℝ :=
  if side q then -c (mag q) else c (mag q)

def Reflection (c s : BitVec (w k) → ℝ) (R : ℕ) : Prop :=
  Reach (fun q : BitVec (w k) × Bool => ket (code q))
    (fun q => ((if q.2 then -c q.1 else c q.1 : ℝ) : ℂ) • ket (code q) +
      (s q.1 : ℂ) • ket (code (q.1,!q.2))) R

theorem decode (c s : BitVec (w k) → ℝ) :
    Reach (fun q : Distinct k => (diag c q.val : ℂ) • ket (code (frame q.val)) +
        (s (mag q.val) : ℂ) • ket (code (frame q.val.swap)))
      (fun q => (diag c q.val : ℂ) • ket (code q.val) +
        (s (mag q.val) : ℂ) • ket (code q.val.swap)) (preprocessing k) := by
  obtain ⟨N,hx,hy,hb,hb',d,hd,he⟩ := (prepare k).symm
  refine ⟨N,hx,hy,hb,hb',d,hd,?_⟩
  intro q
  simp only [map_add,map_smul,he]

theorem encode_rotate {c s : BitVec (w k) → ℝ} (h : Reflection (k:=k) c s R) :
    Reach (fun q : Distinct k => ket (code (frame q.val)))
      (fun q => (diag c q.val : ℂ) • ket (code (frame q.val)) +
        (s (mag q.val) : ℂ) • ket (code (frame q.val.swap))) R := by
  unfold Reflection at h
  have u := (h.reindex (fun q : Distinct k => (mag q.val,side q.val))).left
    (fun q => code (order q.val))
  simp only [map_add,map_smul,slot_ket,pack_turn,← GridFlagAux.code_pair] at u
  have e (q : Distinct k) := frame_swap q.val q.property
  simp only [e]
  exact u

theorem on_pair {c s : BitVec (w k) → ℝ} (h : Reflection (k:=k) c s R) :
    Reach (fun q : Distinct k => ket (code q.val))
      (fun q => (diag c q.val : ℂ) • ket (code q.val) +
        (s (mag q.val) : ℂ) • ket (code q.val.swap))
      (preprocessing k + R + preprocessing k) :=
  (((prepare k).reindex (fun q : Distinct k => q.val)).trans
    (encode_rotate h)).trans (decode c s)

end FourierSchur.SmallYoung

end
end

-- Count Readout
section

/-! E.2. Physical erasure of one retained occupation. The local
register contains the E.1 plane, a vacuum and temporary arithmetic
space. Every scratch register is included in the estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FourierSchur.CountReadout
open Model Control GridFlagAux OccupationSigned OccupationPreparation
open GaussianPreparation CountQuant
open ExactThree (ket zeroBits)
open CountGate (size perm)
open NandCompiler (quantum)

theorem cubic :
    ∃ C : ℕ, ∀ w : ℕ, 1 ≤ w → ∃ s : ℕ,
      BitCircuit.HasCost (ModularProduct.product (n:=1) (p:=w)) s ∧
      ShearGatesWords.unitCost 1 w s ≤ C*(w+1)^3 := by
  obtain ⟨C,_,h⟩ := ShearGatesBound.unit_bound (τ:=4) (by linarith [Rank.omega_le_three])
  refine ⟨⌈C⌉₊,fun w hw => ?_⟩
  obtain ⟨s,hs,he⟩ := h 1 w (by decide) hw
  refine ⟨s,hs,?_⟩
  have hu : (ShearGatesWords.unitCost 1 w s:ℝ) ≤ C*((w:ℝ)+1)^3 := by
    simpa [ShearGatesBound.scale] using he
  exact_mod_cast hu.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))

def nodes (q : ℕ) := 2 + 57 * (cubic.choose * (q+1+q+1)^3)
def spare (q : ℕ) := size q + 32*nodes q
abbrev width (κ : ℕ) := 2*κ+2*κ
abbrev scratch (κ : ℕ) := width κ + spare (2*κ)
def rotationCost (κ : ℕ) :=
  2*(occupationCost κ 0 + 2) + (384*nodes (2*κ) + 4*size (2*κ))
def cost (κ b : ℕ) := b*(22*rotationCost κ) + 2*(b^2+b)
def vacuumErr (κ : ℕ) := 2*step κ + 40*step κ^2
def phaseErr (κ l : ℕ) := vacuumErr κ + bound κ l + vacuumErr κ
def accuracy (κ b : ℕ) := (b:ℝ)*phaseErr κ (2^b)

theorem execute (q : ℕ) (hq : 1 ≤ q) (z : ℂ) :
    let U := quantum (perm (rounded q z) q)
    let e := CountLayout.append (q+q) (q+q) (spare q)
    ∃ c : Circuit (q+q+(q+q+spare q)), c.length ≤ 384*nodes q+4*size q ∧
      ∀ v, run c (CountLayout.embed e v) = CountLayout.embed e (U v) := by
  intro U e
  obtain ⟨s,hs,he⟩ := cubic.choose_spec (q+1+q) (by omega)
  have ht : 2 + 57*ShearGatesWords.unitCost 1 (q+1+q) s ≤ nodes q := by
    unfold nodes
    omega
  obtain ⟨hf,hr⟩ := CountGate.action_cost (by omega) hq (b:=q) le_rfl hs (words q z)
  obtain ⟨a,ha,c,hc,hb⟩ := CountGate.compile (hf.mono ht) (hr.mono ht)
  obtain ⟨d,hd,h⟩ := CountLayout.pad U c (fun v => (hb v).1) e ha
  exact ⟨d,hd.trans_le hc,h⟩

theorem vacuum (κ : ℕ) (hκ : 2 ≤ κ) :
    ∃ d : Circuit (width κ), d.length ≤ occupationCost κ 0 + 2 ∧
      ‖run d (ket (zeroBits (width κ))) - signedState (2*κ) 0‖ ≤ vacuumErr κ := by
  simpa [vacuumErr,width] using fixed_occupation κ 0 hκ

theorem rotation (κ l : ℕ) (hκ : 2 ≤ κ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ c : Circuit (width κ+scratch κ), c.length ≤ rotationCost κ ∧ ∀ u ≤ l,
      ‖run c (clean (width κ) (scratch κ) (signedState (2*κ) u)) -
        z^u • clean (width κ) (scratch κ) (signedState (2*κ) u)‖ ≤ phaseErr κ l := by
  obtain ⟨c,hc,h⟩ := execute (2*κ) (by omega) z
  obtain ⟨d,hd,hv⟩ := vacuum κ hκ
  let e := CountLayout.append (width κ) (width κ) (spare (2*κ))
  let f := place e (CountErase.high (width κ) d)
  refine ⟨f ++ c ++ dagger f,?_,?_⟩
  · unfold f CountErase.high rotationCost
    rw [List.length_append,List.length_append,dagger_cost,place_length,place_length]
    omega
  intro u hu
  have he := CountCoordinates.phase (q:=2*κ) (by omega) hz (error _ hz) u l hu
  have hphase := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ bound κ l by unfold bound; positivity)).mp
    (he.trans (decay κ l))
  exact CountLayout.sandwich (z:=z^u) (by simp [hz]) _ c h d _ _
    (CountVacuum.signed_norm _ _ (by omega)) hv hphase

theorem erase (κ b : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (width κ+scratch κ+b), c.length ≤ cost κ b ∧ ∀ i : Bits b,
      ‖run c (branch i (clean (width κ) (scratch κ) (signedFamily κ b i))) -
        branch (zeroBits b) (clean (width κ) (scratch κ) (signedFamily κ b i))‖ ≤
        accuracy κ b := by
  have hδ : 0 ≤ phaseErr κ (2^b) := by
    have := positive_step κ
    unfold phaseErr vacuumErr bound
    positivity
  apply CountPhase.erase_occupation
    (fun i => clean (width κ) (scratch κ) (signedFamily κ b i)) hδ
  intro j
  obtain ⟨c,hc,h⟩ := rotation κ (2^b) hκ (z:=CountPhase.root j) (by simp [CountPhase.root])
  exact ⟨c,hc,fun i => h _ (BinaryQFT.number_lt i).le⟩

end FourierSchur.CountReadout

end
end

-- Shear Gates Decode
section

/-! # Final decoding in Lemma E.3

The physical circuit is run between an actual finite preparation and its
dagger. Approximation of that preparation is measured in the full ambient
space. The cell averages do not have to be normalized.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ShearGatesDecode

open scoped Matrix.Norms.L2Operator
open Model Matrix ShearGatesWords ShearGatesNumbers ShearGatesPhysical ShearGatesReference
open ShearGatesFactors ShearGatesTensor ShearGatesDecay ShearGates

variable {R : Type} [Fintype R] {n p m a l κ : ℕ} {B A c L δ : ℝ}

def lift (P : Circuit m) : Joint R m ≃ₗᵢ[ℂ] Joint R m :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : R => run P)

def sandwich (J S : Circuit m) := J ++ S ++ dagger J

theorem length (J S : Circuit m) :
    (sandwich J S).length = 2 * J.length + S.length := by
  rw [sandwich, append_cost, append_cost, dagger_cost]
  omega

theorem action (J S : Circuit m) (ψ : Joint R m) :
    lift (sandwich J S) ψ = (lift J).symm (lift S (lift J ψ)) := by
  apply PiLp.ext
  intro r
  change run (sandwich J S) (ψ r) = (run J).symm (run S (run J (ψ r)))
  rw [sandwich, run_append, run_append, run_dagger]

theorem recover (J S : Circuit m) (ψ φ Y Y' : Joint R m)
    (hi : ‖lift J ψ - Y‖ ≤ 2*δ) (ho : ‖lift J φ - Y'‖ ≤ 2*δ)
    (hs : ‖lift S Y - Y'‖ ≤ δ) :
    ‖lift (sandwich J S) ψ - φ‖ ≤ 5*δ := by
  rw [action, ← (lift J).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
  have h : ‖lift S (lift J ψ) - lift S Y‖ ≤ 2*δ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hi
  rw [norm_sub_rev] at ho
  apply (norm_sub_le_norm_sub_add_norm_sub _ (lift S Y) _).trans
  linarith [norm_sub_le_norm_sub_add_norm_sub (lift S Y) Y' (lift J φ)]

theorem factor_errors (J : Circuit (size n p (2*κ) + a))
    {ψ : Joint R (size n p (2*κ) + a)} {y z : Data R n p (2*κ)} {v : ArrayState n (2*κ)}
    (hi : lift J ψ = tensor a z v) (hz : ‖z‖ ≤ 1)
    (hy : ‖z - y‖ ≤ δ) (hv : ‖v - empty n (2*κ)‖ ≤ δ) :
    ‖lift J ψ - tensor a y (empty n (2*κ))‖ ≤ 2*δ := by
  rw [hi]
  exact tensor_bound a _ _ _ _ hz (empty_norm _ _) hy hv

theorem execute {F U : Block n p → Mat n} {S : Circuit (size n p (2*κ) + a)}
    (hS : Bennett.BothWays S (bitPerm F (2*κ)))
    (hn : 1 ≤ n) (hk : 2 ≤ κ) (hl : l ≤ n^2) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ Real.exp (c*L)) (hb : slope A c * L ≤ (κ:ℝ))
    {s : Finset (Levels n)} (hs : EmptyAux s) (hd : ∀ u ∈ s, ∑ i, u i ≤ l)
    (α : R → Block n p → ℂ) (hα : ∑ r, ∑ h, ‖α r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1)
    (hu : ∀ r h, α r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ)
    (hf : ∀ r h, α r h ≠ 0 → ‖F h - U h‖ ≤ Grid.spacing (2^(2*κ)) ^ 2)
    (J : Circuit (size n p (2*κ) + a)) (ψ φ : Joint R (size n p (2*κ) + a))
    (hi : ‖lift J ψ - tensor a (data (2*κ) s α x) (empty n (2*κ))‖ ≤ 2*(Real.exp (-A*L)/5))
    (ho : ‖lift J φ - tensor a (desired (2*κ) s α x U) (empty n (2*κ))‖ ≤ 2*(Real.exp (-A*L)/5)) :
    ‖lift (sandwich J S) ψ - φ‖ ≤ Real.exp (-A*L) := by
  refine (recover J S ψ φ _ _ hi ho ?_).trans (by linarith)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  refine le_trans ?_ (exponential hn hl hL ha hb)
  have he := reference (by omega) F U hS s hd α hα x hx hu hf
  refine le_trans (le_of_eq ?_) he
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [PiLp.sub_apply]
  change ‖run S (tensor a (data (2*κ) s α x) (empty n (2*κ)) r) - _‖ ^ 2 = _
  rw [pack_input hs, pack_output hs α x U hu]

open ShearGatesBudget ShearGatesAccuracy ShearGatesHorner

/-- The same shear list works for every promised control and all choices
of preparation meeting the local input and output approximation bounds. -/
theorem lemma_E_3 {τ : ℝ} (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
    ∃ a : ℕ, (a:ℝ) ≤ budget K τ n p κ ∧
    ∃ S : Circuit (size n p (2*κ) + a), (S.length:ℝ) ≤ budget K τ n p κ ∧
    Bennett.BothWays S (bitPerm (control (n:=n) (p:=p) κ d (work p κ d)) (2*κ)) ∧
    ∀ (R : Type) [Fintype R] (A c L : ℝ) (l : ℕ), l ≤ n^2 → 1 ≤ L →
      (n:ℝ) ≤ Real.exp (c*L) → slope A c * L ≤ (κ:ℝ) →
    ∀ s : Finset (Levels n), EmptyAux s → (∀ u ∈ s, ∑ i, u i ≤ l) →
    ∀ α : R → Block n p → ℂ, (∑ r, ∑ h, ‖α r h‖^2 = 1) →
    ∀ x : R → Block n p → Levels n → ℂ,
      (∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) →
      (∀ r h, α r h ≠ 0 → IsSelfAdjoint (decode d h) ∧ ‖decode d h‖ ≤ 1) →
    ∀ (J : Circuit (size n p (2*κ) + a)) (ψ φ : Joint R (size n p (2*κ) + a)),
      ‖lift J ψ - tensor a (data (2*κ) s α x) (empty n (2*κ))‖ ≤ 2*(Real.exp (-A*L)/5) →
      ‖lift J φ - tensor a (desired (2*κ) s α x (target d)) (empty n (2*κ))‖ ≤
        2*(Real.exp (-A*L)/5) →
      ((sandwich J S).length:ℝ) ≤ 2*J.length + budget K τ n p κ ∧
      ‖lift (sandwich J S) ψ - φ‖ ≤ Real.exp (-A*L) := by
  obtain ⟨K,hK,h⟩ := with_exponential hτ
  refine ⟨K,hK,fun n p κ d hn hp hk hd => ?_⟩
  obtain ⟨a,hw,S,hcost,_,hS,_⟩ := h n p κ d hn hp hk hd
  refine ⟨a,hw,S,hcost,hS,?_⟩
  intro R _ A c L l hl hL ha hb s hs hu α hα x hx hh J ψ φ hi ho
  have : NeZero n := ⟨by omega⟩
  have ht : precision κ d + 3 ≤ work p κ d := by unfold work; omega
  have he (r : R) (z : Block n p) (hz : α r z ≠ 0) :=
    control_error ht z (hh r z hz).1 (hh r z hz).2
  constructor
  · rw [length]
    push_cast
    linarith
  · exact execute (U:=target d) hS hn hk hl hL ha hb hs hu α hα x hx
      (fun r z hz => (he r z hz).1)
      (fun r z hz => (he r z hz).2.trans (ShearGatesTaylor.halfwidth κ)) J ψ φ hi ho

end FourierSchur.ShearGatesDecode

end
end

-- C Two Accuracy
section

/-! # Precision and prefix dependence of Algorithm C.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoAccuracy
open CTwoBase CTwoOutput CTwoSystem CTwoStability
open CTwoRound (Kernel)
variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem loss (hl : 0 < L) :
    ((2:ℝ)^(12*L+1))⁻¹ + (2/((scale L)^2)^4 + 1/((2:ℝ)^L)^20)
      ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by
  let N := (2:ℝ)^L
  have hn : 2 ≤ N := le_self_pow₀ (by norm_num) hl.ne'
  have hp : 0 < N := by linarith
  have hb : N^20 ≤ ((scale L)^2)^4 := by
    unfold N scale
    simp only [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith
  have hw : (2:ℝ)^(12*L+1) = N^12 * 2 := by rw [pow_succ, Nat.mul_comm 12, pow_mul]
  rw [hw,inv_pow]
  refine (add_le_add le_rfl (add_le_add
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) hb) le_rfl)).trans ?_
  change (N^12*2)⁻¹ + (2/N^20 + 1/N^20) ≤ (N^12)⁻¹
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 8
  field_simp
  linarith

theorem clip {x q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |min 1 (max 0 x) - q| ≤ |x-q| := by
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,min_eq_right zero_le_one,abs_of_nonpos (by linarith : 0-q ≤ 0),
      abs_of_nonpos (by linarith : x-q ≤ 0)]
    linarith
  rw [max_eq_right h]
  rcases le_total x 1 with hx|hx
  · rw [min_eq_right hx]
  · rw [min_eq_left hx,abs_of_nonneg (by linarith : 0 ≤ 1-q),
      abs_of_nonneg (by linarith : 0 ≤ x-q)]
    linarith

variable (K : Kernel ι (precision L)) (T : Data m ι (precision L))

theorem accuracy (h : Stable (band T) L) (hs : Size m ι L) (p : Fin m → Bool)
    (i : Fin m) (a b : ι) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ho : |output (band T) p i a b - q| ≤ 1/((2:ℝ)^L)^20) :
    |COneFlow.val (guess K T p L a b i) - q| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by
  obtain ⟨hu,hc⟩ := solve K T p h hs i
  let r := (center K T p i)⁻¹ a b / 2
  have he : |COneFlow.val (guess K T p L a b i) - min 1 (max 0 r)| ≤ ((2:ℝ)^(12*L+1))⁻¹ :=
    K.finish_error (diag T i none) (corr K T p false i) (corr K T p true i) hu L a b
  refine le_trans (abs_sub_le _ (min 1 (max 0 r)) _) (le_trans (add_le_add he ?_) (loss hs.pos))
  refine (clip hq hq').trans ?_
  exact (abs_sub_le _ (output (band T) p i a b) _).trans (add_le_add (hc a b) ho)

theorem causal (d : Bool) (p q : Fin m → Bool) (k : ℕ)
    (ha : ∀ j : Fin m, j.val < k → d = false → p j = q j) :
    run K T p d k = run K T q d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := ih (fun j hj => ha j (by omega))
    rw [run,run,he]
    by_cases h : k+1 < m
    · have ht : select d p (pos d ⟨k,by omega⟩) = select d q (pos d ⟨k,by omega⟩) := by
        cases d
        · exact congrArg some (ha ⟨k,by omega⟩ (by simp) rfl)
        · rfl
      simp only [dif_pos h,ht]
    · simp only [dif_neg h]

theorem guess_prefix (p q : Fin m → Bool) (i : Fin m) (a b : ι)
    (ha : ∀ j, j < i → p j = q j) :
    guess K T p L a b i = guess K T q L a b i := by
  have hx := causal K T false p q (pos false i).val (fun j hj _ => ha j hj)
  have hy := causal K T true p q (pos true i).val (fun _ _ h => by contradiction)
  rw [guess,guess,corr,corr,corr,corr,hx,hy]

end FourierSchur.CTwoAccuracy

end
end

-- C Build Output
section

/-! C.4. The actual inverse entries return the required conditional probabilities. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildOutput
open Interpolation CFourKernel CFourPrincipal CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer
open CBuildBase CBuildModel CBuildBand
variable {m L : ℕ} (A : Sites m L) (f : Weights m L)

local instance (J : Finset (Fin m)) (L : ℕ) : DecidableEq (CFour.Vars J L) :=
  CFour.blockDecEq J (Memory J L)

theorem inverse_block (J : Finset (Fin m)) (hf : Valid A f) (h : Interval J)
    (p : Bits m) (U : Finset (Fin m)) (i j : J) (b : Bool) :
    (matrix A f J p U)⁻¹ (.inr (.inl (i,b))) (.inl j) =
    (rowsOn J (output A f) * (restricted (selected p U (output A f)) J)⁻¹) (i,b) j := by
  have hM := (interval_bound A f J hf h p U).1
  have hB := (CFourResolvent.resolvent A.geom A.large A.count
    (entry_error A (approx A f hf)) p U J).1
  have eq := congrArg (fun T : Matrix (CFour.Vars J L) J ℝ =>
    (matrix A f J p U)⁻¹ * T * (restricted (selected p U (output A f)) J)⁻¹)
    (column_equations A f J hf h p U)
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hM,Matrix.one_mul,
    Matrix.mul_assoc,fromRows_mul,fromRows_mul,fromRows_mul,
    Matrix.mul_nonsing_inv _ hB,Matrix.zero_mul] at eq
  have hh := congrFun (congrFun eq (.inr (.inl (i,b)))) j
  rw [fromRows_apply_inr,fromRows_apply_inl,eq_comm,Matrix.mul_apply] at hh
  simpa [Fintype.sum_sum_type,Matrix.one_apply] using hh

def whole : (↑(univ : Finset (Fin m))) ≃ Fin m where
  toFun := (·.val)
  invFun i := ⟨i,mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem whole_mul (T : Output m) (M : Matrix (Fin m) (Fin m) ℝ)
    (h : IsUnit (restricted M univ).det) :
    rowsOn univ T * (restricted M univ)⁻¹ = rowsOn univ (T * M⁻¹) := by
  have he := (CBuildBlank.unlayout whole (M := M) (D := restricted M univ) rfl h).2
  rw [← he]
  exact submatrix_mul_equiv T M⁻¹ (fun i : Out univ => (i.1.val,i.2)) whole whole

theorem pointwise {X Y : Type} [Fintype X] [Fintype Y] {B : ℝ} {M : Matrix X Y ℝ} (h : EuclideanLE M B) (i : X) (j : Y) :
    |M i j| ≤ B := by
  let v : Y → ℝ := Pi.single j 1
  have he : ∑ x, v x ^ 2 = 1 := by
    rw [sum_eq_single j]
    · simp [v]
    · exact fun x _ hx => by simp [v,Pi.single_eq_of_ne hx]
    · simp
  have hm : (M *ᵥ v) i = M i j := by simp [v,mulVec,dotProduct,Pi.single_apply]
  have hz := (Finset.single_le_sum (f := fun x => (M *ᵥ v) x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h.2 v)
  rw [he,mul_one,hm] at hz
  exact le_of_sq_le_sq (by rwa [sq_abs]) h.1

theorem accuracy (hf : Valid A f) (p : Bits m) (i : Fin m) :
    |CTwoSystem.output (band A f) p i (u false) v -
      estimate A.x (size L) p (Ioi i) i| ≤ 1/(size L)^20 := by
  let j : (↑(univ : Finset (Fin m))) := ⟨i,mem_univ _⟩
  have he : insert i (Ioi i) = Ici i := by ext k; simp
  have hn : Interval (univ : Finset (Fin m)) := fun _ _ _ _ _ _ _ => mem_univ _
  have hM := (interval_bound A f univ hf hn p (Ici i)).1
  have hh := pointwise (CFourResolvent.resolvent A.geom A.large A.count
    (entry_error A (approx A f hf)) p (Ici i) univ).2.2 (j,false) j
  have hd := (principal_norm A.geom (by linarith [A.count]) p (Ici i) univ).1
  rw [Matrix.sub_apply,whole_mul _ _ hd,← inverse_block A f univ hf hn] at hh
  rw [CTwoSystem.output,estimate,he,layout,(CBuildBlank.rearrange_inv (fiber univ) hM).2,
    submatrix_apply,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hh

end FourierSchur.CBuildOutput

end
end

-- C Build Power Core
section

/-! # C.4. Exact powers and translated dyadic arguments -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildPower

open FourierSchur.Interpolation FourierSchur.CBuildBase FourierSchur.CBuildFixed
open FourierSchur.CFourKernel FourierSchur.CFourNumeric FourierSchur.CFourCoeff
open FourierSchur.CFourSlots
open FourierSchur.ElementaryFixed (val val_int ofNatWord)

variable {L : ℕ}

def site (L : ℕ) (t : Tick L) : SiteInfo L :=
  (t,fun a => BitVec.ofNat _ (t.toNat ^ a.val))

theorem site_eq (t : Tick L) (ht : t.toNat ≤ 2^L) (a : Deg L) :
    ((site L t).2 a).toNat = t.toNat ^ a.val := by
  have ha : a.val ≤ 100*L := Nat.le_of_lt_succ a.isLt
  have hb : t.toNat ^ a.val < 2^(500*L^2+2) := by
    refine (Nat.pow_le_pow_left ht _).trans_lt ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hb)

def numerator (L : ℕ) : ℤ := (2^(L*12)-1)*2^(p L - (L*12+1))

def offset (L : ℕ) (c b : Bool) : Scalar L :=
  BitVec.ofInt _ (if c = b then numerator L else -numerator L)

theorem numerator_eq (h : 1 ≤ L) :
    (numerator L : ℝ)/2^(p L) = shiftScale (size L) := by
  have hd : L*12+1 ≤ p L := by unfold p; nlinarith
  have he : (2:ℝ)^(p L) = 2^(p L - (L*12+1)) * 2^(L*12) * 2 := by
    rw [← pow_add,← pow_succ,show p L - (L*12+1)+L*12+1 = p L by omega]
  unfold numerator shiftScale size
  push_cast
  rw [he,← pow_mul]
  field_simp

theorem offset_eq (h : 1 ≤ L) (c b : Bool) :
    val (offset L c b) = scale L c * signed 1 b := by
  have he : ((if c = b then numerator L else -numerator L : ℤ):ℝ)/2^(p L) =
      scale L c * signed 1 b := by
    cases c <;> cases b <;> simp [scale,signed,neg_div,numerator_eq h]
  rw [offset,val_int,he]
  rw [he,abs_mul,show |signed 1 b| = 1 by cases b <;> norm_num [signed],mul_one]
  have hN : 2 ≤ size L := by
    simpa only [pow_one,size] using pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) h
  exact (scale_bound hN c).trans (by linarith [one_le_pow₀ (n:=p L) (by norm_num : 1 ≤ (2:ℝ))])

abbrev Input (L : ℕ) := SiteInfo L × SlotState L

def bottom (L : ℕ) (s : Code L) (x : Input L) : Scalar L :=
  ofNatWord (p L) (CBuildCell.base L (x.1.1,(x.2 s).2.1))

def units (L : ℕ) (s : Code L) (x : Input L) (a : Deg L) : Scalar L :=
  if s = none then 0 else if (x.2 s).1 then ofNatWord (p L) ((x.2 s).2.2 a) else 0

def args (L : ℕ) (δ : Scalar L) (s : Code L) (x : Input L) : evalInput L :=
  (bottom L s x,ofNatWord (p L) x.1.1 + δ - bottom L s x,units L s x)

def evalArgs (L : ℕ) (c b : Bool) (s : Code L) : Input L → evalInput L :=
  args L (offset L c b) s

def evalZero (L : ℕ) (_b : Bool) (s : Code L) : Input L → evalInput L :=
  args L 0 s

theorem tick_le (h : 1 ≤ L) : L+2 ≤ p L := by unfold p; nlinarith

theorem power_le (h : 1 ≤ L) : 500*L^2+2 ≤ p L := by unfold p; nlinarith

end FourierSchur.CBuildPower

end
end

-- C Build Scan Route
section

/-! # C.4. Dynamic representatives compute the canonical transport routing -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff Finset
open scoped Classical

variable {m L : ℕ} {A : Sites m L} {b : Bool} {i j k : Fin m} {s t : Code L}
variable {q : SlotState L}

theorem tile_eq {p z : Tick L} {u v : ℕ} (hp : p.toNat = u) (hz : z.toNat = v)
    (hj : v < u) (hi : u ≤ 2^L) (s : Code L) :
    tile L (p,z) s = decide (s = code L u v hj hi) := by
  subst u v
  rcases s with _ | ⟨e,a⟩
  · simp [tile,code]
  · apply Bool.eq_iff_iff.mpr
    simp only [tile,Bool.and_eq_true,decide_eq_true_eq,code,
      Option.some.injEq,Prod.mk.injEq,Fin.ext_iff]
    have h := Interpolation.slot_bound hj hi
    dsimp only at h
    constructor
    · rintro ⟨he,h'⟩
      rw [he] at h'
      exact ⟨he,by omega⟩
    · rintro ⟨he,h'⟩
      rw [he]
      exact ⟨rfl,by omega⟩

theorem route_good (z : SiteInfo L) (h : Good A b j q) (hij : rank b j < rank b i)
    (hz : z.1.toNat = A.tick b i) (s t : Code L) :
    route L (q,z) s t = decide (t = send A b i j s) := by
  obtain ⟨k,hk,he,hk'⟩ := h.witness s
  have hki := hk.trans_lt hij
  have hn : i ≠ j := by intro he; subst i; exact lt_irrefl _ hij
  have hsend : send A b i j s = slot A b i k := by
    split at hk'
    · exact (congrArg (send A b i j) hk'.symm).trans (send_slot A hk hij.le)
    · next h0 =>
      have hm : ¬∃ l, rank b l ≤ rank b j ∧ slot A b j l = s := by
        rintro ⟨l,hl⟩
        exact h0 ((h.active s).mpr ⟨l,mem_bucket.mpr hl⟩)
      rw [send,if_neg hn,rep,dif_neg hm,hk']
  rw [hsend,slot,dif_pos hki]
  exact tile_eq hz he.symm ((A.monotone b i k).mpr hki) (A.cap b i) t

theorem hit_iff (z : SiteInfo L) (h : Good A b j q) (hij : rank b j < rank b i)
    (hz : z.1.toNat = A.tick b i) (s t : Code L) :
    hit L (q,z) t s = true ↔ ∃ k ∈ bucket A b j s, slot A b i k = t := by
  rw [hit,Bool.and_eq_true,route_good z h hij hz,decide_eq_true_eq]
  change (q s).1 = true ∧ _ ↔ _
  rw [h.active]
  have he (k : Fin m) (hk : k ∈ bucket A b j s) : send A b i j s = slot A b i k := by
    obtain ⟨hk,hk'⟩ := mem_bucket.mp hk
    rw [← hk',send_slot A hk hij.le]
  constructor
  · rintro ⟨⟨k,hk⟩,h'⟩
    exact ⟨k,hk,(he k hk).symm.trans h'.symm⟩
  · rintro ⟨k,hk,h'⟩
    exact ⟨⟨k,hk⟩,(h'.symm.trans (he k hk).symm)⟩

theorem hit_slot (z : SiteInfo L) (h : Good A b j q) (hij : rank b j < rank b i)
    (hz : z.1.toNat = A.tick b i) (t : Code L) (hk : k ∈ bucket A b j s) :
    hit L (q,z) t s = true ↔ slot A b i k = t := by
  rw [hit_iff z h hij hz]
  constructor
  · rintro ⟨l,hl,hl'⟩
    obtain ⟨hk,hk'⟩ := mem_bucket.mp hk
    obtain ⟨hl,hel⟩ := mem_bucket.mp hl
    exact (coalesce A hk hl hij.le (hk'.trans hel.symm)).trans hl'
  · exact fun he => ⟨k,hk,he⟩

theorem pick_spec (x : Input L) (t : Code L) (l : List (Code L)) :
    ((∀ s ∈ l, hit L x t s = false) ∧ pick L x t l = (false,x.2.1)) ∨
      ∃ s ∈ l, hit L x t s = true ∧ pick L x t l = (true,(x.1 s).2.1) := by
  induction l with
  | nil => left; simp [pick]
  | cons s l ih =>
    by_cases hs : hit L x t s = true
    · exact Or.inr ⟨s,by simp,hs,by rw [pick,if_pos hs]⟩
    rw [pick,if_neg hs]
    rcases ih with ⟨hh,h'⟩ | ⟨u,hu,he,h'⟩
    · exact Or.inl ⟨fun i hi => (List.mem_cons.mp hi).elim
        (fun e => by subst i; exact Bool.eq_false_iff.mpr hs) (hh i),h'⟩
    · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,he,h'⟩

end FourierSchur.CBuildScan

end
end

-- C Two Euclidean
section

/-! # C.2. Euclidean resolvent bounds for all perturbed intervals -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.Operator Ring
namespace FourierSchur.CTwoEuclidean
open CTwoSystem CTwoStability CTwoStorage CFourPrincipal Interpolation Matrix
variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def error (L : ℕ) := scale L * (2 * ((2:ℝ)^precision L)⁻¹)

theorem small (hL : 0 < L) : scale L^2 * error L ≤ 1/2 := by
  let B := scale L^2
  have hb : 2 ≤ B := by unfold B; nlinarith [scale_ge hL]
  have bp : 0 < B := by linarith
  refine (mul_le_mul_of_nonneg_left (perturb_budget hL) bp.le).trans ?_
  change B * (2 / B^6) ≤ 1/2
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), pow_succ' B 5]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb 5
  nlinarith [mul_le_mul_of_nonneg_left h bp.le]

theorem cost (hL : 0 < L) :
    scale L * (2 * (scale L ^ 2)^2 * error L) ≤ 4/(scale L ^ 2)^4 := by
  have h : scale L ^ 14 ≤ (2:ℝ)^precision L := by
    unfold scale precision
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : 0 < scale L := by linarith [scale_ge hL]
  unfold error
  field_simp
  linarith

theorem bounds {A : Band m ι} (h : Stable A L) (hs : Size m ι L) (p : Fin m → Bool)
    (U J : Finset (Fin m)) (hJ : CFourRoute.Interval J) {E : Fin m → Block ι} (he : Small L E J) :
    let H := full A p U J
    let P := perturbed A p U J E
    let B := scale L ^ 2
    EuclideanLE H B ∧ EuclideanLE H⁻¹ B ∧ EuclideanLE (adjust J E) (2/B^6) ∧
      IsUnit P.det ∧ EuclideanLE P⁻¹ (2*B) ∧ EuclideanLE (P⁻¹ - H⁻¹) (4/B^4) := by
  have hc := card_interval hs J
  have hn : 0 ≤ scale L := by linarith [scale_ge hs.pos]
  have hB : 2 ≤ scale L ^ 2 := by nlinarith [scale_ge hs.pos]
  obtain ⟨hu,ha,hb⟩ := h.bound p U J hJ
  have he' : ∀ i j, |adjust J E i j| ≤ 2 * ((2:ℝ) ^ precision L)⁻¹ := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp only [adjust,of_apply]
    split
    · exact he _ i.property _ _
    · rw [abs_zero]
      positivity
  have hd : ‖adjust J E‖ ≤ error L := norm_bound hn (by positivity) hc he'
  have hi : ‖(full A p U J)⁻¹ʳ‖ ≤ scale L ^ 2 := by
    rw [← nonsing_inv_eq_ringInverse,sq]
    exact norm_bound hn hn hc hb
  obtain ⟨hu',_,hr⟩ := perturb_inverse ((isUnit_iff_isUnit_det _).mpr hu) hi hd (small hs.pos)
  rw [← nonsing_inv_eq_ringInverse,← nonsing_inv_eq_ringInverse] at hr
  have h₀ : EuclideanLE (full A p U J) (scale L^2) := by
    rw [sq]
    exact euclidean_of_entries hn hc hc hn ha
  have h₁ : EuclideanLE (full A p U J)⁻¹ (scale L^2) := by
    rw [sq]
    exact euclidean_of_entries hn hc hc hn hb
  have h₂ := enlarge (euclidean_of_entries hn hc hc (by positivity) he') (perturb_budget hs.pos)
  have h₃ := enlarge (euclidean_of_entries hn hc hc ((norm_nonneg _).trans hr)
    (entry_bound _ hr)) (cost hs.pos)
  refine ⟨h₀,h₁,h₂,(isUnit_iff_isUnit_det _).mp hu',?_,h₃⟩
  have hb' := (invertible h hs p U J hJ he).2.2
  have hr' : 4/(scale L^2)^4 ≤ scale L := by
    have hp : 0 < scale L := by linarith [scale_ge hs.pos]
    rw [div_le_iff₀ (by positivity)]
    have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 4
    nlinarith [mul_le_mul_of_nonneg_left hx hp.le,scale_ge hs.pos]
  have hq : ∀ i j, |(perturbed A p U J E)⁻¹ i j| ≤ 2*scale L := by
    intro i j
    have ht := abs_sub_le ((perturbed A p U J E)⁻¹ i j) ((full A p U J)⁻¹ i j) 0
    rw [sub_zero,sub_zero] at ht
    refine ht.trans ?_
    exact (add_le_add ((hb' i j).trans hr') (hb i j)).trans (by linarith)
  rw [show 2*scale L^2 = scale L * (2*scale L) by ring]
  exact euclidean_of_entries hn hc hc (by positivity) hq

end FourierSchur.CTwoEuclidean

end
end
