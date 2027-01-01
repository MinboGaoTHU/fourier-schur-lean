import FourierSchur.PulseGeneration.PathSwitch

-- Digital Pulse Edge TM Path Accept
section

/-! The cutoff test handles threshold 2^m without truncating its high bit. The selected branch is the first zero in the selector bank. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Coins
variable {d i κ : ℕ}

def ends (s d i : ℕ) := meet (leading s d i) (neg (bit (s+i)))
def under (t m k : ℕ) := either (const (k.testBit m)) (less m (bus t) (known k))

theorem ends_good (h : s+d ≤ n) (hi : i < d) : Good n (ends s d i) :=
  (leading_good h _).meet (atom (by omega)).neg

theorem under_good (h : t+m ≤ n) (k : ℕ) : Good n (under t m k) :=
  (constant _).either ((bus_good h).less (known_good _))

theorem ends_ok {u : Bits d} (h : Located x s u) (hi : i < d) :
    (ends s d i).test x = true ↔ cut u = i := by
  change ((leading s d i).test x && !(x (s+i))) = true ↔ _
  rw [Bool.and_eq_true,leading_ok h hi.le,h ⟨i,hi⟩,Bool.not_eq_true']
  constructor
  · rintro ⟨hle,hz⟩
    exact Nat.le_antisymm (le_of_not_gt fun he =>
      Bool.false_ne_true (hz.symm.trans (before u ⟨i,hi⟩ he))) hle
  intro he
  exact ⟨he.ge,((cut_eq u ⟨i,hi⟩).mp he).2⟩

theorem under_ok {r : Fin (2^m)} (h : Reads x t m r.val) (hk : k ≤ 2^m) :
    (under t m k).test x = true ↔ r.val < k := by
  rw [under,either_eq]
  rcases hk.eq_or_lt with he | he
  · subst k
    simp [const,r.isLt]
  have hv : value (known k) m x = k :=
    (value_binary (B:=known k) (m:=m) (x:=x) (fun _ _ => rfl)).trans (Nat.mod_eq_of_lt he)
  have hz : k.testBit m = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt he]
    rfl
  simp [const,less,hz,bus_value h r.isLt,hv]

variable {S D K : ℕ → ℕ}

theorem ends_fast (hs : Fast S) (hd : Fast D) (hk : Fast K) :
    Printable (fun q => ends (S q) (D q) (K q)) :=
  (leading_fast hs hd hk fast_id).meet (print_bit (nplus hs hk)).neg

theorem under_fast (hs : Fast S) (hd : Fast D) (hk : Fast K) :
    Printable (fun q => under (S q) (D q) (K q)) :=
  (print_const (bit_fast.comp (hk.pair hd))).either
    (Readable.less (A:=fun q => bus (S q)) (B:=fun q => known (K q))
      (bus_print hs) (known_print hk) hd)

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Perm
section

/-! First split the scratch suffix of each row, then its count and payload.
The physical addresses only use the three widths and the number of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupRows
open Model NandCompiler
open BitCircuit (code)
open DigitalPulse.Arithmetic (Input)
open RoutingRecord (Word)
open PulseRoute (Source bank widthN packed)
open PulseSlot (Row Slice mark cap_letters cap_count ofPacked)
open PulseSparse (Requests)
open RowMove.Hold (rest tail)
open RowMove.Field (order letters label)
open scoped Classical
variable {p k K w m d r b κ τ : ℕ}

open Control
open Hot (rows)
open GridTensorCore (read read_at state)
open GroupFlat (slots glue lens words value)
open ClockLift (Stripe.split Stripe.merge)
open PulseRoutePlace (transport transport_apply transport_ket)
variable {N i t n a : ℕ}

open ClockLift.Stripe (first last addr addr_eq)
variable {g u v : ℕ}

def sort (g u v : ℕ) : Fin (g*(u+v)) ≃ Fin (g*(u+v)) :=
  (ClockLift.Stripe.merge g u v).trans (finCongr (Nat.mul_add g u v).symm)

def arrange (g u v t : ℕ) (e : u+v+t = N) : Fin (g*N) ≃ Fin (g*N) :=
  (ClockLift.Stripe.split g (u+v) t e.symm).trans
    ((RowMove.combine (sort g u v) (Equiv.refl _)).trans
      (finCongr ((Nat.mul_add _ _ _).symm.trans (congrArg (g*·) e))))

def perm (g : ℕ) (h : u+v ≤ N) : Fin (g*N) ≃ Fin (g*N) :=
  arrange g u v (N-(u+v)) (Nat.add_sub_of_le h)

theorem at_left (t : ℕ) (j : Fin g) (i : Fin (u+v)) :
    (perm g (Nat.le_add_right (u+v) t)
      (rows g (u+v+t) ⟨j,left (u+v) t i⟩)).val =
    (ClockLift.Stripe.merge g u v (rows g (u+v) ⟨j,i⟩)).val := by
  have he : (u+v+t)-(u+v) = t := Nat.add_sub_cancel_left _ _
  have eq : perm g (Nat.le_add_right (u+v) t) = arrange g u v t rfl := by
    unfold perm
    exact congrArg (fun s : {s : ℕ // u+v+s = u+v+t} => arrange g u v s s.property)
      (show (⟨_,Nat.add_sub_of_le (Nat.le_add_right (u+v) t)⟩ : {s : ℕ // u+v+s = u+v+t}) =
        ⟨t,rfl⟩ from Subtype.ext he)
  rw [eq]
  change (RowMove.combine (sort g u v) (Equiv.refl (Fin (g*t)))
      (ClockLift.Stripe.merge g (u+v) t (rows g (u+v+t) ⟨j,left (u+v) t i⟩))).val = _
  rw [first,RowMove.combine,left,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem at_right (u v : ℕ) (j : Fin g) (i : Fin t) :
    (perm g (Nat.le_add_right (u+v) t)
      (rows g (u+v+t) ⟨j,right (u+v) t i⟩)).val =
    g*(u+v) + (rows g t ⟨j,i⟩).val := by
  have he : (u+v+t)-(u+v) = t := Nat.add_sub_cancel_left _ _
  have eq : perm g (Nat.le_add_right (u+v) t) = arrange g u v t rfl := by
    unfold perm
    exact congrArg (fun s : {s : ℕ // u+v+s = u+v+t} => arrange g u v s s.property)
      (show (⟨_,Nat.add_sub_of_le (Nat.le_add_right (u+v) t)⟩ : {s : ℕ // u+v+s = u+v+t}) =
        ⟨t,rfl⟩ from Subtype.ext he)
  rw [eq]
  change (RowMove.combine (sort g u v) (Equiv.refl (Fin (g*t)))
      (ClockLift.Stripe.merge g (u+v) t (rows g (u+v+t) ⟨j,right (u+v) t i⟩))).val = _
  rw [ClockLift.Stripe.last,RowMove.combine,right,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Digital Pulse Edge TM Path Filter
section

/-! One rejection bit accounts for all truncation, all factorial thresholds and the word-length predicate. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Coins
variable {d i κ : ℕ}

def choice (s d κ i : ℕ) :=
  meet (ends s d i) (under (s+d) (fraction κ) (stop κ (min i (d-1))))

def reject (s d κ : ℕ) (E : Expr) :=
  neg (meet (either E (neg (bit s))) (someOf d (choice s d κ)))

def keep (κ d : ℕ) (f : Bool) (i r : ℕ) :=
  i < d ∧ (f = true ∨ i = 0) ∧ r < stop κ i

theorem invariant (s d κ i : ℕ) : (choice s d κ i).cost = (choice s d κ 0).cost := by
  simp only [choice,ends,leading_cost,under,neg,bit,either,meet,less,bus,known,const]

theorem reject_good (h : s+(d+fraction κ) ≤ n) (hd : 0 < d) (he : Good n E) :
    Good n (reject s d κ E) := by
  apply Good.neg
  apply Good.meet (he.either (atom (by omega)).neg)
  refine Good.someOf (m:=d) (F:=choice s d κ) ?_ (fun j _ => invariant s d κ j)
  intro i hi
  exact (ends_good (s:=s) (n:=n) (by omega) hi).meet
    (under_good (t:=s+d) (m:=fraction κ) (by omega) (stop κ (min i (d-1))))

theorem reject_ok {u : Bits d} (h : Located x s u) (hd : 0 < d)
    {r : Fin (2^fraction κ)} (hr : Reads x (s+d) (fraction κ) r.val) :
    (reject s d κ E).test x = false ↔ keep κ d (E.test x) (cut u) r.val := by
  have hx : x s = false ↔ cut u = 0 := by
    have ht := h ⟨0,hd⟩
    rw [Nat.add_zero] at ht
    rw [ht,cut_eq u ⟨0,hd⟩]
    simp
  have hi : (someOf d (choice s d κ)).test x = true ↔ cut u < d ∧ r.val < stop κ (cut u) := by
    rw [some_test]
    constructor
    · rintro ⟨i,hi,ha⟩
      obtain ⟨he,hl⟩ := Bool.and_eq_true _ _ |>.mp ha
      rw [(ends_ok h hi).mp he]
      refine ⟨hi,?_⟩
      have hz := (under_ok (r:=r) hr (stop_le κ (min i (d-1)))).mp hl
      rwa [min_eq_left (by omega : i ≤ d-1)] at hz
    rintro ⟨hc,hr'⟩
    refine ⟨cut u,hc,(Bool.and_eq_true _ _).mpr ⟨(ends_ok h hc).mpr rfl,?_⟩⟩
    apply (under_ok (r:=r) hr (stop_le κ (min (cut u) (d-1)))).mpr
    rwa [min_eq_left (by omega : cut u ≤ d-1)]
  change (!((either E (neg (bit s))).test x && _)) = false ↔ _
  rw [Bool.not_eq_false',Bool.and_eq_true,either_eq,Bool.or_eq_true,hi]
  change (_ ∨ (!x s) = true) ∧ _ ↔ _
  rw [Bool.not_eq_true',hx,keep]
  tauto

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Padded
section

/-! Every legitimate and unused request appears in the generated flat
buffer as one padded row, with its carry and matrix workspace zero. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupRows
open Model NandCompiler
open BitCircuit (code)
open DigitalPulse.Arithmetic (Input)
open RoutingRecord (Word)
open PulseRoute (Source bank widthN packed)
open PulseSlot (Row Slice mark cap_letters cap_count ofPacked)
open PulseSparse (Requests)
open RowMove.Hold (rest tail)
open RowMove.Field (order letters label)
open scoped Classical
variable {p k K w m d r b κ τ : ℕ}

open Control
open Hot (rows)
open GridTensorCore (read read_at state)
open GroupFlat (slots glue lens words value)
open ClockLift (Stripe.split Stripe.merge)
open PulseRoutePlace (transport transport_apply transport_ket)
variable {N i t n a : ℕ}

open ClockLift.Stripe (first last addr addr_eq)
variable {g u v : ℕ}

def data (b N : ℕ) (q : Requests p m) (x : Source p w k) : Bits (m*N) :=
  fun i => slots (b^2) q x i.val

theorem read_data (h : field k m w b ≤ N) (q : Requests p m) (x : Source p w k)
    (j : Fin m) :
    read (rows m N) (data b N q x ∘ perm m h) j =
    PulseSlot.padInput h (bits (w:=w) (b:=b) ((bank (b^2) q x).2 j)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  apply bits_ext
  · intro i
    rw [read_at,Function.comp_apply,data,at_left]
    rw [PulseSlot.padInput,dif_pos (show (left (field k m w b) t i).val < _ from i.isLt)]
    change slots (b^2) q x _ = bits (w:=w) (b:=b) ((bank (b^2) q x).2 j) i
    obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin (count k m) ⊕ Fin (b^2*digit w) ≃ _).surjective i
    cases a with
    | inl i =>
      erw [first,bits,join_left]
      exact len_at _ _ _ _ _
    | inr i =>
      erw [ClockLift.Stripe.last,bits,join_right]
      exact data_at _ _ _ _ _
  intro i
  rw [read_at,Function.comp_apply,data,at_right]
  rw [PulseSlot.padInput,dif_neg (show ¬ (right (field k m w b) t i).val < _ from
    Nat.not_lt_of_ge (Nat.le_add_right _ _))]
  exact GroupFlat.padding _ _ _ ((slot_capacity k m w b).ge.trans (Nat.le_add_right _ _))

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Original Alphabet Group Perm TM
section

/-! A binary address printer for the two nested stripes in each row. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupRows
open Model NandCompiler
open BitCircuit (code)
open DigitalPulse.Arithmetic (Input)
open RoutingRecord (Word)
open PulseRoute (Source bank widthN packed)
open PulseSlot (Row Slice mark cap_letters cap_count ofPacked)
open PulseSparse (Requests)
open RowMove.Hold (rest tail)
open RowMove.Field (order letters label)
open scoped Classical
variable {p k K w m d r b κ τ : ℕ}

open Control
open Hot (rows)
open GridTensorCore (read read_at state)
open GroupFlat (slots glue lens words value)
open ClockLift (Stripe.split Stripe.merge)
open PulseRoutePlace (transport transport_apply transport_ket)
variable {N i t n a : ℕ}

open ClockLift.Stripe (first last addr addr_eq)
variable {g u v : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {G U V D M : ℕ → ℕ}

def pin (g u v t i : ℕ) :=
  let j := addr g (u+v) t i
  if j < g*(u+v) then addr g u v j else j

theorem combine_addr (g u v t : ℕ) (i : Fin (g*(u+v)+t)) :
    (if i.val < g*(u+v) then addr g u v i.val else i.val) =
    (RowMove.combine (sort g u v) (Equiv.refl (Fin t)) i).val := by
  obtain ⟨s,rfl⟩ := (finSumFinEquiv : Fin (g*(u+v)) ⊕ Fin t ≃ _).surjective i
  rw [RowMove.combine,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases s with
  | inl i =>
    change (if i.val < g*(u+v) then _ else _) = _
    rw [if_pos i.isLt]
    exact addr_eq g u v i
  | inr i =>
    change (if g*(u+v)+i.val < g*(u+v) then _ else _) = _
    rw [if_neg (by omega)]
    rfl

theorem pin_eq (g : ℕ) (h : u+v ≤ N) (i : Fin (g*N)) :
    pin g u v (N-(u+v)) i.val = (perm g h i).val := by
  rw [pin]
  simp only [ClockLift.Stripe.split_val g (u+v) (N-(u+v)) (Nat.add_sub_of_le h).symm i]
  exact combine_addr _ _ _ _ _

theorem inner_fast {A : ℕ × ℕ → ℕ} (hg : Fast G) (hu : Fast U) (hv : Fast V)
    (ha : Fast A) : Fast (fun z => if A z < G z.1 * (U z.1+V z.1) then
       addr (G z.1) (U z.1) (V z.1) (A z) else A z) := by
  have hf := (fast_id (α:=ℕ × ℕ)).fst
  exact A2TM.choose (p:=fun z => A z < G z.1*(U z.1+V z.1))
    (nat_lt.comp (ha.pair ((fmul hg (fadd hu hv)).comp hf)))
    ((ClockLift.Stripe.addr_fast hg hu hv).comp (hf.pair ha)) ha

theorem pin_fast (hg : Fast G) (hu : Fast U) (hv : Fast V) (hd : Fast D) :
    Fast (fun z : ℕ × ℕ => pin (G z.1) (U z.1) (V z.1) (D z.1-(U z.1+V z.1)) z.2) := by
  let R := fun i => U i + V i
  let T := fun i => D i - R i
  have hr : Fast R := fadd hu hv
  have ht : Fast T := RawShuffle.difference hd hr
  let A := fun z : ℕ × ℕ => addr (G z.1) (R z.1) (T z.1) z.2
  have ha : Fast A := ClockLift.Stripe.addr_fast hg hr ht
  unfold pin
  exact inner_fast (A:=A) hg hu hv ha

theorem generated {A : ∀ i, Circuit (G i*D i)} (hg : Fast G) (hu : Fast U)
    (hv : Fast V) (hd : Fast D) (h : ∀ i, U i + V i ≤ D i)
    (ha : Generation.Uniform parameters _ A) :
    Generation.Uniform parameters _ (fun i => relabel (perm (G i) (h i)) (A i)) :=
  ClockLift.Stripe.uniform (fun i => perm (G i) (h i))
    (fun i => pin (G i) (U i) (V i) (D i-(U i+V i))) (pin_fast hg hu hv hd)
    (fun i => pin_eq (G i) (h i)) (fmul hg hd) ha

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Digital Pulse Edge TM Path Filter TM
section

/-! Factoring the unary-precision bound through the clipped binary loop index allows one machine to print every factorial threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Coins
variable {d i κ : ℕ}

variable {S D K : ℕ → ℕ} {G : ℕ → Expr}

theorem bits_small (hk : Small K) : Small (fun q => fraction (K q)) :=
  (((Small.const 3).mul hk).add (Small.const 4)).add (Small.const (Nat.clog 2 1))

theorem depth_small (hk : Small K) : Small (fun q => ShearGatesTaylor.depth (K q)) :=
  (((Small.const 2).mul hk).add (Small.const 1)).add (Small.const 2)

theorem choice_fast (hs : Fast S) (hd : Small D) (hk : Small K) {J : ℕ → ℕ} (hj : Fast J) :
    Printable (fun q => choice (S q) (D q) (K q) (J q)) := by
  have hz : Small (fun q => min (J q) (D q-1)) :=
    bounded hd (Binary.clip_fast hd.binary hj)
      (fun q => (min_le_right _ _).trans (Nat.sub_le _ _))
  exact (ends_fast hs hd.binary hj).meet
    (under_fast (nplus hs hd.binary) (bits_small hk).binary (stop_fast hk hz))

theorem reject_fast (hs : Fast S) (hd : Small D) (hk : Small K) (he : Direct G) :
    Direct (fun q => reject (S q) (D q) (K q) (G q)) := by
  intro u hu
  exact (((he hu).either (print_bit (hs.comp hu)).neg).meet
    (Printable.someOf (F:=fun q => choice (S (u q)) (D (u q)) (K (u q)))
      (hd.binary.comp hu) (fun hj => choice_fast (hs.comp hu) (hd.comp hu) (hk.comp hu) hj))).neg

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Cell
section

/-! The actual simultaneous data input of the clocked, calibrated
tensor calls, with a protected command register. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupRows
open Model NandCompiler
open BitCircuit (code)
open DigitalPulse.Arithmetic (Input)
open RoutingRecord (Word)
open PulseRoute (Source bank widthN packed)
open PulseSlot (Row Slice mark cap_letters cap_count ofPacked)
open PulseSparse (Requests)
open RowMove.Hold (rest tail)
open RowMove.Field (order letters label)
open scoped Classical
variable {p k K w m d r b κ τ : ℕ}

open Control
open Hot (rows)
open GridTensorCore (read read_at state)
open GroupFlat (slots glue lens words value)
open ClockLift (Stripe.split Stripe.merge)
open PulseRoutePlace (transport transport_apply transport_ket)
variable {N i t n a : ℕ}

open ClockLift.Stripe (first last addr addr_eq)
variable {g u v : ℕ}

open DigitalPulse.Edge (ticks)
open ClockLift.Cell (room restSize tailState Rows rowState)
variable {c j : ℕ}

abbrev size (k m K w b j c N : ℕ) :=
  restSize K (2^widthN (k+m)) (2^(w+1)) (2^w) b j c N

theorem enough (k m K w b j c N : ℕ) : field k m w b ≤ size k m K w b j c N :=
  room K (2^widthN (k+m)) (2^(w+1)) (2^w) b j c N

def line (b : ℕ) (hk : k ≤ K) (R : Fin m → Input (2^w) (2*c) (ticks c))
    (q : Requests p m) (x : Source p w k) : Rows m K (2^widthN (k+m)) (2^w) c :=
  fun s => basis b (assigned hk (R s) q x s)

theorem signals (b : ℕ) (hk : k ≤ K) (R : Fin m → Input (2^w) (2*c) (ticks c))
    (q : Requests p m) (x : Source p w k) (i : Fin m) :
    (line b hk R q x i).control = R i := by
  change (assigned hk (R i) q x i).control = _
  cases he : q i <;> rw [assigned,he]
  rfl

theorem prepared (b j N : ℕ) (hk : k ≤ K) (R : Fin m → Input (2^w) (2*c) (ticks c))
    (q : Requests p m) (hq : PulseRoute.Unique q) (x : Source p w k) :
    PulseRoutePlace.transport (perm m (enough k m K w b j c N))
      (tailState N b j (cap_letters w) (by positivity) (line b hk R q x)) =
      ket (data b (size k m K w b j c N) q x) := by
  let h := enough k m K w b j c N
  let y := data b (size k m K w b j c N) q x
  let L := rows m (size k m K w b j c N)
  have hs : (fun i => ReachPad h (rest (line b hk R q x i) b (cap_letters w) (by positivity))) =
      fun i => ket (read L (y ∘ perm m h) i) := by
    funext i
    dsimp only [line,L,y]
    rw [basis_rest,assigned_src _ _ _ _ hq,ReachPad_ket,read_data]
    rfl
  change PulseRoutePlace.transport (perm m h) (state L _) = ket y
  rw [hs,product_ket,transport_ket,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Digital Pulse Edge TM Path Grow
section

/-! Appending ancillary qubits preserves all fixed addresses and selectors. Clean overlap can be evaluated at either width. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Window

def enlarge (W : Window n m) (t : ℕ) : Window (n+t) m :=
  ⟨W.a,W.bound.trans (Nat.le_add_right _ _),W.pos⟩

def Bank.extend {W : Window n m} (C : W.Bank) (z : Bits t) : (W.enlarge t).Bank where
  bits u := join (C.bits u) z
  data u i := (join_left _ _ (W.atBit i)).trans (C.data _ _)
  fixed u v i h := by
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin t ≃ _).surjective i
    cases j with
    | inl j =>
      exact (join_left _ _ _).trans ((C.fixed u v j (fun k he => h k
        (congrArg (left n t) he))).trans (join_left _ _ _).symm)
    | inr j => exact (join_right _ _ _).trans (join_right _ _ _).symm

end Window

theorem append_table {H : Block b p} {y : Bits n} (h : packed H (read y))
    (hw : Binary.result b p ≤ n) (z : Bits t) : packed H (read (join y z)) := by
  intro i
  have hi := i.isLt.trans_le hw
  exact (read_left _ _ _ hi).trans ((read_index y ⟨_,hi⟩).symm.trans (h i))

theorem pad_ket (h : n+t ≤ N) (hn : n ≤ N) (x : Bits n) :
    ReachPad hn (ket x) = ReachPad h (ket (join x (zeros t))) := by
  rw [← ReachPad_comp (Nat.le_add_right n t) h,ReachPad_add,NandCompiler.clean_ket]

theorem pad_self (h : n ≤ N) (x : Bits n) (ψ : Space n) :
    ⟪ReachPad h (ket x),ReachPad h ψ⟫_ℂ = ψ x := by
  rw [LinearIsometry.inner_map_map]
  exact ExactThree.ket_inner _ _

theorem pad_equal {a : ℕ} (he : a = n) (ha : a ≤ N) (hn : n ≤ N) (x : Space a) :
    ∃ y : Space n, ReachPad ha x = ReachPad hn y := by
  subst a
  exact ⟨x,rfl⟩

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Window
section

/-! Layout activating the command prefix and the contiguous sorted
slot buffer. The mask and overflow records remain spectators. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

def addr (s a i : ℕ) := if i < s then i else a+i

def hole (s n t a : ℕ) (h : a ≤ t) : Fin (s+n) ⊕ Fin t → Fin (s+(t+n))
  | .inl i => ⟨addr s a i.val,by unfold addr; split <;> omega⟩
  | .inr i => ⟨if i.val < a then s+i.val else s+n+i.val,by split <;> omega⟩

theorem unique (s n t a : ℕ) (h : a ≤ t) : Function.Injective (hole s n t a h) := by
  intro i j e
  have he := congrArg Fin.val e
  cases i <;> cases j <;> simp only [hole,addr] at he <;> split_ifs at he <;>
    first | omega | (congr 1; exact Fin.ext (by omega))

def layout (s n : ℕ) (h : a ≤ t) : Layout (s+(t+n)) (s+n) t :=
  Equiv.ofBijective (hole s n t a h)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨unique s n t a h,by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; omega⟩)

theorem active (s n : ℕ) (h : a ≤ t) (i : Fin (s+n)) :
    (layout s n h (.inl i)).val = addr s a i.val := rfl

theorem spare (s n : ℕ) (h : a ≤ t) (i : Fin t) :
    (layout s n h (.inr i)).val = if i.val < a then s+i.val else s+n+i.val := rfl

theorem generated (hs : Fast S) (hn : Fast N) (ht : Fast T) (ha : Fast M)
    (h : ∀ i, M i ≤ T i) {C : ∀ i, Circuit (S i + N i)}
    (hc : Generation.Uniform parameters _ C) :
    Generation.Uniform parameters (fun i => S i+(T i+N i))
      (fun i => place (layout (S i) (N i) (h i)) (C i)) := by
  have hi := (fast_id (α:=ℕ × ℕ))
  exact Rewire.uniform hc (fun i => layout (S i) (N i) (h i)) id
    (SmallUniform.binary_k _) _ (fadd hs (fadd ht hn)) (fun _ => rfl)
    (fun i => addr (S i) (M i))
    (A2TM.choose (nat_lt.comp (hi.snd.pair (hs.comp hi.fst))) hi.snd
      (fadd (ha.comp hi.fst) hi.snd)) (fun _ _ => rfl)

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Sweep
section

/-! The actual loop has fixed stride independent of data. Each layer consumes the previous live prefix and appends only fresh work. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i : ℕ}

structure Sweep (n b p d : ℕ) where
  loc : Window n (w b)
  table : Binary.result b p ≤ n
  pos : 0 < p
  height : 0 < d
  start : ℕ
  bound : start+d ≤ n

namespace Sweep
variable (S : Sweep n b p d)

def controls (d : ℕ) := 1+(8+2)*d
def stride (b p d : ℕ) := Focus.reserve b p (controls d)
def past (b p d i : ℕ) := i*stride b p d
def size (n b p d i : ℕ) := n+past b p d i
abbrev width (n b p d : ℕ) := size n b p d d
def row (i d : ℕ) := min i (d-1)

def step (i : ℕ) : Focus (size n b p d (row i d)) b p where
  loc := S.loc.enlarge _
  table := S.table.trans (Nat.le_add_right _ _)
  pos := S.pos
  active := leading S.start d (i+1)
  test := leading_good (S.bound.trans (Nat.le_add_right _ _)) _

theorem step_width (i : ℕ) : (S.step i).width = size n b p d (row i d+1) := by
  rw [Focus.width_eq]
  change n+row i d*stride b p d + Focus.reserve b p (leading S.start d (i+1)).cost =
    n+(row i d+1)*stride b p d
  rw [leading_cost,Nat.succ_mul (row i d),Nat.add_assoc]
  rfl

theorem mono (hi : i ≤ d) : size n b p d i ≤ width n b p d :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

theorem row_lt (i : ℕ) (hd : 0 < d) : row i d < d :=
  (min_le_right _ _).trans_lt (by omega)

theorem fits (i : ℕ) : (S.step i).width ≤ width n b p d := by
  rw [S.step_width]
  exact mono (row_lt i S.height)

theorem pad (n b p d : ℕ) : n ≤ width n b p d := Nat.le_add_right _ _

def unit (i : ℕ) := widen (S.fits i) (S.step i).circuit
def initial (j : ℕ) := (List.range j).flatMap S.unit
def circuit := S.initial d

theorem next (i : ℕ) : S.initial (i+1) = S.initial i ++ S.unit i := by
  rw [initial,List.range_succ,List.flatMap_append,List.flatMap_singleton]
  rfl

theorem clean (hi : i ≤ d) (ψ : Space n) :
    ∃ y, run (S.initial i) (ReachPad (pad n b p d) ψ) = ReachPad (mono hi) y := by
  induction i with
  | zero =>
    refine pad_equal (a:=n) (n:=size n b p d 0) (by simp [size,past]) (pad n b p d) _ ψ
  | succ i ih =>
    obtain ⟨y,h⟩ := ih (by omega)
    rw [S.next,run_append,h,unit]
    have hr : row i d = i := min_eq_left (by omega)
    have he : size n b p d i = size n b p d (row i d) := by rw [hr]
    obtain ⟨z,hz⟩ := pad_equal he (mono (by omega)) ((S.step i).pad.trans (S.fits i)) y
    rw [hz,← ReachPad_comp (S.step i).pad (S.fits i),widen_run]
    exact pad_equal ((S.step_width i).trans (by rw [hr])) _ _ _

end Sweep

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Join
section

/-! Packing and separating the active register from the untouched bits. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

def mixed (h : a ≤ t) (z : Bits t) (y : Bits n) : Bits (t+n) := fun i =>
  if h₁ : i.val < a then z ⟨i.val,h₁.trans_le h⟩
  else if h₂ : i.val < a+n then y ⟨i.val-a,by omega⟩ else z ⟨i.val-n,by omega⟩

theorem joint (h : a ≤ t) (z : Bits t) (x : Bits s) (y : Bits n) :
    join x (mixed h z y) = pack (layout s n h) z (join x y) := by
  funext i
  obtain ⟨i,rfl⟩ := (layout s n h).surjective i
  cases i with
  | inl i =>
    rw [pack_left]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin n ≃ _).surjective i
    cases j with
    | inl j =>
      have he : layout s n h (.inl (left s n j)) = left s (t+n) j := by
        apply Fin.ext
        rw [active,addr,if_pos (show (left s n j).val < s from j.isLt)]
        rfl
      change join x (mixed h z y) (layout s n h (.inl (left s n j))) = join x y (left s n j)
      rw [he,join_left,join_left]
    | inr j =>
      let u : Fin (t+n) := ⟨a+j.val,by omega⟩
      have he : layout s n h (.inl (right s n j)) = right s (t+n) u := by
        apply Fin.ext
        rw [active,addr,if_neg (show ¬(right s n j).val < s from Nat.not_lt_of_ge
          (Nat.le_add_right _ _))]
        change a+(s+j.val) = s+(a+j.val)
        omega
      change join x (mixed h z y) (layout s n h (.inl (right s n j))) = join x y (right s n j)
      rw [he,join_right,join_right,mixed]
      simp only [u,dif_neg (show ¬a+j.val<a by omega),dif_pos (Nat.add_lt_add_left j.isLt a)]
      exact congrArg y (Fin.ext (Nat.add_sub_cancel_left _ _))
  | inr i =>
    rw [pack_right]
    by_cases hi : i.val < a
    · have he : layout s n h (.inr i) = right s (t+n) (Fin.castAdd n i) := by
        exact Fin.ext ((spare s n h i).trans (if_pos hi))
      rw [he,join_right,mixed,dif_pos (show (Fin.castAdd n i).val < a from hi)]
      rfl
    let u : Fin (t+n) := ⟨n+i.val,by omega⟩
    have he : layout s n h (.inr i) = right s (t+n) u := by
      apply Fin.ext
      rw [spare,if_neg hi]
      exact Nat.add_assoc s n i.val
    rw [he,join_right,mixed]
    simp only [u,dif_neg (show ¬ n+i.val<a by omega),
      dif_neg (show ¬ n+i.val < a+n by omega)]
    exact congrArg z (Fin.ext (Nat.add_sub_cancel_left _ _))

theorem attached (h : a ≤ t) (z : Bits t) (x : Space s) (y : Bits n) :
    attach x (ket (mixed h z y)) = slot (layout s n h) z (attach x (ket y)) := by
  rw [Select.attach_ket,Select.attach_ket,← NandCompiler.expand x]
  simp only [map_sum,map_smul,slot_ket]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun b => x i • ket b) (joint h z i y)

end FourierSchur.OriginalAlphabet.Window

end
end

-- Original Alphabet Group Orient
section

/-! Lift the per-row wire order past the entire command register. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (header half bound room scratch packed slots remain)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

open PulseRoutePlace (relabel run_relabel relabel_length transport_apply)
open ClockLift (Bridge.value)
variable {K P W R : ℕ → ℕ}

def along (s : ℕ) (e : Equiv.Perm (Fin n)) := RowMove.combine (Equiv.refl (Fin s)) e

theorem transport_prefix (e : Equiv.Perm (Fin n)) (x : Space s) (y : Space n) :
    PulseRoutePlace.transport (along s e) (attach x y) =
    attach x (PulseRoutePlace.transport e y) := by
  apply PiLp.ext
  intro i
  obtain ⟨v,w,rfl⟩ := UniformDigitCoin.join_surj i
  rw [transport_apply,along,RowMove.join_order,ClockLift.Bridge.value,ClockLift.Bridge.value,transport_apply]
  rfl

theorem run_prefix (e : Equiv.Perm (Fin n)) (U : Circuit (s+n)) (x : Space s) (y : Space n) :
    run (relabel (along s e) U) (attach x (PulseRoutePlace.transport e y)) =
    PulseRoutePlace.transport (along s e) (run U (attach x y)) := by
  rw [← transport_prefix,run_relabel]

def shift (s : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i < s then i else s+f (i-s)

theorem shift_val (s : ℕ) (f : ℕ → ℕ) (e : Equiv.Perm (Fin n)) (he : ∀ i, f i.val = (e i).val)
    (i : Fin (s+n)) : shift s f i.val = (along s e i).val := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin n ≃ _).surjective i
  rw [shift,along,RowMove.combine,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change (if j.val < s then _ else _) = _
    rw [if_pos j.isLt]
    rfl
  | inr j =>
    change (if s+j.val < s then s+j.val else s+f (s+j.val-s)) = _
    rw [if_neg (by omega),Nat.add_sub_cancel_left,he]
    rfl

theorem shift_fast {f : ℕ → ℕ → ℕ} (hs : Fast S)
    (hf : Fast (fun z : ℕ × ℕ => f z.1 z.2)) :
    Fast (fun z : ℕ × ℕ => shift (S z.1) (f z.1) z.2) := by
  have hi := (fast_id (α:=ℕ × ℕ))
  have h := hs.comp hi.fst
  exact A2TM.choose (nat_lt.comp (hi.snd.pair h)) hi.snd
    (fadd h (hf.comp (hi.fst.pair (RawShuffle.difference hi.snd h))))

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Sweep Action
section

/-! Each newly exposed clean row is the previous row multiplied by the selected transition. Old garbage cannot re-enter the projected row. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i : ℕ}
namespace Sweep
variable (S : Sweep n b p d)

variable (R : S.loc.Bank)
abbrev Index (b : ℕ) := Fin (addresses b)
def code (j : Index b) := R.bits (digits (w b) j.val)

def amplitude (ψ : Space n) (k : ℕ) (j : Index b) :=
  ⟪ReachPad (pad n b p d) (ket (S.code R j)),
    run (S.initial k) (ReachPad (pad n b p d) ψ)⟫_ℂ

def reads (u : Bits d) := ∀ x, Located (read (R.bits x)) S.start u

theorem control {u : Bits d} (h : S.reads R u) (hi : i < d) (x : Bits (w b)) :
    (S.step i).active.test (read ((R.extend (zeros (past b p d (row i d)))).bits x)) =
      decide (i < cut u) :=
  ((leading_good S.bound (i+1)).append (R.bits x) _).trans (Coins.active_eq (h x) hi)

theorem action {u : Bits d} (h : S.reads R u) {H : Block b p}
    (hh : ∀ x, packed H (read (R.bits x))) (hi : i < d) (ψ : Space n) (j : Index b) :
    S.amplitude R ψ (i+1) j =
      if i < cut u then ∑ k, Focus.mean H j k * S.amplitude R ψ i k
      else S.amplitude R ψ i j := by
  obtain ⟨y,hy⟩ := S.clean hi.le ψ
  have hr : row i d = i := min_eq_left (by omega)
  have he : size n b p d i = size n b p d (row i d) := by rw [hr]
  obtain ⟨z,hz⟩ := pad_equal he (mono hi.le) ((S.step i).pad.trans (S.fits i)) y
  let C := S.step i
  let Q := R.extend (zeros (past b p d (row i d)))
  have hk (a : Index b) :
      ReachPad (pad n b p d) (ket (S.code R a)) =
        ReachPad (S.fits i) (ReachPad C.pad (ket (C.base Q a))) := by
    rw [ReachPad_comp]
    exact pad_ket (t:=past b p d (row i d)) _ _ _
  have hz' (a : Index b) : S.amplitude R ψ i a = z (C.base Q a) := by
    rw [amplitude,hy,hz,hk,ReachPad_comp,pad_self]
  rw [amplitude,S.next,run_append,hy,hz,← ReachPad_comp C.pad (S.fits i),unit,
    widen_run,hk,LinearIsometry.inner_map_map]
  split
  · rename_i ha
    simp only [hz']
    exact C.on Q (fun x => append_table (hh x) S.table _)
      (fun x => (S.control R h hi x).trans (decide_eq_true ha)) j z
  · rename_i ha
    rw [hz']
    exact C.off Q (fun x => (S.control R h hi x).trans (decide_eq_false ha)) _ z

end Sweep

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Buffer
section

/-! The second half of the reversible scatter is the active data buffer.
It can be extended into the clean workspace on its right. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (front cell get)

def keep (t a : ℕ) (e : ℕ → Bool) : Bits t := fun i => get a e i.val

theorem store {e y : ℕ → Bool} (ht : a+u ≤ t) (hn : u ≤ n)
    (hy : ∀ i, u ≤ i → y i = false) :
    let old : Bits t := fun i => if i.val < a then e i.val else y (i.val-a)
    join old (zeros n) =
      mixed ((Nat.le_add_right _ _).trans ht) (keep t a e) (fun i : Fin n => y i.val) := by
  intro old
  apply bits_ext
  · intro i
    rw [join_left]
    change (if i.val < a then e i.val else y (i.val-a)) = _
    rw [mixed]
    simp only [show (left t n i).val = i.val from rfl,keep,GroupFlat.get]
    by_cases hi : i.val < a
    · simp [hi]
    rw [if_neg hi,dif_neg hi]
    split
    · rfl
    · rename_i h
      rw [if_neg (by omega),hy _ (by omega)]
  intro i
  rw [join_right,mixed]
  simp only [show (right t n i).val = t+i.val from rfl,
    dif_neg (show ¬t+i.val<a by omega),keep,GroupFlat.get]
  split
  · rw [hy _ (by omega)]
    rfl
  · rw [if_neg (by omega)]
    rfl

open GroupFlat (header half bound room scratch packed slots remain control)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

abbrev beginAt (k m p w B : ℕ) := bound k m p w B + 1

theorem fits (k m p w B : ℕ) : beginAt k m p w B + packed k m w B ≤ room k m p w B := by
  unfold beginAt bound room GroupFlat.width SmallUniform.flatWidth SmallUniform.scratchSize
  unfold half
  omega

theorem start_le (k m p w B : ℕ) : beginAt k m p w B ≤ room k m p w B :=
  (Nat.le_add_right _ _).trans (fits k m p w B)

def fixed (B : ℕ) (q : Requests p m) (x : Source p w k) :=
  keep (room k m p w B) (beginAt k m p w B)
    (front (header k m p) (half k m w B) (control q x) (remain B q x))

theorem buffer (q : Requests p m) (x : Source p w k) (h : packed k m w B ≤ n) :
    let F := GroupFlat.state (header k m p) (half k m w B) (scratch k m p w B)
      (control q x) (remain B q x) (slots B q x)
    join F (zeros n) =
      mixed (start_le k m p w B) (fixed B q x) (fun i : Fin n => slots B q x i.val) := by
  intro F
  have he : F = fun i => if i.val < beginAt k m p w B then
      front (header k m p) (half k m w B) (control q x) (remain B q x) i.val
      else slots B q x (i.val-beginAt k m p w B) := by
    funext i
    dsimp only [F,GroupFlat.state,cell,GroupFlat.get,beginAt,bound]
    by_cases hi : i.val < header k m p + half k m w B + 1
    · erw [if_pos hi,if_pos hi]
    erw [if_neg hi,if_neg hi]
    split
    · rfl
    rename_i hl
    exact (GroupFlat.padding _ _ _ ((Nat.le_add_left _ _).trans (Nat.le_of_not_gt hl))).symm
  rw [he]
  exact store (fits _ _ _ _ _) h (fun _ i => GroupFlat.padding B q x i)

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Sweep Power
section

/-! Exact clean rows of arbitrary powers, including zero, hold for both padded and physical addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i : ℕ}
namespace Sweep
variable (S : Sweep n b p d)

variable (R : S.loc.Bank)
def transition (H : Block b p) : Matrix (Index b) (Index b) ℂ := Matrix.of (Focus.mean H)

theorem power {u : Bits d} (h : S.reads R u) {H : Block b p}
    (hh : ∀ x, packed H (read (R.bits x))) (hi : i ≤ d) (ψ : Space n) (j : Index b) :
    S.amplitude R ψ i j =
      ∑ k, (transition H ^ min i (cut u)) j k * ψ (S.code R k) := by
  induction i generalizing j with
  | zero =>
    have he : S.amplitude R ψ 0 j = ψ (S.code R j) := pad_self _ _ _
    simp [he,Matrix.one_apply]
  | succ i ih =>
    rw [S.action R h hh hi]
    split
    · rename_i ha
      rw [min_eq_left ha,pow_succ']
      simp only [ih (by omega),min_eq_left ha.le,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,
        mul_assoc]
      rw [Finset.sum_comm]
      rfl
    · rename_i ha
      rw [min_eq_right (by omega),ih (by omega),min_eq_right (by omega)]

theorem physical {u : Bits d} (h : S.reads R u) {H : Block b p}
    (hh : ∀ x, packed H (read (R.bits x))) (hi : i ≤ d) (ψ : Space n) (j : Fin b) :
    S.amplitude R ψ i (address j) =
      ∑ k : Fin b, (layer H ^ min i (cut u)) j k * ψ (S.code R (address k)) := by
  induction i generalizing j with
  | zero =>
    have he : S.amplitude R ψ 0 (address j) = ψ (S.code R (address j)) := pad_self _ _ _
    simp [he,Matrix.one_apply]
  | succ i ih =>
    rw [S.action R h hh hi]
    split
    · rename_i ha
      rw [Focus.sum_valid H j (S.amplitude R ψ i),min_eq_left ha,pow_succ']
      simp only [ih (by omega),min_eq_left ha.le,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,
        mul_assoc]
      rw [Finset.sum_comm]
      rfl
    · rename_i ha
      rw [min_eq_right (by omega),ih (by omega),min_eq_right (by omega)]

end Sweep

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Setup
section

/-! The reversible grouping prefix is generated independently of the
source, the requests and the protected command. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (header half bound room scratch packed slots remain)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

def prepare (s n k m p w B : ℕ) :=
  PulseCompact.beside s (place (flat (room k m p w B) n) (GroupFlat.circuit k m p w B))

def input (n B : ℕ) (q : Requests p m) (x : Source p w k) (z : Space s) :=
  attach z (slot (flat (room k m p w B) n) (zeros n) (GroupFlat.start B q x))

theorem prepared (q : Requests p m) (x : Source p w k) (z : Space s)
    (h : packed k m w B ≤ n) :
    run (prepare s n k m p w B) (input n B q x z) =
    slot (layout s n (start_le k m p w B)) (fixed B q x)
      (attach z (ket (fun i : Fin n => slots B q x i.val))) := by
  erw [prepare,input,ClockLift.Bridge.last,slot_run,GroupFlat.action,GroupFlat.finish,
    GroupFlat.basis,slot_ket,← attached]
  exact congrArg (fun y => attach z (ket y)) (buffer q x h)

def wrap (k m p w B : ℕ) (s n : ℕ) (U : Circuit (s+n)) :=
  let P := prepare s n k m p w B
  P ++ place (layout s n (start_le k m p w B)) U ++ dagger P

theorem price (k m p w B s n : ℕ) (U : Circuit (s+n)) :
    (wrap k m p w B s n U).length = 2*(GroupFlat.circuit k m p w B).length+U.length := by
  simp only [wrap,prepare,PulseCompact.beside,List.length_append,dagger_cost,place_length]
  erw [place_length]
  rw [two_mul,add_right_comm]
  rfl

theorem calls {F : Circuit a} {U : Circuit (s+n)} {j : ℕ} (k m p w B : ℕ) (h : Trace F U j) :
    Trace F (wrap k m p w B s n U) j :=
  DigitalPulse.Edge.Guard.both_sides _ (Trace.atWires _ h)

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Sweep TM
section

/-! A single binary-keyed generator prints every width, forward sweep and inverse sweep. The length grows linearly in the number of candidate stages. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i : ℕ}
namespace Sweep
variable (S : Sweep n b p d)

open OriginalAlphabet.Hot.Actual (fast_clog)
def charge (b p d : ℕ) := d*Focus.charge b p (controls d)

theorem cost : d ≤ S.circuit.length ∧ S.circuit.length ≤ charge b p d := by
  have h (k : ℕ) :
      k ≤ (S.initial k).length ∧ (S.initial k).length ≤ k*Focus.charge b p (controls d) := by
    induction k with
    | zero => simp [initial]
    | succ k ih =>
      have hc := (S.step k).cost
      have he : (S.step k).active.cost = controls d := leading_cost _ _ _
      rw [he] at hc
      rw [S.next,List.length_append,unit,widen_length,Nat.succ_mul]
      exact ⟨Nat.add_le_add ih.1 hc.1,Nat.add_le_add ih.2 hc.2⟩
  exact h d

variable {L B P D J : ℕ → ℕ} {T : ∀ q, Sweep (L q) (B q) (P q) (D q)}

structure Inputs (T : ∀ q, Sweep (L q) (B q) (P q) (D q)) : Prop where
  length : Fast L
  dim : Fast B
  precision : Fast P
  height : Fast D
  offset : Fast (fun q => (T q).loc.a)
  start : Fast (fun q => (T q).start)

theorem size_fast (hl : Fast L) (hb : Fast B) (hp : Fast P) (hd : Fast D) (hj : Fast J) :
    Fast (fun q => size (L q) (B q) (P q) (D q) (J q)) :=
  nplus hl (nprod hj (Focus.reserve_fast hb hp (nplus (fast_const 1)
    (nprod (fast_const (8+2)) hd))))

theorem Inputs.fast (h : Inputs T) : Fast (fun q => width (L q) (B q) (P q) (D q)) :=
  size_fast h.length h.dim h.precision h.height h.height

theorem Inputs.focus (h : Inputs T) (hj : Fast J) :
    Focus.Inputs (fun q => (T q).step (J q)) :=
  ⟨size_fast h.length h.dim h.precision h.height (Binary.clip_fast h.height hj),
    h.dim,h.precision,h.offset,Coins.leading_fast h.start h.height (nplus hj (fast_const 1))⟩

theorem uniform (h : Inputs T) :
    Uniform parameters (fun q => width (L q) (B q) (P q) (D q)) (fun q => (T q).circuit) := by
  refine uniform_range (fun q => (T q).unit) h.fast h.height (fun q => (T q).cost.1) ?_
  have hu := TMPair.unpair.fst
  have hh : Inputs (fun q : ℕ => T q.unpair.1) := ⟨h.length.comp hu,h.dim.comp hu,
    h.precision.comp hu,h.height.comp hu,h.offset.comp hu,h.start.comp hu⟩
  exact widen_uniform (Focus.uniform (hh.focus TMPair.unpair.snd)) (h.fast.comp hu)
    (fun _ => fits _ _)

theorem inverse (h : Inputs T) :
    Uniform parameters (fun q => width (L q) (B q) (P q) (D q))
      (fun q => dagger (T q).circuit) := TMAdjoint.uniform_dagger (uniform h)

end Sweep

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Setup TM
section

/-! One binary printer, including the backward restoration pass. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (header half bound room scratch packed slots remain)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

variable {K P W R : ℕ → ℕ}
variable (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R)
variable (hs : Fast S) (hn : Fast N)
include hk hm hp hw hr hs hn

theorem setup_fast :
    Generation.Uniform parameters _ (fun i => prepare (S i) (N i) (K i) (M i) (P i) (W i) (R i)) := by
  obtain ⟨hf,hu,_⟩ := GroupFlat.generated hk hm hp hw hr
  have he := SmallEraseTM.uniform_flat hu N (fadd hf hn)
  exact RowMove.beside_uniform hs (fadd hf hn) he

theorem printed {C : ∀ i, Circuit (S i+N i)} (hc : Generation.Uniform parameters _ C) :
    let width := fun i => S i+(room (K i) (M i) (P i) (W i) (R i)+N i)
    let program := fun i => wrap (K i) (M i) (P i) (W i) (R i) (S i) (N i) (C i)
    Fast width ∧ Generation.Uniform parameters width program ∧
      Generation.Uniform parameters width (fun i => dagger (program i)) := by
  have hf := GroupFlat.room_fast hk hm hp hw hr
  have ha := SmallUniform.succ_fast.comp (GroupFlat.bound_fast hk hm hp hw hr)
  have hu := setup_fast hk hm hp hw hr hs hn
  have hv := generated hs hn hf ha (fun i => start_le _ _ _ _ _) hc
  have hx := TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hv) (TMAdjoint.uniform_dagger hu)
  exact ⟨fadd hs (fadd hf hn),hx,TMAdjoint.uniform_dagger hx⟩

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Panel
section

/-! A coherent outer average over any inner circuit tests rejection on the selector and data prefix before unpreparing the coins. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Panel
variable (U : Circuit (n+t+k)) (h : Good (n+t) E)

theorem top (n t k : ℕ) (E : Expr) : n+t ≤ room (n+t+k) E :=
  (Nat.le_add_right _ _).trans (fits _ _)
theorem pad (n t k : ℕ) (E : Expr) : n ≤ room (n+t+k) E :=
  (Nat.le_add_right _ _).trans (top _ _ _ _)

def beginGate (n t k : ℕ) (E : Expr) := Draw.start (top n t k E)

def middle (U : Circuit (n+t+k)) (h : Good (n+t) E) :=
  widen (fits (n+t+k) E) U ++ widen le_rfl (gate (h.weaken (Nat.le_add_right _ _)))

def circuit (U : Circuit (n+t+k)) (h : Good (n+t) E) :=
  beginGate n t k E ++ middle U h ++ dagger (beginGate n t k E)

theorem marked (a : Bits (n+t)) (ψ : Space (n+t)) :
    ⟪ReachPad (top n t k E) (ket a),run (middle U h) (ReachPad (top n t k E) ψ)⟫_ℂ =
      mask E a * ⟪ReachPad (Nat.le_add_right (n+t) k) (ket a),
        run U (ReachPad (Nat.le_add_right (n+t) k) ψ)⟫_ℂ := by
  rw [middle,run_append,← ReachPad_comp (Nat.le_add_right _ k) (fits _ _),
    ← ReachPad_comp (Nat.le_add_right _ k) (fits _ _),widen_run]
  have hm := Draw.mark (h.weaken (Nat.le_add_right (n+t) k)) le_rfl (fits _ _)
    (join a (zeros k)) (run U (ReachPad (Nat.le_add_right (n+t) k) ψ))
  rw [mask,h.append] at hm
  rw [ReachPad_add k,NandCompiler.clean_ket]
  rw [ReachPad_add k] at hm
  rw [hm,← ExactThree.ket_inner (join a (zeros k))]
  rfl

theorem expectation {α : Type} [Fintype α] (e : α ≃ Bits t) (a : Bits n) (ψ : Space n) :
    ⟪ReachPad (pad n t k E) (ket a),run (circuit U h) (ReachPad (pad n t k E) ψ)⟫_ℂ =
    star (Draw.weight t) * ∑ i, mask E (join a (e i)) *
      ⟪ReachPad (Nat.le_add_right (n+t) k) (ket (join a (e i))),
        run U (ReachPad (Nat.le_add_right (n+t) k)
          (run (Draw.prepare n t) (ReachPad (Nat.le_add_right n t) ψ)))⟫_ℂ := by
  rw [circuit,run_append,run_append,Draw.adjoint,beginGate,Draw.start_run,Draw.start_run,
    Draw.prepared e]
  simp only [map_sum,map_smul,inner_smul_left,sum_inner,marked,starRingEnd_apply]

end Panel

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Deck
section

/-! The generated active gate list occupies precisely the command
register and the payload made by the reversible stable sorter. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (header half bound room scratch packed slots remain)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

open PulseRoutePlace (relabel run_relabel relabel_length transport_apply)
open ClockLift (Bridge.value)
variable {K P W R : ℕ → ℕ}

open GroupRows (field count digit enough perm line data)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)
open PulseSlot (cap_letters)
open ClockLift.Cell (tailState)
variable {J j c N₀ : ℕ}

def execute (k m p w b s n : ℕ) (h : field k m w b ≤ n) (U : Circuit (s+m*n)) :=
  wrap k m p w (b^2) s (m*n) (relabel (along s (perm m h)) U)

theorem trace {F : Circuit a} {U : Circuit (s+m*n)} {l : ℕ}
    (p : ℕ) (h : field k m w b ≤ n) (ht : Trace F U l) :
    Trace F (execute k m p w b s n h U) l :=
  calls _ _ _ _ _ (Trace.permute _ ht)

theorem count_gates (p : ℕ) (h : field k m w b ≤ n) (U : Circuit (s+m*n)) :
    (execute k m p w b s n h U).length =
      2*(GroupFlat.circuit k m p w (b^2)).length + U.length := by
  rw [execute,price,relabel_length]

theorem turn_fast (hs : Fast S) (hm : Fast M) (hu : Fast U) (hv : Fast V) (hn : Fast N)
    (h : ∀ i, U i+V i ≤ N i) {A : ∀ i, Circuit (S i+M i*N i)}
    (hc : Generation.Uniform parameters _ A) :
    Generation.Uniform parameters (fun i => S i+M i*N i)
      (fun i => relabel (along (S i) (perm (M i) (h i))) (A i)) := by
  let f := fun i => GroupRows.pin (M i) (U i) (V i) (N i-(U i+V i))
  have hf : Fast (fun z : ℕ × ℕ => f z.1 z.2) := GroupRows.pin_fast hm hu hv hn
  exact ClockLift.Stripe.uniform (fun i => along (S i) (perm (M i) (h i)))
    (fun i => shift (S i) (f i)) (shift_fast (f:=f) hs hf)
    (fun i => shift_val (S i) (f i) (perm (M i) (h i)) (GroupRows.pin_eq _ _))
    (fadd hs (fmul hm hn)) hc

theorem compiler (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R)
    (hs : Fast S) (hn : Fast N)
    (h : ∀ i, field (K i) (M i) (W i) (R i) ≤ N i)
    {A : ∀ i, Circuit (S i+M i*N i)} (hc : Generation.Uniform parameters _ A) :
    let width := fun i => S i+(room (K i) (M i) (P i) (W i) ((R i)^2)+M i*N i)
    let program := fun i => execute (K i) (M i) (P i) (W i) (R i) (S i) (N i) (h i) (A i)
    Fast width ∧ Generation.Uniform parameters width program ∧
      Generation.Uniform parameters width (fun i => dagger (program i)) := by
  have ha : Fast (fun i => count (K i) (M i)) := by
    simp only [GroupRows.count_eq]
    exact RankScan.width_fast (fadd hk hm)
  have hd : Fast (fun i => digit (W i)) := by
    simp only [GroupRows.digit_eq]
    exact fadd hw (fast_const 1)
  have hb : Fast (fun i => (R i)^2) := by
    simp only [sq]
    exact fmul hr hr
  exact printed hk hm hp hw hb hs (fmul hm hn)
    (turn_fast hs hm ha (fmul hb hd) hn h hc)

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Panel TM
section

/-! Uniform outer averaging and explicit accounting include both transforms and the full reversible predicate. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Panel
variable (U : Circuit (n+t+k)) (h : Good (n+t) E)

theorem cost :
    1 ≤ (circuit U h).length ∧
    (circuit U h).length ≤ U.length + 2*(t^2+t) + 12*E.cost + 1 := by
  have hm := gate_cost (h.weaken (Nat.le_add_right (n+t) k))
  have hp := Draw.prepare_cost n t
  simp only [circuit,middle,beginGate,Draw.start,List.length_append,dagger_cost,widen_length]
  omega

variable {L T K : ℕ → ℕ} {G : ℕ → Expr} {C : ∀ q, Circuit (L q+T q+K q)}

theorem uniform (hl : Fast L) (ht : Fast T) (hk : Fast K) (hg : Direct G)
    (he : ∀ q, Good (L q+T q) (G q))
    (hc : Uniform parameters (fun q => L q+T q+K q) C) :
    Fast (fun q => room (L q+T q+K q) (G q)) ∧
    Uniform parameters (fun q => room (L q+T q+K q) (G q)) (fun q => circuit (C q) (he q)) := by
  obtain ⟨hw,hg',_⟩ := gate_uniform (nplus (nplus hl ht) hk) hg.family.direct
    hg.family.paired (fun q => (he q).weaken (Nat.le_add_right _ _))
  have hs := widen_uniform (Draw.uniform hl ht) hw (fun q => top (L q) (T q) (K q) (G q))
  have hm := TMAdjoint.uniform_append (widen_uniform hc hw (fun q => fits _ _))
    (widen_uniform hg' hw (fun _ => le_rfl))
  exact ⟨hw,TMAdjoint.uniform_append (TMAdjoint.uniform_append hs hm) (TMAdjoint.uniform_dagger hs)⟩

end Panel

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Placed
section

/-! The stored spectator may contain a superposition of different
sets of overflows. Only the active subspace participates in a call. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (header half bound room scratch packed slots remain)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

open PulseRoutePlace (relabel run_relabel relabel_length transport_apply)
open ClockLift (Bridge.value)
variable {K P W R : ℕ → ℕ}

open GroupRows (field count digit enough perm line data)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)
open PulseSlot (cap_letters)
open ClockLift.Cell (tailState)
variable {J j c N₀ : ℕ}

def embed (s : ℕ) (h : field k m w b ≤ n) (q : Requests p m) (x : Source p w k) :=
  (slot (layout s (m*n) (start_le k m p w (b^2))) (fixed (b^2) q x)).comp
    (PulseRoutePlace.transport (along s (perm m h))).toLinearIsometry

theorem embed_apply (h : field k m w b ≤ n) (q : Requests p m) (x : Source p w k)
    (v : Space (s+m*n)) : embed s h q x v =
    slot (layout s (m*n) (start_le k m p w (b^2))) (fixed (b^2) q x)
      (PulseRoutePlace.transport (along s (perm m h)) v) := rfl

theorem buffer_size (h : field k m w b ≤ n) : packed k m w (b^2) ≤ m*n :=
  (GroupRows.slot_capacity k m w b).ge.trans (Nat.mul_le_mul_left _ h)

theorem placed (h : field k m w b ≤ n) (q : Requests p m) (x : Source p w k)
    (z : Space s) {v : Space (m*n)}
    (hv : PulseRoutePlace.transport (perm m h) v = ket (data b n q x)) :
    run (prepare s (m*n) k m p w (b^2)) (input (m*n) (b^2) q x z) =
      embed s h q x (attach z v) := by
  rw [prepared _ _ _ (buffer_size h)]
  rw [embed_apply,transport_prefix,hv]
  rfl

theorem spun (h : field k m w b ≤ n) (q : Requests p m) (x : Source p w k)
    (U : Circuit (s+m*n)) (v : Space (s+m*n)) :
    run (place (layout s (m*n) (start_le k m p w (b^2)))
      (relabel (along s (perm m h)) U)) (embed s h q x v) = embed s h q x (run U v) := by
  rw [embed_apply,embed_apply,slot_run,run_relabel]

theorem performed (h : field k m w b ≤ n) (q : Requests p m) (x : Source p w k)
    (z : Space s) {v : Space (m*n)}
    (hv : PulseRoutePlace.transport (perm m h) v = ket (data b n q x))
    (U : Circuit (s+m*n)) :
    run (prepare s (m*n) k m p w (b^2))
      (run (execute k m p w b s n h U) (input (m*n) (b^2) q x z)) =
      embed s h q x (run U (attach z v)) := by
  rw [execute,wrap,run_append,run_append,run_dagger,
    LinearIsometryEquiv.apply_symm_apply,placed h q x z hv,spun]

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree
section

/-! The complete truncated-exponential sampling circuit acts on an arbitrary data slot in a shared matrix and length register. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}

structure Tree (n b p κ : ℕ) where
  loc : Window n (w b)
  table : Binary.result b p ≤ n
  pos : 0 < p
  enable : Expr
  valid : Good n enable

namespace Tree
variable (T : Tree n b p κ)

abbrev levels (κ : ℕ) := ShearGatesTaylor.depth κ
abbrev count (κ : ℕ) := levels κ+fraction κ
abbrev extra (b p κ : ℕ) := Sweep.past b p (levels κ) (levels κ)
abbrev coins (κ : ℕ) := Bits (levels κ) × Fin (2^fraction κ)
theorem levels_pos (κ : ℕ) : 0 < levels κ := Nat.succ_pos _

def sampleSpace (κ : ℕ) : coins κ ≃ Bits (count κ) :=
  Equiv.ofBijective (fun a => join a.1 (digits (fraction κ) a.2.val))
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      constructor
      · intro a b h
        obtain ⟨h₁,h₂⟩ := (UniformDigitCoin.join_eq _ _ _ _).mp h
        exact Prod.ext h₁ (Draw.digits_inj _ h₂)
      simp [count,Bits,pow_add]))

theorem coin_value (a : coins κ) :
    sampleSpace κ a = join a.1 (digits (fraction κ) a.2.val) := rfl

def sweep : Sweep (n+count κ) b p (levels κ) where
  loc := T.loc.enlarge _
  table := T.table.trans (Nat.le_add_right _ _)
  pos := T.pos
  height := levels_pos κ
  start := n
  bound := by unfold count; omega

def reject := Coins.reject n (levels κ) κ T.enable

theorem good : Good (n+count κ) T.reject :=
  Coins.reject_good le_rfl (levels_pos κ) (T.valid.weaken (Nat.le_add_right _ _))

def width := room (n+count κ+extra b p κ) T.reject

theorem pad : n ≤ T.width := Panel.pad n (count κ) (extra b p κ) T.reject

def circuit : Circuit T.width :=
  Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good

variable (R : T.loc.Bank)

def register (a : coins κ) : T.sweep.loc.Bank := R.extend (sampleSpace κ a)

theorem located (x : Bits n) (a : coins κ) :
    Located (read (join x (sampleSpace κ a))) n a.1 := by
  intro i
  rw [coin_value,read_right _ _ _ (by unfold count; omega),read_left _ _ _ i.isLt]

theorem selected (a : coins κ) : T.sweep.reads (T.register R a) a.1 :=
  fun _ => located _ _

theorem random (x : Bits n) (a : coins κ) :
    Reads (read (join x (sampleSpace κ a))) (n+levels κ) (fraction κ) a.2.val := by
  intro i hi
  rw [coin_value,Nat.add_assoc,read_right _ _ _ (by unfold count; omega),
    read_right _ _ _ hi,read_index _ ⟨i,hi⟩]
  rfl

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Vectors
section

/-! Coherent action of the executable call. The command can depend on
the source and request. The output is compared in the same clean space
and no measurement or projection is used. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (header half bound room scratch packed slots remain)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

open PulseRoutePlace (relabel run_relabel relabel_length transport_apply)
open ClockLift (Bridge.value)
variable {K P W R : ℕ → ℕ}

open GroupRows (field count digit enough perm line data)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)
open PulseSlot (cap_letters)
open ClockLift.Cell (tailState)
variable {J j c N₀ : ℕ}

structure Shot (s p k m w c : ℕ) where
  q : Requests p m
  hq : PulseRoute.Unique q
  x : Source p w k
  z : Space s
  R : Fin m → Input (2^w) (2*c) (ticks c)

namespace Shot
variable (u : Shot s p k m w c) (b j N₀ : ℕ) (hk : k ≤ J)

def beginState (n b : ℕ) := input (m*n) (b^2) u.q u.x u.z

def active := attach u.z (tailState N₀ b j (cap_letters w) (by positivity)
  (line b hk u.R u.q u.x))

def offset (J b j N₀ : ℕ) := embed s (enough k m J w b j c N₀) u.q u.x

theorem scan :
    let n := GroupRows.size k m J w b j c N₀
    run (prepare s (m*n) k m p w (b^2)) (u.beginState n b) =
    u.offset J b j N₀ (u.active b j N₀ hk) :=
  placed (enough k m J w b j c N₀) _ _ _ (GroupRows.prepared b j N₀ hk u.R u.q u.hq u.x)

theorem use (U : Circuit (s + m*GroupRows.size k m J w b j c N₀)) :
    let n := GroupRows.size k m J w b j c N₀
    let C := execute k m p w b s n (enough k m J w b j c N₀) U
    run (prepare s (m*n) k m p w (b^2)) (run C (u.beginState n b)) =
    u.offset J b j N₀ (run U (u.active b j N₀ hk)) :=
  performed (enough k m J w b j c N₀) _ _ _ (GroupRows.prepared b j N₀ hk u.R u.q u.hq u.x) U

end Shot
end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree Stop
section

/-! The rejection bit induces exactly the averaged stopping coefficient on the selected branch. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

def accept (κ : ℕ) (f : Bool) (a : coins κ) : ℂ :=
  if cut a.1 < levels κ ∧ (f = true ∨ cut a.1 = 0) then
    threshold (stop κ (cut a.1)) a.2.val else 0

theorem accepted (x : Bits n) (a : coins κ) :
    mask T.reject (join x (sampleSpace κ a)) = accept κ (T.enable.test (read x)) a := by
  have he : T.reject.test (read (join x (sampleSpace κ a))) = false ↔
      Coins.keep κ (levels κ) (T.enable.test (read x)) (cut a.1) a.2.val := by
    rw [reject,Coins.reject_ok (r:=a.2) (located _ _) (levels_pos _) (random x a),T.valid.append]
  unfold mask accept threshold
  rw [← Bool.not_eq_true] at he
  simp only [Coins.keep] at he
  split_ifs <;> tauto

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem stopping (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (u : Bits (levels κ)) (i j : ι) :
    ((2:ℂ)^fraction κ)⁻¹ * ∑ r, accept κ f (u,r) * (A ^ cut u) i j =
    Coins.branch κ A f (levels κ) 0 (cut u) i j := by
  by_cases hp : cut u < levels κ ∧ (f = true ∨ cut u = 0) <;>
    simp [hp,Coins.branch,accept,halt,Matrix.smul_apply,← Finset.sum_mul,mul_assoc]

theorem average (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (i j : ι) :
    ((2:ℂ)^count κ)⁻¹ * ∑ a : coins κ, accept κ f a * (A ^ cut a.1) i j =
    Coins.avg κ A f (levels κ) 0 i j := by
  rw [Coins.avg,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Fintype.sum_prod_type,
    count,pow_add,mul_inv,mul_assoc,Finset.mul_sum]
  simp only [stopping]

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Errors
section

/-! Exact coherent forward and inverse errors, allowing the final
letters, set of requests and coefficients to differ from the input. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (header half bound room scratch packed slots remain)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

open PulseRoutePlace (relabel run_relabel relabel_length transport_apply)
open ClockLift (Bridge.value)
variable {K P W R : ℕ → ℕ}

open GroupRows (field count digit enough perm line data)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)
open PulseSlot (cap_letters)
open ClockLift.Cell (tailState)
variable {J j c N₀ : ℕ}

variable {I L : Type*} [Fintype I] [Fintype L]

theorem loss (b j N₀ : ℕ) (hk : k ≤ J)
    (U : Circuit (s + m*GroupRows.size k m J w b j c N₀))
    (x : I → Shot s p k m w c) (y : L → Shot s p k m w c) (α : I → ℂ) (β : L → ℂ) :
    let n := GroupRows.size k m J w b j c N₀
    let C := execute k m p w b s n (enough k m J w b j c N₀) U
    let a := ∑ i, α i • (x i).beginState n b
    let z := ∑ i, β i • (y i).beginState n b
    let d := ‖(∑ i, α i • (x i).offset J b j N₀ (run U ((x i).active b j N₀ hk))) -
      (∑ i, β i • (y i).offset J b j N₀ ((y i).active b j N₀ hk))‖
    ‖run C a - z‖ = d ∧ ‖run (dagger C) z - a‖ = d := by
  intro n C a z d
  have he : ‖run C a - z‖ = d := by
    rw [← LinearIsometryEquiv.norm_map (run (prepare s (m*n) k m p w (b^2))) (_-_),map_sub]
    simp only [a,z,map_sum,map_smul]
    have ha := fun i => Shot.use (x i) b j N₀ hk U
    have hz := fun i => Shot.scan (y i) b j N₀ hk
    unfold C n d
    simp only [ha,hz]
  refine ⟨he,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run C) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree Row
section

/-! Contracting the two physical coin transforms evaluates the matrix polynomial simultaneously on all data amplitudes, without intermediate measurements. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def draw (κ : ℕ) (ψ : Space n) :=
  run (Draw.prepare n (count κ)) (ReachPad (Nat.le_add_right n _) ψ)

def observed (ψ : Space n) (x : Bits n) (a : coins κ) :=
  ⟪ReachPad (Nat.le_add_right (n+count κ) (extra b p κ)) (ket (join x (sampleSpace κ a))),
    run (show Circuit (n+count κ+extra b p κ) from T.sweep.circuit)
      (ReachPad (Nat.le_add_right (n+count κ) (extra b p κ)) (draw κ ψ))⟫_ℂ

theorem evaluate (A : Matrix ι ι ℂ) (g : ι → ℂ) (ψ : Space n) (x : Bits n) (i : ι)
    (h : ∀ a, T.observed ψ x a =
      ∑ j, (A ^ cut a.1) i j * (Draw.weight (count κ) * g j)) :
    ⟪ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) (ket x),
      run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)
      (ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) ψ)⟫_ℂ =
      ∑ j, Coins.avg κ A (T.enable.test (read x)) (levels κ) 0 i j * g j := by
  have hp := Panel.expectation (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good (sampleSpace κ) x ψ
  apply Eq.trans hp
  unfold observed draw at h
  simp only [T.accepted,h,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← average,← Draw.weight_sq]
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Alphabet
section

/-! Interface with the generated alphabet size, which is expressed
using the binary length of the small dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (header half bound room scratch packed slots remain)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

open PulseRoutePlace (relabel run_relabel relabel_length transport_apply)
open ClockLift (Bridge.value)
variable {K P W R : ℕ → ℕ}

open GroupRows (field count digit enough perm line data)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)
open PulseSlot (cap_letters)
open ClockLift.Cell (tailState)
variable {J j c N₀ : ℕ}

open ClockLift.Cell (restSize)
abbrev span (k m J w u b j c N₀ : ℕ) :=
  restSize J (2^PulseRoute.widthN (k+m)) u (2^w) b j c N₀

theorem contains (k m J b j c N₀ : ℕ) (hu : u = 2^(w+1)) :
    field k m w b ≤ span k m J w u b j c N₀ := by
  subst u
  exact enough _ _ _ _ _ _ _ _

namespace Shot

def live (x : Shot s p k m w c) (b j N₀ : ℕ) (hk : k ≤ J) (hu : u = 2^(w+1)) :=
  attach x.z (tailState N₀ b j (show 2*2^w ≤ u by rw [hu]; exact cap_letters w)
    (by rw [hu]; positivity) (line b hk x.R x.q x.x))

def located (x : Shot s p k m w c) (J b j N₀ : ℕ) (hu : u = 2^(w+1)) :=
  embed s (contains k m J b j c N₀ hu) x.q x.x

variable (x : Shot s p k m w c) (b j N₀ : ℕ) (hk : k ≤ J) (hu : u = 2^(w+1))

theorem scan_live :
    let n := span k m J w u b j c N₀
    run (prepare s (m*n) k m p w (b^2)) (x.beginState n b) =
    x.located J b j N₀ hu (x.live b j N₀ hk hu) := by
  subst u
  exact scan x b j N₀ hk

theorem use_live (U : Circuit (s + m*span k m J w u b j c N₀)) :
    let n := span k m J w u b j c N₀
    let C := execute k m p w b s n (contains k m J b j c N₀ hu) U
    run (prepare s (m*n) k m p w (b^2)) (run C (x.beginState n b)) =
    x.located J b j N₀ hu (run U (x.live b j N₀ hk hu)) := by
  subst u
  exact use x b j N₀ hk U

end Shot

variable {I L : Type*} [Fintype I] [Fintype L]

theorem difference (b j N₀ : ℕ) (hk : k ≤ J) (hu : u = 2^(w+1))
    (U : Circuit (s + m*span k m J w u b j c N₀))
    (x : I → Shot s p k m w c) (y : L → Shot s p k m w c) (α : I → ℂ) (β : L → ℂ) :
    let n := span k m J w u b j c N₀
    let C := execute k m p w b s n (contains k m J b j c N₀ hu) U
    let a := ∑ i, α i • (x i).beginState n b
    let z := ∑ i, β i • (y i).beginState n b
    let d := ‖(∑ i, α i • (x i).located J b j N₀ hu (run U ((x i).live b j N₀ hk hu))) -
      (∑ i, β i • (y i).located J b j N₀ hu ((y i).live b j N₀ hk hu))‖
    ‖run C a - z‖ = d ∧ ‖run (dagger C) z - a‖ = d := by
  intro n C a z d
  have he : ‖run C a - z‖ = d := by
    rw [← LinearIsometryEquiv.norm_map (run (prepare s (m*n) k m p w (b^2))) (_-_),map_sub]
    simp only [a,z,map_sum,map_smul]
    have ha := fun i => Shot.use_live (x i) b j N₀ hk hu U
    have hz := fun i => Shot.scan_live (y i) b j N₀ hk hu
    unfold C n d
    simp only [ha,hz]
  refine ⟨he,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run C) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree Apply
section

/-! The physical circuit provides simultaneous exact powers on all matrix and word amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)
variable (R : T.loc.Bank)

def basis (j : Sweep.Index b) := R.bits (digits (w b) j.val)
def coeffAt (ψ : Space n) (j : Sweep.Index b) := ψ (T.basis R j)

theorem spread (ψ : Space n) (a : coins κ) (j : Sweep.Index b) :
    draw κ ψ (T.sweep.code (T.register R a) j) = Draw.weight (count κ) * T.coeffAt R ψ j :=
  by
    have he : T.sweep.code (T.register R a) j = join (T.basis R j) (sampleSpace κ a) := rfl
    rw [he,draw,Draw.spread]
    rfl

theorem full {H : Block b p} (hh : ∀ v, packed H (read (R.bits v))) (ψ : Space n)
    (i : Sweep.Index b) :
    ⟪ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) (ket (T.basis R i)),
      run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)
      (ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) ψ)⟫_ℂ =
      ∑ j, Coins.avg κ (Sweep.transition H) (T.enable.test (read (T.basis R i)))
        (levels κ) 0 i j * T.coeffAt R ψ j := by
  refine T.evaluate (Sweep.transition H) (T.coeffAt R ψ) ψ (T.basis R i) i ?_
  intro a
  have h := T.sweep.power (T.register R a) (T.selected R a)
    (fun x => append_table (hh x) T.table (sampleSpace κ a)) le_rfl (draw κ ψ) i
  rw [min_eq_right (Coins.cut_le _)] at h
  exact h.trans (Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (T.spread R ψ a j))

theorem physical {H : Block b p} (hh : ∀ v, packed H (read (R.bits v))) (ψ : Space n)
    (i : Fin b) :
    ⟪ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) (ket (T.basis R (address i))),
      run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)
      (ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) ψ)⟫_ℂ =
      ∑ j : Fin b, Coins.avg κ (layer H) (T.enable.test (read (T.basis R (address i))))
        (levels κ) 0 i j * T.coeffAt R ψ (address j) := by
  refine T.evaluate (layer H) (fun j => T.coeffAt R ψ (address j)) ψ (T.basis R (address i)) i ?_
  intro a
  have h := T.sweep.physical (T.register R a) (T.selected R a)
    (fun x => append_table (hh x) T.table (sampleSpace κ a)) le_rfl (draw κ ψ) i
  rw [min_eq_right (Coins.cut_le _)] at h
  exact h.trans (Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (T.spread R ψ a (address j)))

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Evidence
section

/-! A bound statement for all pairs of coherent distributions. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.Window
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_run slot_ket)
open ClockLift (Bridge.first Bridge.last)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open scoped Classical
variable {s n t m p a u v g b : ℕ} {S M N G T U V : ℕ → ℕ}

open GroupFlat (header half bound room scratch packed slots remain)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

open PulseRoutePlace (relabel run_relabel relabel_length transport_apply)
open ClockLift (Bridge.value)
variable {K P W R : ℕ → ℕ}

open GroupRows (field count digit enough perm line data)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge (ticks)
open PulseSlot (cap_letters)
open ClockLift.Cell (tailState)
variable {J j c N₀ : ℕ}

def test (p b j N₀ : ℕ) (hu : u = 2^(w+1))
    (U : Circuit (s + m*span k m J w u b j c N₀)) : Prop :=
  ∀ (hk : k ≤ J) (I L : Type) [Fintype I] [Fintype L]
    (x : I → Shot s p k m w c) (y : L → Shot s p k m w c) (α : I → ℂ) (β : L → ℂ),
    let n := span k m J w u b j c N₀
    let C := execute k m p w b s n (contains k m J b j c N₀ hu) U
    let a := ∑ i, α i • (x i).beginState n b
    let z := ∑ i, β i • (y i).beginState n b
    let d := ‖(∑ i, α i • (x i).located J b j N₀ hu (run U ((x i).live b j N₀ hk hu))) -
      (∑ i, β i • (y i).located J b j N₀ hu ((y i).live b j N₀ hk hu))‖
    ‖run C a - z‖ = d ∧ ‖run (dagger C) z - a‖ = d

theorem check (p b j N₀ : ℕ) (hu : u = 2^(w+1))
    (U : Circuit (s + m*span k m J w u b j c N₀)) :
    test p b j N₀ hu U := fun hk _ _ _ _ x y α β => difference b j N₀ hk hu U x y α β

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree TM
section

/-! The full controlled exponential sampler is generated on a single binary key from the dimension, precision, data offset and controller. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

open OriginalAlphabet.Hot.Actual (fast_clog)

abbrev size := room (n+count κ+extra b p κ) T.reject
abbrev includeAt := Panel.pad n (count κ) (extra b p κ) T.reject
abbrev machine := Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good

def charge := Sweep.charge b p (levels κ) +
  2*(count κ^2+count κ) + 12*T.reject.cost + 1

theorem cost : 1 ≤ T.machine.length ∧ T.machine.length ≤ T.charge := by
  have h := Panel.cost (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good
  have hs := T.sweep.cost.2
  exact ⟨h.1,h.2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs _) _) _)⟩

variable {L B P K : ℕ → ℕ} {U : ∀ q, Tree (L q) (B q) (P q) (K q)}

structure Inputs (U : ∀ q, Tree (L q) (B q) (P q) (K q)) : Prop where
  length : Fast L
  dim : Fast B
  precision : Fast P
  levels : Small K
  offset : Fast (fun q => (U q).loc.a)
  enable : Direct (fun q => (U q).enable)

theorem Inputs.count (h : Inputs U) : Fast (fun q => Tree.count (K q)) :=
  nplus (Coins.depth_small h.levels).binary (Coins.bits_small h.levels).binary

theorem Inputs.extra (h : Inputs U) : Fast (fun q => Tree.extra (B q) (P q) (K q)) := by
  have hd := (Coins.depth_small h.levels).binary
  exact nprod hd (Focus.reserve_fast h.dim h.precision (nplus (fast_const 1)
    (nprod (fast_const (8+2)) hd)))

theorem Inputs.sweep (h : Inputs U) : Sweep.Inputs (fun q => (U q).sweep) :=
  ⟨nplus h.length h.count,h.dim,h.precision,(Coins.depth_small h.levels).binary,h.offset,h.length⟩

theorem generated (h : Inputs U) :
    Fast (fun q => (U q).size) ∧
    Uniform parameters (fun q => (U q).size) (fun q => (U q).machine) :=
  Panel.uniform h.length h.count h.extra
    (Coins.reject_fast (G:=fun q => (U q).enable) h.length (Coins.depth_small h.levels)
      h.levels h.enable) (fun q => (U q).good) (Sweep.uniform h.sweep)

theorem inverse (h : Inputs U) :
    Uniform parameters (fun q => (U q).size) (fun q => dagger (U q).machine) :=
  TMAdjoint.uniform_dagger (generated h).2

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Sectors
section

/-! Every physical bit string determines a matrix and a unique data fiber. This includes unpromised and padded states needed in adjoint estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Binary (readPair matrix componentOrder flatten_at Board.Site)
theorem decode_matrix (x : Bits (Binary.result b p)) : ∃ H : Block b p, Binary.matrix H = x := by
  let g := fun u : Binary.Board.Site b =>
    fun i : Fin p => x (finProdFinEquiv (componentOrder b u,i))
  let v := fun u : Binary.Board.Site b => BitVec.ofFin ((Draw.bits p).symm (g u))
  let H : Block b p := (fun i j => v (false,i,j),fun i j => v (true,i,j))
  have he (u : Binary.Board.Site b) : readPair H u = v u := by
    rcases u with ⟨a,i,j⟩
    cases a <;> rfl
  refine ⟨H,?_⟩
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv : Fin (2*(b*b)) × Fin p ≃ _).surjective i
  obtain ⟨u,rfl⟩ := (componentOrder b).surjective j
  rw [Binary.matrix,flatten_at,Equiv.symm_apply_apply,he]
  exact congrFun ((Draw.bits p).apply_symm_apply (g u)) k

namespace Window
variable (W : Window n m)

def frame (x : Bits n) : W.Bank where
  bits u j := if h : ∃ i, W.atBit i = j then u (Classical.choose h) else x j
  data u i := by
    have h : ∃ j, W.atBit j = W.atBit i := ⟨i,rfl⟩
    rw [dif_pos h,W.inj (Classical.choose_spec h)]
  fixed u v j h := by
    have hh : ¬ ∃ i, W.atBit i = j := fun ⟨i,he⟩ => h i he.symm
    rw [dif_neg hh,dif_neg hh]

theorem exhaustive (x : Bits n) : ∃ u, (W.frame x).bits u = x := by
  refine ⟨x ∘ W.atBit,?_⟩
  funext j
  unfold frame
  dsimp only [Function.comp_apply]
  split
  · rename_i h
    exact congrArg x (Classical.choose_spec h)
  rfl

theorem unique (R S : W.Bank) (u v : Bits m) (he : R.bits u = S.bits v) :
    u = v ∧ ∀ y, R.bits y = S.bits y := by
  constructor
  · funext i
    exact (R.data _ _).symm.trans ((congrFun he _).trans (S.data _ _))
  intro y
  funext i
  by_cases hi : ∃ j, i = W.atBit j
  · obtain ⟨j,rfl⟩ := hi
    rw [R.data,S.data]
  exact (R.fixed y u i (not_exists.mp hi)).trans
    ((congrFun he i).trans (S.fixed v y i (not_exists.mp hi)))

theorem has_matrix (R : W.Bank) (ht : Binary.result b p ≤ W.a) :
    ∃ H : Block b p, ∀ y, packed H (read (R.bits y)) := by
  obtain ⟨H,h⟩ := decode_matrix (b:=b) (p:=p) (fun i => read (R.bits (zeros _)) i.val)
  refine ⟨H,fun y i => ?_⟩
  rw [h]
  have hi := i.isLt.trans_le (ht.trans ((Nat.le_add_right _ _).trans W.bound))
  simp only [Packed.read,dif_pos hi]
  apply R.fixed
  intro j he
  have he' : i.val = W.a + j.val := congrArg Fin.val he
  omega

end Window

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Separate
section

/-! Neither padded addresses nor a different matrix or length sector can receive clean amplitude from a valid input sector. -/
set_option autoImplicit false
set_option maxHeartbeats 135000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

theorem isolated (H : Block b p) (f : Bool) (i j : Sweep.Index b)
    (hi : ¬ i.val < b) (hne : i ≠ j) :
    Coins.avg κ (Sweep.transition H) f d 0 i j = 0 := by
  have hz (k : ℕ) : (Sweep.transition H ^ k) i j = 0 := by
    cases k with
    | zero => simp [hne]
    | succ k =>
      rw [pow_succ',Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun x _ => (mul_eq_zero_of_left
        (Focus.mean_bad H i x (Or.inl hi)) _))
  simp only [Coins.avg,Matrix.smul_apply,Matrix.sum_apply]
  have hb (u : Bits d) : Coins.branch κ (Sweep.transition H) f d 0 (cut u) i j = 0 := by
    unfold Coins.branch
    split <;> simp [hz]
  simp [hb]

variable (R : T.loc.Bank)
def name (i : Fin b) := T.basis R (address i)
theorem valid_inj : Function.Injective (T.name R) := by
  intro i j h
  exact address_injective _ (Draw.digits_inj (w b) (R.bits_inj h))

theorem exhaustive (x : Bits n) : ∃ S : T.loc.Bank, ∃ i, T.basis S i = x := by
  obtain ⟨u,h⟩ := T.loc.exhaustive x
  obtain ⟨i,rfl⟩ := (Draw.bits (w b)).surjective u
  exact ⟨_,i,h⟩

theorem same_bank (S : T.loc.Bank) (i : Sweep.Index b) (j : Fin b)
    (h : T.basis S i = T.name R j) :
    i = address j ∧ ∀ k, T.basis S k = T.basis R k := by
  obtain ⟨he,hall⟩ := T.loc.unique S R _ _ h
  exact ⟨Draw.digits_inj (w b) he,fun k => hall _⟩

theorem outside (ht : Binary.result b p ≤ T.loc.a)
    (x : Bits n) (hx : ∀ i, x ≠ T.name R i)
    (ψ : Space n) (hs : ∀ y, (∀ i, y ≠ T.name R i) → ψ y = 0) :
    ⟪ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) (ket x),run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good) (ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) ψ)⟫_ℂ = 0 := by
  obtain ⟨S,i,rfl⟩ := T.exhaustive x
  obtain ⟨H,hh⟩ := T.loc.has_matrix S ht
  refine (T.full S hh ψ i).trans (Finset.sum_eq_zero ?_)
  intro j _
  by_cases he : ∃ k, T.basis S j = T.name R k
  · obtain ⟨k,hk⟩ := he
    obtain ⟨hj,hall⟩ := T.same_bank R S _ _ hk
    have hi : ¬ i.val < b := by
      intro hi
      exact hx ⟨i.val,hi⟩ (hall i)
    have hne : i ≠ j := by
      rintro rfl
      exact hx k hk
    rw [isolated H _ _ _ hi hne,zero_mul]
  exact mul_eq_zero_of_right _ (hs _ (not_exists.mp he))

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Projection
section

/-! The clean-register projector is defined by the physical zero-padding isometry, independent of any promise on the data. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

def pin (x : Bits n) := ReachPad h (ket x)
def point (i : Fin b) := pin h (f i)
def proj : Space N →ₗ[ℂ] Space N :=
  { toFun := fun z => ∑ x, ⟪pin h x,z⟫_ℂ • pin h x
    map_add' := by intro x y; simp [inner_add_right,add_smul,Finset.sum_add_distrib]
    map_smul' := by intro a v; simp [inner_smul_right,mul_smul,Finset.smul_sum] }

theorem delta (x y : Bits n) : ⟪pin h x,pin h y⟫_ℂ = if x = y then 1 else 0 := by
  rw [pin,pin,LinearIsometry.inner_map_map,Draw.ket_delta]

theorem projected (x : Bits n) : proj h (pin h x) = pin h x := by
  change (∑ y, ⟪pin h y,pin h x⟫_ℂ • pin h y) = _
  simp [delta,ite_smul]

theorem equal (x y : Space N) (he : ∀ i, ⟪pin h i,x⟫_ℂ = ⟪pin h i,y⟫_ℂ) :
    proj h x = proj h y := by
  change (∑ i, ⟪pin h i,x⟫_ℂ • pin h i) = ∑ i, ⟪pin h i,y⟫_ℂ • pin h i
  simp only [he]

def column (A : Mat b) (j : Fin b) :=
  ∑ i, A i j • point h f i

theorem project_col (A : Mat b) (j : Fin b) : proj h (column h f A j) = column h f A j := by
  simp only [column,map_sum,map_smul,point,projected]

theorem col_inner (A : Mat b) (j : Fin b) (x : Bits n) :
    ⟪pin h x,column h f A j⟫_ℂ = ∑ i, A i j * (if x = f i then 1 else 0) := by
  simp only [column,point,inner_sum,inner_smul_right,delta]

theorem at_point (hf : Function.Injective f) (A : Mat b) (i j : Fin b) :
    ⟪point h f i,column h f A j⟫_ℂ = A i j := by
  rw [point,col_inner]
  simp [hf.eq_iff]

structure Sector (U : UnitaryOn N) (A : Mat b) : Prop where
  forward : ∀ j, proj h (U (point h f j)) = column h f A j
  inverse : ∀ j, proj h (U.symm (point h f j)) = column h f (star A) j

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Sector
section

/-! Compression on arbitrary inputs and clean-output separation give both directions of the selected subspace identity. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

theorem from_rows (U : UnitaryOn N) (A : Mat b) (hf : Function.Injective f)
    (row : ∀ i ψ, ⟪point h f i,U (ReachPad h ψ)⟫_ℂ = ∑ j, A i j * ψ (f j))
    (out : ∀ x, (∀ i, x ≠ f i) → ∀ ψ, (∀ y, (∀ i, y ≠ f i) → ψ y = 0) →
      ⟪pin h x,U (ReachPad h ψ)⟫_ℂ = 0) : Sector h f U A := by
  constructor
  · intro j
    rw [← project_col h f A j]
    apply equal
    intro x
    by_cases hx : ∃ i, x = f i
    · obtain ⟨i,rfl⟩ := hx
      refine Eq.trans ?_ (at_point h f hf A i j).symm
      change ⟪point h f i,U (ReachPad h (ket (f j)))⟫_ℂ = _
      rw [row]
      simp [ket,EuclideanSpace.single,PiLp.single_apply,hf.eq_iff]
    have hz (y : Bits n) (hy : ∀ i, y ≠ f i) : ket (f j) y = 0 := by
      simp [ket,EuclideanSpace.single,hy j]
    change ⟪pin h x,U (ReachPad h (ket (f j)))⟫_ℂ = _
    rw [out x (not_exists.mp hx) _ hz,col_inner]
    simp [not_exists.mp hx]
  · intro i
    rw [← project_col h f (star A) i]
    apply equal
    intro x
    rw [← U.inner_map_map (pin h x) (U.symm _),LinearIsometryEquiv.apply_symm_apply,
      ← inner_conj_symm]
    change (starRingEnd ℂ) ⟪point h f i,U (ReachPad h (ket x))⟫_ℂ = _
    rw [row,col_inner]
    simp only [map_sum,ket,EuclideanSpace.single,PiLp.single_apply,map_mul,
      Matrix.star_apply,starRingEnd_apply]
    exact Finset.sum_congr rfl fun j _ => by by_cases he : x = f j <;> simp [he,Ne.symm]

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Tree Sector
section

/-! Both actions of the implemented sampler have the exact Horner compression, with no clean leakage to a different matrix, address or inactive word. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

theorem from_values (h : n ≤ N) (f : Fin b → Bits n) (U : UnitaryOn N) (A : Mat b)
    (hf : Function.Injective f)
    (row : ∀ i ψ, ⟪ReachPad h (ket (f i)),U (ReachPad h ψ)⟫_ℂ = ∑ j, A i j * ψ (f j))
    (out : ∀ x, (∀ i, x ≠ f i) → ∀ ψ, (∀ y, (∀ i, y ≠ f i) → ψ y = 0) →
      ⟪ReachPad h (ket x),U (ReachPad h ψ)⟫_ℂ = 0) : Boost.Sector h f U A :=
  Boost.from_rows h f U A hf row out

variable (R : T.loc.Bank)

theorem sector (ht : Binary.result b p ≤ T.loc.a)
    {H : Block b p} (hh : ∀ v, packed H (read (R.bits v)))
    {f : Bool} (he : ∀ v, T.enable.test (read (R.bits v)) = f) :
    Boost.Sector (Panel.pad n (count κ) (extra b p κ) T.reject) (T.name R) (run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good))
      (Coins.avg κ (layer H) f (levels κ) 0) := by
  refine from_values _ _ _ _ (T.valid_inj R) ?_ ?_
  · intro i ψ
    have hr := T.physical R hh ψ i
    rw [show T.enable.test (read (T.basis R (address i))) = f from he _] at hr
    unfold coeffAt at hr
    unfold name
    exact hr
  intro x hx ψ hs
  exact T.outside R ht x hx ψ hs

def reduced (κ : ℕ) (H : Block b p) (f : Bool) : Mat b :=
  if f then kernel κ H (levels κ) 0 else (2:ℂ)⁻¹ • (1 : Mat b)

theorem compressed (ht : Binary.result b p ≤ T.loc.a)
    {H : Block b p} (hh : ∀ v, packed H (read (R.bits v)))
    {f : Bool} (he : ∀ v, T.enable.test (read (R.bits v)) = f) :
    Boost.Sector (Panel.pad n (count κ) (extra b p κ) T.reject) (T.name R) (run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)) (reduced κ H f) := by
  have h := T.sector R ht hh he
  have ha : Coins.avg κ (layer H) f (levels κ) 0 = reduced κ H f := by
    cases f
    · exact Coins.disabled κ _ (2*κ+1+1)
    exact Coins.enabled _ _ _ _
  rw [ha] at h
  exact h

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Boost
section

/-! One oblivious amplification round has clean polynomial 3A − 4AA†A. The proof uses the actual adjoint and the full clean projector. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

def mark (z : Space N) := z - (2:ℂ) • proj h z
def reflect (z : Space N) := (2:ℂ) • proj h z - z
def step (U : UnitaryOn N) (z : Space N) := U (reflect h (U.symm (mark h (U z))))
def poly (A : Mat b) := (3:ℂ) • A - (4:ℂ) • (A * (star A * A))

theorem apply_column {U : UnitaryOn N} {A : Mat b}
    (ha : ∀ j, proj h (U (point h f j)) = column h f A j) (B : Mat b) (j : Fin b) :
    proj h (U (column h f B j)) = column h f (A*B) j := by
  simp only [column,map_sum,map_smul,ha,Matrix.mul_apply,Finset.sum_smul]
  simp only [column,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by rw [mul_comm]))

theorem scale_column (A B : Mat b) (z w : ℂ) (j : Fin b) :
    column h f (z • A - w • B) j = z • column h f A j - w • column h f B j := by
  simp only [column,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_smul,mul_smul,
    Finset.sum_sub_distrib,Finset.smul_sum]

theorem polynomial {U : UnitaryOn N} {A : Mat b} (ha : Sector h f U A) (j : Fin b) :
    proj h (step h U (point h f j)) = column h f (poly A) j := by
  have hp : proj h (point h f j) = point h f j := projected h _
  rw [step,reflect,mark,poly,scale_column]
  simp only [map_sub,map_smul,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply,
    ha.forward,hp,apply_column h f ha.inverse,apply_column h f ha.forward,project_col]
  module

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Reflection
section

/-! A bounded Boolean test of the unused suffix realizes the two complementary clean-space reflections. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

def zeroTail (n N : ℕ) := every (N-n) fun i => neg (bit (n+i))
theorem tail_ok (h : n ≤ N) : Good N (zeroTail n N) :=
  Good.every (fun _ hi => (atom (by omega)).neg) (fun _ _ => rfl)

theorem tail_test (x : Bits n) (y : Bits t) :
    (zeroTail n (n+t)).test (read (join x y)) = true ↔ y = zeros t := by
  rw [zeroTail,all_test,Nat.add_sub_cancel_left]
  constructor
  · intro he
    funext i
    have hr := he i.val i.isLt
    change (!read (join x y) (n+i.val)) = true at hr
    rw [Bool.not_eq_true',read_right _ _ _ i.isLt,read_index _ i] at hr
    exact hr
  rintro rfl i hi
  change (!read (join x (zeros t)) (n+i)) = true
  rw [read_right _ _ _ hi,read_index _ ⟨i,hi⟩]
  rfl

theorem projector (x : Bits N) :
    proj h (ket x) = if (zeroTail n N).test (read x) then ket x else 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a,b,rfl⟩ := UniformDigitCoin.join_surj (n:=n) (a:=t) x
  by_cases hb : b = zeros t
  · rw [if_pos ((tail_test a b).mpr hb),hb]
    have he : ket (join a (zeros t)) = pin h a := by
      rw [pin,ReachPad_add,NandCompiler.clean_ket]
    rw [he,projected]
  rw [if_neg (mt (tail_test a b).mp hb)]
  change (∑ i, ⟪pin h i,ket (join a b)⟫_ℂ • pin h i) = 0
  simp [pin,ReachPad_add,NandCompiler.clean_ket,Draw.ket_delta,UniformDigitCoin.join_eq,Ne.symm hb]

theorem mark_basis (x : Bits N) :
    mark h (ket x) = if (zeroTail n N).test (read x) then -(ket x) else ket x := by
  rw [mark,projector]
  split <;> module

theorem reflect_basis (x : Bits N) :
    reflect h (ket x) = if (zeroTail n N).test (read x) then ket x else -(ket x) := by
  rw [reflect,projector]
  split <;> module

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Mirrors
section

/-! Two reversible quarter turns per reflection return the entire test workspace to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

def width (n N : ℕ) := room N (neg (zeroTail n N))
theorem extra (n N : ℕ) : N ≤ width n N := fits _ _
theorem bound (n N : ℕ) : room N (zeroTail n N) ≤ width n N := by
  unfold width room flatWidth scratchSize neg
  dsimp only
  omega

def signal := raised (tail_ok h) (bound n N) ++ raised (tail_ok h) (bound n N)
def mirror := raised (tail_ok h).neg (show room N (neg (zeroTail n N)) ≤ width n N from le_rfl) ++ raised (tail_ok h).neg (show room N (neg (zeroTail n N)) ≤ width n N from le_rfl)

theorem signal_ket (x : Bits N) :
    run (signal h) (ReachPad (extra n N) (ket x)) =
      ReachPad (extra n N) (mark h (ket x)) := by
  have he := raised_run (tail_ok h) (bound n N) (extra n N) x
    (x:=read x) (fun i => (read_index _ _).symm)
  rw [signal,run_append,he,map_smul,he,mark_basis,smul_smul]
  split <;> simp [Complex.I_mul_I]

theorem mirror_ket (x : Bits N) :
    run (mirror h) (ReachPad (extra n N) (ket x)) =
      ReachPad (extra n N) (reflect h (ket x)) := by
  have he := raised_run (tail_ok h).neg (show room N (neg (zeroTail n N)) ≤ width n N from le_rfl) (extra n N) x
    (x:=read x) (fun i => (read_index _ _).symm)
  rw [mirror,run_append,he,map_smul,he,reflect_basis,smul_smul]
  cases hz : (zeroTail n N).test (read x) <;> simp [neg,hz,Complex.I_mul_I]

theorem signal_run (ψ : Space N) :
    run (signal h) (ReachPad (extra n N) ψ) = ReachPad (extra n N) (mark h ψ) := by
  rw [← NandCompiler.expand ψ]
  simp only [map_sum,map_smul,signal_ket,mark,map_sub,Finset.smul_sum,smul_sub,
    Finset.sum_sub_distrib,smul_comm (2:ℂ)]

theorem mirror_run (ψ : Space N) :
    run (mirror h) (ReachPad (extra n N) ψ) = ReachPad (extra n N) (reflect h ψ) := by
  rw [← NandCompiler.expand ψ]
  simp only [map_sum,map_smul,mirror_ket,reflect,map_sub,Finset.smul_sum,smul_sub,
    Finset.sum_sub_distrib,smul_comm (2:ℂ)]

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Amplified
section

/-! A fully specified physical list implements one amplification round, exposing its entire compressed matrix and returning all reflection workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

def program (U : Circuit N) :=
  widen (extra n N) U ++ signal h ++ widen (extra n N) (dagger U) ++
    mirror h ++ widen (extra n N) U

theorem run_program (U : Circuit N) (ψ : Space N) :
    run (program h U) (ReachPad (extra n N) ψ) =
      ReachPad (extra n N) (step h (run U) ψ) := by
  rw [program,run_append,run_append,run_append,run_append,widen_run,signal_run,widen_run,
    mirror_run,widen_run,run_dagger]
  rfl

theorem proj_lift (q : N ≤ m) (z : Space N) :
    proj (h.trans q) (ReachPad q z) = ReachPad q (proj h z) := by
  have he (i : Bits n) : pin (h.trans q) i = ReachPad q (pin h i) :=
    (ReachPad_comp h q _).symm
  change (∑ x, ⟪pin (h.trans q) x,ReachPad q z⟫_ℂ • pin (h.trans q) x) =
    ReachPad q (∑ x, ⟪pin h x,z⟫_ℂ • pin h x)
  simp only [map_sum,map_smul,he,LinearIsometry.inner_map_map]

theorem amplified {U : Circuit N} {A : Mat b} (ha : Sector h f (run U) A) (j : Fin b) :
    proj (h.trans (extra n N)) (run (program h U) (point (h.trans (extra n N)) f j)) =
      column (h.trans (extra n N)) f (poly A) j := by
  have he (i : Fin b) : point (h.trans (extra n N)) f i =
      ReachPad (extra n N) (point h f i) := (ReachPad_comp _ _ _).symm
  rw [he,run_program h,proj_lift h,polynomial h f ha]
  simp only [column,map_sum,map_smul,he]

def overhead (n N : ℕ) := 4*(24*(neg (zeroTail n N)).cost+3)

theorem cost (U : Circuit N) :
    U.length ≤ (program h U).length ∧ (program h U).length ≤ 3*U.length + overhead n N := by
  have hs := raised_cost (tail_ok h) (bound n N)
  have hm := raised_cost (tail_ok h).neg
    (show room N (neg (zeroTail n N)) ≤ width n N from le_rfl)
  have ho : (zeroTail n N).cost ≤ (neg (zeroTail n N)).cost := Nat.le_succ _
  simp only [program,signal,mirror,overhead,List.length_append,widen_length,dagger_cost]
  omega

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Boost TM
section

/-! Uniform binary printers for the actual amplification circuit, including the nominal adjoint and both complete workspace tests. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

variable {L W : ℕ → ℕ} {U : ∀ q, Circuit (W q)}

theorem predicate (hl : Fast L) (hw : Fast W) :
    Direct (fun q => zeroTail (L q) (W q)) := by
  intro v hv
  exact Printable.every (F:=fun z j => neg (bit (L (v z)+j)))
    (nat_sub.comp ((hw.comp hv).pair (hl.comp hv)))
    (fun hj => (print_bit (nplus (hl.comp hv) hj)).neg)

theorem width_fast (hl : Fast L) (hw : Fast W) :
    Fast (fun q => width (L q) (W q)) :=
  flatWidth_fast hw (fast_const 0) (nplus (predicate hl hw fast_id).cost (fast_const 1))

theorem uniform (hl : Fast L) (hw : Fast W) (h : ∀ q, L q ≤ W q)
    (hu : Uniform parameters W U) :
    Uniform parameters (fun q => width (L q) (W q)) (fun q => program (h q) (U q)) := by
  have hm := width_fast hl hw
  have hs := uniform_raised hw hm (Direct.family (predicate hl hw))
    (fun q => tail_ok (h q)) (fun _ => bound _ _)
  have hd := uniform_raised hw hm (Direct.family (G:=fun q => neg (zeroTail (L q) (W q))) (fun hi => (predicate hl hw hi).neg))
    (fun q => (tail_ok (h q)).neg) (fun _ => le_rfl)
  have ha := widen_uniform hu hm (fun q => extra (L q) (W q))
  have hi := widen_uniform (TMAdjoint.uniform_dagger hu) hm (fun q => extra (L q) (W q))
  have hx := TMAdjoint.uniform_append ha (TMAdjoint.uniform_append hs hs)
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (TMAdjoint.uniform_append hx hi) (TMAdjoint.uniform_append hd hd)) ha

theorem inverse (hl : Fast L) (hw : Fast W) (h : ∀ q, L q ≤ W q)
    (hu : Uniform parameters W U) :
    Uniform parameters (fun q => width (L q) (W q)) (fun q => dagger (program (h q) (U q))) :=
  TMAdjoint.uniform_dagger (uniform hl hw h hu)

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Boost Error
section

/-! A quantitative operator-norm estimate for the amplification polynomial and its value at half a unitary. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

theorem product {A B C D : Mat b} (ha : ‖A‖ ≤ 1) (hd : ‖D‖ ≤ 1) :
    ‖A*C-B*D‖ ≤ ‖A-B‖+‖C-D‖ := by
  rw [show A*C-B*D = (A-B)*D + A*(C-D) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hd))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)))

variable [NeZero b]

theorem lipschitz {A B : Mat b} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖poly A - poly B‖ ≤ 15*‖A-B‖ := by
  have hs : ‖star A‖ ≤ 1 := (norm_star _).trans_le ha
  have hd : ‖star B*B‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ((norm_star _).trans_le hb))
  have hh := product (B:=star B) (C:=A) hs hb
  rw [← star_sub,norm_star] at hh
  have hz := product (B:=B) (C:=star A*A) ha hd
  rw [poly,poly,sub_sub_sub_comm,← smul_sub,← smul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  norm_num
  linarith

theorem exact {V : Mat b} (hv : V ∈ unitary (Mat b)) :
    poly ((2:ℂ)⁻¹ • V) = V := by
  have he : star V * V = 1 := (Unitary.mem_iff.mp hv).1
  simp only [poly,star_smul,star_inv₀,star_ofNat,smul_mul_assoc,mul_smul_comm,he,mul_one]
  module

theorem error {V A : Mat b} (hv : V ∈ unitary (Mat b)) (hd : δ ≤ (2:ℝ)⁻¹)
    (he : ‖A-(2:ℂ)⁻¹ • V‖ ≤ δ) : ‖poly A - V‖ ≤ 15*δ := by
  have hb : ‖(2:ℂ)⁻¹ • V‖ = (2:ℝ)⁻¹ := by
    rw [norm_smul,norm_inv,Complex.norm_ofNat,CStarRing.norm_of_mem_unitary hv,mul_one]
  have ha : ‖A‖ ≤ 1 := by
    have hh := norm_sub_norm_le A ((2:ℂ)⁻¹ • V)
    linarith
  have hx := lipschitz ha (B:=(2:ℂ)⁻¹ • V) (by linarith)
  rw [exact hv] at hx
  exact hx.trans (by gcongr)

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Tree Amp
section

/-! The amplified list has an exact clean matrix on all address sectors, with a dyadic operator error estimate for promised self-adjoint inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

abbrev compiled := Boost.program (Panel.pad n (count κ) (extra b p κ) T.reject) (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)
abbrev total := Boost.width n (room (n+count κ+extra b p κ) T.reject)
theorem fit : n ≤ T.total := (Panel.pad n (count κ) (extra b p κ) T.reject).trans (Boost.extra _ _)

def oneChunk (j : ℕ) (H : Block b (j+3)) (f : Bool) : Mat b :=
  if f then exp (generator j H) else 1

def realized (κ : ℕ) (H : Block b p) (f : Bool) := Boost.poly (reduced κ H f)

theorem amplified (R : T.loc.Bank) (ht : Binary.result b p ≤ T.loc.a)
    {H : Block b p} (hh : ∀ v, packed H (read (R.bits v)))
    {f : Bool} (he : ∀ v, T.enable.test (read (R.bits v)) = f) (i : Fin b) :
    Boost.proj ((Panel.pad n (count κ) (extra b p κ) T.reject).trans (Boost.extra n (room (n+count κ+extra b p κ) T.reject))) (run (Boost.program (Panel.pad n (count κ) (extra b p κ) T.reject) (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)) (Boost.point ((Panel.pad n (count κ) (extra b p κ) T.reject).trans (Boost.extra n (room (n+count κ+extra b p κ) T.reject))) (T.name R) i)) =
      Boost.column ((Panel.pad n (count κ) (extra b p κ) T.reject).trans (Boost.extra n (room (n+count κ+extra b p κ) T.reject))) (T.name R) (realized κ H f) i := by
  exact Boost.amplified (Panel.pad n (count κ) (extra b p κ) T.reject) (T.name R) (U:=(Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)) (T.compressed R ht hh he) i

theorem one_unitary [NeZero b] {H : Block b (j+3)} (hs : IsSelfAdjoint (decode j H)) (f : Bool) :
    oneChunk j H f ∈ unitary (Mat b) := by
  cases f
  · exact (unitary (Mat b)).one_mem
  exact generator_unitary hs

theorem one_error [NeZero b] (hk : 0 < κ) {H : Block b (j+3)} (hs : IsSelfAdjoint (decode j H))
    (hv : ‖decode j H‖ ≤ 1) (f : Bool) :
    ‖realized κ H f - oneChunk j H f‖ ≤ 15*((2:ℝ)⁻¹^κ)^2 := by
  apply Boost.error (one_unitary hs _)
  · rw [← pow_mul]
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
      (show 1 ≤ κ*2 by omega)).trans_eq (pow_one _)
  cases f
  · change ‖(2:ℂ)⁻¹ • (1 : Mat b) - (2:ℂ)⁻¹ • (1 : Mat b)‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  exact kernel_error κ hv

theorem full_power [NeZero b] (H : Block b (j+3)) (f : Bool) :
    oneChunk j H f ^ chunks b = if f then target j H else 1 := by
  cases f
  · exact one_pow _
  exact generator_full H

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Tree Ready
section

/-! One uniform printer covers the entire amplified slice, the inverse, its size and explicit gate allowance. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

def allowance := 3*T.charge + Boost.overhead n T.size

theorem economy : 1 ≤ T.compiled.length ∧ T.compiled.length ≤ T.allowance := by
  have hc := Boost.cost T.includeAt T.machine
  exact ⟨T.cost.1.trans hc.1,hc.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 T.cost.2) _)⟩

variable {L B P K : ℕ → ℕ} {U : ∀ q, Tree (L q) (B q) (P q) (K q)}

theorem ready (h : Inputs U) :
    Fast (fun q => (U q).total) ∧
    Uniform parameters (fun q => (U q).total) (fun q => (U q).compiled) ∧
    Uniform parameters (fun q => (U q).total) (fun q => dagger (U q).compiled) := by
  obtain ⟨hw,hc⟩ := generated h
  have hu := Boost.uniform h.length hw (fun q => (U q).includeAt) hc
  exact ⟨Boost.width_fast h.length hw,hu,TMAdjoint.uniform_dagger hu⟩

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Bundle
section

/-! A simultaneous amplitude estimate groups equal input and output letters. Distinct words in each group remain orthogonal despite all other quantum controls. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

namespace Bundle
variable {α : Type} [Fintype α]
variable (F : α → Fin b → Bits n) (q : α → Fin b) (z : α → ℂ)

def Separate := ∀ i a c, q a = q c → F a i = F c i → a = c

def put (w : α → ℂ) (i : Fin b) :=
  ∑ a, w a • pin h (F a i)

theorem square (hs : Separate F q) {w : α → ℂ} {j : Fin b}
    (hj : ∀ a, w a ≠ 0 → q a = j) (i : Fin b) :
    ‖put h F w i‖^2 = ∑ a, ‖w a‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  refine (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (put h F w i)).symm.trans ?_
  simp only [put,sum_inner,inner_sum,inner_smul_left,inner_smul_right,delta,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [Complex.mul_conj']
  · intro c _ hc
    by_cases ha : w a = 0
    · simp [ha]
    by_cases hw : w c = 0
    · simp [hw]
    have he : F a i ≠ F c i := fun he => hc (hs i a c ((hj a ha).trans (hj c hw).symm) he).symm
    simp [he,Ne.symm he]
  simp

def part (M : α → Mat b) (i j : Fin b) (a : α) : ℂ :=
  if q a = j then z a * M a i j else 0

theorem bound (hs : Separate F q) {M : α → Mat b} (hm : ∀ a, z a ≠ 0 → ‖M a‖ ≤ δ)
    (hz : ∑ a, ‖z a‖^2 = 1) (hd : 0 ≤ δ) (i j : Fin b) :
    ‖put h F (part q z M i j) i‖ ≤ δ := by
  apply le_of_sq_le_sq _ hd
  rw [square h F q hs (j:=j) (fun a he => by
    by_contra hi; exact he (by simp [part,hi]))]
  calc
    _ ≤ ∑ a, ‖z a‖^2 * δ^2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases he : z a = 0
      · simp [part,he]
      rw [part]
      split
      · rw [norm_mul,mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          ((ShearGatesAccuracy.entry_norm _ _ _).trans (hm a he)) _) (by positivity)
      simp; positivity
    _ = _ := by rw [← Finset.sum_mul,hz,one_mul]

end Bundle

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Scatter
section

/-! The clean-output perturbation bound is independent of the number of length, matrix and spectator-word sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

namespace Bundle
variable {α : Type} [Fintype α]
variable (F : α → Fin b → Bits n) (q : α → Fin b) (z : α → ℂ)

def input := ∑ a, z a • point h (F a) (q a)
def output (M : α → Mat b) := ∑ a, z a • column h (F a) (M a) (q a)

theorem groups (M : α → Mat b) :
    output h F q z M = ∑ i, ∑ j, put h F (part q z M i j) i := by
  simp only [output,column,point,Finset.smul_sum,smul_smul,put]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin b)) (t:=Finset.univ (α:=α))]
  exact Finset.sum_congr rfl fun a _ => by simp [part,ite_smul]

theorem estimate (hs : Separate F q) {M : α → Mat b} (hm : ∀ a, z a ≠ 0 → ‖M a‖ ≤ δ)
    (hz : ∑ a, ‖z a‖^2 = 1) (hd : 0 ≤ δ) :
    ‖output h F q z M‖ ≤ (b:ℝ)^2 * δ := by
  rw [groups]
  calc
    _ ≤ ∑ _ : Fin b, ∑ _ : Fin b, δ := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => bound h F q z hs hm hz hd i j
    _ = _ := by simp; ring

theorem compressed (U : UnitaryOn N) (M : α → Mat b)
    (he : ∀ a, proj h (U (point h (F a) (q a))) = column h (F a) (M a) (q a)) :
    proj h (U (input h F q z)) = output h F q z M := by
  simp only [input,output,map_sum,map_smul,he]

theorem difference (M V : α → Mat b) :
    output h F q z M - output h F q z V = output h F q z (fun a => M a - V a) := by
  simp only [output,column,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib,smul_sub]

theorem clean (V : α → Mat b) : proj h (output h F q z V) = output h F q z V := by
  simp only [output,map_sum,map_smul,project_col]

end Bundle

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Defect
section

/-! The clean overlap controls the full vector distance, including coherent leakage and all scratch wires. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Boost
variable {κ : ℕ}
variable (h : n ≤ N) (f : Fin b → Bits n)

namespace Bundle
variable {α : Type} [Fintype α]
variable (F : α → Fin b → Bits n) (q : α → Fin b) (z : α → ℂ)

theorem self_adjoint (x y : Space N) :
    ⟪proj h x,y⟫_ℂ = ⟪x,proj h y⟫_ℂ := by
  change ⟪∑ i, ⟪pin h i,x⟫_ℂ • pin h i,y⟫_ℂ = ⟪x,∑ i, ⟪pin h i,y⟫_ℂ • pin h i⟫_ℂ
  simp only [sum_inner,inner_sum,inner_smul_right,inner_smul_left,inner_conj_symm]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem distance (x y : Space N) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hc : proj h y = y)
    (hd : ‖proj h x - y‖ ≤ δ) : ‖x-y‖^2 ≤ 2*δ := by
  have ht : (⟪y-proj h x,y⟫_ℂ).re ≤ δ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hy,mul_one,norm_sub_rev]
    exact hd
  rw [inner_sub_left,Complex.sub_re,self_adjoint,hc] at ht
  have hr : (⟪y,y⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K,hy]
    simp
  rw [norm_sub_sq (𝕜:=ℂ),hx,hy]
  change (1:ℝ)^2 - 2*(⟪x,y⟫_ℂ).re + 1^2 ≤ _
  linarith

theorem full (U : UnitaryOn N) (M V : α → Mat b)
    (he : ∀ a, proj h (U (point h (F a) (q a))) = column h (F a) (M a) (q a))
    (hs : Separate F q) (hm : ∀ a, z a ≠ 0 → ‖M a - V a‖ ≤ 15*δ^2)
    (hz : ∑ a, ‖z a‖^2 = 1) (hd : 0 ≤ δ)
    (hx : ‖input h F q z‖ = 1) (hy : ‖output h F q z V‖ = 1) :
    ‖U (input h F q z)-output h F q z V‖ ≤ 6*(b:ℝ)*δ := by
  apply le_of_sq_le_sq _ (by positivity)
  have hc := estimate h F q z hs (M:=fun a => M a - V a) hm hz (by positivity)
  rw [← difference,← compressed h F q z U M he] at hc
  refine (distance h _ _ ((U.norm_map _).trans hx) hy (clean _ _ _ _ _) hc).trans ?_
  nlinarith [sq_nonneg ((b:ℝ)*δ)]

end Bundle

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Tree Step
section

/-! The complete amplified physical step works on arbitrary joint amplitudes of the matrix, length and all spectator registers. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

variable {α : Type} [Fintype α]

omit [Fintype α] in
theorem separate (R : α → T.loc.Bank) (q : α → Fin b)
    (hx : Function.Injective (fun a => T.name (R a) (q a))) :
    Boost.Bundle.Separate (fun a => T.name (R a)) q := by
  intro i a c hq he
  obtain ⟨_,hall⟩ := T.loc.unique (R a) (R c) _ _ he
  apply hx
  change T.name (R a) (q a) = T.name (R c) (q c)
  rw [hq]
  exact hall _

theorem accurate [NeZero b] (S : Tree n b (j+3) κ) (ht : Binary.result b (j+3) ≤ S.loc.a)
    (hk : 0 < κ) (R : α → S.loc.Bank) (q : α → Fin b) (z : α → ℂ)
    (H : α → Block b (j+3)) (f : α → Bool)
    (hh : ∀ a v, packed (H a) (read ((R a).bits v)))
    (he : ∀ a v, S.enable.test (read ((R a).bits v)) = f a)
    (hin : Function.Injective (fun a => S.name (R a) (q a)))
    (hp : ∀ a, z a ≠ 0 → IsSelfAdjoint (decode j (H a)) ∧ ‖decode j (H a)‖ ≤ 1)
    (hz : ∑ a, ‖z a‖^2 = 1)
    (hx : ‖Boost.Bundle.input ((Panel.pad n (count κ) (extra b (j+3) κ) S.reject).trans (Boost.extra n (room (n+count κ+extra b (j+3) κ) S.reject))) (fun a => S.name (R a)) q z‖ = 1)
    (hy : ‖Boost.Bundle.output ((Panel.pad n (count κ) (extra b (j+3) κ) S.reject).trans (Boost.extra n (room (n+count κ+extra b (j+3) κ) S.reject))) (fun a => S.name (R a)) q z
      (fun a => oneChunk j (H a) (f a))‖ = 1) :
    ‖run (Boost.program (Panel.pad n (count κ) (extra b (j+3) κ) S.reject) (Panel.circuit (n:=n) (t:=count κ) (k:=extra b (j+3) κ) S.sweep.circuit S.good)) (Boost.Bundle.input ((Panel.pad n (count κ) (extra b (j+3) κ) S.reject).trans (Boost.extra n (room (n+count κ+extra b (j+3) κ) S.reject))) (fun a => S.name (R a)) q z) -
      Boost.Bundle.output ((Panel.pad n (count κ) (extra b (j+3) κ) S.reject).trans (Boost.extra n (room (n+count κ+extra b (j+3) κ) S.reject))) (fun a => S.name (R a)) q z (fun a => oneChunk j (H a) (f a))‖ ≤
      6*(b:ℝ)*((2:ℝ)⁻¹^κ) := by
  exact Boost.Bundle.full ((Panel.pad n (count κ) (extra b (j+3) κ) S.reject).trans (Boost.extra n (room (n+count κ+extra b (j+3) κ) S.reject))) _ q z (run (Boost.program (Panel.pad n (count κ) (extra b (j+3) κ) S.reject) (Panel.circuit (n:=n) (t:=count κ) (k:=extra b (j+3) κ) S.sweep.circuit S.good))) (fun a => realized κ (H a) (f a)) _
    (fun a => S.amplified (R a) ht (hh a) (he a) (q a)) (S.separate R q hin)
    (fun a ha => one_error hk (hp a ha).1 (hp a ha).2 _) hz (by positivity) hx hy

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Law
section

/-! A dimension-independent circuit law packages the amplified action for use with larger word and matrix encodings. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

def Action (h : n ≤ N) (U : Circuit N) (f : Fin b → Bits n) (M : Mat b) :=
  ∀ i, Boost.proj h (run U (Boost.point h f i)) = Boost.column h f M i

theorem law (R : T.loc.Bank) (ht : Binary.result b p ≤ T.loc.a)
    {H : Block b p} (hh : ∀ v, packed H (read (R.bits v)))
    {f : Bool} (he : ∀ v, T.enable.test (read (R.bits v)) = f) :
    Action T.fit T.compiled (T.name R) (realized κ H f) := by
  have ha : Action ((Panel.pad n (count κ) (extra b p κ) T.reject).trans
      (Boost.extra n (room (n+count κ+extra b p κ) T.reject)))
      (Boost.program (Panel.pad n (count κ) (extra b p κ) T.reject)
        (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good))
      (T.name R) (realized κ H f) := T.amplified R ht hh he
  exact ha

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Transfer
section

/-! A normalized superposition of all matrix and word sectors can be supplied without reference to the ancilla layout. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

open Coins (Located cut leading leading_cost leading_good)
variable {d i κ : ℕ}
namespace Tree
variable (T : Tree n b p κ)

variable {α : Type} [Fintype α] {F : α → Fin b → Bits n} {q : α → Fin b} {z : α → ℂ}
variable {M V : α → Mat b}

def source (F : α → Fin b → Bits n) (q : α → Fin b) (z : α → ℂ) :=
  ∑ a, z a • ket (F a (q a))
def result (F : α → Fin b → Bits n) (q : α → Fin b) (z : α → ℂ) (V : α → Mat b) :=
  ∑ a, z a • ∑ i, V a i (q a) • ket (F a i)

def Goes (h : n ≤ N) (U : Circuit N) (x y : Space n) (δ : ℝ) :=
  ‖run U (ReachPad h x) - ReachPad h y‖ ≤ δ

theorem transfer {h : n ≤ N} {U : Circuit N}
    (ha : ∀ a, Action h U (F a) (M a)) (hs : Boost.Bundle.Separate F q)
    (hm : ∀ a, z a ≠ 0 → ‖M a - V a‖ ≤ 15*δ^2)
    (hz : ∑ a, ‖z a‖^2 = 1) (hd : 0 ≤ δ)
    (hx : ‖source F q z‖ = 1) (hy : ‖result F q z V‖ = 1) :
    Goes h U (source F q z) (result F q z V) (6*(b:ℝ)*δ) := by
  have he : ReachPad h (source F q z) = Boost.Bundle.input h F q z := by
    simp only [source,map_sum,map_smul,Boost.Bundle.input,Boost.point,Boost.pin]
  have hf : ReachPad h (result F q z V) = Boost.Bundle.output h F q z V := by
    simp only [result,map_sum,map_smul,Boost.Bundle.output,Boost.column,Boost.point,Boost.pin]
  rw [Goes,he,hf]
  exact Boost.Bundle.full h F q z (run U) M V (fun a => ha a _) hs hm hz hd
    (by rw [← he,LinearIsometry.norm_map,hx]) (by rw [← hf,LinearIsometry.norm_map,hy])

theorem step [NeZero b] (S : Tree n b (j+3) κ) (ht : Binary.result b (j+3) ≤ S.loc.a)
    (hk : 0 < κ) (R : α → S.loc.Bank) (q : α → Fin b) (z : α → ℂ)
    (H : α → Block b (j+3)) (f : α → Bool)
    (hh : ∀ a v, packed (H a) (read ((R a).bits v)))
    (he : ∀ a v, S.enable.test (read ((R a).bits v)) = f a)
    (hin : Function.Injective (fun a => S.name (R a) (q a)))
    (hp : ∀ a, z a ≠ 0 → IsSelfAdjoint (decode j (H a)) ∧ ‖decode j (H a)‖ ≤ 1)
    (hz : ∑ a, ‖z a‖^2 = 1)
    (hx : ‖source (fun a => S.name (R a)) q z‖ = 1)
    (hy : ‖result (fun a => S.name (R a)) q z (fun a => oneChunk j (H a) (f a))‖ = 1) :
    Goes S.fit S.compiled (source (fun a => S.name (R a)) q z)
      (result (fun a => S.name (R a)) q z (fun a => oneChunk j (H a) (f a)))
      (6*(b:ℝ)*((2:ℝ)⁻¹^κ)) :=
  transfer (M:=fun a => realized κ (H a) (f a))
    (fun a => S.law (R a) ht (hh a) (he a)) (S.separate R q hin)
    (fun a ha => one_error hk (hp a ha).1 (hp a ha).2 _) hz (by positivity) hx hy

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Factors
section

/-! Varying tensor factors give the ideal trajectory while the circuit visits one word position at a time. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Factors
open Tableaux (Word)
open Matrix
open SchurFront (VarWord zeroWord variableWord)
variable {d i κ : ℕ}

abbrev Table (k b : ℕ) := Fin k → Series.Mat b

def tensor (V : Table k b) : Matrix (Word k b) (Word k b) ℂ :=
  Matrix.of fun x y => ∏ i, V i (x i) (y i)

theorem same (V : Series.Mat b) : tensor (fun _ : Fin k => V) = HighestWeight.powerMatrix k V := rfl

theorem identity : tensor (fun _ : Fin k => (1 : Series.Mat b)) = 1 :=
  HighestWeight.powerMatrix_one _ _

theorem multiply (V W : Table k b) : tensor (fun i => V i * W i) = tensor V * tensor W := by
  ext x z
  simp only [tensor,Matrix.of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem adjoint (V : Table k b) : tensor (fun i => star (V i)) = star (tensor V) := by
  ext x y
  simp [tensor]

def act (V : Table k b) (z : Word k b → ℂ) := tensor V *ᵥ z

theorem mass (V : Table k b) (hv : ∀ i, V i ∈ unitary (Series.Mat b)) (x : Word k b → ℂ) :
    ∑ y, ‖act V x y‖^2 = ∑ y, ‖x y‖^2 := by
  have hh : star (act V x) ⬝ᵥ act V x = star x ⬝ᵥ x := by
    have he (i : Fin k) : star (V i) * V i = 1 := (Unitary.mem_iff.mp (hv i)).1
    unfold act
    rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,← Matrix.star_eq_conjTranspose,← adjoint,
      ← multiply,show (fun i => star (V i) * V i) = _ from funext he,identity,one_mulVec]
  apply Complex.ofReal_injective
  simpa only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',Complex.ofReal_sum,
    Complex.ofReal_pow] using hh

def single (i : Fin k) (M : Series.Mat b) : Table k b := fun t => if t = i then M else 1

theorem one_place (i : Fin k) (M : Series.Mat b) (x y : Word k b) :
    tensor (single i M) x y =
      if ∀ t, t ≠ i → x t = y t then M (x i) (y i) else 0 := by
  rw [tensor,Matrix.of_apply]
  split
  · rename_i he
    rw [Finset.prod_eq_single i]
    · simp [single]
    · intro j _ hj
      simp only [single,if_neg hj]
      rw [he j hj,Matrix.one_apply_eq]
    simp
  rename_i he
  push Not at he
  obtain ⟨j,hj,ht⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [single,hj,ht])

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Letter
section

/-! Mixing one letter of a word gives precisely the matrix action at that one factor, including all spectator wire labels. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Factors
open Tableaux (Word)
open Matrix
open SchurFront (VarWord zeroWord variableWord)
variable {d i κ : ℕ}

variable {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem update_sum (i : Fin k) (M : Series.Mat b) (y : Word k b) (g : Word k b → E) :
    (∑ x, tensor (single i M) x y • g x) =
    ∑ j, M j (y i) • g (Function.update y i j) := by
  let e : Fin b ↪ Word k b := ⟨fun j => Function.update y i j,by
    intro a c h
    simpa using congrFun h i⟩
  have hz (x : Word k b) (_ : x ∈ Finset.univ) (hx : x ∉ Finset.univ.map e) :
      tensor (single i M) x y • g x = 0 := by
    have he : ¬ ∀ t, t ≠ i → x t = y t := by
      intro h
      apply hx
      refine Finset.mem_map.mpr ⟨x i,Finset.mem_univ _,?_⟩
      funext t
      by_cases ht : t = i
      · subst t; exact Function.update_self _ _ _
      exact (Function.update_of_ne ht _ _).trans (h t ht).symm
    rw [one_place,if_neg he,zero_smul]
  rw [← Finset.sum_subset (Finset.subset_univ _) hz,Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  change tensor _ (Function.update y i j) _ • _ = _
  rw [one_place,if_pos (fun t ht => Function.update_of_ne ht _ _),Function.update_self]
  rfl

theorem insert (i : Fin k) (M : Series.Mat b) (V : Table k b) (z : Word k b → ℂ)
    (g : Word k b → E) :
    (∑ y, act V z y • ∑ j, M j (y i) • g (Function.update y i j)) =
      ∑ x, act (fun t => single i M t * V t) z x • g x := by
  have he : act (fun t => single i M t * V t) z = tensor (single i M) *ᵥ act V z := by
    rw [act,multiply,← mulVec_mulVec]
    rfl
  rw [he]
  simp only [← update_sum,Finset.smul_sum,smul_smul,mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by rw [mul_comm]))

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Trajectory
section

/-! At each intermediate time, completed letters carry the full exponential, the current letter a power of one chunk, and untouched letters the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Factors
open Tableaux (Word)
open Matrix
open SchurFront (VarWord zeroWord variableWord)
variable {d i κ : ℕ}

def trajectory (H : Block b (j+3)) (s r : ℕ) : Table k b :=
  fun t => if t.val < s then target j H
    else if t.val = s then Tree.oneChunk j H true ^ r else 1

theorem begin (H : Block b (j+3)) : trajectory (k:=k) H 0 0 = fun _ => 1 := by
  funext t; simp [trajectory]

theorem finish (H : Block b (j+3)) (hk : k ≤ s) :
    trajectory (k:=k) H s 0 = fun _ => target j H := by
  funext t; simp [trajectory,t.isLt.trans_le hk]

theorem turn [NeZero b] (H : Block b (j+3)) (s : ℕ) :
    trajectory (k:=k) H s (chunks b) = trajectory H (s+1) 0 := by
  funext t
  by_cases ht : t.val = s
  · simp [trajectory,ht,Tree.full_power]
  have he : t.val < s+1 ↔ t.val < s := by omega
  simp [trajectory,ht,he]

theorem progress (H : Block b (j+3)) (hs : s < k) (r : ℕ) :
    trajectory (k:=k) H s (r+1) =
      fun t => single ⟨s,hs⟩ (Tree.oneChunk j H true) t * trajectory H s r t := by
  funext t
  by_cases he : t = ⟨s,hs⟩
  · subst t; simp [single,trajectory,pow_succ']
  have hn : t.val ≠ s := fun e => he (Fin.ext e)
  simp [single,trajectory,he,hn]

theorem idle (H : Block b (j+3)) (hs : ¬ s < k) (r : ℕ) :
    trajectory (k:=k) H s (r+1) = trajectory H s r := by
  funext t; simp [trajectory,t.isLt.trans_le (le_of_not_gt hs)]

theorem preserved [NeZero b] {H : Block b (j+3)} (hh : IsSelfAdjoint (decode j H))
    (s r : ℕ) (i : Fin k) : trajectory H s r i ∈ unitary (Series.Mat b) := by
  rw [trajectory]
  split
  · rw [← generator_full]
    exact pow_mem (generator_unitary hh) _
  split
  · exact pow_mem (Tree.one_unitary hh true) _
  exact (unitary _).one_mem

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Joint
section

/-! The ideal trajectory is a sequence of actual normalized TensorCall inputs with the same Hamiltonian promise and exactly the published endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Factors
open Tableaux (Word)
open Matrix
open SchurFront (VarWord zeroWord variableWord)
variable {d i κ : ℕ}

abbrev Joint (l b j : ℕ) := TensorCall.Input l b (j+3) j

def state (x : Joint l b j) (s r : ℕ) (H : Block b (j+3)) : TensorCall.Raw l b :=
  fun k => act (trajectory H s r) (x.val H k)

theorem silent {x : Joint l b j} {H : Block b (j+3)} (hx : x.val H = 0) (s r : ℕ) :
    state x s r H = 0 := by
  funext k
  simp [state,act,hx]

theorem normalized [NeZero b] (x : Joint l b j) (s r : ℕ) :
    ∑ H, ∑ k, ∑ y, ‖state x s r H k y‖^2 = 1 := by
  refine Eq.trans ?_ x.property.1
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hh : x.val H = 0
  · rw [silent hh,hh]
  exact Finset.sum_congr rfl fun k _ => mass _ (preserved (x.property.2 H hh).1 s r) _

def joint [NeZero b] (x : Joint l b j) (s r : ℕ) : Joint l b j :=
  ⟨state x s r,normalized x s r,fun H hh =>
    x.property.2 H (fun he => hh (silent he s r))⟩

theorem start (x : Joint l b j) : state x 0 0 = x.val := by
  funext H k
  simp only [state,act,begin,identity,one_mulVec]

theorem end_state (x : Joint l b j) : state x l 0 = TensorCall.transform (target j) x.val := by
  funext H k
  rw [state,finish H (Nat.le_of_lt_succ k.isLt)]
  rfl

theorem reset [NeZero b] (x : Joint l b j) (s : ℕ) : state x s (chunks b) = state x (s+1) 0 := by
  funext H k
  rw [state,state,turn]

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end
