import Reference.PulseGeneration.PathSwitch

-- Digital Pulse Edge TM Path Accept
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem ends_good (h : s+d ≤ n) (hi : i < d) : Good n (ends s d i) := by sorry

theorem under_good (h : t+m ≤ n) (k : ℕ) : Good n (under t m k) := by sorry

theorem ends_ok {u : Bits d} (h : Located x s u) (hi : i < d) :
    (ends s d i).test x = true ↔ cut u = i := by sorry

theorem under_ok {r : Fin (2^m)} (h : Reads x t m r.val) (hk : k ≤ 2^m) :
    (under t m k).test x = true ↔ r.val < k := by sorry

variable {S D K : ℕ → ℕ}

theorem ends_fast (hs : Fast S) (hd : Fast D) (hk : Fast K) :
    Printable (fun q => ends (S q) (D q) (K q)) := by sorry

theorem under_fast (hs : Fast S) (hd : Fast D) (hk : Fast K) :
    Printable (fun q => under (S q) (D q) (K q)) := by sorry

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Perm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (ClockLift.Stripe.merge g u v (rows g (u+v) ⟨j,i⟩)).val := by sorry

theorem at_right (u v : ℕ) (j : Fin g) (i : Fin t) :
    (perm g (Nat.le_add_right (u+v) t)
      (rows g (u+v+t) ⟨j,right (u+v) t i⟩)).val =
    g*(u+v) + (rows g t ⟨j,i⟩).val := by sorry

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Digital Pulse Edge TM Path Filter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem invariant (s d κ i : ℕ) : (choice s d κ i).cost = (choice s d κ 0).cost := by sorry

theorem reject_good (h : s+(d+fraction κ) ≤ n) (hd : 0 < d) (he : Good n E) :
    Good n (reject s d κ E) := by sorry

theorem reject_ok {u : Bits d} (h : Located x s u) (hd : 0 < d)
    {r : Fin (2^fraction κ)} (hr : Reads x (s+d) (fraction κ) r.val) :
    (reject s d κ E).test x = false ↔ keep κ d (E.test x) (cut u) r.val := by sorry

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Padded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PulseSlot.padInput h (bits (w:=w) (b:=b) ((bank (b^2) q x).2 j)) := by sorry

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Original Alphabet Group Perm TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (RowMove.combine (sort g u v) (Equiv.refl (Fin t)) i).val := by sorry

theorem pin_eq (g : ℕ) (h : u+v ≤ N) (i : Fin (g*N)) :
    pin g u v (N-(u+v)) i.val = (perm g h i).val := by sorry

theorem inner_fast {A : ℕ × ℕ → ℕ} (hg : Fast G) (hu : Fast U) (hv : Fast V)
    (ha : Fast A) : Fast (fun z => if A z < G z.1 * (U z.1+V z.1) then
       addr (G z.1) (U z.1) (V z.1) (A z) else A z) := by sorry

theorem pin_fast (hg : Fast G) (hu : Fast U) (hv : Fast V) (hd : Fast D) :
    Fast (fun z : ℕ × ℕ => pin (G z.1) (U z.1) (V z.1) (D z.1-(U z.1+V z.1)) z.2) := by sorry

theorem generated {A : ∀ i, Circuit (G i*D i)} (hg : Fast G) (hu : Fast U)
    (hv : Fast V) (hd : Fast D) (h : ∀ i, U i + V i ≤ D i)
    (ha : Generation.Uniform parameters _ A) :
    Generation.Uniform parameters _ (fun i => relabel (perm (G i) (h i)) (A i)) := by sorry

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Digital Pulse Edge TM Path Filter TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem bits_small (hk : Small K) : Small (fun q => fraction (K q)) := by sorry

theorem depth_small (hk : Small K) : Small (fun q => ShearGatesTaylor.depth (K q)) := by sorry

theorem choice_fast (hs : Fast S) (hd : Small D) (hk : Small K) {J : ℕ → ℕ} (hj : Fast J) :
    Printable (fun q => choice (S q) (D q) (K q) (J q)) := by sorry

theorem reject_fast (hs : Fast S) (hd : Small D) (hk : Small K) (he : Direct G) :
    Direct (fun q => reject (S q) (D q) (K q) (G q)) := by sorry

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem enough (k m K w b j c N : ℕ) : field k m w b ≤ size k m K w b j c N := by sorry

def line (b : ℕ) (hk : k ≤ K) (R : Fin m → Input (2^w) (2*c) (ticks c))
    (q : Requests p m) (x : Source p w k) : Rows m K (2^widthN (k+m)) (2^w) c :=
  fun s => basis b (assigned hk (R s) q x s)

theorem signals (b : ℕ) (hk : k ≤ K) (R : Fin m → Input (2^w) (2*c) (ticks c))
    (q : Requests p m) (x : Source p w k) (i : Fin m) :
    (line b hk R q x i).control = R i := by sorry

theorem prepared (b j N : ℕ) (hk : k ≤ K) (R : Fin m → Input (2^w) (2*c) (ticks c))
    (q : Requests p m) (hq : PulseRoute.Unique q) (x : Source p w k) :
    PulseRoutePlace.transport (perm m (enough k m K w b j c N))
      (tailState N b j (cap_letters w) (by positivity) (line b hk R q x)) =
      ket (data b (size k m K w b j c N) q x) := by sorry

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Digital Pulse Edge TM Path Grow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hw : Binary.result b p ≤ n) (z : Bits t) : packed H (read (join y z)) := by sorry

theorem pad_ket (h : n+t ≤ N) (hn : n ≤ N) (x : Bits n) :
    ReachPad hn (ket x) = ReachPad h (ket (join x (zeros t))) := by sorry

theorem pad_self (h : n ≤ N) (x : Bits n) (ψ : Space n) :
    ⟪ReachPad h (ket x),ReachPad h ψ⟫_ℂ = ψ x := by sorry

theorem pad_equal {a : ℕ} (he : a = n) (ha : a ≤ N) (hn : n ≤ N) (x : Space a) :
    ∃ y : Space n, ReachPad ha x = ReachPad hn y := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem unique (s n t a : ℕ) (h : a ≤ t) : Function.Injective (hole s n t a h) := by sorry

def layout (s n : ℕ) (h : a ≤ t) : Layout (s+(t+n)) (s+n) t :=
  Equiv.ofBijective (hole s n t a h)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨unique s n t a h,by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; omega⟩)

theorem active (s n : ℕ) (h : a ≤ t) (i : Fin (s+n)) :
    (layout s n h (.inl i)).val = addr s a i.val := by sorry

theorem spare (s n : ℕ) (h : a ≤ t) (i : Fin t) :
    (layout s n h (.inr i)).val = if i.val < a then s+i.val else s+n+i.val := by sorry

theorem generated (hs : Fast S) (hn : Fast N) (ht : Fast T) (ha : Fast M)
    (h : ∀ i, M i ≤ T i) {C : ∀ i, Circuit (S i + N i)}
    (hc : Generation.Uniform parameters _ C) :
    Generation.Uniform parameters (fun i => S i+(T i+N i))
      (fun i => place (layout (S i) (N i) (h i)) (C i)) := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem step_width (i : ℕ) : (S.step i).width = size n b p d (row i d+1) := by sorry

theorem mono (hi : i ≤ d) : size n b p d i ≤ width n b p d := by sorry

theorem row_lt (i : ℕ) (hd : 0 < d) : row i d < d := by sorry

theorem fits (i : ℕ) : (S.step i).width ≤ width n b p d := by sorry

theorem pad (n b p d : ℕ) : n ≤ width n b p d := by sorry

def unit (i : ℕ) := widen (S.fits i) (S.step i).circuit
def initial (j : ℕ) := (List.range j).flatMap S.unit
def circuit := S.initial d

theorem next (i : ℕ) : S.initial (i+1) = S.initial i ++ S.unit i := by sorry

theorem clean (hi : i ≤ d) (ψ : Space n) :
    ∃ y, run (S.initial i) (ReachPad (pad n b p d) ψ) = ReachPad (mono hi) y := by sorry

end Sweep

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    join x (mixed h z y) = pack (layout s n h) z (join x y) := by sorry

theorem attached (h : a ≤ t) (z : Bits t) (x : Space s) (y : Bits n) :
    attach x (ket (mixed h z y)) = slot (layout s n h) z (attach x (ket y)) := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Original Alphabet Group Orient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    attach x (PulseRoutePlace.transport e y) := by sorry

theorem run_prefix (e : Equiv.Perm (Fin n)) (U : Circuit (s+n)) (x : Space s) (y : Space n) :
    run (relabel (along s e) U) (attach x (PulseRoutePlace.transport e y)) =
    PulseRoutePlace.transport (along s e) (run U (attach x y)) := by sorry

def shift (s : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i < s then i else s+f (i-s)

theorem shift_val (s : ℕ) (f : ℕ → ℕ) (e : Equiv.Perm (Fin n)) (he : ∀ i, f i.val = (e i).val)
    (i : Fin (s+n)) : shift s f i.val = (along s e i).val := by sorry

theorem shift_fast {f : ℕ → ℕ → ℕ} (hs : Fast S)
    (hf : Fast (fun z : ℕ × ℕ => f z.1 z.2)) :
    Fast (fun z : ℕ × ℕ => shift (S z.1) (f z.1) z.2) := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Sweep Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      decide (i < cut u) := by sorry

theorem action {u : Bits d} (h : S.reads R u) {H : Block b p}
    (hh : ∀ x, packed H (read (R.bits x))) (hi : i < d) (ψ : Space n) (j : Index b) :
    S.amplitude R ψ (i+1) j =
      if i < cut u then ∑ k, Focus.mean H j k * S.amplitude R ψ i k
      else S.amplitude R ψ i j := by sorry

end Sweep

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Buffer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      mixed ((Nat.le_add_right _ _).trans ht) (keep t a e) (fun i : Fin n => y i.val) := by sorry

open GroupFlat (header half bound room scratch packed slots remain control)
open PulseRoute (Source)
open PulseSparse (Requests)
variable {k w B : ℕ}

abbrev beginAt (k m p w B : ℕ) := bound k m p w B + 1

theorem fits (k m p w B : ℕ) : beginAt k m p w B + packed k m w B ≤ room k m p w B := by sorry

theorem start_le (k m p w B : ℕ) : beginAt k m p w B ≤ room k m p w B := by sorry

def fixed (B : ℕ) (q : Requests p m) (x : Source p w k) :=
  keep (room k m p w B) (beginAt k m p w B)
    (front (header k m p) (half k m w B) (control q x) (remain B q x))

theorem buffer (q : Requests p m) (x : Source p w k) (h : packed k m w B ≤ n) :
    let F := GroupFlat.state (header k m p) (half k m w B) (scratch k m p w B)
      (control q x) (remain B q x) (slots B q x)
    join F (zeros n) =
      mixed (start_le k m p w B) (fixed B q x) (fun i : Fin n => slots B q x i.val) := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Sweep Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∑ k, (transition H ^ min i (cut u)) j k * ψ (S.code R k) := by sorry

theorem physical {u : Bits d} (h : S.reads R u) {H : Block b p}
    (hh : ∀ x, packed H (read (R.bits x))) (hi : i ≤ d) (ψ : Space n) (j : Fin b) :
    S.amplitude R ψ i (address j) =
      ∑ k : Fin b, (layer H ^ min i (cut u)) j k * ψ (S.code R (address k)) := by sorry

end Sweep

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Setup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (attach z (ket (fun i : Fin n => slots B q x i.val))) := by sorry

def wrap (k m p w B : ℕ) (s n : ℕ) (U : Circuit (s+n)) :=
  let P := prepare s n k m p w B
  P ++ place (layout s n (start_le k m p w B)) U ++ dagger P

theorem price (k m p w B s n : ℕ) (U : Circuit (s+n)) :
    (wrap k m p w B s n U).length = 2*(GroupFlat.circuit k m p w B).length+U.length := by sorry

theorem calls {F : Circuit a} {U : Circuit (s+n)} {j : ℕ} (k m p w B : ℕ) (h : Trace F U j) :
    Trace F (wrap k m p w B s n U) j := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Sweep TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cost : d ≤ S.circuit.length ∧ S.circuit.length ≤ charge b p d := by sorry

variable {L B P D J : ℕ → ℕ} {T : ∀ q, Sweep (L q) (B q) (P q) (D q)}

structure Inputs (T : ∀ q, Sweep (L q) (B q) (P q) (D q)) : Prop where
  length : Fast L
  dim : Fast B
  precision : Fast P
  height : Fast D
  offset : Fast (fun q => (T q).loc.a)
  start : Fast (fun q => (T q).start)

theorem size_fast (hl : Fast L) (hb : Fast B) (hp : Fast P) (hd : Fast D) (hj : Fast J) :
    Fast (fun q => size (L q) (B q) (P q) (D q) (J q)) := by sorry

theorem Inputs.fast (h : Inputs T) : Fast (fun q => width (L q) (B q) (P q) (D q)) := by sorry

theorem Inputs.focus (h : Inputs T) (hj : Fast J) :
    Focus.Inputs (fun q => (T q).step (J q)) := by sorry

theorem uniform (h : Inputs T) :
    Uniform parameters (fun q => width (L q) (B q) (P q) (D q)) (fun q => (T q).circuit) := by sorry

theorem inverse (h : Inputs T) :
    Uniform parameters (fun q => width (L q) (B q) (P q) (D q))
      (fun q => dagger (T q).circuit) := by sorry

end Sweep

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Setup TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Generation.Uniform parameters _ (fun i => prepare (S i) (N i) (K i) (M i) (P i) (W i) (R i)) := by sorry

theorem printed {C : ∀ i, Circuit (S i+N i)} (hc : Generation.Uniform parameters _ C) :
    let width := fun i => S i+(room (K i) (M i) (P i) (W i) (R i)+N i)
    let program := fun i => wrap (K i) (M i) (P i) (W i) (R i) (S i) (N i) (C i)
    Fast width ∧ Generation.Uniform parameters width program ∧
      Generation.Uniform parameters width (fun i => dagger (program i)) := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Panel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem top (n t k : ℕ) (E : Expr) : n+t ≤ room (n+t+k) E := by sorry

theorem pad (n t k : ℕ) (E : Expr) : n ≤ room (n+t+k) E := by sorry

def beginGate (n t k : ℕ) (E : Expr) := Draw.start (top n t k E)

def middle (U : Circuit (n+t+k)) (h : Good (n+t) E) :=
  widen (fits (n+t+k) E) U ++ widen le_rfl (gate (h.weaken (Nat.le_add_right _ _)))

def circuit (U : Circuit (n+t+k)) (h : Good (n+t) E) :=
  beginGate n t k E ++ middle U h ++ dagger (beginGate n t k E)

theorem marked (a : Bits (n+t)) (ψ : Space (n+t)) :
    ⟪ReachPad (top n t k E) (ket a),run (middle U h) (ReachPad (top n t k E) ψ)⟫_ℂ =
      mask E a * ⟪ReachPad (Nat.le_add_right (n+t) k) (ket a),
        run U (ReachPad (Nat.le_add_right (n+t) k) ψ)⟫_ℂ := by sorry

theorem expectation {α : Type} [Fintype α] (e : α ≃ Bits t) (a : Bits n) (ψ : Space n) :
    ⟪ReachPad (pad n t k E) (ket a),run (circuit U h) (ReachPad (pad n t k E) ψ)⟫_ℂ =
    star (Draw.weight t) * ∑ i, mask E (join a (e i)) *
      ⟪ReachPad (Nat.le_add_right (n+t) k) (ket (join a (e i))),
        run U (ReachPad (Nat.le_add_right (n+t) k)
          (run (Draw.prepare n t) (ReachPad (Nat.le_add_right n t) ψ)))⟫_ℂ := by sorry

end Panel

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Deck
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Trace F (execute k m p w b s n h U) l := by sorry

theorem count_gates (p : ℕ) (h : field k m w b ≤ n) (U : Circuit (s+m*n)) :
    (execute k m p w b s n h U).length =
      2*(GroupFlat.circuit k m p w (b^2)).length + U.length := by sorry

theorem turn_fast (hs : Fast S) (hm : Fast M) (hu : Fast U) (hv : Fast V) (hn : Fast N)
    (h : ∀ i, U i+V i ≤ N i) {A : ∀ i, Circuit (S i+M i*N i)}
    (hc : Generation.Uniform parameters _ A) :
    Generation.Uniform parameters (fun i => S i+M i*N i)
      (fun i => relabel (along (S i) (perm (M i) (h i))) (A i)) := by sorry

theorem compiler (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hr : Fast R)
    (hs : Fast S) (hn : Fast N)
    (h : ∀ i, field (K i) (M i) (W i) (R i) ≤ N i)
    {A : ∀ i, Circuit (S i+M i*N i)} (hc : Generation.Uniform parameters _ A) :
    let width := fun i => S i+(room (K i) (M i) (P i) (W i) ((R i)^2)+M i*N i)
    let program := fun i => execute (K i) (M i) (P i) (W i) (R i) (S i) (N i) (h i) (A i)
    Fast width ∧ Generation.Uniform parameters width program ∧
      Generation.Uniform parameters width (fun i => dagger (program i)) := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Panel TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (circuit U h).length ≤ U.length + 2*(t^2+t) + 12*E.cost + 1 := by sorry

variable {L T K : ℕ → ℕ} {G : ℕ → Expr} {C : ∀ q, Circuit (L q+T q+K q)}

theorem uniform (hl : Fast L) (ht : Fast T) (hk : Fast K) (hg : Direct G)
    (he : ∀ q, Good (L q+T q) (G q))
    (hc : Uniform parameters (fun q => L q+T q+K q) C) :
    Fast (fun q => room (L q+T q+K q) (G q)) ∧
    Uniform parameters (fun q => room (L q+T q+K q) (G q)) (fun q => circuit (C q) (he q)) := by sorry

end Panel

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Placed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (PulseRoutePlace.transport (along s (perm m h)) v) := by sorry

theorem buffer_size (h : field k m w b ≤ n) : packed k m w (b^2) ≤ m*n := by sorry

theorem placed (h : field k m w b ≤ n) (q : Requests p m) (x : Source p w k)
    (z : Space s) {v : Space (m*n)}
    (hv : PulseRoutePlace.transport (perm m h) v = ket (data b n q x)) :
    run (prepare s (m*n) k m p w (b^2)) (input (m*n) (b^2) q x z) =
      embed s h q x (attach z v) := by sorry

theorem spun (h : field k m w b ≤ n) (q : Requests p m) (x : Source p w k)
    (U : Circuit (s+m*n)) (v : Space (s+m*n)) :
    run (place (layout s (m*n) (start_le k m p w (b^2)))
      (relabel (along s (perm m h)) U)) (embed s h q x v) = embed s h q x (run U v) := by sorry

theorem performed (h : field k m w b ≤ n) (q : Requests p m) (x : Source p w k)
    (z : Space s) {v : Space (m*n)}
    (hv : PulseRoutePlace.transport (perm m h) v = ket (data b n q x))
    (U : Circuit (s+m*n)) :
    run (prepare s (m*n) k m p w (b^2))
      (run (execute k m p w b s n h U) (input (m*n) (b^2) q x z)) =
      embed s h q x (run U (attach z v)) := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem levels_pos (κ : ℕ) : 0 < levels κ := by sorry

def sampleSpace (κ : ℕ) : coins κ ≃ Bits (count κ) :=
  Equiv.ofBijective (fun a => join a.1 (digits (fraction κ) a.2.val))
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      constructor
      · intro a b h
        obtain ⟨h₁,h₂⟩ := (UniformDigitCoin.join_eq _ _ _ _).mp h
        exact Prod.ext h₁ (Draw.digits_inj _ h₂)
      simp [count,Bits,pow_add]))

theorem coin_value (a : coins κ) :
    sampleSpace κ a = join a.1 (digits (fraction κ) a.2.val) := by sorry

def sweep : Sweep (n+count κ) b p (levels κ) where
  loc := T.loc.enlarge _
  table := T.table.trans (Nat.le_add_right _ _)
  pos := T.pos
  height := levels_pos κ
  start := n
  bound := by unfold count; omega

def reject := Coins.reject n (levels κ) κ T.enable

theorem good : Good (n+count κ) T.reject := by sorry

def width := room (n+count κ+extra b p κ) T.reject

theorem pad : n ≤ T.width := by sorry

def circuit : Circuit T.width :=
  Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good

variable (R : T.loc.Bank)

def register (a : coins κ) : T.sweep.loc.Bank := R.extend (sampleSpace κ a)

theorem located (x : Bits n) (a : coins κ) :
    Located (read (join x (sampleSpace κ a))) n a.1 := by sorry

theorem selected (a : coins κ) : T.sweep.reads (T.register R a) a.1 := by sorry

theorem random (x : Bits n) (a : coins κ) :
    Reads (read (join x (sampleSpace κ a))) (n+levels κ) (fraction κ) a.2.val := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Vectors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    u.offset J b j N₀ (u.active b j N₀ hk) := by sorry

theorem use (U : Circuit (s + m*GroupRows.size k m J w b j c N₀)) :
    let n := GroupRows.size k m J w b j c N₀
    let C := execute k m p w b s n (enough k m J w b j c N₀) U
    run (prepare s (m*n) k m p w (b^2)) (run C (u.beginState n b)) =
    u.offset J b j N₀ (run U (u.active b j N₀ hk)) := by sorry

end Shot
end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree Stop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    mask T.reject (join x (sampleSpace κ a)) = accept κ (T.enable.test (read x)) a := by sorry

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem stopping (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (u : Bits (levels κ)) (i j : ι) :
    ((2:ℂ)^fraction κ)⁻¹ * ∑ r, accept κ f (u,r) * (A ^ cut u) i j =
    Coins.branch κ A f (levels κ) 0 (cut u) i j := by sorry

theorem average (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (i j : ι) :
    ((2:ℂ)^count κ)⁻¹ * ∑ a : coins κ, accept κ f a * (A ^ cut a.1) i j =
    Coins.avg κ A f (levels κ) 0 i j := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Errors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖run C a - z‖ = d ∧ ‖run (dagger C) z - a‖ = d := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∑ j, Coins.avg κ A (T.enable.test (read x)) (levels κ) 0 i j * g j := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Alphabet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    field k m w b ≤ span k m J w u b j c N₀ := by sorry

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
    x.located J b j N₀ hu (x.live b j N₀ hk hu) := by sorry

theorem use_live (U : Circuit (s + m*span k m J w u b j c N₀)) :
    let n := span k m J w u b j c N₀
    let C := execute k m p w b s n (contains k m J b j c N₀ hu) U
    run (prepare s (m*n) k m p w (b^2)) (run C (x.beginState n b)) =
    x.located J b j N₀ hu (run U (x.live b j N₀ hk hu)) := by sorry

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
    ‖run C a - z‖ = d ∧ ‖run (dagger C) z - a‖ = d := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    draw κ ψ (T.sweep.code (T.register R a) j) = Draw.weight (count κ) * T.coeffAt R ψ j := by sorry

theorem full {H : Block b p} (hh : ∀ v, packed H (read (R.bits v))) (ψ : Space n)
    (i : Sweep.Index b) :
    ⟪ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) (ket (T.basis R i)),
      run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)
      (ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) ψ)⟫_ℂ =
      ∑ j, Coins.avg κ (Sweep.transition H) (T.enable.test (read (T.basis R i)))
        (levels κ) 0 i j * T.coeffAt R ψ j := by sorry

theorem physical {H : Block b p} (hh : ∀ v, packed H (read (R.bits v))) (ψ : Space n)
    (i : Fin b) :
    ⟪ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) (ket (T.basis R (address i))),
      run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)
      (ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) ψ)⟫_ℂ =
      ∑ j : Fin b, Coins.avg κ (layer H) (T.enable.test (read (T.basis R (address i))))
        (levels κ) 0 i j * T.coeffAt R ψ (address j) := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Evidence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    test p b j N₀ hu U := by sorry

end FourierSchur.OriginalAlphabet.Window

end
end

-- Digital Pulse Edge TM Path Tree TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cost : 1 ≤ T.machine.length ∧ T.machine.length ≤ T.charge := by sorry

variable {L B P K : ℕ → ℕ} {U : ∀ q, Tree (L q) (B q) (P q) (K q)}

structure Inputs (U : ∀ q, Tree (L q) (B q) (P q) (K q)) : Prop where
  length : Fast L
  dim : Fast B
  precision : Fast P
  levels : Small K
  offset : Fast (fun q => (U q).loc.a)
  enable : Direct (fun q => (U q).enable)

theorem Inputs.count (h : Inputs U) : Fast (fun q => Tree.count (K q)) := by sorry

theorem Inputs.extra (h : Inputs U) : Fast (fun q => Tree.extra (B q) (P q) (K q)) := by sorry

theorem Inputs.sweep (h : Inputs U) : Sweep.Inputs (fun q => (U q).sweep) := by sorry

theorem generated (h : Inputs U) :
    Fast (fun q => (U q).size) ∧
    Uniform parameters (fun q => (U q).size) (fun q => (U q).machine) := by sorry

theorem inverse (h : Inputs U) :
    Uniform parameters (fun q => (U q).size) (fun q => dagger (U q).machine) := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Sectors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem decode_matrix (x : Bits (Binary.result b p)) : ∃ H : Block b p, Binary.matrix H = x := by sorry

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

theorem exhaustive (x : Bits n) : ∃ u, (W.frame x).bits u = x := by sorry

theorem unique (R S : W.Bank) (u v : Bits m) (he : R.bits u = S.bits v) :
    u = v ∧ ∀ y, R.bits y = S.bits y := by sorry

theorem has_matrix (R : W.Bank) (ht : Binary.result b p ≤ W.a) :
    ∃ H : Block b p, ∀ y, packed H (read (R.bits y)) := by sorry

end Window

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Separate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Coins.avg κ (Sweep.transition H) f d 0 i j = 0 := by sorry

variable (R : T.loc.Bank)
def name (i : Fin b) := T.basis R (address i)
theorem valid_inj : Function.Injective (T.name R) := by sorry

theorem exhaustive (x : Bits n) : ∃ S : T.loc.Bank, ∃ i, T.basis S i = x := by sorry

theorem same_bank (S : T.loc.Bank) (i : Sweep.Index b) (j : Fin b)
    (h : T.basis S i = T.name R j) :
    i = address j ∧ ∀ k, T.basis S k = T.basis R k := by sorry

theorem outside (ht : Binary.result b p ≤ T.loc.a)
    (x : Bits n) (hx : ∀ i, x ≠ T.name R i)
    (ψ : Space n) (hs : ∀ y, (∀ i, y ≠ T.name R i) → ψ y = 0) :
    ⟪ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) (ket x),run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good) (ReachPad (Panel.pad n (count κ) (extra b p κ) T.reject) ψ)⟫_ℂ = 0 := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem delta (x y : Bits n) : ⟪pin h x,pin h y⟫_ℂ = if x = y then 1 else 0 := by sorry

theorem projected (x : Bits n) : proj h (pin h x) = pin h x := by sorry

theorem equal (x y : Space N) (he : ∀ i, ⟪pin h i,x⟫_ℂ = ⟪pin h i,y⟫_ℂ) :
    proj h x = proj h y := by sorry

def column (A : Mat b) (j : Fin b) :=
  ∑ i, A i j • point h f i

theorem project_col (A : Mat b) (j : Fin b) : proj h (column h f A j) = column h f A j := by sorry

theorem col_inner (A : Mat b) (j : Fin b) (x : Bits n) :
    ⟪pin h x,column h f A j⟫_ℂ = ∑ i, A i j * (if x = f i then 1 else 0) := by sorry

theorem at_point (hf : Function.Injective f) (A : Mat b) (i j : Fin b) :
    ⟪point h f i,column h f A j⟫_ℂ = A i j := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ⟪pin h x,U (ReachPad h ψ)⟫_ℂ = 0) : Sector h f U A := by sorry

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Tree Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ⟪ReachPad h (ket x),U (ReachPad h ψ)⟫_ℂ = 0) : Boost.Sector h f U A := by sorry

variable (R : T.loc.Bank)

theorem sector (ht : Binary.result b p ≤ T.loc.a)
    {H : Block b p} (hh : ∀ v, packed H (read (R.bits v)))
    {f : Bool} (he : ∀ v, T.enable.test (read (R.bits v)) = f) :
    Boost.Sector (Panel.pad n (count κ) (extra b p κ) T.reject) (T.name R) (run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good))
      (Coins.avg κ (layer H) f (levels κ) 0) := by sorry

def reduced (κ : ℕ) (H : Block b p) (f : Bool) : Mat b :=
  if f then kernel κ H (levels κ) 0 else (2:ℂ)⁻¹ • (1 : Mat b)

theorem compressed (ht : Binary.result b p ≤ T.loc.a)
    {H : Block b p} (hh : ∀ v, packed H (read (R.bits v)))
    {f : Bool} (he : ∀ v, T.enable.test (read (R.bits v)) = f) :
    Boost.Sector (Panel.pad n (count κ) (extra b p κ) T.reject) (T.name R) (run (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)) (reduced κ H f) := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Boost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    proj h (U (column h f B j)) = column h f (A*B) j := by sorry

theorem scale_column (A B : Mat b) (z w : ℂ) (j : Fin b) :
    column h f (z • A - w • B) j = z • column h f A j - w • column h f B j := by sorry

theorem polynomial {U : UnitaryOn N} {A : Mat b} (ha : Sector h f U A) (j : Fin b) :
    proj h (step h U (point h f j)) = column h f (poly A) j := by sorry

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Reflection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem tail_ok (h : n ≤ N) : Good N (zeroTail n N) := by sorry

theorem tail_test (x : Bits n) (y : Bits t) :
    (zeroTail n (n+t)).test (read (join x y)) = true ↔ y = zeros t := by sorry

theorem projector (x : Bits N) :
    proj h (ket x) = if (zeroTail n N).test (read x) then ket x else 0 := by sorry

theorem mark_basis (x : Bits N) :
    mark h (ket x) = if (zeroTail n N).test (read x) then -(ket x) else ket x := by sorry

theorem reflect_basis (x : Bits N) :
    reflect h (ket x) = if (zeroTail n N).test (read x) then ket x else -(ket x) := by sorry

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Mirrors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem extra (n N : ℕ) : N ≤ width n N := by sorry

theorem bound (n N : ℕ) : room N (zeroTail n N) ≤ width n N := by sorry

def signal := raised (tail_ok h) (bound n N) ++ raised (tail_ok h) (bound n N)
def mirror := raised (tail_ok h).neg (show room N (neg (zeroTail n N)) ≤ width n N from le_rfl) ++ raised (tail_ok h).neg (show room N (neg (zeroTail n N)) ≤ width n N from le_rfl)

theorem signal_ket (x : Bits N) :
    run (signal h) (ReachPad (extra n N) (ket x)) =
      ReachPad (extra n N) (mark h (ket x)) := by sorry

theorem mirror_ket (x : Bits N) :
    run (mirror h) (ReachPad (extra n N) (ket x)) =
      ReachPad (extra n N) (reflect h (ket x)) := by sorry

theorem signal_run (ψ : Space N) :
    run (signal h) (ReachPad (extra n N) ψ) = ReachPad (extra n N) (mark h ψ) := by sorry

theorem mirror_run (ψ : Space N) :
    run (mirror h) (ReachPad (extra n N) ψ) = ReachPad (extra n N) (reflect h ψ) := by sorry

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Amplified
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad (extra n N) (step h (run U) ψ) := by sorry

theorem proj_lift (q : N ≤ m) (z : Space N) :
    proj (h.trans q) (ReachPad q z) = ReachPad q (proj h z) := by sorry

theorem amplified {U : Circuit N} {A : Mat b} (ha : Sector h f (run U) A) (j : Fin b) :
    proj (h.trans (extra n N)) (run (program h U) (point (h.trans (extra n N)) f j)) =
      column (h.trans (extra n N)) f (poly A) j := by sorry

def overhead (n N : ℕ) := 4*(24*(neg (zeroTail n N)).cost+3)

theorem cost (U : Circuit N) :
    U.length ≤ (program h U).length ∧ (program h U).length ≤ 3*U.length + overhead n N := by sorry

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Boost TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Direct (fun q => zeroTail (L q) (W q)) := by sorry

theorem width_fast (hl : Fast L) (hw : Fast W) :
    Fast (fun q => width (L q) (W q)) := by sorry

theorem uniform (hl : Fast L) (hw : Fast W) (h : ∀ q, L q ≤ W q)
    (hu : Uniform parameters W U) :
    Uniform parameters (fun q => width (L q) (W q)) (fun q => program (h q) (U q)) := by sorry

theorem inverse (hl : Fast L) (hw : Fast W) (h : ∀ q, L q ≤ W q)
    (hu : Uniform parameters W U) :
    Uniform parameters (fun q => width (L q) (W q)) (fun q => dagger (program (h q) (U q))) := by sorry

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Boost Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖A*C-B*D‖ ≤ ‖A-B‖+‖C-D‖ := by sorry

variable [NeZero b]

theorem lipschitz {A B : Mat b} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖poly A - poly B‖ ≤ 15*‖A-B‖ := by sorry

theorem exact {V : Mat b} (hv : V ∈ unitary (Mat b)) :
    poly ((2:ℂ)⁻¹ • V) = V := by sorry

theorem error {V A : Mat b} (hv : V ∈ unitary (Mat b)) (hd : δ ≤ (2:ℝ)⁻¹)
    (he : ‖A-(2:ℂ)⁻¹ • V‖ ≤ δ) : ‖poly A - V‖ ≤ 15*δ := by sorry

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Tree Amp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem fit : n ≤ T.total := by sorry

def oneChunk (j : ℕ) (H : Block b (j+3)) (f : Bool) : Mat b :=
  if f then exp (generator j H) else 1

def realized (κ : ℕ) (H : Block b p) (f : Bool) := Boost.poly (reduced κ H f)

theorem amplified (R : T.loc.Bank) (ht : Binary.result b p ≤ T.loc.a)
    {H : Block b p} (hh : ∀ v, packed H (read (R.bits v)))
    {f : Bool} (he : ∀ v, T.enable.test (read (R.bits v)) = f) (i : Fin b) :
    Boost.proj ((Panel.pad n (count κ) (extra b p κ) T.reject).trans (Boost.extra n (room (n+count κ+extra b p κ) T.reject))) (run (Boost.program (Panel.pad n (count κ) (extra b p κ) T.reject) (Panel.circuit (n:=n) (t:=count κ) (k:=extra b p κ) T.sweep.circuit T.good)) (Boost.point ((Panel.pad n (count κ) (extra b p κ) T.reject).trans (Boost.extra n (room (n+count κ+extra b p κ) T.reject))) (T.name R) i)) =
      Boost.column ((Panel.pad n (count κ) (extra b p κ) T.reject).trans (Boost.extra n (room (n+count κ+extra b p κ) T.reject))) (T.name R) (realized κ H f) i := by sorry

theorem one_unitary [NeZero b] {H : Block b (j+3)} (hs : IsSelfAdjoint (decode j H)) (f : Bool) :
    oneChunk j H f ∈ unitary (Mat b) := by sorry

theorem one_error [NeZero b] (hk : 0 < κ) {H : Block b (j+3)} (hs : IsSelfAdjoint (decode j H))
    (hv : ‖decode j H‖ ≤ 1) (f : Bool) :
    ‖realized κ H f - oneChunk j H f‖ ≤ 15*((2:ℝ)⁻¹^κ)^2 := by sorry

theorem full_power [NeZero b] (H : Block b (j+3)) (f : Bool) :
    oneChunk j H f ^ chunks b = if f then target j H else 1 := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Tree Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem economy : 1 ≤ T.compiled.length ∧ T.compiled.length ≤ T.allowance := by sorry

variable {L B P K : ℕ → ℕ} {U : ∀ q, Tree (L q) (B q) (P q) (K q)}

theorem ready (h : Inputs U) :
    Fast (fun q => (U q).total) ∧
    Uniform parameters (fun q => (U q).total) (fun q => (U q).compiled) ∧
    Uniform parameters (fun q => (U q).total) (fun q => dagger (U q).compiled) := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Bundle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖put h F w i‖^2 = ∑ a, ‖w a‖^2 := by sorry

def part (M : α → Mat b) (i j : Fin b) (a : α) : ℂ :=
  if q a = j then z a * M a i j else 0

theorem bound (hs : Separate F q) {M : α → Mat b} (hm : ∀ a, z a ≠ 0 → ‖M a‖ ≤ δ)
    (hz : ∑ a, ‖z a‖^2 = 1) (hd : 0 ≤ δ) (i j : Fin b) :
    ‖put h F (part q z M i j) i‖ ≤ δ := by sorry

end Bundle

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    output h F q z M = ∑ i, ∑ j, put h F (part q z M i j) i := by sorry

theorem estimate (hs : Separate F q) {M : α → Mat b} (hm : ∀ a, z a ≠ 0 → ‖M a‖ ≤ δ)
    (hz : ∑ a, ‖z a‖^2 = 1) (hd : 0 ≤ δ) :
    ‖output h F q z M‖ ≤ (b:ℝ)^2 * δ := by sorry

theorem compressed (U : UnitaryOn N) (M : α → Mat b)
    (he : ∀ a, proj h (U (point h (F a) (q a))) = column h (F a) (M a) (q a)) :
    proj h (U (input h F q z)) = output h F q z M := by sorry

theorem difference (M V : α → Mat b) :
    output h F q z M - output h F q z V = output h F q z (fun a => M a - V a) := by sorry

theorem clean (V : α → Mat b) : proj h (output h F q z V) = output h F q z V := by sorry

end Bundle

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Defect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ⟪proj h x,y⟫_ℂ = ⟪x,proj h y⟫_ℂ := by sorry

theorem distance (x y : Space N) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hc : proj h y = y)
    (hd : ‖proj h x - y‖ ≤ δ) : ‖x-y‖^2 ≤ 2*δ := by sorry

theorem full (U : UnitaryOn N) (M V : α → Mat b)
    (he : ∀ a, proj h (U (point h (F a) (q a))) = column h (F a) (M a) (q a))
    (hs : Separate F q) (hm : ∀ a, z a ≠ 0 → ‖M a - V a‖ ≤ 15*δ^2)
    (hz : ∑ a, ‖z a‖^2 = 1) (hd : 0 ≤ δ)
    (hx : ‖input h F q z‖ = 1) (hy : ‖output h F q z V‖ = 1) :
    ‖U (input h F q z)-output h F q z V‖ ≤ 6*(b:ℝ)*δ := by sorry

end Bundle

end Boost

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Tree Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Boost.Bundle.Separate (fun a => T.name (R a)) q := by sorry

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
      6*(b:ℝ)*((2:ℝ)⁻¹^κ) := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Action T.fit T.compiled (T.name R) (realized κ H f) := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Goes h U (source F q z) (result F q z V) (6*(b:ℝ)*δ) := by sorry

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
      (6*(b:ℝ)*((2:ℝ)⁻¹^κ)) := by sorry

end Tree

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Factors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem same (V : Series.Mat b) : tensor (fun _ : Fin k => V) = HighestWeight.powerMatrix k V := by sorry

theorem identity : tensor (fun _ : Fin k => (1 : Series.Mat b)) = 1 := by sorry

theorem multiply (V W : Table k b) : tensor (fun i => V i * W i) = tensor V * tensor W := by sorry

theorem adjoint (V : Table k b) : tensor (fun i => star (V i)) = star (tensor V) := by sorry

def act (V : Table k b) (z : Word k b → ℂ) := tensor V *ᵥ z

theorem mass (V : Table k b) (hv : ∀ i, V i ∈ unitary (Series.Mat b)) (x : Word k b → ℂ) :
    ∑ y, ‖act V x y‖^2 = ∑ y, ‖x y‖^2 := by sorry

def single (i : Fin k) (M : Series.Mat b) : Table k b := fun t => if t = i then M else 1

theorem one_place (i : Fin k) (M : Series.Mat b) (x y : Word k b) :
    tensor (single i M) x y =
      if ∀ t, t ≠ i → x t = y t then M (x i) (y i) else 0 := by sorry

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Letter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∑ j, M j (y i) • g (Function.update y i j) := by sorry

theorem insert (i : Fin k) (M : Series.Mat b) (V : Table k b) (z : Word k b → ℂ)
    (g : Word k b → E) :
    (∑ y, act V z y • ∑ j, M j (y i) • g (Function.update y i j)) =
      ∑ x, act (fun t => single i M t * V t) z x • g x := by sorry

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem begin (H : Block b (j+3)) : trajectory (k:=k) H 0 0 = fun _ => 1 := by sorry

theorem finish (H : Block b (j+3)) (hk : k ≤ s) :
    trajectory (k:=k) H s 0 = fun _ => target j H := by sorry

theorem turn [NeZero b] (H : Block b (j+3)) (s : ℕ) :
    trajectory (k:=k) H s (chunks b) = trajectory H (s+1) 0 := by sorry

theorem progress (H : Block b (j+3)) (hs : s < k) (r : ℕ) :
    trajectory (k:=k) H s (r+1) =
      fun t => single ⟨s,hs⟩ (Tree.oneChunk j H true) t * trajectory H s r t := by sorry

theorem idle (H : Block b (j+3)) (hs : ¬ s < k) (r : ℕ) :
    trajectory (k:=k) H s (r+1) = trajectory H s r := by sorry

theorem preserved [NeZero b] {H : Block b (j+3)} (hh : IsSelfAdjoint (decode j H))
    (s r : ℕ) (i : Fin k) : trajectory H s r i ∈ unitary (Series.Mat b) := by sorry

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    state x s r H = 0 := by sorry

theorem normalized [NeZero b] (x : Joint l b j) (s r : ℕ) :
    ∑ H, ∑ k, ∑ y, ‖state x s r H k y‖^2 = 1 := by sorry

def joint [NeZero b] (x : Joint l b j) (s r : ℕ) : Joint l b j :=
  ⟨state x s r,normalized x s r,fun H hh =>
    x.property.2 H (fun he => hh (silent he s r))⟩

theorem start (x : Joint l b j) : state x 0 0 = x.val := by sorry

theorem end_state (x : Joint l b j) : state x l 0 = TensorCall.transform (target j) x.val := by sorry

theorem reset [NeZero b] (x : Joint l b j) (s : ℕ) : state x s (chunks b) = state x (s+1) 0 := by sorry

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end
