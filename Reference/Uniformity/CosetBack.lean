import Reference.Uniformity.CosetMiddleCircuit
import Reference.QueryCircuits.QueryKeyCost
import Reference.Uniformity.BranchSignTM
import Reference.Uniformity.PositiveFixedValidity

-- Small Uniform Chronology Coset Back
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      1270*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 := by sorry

theorem decodeBack_bound (hn : 2≤n) (hd : 2≤d) :
    (decodeBack n d).length ≤
      39*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 ∧
    decodeBackWidth n d ≤
      39*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 := by sorry

theorem decodeFront_reverse (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) (T : SYT m.1)
    (hT : Refines m.2.1 T) :
    run (dagger (decodeFront n d)) (basisPad (decodeFrontWidth n d) (decodeStage m T)) =
      basisPad (decodeFrontWidth n d) (decodeSrcBit m T) := by sorry

theorem decodeBack_reverse (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (dagger (decodeBack n d)) (basisPad (decodeBackWidth n d) (decodeEmpty m)) =
      basisPad (decodeBackWidth n d) (output m) := by sorry

theorem decodeFront_reverse_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => decodeFrontWidth (f q) (g q))
      (fun q => dagger (decodeFront (f q) (g q))) := by sorry

theorem decodeBack_reverse_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => decodeBackWidth (f q) (g q))
      (fun q => dagger (decodeBack (f q) (g q))) := by sorry

theorem decodeFront_reverse_bound (hn : 2≤n) (hd : 2≤d) :
    (dagger (decodeFront n d)).length ≤
      1270*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 := by sorry

theorem decodeBack_reverse_bound (hn : 2≤n) (hd : 2≤d) :
    (dagger (decodeBack n d)).length ≤
      39*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => (g q+1)*g q) := by sorry

theorem size_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => size (f q) (g q)) := by sorry

theorem prec_fast (hg : Fast g) : Fast (fun q => prec (g q)) := by sorry

theorem span_fast (hg : Fast g) : Fast (fun q => span (g q)) := by sorry

theorem input_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => input (f q) (g q)) := by sorry

theorem stop_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => stop (f q) (g q)) := by sorry

theorem last_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => lastBank (f q) (g q)) := by sorry

theorem forward_print (hf : Fast f) (hg : Fast g) (ha : ∀ q, 2 ≤ g q) :
    BinaryPrinted (fun q => forward (f q) (ha q)) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Main Payload Print Back
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem top_fast (hg : Fast g) : Fast (fun q => top (g q)) := by sorry

theorem limits_fast (hg : Fast g) : BinaryBank (fun q => limits (g q)) := by sorry

theorem restored_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => restored (f q) (g q)) := by sorry

theorem recover_print (hf : Fast f) (hg : Fast g)
    (hl : ∀ q, 0 < f q) (ha : ∀ q, 2 ≤ g q) :
    BinaryPrinted (fun q => recover (hl q) (ha q)) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Main Payload Meter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem scale_pos (a : ℕ) : 0 < scale a := by sorry

theorem units_pos (ha : 2 ≤ a) : 0 < units a := by sorry

theorem units_cover (a : ℕ) : a*a*scale a ≤ units a := by sorry

theorem log_le (a : ℕ) {k : ℕ} (hk : k ≤ 4*(a*a)) : bits k ≤ 2*scale a := by sorry

theorem prec_le (a : ℕ) : prec a ≤ 2*scale a := by sorry

theorem space_le (ha : 2 ≤ a) (hlt : l ≤ a^2) : size l a + span a ≤ 4*units a := by sorry

theorem join_le (ha : 2 ≤ a) (hs : k ≤ 3*(a*a)) :
    126 * joinMass k (prec a) (prec a) ≤ 10584 * units a := by sorry

theorem other (a : ℕ) :
    diffFee (prec a)*(a*a) + sumFee (prec a)*(a*a) ≤ 59 * units a := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Main Count Init Fan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem distinct (hn : 2 ≤ n) (p : Fin n) (i : ℕ) : p ≠ wire hn p i := by sorry

def row (hn : 2 ≤ n) (p : Fin n) (i : ℕ) :=
  [controlNot p (wire hn p i) (distinct hn p i)]

def chunk (hn : 2 ≤ n) (p : Fin n) (k : ℕ) :=
  (List.range k).flatMap (row hn p)

def flipHigh (p : Fin n) (k : ℕ) (x : Bits n) : Bits n :=
  fun j => if p.val < j.val ∧ j.val ≤ p.val+k then x j ^^ x p else x j

theorem chunk_length (hn : 2 ≤ n) (p : Fin n) (k : ℕ) : (chunk hn p k).length = k := by sorry

theorem chunk_run (hn : 2 ≤ n) (p : Fin n) (k : ℕ) (hk : p.val + k < n)
    (x : Bits n) : run (chunk hn p k) (ket x) = ket (flipHigh p k x) := by sorry

theorem flipHigh_involutive (p : Fin n) (k : ℕ) : Function.Involutive (flipHigh p k) := by sorry

end Window

end FourierSchur.MainCount

end
end

-- Main Count Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    read (array m n) (SchurCode.pack y) = y := by sorry

def label (x : Labels m) : Bits (m*bits m) := SchurCode.pack (fun i => code (x i))

theorem label_inj : Function.Injective (label (m:=m)) := by sorry

abbrev planeWidth (κ : ℕ) := 2*κ+2*κ

def output (κ : ℕ) (x : Labels m) : Space (m*planeWidth κ) :=
  state (array m (planeWidth κ)) (target κ x)

theorem output_at (κ : ℕ) (x : Labels m) (y : Fin m → Bits (planeWidth κ)) :
    output κ x (SchurCode.pack y) = ∏ i, signedFamily κ (bits m) (code (x i)) (y i) := by sorry

abbrev span (m n t b : ℕ) := m*n+m*t+m*b

def bank (m n t b : ℕ) : Wires (fun _ : Fin m => n+t+b) (span m n t b) :=
  GridTensor.merge (GridTensor.merge (array m n) (array m t)) (array m b)

namespace Batch

def room (L : Wires (fun _ : Fin m => w) N) (i : Fin m) := (slot L i).choose

def localSlot (L : Wires (fun _ : Fin m => w) N) (i : Fin m) :
    Model.Layout N w (room L i) := (slot L i).choose_spec.choose

theorem active (L : Wires (fun _ : Fin m => w) N) (i : Fin m) (j : Fin w) :
    localSlot L i (.inl j) = L ⟨i,j⟩ := by sorry

def site (hm : 0<m) (k : ℕ) : Fin m := ⟨min k (m-1), by omega⟩

def through (hm : 0<m) (L : Wires (fun _ : Fin m => w) N)
    (C : Fin m → Circuit w) (k : ℕ) : Circuit N :=
  (List.range k).flatMap fun j => place (localSlot L (site hm j)) (C (site hm j))

def device (hm : 0<m) (L : Wires (fun _ : Fin m => w) N)
    (C : Fin m → Circuit w) := through hm L C m

theorem through_succ (hm : 0<m) (L : Wires (fun _ : Fin m => w) N)
    (C : Fin m → Circuit w) (i : Fin m) :
    through hm L C (i.val+1) = through hm L C i.val ++ place (localSlot L i) (C i) := by sorry

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Init Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    number x < 2^p ↔ ∀ j : Fin n, p ≤ j.val → x j = false := by sorry

theorem complement (x : Bits n) : number (fun j => !x j) + number x + 1 = 2^n := by sorry

def top (hn : 2 ≤ n) : Fin n := ⟨n-1, by omega⟩

theorem kept_iff (hn : 2 ≤ n) (x : Bits n) (p : Fin n) :
    kept (2^p.val) (2^n/2) (number x) ↔
      ∀ j : Fin n, p.val ≤ j.val → j.val < n-1 → x j = !(x (top hn)) := by sorry

def undo (hn : 2 ≤ n) (p : Fin n) (x : Bits n) : Bits n :=
  flipHigh p (n-(p.val+1)) (flipAt (top hn) x)

theorem supported (hn : 2 ≤ n) (x : Bits n) (p : Fin n) :
    (∀ j : Fin n, p.val+1 ≤ j.val → undo hn p x j = false) ↔
      kept (2^p.val) (2^n/2) (number x) := by sorry

end Window

end FourierSchur.MainCount

end
end

-- Main Count Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    promote x s (.inl (flat n d (.inl i))) = x (.inl i) := by sorry

theorem promote_right (x : Model.Layout N n a) (s : Model.Layout a d e) (i : Fin d) :
    promote x s (.inl (flat n d (.inr i))) = x (.inr (s (.inl i))) := by sorry

theorem promote_idle (x : Model.Layout N n a) (s : Model.Layout a d e) (i : Fin e) :
    promote x s (.inr i) = x (.inr (s (.inr i))) := by sorry

theorem nest_left (x : Model.Layout N n a) (s : Model.Layout n d e) (i : Fin d) :
    nest x s (.inl i) = x (.inl (s (.inl i))) := by sorry

theorem nest_right (x : Model.Layout N n a) (s : Model.Layout n d e) (i : Fin a) :
    nest x s (.inr (flat e a (.inr i))) = x (.inr i) := by sorry

theorem nest_extra (x : Model.Layout N n a) (s : Model.Layout n d e) (i : Fin e) :
    nest x s (.inr (flat e a (.inl i))) = x (.inl (s (.inr i))) := by sorry

theorem turn_side (e : Model.Layout N n a) (i : Fin n) :
    turn e (.inr i) = e (.inl i) := by sorry

def first (n b t r j : ℕ) :=
  if j < n then j else if j < n+b then j+(t+r) else j-b

theorem first_active (j : Fin (n+b+t+r)) :
    (LinearOccupationTransport.layout n b t r (.inl j)).val = first n b t r j.val := by sorry

def second (n t r a j : ℕ) :=
  if j < n then j else if j < n+t then j+a else j+r

theorem second_active (s : Model.Layout d t r)
    (he : ∀ i, (s (.inl i)).val = i.val + a) (h : d=t+r)
    (j : Fin (n+t+b)) :
    (CountAssembly.layout n b s (.inl j)).val = second n t r a j.val := by sorry

end Dock

end FourierSchur.MainCount

end
end

-- Main Count Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

@[simp] theorem empty : segment m 0 = ∅ := by sorry

@[simp] theorem full : segment m m = univ := by sorry

theorem next (i : Fin m) : segment m (i.val+1) = insert i (segment m i.val) := by sorry

theorem missing (i : Fin m) : i ∉ segment m i.val := by sorry

variable (hm : 0<m) (L : Wires (fun _ : Fin m => w) N) (C : Fin m → Circuit w)
  (u v : Fin m → Space w) (δ : Fin m → ℝ)

theorem through_length (k : ℕ) (hk : k ≤ m) :
    (through hm L C k).length = ∑ i ∈ segment m k, (C i).length := by sorry

theorem length : (device hm L C).length = ∑ i, (C i).length := by sorry

theorem through_run (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (he : ∀ i, ‖run (C i) (u i) - v i‖ ≤ δ i)
    (k : ℕ) (hk : k ≤ m) :
    ‖run (through hm L C k) (state L u) - state L (stage (segment m k) u v)‖ ≤
      ∑ i ∈ segment m k, δ i := by sorry

theorem parallel (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (he : ∀ i, ‖run (C i) (u i) - v i‖ ≤ δ i) :
    ‖run (device hm L C) (state L u) - state L v‖ ≤ ∑ i, δ i := by sorry

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Init Axis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (center hn p) (ket (undo hn p x)) = ket x := by sorry

theorem center_at (hn : 2 ≤ n) (p : Fin n) (x : Bits n) (v : Space n) :
    run (center hn p) v x = v (undo hn p x) := by sorry

theorem zero_reach (h : m ≤ n) : ReachPad h (ket (zeroBits m)) = ket (zeroBits n) := by sorry

theorem initial_axis (h : m ≤ n) (x : Bits n) :
    run (widen h (transform m)) (ket (zeroBits n)) x =
      if ∀ j : Fin n, m ≤ j.val → x j = false then drawScale m else 0 := by sorry

theorem axis_at (hn : 2 ≤ n) (p : Fin n) (x : Bits n) :
    run (axis hn p) (ket (zeroBits n)) x =
      if kept (2^p.val) (2^n/2) (number x) then drawScale (p.val+1) else 0 := by sorry

end Window

end FourierSchur.MainCount

end
end

-- Main Count Place
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (localSlot (bank m n t b) i (.inl j)).val = atWire m n t b i.val j.val := by sorry

def flatWire (s : ℕ × ℕ × ℕ × ℕ × ℕ) (j : ℕ) :=
  atWire s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 j

theorem flatWire_fast : Fast (fun z : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => flatWire z.1 z.2) := by sorry

variable {u : ℕ → ℕ} {i : ∀ z, Fin (f z)} {C : ∀ z, Circuit (g z+h z+k z)}

theorem place_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hk : Fast k)
    (hi : Fast (fun z => (i z).val))
    (hC : Uniform parameters (fun z => g z+h z+k z) C) :
    Uniform parameters (fun z => span (f z) (g z) (h z) (k z))
      (fun z => place (localSlot (bank (f z) (g z) (h z) (k z)) (i z)) (C z)) := by sorry

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Synthesis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        2*((segment m k).card:ℝ)*factor b δ * ‖partialState L v S f α ∅‖ := by sorry

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Init TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters f (fun q => chunk (hn q) (P q) (g q)) := by sorry

theorem axis_print (hf : Fast f) (hp : Fast (fun q => (P q).val)) (hn : ∀ q, 2 ≤ f q) :
    Uniform parameters f (fun q => axis (hn q) (P q)) := by sorry

def square (hn : 2 ≤ n) (p : Fin n) :=
  widen (Nat.le_add_right n n) (axis hn p) ++ SchurControl.carry n (axis hn p)

theorem square_print (hf : Fast f) (hp : Fast (fun q => (P q).val)) (hn : ∀ q, 2 ≤ f q) :
    Uniform parameters (fun q => f q + f q) (fun q => square (hn q) (P q)) := by sorry

theorem square_length (hn : 2 ≤ n) (p : Fin n) :
    (square hn p).length ≤ 2*(n^2+n+n+1) := by sorry

end Window

end FourierSchur.MainCount

end
end

-- Main Count Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      device (hm z) (bank (f z) (g z) (h z) (k z)) (D z)) := by sorry

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Init
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    drawScale (p+1) * drawScale (p+1) = (2*((2^p:ℕ):ℂ))⁻¹ := by sorry

theorem square_run (hn : 2 ≤ n) (p : Fin n) :
    run (square hn p) (ket (zeroBits (n+n))) = uniform n (2^p.val) (2^n/2) := by sorry

end Window

def mgPivot (hκ : 2 ≤ κ) (b : ℕ) : Fin (2*κ) :=
  ⟨MainConstant.winPow κ b, by unfold MainConstant.winPow; omega⟩

def mgInit (κ b : ℕ) : Circuit (2*κ+2*κ) :=
  if hκ : 2 ≤ κ then Window.square (by omega) (mgPivot hκ b) else []

theorem mgInit_run (hκ : 2 ≤ κ) (_fit : Fits κ (2^b)) :
    run (mgInit κ b) (ket (zeroBits _)) = MainConstant.initial κ b := by sorry

theorem mgInit_print (hκ : Small k) (hb : Small f) (hu : ∀ i, 2 ≤ k i) :
    Uniform parameters (fun q => 2*k q+2*k q) (fun q => mgInit (k q) (f q)) := by sorry

open ElementarySize (IsPolynomial index const)

theorem mgInit_bound :
    ∃ P, IsPolynomial P ∧ ∀ κ b, 2 ≤ κ → b ≤ κ+1 → (mgInit κ b).length ≤ P κ := by sorry

end FourierSchur.MainCount

end
end

-- Main Count Driver
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
