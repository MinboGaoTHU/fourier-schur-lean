import FourierSchur.PulseGeneration.PathAccept
import FourierSchur.PulseGeneration.PathSwitch
import FourierSchur.AlphabetCircuits.ClockFan

-- Digital Pulse Edge TM Path Label
section

/-! The physical ordered basis for the packed register has an injective matrix, length and padded-word label. -/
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

abbrev Key (b j : ℕ) := Block b (j+3) × VarWord (b^2) b
abbrev bits (b p : ℕ) := outSize b p
abbrev head (b : ℕ) := Nat.clog 2 (b^2+1)
abbrev lane (b : ℕ) := b^2*w b

def value (x : Joint (b^2) b j) (s r : ℕ) (a : Key b j) := state x s r a.1 a.2.1 a.2.2
def label (hb : 2 ≤ b) (a : Key b j) : Bits (bits b (j+3)) :=
  join (Binary.matrix a.1) (variableWord hb a.2.1 a.2.2 ∘ letterOrder b)

theorem matrix_injective : Function.Injective (Binary.matrix (b:=b) (w:=p)) := by
  intro X Y h
  apply Encoding.inj
  rw [← Binary.Order.matrix_read,← Binary.Order.matrix_read] at h
  funext i
  obtain ⟨u,rfl⟩ := (Binary.Order.matrixOrder b p).surjective i
  exact congrFun h u

theorem label_inj (hb : 2 ≤ b) : Function.Injective (label (j:=j) hb) := by
  rintro ⟨H,k,x⟩ ⟨J,t,y⟩ he
  obtain ⟨h₁,h₂⟩ := (UniformDigitCoin.join_eq _ _ _ _).mp he
  have hh : H = J := matrix_injective h₁
  subst J
  have hw : variableWord hb k x = variableWord hb t y := by
    funext i
    obtain ⟨u,rfl⟩ := (letterOrder b).surjective i
    exact congrFun h₂ u
  obtain ⟨hk,hw⟩ := (UniformDigitCoin.join_eq _ _ _ _).mp hw
  have ht : k = t := Encoding.inj hk
  subst t
  have hz : zeroWord hb k x = zeroWord hb k y := Encoding.inj hw
  have hy : x = y := by
    funext i
    have hi : i.val < b^2 := by omega
    have ha := congrFun hz ⟨i.val,hi⟩
    simp only [zeroWord,dif_pos i.isLt] at ha
    exact ha
  subst y
  rfl

theorem ordered (hb : 2 ≤ b) (k : Fin (b^2+1)) (x : Word k.val b) :
    variableWord hb k x ∘ direct b =
      join (code k) (OriginalAlphabet.RowMove.Field.letters (w b)
        (fun i => (zeroWord hb k x i).val)) := by
  rw [variableWord,direct,join_order,OriginalAlphabet.RowMove.Field.ordered]
  rfl

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path States
section

/-! Physical state vectors agree with the ordered TensorCall input and output, for the entire joint wavefunction over the matrix register. -/
set_option autoImplicit false
set_option maxHeartbeats 120000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

def present (hb : 2 ≤ b) (x : Joint (b^2) b j) (s r : ℕ) :=
  ∑ a, value x s r a • ket (label hb a)

theorem tagged_word (hb : 2 ≤ b) (H : Block b (j+3)) (k : Fin (b^2+1))
    (y : Word k.val b) :
    tensorState b (j+3) (slot (GridFlagAux.turn (flat (width (Block b (j+3))) (letters b))) (code H) (ket (variableWord hb k y))) =
      ket (label hb (j:=j) (H,⟨k,y⟩)) := by
  change tensorState b (j+3) (tagged (code H) (ket (variableWord hb k y))) = _
  rw [Binary.Order.tensor_apply,Binary.Order.letterState,transport_ket,Equiv.symm_symm,tagged_ket]
  rfl

theorem present_eq (hb : 2 ≤ b) (x : Joint (b^2) b j) (s r : ℕ) :
    present hb x s r =
      tensorState b (j+3) (TensorCall.physical hb code (state x s r)) := by
  rw [present,Fintype.sum_prod_type]
  rw [TensorCall.physical,map_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Fintype.sum_sigma,TensorCall.vector,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul,map_smul,tagged_word]
  rfl

theorem present_norm (hb : 2 ≤ b) (x : Joint (b^2) b j) (s r : ℕ) :
    ‖present hb x s r‖ = 1 := by
  let : NeZero b := ⟨by omega⟩
  rw [present_eq,LinearIsometryEquiv.norm_map]
  exact (TensorCall.exact_norm hb (joint x s r)).1

theorem present_zero (hb : 2 ≤ b) (x : Joint (b^2) b j) :
    present hb x 0 0 = tensorState b (j+3) (exactInput hb x) := by
  rw [present_eq,start]
  rfl

theorem present_last (hb : 2 ≤ b) (x : Joint (b^2) b j) :
    present hb x (b^2) 0 = tensorState b (j+3) (exactOutput hb x) := by
  rw [present_eq,end_state]
  rfl

theorem present_reset (hb : 2 ≤ b) (x : Joint (b^2) b j) (s : ℕ) :
    present hb x s (chunks b) = present hb x (s+1) 0 := by
  let : NeZero b := ⟨by omega⟩
  rw [present_eq,present_eq,reset]

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Fields
section

/-! Physical addresses read the exact matrix bits, binary length and every padded letter without extra relabeling gates. -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

def offset (b p : ℕ) (s : ℕ) := Binary.result b p + head b + w b*s

theorem before (b p s : ℕ) : Binary.result b p ≤ offset b p s := by unfold offset; omega

theorem after {s : ℕ} (p : ℕ) (hs : s < b^2) : offset b p s + w b ≤ bits b p := by
  unfold bits outSize offset
  rw [letters_width]
  have h : w b*s+w b ≤ b^2*w b := by
    rw [← Nat.mul_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hs
  unfold head w at *
  omega

theorem payload (hb : 2 ≤ b) (a : Key b j) (i : Fin (head b + lane b)) :
    read (label hb a) (Binary.result b (j+3)+i.val) =
      join (code a.2.1) (OriginalAlphabet.RowMove.Field.letters (w b)
        (fun r => (zeroWord hb a.2.1 a.2.2 r).val)) i := by
  let u : Fin (letters b) := (finCongr (letters_width b)).symm i
  have hu : u.val = i.val := rfl
  rw [label,← hu,read_right _ _ _ u.isLt,read_index _ u]
  change variableWord hb a.2.1 a.2.2 (direct b (finCongr (letters_width b) u)) = _
  rw [show finCongr (letters_width b) u = i from (finCongr _).apply_symm_apply i]
  exact congrFun (ordered hb _ _) i

theorem matrix (hb : 2 ≤ b) (a : Key b j) : packed a.1 (read (label hb a)) :=
  fun i => read_left _ _ _ i.isLt

theorem length (hb : 2 ≤ b) (a : Key b j) :
    Reads (read (label hb a)) (Binary.result b (j+3)) (head b) a.2.1.val := by
  intro i hi
  exact (payload hb a (left _ _ ⟨i,hi⟩)).trans ((join_left _ _ _).trans (LabelRankBits.code_fin _ _))

def digit (hb : 2 ≤ b) (s : Fin (b^2)) (a : Key b j) := zeroWord hb a.2.1 a.2.2 s

theorem data (hb : 2 ≤ b) (a : Key b j) (s : Fin (b^2)) (i : Fin (w b)) :
    read (label hb a) (offset b (j+3) s.val + i.val) = (digit hb s a).val.testBit i.val := by
  let q := OriginalAlphabet.Hot.rows (b^2) (w b) ⟨s,i⟩
  have he : offset b (j+3) s.val + i.val = Binary.result b (j+3) +
      (right (head b) (lane b) q).val := by
    change Binary.result b (j+3) + head b + w b*s.val + i.val =
      Binary.result b (j+3)+(head b+(i.val+w b*s.val))
    omega
  rw [he,payload]
  exact (join_right _ _ q).trans (OriginalAlphabet.RowMove.Field.letter_at _ _ s i)

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Slot
section

/-! The physical slot activation reads the length register with a binary comparison. All matrix and length bits precede the first possible data offset. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

def enabled (b p i : ℕ) := less (head b) (known i) (bus (Binary.result b p))

theorem digit_positive (hb : 2 ≤ b) : 0 < w b := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) b
  by_contra! he
  rw [show Nat.clog 2 b = 0 from Nat.eq_zero_of_le_zero he,pow_zero] at h
  omega

theorem header_bound (b p : ℕ) : Binary.result b p + head b ≤ bits b p := by
  unfold bits outSize head
  rw [letters_width]
  omega

def slotTree (hb : 2 ≤ b) (j κ : ℕ) (i : Fin (b^2)) :
    Tree (bits b (j+3)) b (j+3) κ where
  loc := ⟨offset b (j+3) i.val,after _ i.isLt,digit_positive hb⟩
  table := Nat.le_add_right _ _
  pos := Nat.succ_pos _
  enable := enabled b (j+3) i.val
  valid := (known_good _).less (bus_good (header_bound b _))

def bank (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (a : Key b j) :=
  (slotTree hb j κ i).loc.frame (label hb a)

theorem source (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (a : Key b j) :
    (slotTree hb j κ i).name (bank hb κ i a) (digit hb i a) = label hb a := by
  let W := (slotTree hb j κ i).loc
  obtain ⟨u,h⟩ := W.exhaustive (label hb a)
  have he : digits (w b) (address (digit hb i a)).val = u := by
    funext t
    have hu := (W.frame (label hb a)).data u t
    rw [h] at hu
    exact (data hb a i t).symm.trans ((read_index _ (W.atBit t)).trans hu)
  unfold Tree.name Tree.basis
  rw [he]
  exact h

theorem fixed (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (a : Key b j)
    (u : Bits (w b)) (t : ℕ) (ht : t < offset b (j+3) i.val) :
    read ((bank hb κ i a).bits u) t = read (label hb a) t := by
  have hn : t < bits b (j+3) :=
    ht.trans_le ((Nat.le_add_right _ _).trans (after _ i.isLt))
  let v := digits (w b) (address (digit hb i a)).val
  have hv : (bank hb κ i a).bits v = label hb a := source hb κ i a
  rw [← hv]
  simp only [Packed.read,dif_pos hn]
  apply Window.Bank.fixed
  intro s he
  have he' : t = offset b (j+3) i.val + s.val := congrArg Fin.val he
  omega

theorem table (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (a : Key b j) (u : Bits (w b)) :
    packed a.1 (read ((bank hb κ i a).bits u)) := by
  intro t
  exact (fixed hb κ i a u _ (t.isLt.trans_le (before _ _ _))).trans (matrix hb a _)

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Activation
section

/-! Length control and spectator bits are invariant under every possible selected-letter replacement. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

def active (i : Fin (b^2)) (a : Key b j) := decide (i.val < a.2.1.val)

theorem activation (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (a : Key b j) (u : Bits (w b)) :
    (slotTree hb j κ i).enable.test (read ((bank hb κ i a).bits u)) = active i a := by
  let x := read ((bank hb κ i a).bits u)
  have hi : b^2+1 ≤ 2^head b := Nat.le_pow_clog (by decide) _
  have h : Reads x (Binary.result b (j+3)) (head b) a.2.1.val := by
    intro r hr
    exact (fixed hb κ i a u _ (by unfold offset; omega)).trans (length hb a _ hr)
  have hv : Tests.value (known i.val) (head b) x = i.val :=
    (value_binary (B:=known i.val) (k:=i.val) (m:=head b) (x:=x)
      (fun _ _ => rfl)).trans (Nat.mod_eq_of_lt (by omega))
  change decide (Tests.value (known i.val) (head b) x <
    Tests.value (bus (Binary.result b (j+3))) (head b) x) = _
  rw [hv,bus_value h (a.2.1.isLt.trans_le hi)]
  rfl

theorem other (hb : 2 ≤ b) (κ : ℕ) {i t : Fin (b^2)} (ht : t ≠ i)
    (a : Key b j) (u : Bits (w b)) (r : Fin (w b)) :
    read ((bank hb κ i a).bits u) (offset b (j+3) t.val + r.val) =
      (digit hb t a).val.testBit r.val := by
  let v := digits (w b) (address (digit hb i a)).val
  have hv : (bank hb κ i a).bits v = label hb a := source hb κ i a
  rw [← data hb a t r]
  have hn : offset b (j+3) t.val + r.val < bits b (j+3) :=
    (Nat.add_lt_add_left r.isLt _).trans_le (after _ t.isLt)
  rw [← hv]
  simp only [Packed.read,dif_pos hn]
  apply Window.Bank.fixed
  intro s he
  have he' : offset b (j+3) t.val + r.val = offset b (j+3) i.val + s.val := congrArg Fin.val he
  have he'' : w b*t.val + r.val = w b*i.val + s.val := by unfold offset at he'; omega
  have hh : OriginalAlphabet.Hot.rows (b^2) (w b) ⟨t,r⟩ =
      OriginalAlphabet.Hot.rows (b^2) (w b) ⟨i,s⟩ := by
    apply Fin.ext
    change r.val+w b*t.val = s.val+w b*i.val
    omega
  exact ht (congrArg Sigma.fst ((OriginalAlphabet.Hot.rows _ _).injective hh))

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Distinct
section

/-! The matrix bits, length and little-endian letters jointly determine the entire physical data bank. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

theorem determine {x y : Bits (bits b p)}
    (hm : ∀ i < Binary.result b p, read x i = read y i)
    (hh : ∀ i < head b, read x (Binary.result b p+i) = read y (Binary.result b p+i))
    (hd : ∀ i : Fin (b^2), ∀ k : Fin (w b),
      read x (offset b p i.val + k.val) = read y (offset b p i.val + k.val)) :
    x = y := by
  have ht (i : Fin (bits b p)) (he : read x i.val = read y i.val) : x i = y i :=
    (read_index x i).symm.trans (he.trans (read_index y i))
  apply bits_ext
  · intro i
    exact ht _ (hm _ i.isLt)
  intro i
  obtain ⟨j,rfl⟩ := (finCongr (letters_width b)).symm.surjective i
  obtain ⟨z,rfl⟩ := (finSumFinEquiv : Fin (head b) ⊕ Fin (lane b) ≃ _).surjective j
  cases z with
  | inl j => exact ht _ (hh _ j.isLt)
  | inr j =>
    obtain ⟨⟨s,k⟩,rfl⟩ := (OriginalAlphabet.Hot.rows (b^2) (w b)).surjective j
    apply ht
    change read x (Binary.result b p+(head b+(k.val+w b*s.val))) =
      read y (Binary.result b p+(head b+(k.val+w b*s.val)))
    rw [show Binary.result b p+(head b+(k.val+w b*s.val)) = offset b p s.val+k.val
      by unfold offset; omega]
    exact hd s k

def replace (i : Fin (b^2)) (a : Key b j) (h : i.val < a.2.1.val) (r : Fin b) : Key b j :=
  (a.1,⟨a.2.1,Function.update a.2.2 ⟨i.val,h⟩ r⟩)

theorem changed (hb : 2 ≤ b) (i : Fin (b^2)) (a : Key b j)
    (h : i.val < a.2.1.val) (r : Fin b) (t : Fin (b^2)) :
    digit hb t (replace i a h r) = if t = i then r else digit hb t a := by
  by_cases ht : t = i
  · subst t; simp [digit,replace,zeroWord,h]
  simp only [digit,replace,zeroWord,if_neg ht]
  by_cases hk : t.val < a.2.1.val
  · have hv : (⟨t.val,hk⟩ : Fin a.2.1.val) ≠ ⟨i.val,h⟩ :=
      fun he => ht (Fin.ext (congrArg (fun u : Fin a.2.1.val => u.val) he))
    simp only [dif_pos hk,Function.update_of_ne hv]
  simp only [dif_neg hk]
  erw [dif_neg hk]

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Write
section

/-! Rewriting the selected physical data slot agrees exactly with function update of the corresponding logical letter. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

def rowName (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (a : Key b j) :=
  (slotTree hb j κ i).name (bank hb κ i a)

theorem current (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (a : Key b j) (r : Fin b)
    (s : Fin (w b)) :
    read (rowName hb κ i a r) (offset b (j+3) i.val + s.val) = r.val.testBit s.val :=
  (read_index _ ((slotTree hb j κ i).loc.atBit s)).trans
    ((bank hb κ i a).data (digits (w b) (address r).val) s)

theorem rewrite_letter (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (a : Key b j)
    (h : i.val < a.2.1.val) (r : Fin b) :
    rowName hb κ i a r = label hb (replace i a h r) := by
  let v := digits (w b) (address r).val
  apply determine (b:=b) (p:=j+3)
  · intro t ht
    exact (table hb κ i a v ⟨t,ht⟩).trans (matrix hb (replace i a h r) ⟨t,ht⟩).symm
  · intro t ht
    exact (fixed hb κ i a v _ (by unfold offset; omega)).trans
      ((length hb a _ ht).trans (length hb (replace i a h r) _ ht).symm)
  intro t s
  rw [data,changed]
  by_cases ht : t = i
  · subst t
    rw [if_pos rfl]
    exact current hb κ _ _ _ _
  rw [if_neg ht]
  exact other hb κ ht a v s

theorem idle_sum (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (a : Key b j)
    (h : ¬ i.val < a.2.1.val) :
    (∑ r : Fin b, Tree.oneChunk j a.1 (active i a) r (digit hb i a) •
      ket (rowName hb κ i a r)) = ket (label hb a) := by
  have he : Tree.oneChunk j a.1 (active i a) = 1 := by simp [active,Tree.oneChunk,h]
  rw [he]
  simp only [Matrix.one_apply,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  exact congrArg ket (source hb κ i a)

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path One Slot
section

/-! For each active length the physical slot advances one exponential chunk. At shorter lengths the entire contribution is exactly unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

def unitaryAt (i : Fin (b^2)) (a : Key b j) := Tree.oneChunk j a.1 (active i a)

theorem progress_sum (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (x : Joint (b^2) b j)
    (r : ℕ) (H : Block b (j+3)) (k : Fin (b^2+1)) :
    (∑ y : Word k.val b, value x i.val r (H,⟨k,y⟩) •
      ∑ t : Fin b, unitaryAt i (j:=j) (H,⟨k,y⟩) t (digit hb i (H,⟨k,y⟩)) •
        ket (rowName hb κ i (H,⟨k,y⟩) t)) =
    ∑ y : Word k.val b, value x i.val (r+1) (H,⟨k,y⟩) • ket (label hb (H,⟨k,y⟩)) := by
  by_cases hi : i.val < k.val
  · let M := Tree.oneChunk j H true
    let g := fun y : Word k.val b => ket (label hb (j:=j) (H,⟨k,y⟩))
    have h := insert ⟨i.val,hi⟩ M (trajectory H i.val r) (x.val H k) g
    rw [← show trajectory H i.val (r+1) =
      (fun t => single ⟨i.val,hi⟩ M t * trajectory H i.val r t) from progress H hi r] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun y _ => congrArg (fun v => value x i.val r (H,⟨k,y⟩) • v) ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [rewrite_letter hb κ i _ hi]
    have he : active i (j:=j) (H,⟨k,y⟩) = true := decide_eq_true hi
    have hd : digit hb i (j:=j) (H,⟨k,y⟩) = y ⟨i.val,hi⟩ := dif_pos hi
    rw [unitaryAt,he,hd]
    rfl
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [unitaryAt,idle_sum hb κ i _ hi]
  unfold value state
  dsimp only
  rw [idle H hi]

theorem advance (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (x : Joint (b^2) b j) (r : ℕ) :
    Tree.result (rowName hb κ i) (digit hb i) (value x i.val r) (unitaryAt i) =
      present hb x i.val (r+1) := by
  conv_lhs => rw [Tree.result,Fintype.sum_prod_type]
  conv_rhs => rw [present,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun k _ => progress_sum hb κ i x r H k

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Increment
section

/-! One physical substep advances the exact intermediate state with uniform control of the complete Euclidean defect. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

theorem supply (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) (x : Joint (b^2) b j) (r : ℕ) :
    Tree.source (rowName hb κ i) (digit hb i) (value x i.val r) =
      present hb x i.val r := by
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun t => value x i.val r a • ket t) (source hb κ i a)

theorem valid_ids (hb : 2 ≤ b) (κ : ℕ) (i : Fin (b^2)) :
    Function.Injective (fun a : Key b j => rowName hb κ i a (digit hb i a)) := by
  intro a c h
  exact label_inj hb ((source hb κ i a).symm.trans (h.trans (source hb κ i c)))

theorem normalized_key [NeZero b] (x : Joint (b^2) b j) (s r : ℕ) :
    ∑ a, ‖value x s r a‖^2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma,value]
  exact normalized x s r

theorem valid_key (x : Joint (b^2) b j) (s r : ℕ) (a : Key b j) (ha : value x s r a ≠ 0) :
    IsSelfAdjoint (decode j a.1) ∧ ‖decode j a.1‖ ≤ 1 := by
  apply x.property.2
  intro h
  apply ha
  rw [value,silent h]
  rfl

def deviation (b κ : ℕ) := 6*(b:ℝ)*((2:ℝ)⁻¹^κ)

theorem increment (hb : 2 ≤ b) (hk : 0 < κ) (i : Fin (b^2))
    (x : Joint (b^2) b j) (r : ℕ) :
    Tree.Goes (slotTree hb j κ i).fit (slotTree hb j κ i).compiled
      (present hb x i.val r) (present hb x i.val (r+1)) (deviation b κ) := by
  let : NeZero b := ⟨by omega⟩
  have hx := (Tree.step (slotTree hb j κ i) (before _ _ i.val) hk
    (bank hb κ i (j:=j)) (digit hb i) (value x i.val r) Prod.fst (active i)
    (table hb κ i) (activation hb κ i) (valid_ids hb κ i)
    (valid_key x i.val r) (normalized_key x i.val r))
  have he := supply hb κ i x r
  have hf := advance hb κ i x r
  rw [← he,← hf]
  exact hx (he ▸ present_norm hb x _ _) (hf ▸ present_norm hb x _ _)

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Slots
section

/-! All letter positions use the same register count and gate budget. A common width is used throughout without resetting any physical wires. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

theorem count (hb : 2 ≤ b) : 0 < b^2 := by
  have : 0 < b := by omega
  positivity
def idx (hb : 2 ≤ b) (s : ℕ) := wire (count hb) s

def widthAt (hb : 2 ≤ b) (j κ : ℕ) := (slotTree hb j κ (idx hb 0)).total
def perStep (hb : 2 ≤ b) (j κ : ℕ) := (slotTree hb j κ (idx hb 0)).allowance

theorem cost_eq (hb : 2 ≤ b) (j κ : ℕ) (s t : Fin (b^2)) :
    (slotTree hb j κ s).reject.cost = (slotTree hb j κ t).reject.cost := by
  simp only [Tree.reject,Coins.reject,slotTree,enabled,neg,meet,either,less,bus,known,const]

theorem size_eq (hb : 2 ≤ b) (j κ : ℕ) (s t : Fin (b^2)) :
    (slotTree hb j κ s).size = (slotTree hb j κ t).size := by
  unfold Tree.size room flatWidth
  rw [cost_eq hb j κ s t]

theorem fit (hb : 2 ≤ b) (j κ : ℕ) (s : Fin (b^2)) :
    (slotTree hb j κ s).total ≤ widthAt hb j κ := by
  change Boost.width _ (slotTree hb j κ s).size ≤ Boost.width _ (slotTree hb j κ (idx hb 0)).size
  rw [size_eq hb j κ s (idx hb 0)]

theorem budget (hb : 2 ≤ b) (j κ : ℕ) (s : Fin (b^2)) :
    (slotTree hb j κ s).allowance = perStep hb j κ := by
  unfold perStep Tree.allowance Tree.charge
  rw [cost_eq hb j κ s (idx hb 0),size_eq hb j κ s (idx hb 0)]

theorem roomAt (hb : 2 ≤ b) (j κ : ℕ) : bits b (j+3) ≤ widthAt hb j κ :=
  (slotTree hb j κ (idx hb 0)).fit

def slice (hb : 2 ≤ b) (j κ : ℕ) (s : Fin (b^2)) :=
  widen (fit hb j κ s) (slotTree hb j κ s).compiled

def chain (hb : 2 ≤ b) (j κ : ℕ) (s : Fin (b^2)) :=
  copies (slice hb j κ s) (chunks b)

def prefixCircuit (hb : 2 ≤ b) (j κ t : ℕ) :=
  (List.range t).flatMap fun s => chain hb j κ (idx hb s)

def gates (hb : 2 ≤ b) (j κ : ℕ) := prefixCircuit hb j κ (b^2)

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Slots Cost
section

/-! Both magnitude bounds and loop non-emptiness are obtained from the concrete list length. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

def price (hb : 2 ≤ b) (j κ : ℕ) := b^2*(chunks b*perStep hb j κ)

theorem slice_cost (hb : 2 ≤ b) (j κ : ℕ) (s : Fin (b^2)) :
    1 ≤ (slice hb j κ s).length ∧ (slice hb j κ s).length ≤ perStep hb j κ := by
  rw [slice,widen_length,← budget hb j κ s]
  exact (slotTree hb j κ s).economy

theorem chain_cost (hb : 2 ≤ b) (j κ : ℕ) (s : Fin (b^2)) :
    1 ≤ (chain hb j κ s).length ∧ (chain hb j κ s).length ≤ chunks b*perStep hb j κ := by
  rw [chain,copies_length]
  obtain ⟨h₁,h₂⟩ := slice_cost hb j κ s
  exact ⟨Nat.mul_pos (chunks_pos b) h₁,Nat.mul_le_mul_left _ h₂⟩

theorem prefix_succ (hb : 2 ≤ b) (j κ t : ℕ) :
    prefixCircuit hb j κ (t+1) = prefixCircuit hb j κ t ++ chain hb j κ (idx hb t) := by
  rw [prefixCircuit,List.range_succ,List.flatMap_append,List.flatMap_singleton]
  rfl

theorem cost (hb : 2 ≤ b) (j κ : ℕ) :
    b^2 ≤ (gates hb j κ).length ∧ (gates hb j κ).length ≤ price hb j κ := by
  have h (t : ℕ) : t ≤ (prefixCircuit hb j κ t).length ∧
      (prefixCircuit hb j κ t).length ≤ t*(chunks b*perStep hb j κ) := by
    induction t with
    | zero => simp [prefixCircuit]
    | succ t ih =>
      rw [prefix_succ,List.length_append,Nat.succ_mul]
      obtain ⟨h₁,h₂⟩ := chain_cost hb j κ (idx hb t)
      exact ⟨Nat.add_le_add ih.1 h₁,Nat.add_le_add ih.2 h₂⟩
  exact h _

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Slots Run
section

/-! The full physical tensor Hamiltonian list obeys a coherent joint error estimate by telescoping over the actual sequence of gates. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

theorem grow {h : n ≤ N} {U : Circuit N} {x y : Space n} (hg : Tree.Goes h U x y δ)
    (v : N ≤ m) : Tree.Goes (h.trans v) (widen v U) x y δ := by
  rw [Tree.Goes,← ReachPad_comp h v,← ReachPad_comp h v,widen_run,← map_sub,LinearIsometry.norm_map]
  exact hg

theorem advance_by {h : n ≤ N} {U V : Circuit N} {x y z : Space n} {ε : ℝ}
    (hu : Tree.Goes h U x y δ) (hv : Tree.Goes h V y z ε) :
    Tree.Goes h (U ++ V) x z (δ+ε) := by
  rw [Tree.Goes,run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run V (ReachPad h y)) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add hu hv

theorem blank {h : n ≤ N} (x : Space n) : Tree.Goes h [] x x 0 := by
  change ‖ReachPad h x - ReachPad h x‖ ≤ 0
  simp

theorem chain_run (hb : 2 ≤ b) (hk : 0 < κ) (x : Joint (b^2) b j) (i : Fin (b^2)) :
    Tree.Goes (roomAt hb j κ) (chain hb j κ i)
      (present hb x i.val 0) (present hb x (i.val+1) 0) (chunks b * deviation b κ) := by
  have hh (r : ℕ) :
      Tree.Goes (roomAt hb j κ) (copies (slice hb j κ i) r)
        (present hb x i.val 0) (present hb x i.val r) (r*deviation b κ) := by
    induction r with
    | zero => rw [Nat.cast_zero,zero_mul]; exact blank _
    | succ r ih =>
      rw [copies_succ,Nat.cast_succ,add_mul,one_mul]
      exact advance_by ih (grow (increment hb hk i x r) (fit hb j κ i))
  rw [← present_reset hb x i.val]
  exact hh _

def error (b κ : ℕ) := ((b^2:ℕ):ℝ)*(chunks b*deviation b κ)

theorem run_all (hb : 2 ≤ b) (hk : 0 < κ) (x : Joint (b^2) b j) :
    Tree.Goes (roomAt hb j κ) (gates hb j κ)
      (tensorState b (j+3) (exactInput hb x))
      (tensorState b (j+3) (exactOutput hb x)) (error b κ) := by
  have hh (t : ℕ) (ht : t ≤ b^2) :
      Tree.Goes (roomAt hb j κ) (prefixCircuit hb j κ t)
        (present hb x 0 0) (present hb x t 0) (t*(chunks b*deviation b κ)) := by
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul]; exact blank _
    | succ t ih =>
      have he : (idx hb t).val = t := min_eq_left (by omega)
      have ha := chain_run hb hk x (idx hb t)
      rw [he] at ha
      rw [prefix_succ,Nat.cast_succ,add_mul,one_mul]
      exact advance_by (ih (by omega)) ha
  rw [← present_zero,← present_last]
  exact hh _ le_rfl

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Slots TM
section

/-! A single binary-key printer computes the dimensions, repetition counts, controlled slot program and the full ordered gate word in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Printer
variable {B J K I : ℕ → ℕ} {hb : ∀ q, 2 ≤ B q}

theorem clog : Small (Nat.clog 2) := by
  have hs := SmallEraseTM.bits_small.comp
    (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1)))
  have he : (fun x : ℕ => SmallCycleControl.bits (x-1)) = Nat.clog 2 := by
    funext x
    change Nat.clog 2 (x-1+1) = _
    cases x <;> simp
  rwa [he] at hs

theorem count_fast (h : Fast B) : Fast (fun q => B q^2) := by
  simp only [sq]
  exact nprod h h

theorem head_fast (h : Fast B) : Fast (fun q => head (B q)) :=
  clog.binary.comp (nplus (count_fast h) (fast_const 1))

theorem table_fast (h : Fast B) (hj : Fast J) :
    Fast (fun q => Binary.result (B q) (J q+3)) :=
  nprod (nprod (fast_const 2) (nprod h h)) (nplus hj (fast_const 3))

theorem bits_fast (h : Fast B) (hj : Fast J) : Fast (fun q => bits (B q) (J q+3)) := by
  simp only [bits,outSize,letters_width]
  exact nplus (table_fast h hj)
    (nplus (head_fast h) (nprod (count_fast h) (clog.binary.comp h)))

theorem chunks_fast (h : Fast B) : Fast (fun q => chunks (B q)) :=
  nprod (fast_const 32) (A2TMSqrt.power (clog.comp h))

theorem at_slot (hb : ∀ q, 2 ≤ B q) (h : Fast B) (hj : Fast J) (hk : Small K) (hi : Fast I) :
    Tree.Inputs (fun q => slotTree (hb q) (J q) (K q) (idx (hb q) (I q))) := by
  have hd := Binary.clip_fast (count_fast h) hi
  have ht := table_fast h hj
  have hl := head_fast h
  refine ⟨bits_fast h hj,h,nplus hj (fast_const 3),hk,
    nplus (nplus ht hl) (nprod (clog.binary.comp h) hd),?_⟩
  intro u hu
  exact Readable.less (A:=fun q => known (idx (hb (u q)) (I (u q))).val)
    (B:=fun q => bus (Binary.result (B (u q)) (J (u q)+3)))
    (known_print (hd.comp hu)) (bus_print (ht.comp hu)) (hl.comp hu)

theorem size (hb : ∀ q, 2 ≤ B q) (h : Fast B) (hj : Fast J) (hk : Small K) :
    Fast (fun q => widthAt (hb q) (J q) (K q)) :=
  (Tree.ready (at_slot hb h hj hk (fast_const 0))).1

theorem repeated (hb : ∀ q, 2 ≤ B q) (h : Fast B) (hj : Fast J) (hk : Small K) (hi : Fast I) :
    Uniform parameters (fun q => widthAt (hb q) (J q) (K q))
      (fun q => chain (hb q) (J q) (K q) (idx (hb q) (I q))) :=
  SmallAmplifyTM.uniform_copies
    (widen_uniform (Tree.ready (at_slot hb h hj hk hi)).2.1 (size hb h hj hk)
      (fun q => fit (hb q) (J q) (K q) _)) (chunks_fast h) (fun _ => chunks_pos _)

theorem generated (hb : ∀ q, 2 ≤ B q) (h : Fast B) (hj : Fast J) (hk : Small K) :
    Uniform parameters (fun q => widthAt (hb q) (J q) (K q))
      (fun q => gates (hb q) (J q) (K q)) := by
  have hu := TMPair.unpair.fst
  exact uniform_range (fun q i => chain (hb q) (J q) (K q) (idx (hb q) i))
    (size hb h hj hk) (count_fast h) (fun q => (cost _ _ _).1)
    (repeated (fun q => hb q.unpair.1) (h.comp hu) (hj.comp hu) (hk.comp hu) TMPair.unpair.snd)

theorem inverse (hb : ∀ q, 2 ≤ B q) (h : Fast B) (hj : Fast J) (hk : Small K) :
    Uniform parameters (fun q => widthAt (hb q) (J q) (K q))
      (fun q => dagger (gates (hb q) (J q) (K q))) :=
  TMAdjoint.uniform_dagger (generated hb h hj hk)

end Printer

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Endpoint
section

/-! The ordinary physical tensor call is interpreted in the original logical order. Its total error is below one target dyadic unit. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

def accuracy (b d : ℕ) := d+4*w b+8
def fractionAt (d : ℕ) := Arithmetic.work d+ticks d
def wires (hb : 2 ≤ b) (d : ℕ) := widthAt hb (fractionAt d) (accuracy b d)
def table (hb : 2 ≤ b) (d : ℕ) : Circuit (wires hb d) :=
  gates hb (fractionAt d) (accuracy b d)
theorem room (hb : 2 ≤ b) (d : ℕ) : outSize b (fractionAt d+3) ≤ wires hb d :=
  roomAt hb _ _

def order (b d : ℕ) := tensorOrder b (fractionAt d+3)
def call (hb : 2 ≤ b) (d : ℕ) := logical (order b d) (room hb d) (table hb d)

theorem accuracy_pos (b d : ℕ) : 0 < accuracy b d := Nat.succ_pos _

theorem small (b d : ℕ) : error b (accuracy b d) ≤ ((2:ℝ)^d)⁻¹ := by
  have hb : (b:ℝ) ≤ (2:ℝ)^w b := by exact_mod_cast (address_bound b)
  have h : (b:ℝ)^3 ≤ ((2:ℝ)^w b)^3 := by gcongr
  simp only [error,deviation,accuracy,chunks,addresses,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    inv_pow]
  change (b:ℝ)^2 * (32*2^w b * (6*b*((2:ℝ)^(d+4*w b+8))⁻¹)) ≤ _
  rw [pow_add,pow_add,mul_comm 4, pow_mul]
  field_simp
  linarith [pow_nonneg (by positivity : (0:ℝ) ≤ 2^w b) 3]

theorem from_run {h : outSize b (j+3) ≤ N} {U : Circuit N} (hb : 2 ≤ b) {ε : ℝ}
    (hr : ∀ x : Joint (b^2) b j, Tree.Goes h U
      (tensorState b (j+3) (exactInput hb x)) (tensorState b (j+3) (exactOutput hb x)) δ)
    (he : δ ≤ ε) :
    Guard.Solves hb (physical_room (tensorOrder b (j+3)).symm h)
      (logical (tensorOrder b (j+3)) h U) ε := by
  intro x
  exact (interpreted (tensorOrder b (j+3)) h U
    (exactInput hb x) (exactOutput hb x)).trans_le (le_trans (hr x) he)

theorem solved (hb : 2 ≤ b) (d : ℕ) :
    Guard.Solves hb (physical_room (order b d).symm (room hb d))
      (call hb d) (((2:ℝ)^d)⁻¹) := by
  exact from_run (j:=fractionAt d) (h:=room hb d) (U:=table hb d) hb
    (fun x => run_all hb (accuracy_pos b d) x) (small b d)

theorem controlled_error (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) :
    ((2:ℝ)^Arithmetic.digits A c L)⁻¹ ≤ Real.exp (-(A+1+c+2)*L) := by
  refine (Arithmetic.bits_control hA hc hL).2.2.trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Uniform
section

/-! An explicit total key names all dimensions b ≥ 2 and all precisions d. The ordinary and controlled programs have joint binary Turing printers. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

variable {B D : ℕ → ℕ}

theorem accuracy_small (hb : Fast B) (hd : Small D) :
    Small (fun q => accuracy (B q) (D q)) :=
  (hd.add ((Small.const 4).mul (Printer.clog.comp hb))).add (Small.const 8)

theorem fraction_small (hd : Small D) : Small (fun q => fractionAt (D q)) :=
  (((Small.const 5).mul hd).add (Small.const 1)).add (((Small.const 2).mul hd).add (Small.const 4))

theorem uniform (hb : ∀ q, 2 ≤ B q) (hB : Fast B) (hD : Small D) :
    Fast (fun q => wires (hb q) (D q)) ∧
    Uniform parameters (fun q => wires (hb q) (D q)) (fun q => table (hb q) (D q)) ∧
    Uniform parameters (fun q => wires (hb q) (D q)) (fun q => dagger (table (hb q) (D q))) :=
  ⟨Printer.size hb hB (fraction_small hD).binary (accuracy_small hB hD),
    Printer.generated hb hB (fraction_small hD).binary (accuracy_small hB hD),
    Printer.inverse hb hB (fraction_small hD).binary (accuracy_small hB hD)⟩

def key (b d : ℕ) := Nat.pair (b-2) (2^d)
def dim (u : ℕ) := u.unpair.1+2
def bitsAt (u : ℕ) := Nat.clog 2 u.unpair.2
theorem positive (u : ℕ) : 2 ≤ dim u := Nat.le_add_left _ _

theorem names (hb : 2 ≤ b) (d : ℕ) : dim (key b d) = b ∧ bitsAt (key b d) = d := by
  simp [key,dim,bitsAt,Nat.sub_add_cancel hb,Nat.clog_pow]

theorem pair_fast {X Y : ℕ → ℕ} (hx : Fast X) (hy : Fast Y) :
    Fast (fun q => Nat.pair (X q) (Y q)) :=
  OriginalAlphabet.Hot.Actual.pair_nat hx hy

theorem key_fast (hb : Fast B) (hd : Small D) : Fast (fun q => key (B q) (D q)) := by
  unfold key
  exact pair_fast (X:=fun q => B q-2) (Y:=fun q => 2^D q)
    (nat_sub.comp (hb.pair (fast_const 2))) (A2TMSqrt.power hd)

def size (u : ℕ) := wires (positive u) (bitsAt u)
def program (u : ℕ) : Circuit (size u) := table (positive u) (bitsAt u)

theorem printer : Fast size ∧ Uniform parameters size program ∧
    Uniform parameters size (fun u => dagger (program u)) :=
  uniform positive (nplus TMPair.unpair.fst (fast_const 2)) (Printer.clog.comp TMPair.unpair.snd)

theorem controlled :
    Uniform parameters (fun u => size u+size u) (fun u => Echo.twin (program u)) ∧
    Uniform parameters (fun u => size u+size u+1) (fun u => Echo.Local.trigger (program u)) ∧
    Uniform parameters (fun u => size u+size u+1) (fun u => dagger (Echo.Local.trigger (program u))) ∧
    ∀ u, PulseSparsePlace.Controls (Echo.twin (program u)) (Echo.Local.trigger (program u)) ∧
      (Echo.twin (program u)).length = 2*(program u).length ∧
      (Echo.Local.trigger (program u)).length ≤ 30*(program u).length :=
  Echo.Local.compiler printer.2.1

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Bill
section

/-! Exact closed forms for the two work registers and the threshold predicate. They are independent of the matrix contents and the slot. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

namespace Bill

def tableBits (b m : ℕ) := 2+(8+19*m+(24+19*m)*b)*b
def checkBits (b m p : ℕ) := 14+2*(tableBits b m+9)*p+2*tableBits b m
def fresh (b m p d : ℕ) := m+p+13+4*(1+10*d)+tableBits b m+checkBits b m p
def filter (d f t : ℕ) := 14+10*t+(18+10*(d+f))*d

theorem check_eq (b m p : ℕ) :
    (check b p m 0 0 0 0).cost = checkBits b m p := by
  simp only [check,checkBits,tableBits,xor,Tests.same,either,neg,meet,less,bus,bit,fetch_cost]
  ring

theorem fresh_eq (b p d : ℕ) :
    Sweep.stride b p d = fresh b (w b) p d := by
  rw [Sweep.stride,Focus.reserve,check_eq,fetch_cost]
  unfold Focus.sample Sweep.controls fresh tableBits
  ring

theorem filter_eq (hb : 2 ≤ b) (j κ : ℕ) (s : Fin (b^2)) :
    (slotTree hb j κ s).reject.cost = filter (Tree.levels κ) (fraction κ) (head b) := by
  simp only [Tree.reject,Coins.reject,slotTree,enabled,neg,meet,either,less,bus,
    known,const,bit,some_cost,Coins.choice,Coins.ends,Coins.leading_cost,Coins.under,filter]
  ring

def extraBits (b m p d f t : ℕ) :=
  d+f+d*fresh b m p d + filter d f t + 3

theorem workspace (hb : 2 ≤ b) (j κ : ℕ) (s : Fin (b^2)) :
    (slotTree hb j κ s).size =
    bits b (j+3) + extraBits b (w b) (j+3) (Tree.levels κ) (fraction κ) (head b) := by
  unfold Tree.size Tests.room flatWidth scratchSize Tree.extra Tree.count Sweep.past
  rw [fresh_eq,filter_eq]
  unfold extraBits
  omega

end Bill

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Bill Gates
section

/-! The polynomial coefficients count complete circuits, including the prefixed word comparisons, transforms and both reflection workspaces. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

namespace Bill

def perStage (b m p d : ℕ) :=
  2*((m+(1+p))^2+(m+(1+p))) + 48*fresh b m p d + m*(24*(1+10*d)+9)
def perCall (b m p d f t : ℕ) :=
  3*(d*perStage b m p d + 2*((d+f)^2+(d+f)) + 12*filter d f t + 1) +
    204+480*extraBits b m p d f t

theorem stage_cost (b p d : ℕ) :
    Focus.charge b p (Sweep.controls d) = perStage b (w b) p d := by
  unfold Focus.charge
  rw [← show Sweep.stride b p d = Focus.reserve b p (Sweep.controls d) from rfl,fresh_eq]
  rfl

theorem overhead (n k : ℕ) : Boost.overhead n (n+k) = 204 + 480*k := by
  simp only [Boost.overhead,Boost.zeroTail,Nat.add_sub_cancel_left,every,neg,bit]
  ring

theorem wire_count (n k : ℕ) : Boost.width n (n+k) = n+6*k+5 := by
  simp only [Boost.width,Tests.room,flatWidth,scratchSize,Boost.zeroTail,
    Nat.add_sub_cancel_left,every,neg,bit]
  ring

theorem unit_cost (hb : 2 ≤ b) (j κ : ℕ) :
    perStep hb j κ =
      perCall b (w b) (j+3) (Tree.levels κ) (fraction κ) (head b) := by
  unfold perStep Tree.allowance Tree.charge Sweep.charge
  rw [workspace,overhead,stage_cost,filter_eq]
  unfold Tree.count perCall
  omega

theorem width_eq (hb : 2 ≤ b) (j κ : ℕ) :
    widthAt hb j κ = bits b (j+3) +
      6*extraBits b (w b) (j+3) (Tree.levels κ) (fraction κ) (head b) + 5 := by
  change Boost.width _ (slotTree hb j κ (idx hb 0)).size = _
  rw [workspace,wire_count]

def units (b m p d f t : ℕ) :=
  perCall b m p d f t + (2*(b*b)*p+(t+b^2*m)+6*extraBits b m p d f t + 5)

theorem aggregate (hb : 2 ≤ b) (j κ : ℕ) :
    perStep hb j κ + widthAt hb j κ =
      units b (w b) (j+3) (Tree.levels κ) (fraction κ) (head b) := by
  rw [unit_cost,width_eq,bits,outSize,letters_width]
  rfl

end Bill

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Width
section

/-! Size calculation needs only the binary precision. In particular the sequence of factorial thresholds need not be evaluated while computing the wire count. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

variable {B D : ℕ → ℕ}

theorem fraction_fast (hd : Fast D) : Fast (fun q => fractionAt (D q)) :=
  nplus (nplus (nprod (fast_const 5) hd) (fast_const 1))
    (nplus (nprod (fast_const 2) hd) (fast_const 4))

theorem accuracy_fast (hb : Fast B) (hd : Fast D) : Fast (fun q => accuracy (B q) (D q)) :=
  nplus (nplus hd (nprod (fast_const 4) (Printer.clog.binary.comp hb))) (fast_const 8)

theorem levels_fast (hk : Fast D) : Fast (fun q => Tree.levels (D q)) :=
  nplus (nplus (nprod (fast_const 2) hk) (fast_const 1)) (fast_const 2)

theorem bits_fast (hk : Fast D) : Fast (fun q => fraction (D q)) :=
  nplus (nplus (nprod (fast_const 3) hk) (fast_const 4)) (fast_const (Nat.clog 2 1))

theorem wires_fast (hb : ∀ q, 2 ≤ B q) (hB : Fast B) (hD : Fast D) :
    Fast (fun q => wires (hb q) (D q)) := by
  have hj := fraction_fast hD
  have hk := accuracy_fast hB hD
  have hu := Printer.bits_fast hB hj
  have hl := levels_fast hk
  have hf := bits_fast hk
  have hc := nplus hl hf
  have hn := Sweep.size_fast (nplus hu hc) hB (nplus hj (fast_const 3)) hl hl
  have he := nplus (nplus (fast_const 14) (nprod (fast_const 10) (Printer.head_fast hB)))
    (nprod (nplus (fast_const 18) (nprod (fast_const 10) hc)) hl)
  apply Boost.width_fast hu
  apply flatWidth_fast hn (fast_const 0)
  simp only [Bill.filter_eq]
  exact he

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Digital Pulse Edge TM Path Length
section

/-! The actual output gate count pays for the full unary precision, even when the precision is provided in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

theorem panel_length {U : Circuit (n+t+k)} {E : Expr} (h : Good (n+t) E) :
    U.length ≤ (Panel.circuit U h).length := by
  simp only [Panel.circuit,Panel.middle,List.length_append,widen_length]
  omega

theorem tree_length (S : Tree n b p κ) :
    Tree.levels κ ≤ S.compiled.length := by
  have hv := S.sweep.cost.1
  have hu := panel_length (n:=n) (t:=Tree.count κ) (k:=Tree.extra b p κ)
    (U:=S.sweep.circuit) S.good
  exact hv.trans (hu.trans (Boost.cost S.includeAt S.machine).1)

theorem step_length (hb : 2 ≤ b) (j κ : ℕ) (i : Fin (b^2)) :
    Tree.levels κ ≤ (chain hb j κ i).length := by
  rw [chain,copies_length,slice,widen_length]
  exact (tree_length _).trans (Nat.le_mul_of_pos_left _ (chunks_pos b))

theorem table_length (hb : 2 ≤ b) (d : ℕ) : d ≤ (table hb d).length := by
  have hh (s : ℕ) :
      d ≤ (prefixCircuit hb (fractionAt d) (accuracy b d) (s+1)).length := by
    rw [prefix_succ,List.length_append]
    have he : d ≤ Tree.levels (accuracy b d) := by
      unfold Tree.levels ShearGatesTaylor.depth accuracy
      omega
    exact (he.trans (step_length _ _ _ _)).trans (Nat.le_add_left _ _)
  unfold table gates
  have hs : (b^2-1)+1 = b^2 := Nat.sub_add_cancel (count hb)
  have hx := hh (b^2-1)
  rwa [hs] at hx

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Deploy
section

/-! Feed the manufactured tensor word, in its actual gate
order, into the calibrated clocked machine. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control
open DigitalPulse.Edge.Series.Tests.Factors
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Fan.Request (rank level depth)
open DigitalPulse.Edge.Echo (inverse_order)
open DigitalPulse.Edge.Guard (Trace Solves)
open DigitalPulse.Edge.Binary.Order (physical_room)
open PulseSlot (callFactor)
variable {A C a : ℝ} {dual flip side : Bool}
variable {m n z : ℕ}
open Request (capacity capacity_fast)
namespace Device

theorem cap (z : ℕ) : 2 ≤ capacity z := by
  have hr := Request.positive_rank z
  have hl : 0 < level z := Nat.succ_pos _
  unfold capacity HaarTail.capacity
  exact (Nat.le_mul_of_pos_right _ hr).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hl))

def tapeWidth (A a : ℝ) (z : ℕ) := Deploy.wires (cap z) (depth A a z)
def gates (A a : ℝ) (z : ℕ) : Circuit (tapeWidth A a z) := Deploy.table (cap z) (depth A a z)

theorem size_fast (A a : ℝ) : Fast (tapeWidth A a) :=
  Deploy.wires_fast cap capacity_fast (Fan.Request.depth_fast A a)

theorem enlarged {b d : ℕ} {δ : ℝ} (hb : 2 ≤ b) (h : ((2:ℝ)^d)⁻¹ ≤ δ) :
    Solves (j:=Deploy.fractionAt d) hb (physical_room (Deploy.order b d).symm (Deploy.room hb d))
      (Deploy.call hb d) δ := fun x => (Deploy.solved hb d x).trans h

theorem solved (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (z : ℕ) (hL : 240 ≤ level z) : Request.accurate A a z hL (gates A a z) := by
  let b := capacity z
  let d := depth A a z
  have hb := cap z
  have hl : 1 ≤ (level z : ℝ) := by exact_mod_cast (by omega : 1 ≤ level z)
  have hδ : ((2:ℝ)^d)⁻¹ ≤ Request.allowance A a z := by
    have h := Deploy.controlled_error (Request.rate_pos ha hA) (PulseSlot.callFactor_two ha) hl
    rw [Request.digit_count] at h
    exact h
  refine ⟨physical_room (Deploy.order b d).symm (Deploy.room hb d),Deploy.call hb d,?_,
    inverse_order (Deploy.order b d) (Deploy.room hb d) (Deploy.table hb d)⟩
  exact enlarged (d:=d) hb hδ

def request (A a : ℝ) (z : ℕ) := Deploy.key (capacity z) (depth A a z)

theorem at_size (A a : ℝ) (z : ℕ) : Deploy.size (request A a z) = tapeWidth A a z := by
  obtain ⟨hb,hd⟩ := Deploy.names (cap z) (depth A a z)
  have he {b d : ℕ} (h : 2 ≤ b) (eb : b = capacity z) (ed : d = depth A a z) :
      Deploy.wires h d = tapeWidth A a z := by subst b d; rfl
  exact he (Deploy.positive _) hb hd

theorem same {b d : ℕ} (h : 2 ≤ b) (eb : b = capacity z) (ed : d = depth A a z) :
    HEq (Deploy.table h d) (gates A a z) := by
  subst b d
  rfl

theorem at_gates (A a : ℝ) (z : ℕ) :
    HEq (Deploy.program (request A a z)) (gates A a z) := by
  obtain ⟨hb,hd⟩ := Deploy.names (cap z) (depth A a z)
  exact same (Deploy.positive _) hb hd

end Device
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Bill Bound
section

/-! A single positive-coefficient polynomial bounds all ancillas and repeated gates. The allowance is quadratic in alphabet size and cubic in requested precision per substep. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

namespace Bill

theorem monotone {b m p d f t M P D F T : ℕ} (hm : m ≤ M) (hp : p ≤ P)
    (hd : d ≤ D) (hf : f ≤ F) (ht : t ≤ T) :
    units b m p d f t ≤ units b M P D F T := by
  unfold units perCall perStage extraBits filter fresh checkBits tableBits
  gcongr

theorem cubic (hb : 1 ≤ b) (hd : 1 ≤ d) :
    units b d (15*d) (29*d) (43*d) (3*d) ≤ 1000000000000*b^2*d^3 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hd
  unfold units perCall perStage extraBits filter fresh checkBits tableBits
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem limits (hd : 1 ≤ d) (hb : b ≤ 2^d) :
    w b ≤ d ∧ head b ≤ 3*d ∧ fractionAt d+3 ≤ 15*d ∧
    Tree.levels (accuracy b d) ≤ 29*d ∧ fraction (accuracy b d) ≤ 43*d := by
  have hw : w b ≤ d := (Nat.clog_le_iff_le_pow (by decide)).mpr hb
  have hh : head b ≤ 3*d := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have he : b^2 ≤ 2^(2*d) := by rw [Nat.mul_comm,pow_mul]; exact Nat.pow_le_pow_left hb _
    exact Nat.succ_le_of_lt (he.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  unfold fractionAt Arithmetic.work ticks Tree.levels ShearGatesTaylor.depth fraction
    RoundedTaylor.precision accuracy
  rw [show Nat.clog 2 1 = 0 by decide]
  omega

theorem per (hb : 2 ≤ b) (hd : 1 ≤ d) (h : b ≤ 2^d) :
    perStep hb (fractionAt d) (accuracy b d) + wires hb d ≤ 1000000000000*b^2*d^3 := by
  obtain ⟨hw,ht,hp,hk,hf⟩ := limits hd h
  rw [wires,aggregate]
  exact (monotone hw hp hk hf ht).trans (cubic (by omega) hd)

end Bill

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Charged
section

/-! The additional unary accuracy string is computed by the machine
from a binary request. Its cost is paid by the actual printed list. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control
open DigitalPulse.Edge.Series.Tests.Factors
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Fan.Request (rank level depth)
open DigitalPulse.Edge.Echo (inverse_order)
open DigitalPulse.Edge.Guard (Trace Solves)
open DigitalPulse.Edge.Binary.Order (physical_room)
open PulseSlot (callFactor)
variable {A C a : ℝ} {dual flip side : Bool}
variable {m n z : ℕ}
open Request (capacity capacity_fast)
namespace Device

open A2TM (Ix Small)
open Model.Generation (unsigned)
open EffectiveLibraryInteger (tuple)
open Polynomial (X eval_X eval_add)
open TMPlaceCore (fast_unsigned)
variable {W V : ℕ → ℕ}

theorem remap {U : ∀ z, Circuit (W z)} (hu : Generation.Uniform parameters W U)
    (f : ℕ → ℕ)
    (hf : Writes (charge parameters (fun z => U (f z))) (query parameters)
      (fun t => code (f t.1))) :
    Generation.Uniform parameters (fun z => W (f z)) (fun z => U (f z)) := by
  let E := fun z => U (f z)
  let g := fun t : ℕ × ℕ => (f t.1,t.2)
  have hq : Writes (charge parameters E) (query parameters) (fun t => query parameters (g t)) := by
    have h₁ : Writes (charge parameters E) (query parameters) (fun t => unsigned (f t.1)) :=
      fast_unsigned.apply (u:=fun t : ℕ × ℕ => f t.1) hf
    have ht : Poly TMParse.rest := TMParse.rest_fast
    have h₂ := ht.apply (query_bound parameters E)
    simp only [SmallEraseTM.query_eq,TMParse.rest_unsigned,g] at h₂ ⊢
    exact h₁.append h₂
  obtain ⟨P,hP⟩ := hq.output_bound
  obtain ⟨y,hw,hy⟩ := (uniform_iff parameters U).mp hu
  apply (uniform_iff _ E).mpr
  refine ⟨fun t => y (g t),hq.trans (hw.reindex g (X+P) ?_),fun t => hy (g t)⟩
  intro t
  have hi := hP t
  simp only [query,List.length_append,List.length_map,g] at hi
  simp only [charge,g,E,eval_add,eval_X] at hi ⊢
  omega

theorem rename {U : ∀ z, Circuit (W z)} {D : ∀ z, Circuit (V z)} (e : ∀ i, W i = V i)
    (h : ∀ i, HEq (U i) (D i)) (hu : Generation.Uniform parameters W U) :
    Generation.Uniform parameters V D := by
  have he : W = V := funext e
  subst V
  have hd : U = D := funext fun i => eq_of_heq (h i)
  rw [← hd]
  exact hu

theorem equal_cost {n m : ℕ} {U : Circuit n} {D : Circuit m} (e : n = m) (h : HEq U D) :
    U.length = D.length := by subst m; rw [eq_of_heq h]

end Device
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Price
section

/-! The actual circuit and wire count together are bounded by a constant times b⁵d³. The chosen precision makes this fit the direct-call budget. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

namespace Bill

theorem chunks_le (hb : 2 ≤ b) : chunks b ≤ 64*b := by
  have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < b from hb)
  have he : Nat.clog 2 b = Nat.clog 2 b - 1 + 1 :=
    (Nat.sub_add_cancel (digit_positive hb)).symm
  rw [Nat.pred_eq_sub_one] at hh
  unfold chunks addresses
  rw [he,pow_succ]
  omega

theorem bill (hb : 2 ≤ b) (hd : 1 ≤ d) (h : b ≤ 2^d) :
    (table hb d).length + wires hb d ≤ 64000000000000*b^5*d^3 := by
  let m := perStep hb (fractionAt d) (accuracy b d)
  have he := (cost hb (fractionAt d) (accuracy b d)).2
  have hc : (table hb d).length ≤ b^2*(64*b*m) :=
    he.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (chunks_le hb)))
  have hz : 0 < 64*b := by omega
  have hw : wires hb d ≤ b^2*(64*b*wires hb d) :=
    (Nat.le_mul_of_pos_left _ hz).trans
      (Nat.le_mul_of_pos_left _ (count hb))
  calc
    _ ≤ b^2*(64*b*m) + b^2*(64*b*wires hb d) := Nat.add_le_add hc hw
    _ = b^2*(64*b*(m+wires hb d)) := by ring
    _ ≤ b^2*(64*b*(1000000000000*b^2*d^3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (per hb hd h))
    _ = _ := by ring

theorem log_lower (hb : 2 ≤ b) (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) :
    L ≤ Real.log (((b^2:ℕ):ℝ) / Real.exp (-((A+1)+c+2+12)*L)) := by
  have hp : 1 ≤ ((b^2:ℕ):ℝ) := by exact_mod_cast count hb
  rw [Real.log_div (by linarith) (Real.exp_pos _).ne',Real.log_exp]
  nlinarith [Real.log_nonneg hp]

theorem digits_le (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) :
    (Arithmetic.digits A c L:ℝ) ≤ L^2 := by
  have h := precision_upper (by linarith : 0 < A+2) (by linarith : 0 < c) hL
  have hp : 0 ≤ (A+2+4*c+2)/Real.log 2 + 4 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < c := by linarith
    positivity
  have hl : (A+2+4*c+2)/Real.log 2 + 4 ≤ L := by linarith
  unfold Arithmetic.digits
  exact (Nat.cast_le.mpr (Nat.le_add_right _ 3)).trans
    (h.trans ((mul_le_mul_of_nonneg_right hl (by linarith)).trans_eq (sq _).symm))

end Bill

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Base
section

/-! Total binary generation at unbounded represented length, with no
unary clock parameter and no tensor oracle in the input. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control
open DigitalPulse.Edge.Series.Tests.Factors
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Fan.Request (rank level depth)
open DigitalPulse.Edge.Echo (inverse_order)
open DigitalPulse.Edge.Guard (Trace Solves)
open DigitalPulse.Edge.Binary.Order (physical_room)
open PulseSlot (callFactor)
variable {A C a : ℝ} {dual flip side : Bool}
variable {m n z : ℕ}
open Request (capacity capacity_fast)
namespace Device

open A2TM (Ix Small)
open Model.Generation (unsigned)
open EffectiveLibraryInteger (tuple)
open Polynomial (X eval_X eval_add)
open TMPlaceCore (fast_unsigned)
variable {W V : ℕ → ℕ}

def fromPair (v : ℕ × Ix) := Deploy.key (capacity v.1) v.2.val

theorem pair_fast : Fast fromPair := by
  have h := (fast_id (α:=ℕ × Ix))
  exact Hot.Actual.pair_nat (RawShuffle.difference (capacity_fast.comp h.fst) (fast_const 2))
    (A2TMSqrt.power (Small.of_fast h.snd))

theorem read (A a : ℝ) :
    Writes (charge parameters (fun z => Deploy.program (request A a z))) (query parameters)
      (fun t => code (request A a t.1)) := by
  let D := fun z => Deploy.program (request A a z)
  have he (z : ℕ) : depth A a z ≤ (D z).length := by
    have h := equal_cost (at_size A a z) (at_gates A a z)
    exact (Deploy.table_length (cap z) (depth A a z)).trans h.ge
  have hk := SmallUniform.binary_k D
  have hu := SmallUniform.unary_budget D (Fan.Request.depth_fast A a) he
  exact pair_fast.apply (u:=fun t : ℕ × ℕ => (t.1,Ix.mk (depth A a t.1))) (tuple hk hu)

theorem printed (A a : ℝ) :
    Generation.Uniform parameters (tapeWidth A a) (gates A a) :=
  rename (at_size A a) (at_gates A a) (remap Deploy.printer.2.1 (request A a) (read A a))

theorem printed_inverse (A a : ℝ) :
    Generation.Uniform parameters (tapeWidth A a) (fun z => dagger (gates A a z)) :=
  TMAdjoint.uniform_dagger (printed A a)

end Device
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Charge
section

/-! Explicit constants suffice uniformly for every permissible pulse parameter tuple. No size or error witness depends on an individual matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

def coefficient : ℝ := 16000000000000
theorem coefficient_pos : 0 < coefficient := by unfold coefficient; norm_num

theorem priced (σ : ℝ) (hb : 2 ≤ b) (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) (hbe : (b:ℝ) ≤ Real.exp (c*L)) :
    let d := Arithmetic.digits A c L
    ((table hb d).length:ℝ) + wires hb d ≤ directCharge coefficient 1 6 1 b σ (A+1) c L := by
  intro d
  obtain ⟨hd,he,_⟩ := Arithmetic.bits_control hA hc hL
  have hi : b ≤ 2^d := by exact_mod_cast hbe.trans he
  let v := Real.log (((b^2:ℕ):ℝ) / Real.exp (-((A+1)+c+2+12)*L))
  have hh : L ≤ v := Bill.log_lower hb hA hc hL
  have hl : 0 < L := by linarith
  have hv : 0 < v := by linarith
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have h₁ : (b:ℝ)^5 ≤ ((b^2:ℕ):ℝ)^4 := by
    rw [Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ hb' (by norm_num)
  have h₂ : (d:ℝ)^3 ≤ v^6 := by
    calc
      _ ≤ (L^2)^3 := pow_le_pow_left₀ (by positivity) (Bill.digits_le hA hc hL hu) _
      _ = L^6 := (pow_mul _ 2 3).symm
      _ ≤ v^6 := pow_le_pow_left₀ hl.le hh _
  have h₃ : ((table hb d).length:ℝ) + wires hb d ≤ 64000000000000*(b:ℝ)^5*(d:ℝ)^3 := by
    exact_mod_cast Bill.bill hb hd hi
  refine h₃.trans ?_
  rw [directCharge]
  apply le_add_of_le_of_nonneg _ (by positivity)
  calc
    _ ≤ 64000000000000 * ((b^2:ℕ):ℝ)^4 * v^6 := by gcongr
    _ = _ := by unfold coefficient v; ring

theorem table_bound (σ : ℝ) (hb : 2 ≤ b) (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) (hbe : (b:ℝ) ≤ Real.exp (c*L)) :
    ((table hb (Arithmetic.digits A c L)).length:ℝ) ≤ directCharge coefficient 1 6 1 b σ (A+1) c L :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (priced σ hb hA hc hL hu hbe)

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Concrete
section

/-! Clocked evolution with the concrete generated tensors. The estimate
is for the same physical list printed by the binary machine. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Polynomial (X)
open HaarFinalParam (power degree)
open DigitalPulse.Edge.Echo.Local (trigger selected)
open DigitalPulse.Edge.Scanned (substitute local_marks)

variable {T₀ : ∀ z, Circuit (M z)}

open Device (gates tapeWidth)

def physical (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (P : Polynomial ℕ)
    (z : ℕ) : Prop :=
  let T := gates A a z
  let x := Fan.Request.input z
  let L := Fan.Request.level z
  let W := drive A C a dual V z
  records Z A C a dual side V z T ∧
  (x.1 ≤ limit z → x.2.1 ≤ limit z → (power countPower:ℝ) ≤ a → 0 < A → 1 ≤ x.2.2.2.1 →
    (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
    RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
    ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
    uses A C a dual z * (rank z)^2 ≤ limit z * (totalPoly A C a dual).eval L ∧
    steps A C a dual z * (W.length + (dagger W).length) ≤ limit z * P.eval L ∧
    ∀ H : PulseGrid.evolutionReady a (Request.target A a) L,
      played Z A C a dual flip side V z T H hL hj)

theorem concrete {P : Polynomial ℕ} {z : ℕ}
    (h : ready Z A C a dual flip side V P z (gates A a z)) :
    physical Z A C a dual flip side V P z := by
  refine ⟨h.1,?_⟩
  intro hk hl ha hA hd hD hL hR he hj
  obtain ⟨hp,hc,hs⟩ := h.2 hk hl ha hA hd hD hL hR he hj
  exact ⟨hp,hc,fun H => hs H (Device.solved ha hA z H.1)⟩

theorem assembler (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ side : Bool,
        let W := fun z => countWires A C a dual side z (tapeWidth A a z+tapeWidth A a z)
        let U := fun z => circuitList Z A C a dual side V z (trigger (gates A a z))
        Fast W ∧ Generation.Uniform parameters W U ∧
        Generation.Uniform parameters W (fun z => dagger (U z)) ∧
        ∀ z, physical Z A C a dual flip side V P z := by
  obtain ⟨Z,P,V,hZ,hv,hV,hr⟩ := setup A C a dual flip
  refine ⟨Z,P,V,hZ,hv,hV,?_⟩
  intro side
  have hm := Device.size_fast A a
  have hf := DigitalPulse.Edge.Echo.Local.uniform_trigger (Device.printed A a)
  have hs := uniform (F:=fun z => trigger (gates A a z)) side hZ (fadd hm hm) hV hf
  exact ⟨hs.1,hs.2.1,hs.2.2,fun z => concrete (hr side z _ (gates A a z))⟩

theorem builtin (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ side : Bool,
        let W := fun x => countWires A C a dual side (issue x)
          (tapeWidth A a (issue x)+tapeWidth A a (issue x))
        let U := compiled Z A C a dual side V (gates A a)
        Fast W ∧ Generation.Uniform GridPrinter.Request.parameters W U ∧
        Generation.Uniform GridPrinter.Request.parameters W (fun x => dagger (U x)) ∧
        ∀ x : Input, physical Z A C a dual flip side V P (issue x) := by
  obtain ⟨Z,P,V,hZ,hv,hV,hr⟩ := machine A C a dual flip
  refine ⟨Z,P,V,hZ,hv,hV,?_⟩
  intro side
  obtain ⟨hw,hu,hi,hs⟩ := hr side _ (gates A a) (Device.size_fast A a) (Device.printed A a)
  exact ⟨hw,hu,hi,fun x => concrete (hs x)⟩

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Cell
section

/-! A fixed coefficient printer and the explicit tensor sampler determine the complete guarded pulse device, at all register widths. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
namespace Explicit
variable {A c L : ℝ}

def coeff := Classical.choose coefficient_plan
theorem coeff_fast : Fast coeff := coefficient_plan.choose_spec.1

def ctrl (hb : 2 ≤ b) (d : ℕ) := trigger (Deploy.table hb d)
def gateCell (K r q d : ℕ) (hb : 2 ≤ b) := Guard.device K b (inletCount r d) q
  (loader coeff (index r b q d)) (ctrl hb d)

theorem validated (hb : 2 ≤ b) (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) :
    let d := digits A c L
    let e := Deploy.order b d
    let h := (Deploy.room hb d).trans (Nat.le_add_right _ (Deploy.wires hb d))
    let T := logical e h (twin (Deploy.table hb d))
    Solves hb (physical_room e.symm h) T (Real.exp (-(A+c+2)*L)) ∧
      PulseSparsePlace.Controls (ordered e (physical_room e.symm h) T) (ctrl hb d) := by
  intro d e h T
  constructor
  · have he := Deploy.controlled_error hA hc hL
    have hδ := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans (slack_two hL)
    exact fun x => (physical_solves (e:=Deploy.order b d) (h:=Deploy.room hb d)
      (C:=Deploy.table hb d) (Deploy.solved hb d) x).trans hδ
  · unfold T
    rw [inverse_order]
    exact Local.controls _

theorem works (K g : ℕ) (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hK : 0 < K) (hr : 0 < r)
    (hq : 0 < q) (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (c*L)) (hq' : (q:ℝ) ≤ Real.exp (c*L)) :
    let d := digits A c L
    let e := cellOrder K r b d
    let U := gateCell K r q d hb
    (loader coeff (index r b q d)).length ≤ stageLoad r b (2*d) (ticks d) (Arithmetic.work d) ∧
      ∃ h, CellWorks hrb hb (physical_room e.symm h) (logical e h U) g q (Real.exp (-A*L)) := by
  intro d e U
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp : 0 < (A+2+4*c+2)/Real.log 2 := by positivity
  obtain ⟨hd,hrd,hbd,hqd,hm,hδ⟩ := fractional hA hc hL (by linarith) hrb hb hq he hq'
  have hz := coefficient_plan.choose_spec.2.2.2 r q d hr hq hrd hqd
  obtain ⟨hl,hpre⟩ := at_request coeff hr hrb hq hd
  obtain ⟨hs,hf⟩ := validated hb hA hc hL
  exact ⟨hpre,cell g hK hr hq hd hrb hb hbd hm hz hl hs hf (Real.exp_pos _).le hδ⟩

end Explicit
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Group Rack
section

/-! Concrete dimensions of the entire generated sorter and tensor list,
using the actual dense or sparse allocation. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

def localBits (z : ℕ) := Moments.groupBits (limit z) (Fan.Request.exponent z)
def groupBits (z : ℕ) := Fan.Request.exponent z - localBits z
def command (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  base A C a dual z + slots z*Cell.head (rank z) (depth A a z)
def workspace (A a : ℝ) (z : ℕ) := tapeWidth A a z+tapeWidth A a z
def block (A a : ℝ) (side : Bool) (z : ℕ) :=
  Window.span (population side z) (slots z) (limit z) (localBits z) (alphabet z)
    (capacity z) (Request.rounds z) (depth A a z) (workspace A a z)

theorem local_eq (z : ℕ) : rank z = 2^localBits z := rfl
theorem letters (z : ℕ) : alphabet z = 2^(localBits z+1) := by
  rw [alphabet,local_eq,Nat.clog_pow _ _ (by decide)]

theorem room (A a : ℝ) (side : Bool) (z : ℕ) :
    GroupRows.field (population side z) (slots z) (localBits z) (capacity z) ≤
      block A a side z := Window.contains _ _ _ _ _ _ _ (letters z)

theorem local_fast : Fast localBits := by
  have h : Fast (fun z => Nat.clog 2 (rank z)) := Hot.Actual.fast_clog.comp rank_fast
  simpa only [local_eq,Nat.clog_pow _ _ (by decide : 1 < 2)] using h

theorem group_fast : Fast groupBits :=
  RawShuffle.difference exponent_small.binary local_fast

theorem command_fast (A C a : ℝ) (dual : Bool) : Fast (command A C a dual) :=
  fadd (base_fast A C a dual) (fmul slots_fast (Cell.head_fast rank_fast (depth_fast A a)))

theorem workspace_fast (A a : ℝ) : Fast (workspace A a) :=
  fadd (Device.size_fast A a) (Device.size_fast A a)

theorem block_fast (hZ : Fast Z) (A a : ℝ) (side : Bool) : Fast (block A a side) :=
  Cell.width_fast (D:=labels side) (U:=alphabet) (Q:=Request.rounds) (F:=fun z => trigger (gates A a z))
    hZ limit_fast (labels_fast side) alphabet_fast rank_fast capacity_fast (depth_fast A a)
    (workspace_fast A a) rounds_fast rounds_pos (uniform_trigger (Device.printed A a))

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Digital Pulse Edge TM Path Cell Uniform
section

/-! A uniform binary printer for complete and uncomputed guarded cells, including an arbitrary positive multiplicity of groups. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
namespace Explicit
variable {A c L : ℝ}

variable {K' B R D Q G D' U' : ℕ → ℕ}

def widthCell (K r q d : ℕ) (hb : 2 ≤ b) :=
  Guard.room (K+b^2) (Guard.span (inletCount r d) (shape (index r b q d)).total
    (Deploy.wires hb d + Deploy.wires hb d))

def grouped (g K r q d : ℕ) (hb : 2 ≤ b) := Guard.grouped g K b 1
    (Guard.selected (inletCount r d) q (loader coeff (index r b q d)) (ctrl hb d))

theorem print (hb : ∀ t, 2 ≤ B t) (hk : Fast K') (hr : Fast R) (hB : Fast B)
    (hq : Fast Q) (hd : Small D) (hq₁ : ∀ t, 1 ≤ Q t) :
    let m := fun t => widthCell (K' t) (R t) (Q t) (D t) (hb t)
    let U := fun t => gateCell (K' t) (R t) (Q t) (D t) (hb t)
    Fast m ∧ Uniform parameters m U ∧ Uniform parameters m (fun t => dagger (U t)) := by
  obtain ⟨hw,hc,_⟩ := Deploy.uniform hb hB hd
  exact print_cells coeff_fast hk hr hB hq hd.binary hq₁ hw hc

theorem print_groups (hb : ∀ t, 2 ≤ B t) (hg : Fast G) (hg₁ : ∀ t, 1 ≤ G t)
    (hk : Fast K') (hr : Fast R) (hB : Fast B)
    (hq : Fast Q) (hd : Small D) (hq₁ : ∀ t, 1 ≤ Q t) :
    let m := fun t => G t * widthCell (K' t) (R t) (Q t) (D t) (hb t)
    let U := fun t => grouped (G t) (K' t) (R t) (Q t) (D t) (hb t)
    Fast m ∧ Uniform parameters m U ∧ Uniform parameters m (fun t => dagger (U t)) := by
  obtain ⟨hw,hc,_⟩ := Deploy.uniform hb hB hd
  exact ⟨nprod hg (print hb hk hr hB hq hd hq₁).1,
    print_grouped coeff_fast hg hg₁ hk hr hB hq hd.binary hq₁ hw hc⟩

end Explicit
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Group Route
section

/-! One physical gate sequence implementing the stable grouping,
the clocked chronological tensor list, then the inverse grouping. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

def overhead (side : Bool) (z : ℕ) :=
  GroupFlat.room (population side z) (slots z) (groupBits z) (localBits z) ((capacity z)^2)

def extent (A C a : ℝ) (dual side : Bool) (z : ℕ) :=
  command A C a dual z + (overhead side z + slots z * block A a side z)

def core (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    Circuit (command A C a dual z + slots z * block A a side z) :=
  Series.circuitList Z A C a dual side V z (trigger (gates A a z))

def circuit (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) : Circuit (extent A C a dual side z) :=
  Window.execute (population side z) (slots z) (groupBits z) (localBits z)
    (capacity z) (command A C a dual z) (block A a side z) (room A a side z)
    (core Z A C a dual side V z)

theorem program (side : Bool) (hZ : Fast Z)
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V) :
    let W := extent A C a dual side
    let U := circuit Z A C a dual side V
    Fast W ∧ Generation.Uniform parameters W U ∧
      Generation.Uniform parameters W (fun z => dagger (U z)) := by
  have hf := uniform_trigger (Device.printed A a)
  have hs := Series.uniform (F:=fun z => trigger (gates A a z)) side hZ (workspace_fast A a) hv hf
  have hx : Generation.Uniform parameters _ (core Z A C a dual side V) := hs.2.1
  exact Window.compiler (population_fast side) slots_fast group_fast local_fast capacity_fast
    (command_fast A C a dual) (block_fast hZ A a side) (room A a side) hx

theorem transfer {n l : ℕ} {T : Circuit n}
    (h : Trace T (core Z A C a dual side V z) l) :
    Trace T (circuit Z A C a dual side V z) l :=
  Window.trace (groupBits z) (room A a side z) h

theorem cost (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    (circuit Z A C a dual side V z).length =
    2*(GroupFlat.circuit (population side z) (slots z) (groupBits z) (localBits z)
      ((capacity z)^2)).length + (core Z A C a dual side V z).length :=
  Window.count_gates _ (room A a side z) _

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Digital Pulse Edge TM Path Cell Batch
section

/-! A single physical-batch printer includes the local loader, the empty-word flag, guard, uncomputation and all controlled tensor repetitions. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
namespace Explicit
variable {A c L : ℝ}

variable {K' B R D Q G D' U' : ℕ → ℕ}

open OriginalAlphabet.RowMove
open OriginalAlphabet.RowMove.Matrix (rowSize)
theorem full_batch (hb : ∀ t, 2 ≤ B t) (hg : Fast G) (hg₁ : ∀ t, 1 ≤ G t)
    (hk : Fast K') (hr : Fast R) (hB : Fast B) (hq : Fast Q) (hd : Small D)
    (hq₁ : ∀ t, 1 ≤ Q t)
    (hd' : Fast (fun z => Nat.clog 2 (D' z))) (hu' : Fast (fun z => Nat.clog 2 (U' z))) :
    let X := fun t => Deploy.table (hb t) (D t)
    let W := fun t => Deploy.wires (hb t) (D t)
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let P := fun t => loader coeff (i t)
    let F := fun t => trigger (X t)
    let m := fun t => rowSize (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (W t+W t)
    let V := fun t => Matrix.batch coeff (G t) (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (F t)
    let M := fun t => G t * m t
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun t => dagger (V t)) ∧
    ∀ t, Trace (F t) (V t) (G t*Q t) ∧ Trace (dagger (F t)) (dagger (V t)) (G t*Q t) ∧
      Trace (dagger (X t)) (V t) (G t*Q t) ∧ Trace (X t) (dagger (V t)) (G t*Q t) ∧
      Trace (Local.selected (X t)) (V t) (G t*Q t) ∧
      (F t).length ≤ 30*(X t).length ∧
      (V t).length = G t * (2*(Loader.circuit (K' t) (D' t) (U' t) (R t) (B t)
          (2*D t) (ticks (D t))).length +
        2*(SmallUniform.compareDigit (K' t+B t^2) (B t^2+1)).length + 2*(P t).length +
        2*OriginalAlphabet.Empty.front (R t) (2*D t) (ticks (D t))) + (G t*Q t)*(F t).length ∧
      ∀ x : Fin (G t) → Space (m t),
        run (V t) (GridTensorCore.state (OriginalAlphabet.Hot.rows (G t) _) x) =
          GridTensorCore.state (OriginalAlphabet.Hot.rows (G t) _)
            (fun j => run (OriginalAlphabet.RowMove.Matrix.row coeff (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (F t)) (x j)) := by
  obtain ⟨hw,hc,_⟩ := Deploy.uniform hb hB hd
  exact batch_printer coeff_fast hg hg₁ hk hr hB hq hd.binary hq₁ hw hd' hu' hc

end Explicit
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Group Readout
section

/-! Coherent evolution across the two actual routing passes, the actual
generated power circuit, and all the commanded iterations. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

abbrev Point (A C a : ℝ) (dual side : Bool) (z : ℕ) :=
  Window.Shot (command A C a dual z) (groupBits z) (population side z)
    (slots z) (localBits z) (depth A a z)

def signals (x : Point A C a dual side z) : Space (extent A C a dual side z) :=
  x.beginState (block A a side z) (capacity z)

def rows (hk : population side z ≤ limit z) (x : Point A C a dual side z) :=
  x.live (capacity z) (Request.rounds z) (workspace A a z) hk (letters z)

def position (x : Point A C a dual side z) :=
  x.located (limit z) (capacity z) (Request.rounds z) (workspace A a z) (letters z)

def measured (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) : Prop :=
  Window.test (k:=population side z) (J:=limit z) (c:=depth A a z)
    (groupBits z) (capacity z) (Request.rounds z) (workspace A a z)
    (letters z) (core Z A C a dual side V z)

theorem readout (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    measured Z A C a dual side V z :=
  Window.check (k:=population side z) (J:=limit z) (c:=depth A a z)
    (groupBits z) (capacity z) (Request.rounds z) (workspace A a z)
    (letters z) (core Z A C a dual side V z)

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Digital Pulse Edge TM Path Cell Cost
section

/-! Every slot of the allocated group bank has one guarded device. There are exactly g*q recorded invocations of the tensor block and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
namespace Explicit
variable {A c L : ℝ}

theorem cell_cost (K r q d : ℕ) (hb : 2 ≤ b) :
    let X := Deploy.table hb d
    let R := ctrl hb d
    let P := loader coeff (index r b q d)
    let U := gateCell K r q d hb
    PulseSparsePlace.Controls (twin X) R ∧
    16*X.length ≤ R.length ∧ R.length ≤ 30*X.length ∧
    U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*P.length + q*R.length ∧
    Trace R U q ∧ Trace (dagger R) (dagger U) q := by
  intro X R P U
  have ht := Guard.device_calls K b (inletCount r d) q P R
  exact ⟨Local.controls X,(Local.trigger_bound X).1,(Local.trigger_bound X).2,
    Guard.device_length K b (inletCount r d) q P R,ht,Guard.inverted ht⟩

theorem group_generic {H : ℕ} (g K b a q : ℕ) (P : Circuit H) (X : Circuit n) :
    let R := Local.trigger X
    let U := Guard.device K b a q P R
    let V := Guard.grouped g K b 1 (Guard.selected a q P R)
    Trace U V g ∧ Trace (dagger U) (dagger V) g ∧
    Trace R V (g*q) ∧ Trace (dagger R) (dagger V) (g*q) ∧
    Trace (dagger X) V (g*q) ∧ Trace X (dagger V) (g*q) ∧
    Trace (Local.selected X) V (g*q) ∧
    V.length = g*(2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*P.length) + (g*q)*R.length ∧
    ∀ x : Fin g → Space (Guard.room (K+b^2) (Guard.span a H (n+n))),
      run V (GridTensorCore.state (OriginalAlphabet.Hot.rows g _) x) =
        GridTensorCore.state (OriginalAlphabet.Hot.rows g _) (fun i => run U (x i)) := by
  intro R U V
  have ht := Guard.device_calls K b a q P R
  have hsize : U.length = _ := Guard.device_length K b a q P R
  have hu := OriginalAlphabet.RowMove.Guarded.bank_calls (Trace.call (T:=U)) g
  rw [Nat.mul_one] at hu
  have hv : Trace R V (g*q) := OriginalAlphabet.RowMove.Guarded.bank_calls ht g
  have hlit := Scanned.local_marks X
  have tl := Scanned.substitute hlit.1 hv
  have tr := Scanned.substitute hlit.2 hv
  rw [Nat.mul_one] at tl tr
  have trev := Guard.inverted tl
  rw [TMAdjoint.involutive] at trev
  refine ⟨hu,Guard.inverted hu,hv,Guard.inverted hv,tl,trev,tr,?_,fun x => Guard.grouped_run g K b 1 (Guard.selected a q P R) x⟩
  have hl : V.length = g*U.length :=
    Guard.grouped_length g K b 1 (Guard.selected a q P R)
  rw [hl,hsize,Nat.mul_add g _ (q*_ ),Nat.mul_assoc g q]

theorem group_cost (g K r q d : ℕ) (hb : 2 ≤ b) :
    let X := Deploy.table hb d
    let R := ctrl hb d
    let P := loader coeff (index r b q d)
    let U := gateCell K r q d hb
    let V := grouped g K r q d hb
    Trace U V g ∧ Trace (dagger U) (dagger V) g ∧
    Trace R V (g*q) ∧ Trace (dagger R) (dagger V) (g*q) ∧
    Trace (dagger X) V (g*q) ∧ Trace X (dagger V) (g*q) ∧
    Trace (Local.selected X) V (g*q) ∧
    V.length = g*(2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*P.length) + (g*q)*R.length ∧
    ∀ x : Fin g → Space (widthCell K r q d hb),
      run V (GridTensorCore.state (OriginalAlphabet.Hot.rows g _) x) =
        GridTensorCore.state (OriginalAlphabet.Hot.rows g _) (fun i => run U (x i)) :=
  group_generic g K b (inletCount r d) q (loader coeff (index r b q d)) (Deploy.table hb d)

end Explicit
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Group Built
section

/-! Complete two-way printer for the clocked list between the two
stable placement passes. No tensor, matrix generator, or routing
oracle is an input parameter of this theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

open DigitalPulse.Edge.Echo.Local (selected)
open DigitalPulse.Edge.Guard (inverted)

def evidence (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (P : Polynomial ℕ) (z : ℕ) : Prop :=
  let T := gates A a z
  let U := circuit Z A C a dual side V z
  let n := Series.uses A C a dual z
  Series.physical Z A C a dual flip side V P z ∧ measured Z A C a dual side V z ∧
    Trace (trigger T) U n ∧ Trace (dagger (trigger T)) (dagger U) n ∧
    Trace (dagger T) U n ∧ Trace T (dagger U) n ∧ Trace (selected T) U n

theorem linked {P : Polynomial ℕ} (h : Series.physical Z A C a dual flip side V P z) :
    evidence Z A C a dual flip side V P z := by
  obtain ⟨hf,_,ht,_,hs,_⟩ := h.1
  have he := transfer (Z:=Z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (side:=side) (V:=V) (z:=z) hf
  have hr := transfer (Z:=Z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (side:=side) (V:=V) (z:=z) ht
  have hp := inverted hr
  rw [TMAdjoint.involutive] at hp
  exact ⟨h,readout _ _ _ _ _ _ _ _,he,inverted he,hr,hp,
    transfer (Z:=Z) (A:=A) (C:=C) (a:=a) (dual:=dual) (side:=side) (V:=V) (z:=z) hs⟩

theorem built (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ side : Bool,
        let W := fun x => extent A C a dual side (Series.issue x)
        let U := fun x => circuit Z A C a dual side V (Series.issue x)
        Fast W ∧ Generation.Uniform GridPrinter.Request.parameters W U ∧
        Generation.Uniform GridPrinter.Request.parameters W (fun x => dagger (U x)) ∧
        ∀ x : Input, evidence Z A C a dual flip side V P (Series.issue x) := by
  obtain ⟨Z,P,V,hZ,hv,hV,hr⟩ := Series.assembler A C a dual flip
  refine ⟨Z,P,V,hZ,hv,hV,?_⟩
  intro side
  obtain ⟨hw,hu,hi⟩ := program side hZ hV
  exact ⟨hw.comp Series.issue_fast,Series.specialize hu,Series.specialize hi,
    fun x => linked ((hr side).2.2.2 (Series.issue x))⟩

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Digital Pulse Edge TM Path Cell Algorithm
section

/-! Algorithm 7.2 for the fully specified physical tensor circuit. Both orientations include the complete, marked g by q calls and reference-system error. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Scanned
open Guard (Trace Certified both_sides)
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

variable {j₀ : ℕ} {R₀ : Circuit j₀}
open Arithmetic (work digits stageLoad)
open Guard (device device_cost device_length)
variable {H d : ℕ}
universe u
open Binary.Order (ordered tensor cellOrder logical physical_room inletCount algorithm_cells)
open Binary.Requests (shape loader index)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

open Echo.Explicit (gateCell ctrl coeff)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors

theorem printed_algorithm_7_2 (σ : ℝ) {A c : ℝ} (hA : 0 < A) (hc : 2 ≤ c) :
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      0 < K → k ≤ K → l ≤ K → ∀ hb : 2 ≤ b, 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge Deploy.coefficient 1 6 1 b σ (A+1) c L
      let X := Deploy.table hb d
      let R := ctrl hb d
      (X.length:ℝ) + Deploy.wires hb d ≤ P ∧
      Guard.Solves hb (physical_room (Deploy.order b d).symm (Deploy.room hb d))
        (Deploy.call hb d) (Real.exp (-(A+1+c+2)*L)) ∧
      PulseSparsePlace.Controls (Echo.twin X) R ∧ R.length ≤ 30*X.length ∧
      let pre := loader coeff (index r b q d)
      let U := gateCell K r q d hb
      pre.length ≤ stageLoad r b (2*d) (ticks d) (work d) ∧
      U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*pre.length + q*R.length ∧
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        Trace U C g ∧ Trace (dagger U) (dagger C) g ∧
        Trace R C (g*q) ∧ Trace (dagger R) (dagger C) (g*q) ∧
        Trace (dagger X) C (g*q) ∧ Trace X (dagger C) (g*q) ∧
        Trace (Echo.Local.selected X) C (g*q) ∧
        (∃ m ≤ Edge.overhead K k l p w b q d y, C.length = m + (g*q)*R.length) ∧
        C.length ≤ Edge.overhead K k l p w b q d y + (30*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → W k l g r), Summable (fun i => ‖v i‖^2) →
          (∀ i, Promise k l hrb op q j t (v i)) →
          let x := fun i => f (v i)
          let z := fun i => f ((op.groupH k l).U t (v i))
          let η := √(∑' i, ‖v i‖^2) * (g*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by

  intro K k l g r p w b q L hg hrb hr hK hk hl hb hq hL hL' he hq' dual y t ht op d j f P X R
  have hr' : 0 < r := by rw [hr]; positivity
  obtain ⟨hpre,hpad,hcell⟩ := Echo.Explicit.works K g hrb hb hK hr' hq hA hc hL hL' he hq'
  obtain ⟨hctrl,_,hR,hsize,ht₀,_⟩ := Echo.Explicit.cell_cost K r q d hb
  have hT := Deploy.table_bound σ hb hA hc hL hL' he
  have hprice := Deploy.priced σ hb hA hc hL hL' he
  have hsol (x : TensorCall.Input (b^2) b (j+3) j) := (Deploy.solved hb d x).trans (Deploy.controlled_error hA hc hL)
  let pre := loader coeff (index r b q d)
  let U := gateCell K r q d hb
  let E₀ := cellOrder K r b d
  let logicalU := logical E₀ hpad U
  have hu := physical_room E₀.symm hpad
  have hmark : Trace U logicalU 1 := Trace.permute _ (Trace.call (T:=U))
  obtain ⟨M,e,C,hV,tu,hv⟩ :=
    physical_marks hg hr hk hl hrb hb hu logicalU hcell hmark dual y ht (Real.exp_pos _).le
  rw [Nat.mul_one] at tu
  have tv : Trace R C (g*q) := substitute ht₀ tu
  have hcost : C.length ≤ Edge.overhead K k l p w b q d y + g*q*R.length := by
    have ht' : logicalU.length = U.length := Binary.Order.ordered_length E₀.symm hpad U
    rw [ht'] at hV
    rw [hg]
    exact hV.trans (aux_charge K k l p w b q d y (P:=pre) (T:=R) (a:=inletCount r d) (by rw [← hr]; exact hpre))
  have hlit := local_marks X
  have tl := substitute hlit.1 tv
  have tr := substitute hlit.2 tv
  rw [Nat.mul_one] at tl tr
  have trev := Guard.inverted tl
  rw [TMAdjoint.involutive] at trev
  refine ⟨hprice,hsol,hctrl,hR,hpre,hsize,M,e,C,tu,Guard.inverted tu,
    tv,Guard.inverted tv,tl,trev,tr,Guard.unmarked tv hcost,
    hcost.trans (Nat.add_le_add_left (local_multiplied hT hR g q) _),dagger_cost C,?_⟩
  intro I v hsum ha x z η ef er
  have hf (i : I) : ‖defect C e (x i) (z i)‖ ≤ ‖v i‖ * (g*Real.exp (-A*L)) := by
    have hs := hv (v i)
    rw [frac,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hs
    exact hs.trans_eq (total_good (k:=k) (l:=l) hrb op q j t _ (v i)
      ((promise_iff (k:=k) (l:=l) hrb op q j t (v i)).mp (ha i)))
  have hi (i : I) : ‖defect (dagger C) e (z i) (x i)‖ ≤ ‖v i‖ * (g*Real.exp (-A*L)) :=
    (reverse_defect e C (x i) (z i)).trans_le (hf i)
  exact ⟨compare_reference (v:=fun i => ‖v i‖) (D:=fun i => ‖defect C e (x i) (z i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hf i⟩),
    compare_reference (v:=fun i => ‖v i‖) (D:=fun i => ‖defect (dagger C) e (z i) (x i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hi i⟩)⟩

end FourierSchur.DigitalPulse.Edge.Scanned

end
end

-- Original Alphabet Source Bits
section

/-! Locality of the key, local index and set bit on the actual coordinate
map used by the retained alphabet register. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

theorem high (v : Symbol (2^p) (2^w)) :
    v.val.testBit (p+w) = (body v).val.testBit w := by
  let a := (HaarExpand.alphabet (2^p) (2^w)).symm v
  have hx : v.val = (a.2.2.val + 2^w*a.2.1.val) + (2^p*2^w)*a.1.val :=
    congrArg Fin.val ((HaarExpand.alphabet (2^p) (2^w)).apply_symm_apply v).symm
  have hu : (body v).val = a.2.2.val + 2^w*a.1.val := rfl
  have hr : a.2.2.val+2^w*a.2.1.val < 2^p*2^w := (finProdFinEquiv a.2).isLt
  have hv : v.val / 2^(p+w) = a.1.val := by
    rw [hx,pow_add,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hr,Nat.zero_add]
  have hy : (body v).val / 2^w = a.1.val := by
    rw [hu,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt a.2.2.isLt,Nat.zero_add]
  rw [← Nat.zero_add (p+w),← Nat.testBit_div_two_pow,hv]
  conv_rhs => arg 2; rw [← Nat.zero_add w]
  rw [← Nat.testBit_div_two_pow,hy]

theorem low (v : Symbol (2^p) (2^w)) (hi : i < w) :
    v.val.testBit i = (body v).val.testBit i := by
  let a := (HaarExpand.alphabet (2^p) (2^w)).symm v
  have he : v.val % 2^w = a.2.2.val := by
    change _ = (v.val % (2^p*2^w)) % 2^w
    exact (Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)).symm
  have hr : (body v).val % 2^w = a.2.2.val := by
    change (a.2.2.val+2^w*a.1.val)%2^w = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.2.2.isLt]
  have h := congrArg (fun z : ℕ => z.testBit i) (he.trans hr.symm)
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using h

theorem middle (v : Symbol (2^p) (2^w)) (hi : i < p) :
    v.val.testBit (w+i) = (outer v).val.testBit i := by
  change _ = ((v.val % (2^p*2^w)) / 2^w).testBit i
  generalize v.val = z
  rw [Nat.testBit_div_two_pow,← pow_add,Nat.testBit_mod_two_pow,
    decide_eq_true (show i+w < p+w by omega),Bool.true_and,Nat.add_comm]

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Path Raw Binary
section

/-! Both exterior parameters are ordinary binary integers. The machine itself writes the internal accuracy string, charged to gates already present in the emitted circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Binary.Order (letters letters_width letterOrder direct outSize tensorState)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open SmallCycleControl (tagged)
open BitCircuit (Encoding)
open OriginalAlphabet.Hot (rows)
open PulseRoutePlace (transport_ket)

open SmallAmplifyTM (copies copies_succ copies_length)

namespace Deploy
open Binary.Order (logical physical_room interpreted tensorOrder)
open Arithmetic (work)
variable {A c L : ℝ}

variable {B D : ℕ → ℕ}

open OriginalAlphabet.ClockLift.Device (remap rename equal_cost)
open EffectiveLibraryTime (Writes charge query)
open EffectiveLibraryInteger (tuple)

theorem write_dimension {u : ℕ → ℕ} (hu : Fast u) :
    Fast (fun t : ℕ × Ix => key (u t.1) t.2.val) :=
  OriginalAlphabet.Hot.Actual.pair_nat
    (OriginalAlphabet.RawShuffle.difference (hu.comp (fast_id (α:=ℕ × Ix)).fst) (fast_const 2))
    (A2TMSqrt.power (Small.of_fast (fast_id (α:=ℕ × Ix)).snd))

theorem identifies (h : 2 ≤ b) (d : ℕ) :
    size (key b d) = wires h d ∧ HEq (program (key b d)) (table h d) := by
  obtain ⟨hb,hd⟩ := names h d
  have he {a u : ℕ} (ha : 2 ≤ a) (ea : a = b) (eu : u = d) :
      wires ha u = wires h d ∧ HEq (table ha u) (table h d) := by
    subst a u
    exact ⟨rfl,HEq.rfl⟩
  exact he (positive _) hb hd

theorem raw_uniform (hb : ∀ q, 2 ≤ B q) (hB : Fast B) (hD : Fast D) :
    Fast (fun q => wires (hb q) (D q)) ∧
    Uniform parameters (fun q => wires (hb q) (D q)) (fun q => table (hb q) (D q)) ∧
    Uniform parameters (fun q => wires (hb q) (D q)) (fun q => dagger (table (hb q) (D q))) := by
  let f := fun z => key (B z) (D z)
  let U := fun z => program (f z)
  have hv := fun z => identifies (hb z) (D z)
  have he (z : ℕ) : D z ≤ (U z).length :=
    (table_length (hb z) (D z)).trans (equal_cost (hv z).1 (hv z).2).ge
  have hk := SmallUniform.binary_k U
  have hu := SmallUniform.unary_budget U hD he
  have hs := (write_dimension hB).apply (u:=fun t : ℕ × ℕ => (t.1,Ix.mk (D t.1))) (tuple hk hu)
  have hp : Uniform parameters (fun q => wires (hb q) (D q)) (fun q => table (hb q) (D q)) :=
    rename (fun z => (hv z).1) (fun z => (hv z).2) (remap printer.2.1 f hs)
  exact ⟨wires_fast hb hB hD,hp,TMAdjoint.uniform_dagger hp⟩

end Deploy

end Factors

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Source Index
section

/-! Forward and reverse physical wire indices. A real group key gains
one zero bit to distinguish it from an inactive request. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)

def raw (k p w : ℕ) := k*(p+w+1)
def used (k m p w : ℕ) := header k m p + letters k w

theorem totals (k m p w : ℕ) :
    used k m p w = raw k p w + k + m*(p+1) := by
  unfold used raw header letters
  ring

def row (p w a i : ℕ) := (p+w+1)*a+i

theorem decode {i : ℕ} (a : ℕ) (h : i < n) :
    (n*a+i)/n = a ∧ (n*a+i)%n = i := by
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  trivial

theorem before {a : ℕ} (ha : a < k) (h : i < n) : n*a+i < k*n :=
  GroupFlat.offset ⟨a,ha⟩ h

theorem extract (h : i < k*n) : ∃ a < k, ∃ u < n, i = n*a+u := by
  have hn : 0 < n := GroupFlat.positive h
  exact ⟨i/n,(Nat.div_lt_iff_lt_mul hn).mpr h,i%n,Nat.mod_lt _ hn,(Nat.div_add_mod i n).symm⟩

def keyAt (k p w i : ℕ) :=
  let a := i/(p+1)
  let j := i%(p+1)
  if j < p then row p w a (w+j) else raw k p w+a

def localAt (p w i : ℕ) :=
  let a := i/(w+1)
  let j := i%(w+1)
  row p w a (if j < w then j else p+w)

def address (k m p w i : ℕ) :=
  if i < k*(p+1) then keyAt k p w i
  else if i < header k m p then i+letters k w
  else if i < used k m p w then localAt p w (i-header k m p)
  else i

def restore (k m p w i : ℕ) :=
  let a := i/(p+w+1)
  let j := i%(p+w+1)
  if i < raw k p w then
    if j < w then header k m p + ((w+1)*a+j)
    else if j < w+p then (p+1)*a+(j-w)
    else header k m p + ((w+1)*a+w)
  else if i < raw k p w+k then (p+1)*(i-raw k p w)+p
  else if i < used k m p w then i-letters k w
  else i

theorem keys (m w : ℕ) (ha : i < k) {j : ℕ} (hj : j < p+1) :
    address k m p w ((p+1)*i+j) =
    if j < p then row p w i (w+j) else raw k p w+i := by
  rw [address,if_pos (before ha hj),keyAt]
  simp only [(decode i hj).1,(decode i hj).2]

theorem localBits (m p : ℕ) (ha : i < k) {j : ℕ} (hj : j < w+1) :
    address k m p w (header k m p+((w+1)*i+j)) =
      row p w i (if j < w then j else p+w) := by
  have he : k*(p+1) ≤ header k m p := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hb := before ha hj
  rw [address,if_neg (by omega),if_neg (by omega),if_pos (show _ < used k m p w from Nat.add_lt_add_left hb _),
    Nat.add_sub_cancel_left,localAt]
  simp only [(decode i hj).1,(decode i hj).2]

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Path Raw Request
section

/-! The ordinary binary request for one physical batch and its inverse. No auxiliary string occurs in the key. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
namespace Explicit
variable {A c L : ℝ}

namespace Request

def name (g K s u r b q d : ℕ) :=
  Nat.pair (Nat.pair (Nat.pair (g-1) K) (Nat.pair s u)) (index r b q d)
def groups (t : ℕ) := t.unpair.1.unpair.1.unpair.1+1
def bound (t : ℕ) := t.unpair.1.unpair.1.unpair.2
def boundS (t : ℕ) := t.unpair.1.unpair.2.unpair.1
def boundU (t : ℕ) := t.unpair.1.unpair.2.unpair.2
def rank (t : ℕ) := Binary.Requests.rank t.unpair.2
def dim (t : ℕ) := Binary.Requests.dim t.unpair.2
def repeats (t : ℕ) := Binary.Requests.power t.unpair.2
def depth (t : ℕ) := Binary.Requests.precision t.unpair.2

theorem positive (t : ℕ) : 2 ≤ dim t := by
  unfold dim Binary.Requests.dim Binary.Requests.rank
  omega

theorem parse (hg : 0 < g) (K s u : ℕ) (hr : 0 < r) (hb : 2*r ≤ b)
    (hq : 0 < q) (hd : 0 < d) :
    let t := name g K s u r b q d
    groups t = g ∧ bound t = K ∧ boundS t = s ∧ boundU t = u ∧ rank t = r ∧
      dim t = b ∧ repeats t = q ∧ depth t = d := by
  obtain ⟨hr,hb,hq,hd,_,_⟩ := Binary.Requests.parse hr hb hq hd
  simp only [name,groups,bound,boundS,boundU,rank,dim,repeats,depth,
    Nat.unpair_pair,Nat.sub_add_cancel hg,hr,hb,hq,hd,and_self]

theorem fast : Fast groups ∧ Fast bound ∧ Fast boundS ∧ Fast boundU ∧ Fast rank ∧
    Fast dim ∧ Fast repeats ∧ Fast depth := by
  have h := TMPair.unpair
  have ha := TMPair.unpair.comp h.fst
  have hG := TMPair.unpair.comp ha.fst
  have hS := TMPair.unpair.comp ha.snd
  have hi := TMPair.unpair.comp h.snd
  have hb := TMPair.unpair.comp hi.fst
  have hp := TMPair.unpair.comp hb.fst
  have hr : Fast rank := nplus hp.fst (fast_const 1)
  exact ⟨nplus hG.fst (fast_const 1),hG.snd,hS.fst,hS.snd,hr,
    nplus (nprod (fast_const 2) hr) hi.snd,nplus hp.snd (fast_const 1),hb.snd⟩

end Request
end Explicit
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Source Inverse
section

/-! Verification of the generated permutation including empty blocks,
zero-bit keys, singleton alphabets and all trailing ancillas. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

theorem recover_row (m : ℕ) (ha : a < k) (hj : j < p+w+1) :
    restore k m p w (row p w a j) =
      if j < w then header k m p+((w+1)*a+j)
      else if j < w+p then (p+1)*a+(j-w)
      else header k m p+((w+1)*a+w) := by
  have h : row p w a j < raw k p w := before ha hj
  rw [restore]
  simp only [row,(decode a hj).1,(decode a hj).2]
  rw [if_pos (show (p+w+1)*a+j < raw k p w from h)]

theorem upper (k m p w : ℕ) : raw k p w + k ≤ used k m p w := by
  rw [totals]
  exact Nat.le_add_right _ _

theorem raw_lt (k m p w : ℕ) : raw k p w ≤ used k m p w :=
  (Nat.le_add_right _ _).trans (upper k m p w)

theorem backward (hi : i < used k m p w) :
    address k m p w i < used k m p w ∧ restore k m p w (address k m p w i) = i := by
  have hu := upper k m p w
  by_cases he : i < k*(p+1)
  · obtain ⟨a,ha,j,hj,rfl⟩ := extract he
    rw [keys _ _ ha hj]
    split
    next hj' =>
      have hl : w+j < p+w+1 := by omega
      refine ⟨(before ha hl).trans_le (raw_lt _ _ _ _),?_⟩
      rw [recover_row _ ha hl,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
    next hj' =>
      refine ⟨(Nat.add_lt_add_left ha _).trans_le hu,?_⟩
      have ee : j = p := by omega
      subst j
      simp only [restore,if_neg (show ¬ raw k p w+a < raw k p w by omega),
        if_pos (Nat.add_lt_add_left ha (raw k p w)),Nat.add_sub_cancel_left]
  by_cases hh : i < header k m p
  · have ht : i+letters k w < used k m p w := Nat.add_lt_add_right hh _
    have hl : raw k p w + k ≤ i+letters k w := by
      rw [show raw k p w + k = k*(p+1)+letters k w by unfold raw letters; ring]
      omega
    rw [address,if_neg he,if_pos hh]
    exact ⟨ht,by simp only [restore,if_neg (show ¬i+letters k w < raw k p w by omega),
      if_neg (Nat.not_lt_of_ge hl),if_pos ht,Nat.add_sub_cancel]⟩
  have hl : i-header k m p < k*(w+1) := by unfold used letters at hi; omega
  obtain ⟨a,ha,j,hj,hj'⟩ := extract hl
  rw [show i = header k m p+((w+1)*a+j) by omega,localBits _ _ ha hj]
  split
  next h =>
    have hu' : j < p+w+1 := by omega
    exact ⟨(before ha hu').trans_le (raw_lt _ _ _ _),by rw [recover_row _ ha hu',if_pos h]⟩
  next h =>
    have eq : j = w := by omega
    subst j
    have hu' : p+w < p+w+1 := Nat.lt_succ_self _
    refine ⟨(before ha hu').trans_le (raw_lt _ _ _ _),?_⟩
    rw [recover_row _ ha hu',if_neg (by omega),if_neg (by omega)]

theorem idle (hi : used k m p w ≤ i) :
    address k m p w i = i ∧ restore k m p w i = i := by
  have hu := upper k m p w
  have hh : header k m p ≤ i := (Nat.le_add_right _ _).trans hi
  have he : k*(p+1) ≤ header k m p := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  exact ⟨by rw [address,if_neg (by omega),if_neg (by omega),if_neg (by omega)],
    by simp only [restore,if_neg (show ¬i < raw k p w by omega),
      if_neg (show ¬i < raw k p w+k by omega),if_neg (Nat.not_lt_of_ge hi)]⟩

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Path Raw Batch
section

/-! The binary physical-batch printer includes the local loader, the empty-word flag, guard, uncomputation and all controlled tensor repetitions. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
namespace Explicit
variable {A c L : ℝ}

variable {K' B R D Q G D' U' : ℕ → ℕ}

open OriginalAlphabet.RowMove
open OriginalAlphabet.RowMove.Matrix (rowSize)
theorem full_batch_binary (hb : ∀ t, 2 ≤ B t) (hg : Fast G) (hg₁ : ∀ t, 1 ≤ G t)
    (hk : Fast K') (hr : Fast R) (hB : Fast B) (hq : Fast Q) (hd : Fast D)
    (hq₁ : ∀ t, 1 ≤ Q t)
    (hd' : Fast (fun z => Nat.clog 2 (D' z))) (hu' : Fast (fun z => Nat.clog 2 (U' z))) :
    let X := fun t => Deploy.table (hb t) (D t)
    let W := fun t => Deploy.wires (hb t) (D t)
    let i := fun t => index (R t) (B t) (Q t) (D t)
    let P := fun t => loader coeff (i t)
    let F := fun t => trigger (X t)
    let m := fun t => rowSize (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (W t+W t)
    let V := fun t => Matrix.batch coeff (G t) (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (F t)
    let M := fun t => G t * m t
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun t => dagger (V t)) ∧
    ∀ t, Trace (F t) (V t) (G t*Q t) ∧ Trace (dagger (F t)) (dagger (V t)) (G t*Q t) ∧
      Trace (dagger (X t)) (V t) (G t*Q t) ∧ Trace (X t) (dagger (V t)) (G t*Q t) ∧
      Trace (Local.selected (X t)) (V t) (G t*Q t) ∧
      (F t).length ≤ 30*(X t).length ∧
      (V t).length = G t * (2*(Loader.circuit (K' t) (D' t) (U' t) (R t) (B t)
          (2*D t) (ticks (D t))).length +
        2*(SmallUniform.compareDigit (K' t+B t^2) (B t^2+1)).length + 2*(P t).length +
        2*OriginalAlphabet.Empty.front (R t) (2*D t) (ticks (D t))) + (G t*Q t)*(F t).length ∧
      ∀ x : Fin (G t) → Space (m t),
        run (V t) (GridTensorCore.state (OriginalAlphabet.Hot.rows (G t) _) x) =
          GridTensorCore.state (OriginalAlphabet.Hot.rows (G t) _)
            (fun j => run (OriginalAlphabet.RowMove.Matrix.row coeff (K' t) (D' t) (U' t) (R t) (B t) (Q t) (D t) (F t)) (x j)) := by
  obtain ⟨hw,hc,_⟩ := Deploy.raw_uniform hb hB hd
  exact batch_printer coeff_fast hg hg₁ hk hr hB hq hd hq₁ hw hd' hu' hc

end Explicit
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Source Printer
section

/-! The address computation is a fixed program on binary indices,
regardless of the number of groups and symbols. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

def image (h : used k m p w ≤ n) (i : Fin n) : Fin n :=
  ⟨address k m p w i.val,by
    by_cases hi : i.val < used k m p w
    · exact (backward hi).1.trans_le h
    rw [(idle (Nat.le_of_not_gt hi)).1]
    exact i.isLt⟩

theorem restored (h : used k m p w ≤ n) (i : Fin n) :
    restore k m p w (image h i).val = i.val := by
  by_cases hi : i.val < used k m p w
  · exact (backward hi).2
  obtain ⟨hx,hy⟩ := idle (Nat.le_of_not_gt hi)
  change restore k m p w (address k m p w i.val) = _
  rw [hx,hy]

def wires (h : used k m p w ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (image h) (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨by intro i j he; apply Fin.ext; rw [← restored h i,he,restored],rfl⟩)

section
variable {α : Type} [Data α] {K P M W I : α → ℕ}

theorem addr_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hi : Fast I) :
    Fast (fun z => address (K z) (M z) (P z) (W z) (I z)) := by
  have h₁ := fadd hp (fast_const 1)
  have h₂ := fadd hw (fast_const 1)
  have hv := fadd (fadd hp hw) (fast_const 1)
  have he := fmul (fadd hk hm) h₁
  have hl := fmul hk h₂
  have ha := fdiv hi h₁
  have hj := fmod hi h₁
  have hx := RawShuffle.difference hi he
  have hy := fmod hx h₂
  exact A2TM.choose (nat_lt.comp (hi.pair (fmul hk h₁)))
    (A2TM.choose (nat_lt.comp (hj.pair hp))
      (fadd (fmul hv ha) (fadd hw hj)) (fadd (fmul hk hv) ha))
    (A2TM.choose (nat_lt.comp (hi.pair he)) (fadd hi hl)
      (A2TM.choose (nat_lt.comp (hi.pair (fadd he hl)))
        (fadd (fmul hv (fdiv hx h₂)) (A2TM.choose (nat_lt.comp (hy.pair hw)) hy (fadd hp hw))) hi))

end

theorem generated (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hn : Fast N)
    (h : ∀ z, used (K z) (M z) (P z) (W z) ≤ N z)
    {C : ∀ z, Circuit (N z)} (hc : Generation.Uniform parameters _ C) :
    Generation.Uniform parameters _ (fun z => relabel (wires (h z)) (C z)) := by
  have hi := fast_id (α:=ℕ × ℕ)
  exact ClockLift.Stripe.uniform (fun z => wires (h z))
    (fun z => address (K z) (M z) (P z) (W z))
    (addr_fast (hk.comp hi.fst) (hm.comp hi.fst) (hp.comp hi.fst) (hw.comp hi.fst) hi.snd)
    (fun _ _ => rfl) hn hc

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Path Raw Printer
section

/-! A single physical batch printer and inverse from ordinary binary requests. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
namespace Explicit
variable {A c L : ℝ}

namespace Request
open OriginalAlphabet.RowMove.Matrix (rowSize)
open OriginalAlphabet.Hot.Actual (fast_clog)
def core (t : ℕ) := Deploy.table (positive t) (depth t)
def flag (t : ℕ) := trigger (core t)
def row (t : ℕ) :=
  let W := Deploy.wires (positive t) (depth t)
  rowSize (bound t) (boundS t) (boundU t) (rank t) (dim t) (repeats t) (depth t) (W+W)
def widthAt (t : ℕ) := groups t * row t
def program (t : ℕ) : Circuit (widthAt t) :=
  OriginalAlphabet.RowMove.Matrix.batch coeff (groups t) (bound t) (boundS t) (boundU t)
    (rank t) (dim t) (repeats t) (depth t) (flag t)

theorem printed :
    Fast widthAt ∧ Uniform parameters widthAt program ∧
    Uniform parameters widthAt (fun t => dagger (program t)) ∧
    ∀ t, Trace (flag t) (program t) (groups t*repeats t) ∧
      Trace (dagger (flag t)) (dagger (program t)) (groups t*repeats t) ∧
      Trace (dagger (core t)) (program t) (groups t*repeats t) ∧
      Trace (core t) (dagger (program t)) (groups t*repeats t) ∧
      Trace (Local.selected (core t)) (program t) (groups t*repeats t) := by
  obtain ⟨hg,hk,hs,hu,hr,hB,hq,hd⟩ := fast
  obtain ⟨hw,hp,hi,h⟩ := full_batch_binary (D':=boundS) (U':=boundU)
    positive hg (fun _ => Nat.succ_pos _) hk hr hB hq hd
    (fun _ => Nat.succ_pos _) (fast_clog.comp hs) (fast_clog.comp hu)
  refine ⟨hw,hp,hi,fun t => ?_⟩
  obtain ⟨tf,tr,tx,ty,tz,_⟩ := h t
  exact ⟨tf,tr,tx,ty,tz⟩

end Request
end Explicit
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Source Data
section

/-! The contiguous word occupies the low addresses and the requests
are supplied in another contiguous register after k blank bits. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

theorem eq_size (p w : ℕ) : 2*(2^p*2^w) = 2^(p+w+1) := by rw [pow_succ',pow_add]

def symbol (x : Source p w k) (j : Fin k) : Word (p+w+1) := Fin.cast (eq_size p w) (x j)

def tape (q : Requests p m) (x : Source p w k) (i : ℕ) :=
  if i < raw k p w then words (symbol x) i
  else if i < raw k p w+k then false else words (codeQ q) (i-(raw k p w+k))

theorem raw_at (q : Requests p m) (x : Source p w k) (a : Fin k) (hj : j < p+w+1) :
    tape q x (row p w a.val j) = (x a).val.testBit j := by
  rw [tape,if_pos (show row p w a.val j < raw k p w from before a.isLt hj),row,value _ a hj]
  rfl

theorem key_at (q : Requests p m) (x : Source p w k) (a : Fin k) (hj : j < p+1) :
    tape q x (address k m p w ((p+1)*a.val+j)) =
      (key (mask x a)).val.testBit j := by
  rw [keys _ _ a.isLt hj]
  split
  · rename_i h
    rw [raw_at _ _ a (by omega)]
    exact middle (x a) h
  rename_i h
  have ht : ¬raw k p w + a.val < raw k p w := Nat.not_lt_of_ge (Nat.le_add_right _ _)
  rw [tape,if_neg ht,if_pos (Nat.add_lt_add_left a.isLt _)]
  exact (RowMove.Field.high (mask x a).isLt (Nat.le_of_not_gt h)).symm

theorem body_at (q : Requests p m) (x : Source p w k) (a : Fin k) (hj : j < w+1) :
    tape q x (address k m p w (header k m p+((w+1)*a.val+j))) =
      (body (x a)).val.testBit j := by
  rw [localBits _ _ a.isLt hj]
  split
  · rename_i h
    rw [raw_at _ _ a (by omega)]
    exact low (x a) h
  rename_i h
  have e : j = w := by omega
  subst j
  rw [raw_at _ _ a (by omega)]
  exact high (x a)

theorem query_at (q : Requests p m) (x : Source p w k) (a : Fin m) (hj : j < p+1) :
    tape q x (address k m p w ((p+1)*(k+a.val)+j)) =
      (codeQ q a).val.testBit j := by
  have he : (p+1)*(k+a.val)+j = k*(p+1)+((p+1)*a.val+j) := by ring
  have hl : (p+1)*(k+a.val)+j < header k m p := before (Nat.add_lt_add_left a.isLt _) hj
  have hr : (p+1)*(k+a.val)+j+letters k w = raw k p w+k+((p+1)*a.val+j) := by
    unfold raw letters
    ring
  rw [address,if_neg (by omega),if_pos hl,hr,tape,if_neg (by omega),
    if_neg (by omega),Nat.add_sub_cancel_left,value _ a hj]

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Path Raw Actual
section

/-! The single binary printer returns the exact batch on the prescribed dimensions, including the inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
namespace Explicit
variable {A c L : ℝ}

namespace Request
open OriginalAlphabet.RowMove.Matrix (batch rowSize)

def size (g K s u r q d : ℕ) (hb : 2 ≤ b) :=
  g * rowSize K s u r b q d (Deploy.wires hb d + Deploy.wires hb d)
def gates (g K s u r q d : ℕ) (hb : 2 ≤ b) : Circuit (size g K s u r q d hb) :=
  batch coeff g K s u r b q d (ctrl hb d)

theorem identifies (hg : 0 < g) (K s u : ℕ) (hr : 0 < r) (hrb : 2*r ≤ b)
    (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d) :
    let t := name g K s u r b q d
    widthAt t = size g K s u r q d hb ∧
    HEq (program t) (gates g K s u r q d hb) ∧
    HEq (dagger (program t)) (dagger (gates g K s u r q d hb)) := by
  intro t
  obtain ⟨eg,ek,es,eu,er,eb,eq,ed⟩ := parse hg K s u hr hrb hq hd
  have same {G J S U R B Q D : ℕ} (h : 2 ≤ B) (e₁ : G = g) (e₂ : J = K) (e₃ : S = s)
      (e₄ : U = u) (e₅ : R = r) (e₆ : B = b) (e₇ : Q = q) (e₈ : D = d) :
      size G J S U R Q D h = size g K s u r q d hb ∧
      HEq (gates G J S U R Q D h) (gates g K s u r q d hb) ∧
      HEq (dagger (gates G J S U R Q D h)) (dagger (gates g K s u r q d hb)) := by
    subst G J S U R B Q D
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  exact same (positive t) eg ek es eu er eb eq ed

end Request
end Explicit
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Source Read
section

/-! Input of the stable grouping from the ordinary contiguous register. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open GroupFlat (cell front half)

theorem at_header (q : Requests p m) (x : Source p w k) (h : i < header k m p) :
    tape q x (address k m p w i) = GroupFlat.control q x i := by
  obtain ⟨a,ha,j,hj,rfl⟩ := extract h
  rw [GroupFlat.control,value _ ⟨a,ha⟩ hj]
  by_cases ht : a < k
  · let u : Fin k := ⟨a,ht⟩
    change _ = (PulseRoute.tape q x (Fin.castAdd m u)).val.testBit j
    rw [PulseRoute.tape_left]
    exact key_at q x u hj
  let u : Fin m := ⟨a-k,by omega⟩
  have he : (⟨a,ha⟩ : Fin (k+m)) = Fin.natAdd k u := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt ht)).symm
  rw [he,PulseRoute.tape_right]
  have hu : a = k+u.val := congrArg Fin.val he
  rw [hu]
  exact query_at q x u hj

theorem absent (q : Requests p m) (x : Source p w k) (hi : used k m p w ≤ i) :
    tape q x i = false := by
  rw [totals] at hi
  rw [tape,if_neg (by omega),if_neg (by omega),words,dif_neg (by omega)]

theorem value_at (B : ℕ) (q : Requests p m) (x : Source p w k) (i : ℕ) :
    tape q x (address k m p w i) =
    cell (header k m p) (half k m w B) (GroupFlat.control q x) (GroupFlat.input x) (fun _ => false) i := by
  have hl : letters k w ≤ half k m w B := Nat.le_add_right _ _
  rw [cell,front]
  by_cases hh : i < header k m p
  · rw [if_pos (by omega),if_pos hh]
    exact at_header q x hh
  rw [if_neg hh]
  by_cases he : i < used k m p w
  · have hb : i-header k m p < letters k w := by unfold used at he; omega
    rw [if_pos (by omega),GroupFlat.get,if_pos (hb.trans_le hl)]
    obtain ⟨a,ha,j,hj,hj'⟩ := extract hb
    rw [GroupFlat.input,hj',value _ ⟨a,ha⟩ hj]
    have hx : i = header k m p+((w+1)*a+j) := by omega
    rw [hx]
    exact body_at q x ⟨a,ha⟩ hj
  have hz := Nat.le_of_not_gt he
  rw [(idle hz).1,absent _ _ hz]
  have hm : ¬i-header k m p < k*(w+1) := by unfold used letters at hz; omega
  simp only [GroupFlat.get,GroupFlat.input,words,dif_neg hm,ite_self]

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Route Device
section

/-! A stand-alone binary pulse command with a single shared clock register and all the supplied grid coordinates. The clock is arbitrary, independent of any simulation schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

abbrev face (c : ℕ) := span (ticks c)
theorem pos (c : ℕ) : 1 ≤ face c := by unfold face span; omega

abbrev packet (m g r c : ℕ) := Fan.body m 1 g (face c) (bytes r (2*c))
abbrev prefixSize (m g r c : ℕ) := packet m g r c + g*head r c
def prepare (m r c : ℕ) (hg : 1 ≤ g) : Circuit (prefixSize m g r c) :=
  Fan.circuit m (bytes r (2*c)) hg (pos c) (0 : Fin 1)

def active (m K d u r b q c : ℕ) (hg : 1 ≤ g) (F : Circuit (N+1)) :=
  Cell.execute coeff (packet m g r c) g K d u r b q c (prepare m r c hg) F

abbrev spanAt (k g K w b q c N : ℕ) := GroupRows.size k g K w b q c N
abbrev widthAt (k g K p w b q c m N : ℕ) :=
  prefixSize m g (2^w) c + (GroupFlat.room k g p w (b^2)+g*spanAt k g K w b q c N)

def dispatch (k K p w b q c m : ℕ) (hg : 1 ≤ g) (F : Circuit (N+1)) :
    Circuit (widthAt k g K p w b q c m N) :=
  Window.execute k g p w b (prefixSize m g (2^w) c) (spanAt k g K w b q c N)
    (GroupRows.enough k g K w b q c N)
    (active m K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c hg F)

theorem traced (k K p w b q c m : ℕ) (hg : 1 ≤ g) (F : Circuit (N+1)) :
    Trace F (dispatch k K p w b q c m hg F) (g*q) :=
  Window.trace p (GroupRows.enough k g K w b q c N)
    (Cell.calls coeff _ g K _ _ (2^w) b q c (prepare m (2^w) c hg) F)

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Source State
section

/-! Removing the key and local-index split from the external data
interface. It is a generated permutation of wires, with zero gates. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

theorem fits (k m p w B n : ℕ) : used k m p w ≤ room k m p w B+n := by
  have h := Window.start_le k m p w B
  have hu : letters k w ≤ half k m w B := Nat.le_add_right _ _
  unfold Window.beginAt GroupFlat.bound at h
  unfold used
  omega

def state (B n : ℕ) (q : Requests p m) (x : Source p w k) : Bits (room k m p w B+n) :=
  fun i => tape q x i.val

theorem ket_slot {m : ℕ} (x : Bits m) (n : ℕ) (e : Equiv.Perm (Fin (m+n))) :
    PulseRoutePlace.transport e (slot (flat m n) (zeros n) (ket x)) =
      ket (join x (zeros n) ∘ e.symm) := by rw [slot_ket,transport_ket]; rfl

def previous (B : ℕ) (q : Requests p m) (x : Source p w k) : Bits (room k m p w B) :=
  GroupFlat.state (header k m p) (half k m w B) (GroupFlat.scratch k m p w B)
    (GroupFlat.control q x) (GroupFlat.input x) (fun _ => false)

theorem previous_eq (B : ℕ) (q : Requests p m) (x : Source p w k) :
    GroupFlat.start B q x = ket (previous B q x) := rfl

theorem continuous (B n : ℕ) (q : Requests p m) (x : Source p w k) :
    PulseRoutePlace.transport (wires (fits k m p w B n))
      (slot (flat (room k m p w B) n) (zeros n) (GroupFlat.start B q x)) =
      ket (state B n q x) := by
  rw [previous_eq,ket_slot]
  apply congrArg ket
  funext j
  obtain ⟨i,rfl⟩ := (wires (fits k m p w B n)).surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  change join (previous B q x) (zeros n) i = tape q x (address k m p w i.val)
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin (room k m p w B) ⊕ Fin n ≃ _).surjective i
  cases i with
  | inl i =>
    change join (previous B q x) (zeros n) (left _ _ i) = _
    rw [join_left]
    exact (value_at B q x i.val).symm
  | inr i =>
    change join (previous B q x) (zeros n) (right _ _ i) = _
    rw [join_right]
    have hi : used k m p w ≤ room k m p w B+i.val := fits _ _ _ _ _ _
    change false = tape q x (address k m p w (room k m p w B+i.val))
    rw [(idle hi).1,absent q x hi]

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Route Printer
section

/-! One binary machine generates the fan of clock and matrix signals, stable compaction, guarded calls, and the inverse routing. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

variable {S M G C R B Q J L D U P W : ℕ → ℕ}
variable {F : ∀ z, Circuit (J z+1)}

theorem fan_fast (hr : Fast R) (hc : Fast C) :
    Fast (fun z => bytes (R z) (2*C z)) := by
  simp only [Fan.bytes_eq,sq]
  exact fmul (fast_const 4) (fmul (fmul hr hr) (fmul (fast_const 2) hc))

theorem shared (hm : Fast M) (hg : Fast G) (h : ∀ z, 1 ≤ G z) (hr : Fast R) (hc : Fast C) :
    let m := fun z => packet (M z) (G z) (R z) (C z)
    let v := fun z => prefixSize (M z) (G z) (R z) (C z)
    Fast m ∧ Fast v ∧ Uniform parameters v (fun z => prepare (M z) (R z) (C z) (h z)) := by
  have ht := span_long hc
  have hf := fan_fast hr hc
  have hw := fadd (fadd hm (fmul (fast_const 1) ht)) (fmul hg hf)
  exact ⟨hw,fadd hw (fmul hg (Cell.head_fast hr hc)),
    Fan.uniform h (fun z => pos (C z)) (fun _ => (0 : Fin 1))
      hm (fast_const 1) hg ht hf (fast_const 0)⟩

theorem printer (hk : Fast S) (hK : Fast L) (hp : Fast P) (hw : Fast W)
    (hr : Fast (fun z => 2^W z)) (hb : Fast B) (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z)
    (hc : Fast C) (hm : Fast M) (hg : Fast G) (h : ∀ z, 1 ≤ G z)
    (hj : Fast J) (hf : Uniform parameters (fun z => J z+1) F) :
    let x := fun z => widthAt (S z) (G z) (L z) (P z) (W z) (B z) (Q z) (C z) (M z) (J z)
    let v := fun z => dispatch (S z) (L z) (P z) (W z) (B z) (Q z) (C z) (M z) (h z) (F z)
    Fast x ∧ Uniform parameters x v ∧ Uniform parameters x (fun z => dagger (v z)) := by
  have hd : Fast (fun z => Nat.clog 2 (2^widthN (S z+G z))) := by
    simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
    exact RankScan.width_fast (fadd hk hg)
  have hu : Fast (fun z => Nat.clog 2 (2^(W z+1))) := by
    simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
    exact fadd hw (fast_const 1)
  obtain ⟨hv,hs,hV⟩ := shared hm hg h hr hc
  have hn := Cell.width_fast coeff_fast hK hd hu hr hb hc hj hq hq₁ hf
  have hA := Cell.generated coeff_fast hv hg h hK hd hu hr hb hc hj hq hq₁ hV hf
  exact Window.compiler hk hg hp hw hb hs hn
    (fun z => GroupRows.enough (S z) (G z) (L z) (W z) (B z) (Q z) (C z) (J z)) hA.2.1

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end
