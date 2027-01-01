import FourierSchur.Recursion.BranchTape

-- Recursive Compiler Tree Start
section

/-! The full circuit in Algorithm 5.1, using the given global capacity at both recursive calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

def turn (T : Machine) (L m A s w : ℕ) (E : Cell) :=
  if s<w then Splice.orient T (job L (min m (s*w)) s w A 0) E else E

def split (T : Machine) (L m s w u : ℕ) (E F : Cell) :=
  let M := min m (s*w)
  Branch.fork T M u w (InteractionLayerNext.Rows.pack (L^2) L M u s w) E F

def compile (T : Machine) (L m A : ℕ) : ℕ → ℕ → ℕ → Cell :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → Cell) (fun _ _ => ⟨0,[]⟩) fun _ recCall s w =>
    if s ≤ (L^5)^2 then Splice.leaf (job L (min m (s*w)) s w A 0)
    else
      let u := up s 2
      let p := s-u+2*up u (L^5)
      let v := width (min m (s*w)) u w
      let E := recCall (max u w) (min u w)
      let F := recCall (max p v) (min p v)
      split T L m s w u (turn T L m A u w E) (turn T L m A p v F)

def circuit (T : Machine) (L m w A : ℕ) :=
  let z := job L m m w A 0
  if m ≤ (L^5)^4 then directed (Splice.small z) true
  else Splice.close T z (compile T L m A (12*L) m w)

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Cost
section

/-! One per-unit price pays for direct leaves, both transposition circuits and the row branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

structure Rate (C c e L D : ℕ) : Prop where
  cheap : Splice.cheap C c
  exponent : 10≤c
  small : C*L^c ≤ D
  leaf : Splice.baseFee C*L^c ≤ D
  row : Branch.base * unitCost e L ≤ D
  tensor : 4 * unitCost e L ≤ D
  turn : (Permutation.constant+400000000)*unitCost e L ≤ D

def multiplier (C : ℕ) :=
  C+Splice.baseFee C+Branch.base+4+(Permutation.constant+400000000)

def degree (e c : ℕ) := 2*(e+8)+c

theorem rate (h : Splice.cheap C c) (hc : 10≤c) (hl : 1≤L) (e : ℕ) :
    Rate C c e L (multiplier C * L^degree e c) := by
  have a : L^c ≤ L^degree e c := Nat.pow_le_pow_right hl (by unfold degree;omega)
  have b : unitCost e L ≤ L^degree e c := Nat.pow_le_pow_right hl (by unfold degree;omega)
  exact ⟨h,hc,Nat.mul_le_mul (by unfold multiplier;omega) a,
    Nat.mul_le_mul (by unfold multiplier;omega) a,Nat.mul_le_mul (by unfold multiplier;omega) b,
    Nat.mul_le_mul (by unfold multiplier;omega) b,Nat.mul_le_mul (by unfold multiplier;omega) b⟩

def bill (L m D : ℕ) (xs : List Site) := load m xs*D+debit L m xs

def fee (L m : ℕ) (α : ℝ) (xs : List Site) := (load m xs:ℝ)*(8*gap α L)

def Issued (lib : Library) (L m D : ℕ) (H : ℝ) (xs : List Site) (E : Cell) :=
  Paid lib E.2 (bill L m D xs) (load m xs*D) H

def Sound (lib : Library) (L m D : ℕ) (H α : ℝ) (xs : List Site) (E : Cell) (s w : ℕ) :=
  Issued lib L m D H xs E ∧ ∃ (hs : 1≤s) (δ : ℝ), 0≤δ ∧ δ≤fee L m α xs ∧
    Enc E (min m (s*w)) s w hs δ

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Scale
section

/-! Accounting respects the traversal and the list of all direct Fourier calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

theorem bill_append (L m D : ℕ) (xs ys : List Site) :
    bill L m D (xs++ys) = bill L m D xs + bill L m D ys := by
  simp only [bill,RecursionNode.load_append,Branch.debit_append,Nat.add_mul]
  omega

theorem fee_append (L m : ℕ) (α : ℝ) (xs ys : List Site) :
    fee L m α (xs++ys) = fee L m α xs + fee L m α ys := by
  rw [fee,RecursionNode.load_append,Nat.cast_add,add_mul]
  rfl

theorem load_one (m : ℕ) (q : Site) : load m [q] = q.cap m := by simp [load]

theorem allowance_one {q : Site} (h : 1≤q.cap m) (α : ℝ) (L : ℕ) :
    8*gap α L ≤ fee L m α [q] := by
  unfold fee
  rw [load_one]
  have t : (1:ℝ)≤q.cap m := by exact_mod_cast h
  exact le_mul_of_one_le_left (by unfold gap;positivity) t

theorem relaxation {x y : ℕ} (h : Paid lib E.2 x y H)
    (hx : x ≤ bill L m D xs) (hy : y ≤ load m xs*D) :
    Issued lib L m D H xs E :=
  (Permutation.price (X:=E) h hx hy).1

theorem row_load (m u s w : ℕ) : load m [.extend u s w] = min m (s*w) :=
  load_one m (.extend u s w)

theorem turn_load (h : s<w) (m : ℕ) : load m (convertPair s w) = 2*min m (s*w) := by
  simp only [convertPair,if_pos h,load,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Site.cap,Nat.mul_comm w s,add_zero,two_mul]

theorem turn_error (h : s<w) (a : 1≤min m (s*w)) (L : ℕ) (α : ℝ) :
    gap α L+gap α L ≤ fee L m α (convertPair s w) := by
  have g : 0≤gap α L := (Real.exp_pos _).le
  have b : (1:ℝ)≤(min m (s*w):ℕ) := by exact_mod_cast a
  rw [fee,turn_load h,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right b g]

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Charge
section

/-! Local charges fit the common rate with both permutation directions and one signed transposition. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

variable (pr : Rate C c e L D)
include pr

theorem row_bill (M : ℕ) :
    Branch.base*(M*unitCost e L) ≤ M*D ∧ 4*(M*unitCost e L) ≤ M*D := by
  rw [mul_left_comm Branch.base,mul_left_comm 4]
  exact ⟨Nat.mul_le_mul_left M pr.row,Nat.mul_le_mul_left M pr.tensor⟩

theorem perm_tensor (M : ℕ) : M*unitCost e L ≤ M*D := by
  have h := pr.tensor
  exact Nat.mul_le_mul_left M (by omega)

theorem perm_cost (M : ℕ) : Permutation.constant*(M*unitCost e L) ≤ M*D := by
  have b := pr.turn
  rw [Nat.add_mul] at b
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left M (by omega)

theorem signed (h : s<w) (hn : 1≤m) (hm : m≤4^L) (hl : 100≤L)
    (ha : 1≤s) :
    Splice.siteFee L (min m (s*w)) s w e ≤ bill L m D (convertPair s w) := by
  let M := min m (s*w)
  have hp : 1≤M := le_min hn (Nat.mul_pos ha (by omega : 0<w))
  have z := Branch.sign_bound hp hl ((min_le_left m (s*w)).trans hm) e
  have a := Nat.mul_le_mul_left M pr.turn
  rw [Nat.add_mul,mul_add,mul_left_comm M Permutation.constant,mul_left_comm M 400000000] at a
  have b := perm_cost pr M
  rw [bill,turn_load h,Branch.debit_turn h,Nat.mul_assoc]
  unfold Splice.siteFee Splice.portFee
  unfold unitCost at z a b
  unfold M at *
  omega

theorem root_cost (hm : 1≤w) (m : ℕ) :
    Splice.portFee L m m w e ≤ bill L m D [.perm m w true] := by
  have a := perm_cost pr m
  rw [bill,load_one,Branch.debit_perm,Site.cap,min_eq_left (Nat.le_mul_of_pos_right m hm)]
  exact Nat.add_le_add_right a _

end FourierSchur.RecursiveCompiler.Tree

end
end
