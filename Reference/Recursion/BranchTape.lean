import Reference.Recursion.BranchSplit

-- Recursive Compiler Branch Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One device, library table and precision are shared by all the sites of the traversal. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

structure Setup (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e L m d : ℕ) (α : ℝ) : Prop where
  printed : Printed T
  ordered : Ordered V T t K e
  loaded : access V table t K
  large : 100≤L
  positive : 1≤d
  narrow : d≤m
  finite : m≤4^L
  bounded : (m:ℝ)≤Real.exp L
  accuracy : 0<α
  clock : Permutation.start K ⌈α⌉₊ 2 ≤ L

variable (env : Setup V T table t K e L m d α)
include env

theorem area (hu : u≤m) (hw : w≤m) : ((u*w:ℕ):ℝ) ≤ Real.exp (2*L) := by sorry

theorem clocks : K≤L^2 ∧ (α+1)*L ≤ ((L^2:ℕ):ℝ) ∧
    840+5*2+(α+1)≤(L:ℝ) ∧ (m:ℝ)≤Real.exp (L^2:ℕ) := by sorry

theorem dimension (x : Input L M u s w) (h : M≤m) :
    ((s+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Main
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At an internal site install exactly the four ordered calls from the common library. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}
variable (env : Setup V T table t K e L m d α)
include env

theorem bank (x : Input L M u s w) (h : M≤m) :
    ∃ G R θ, G ≤ (L^2)^t ∧ InteractionLayerNext.Installed V (joinBank table (L^2))
      (L^2) M (s+w) G R θ := by sorry

theorem ledger (x : Input L M u s w) (h : M≤m) (hw : w≤d) :
    Ledger.four T (joinBank table (L^2)) (M*(L^2)^e) (peak L m d e)
      (pack (L^2) L M u s w) := by sorry

theorem internal (x : Input L M u s w) (h : M≤m) (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork T M u w (pack (L^2) L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Separate the exact three direct Fourier lengths from the parent gate count. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

def calls (L M u w : ℕ) :=
  3*(Binary.callAt (L^2) (2*delta L u * width M u w)).2.length

def unitCost (e L : ℕ) := L^(2*(e+8))

variable (env : Setup V T table t K e L m d α)
include env

theorem payment (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Paid (joinBank table (L^2)) E.2 J X₀ (peak L m d e))
    (hf : Paid (joinBank table (L^2)) F.2 j Y (peak L m d e)) :
    let z := pack (L^2) L M u s w
    Strict.UniformStop.bothWays (joinBank table (L^2)) (fork T M u w z E F)
      (J+j+base*(M*unitCost e L)+calls L M u w)
      (X₀+Y+4*(M*unitCost e L)) (peak L m d e) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Fit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The capacity clipped by the parent rectangle agrees with the global capacity in both children. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

theorem clip (h : u≤s) (g : v≤w) (m : ℕ) :
    RowRecursionChild.cap (min m (s*w)) u v = min m (u*v) := by sorry

theorem sign_bound (hm : 1≤M) (hL : 100≤L) (h : M≤4^L) (e : ℕ) :
    SignPost.cost M+SignSort.preCost M ≤ 400000000*(M*unitCost e L) := by sorry

theorem local_error (α : ℝ) (L : ℕ) : tolerance α L ≤ gap α L := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact Fourier length bill follows the request list, including reversed transposition sites. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}
open RecursionNode (Site sites load convertPair)
open RowRecursionChild (cap)
open Encoding (up Plan)
open Permutation (lengths total)

def debit (L m : ℕ) (xs : List Site) :=
  ((xs.flatMap (Site.requests L m)).map (lengths L)).sum

theorem debit_append (L m : ℕ) (xs ys : List Site) :
    debit L m (xs++ys) = debit L m xs + debit L m ys := by sorry

theorem debit_row (L m u s w : ℕ) :
    debit L m [.extend u s w] = calls L (min m (s*w)) u w := by sorry

theorem debit_perm (L m u w : ℕ) (b : Bool) :
    debit L m [.perm u w b] = total L (min m (u*w)) u w := by sorry

theorem debit_turn (h : r<w) (L m : ℕ) :
    debit L m (convertPair r w) =
      total L (min m (r*w)) w r + total L (min m (r*w)) r w := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end
