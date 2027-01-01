import Reference.Recursion.BranchOut

-- Recursive Compiler Branch Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Remove the total generator's default dimensions on promised row instances. -/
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

theorem fork_eq (hm : 1≤M) (hn : 1≤RowRecursionChild.cap M u w)
    (T : Machine) (z : ℕ) (E F : Cell) :
    fork T M u w z E F = branch hm hn u E (lower T z F) := by sorry

theorem fork_run (hm : 1≤M) (hn : 1≤RowRecursionChild.cap M u w)
    (hd : 2≤d) (hs : s≤2*M) (hg : 0≤δ)
    (eu : r+d=u) (es : r+(d+h)=s)
    (he : Enc E (RowRecursionChild.cap M u w) u w (by omega) δ)
    {z : ℕ} (hf : Valid r d h w M hd (lower T z F) ε) :
    Enc (fork T M u w z E F) M s w (by omega) (δ+ε) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Rule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two actual row recursions feed one ordered encoder on the entire parent register. -/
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

theorem up_pos (x : Input L M u s w) : 1≤RowRecursionChild.cap M u w := by sorry

theorem node (ht : Printed T) (ho : MainPhysical.Ordered V T t K e) (hk : K≤N)
    (x : Input L M u s w) (ha : 0<α) (hA : (α+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : InteractionLayerNext.Installed V lib N M (s+w) G R θ)
    (hb : (M:ℝ)≤Real.exp (B*L)) (hL : 840+5*B+(α+1)≤(L:ℝ))
    (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork T M u w (pack N L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single tensor dimension bound works for both children and all four parent calls. -/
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

theorem height (x : Input L M u s w) (hw : w≤d) (hm : M≤m) (e : ℕ) :
    max 1 ((M:ℝ)/(s+w:ℕ))*((L^2:ℕ):ℝ)^e ≤ Splice.peak L m d e := by sorry

theorem raise_four {z : ℕ} {P Q : ℝ} (h : P≤Q) (a : Ledger.four T lib J P z) :
    Ledger.four T lib J Q z := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two recursive bills and three physical Fourier invocations, with no dependence on the routed circuit lengths. -/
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

def ordinaryCost (M N b : ℕ) :=
  402000*allowance M + 3*AppendRoute.fee M + 4*b + Lane.coefficient*M*(N+2)^5

theorem fork_charge (x : Input L M u s w) (hm : (M:ℝ)≤Real.exp N)
    (q : Ledger.four T lib b₀ H (pack N L M u s w))
    (he : Paid lib E.2 J X₀ H) (hf : Paid lib F.2 j Y H)
    (hg : Paid lib (Binary.actual (pack N L M u s w)).2 l Z H) :
    let z := pack N L M u s w
    Strict.UniformStop.bothWays lib (fork T M u w z E F)
      (J+j+ordinaryCost M N b₀+3*l) (X₀+Y+4*b₀+3*Z) H := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound the non-Fourier cost by a fixed monomial, independently of the recursion depth. -/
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

def base := 45402004+Lane.coefficient*3^5

theorem digits (hL : 100≤L) (h : M≤4^L) : RowRecursionPrint.bits M + 1 ≤ L^2 := by sorry

theorem ordinary_bound (hL : 100≤L) (h : M≤4^L) (e : ℕ) :
    ordinaryCost M (L^2) (M*(L^2)^e) ≤ base * (M*L^(2*(e+8))) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end
