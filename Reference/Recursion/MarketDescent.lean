import Reference.Recursion.MarketNode
import Reference.ExteriorPowers.ExteriorTintOperationPrint

-- Recursive Compiler Market Descent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Live recursion to depth j+1. The inverse root on a joint input and the forward list installed at the next level have the same ancilla allocation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable {P g : ℕ}

def Device (T : Machine) (table : ℕ → ℕ → ℕ → Library) (K e P g : ℕ) :=
  ∀ {L m d : ℕ} {α : ℝ}, 0<α → Tree.threshold K α ≤ L → 1≤d → d≤m →
    (m:ℝ)≤Real.exp L → ∀ X : Family, supplied X m d (gap (α+9) L) →
      charge X T table e P g L m d α

theorem install (h : MainPhysical.access V table t K) (hp : MainPhysical.Digital.row_program V T t K e)
    (hc : Splice.cheap C c) (hl : 10≤c) :
    Device T table K e (5185*multiplier C) (degree e c+2) := by sorry

theorem reversed (h : Inverse E m d δ) : accepts (directed E true) m d δ := by sorry

theorem iterate (h : Device T table K e P g) (ha : 0<α) (hl : enough K L j α)
    (hm : m≤2^j) (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L) :
    accepts (forward T L j α m d) m d (gap α L) := by sorry

theorem unfolded (h : Device T table K e P g) (ha : 0<α) (hl : enough K L (j+1) α)
    (hm : m≤2^(j+1)) (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L) :
    charge (forward T L j (α+9)) T table e P g L m d α := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Realized
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A circuit family with direct children physically replaced down the entire contracting tree. The error is simultaneous in both directions and the same precision covers every tensor occurrence at a node. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open RecursionNode (fourierChildren requestList)
open PulseSlot.Variable.Physical.Digit.Unified (TensorOccurrence)
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open Reduction (tensor genuine clock envelope radius)
variable {P g : ℕ}

def observed (T : Machine) (s c L j m d : ℕ) (α : ℝ) :=
  let X := forward T L j (α+9)
  let E := body T L α X m d
  let req := fourierChildren L m d
  let b := m*L^c
  forward T L (j+1) α m d = directed E true ∧
    Inverse E m d (gap α L) ∧
    (requestList L m d).map (fun p => insert L m d X p.1 p.2) =
      req.map (fun p => X p.1 p.2) ∧
    (∀ p ∈ req, 2≤p.1 ∧ p.1<m ∧ 1≤p.2 ∧ p.2=min d p.1 ∧
      accepts (X p.1 p.2) p.1 p.2 (gap (α+9) L)) ∧
    2*(req.map Prod.fst).sum≤m ∧
    ∃ u, Deploy.fractionAt u + 3 ≤ s*L^2 ∧
      bothWays (Reduction.calls u (tolerance ⌈α+4⌉₊ L)) E (b+volume X L m d) b (radius L m d c)

theorem observe (h : Device T tensor K e P g) (ha : 0<α) (hl : enough K L (j+1) α)
    (hm : m≤2^(j+1)) (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L)
    {a : ℝ} (hb : genuine s K a) (ha' : 0<a) (hu : Reduction.clock a α≤L) (hp : P≤L) :
    observed T s (envelope e g) L j m d α := by sorry

theorem realized :
    ∃ (V T : Machine) (s K t e c : ℕ), 0<c ∧ Printed V ∧ Printed T ∧
    MainPhysical.access V tensor t K ∧ MainPhysical.Digital.row_program V T t K e ∧
    ∀ α : ℝ, 0<α → ∃ H : ℕ, ∀ {L j m d : ℕ},
      H≤L → 2000+64*(α+9*((j+1:ℕ):ℝ))≤(L:ℝ) → m≤2^(j+1) → 1≤d → d≤m →
      (m:ℝ)≤Real.exp L → observed T s c L j m d α := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The internal integer clock is a fixed multiple of the paper scale. All recursive descendants use this same clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open Reduction (radius)
open RecursionNode (fourierChildren requestList)

theorem room (ha : 0<α) (hα : ⌈α⌉₊≤L) (hL : 4≤L) (hm : (m:ℝ)≤Real.exp L) :
    2000+64*(α+9*((2*L+1:ℕ):ℝ)) ≤ ((2000*L:ℕ):ℝ) ∧
    m ≤ 2^(2*L+1) ∧ (m:ℝ) ≤ Real.exp ((2000*L:ℕ):ℝ) := by sorry

theorem inflate (hL : 2000≤L) (c : ℕ) : (2000*L)^c ≤ L^(2*c) := by sorry

theorem invoice {u v : ℕ} {z : Circuit v} (hL : 2000≤L)
    (h : Paid lib z (m*(2000*L)^c+u) (m*(2000*L)^c) (radius (2000*L) m d c)) :
    Paid lib z (m*L^(2*c)+u) (m*L^(2*c)) (radius L m d (2*c)) := by sorry

theorem rescale (α : ℝ) (L : ℕ) :
    gap (α/2000) (2000*L) = gap α L ∧
    gap (α/2000+9) (2000*L) = gap (α+18000) L ∧
    tolerance ⌈α/2000+4⌉₊ (2000*L) =
      gap (2000*((⌈α/2000+4⌉₊:ℝ)+1)) L := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Tensor version of Proposition 3.2 at the common paper scale, for all capacities and widths at once. The gate ledger counts every occurrence in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open Reduction (tensor radius)
open RecursionNode (fourierChildren requestList)
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors

def tensor_node (T : Machine) (s c L m d : ℕ) (α β γ : ℝ) :=
  let N := 2000*L
  let a := α/2000
  let X := forward T N (2*L) (a+9)
  let E := body T N a X m d
  let req := fourierChildren N m d
  let b := m*L^c
  forward T N (2*L+1) a m d = directed E true ∧
    Inverse E m d (gap α L) ∧
    (requestList N m d).map (fun p => insert N m d X p.1 p.2) =
      req.map (fun p => X p.1 p.2) ∧
    (∀ p ∈ req, 2≤p.1 ∧ p.1<m ∧ 1≤p.2 ∧ p.2=min d p.1 ∧
      accepts (X p.1 p.2) p.1 p.2 (gap β L)) ∧
    2*(req.map Prod.fst).sum≤m ∧
    ∃ u, Deploy.fractionAt u + 3 ≤ s*L^2 ∧
      bothWays (Reduction.calls u (gap γ L)) E (b+volume X N m d) b (radius L m d c)

theorem proposition_3_2_tensor :
    ∃ (V T : Machine) (s K t e c : ℕ), 0<c ∧ Printed V ∧ Printed T ∧
    MainPhysical.access V tensor t K ∧ MainPhysical.Digital.row_program V T t K e ∧
    ∀ α : ℝ, 0<α → ∃ (H : ℕ) (β γ : ℝ), α<β ∧ α<γ ∧ ∀ {L n m d : ℕ},
      H≤L → (n:ℝ)≤Real.exp L → m≤n → 1≤d → d≤m → tensor_node T s c L m d α β γ := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Paper
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One integer logarithmic scale for every capacity and all widths. The same fixed precision exponent suffices for both kinds of call. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

def paper (H n : ℕ) (ε : ℝ) := max H ⌈Real.log (2*n/ε)⌉₊

theorem paper_large (hn : 1≤n) (he : 0<ε) (he' : ε≤1/10) (h : ℕ) :
    (n:ℝ) ≤ Real.exp (paper h n ε) := by sorry

theorem common_precision :
    ∃ (T : Machine) (s c : ℕ), 0<c ∧ Printed T ∧ ∀ α : ℝ, 0<α →
    ∃ (H : ℕ) (β γ A' : ℝ), α<β ∧ α<γ ∧ ∀ {ε : ℝ} {n m d : ℕ},
      0<ε → ε≤1/10 → m≤n → 1≤d → d≤m →
      let L := paper H n ε
      gap A' L ≤ gap β L ∧ gap A' L ≤ gap γ L ∧ tensor_node T s c L m d α β γ := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end
