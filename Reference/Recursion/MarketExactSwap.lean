import Reference.CollectiveSwaps.Reduction
import Reference.Recursion.MarketDescent
import Reference.Recursion.MarketBroadNode

-- Recursive Compiler Market Exact Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Swap branch of Proposition 3.2 with the actual clock for every normalized swap occurrence. -/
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

open CompactSwap.Specific (catalog swaps)
open CompactSwap (legal)
variable {W : ℕ → ℕ} {Y : ∀ z, Circuit (W z)}

open MainSwap.Wide.Specific (factor)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)

def tick (L : ℕ) := factor*(2000*L)^2

theorem growth (ha : 0<α) (hl : ⌈α⌉₊≤L) :
    Real.exp (-(tick L:ℝ)) ≤ gap α L := by sorry

def swap_node (Y : ∀ z, Circuit (W z)) (T : Machine) (c L m d : ℕ) (α β : ℝ) :=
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
    Real.exp (-(tick L:ℝ)) ≤ gap β L ∧
    bothWays (swaps Y N) E (b+volume X N m d) b (radius L m d c)

theorem proposition_3_2_swap :
    ∃ (Y T : Machine) (c : ℕ) (P : Polynomial ℕ), 0<c ∧ Generated Y ∧
    (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
    legal (fun z => (Y z).2) ∧ Printed T ∧
    ∀ α : ℝ, 0<α → ∃ (H : ℕ) (β : ℝ), α<β ∧ ∀ {L n m d : ℕ},
      H≤L → (n:ℝ)≤Real.exp L → m≤n → 1≤d → d≤m →
      swap_node (fun z => (Y z).2) T c L m d α β := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Final
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both oracle implementations at a shared input precision and uniform subsidiary tolerance. -/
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

open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open Reduction (tensor)

theorem proposition_3_2 :
    ∃ (V T Y U : Machine) (s K t e c r : ℕ) (P : Polynomial ℕ),
    0<c ∧ 0<r ∧ Printed V ∧ Printed T ∧
    MainPhysical.access V tensor t K ∧ MainPhysical.Digital.row_program V T t K e ∧
    Generated Y ∧ (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
    CompactSwap.legal (fun z => (Y z).2) ∧ Printed U ∧
    ∀ α : ℝ, 0<α → ∃ (H : ℕ) (β γ δ A' : ℝ), α<β ∧ α<γ ∧ α<δ ∧
    ∀ {ε : ℝ} {n m d : ℕ}, 0<ε → ε≤1/10 → m≤n → 1≤d → d≤m →
      let L := paper H n ε
      gap A' L ≤ gap β L ∧ gap A' L ≤ gap γ L ∧ gap A' L ≤ gap δ L ∧
      tensor_node T s c L m d α β γ ∧ swap_node (fun z => (Y z).2) U r L m d α δ := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Broad Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Only the retained-time hypothesis is used to obtain the generated recursive bank and its price. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open Recursion (weight)
open ExteriorFlow.Program.Machine (oracle_of_whole)
open FourierSchur.Uniform (Instance)
open TransformReduction (Machine)
open RowCircuitGenerator (valid)
open InteractionLayerNext (Printed)
open MainPhysical (interpret)
open RegisterLoading.Device (loader normal printed)

variable {p : ℝ}

open RecursiveCompiler.Substitution (Device)
open RecursiveCompiler
open MainPhysical (joinBank)
open QueryPhysical (Library)
open RecursionNode (Weighted charges)
variable {t K e L : ℕ} {V T : Machine} {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

open RecursiveCompiler.CompactSwap (catalog bank)

def Costed (p : ℝ) (T : Machine) (K e P g d : ℕ) (table : ℕ → ℕ → ℕ → Library) :=
  Printed T ∧ Device T table K e P g ∧
    ∀ L : ℕ, 100≤L → K≤L^2 →
      Weighted (joinBank table (L^2)) (charges (p-2) ((L:ℝ)^d))

theorem costed_clock_bound (h : (max 1000 K)^2 ≤ L^2) : 1000 ≤ L ∧ K≤L := by sorry

theorem supply (hp : 2≤p) (hyp : Hypothesis p) :
    ∃ (T : Machine) (K e P g d : ℕ) (table : ℕ → ℕ → ℕ → Library), Costed p T K e P g d table := by sorry

end FourierSchur.MainSwap

end
end
