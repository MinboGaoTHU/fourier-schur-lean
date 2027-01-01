import Reference.Recursion.MarketFrontier
import Reference.Recursion.MarketByCapRotor
import Reference.Recursion.MarketByCapInduct

-- Recursive Compiler Market Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Output-sensitive polynomial size for every prefix of the expansion sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

theorem prefix_mass (T : Machine) (h : Range R L m d j A) (p : Limit R B)
    (ho : Allows B C j o) (b : Bool) (k : ℕ) :
    mass (sweep (step L) k [task m d j A o b]) ≤
      capSize B C + price B C j * workLeft T L (j+1) [task m d j A o b] := by sorry

theorem initial_mass (T : Machine) (h : Range R L m d j A) (p : Limit R B) (k : ℕ) :
    let C := (j+1)*(B+1)
    mass (sweep (step L) k [task m d j A 0 false]) ≤
      capSize B C + price B C j * (forward T L j A m d).2.length := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Ticket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Check the binary header against the two unary capacities. All malformed inputs have a terminal output. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open RowCircuitGenerator (valid clock depth natural cost clock_small depth_small valid_fast width_fast natural_fast)
open FourierSchur.Uniform (Instance params)
open RecursionNode (Weighted charges)
open Recursion (radius weight)
variable {x₀ : Instance} {P g₀ : ℕ} {a₀ : ℝ}

abbrev InputKey := ℕ × Ix × Ix
def external (x : Instance) : InputKey := (callKey x,⟨natural x⟩,⟨RowCircuitGenerator.width x⟩)
def admissible (z : InputKey) :=
  let x := callParse z.1
  valid x && decide (natural x=z.2.1.val) && decide (RowCircuitGenerator.width x=z.2.2.val)
def scaleAt (K : ℕ) (z : InputKey) := clock K (callParse z.1)
def depthAtKey (K : ℕ) (z : InputKey) := depth K (callParse z.1)
def root (K : ℕ) (z : InputKey) :=
  if admissible z then [task z.2.1.val z.2.2.val (depthAtKey K z) 1 0 false]
  else [stop (scaleAt K z) 0 0 false]
def planAt (K : ℕ) (z : InputKey) :=
  finish (scaleAt K z) (depthAtKey K z+1) (root K z)
def plan (K : ℕ) (x : Instance) := planAt K (external x)

theorem forward_dir (E : Cell) : directed E false = E := by sorry

theorem root_exact (T : Machine) (K : ℕ) (x : Instance) :
    Feeds (machine (menu T)) (plan K x) 0 (selected T K x) := by sorry

theorem admissible_fast : Fast admissible := by sorry

theorem time_small (K : ℕ) : Small (scaleAt K) := by sorry

theorem levels_small (K : ℕ) : Small (depthAtKey K) := by sorry

theorem root_fast (K : ℕ) : Fast (fun z => Rows.mk (root K z)) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Catalog Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The paid output length is polynomial in the unary input budget, also for a real exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open RowCircuitGenerator (valid clock depth natural cost clock_small depth_small valid_fast width_fast natural_fast)
open FourierSchur.Uniform (Instance params)
open RecursionNode (Weighted charges)
open Recursion (radius weight)
variable {x₀ : Instance} {P g₀ : ℕ} {a₀ : ℝ}

def Affordable (T : Machine) (K q : ℕ) :=
  ∀ x, valid x → ∀ R : ℕ, x.1≤R → clock K x≤R → (selected T K x).2.length ≤ R^q

theorem affordable (hp : 0≤a₀) (h : Device T table K e P g₀)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges a₀ ((L:ℝ)^r))) :
    Affordable T (budget K P) (1+⌈a₀⌉₊+costPower e g₀ r a₀) := by sorry

def radiusAt (K : ℕ) (z : InputKey) :=
  scaleAt K z + z.2.1.val + 1 + 9*depthAtKey K z

theorem small_radius (K : ℕ) : Small (radiusAt K) := by sorry

theorem real_key {z : InputKey} (h : admissible z) (K : ℕ) :
    valid (callParse z.1) ∧ z.2.1.val=(callParse z.1).1 ∧
      z.2.2.val=RowCircuitGenerator.width (callParse z.1) ∧
      Range (radiusAt K z) (scaleAt K z) z.2.1.val z.2.2.val (depthAtKey K z) 1 := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Envelope
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One polynomial controls all frontiers at every step, even on malformed inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open RowCircuitGenerator (valid clock depth natural cost clock_small depth_small valid_fast width_fast natural_fast)
open FourierSchur.Uniform (Instance params)
open RecursionNode (Weighted charges)
open Recursion (radius weight)
variable {x₀ : Instance} {P g₀ : ℕ} {a₀ : ℝ}
open Polynomial (eval_add eval_mul eval_X eval_one eval_pow eval_ofNat eval_comp)

theorem usable_mass {y : InputKey} (hv : admissible y) (ha : Affordable T K q)
    (p : Limit R B) (hR : radiusAt K y≤R) (k : ℕ) :
    let C := (R+1)*(B+1)
    mass (sweep (step (scaleAt K y)) k (root K y)) ≤
      capSize B C + price B C R * R^q := by sorry

theorem envelope (ha : Affordable T K q) :
    ∃ F : Polynomial ℕ, ∀ y k,
      mass (sweep (step (scaleAt K y)) k (root K y)) ≤ F.eval (size y) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary printer for the recursive circuit, including the output padding and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open RowCircuitGenerator (valid clock depth natural cost clock_small depth_small valid_fast width_fast natural_fast)
open FourierSchur.Uniform (Instance params)
open RecursionNode (Weighted charges)
open Recursion (radius weight)
variable {x₀ : Instance} {P g₀ : ℕ} {a₀ : ℝ}

theorem plan_fast (ha : Affordable T K q) :
    Fast (fun z => Rows.mk (planAt K z)) := by sorry

theorem write_key :
    Writes RowCircuitGenerator.cost (query params) (fun q => code (external q.1)) := by sorry

theorem output (ht : Printed T) (ha : Affordable T K q) :
    Uniform params (Substitution.span (selected T K)) (release (selected T K)) := by sorry

theorem uniform_width (hp : 0≤a₀) (ht : Printed T) (h : Device T table K e P g₀)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges a₀ ((L:ℝ)^r))) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ FourierSchur.Uniform.generated (GateBounds.narrow Main.data)
      (fun n v => 2≤n ∧ 1≤v) (weight a₀) C c := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end
