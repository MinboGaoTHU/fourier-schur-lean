import Reference.Recursion.MarketSides

-- Recursive Compiler Market Frontier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A frontier contains both unexpanded Fourier calls and terminal machine addresses. -/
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

abbrev Item := Token × Ix × Ix × Ix × Ix
open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

def done (z : Token) : Item := (z,⟨0⟩,⟨0⟩,⟨0⟩,⟨0⟩)
def task (m d j A o : ℕ) (b : Bool) : Item := ((b,o,0,0),⟨m⟩,⟨d⟩,⟨j⟩,⟨A⟩)
def stop (L n o : ℕ) (b : Bool) := done (b,o,13,Nat.pair (L^2) n)

def attach (L m d j A : ℕ) (z : Token) :=
  let n := z.2.2.2.unpair.1
  let v := z.2.2.2.unpair.2
  if z.2.2.1<14 then done z
  else if active m d n v ∧ (L^5)^4<n then
    task n (min d n) j (A+9) z.2.1 z.1
  else stop L n z.2.1 z.1

def step (L : ℕ) (x : Item) :=
  let m := x.2.1.val
  let d := x.2.2.1.val
  let j := x.2.2.2.1.val
  let A := x.2.2.2.2.val
  if m=0 then [x]
  else if j=0 ∨ m≤(L^5)^4 then [stop L m x.1.2.1 x.1.1]
  else (layer L m d (A+4) x.1.2.1 x.1.1).map (attach L m d (j-1) A)

def ticket (x : Item) := slot x.1
def finish (L k : ℕ) (us : List Item) := (sweep (step L) k us).map ticket

theorem frozen (L k : ℕ) (z : Token) : finish L k [done z] = [slot z] := by sorry

theorem stop_run (T : Machine) (L k m o : ℕ) (b : Bool) :
    Feeds (machine (menu T)) (finish L k [stop L m o b]) o (directed (Binary.callAt (L^2) m) b) := by sorry

def reading (L m d j A : ℕ) (z : Token) := finish L (j+1) [attach L m d j A z]

theorem standard_reading (T : Machine) (L m d j A : ℕ) :
    Standard (menu T) (reading L m d j A) := by sorry

theorem finish_list (L m d j A : ℕ) (zs : List Token) :
    finish L (j+1) (zs.map (attach L m d j A)) = zs.flatMap (reading L m d j A) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Child
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Small calls are exactly binary calls. Larger children inherit the usable range. -/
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

theorem tiny (T : Machine) (L j A m d : ℕ) (h : m≤(L^5)^4) :
    forward T L j A m d = Binary.callAt (L^2) m := by sorry

theorem usable_child (hu : usable L m d) (hh : active m d n v) :
    usable L n (min d n) := by sorry

def Executes (T : Machine) (L j : ℕ) :=
  ∀ {m d : ℕ}, usable L m d → ∀ (A o : ℕ) (b : Bool),
    Feeds (machine (menu T)) (finish L (j+1) [task m d j A o b]) o (directed (forward T L j A m d) b)

theorem calls_run (ih : Executes T L j) (hu : usable L m d) (A : ℕ) :
    Conforms (machine (menu T)) (reading L m d j A) symbolic
      (Substitution.insert L m d (forward T L j ((A:ℝ)+9))) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Recurrence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete sweep realizes the recursively defined circuit, including both directions. -/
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

theorem finish_next (L k : ℕ) (x : Item) :
    finish L (k+1) [x] = finish L k (step L x) := by sorry

theorem expand_big (h : (L^5)^4<m) (d j A o : ℕ) (b : Bool) :
    step L (task m d (j+1) A o b) =
      (layer L m d (A+4) o b).map (attach L m d j A) := by sorry

theorem precision_label (A : ℕ) : ⌈(A:ℝ)+4⌉₊ = A+4 := by sorry

theorem running (T : Machine) (L j : ℕ) : Executes T L j := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Attach
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bounded unary child labels computed from the binary rectangle address. -/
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

open EffectiveLibraryBinary (nat_eq nat_lt nat_le)
open RecursionNodePrint (single_fast least_fast)
variable {Y : Type} [Data Y] {l M' d' j' c o' : Y → ℕ} {b' : Y → Bool} {q' : Y → Token}

theorem small_below (h : Small M') (ho : Fast o') (e : ∀ a, o' a ≤ M' a) : Small o' := by sorry

theorem done_fast (h : Fast q') : Fast (fun a => done (q' a)) := by sorry

theorem stop_fast (hl : Small l) (hm : Fast M') (ho : Fast o') (hb : Fast b') :
    Fast (fun a => stop (l a) (M' a) (o' a) (b' a)) := by sorry

theorem task_fast (hm : Small M') (hd : Small d') (hj : Small j') (ha : Small c)
    (ho : Fast o') (hb : Fast b') :
    Fast (fun a => task (M' a) (d' a) (j' a) (c a) (o' a) (b' a)) := by sorry

theorem attach_fast (hl : Small l) (hm : Small M') (hd : Small d') (hj : Small j') (ha : Small c)
    (hq : Fast q') :
    Fast (fun a => attach (l a) (M' a) (d' a) (j' a) (c a) (q' a)) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The transition is total on arbitrary tapes, including empty and finished requests. -/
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

open EffectiveLibraryBinary (nat_eq nat_lt nat_le)
open RecursionNodePrint (single_fast least_fast)
variable {Y : Type} [Data Y] {l M' d' j' c o' : Y → ℕ} {b' : Y → Bool} {q' : Y → Token}

theorem spawn_fast (hl : Small l) (hm : Small M') (hd : Small d')
    (hj : Small j') (ha : Small c) (ho : Fast o') (hb : Fast b') :
    Fast (fun a => Rows.mk ((layer (l a) (M' a) (d' a) (c a+4) (o' a) (b' a)).map
      (attach (l a) (M' a) (d' a) (j' a-1) (c a)))) := by sorry

theorem step_fast (hl : Small l) {y : Y → Item} (h : Fast y) :
    Fast (fun a => Rows.mk (step (l a) (y a))) := by sorry

theorem ticket_fast : Fast ticket := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Translate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All offsets are relative. Increasing the origin adds it to each emitted address once. -/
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

def plus (p : ℕ) (z : Token) : Token := (z.1,p+z.2.1,z.2.2)
def Relative (w : Word) := ∀ p o b, w (p+o) b = (w o b).map (plus p)

variable {u₁ u₂ : Word}

theorem literal_relative (i q : ℕ) : Relative (atom i q) := by sorry

theorem Relative.chain (h : Relative u₁) (g : Relative u₂) : Relative (concatenate u₁ u₂) := by sorry

theorem Relative.shifted (h : Relative u₁) (k : ℕ) : Relative (shift k u₁) := by sorry

theorem Relative.inverse (h : Relative u₁) : Relative (invert u₁) := by sorry

theorem part_relative (q : ℕ) (h : Relative u₁) : Relative (partWord q u₁) := by sorry

theorem permutation_relative (q : ℕ) : Relative (permutationWord symbolic q) := by sorry

theorem unit_relative (k : ℕ) : Relative (unitWord symbolic k) := by sorry

theorem layer_relative (L m d A p : ℕ) (b : Bool) :
    layer L m d A p b = (layer L m d A 0 b).map (plus p) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Floor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every nonterminal step pays for at least one gate in the exact final output. -/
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

open Roll (left_length convert_floor)

theorem split_floor (X : Family) (T : Machine) (L u : ℕ) (hd : 1≤d) (E F : Cell) :
    m ≤ (Substitution.split X T L m m d u E F).2.length := by sorry

theorem compile_next (X : Family) (T : Machine) (L m A j s w : ℕ) :
    Substitution.compile X T L m A (j+1) s w =
    if s ≤ (L^5)^2 then Splice.leaf (job L (min m (s*w)) s w A 0)
    else
      let u := Encoding.up s 2
      let p := s-u+2*Encoding.up u (L^5)
      let v := RowRecursionPrice.width (min m (s*w)) u w
      let E := Substitution.compile X T L m A j (max u w) (min u w)
      let F := Substitution.compile X T L m A j (max p v) (min p v)
      Substitution.split X T L m s w u (Substitution.turn X T L m A u w E) (Substitution.turn X T L m A p v F) := by sorry

theorem compile_floor (X : Family) (T : Machine) (A j : ℕ) (hd : 1≤d) (hs : ¬ m≤(L^5)^2) :
    m ≤ (Substitution.compile X T L m A (j+1) m d).2.length := by sorry

theorem orient_length (E : Cell) (b : Bool) : (directed E b).2.length = E.2.length := by sorry

theorem large_floor (T : Machine) (j A : ℕ) (hu : usable L m d) (h : (L^5)^4<m) :
    m ≤ (forward T L (j+1) A m d).2.length := by sorry

def workLeft (T : Machine) (L k : ℕ) (us : List Item) :=
  Roll.jobs (machine (menu T)) (finish L k us)

theorem exact_cost (T : Machine) (j A o : ℕ) (b : Bool) (hu : usable L m d) :
    workLeft T L (j+1) [task m d j A o b] = (forward T L j A m d).2.length := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Move
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rebasing a frontier item changes only its address, whose bit size grows additively. -/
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

open RecursionNodePrint (mass_single mass_append)

def move (p : ℕ) (x : Item) : Item := (plus p x.1,x.2)

theorem plus_attach (L m d j A p : ℕ) (z : Token) :
    attach L m d j A (plus p z) = move p (attach L m d j A z) := by sorry

theorem step_rebase (L m d j A o : ℕ) (b : Bool) :
    step L (task m d j A o b) = (step L (task m d j A 0 b)).map (move o) := by sorry

theorem add_bits (a b : ℕ) : size (a+b) ≤ size a + size b + 1 := by sorry

theorem move_size (x : Item) (p : ℕ) : size (move p x) ≤ size x + 4*(size p+1) := by sorry

theorem room_of_mem (h : x ∈ us) :
    size x.1.2.1 ≤ size x ∧ 2*size x+1 ≤ mass us := by sorry

theorem length_mass (us : List Item) : us.length ≤ mass us := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Limit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform polynomial bounds the local replacement at zero origin. -/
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

open Polynomial (eval_add eval_mul eval_X eval_ofNat eval_comp)

def Range (R L m d j A : ℕ) :=
  usable L m d ∧ L≤R ∧ m≤R ∧ A+9*j≤R

def Limit (R B : ℕ) :=
  100*R+100≤B ∧ ∀ L m d j A, Range R L m d j A → ∀ b,
    mass (step L (task m d j A 0 b)) ≤ B

theorem limited : ∃ P : Polynomial ℕ, ∀ R, Limit R (P.eval R) := by sorry

theorem Range.next (h : Range R L m d (j+1) A) (e : active m d n v) :
    Range R L n (min d n) j (A+9) := by sorry

def capSize (B H : ℕ) := 16*(B+H+1)

theorem input_mass (h : Range R L m d j A) (p : Limit R B) (ho : size o ≤ C) (b : Bool) :
    mass [task m d j A o b] ≤ capSize B C := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bit budget for all intermediate addresses in one expansion. -/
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

def Allows (B C j o : ℕ) := size o + (j+1)*(B+1) ≤ C

theorem allocation (h : Range R L m d j A) (p : Limit R B) (ho : Allows B C j o)
    (b : Bool) :
    let us := step L (task m d j A o b)
    us.length ≤ B ∧ ∀ x ∈ us, mass [x] ≤ capSize B C ∧
      size x.1.2.1 + j*(B+1) ≤ C := by sorry

theorem next_cases (h : Range R L m d (j+1) A) (p : (L^5)^4<m)
    (hx : x ∈ step L (task m d (j+1) A o b₀)) :
    x.2.1.val=0 ∨ ∃ n v, Range R L n v j (A+9) ∧ x = task n v j (A+9) x.1.2.1 x.1.1 := by sorry

theorem small_step (h : Range R L m d j A) (p : j=0 ∨ m≤(L^5)^4) (o : ℕ) (b : Bool) :
    step L (task m d j A o b) = [stop L m o b] := by sorry

theorem stationary (e : x.2.1.val=0) (L k : ℕ) : sweep (step L) k [x] = [x] := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Pay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Add the gate counts of all child tapes, preserving duplicates and reversed calls. -/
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

theorem work_split (T : Machine) (L j : ℕ) (us vs : List Item) :
    workLeft T L j (us++vs) = workLeft T L j us + workLeft T L j vs := by sorry

theorem work_first (T : Machine) (L j : ℕ) (x : Item) :
    workLeft T L j (step L x) = workLeft T L (j+1) [x] := by sorry

theorem sum_mass (T : Machine) (L j k B D : ℕ) (us : List Item)
    (h : ∀ x ∈ us, mass (sweep (step L) k [x]) ≤ B + D * workLeft T L j [x]) :
    mass (sweep (step L) k us) ≤ us.length*B + D * workLeft T L j us := by sorry

def price (B C j : ℕ) := j * (B * capSize B C)

theorem spend {J : ℕ} (hp : 1≤J) (hn : n≤B) :
    n * capSize B C + price B C j * J ≤ capSize B C + price B C (j+1) * J := by sorry

theorem cheap (h : Range R L m d j A) (p : Limit R B) (ho : Allows B C j o)
    (hs : j=0 ∨ m≤(L^5)^4) (b : Bool) (k : ℕ) :
    mass (sweep (step L) (k+1) [task m d j A o b]) ≤ capSize B C := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end
