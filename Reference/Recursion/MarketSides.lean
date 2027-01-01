import Reference.Recursion.MarketByCapRotor
import Reference.Arithmetic.ConditionalProbabilities

-- Recursive Compiler Market Sides
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary access to the nonrecursive operations on either side of the two terminal Fourier calls. -/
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

namespace Listing
open Direct (guard_pos requested)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast tagPos)
open RowRecursionChild (cap)
open SchurSlice (W)
open RowHalvingPrint (binaryPair_fast)
open Tail (Body)
open Direct

def capM (q : ℕ) := max 1 (fields (RecursiveCompiler.request q)).1
def capD (q : ℕ) := max 1 (fields (RecursiveCompiler.request q)).2.2
def capC (q : ℕ) := max 1 (Tail.height (RecursiveCompiler.request q))
def capV (q : ℕ) := max 1 (requested (RecursiveCompiler.request q))
def inner (q : ℕ) := RowRecursionChild.cap (capM q) (capC q) (capV q)

theorem mpos (q : ℕ) : 1≤capM q := by sorry

theorem ipos (q : ℕ) : 1 ≤ Listing.inner q := by sorry

theorem opos (q : ℕ) : 1≤capD q*capV q := by sorry

def compress (q : ℕ) := Direct.shrink (mpos q) (capC q) (capV q)
def stamp (q : ℕ) := Direct.marks (mpos q) (capD q) (capC q) (SchurSlice.W (Listing.inner q))
def framesAt (q : ℕ) := Direct.frames (ipos q) (opos q)

theorem mfast : Fast capM := by sorry

theorem cfast : Fast capC := by sorry

theorem dfast : Fast capD := by sorry

theorem vfast : Fast capV := by sorry

theorem side_print : Printed compress ∧ Printed stamp ∧ Printed framesAt := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Wheel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two calls in a permutation are surrounded by a fixed list of binary-generated operations. -/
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

namespace Listing
open Direct (guard_pos requested)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast tagPos)
open RowRecursionChild (cap)
open SchurSlice (W)
open RowHalvingPrint (binaryPair_fast)
open Tail (Body)
open Direct

def sides (T : Machine) : List Machine :=
  [PermutationPreparation.machine,PermutationCalls.loop T,Tail.beginInverse T,compress,stamp,framesAt,
    RecursiveCompiler.recover T]

def catalogue (T : Machine) (l : List Machine) := encoders ++ (sides T ++ l)

theorem catalogue_print (ht : Printed T) {l : List Machine} (hl : ∀ V ∈ l, Printed V) :
    ∀ V ∈ catalogue T l, Printed V := by sorry

def middleWord (q : ℕ) (e f : Word) :=
  let a := header (capM q)
  concatenate (atom 7 q) (concatenate (shift a (invert e))
    (concatenate (atom 8 q) (concatenate (shift a (atom 9 q)) (shift a f))))

def wheel (q : ℕ) (e f : Word) :=
  concatenate (atom 4 q) (concatenate (atom 5 q)
    (concatenate (atom 6 q) (concatenate (middleWord q e f) (atom 10 q))))

variable {l : List Machine} {read : Token → List ℕ}

theorem standard (h : Standard (catalogue T l) read)
    (hi : i<11) (he : (catalogue T l).getD i Splice.small = U) (q : ℕ) :
    Represents (machine (catalogue T l)) read (atom i q) (U q) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Reel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The permutation schedule, including both placements and the reversed first child. -/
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

namespace Listing
open Direct (guard_pos requested)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast tagPos)
open RowRecursionChild (cap)
open SchurSlice (W)
open RowHalvingPrint (binaryPair_fast)
open Tail (Body)
open Direct
variable {l : List Machine} {read : Token → List ℕ} {w₁ w₂ : Word}

theorem rotor (h : Standard (catalogue T l) read) (q : ℕ)
    (h₁ : Represents (machine (catalogue T l)) read w₁ (Substitution.block X 3 q))
    (h₂ : Represents (machine (catalogue T l)) read w₂ (Substitution.block X 2 q)) :
    Represents (machine (catalogue T l)) read (wheel q w₁ w₂) (Substitution.device X T q) := by sorry

theorem wheel_fast {e₁ e₂ : ℕ → Word} (hf : Fast f)
    (hw : WritesWord e₁) (hy : WritesWord e₂) :
    WritesWord (fun q => wheel (f q) (e₁ q) (e₂ q)) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Spin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Substituting the two Fourier rectangles with the same capacity cap as the physical permutation. -/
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

namespace Listing
abbrev Script := ℕ → ℕ → Word

def Conforms (U : Machine) (read : Token → List ℕ) (w : Script) (X : Family) :=
  ∀ n v, Represents U read (w n v) (X n v)

def Available (w : Script) :=
  ∀ {n v : ℕ → ℕ}, Fast n → Fast v → WritesWord (fun x => w (n x) (v x))

def frameWord (w : Script) (b z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let M := z.unpair.2.unpair.1
  let r := z.unpair.2.unpair.2.unpair.1
  let v := z.unpair.2.unpair.2.unpair.2.unpair.1
  let d := b * delta L r
  let u := RowRecursionPrice.width M r v
  partWord (tag d u (L^2)) (w (d*u) v)

variable {l : List Machine} {read : Token → List ℕ} {script : Script}

theorem frame_run (h : Standard (catalogue T l) read)
    (hx : Conforms (machine (catalogue T l)) read script X) (b z : ℕ) :
    Represents (machine (catalogue T l)) read (frameWord script b z) (Substitution.block X b z) := by sorry

theorem frame_fast (hw : Available script) (b : ℕ) (hf : Fast f) :
    WritesWord (fun x => frameWord script b (f x)) := by sorry

def permutationWord (w : Script) (q : ℕ) :=
  wheel q (frameWord w 3 q) (frameWord w 2 q)

theorem permutation_run (h : Standard (catalogue T l) read)
    (hx : Conforms (machine (catalogue T l)) read script X) (q : ℕ) :
    Represents (machine (catalogue T l)) read (permutationWord script q) (Substitution.device X T q) := by sorry

theorem permutation_write (hw : Available script) (hf : Fast f) :
    WritesWord (fun x => permutationWord script (f x)) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Menu
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shared machine for one level and all of its descendants. -/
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

def route (q : ℕ) := pathBody (guard_pos (parent q))
  (show 1≤border q * letters q from Nat.mul_pos (guard_pos _) (guard_pos _))

def fallback (q : ℕ) := Binary.callAt q.unpair.1 q.unpair.2

def localRow (T : Machine) := Roll.lookup Splice.small (Roll.table T)

def menu (T : Machine) := catalogue T [localRow T,route,fallback]

theorem menu_print (h : Printed T) : Printed (machine (menu T)) := by sorry

theorem immediate (h : Standard (menu T) read) (N n : ℕ) :
    Represents (machine (menu T)) read (atom 13 (Nat.pair N n)) (Binary.callAt N n) := by sorry

def borderWord (w : Script) (q : ℕ) :=
  let z := timestamp q
  let d := (fields z).2.2
  let v := Direct.requested z
  let N := z.unpair.1.unpair.1
  shift (header (max 1 (parent q))) (concatenate
    (invert (partWord (tag d v N) (w (d*v) v))) (atom 12 q))

def readBorder (X : Family) (q : ℕ) :=
  openFrame (guard_pos (parent q))
    (show 1≤border q * letters q from Nat.mul_pos (guard_pos _) (guard_pos _))
    (Substitution.request X (timestamp q))

theorem border_run (h : Standard (menu T) read)
    (hx : Conforms (machine (menu T)) read script X) (q : ℕ) :
    Represents (machine (menu T)) read (borderWord script q) (readBorder X q) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Pieces
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expansion of each numbered instruction and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 187000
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

def instruction (w : Script) (i q : ℕ) : Word :=
  if i=2 then invert (permutationWord w q)
  else if i=4 then invert (permutationWord w (exchanged q))
  else if i=6 then permutationWord w q
  else if i=11 then borderWord w q
  else atom 11 (Nat.pair i q)

def unitWord (w : Script) (k : ℕ) :=
  shift k.unpair.1 (instruction w k.unpair.2.unpair.1 k.unpair.2.unpair.2)

def assemble (w : Script) (rs : List ℕ) : Word :=
  fun p b => (if b then rs.reverse else rs).flatMap (fun k => unitWord w k p b)

def Quotes (U : Machine) (read : Token → List ℕ) (w : Script) (rs : List ℕ) (o : ℕ) (E : Cell) :=
  ∀ p b, Feeds U ((assemble w rs p b).flatMap read) (p+o) (directed E b)

theorem Quotes.seq (a : Quotes U read script rs o E) (c : Quotes U read script ss o F) :
    Quotes U read script (rs++ss) o (chain E F) := by sorry

theorem Quotes.nest {a b : ℕ} (h : Quotes U read script rs (a+b) E) :
    Quotes U read script rs a (leave b E) := by sorry

theorem marked (h : Represents U read (instruction script i q) E) (o : ℕ) :
    Quotes U read script [key o i q] o E := by sorry

theorem plain (h : Standard (menu T) read) (w : Script)
    {Z : Machine} (he : (Roll.table T).getD i Splice.small = Z)
    (hi : i≠2 ∧ i≠4 ∧ i≠6 ∧ i≠11) (o q : ℕ) :
    Quotes (machine (menu T)) read w [key o i q] o (Z q) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Partitions
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Composition at the two offsets of a rectangular split. -/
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

variable (hs : Standard (menu T) read)
  (hx : Conforms (machine (menu T)) read script X)
include hs hx
local notation "Runs" => Quotes (machine (menu T)) read script

theorem upper (q : ℕ) (h : Runs rs (upOffset o q) E) :
    Runs (upJobs o q rs) o
      (Branch.prepare (guard_pos (parent q)) (guard_pos (leftSize q)) (cut q) E) := by sorry

theorem child_run (q : ℕ) (h : Runs ss (downOffset o q) F) :
    Runs (([key (downOffset o q) 13 q] ++ ss) ++ [key o 14 q]) o
      (undo (Insertion.openChild (guard_pos (parent q)) (child q) (letters q) (Roll.right_pos q) F)) := by sorry

theorem lower_run_word (q : ℕ) (h : Runs ss (downOffset o q) F) :
    Runs (downJobs o q ss) o (Substitution.lower X T (timestamp q) F) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The transposition calls retain their forward and backward order. -/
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

variable (hs : Standard (menu T) read)
  (hx : Conforms (machine (menu T)) read script X)
include hs hx

theorem joined (q : ℕ) (h : Quotes (machine (menu T)) read script rs (upOffset o q) E) (g : Quotes (machine (menu T)) read script ss (downOffset o q) F) :
    Quotes (machine (menu T)) read script (rowJobs o q rs ss) o
      (Substitution.fork X T (parent q) (cut q) (Roll.span q) (timestamp q) E F) := by sorry

theorem split_run (h : Quotes (machine (menu T)) read script rs (upOffset o (row L m s w)) E)
    (g : Quotes (machine (menu T)) read script ss (downOffset o (row L m s w)) F) :
    Quotes (machine (menu T)) read script (rowJobs o (row L m s w) rs ss) o
      (Substitution.split X T L m s w (Encoding.up s 2) E F) := by sorry

theorem transpose_run (h : Quotes (machine (menu T)) read script rs o E) (q : ℕ) :
    Quotes (machine (menu T)) read script (turned o q rs) o (Substitution.orient X T q E) := by sorry

theorem turning (h : Quotes (machine (menu T)) read script rs o E) (L m A s w : ℕ) :
    Quotes (machine (menu T)) read script (visitTurn L m A s w o rs) o (Substitution.turn X T L m A s w E) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Forest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact realization of every active row plan with a substitutable child program. -/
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

variable (hs : Standard (menu T) read)
  (hx : Conforms (machine (menu T)) read script X)
include hs hx

theorem plan_run {a : ℕ} (A : ℕ) (pl : Plan (L^5) m d j s w a) (o : ℕ) :
    Quotes (machine (menu T)) read script (order L m A j [pending o s w]) o (Substitution.compile X T L m A j s w) := by sorry

theorem root_run (A : ℕ) (hu : usable L m d) :
    Quotes (machine (menu T)) read script (Roll.listing L m d A) 0 (Substitution.circuit X T L m d A) := by sorry

theorem assembled (A : ℕ) (hu : usable L m d) :
    Represents (machine (menu T)) read (assemble script (Roll.listing L m d A))
      (Substitution.circuit X T L m d A) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Codes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial time expansion of the instruction alphabet, including the timestamped cut. -/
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

open TMList (Rows)
open EffectiveLibraryBinary (nat_eq)
variable {r₁ r₂ : ℕ → Word}

theorem border_fast_word (hw : Available script) (hf : Fast f) :
    WritesWord (fun x => borderWord script (f x)) := by sorry

theorem select_word (hf : Fast f) (i : ℕ) (ha : WritesWord r₁) (hb : WritesWord r₂) :
    WritesWord (fun x => if f x=i then r₁ x else r₂ x) := by sorry

theorem instruction_fast (hw : Available script) (hf : Fast f) (hg : Fast g) :
    WritesWord (fun x => instruction script (f x) (g x)) := by sorry

theorem unit_fast (hw : Available script) (hf : Fast f) :
    WritesWord (fun x => unitWord script (f x)) := by sorry

def symbolic : Script := fun n v => atom 14 (Nat.pair n v)

theorem symbolic_fast : Available symbolic := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation of the two traversal directions at arbitrary offsets. -/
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

open TMList (Rows fast_flatMap)
variable {Y : Type} [Data Y] {off num : Y → ℕ} {flag : Y → Bool} {ls : Y → List ℕ}

theorem address_fast (hw : Available script) (hf : Fast num) (ho : Fast off) (b : Bool) :
    Fast (fun x => Rows.mk (unitWord script (num x) (off x) b)) := by sorry

theorem rows_fast (hw : Available script) (hf : Fast (fun x => Rows.mk (ls x)))
    (ho : Fast off) (b : Bool) :
    Fast (fun x => Rows.mk ((ls x).flatMap (fun k => unitWord script k (off x) b))) := by sorry

theorem assembly_fast (hw : Available script) (hf : Fast (fun x => Rows.mk (ls x))) :
    WritesWord (fun x => assemble script (ls x)) := by sorry

def layer (L m d A : ℕ) := invert (assemble symbolic (Roll.listing L m d A))

theorem layer_fast {l q r c : Y → ℕ} (hl : Small l) (hm : Small q) (hd : Small r) (ha : Small c) :
    WritesWord (fun x => layer (l x) (q x) (r x) (c x)) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end
