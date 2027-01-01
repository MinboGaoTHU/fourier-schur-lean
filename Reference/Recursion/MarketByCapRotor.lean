import Reference.ExteriorPowers.ExteriorFlowDockCode
import Reference.RowOperations.RowCircuitGeneratorInput

-- Recursive Compiler Market By Cap Rotor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The permutation uses exactly the same tickets and changes of basis at this capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

theorem equipped (h : InstalledAt V table t L M)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    PermutationCalls.regular V (joinBank table (L^2)) t L M r v A := by sorry

theorem device_maps (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ)
    (hf : complete X (tolerance A L/8)) :
    let u := device X T (job L M r v A i)
    ∀ y : InitLaunch.Domain M r v,
      let a := InitWires.src y.val
      let b := permuted (RowHalvingScale.data x).2.2.1 y
      let err := Real.exp (-(A:ℝ)*L)
      Maps u a b err ∧ Maps (Insertion.undo u) b a err := by sorry

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

theorem tariff (X : Family) (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device X T (job L M r v A i)
    let b := constant * scale M (L^2) e
    Strict.UniformStop.bothWays (joinBank table (L^2)) u
      (b + total X L M r v) (scale M (L^2) e) (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Symbols
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary construction of serial, shifted and reversed instruction words. -/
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
open TMList (Rows)
open RecursionNodePrint (append_fast single_fast)
variable {α : Type} [Data α] {u v : α → Word}
variable {z o i : α → ℕ} {r : α → Bool}

def WritesWord (u : α → Word) :=
  ∀ {o : α → ℕ} {b : α → Bool}, Fast o → Fast b →
    Fast (fun x => Rows.mk (u x (o x) (b x)))

theorem literal (hi : Fast i) (hz : Fast z) :
    WritesWord (fun x => atom (i x) (z x)) := by sorry

theorem WritesWord.chain (h : WritesWord u) (g : WritesWord v) :
    WritesWord (fun x => concatenate (u x) (v x)) := by sorry

theorem WritesWord.leave (h : WritesWord u) (hz : Fast z) :
    WritesWord (fun x => shift (z x) (u x)) := by sorry

theorem WritesWord.adjoint (h : WritesWord u) :
    WritesWord (fun x => invert (u x)) := by sorry

theorem WritesWord.by_flag (hr : Fast r) (h : WritesWord u) (g : WritesWord v) :
    WritesWord (fun x => if r x then u x else v x) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Length
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Geometric bound for the emitted word, counting all repeated invocations. -/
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

open RecursionNode (fourierChildren charges Weighted)
variable {P g : ℕ}

theorem length_induction {z S Z : ℝ}
    (h : Device T table K e P g) (ha : 0<α) (hl : enough K L j α)
    (hm : m≤2^j) (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L)
    (hp : 0≤z) (hz : 0≤Z)
    (hb : Weighted (joinBank table (L^2)) (charges z Z)) (hS : peak L m d e≤S) :
    (forward T L j α m d).2.length ≤ 2*(P*L^g*(1+⌈S^z*Z⌉₊))*m := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Orient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One active bank suffices to turn a tableau or close the inverse Fourier circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InteractionLayerNext (chain_printed)
open InteractionLayerNext.Rows (directed)
open SignedTransposition (exchanged exchanged_fast exchanged_job steps)
open Strict.UniformStop (bothWays dual)
open Splice (peak raise_peak peak_bound steps_paid gap terminal terminal_action)
open Permutation (start)
variable {E : Cell} {U : Machine} {a δ : ℝ} {J k : ℕ}

theorem site_port (ht : Printed T) (ho : Ordered V T t K e) (h : InstalledAt V table t L M)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (hw : w ≤ d) (i : ℕ) :
    let z := job L M r w ⌈a⌉₊ i
    Permutation.exact_output x (device X T z) a ∧
    Paid (joinBank table (L^2)) (device X T z).2
      (portFee X L M r w e) (M*L^(2*(e+8))) (peak L M d e) := by sorry

theorem closing (ht : Printed T) (ho : Ordered V T t K e) (h : InstalledAt V table t L M)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((M*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M M w) (i : ℕ)
    (he : Enc E M M w (by have := (RowHalvingScale.data x).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J k (peak L M w e)) :
    let z := close X T (job L M M w ⌈a⌉₊ i) E
    (∃ hw : RectRegisters.W M ≤ z.1,
      Direct.Explicit.Restricted.Action (F:=directed z true) w hw (δ+gap a L)) ∧
    bothWays (joinBank table (L^2)) z (J+portFee X L M M w e)
      (k+M*L^(2*(e+8))) (peak L M w e) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Decoder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One finite dispatch table for ordinary jobs and adjoints under arbitrary wire offsets. -/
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
open Roll (Feeds dispatch lookup key)
open RowHalvingPrint (binaryPair_fast)

def machine (l : List Machine) :=
  let Z := lookup Splice.small l
  dispatch Splice.small [Z,fun i => undo (Z i)]

def slot (s : Token) := key s.2.1 (if s.1 then 1 else 0) (Nat.pair s.2.2.1 s.2.2.2)

theorem machine_print {l : List Machine} (hl : ∀ V ∈ l, Printed V) : Printed (machine l) := by sorry

theorem slot_fast : Fast slot := by sorry

theorem primitive {l : List Machine} (hi : l.getD i Splice.small = U) (q : ℕ)
    {read : Token → List ℕ} (hs : ∀ o b, read (b,o,i,q) = [slot (b,o,i,q)]) :
    Represents (machine l) read (atom i q) (U q) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The three placements of a recursive Fourier word inside one rectangular encoder. -/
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
open Direct.Explicit
open InteractionLayerNext.Order (wordSize)
open RecursiveTransform.Front (ordinary)
variable {read : Token → List ℕ} {a b c d' u : Word}

def applyWord (n d : ℕ) (a u : Word) :=
  concatenate a (shift (SchurVariable.u n) (shift (Lane.keySize n d) u))

def bundleWord (n d : ℕ) (b c d' u : Word) :=
  let w := shift (wordSize n d) u
  concatenate (concatenate (concatenate b (shift (RectRegisters.W n) (invert u))) c)
    (concatenate (concatenate (shift (RectRegisters.W n) w) d') (invert w))

def rectangleWord (n d : ℕ) (a b c d' u : Word) :=
  bundleWord n d b c d' (applyWord n d a u)

theorem represents_cell (hn : 2≤n) (hd : 2≤d) (N v : ℕ)
    (ha : Represents T read a (ordinary hn hd (Lane.denominator N)))
    (hb : Represents T read b (Lane.pieces hn d v N).init)
    (hc : Represents T read c (Lane.pieces hn d v N).middle)
    (hd' : Represents T read d' (Lane.pieces hn d v N).swap)
    (hu : Represents T read u F) :
    Represents T read (rectangleWord n d a b c d' u) (cell hn hd v N F) := by sorry

variable {a' b' c' d₀ u' : ℕ → Word}

theorem rectangle_write (hn : Fast f) (hd : Fast g)
    (ha : WritesWord a') (hb : WritesWord b') (hc : WritesWord c')
    (hd' : WritesWord d₀) (hu : WritesWord u') :
    WritesWord (fun q => rectangleWord (f q) (g q) (a' q) (b' q) (c' q) (d₀ q) (u' q)) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Poly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Absorb the integer rounding and physical padding into one power of the clock. -/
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

open Recursion (weight radius_nonneg radius_one)
variable {z : ℝ} {P g r : ℕ}

def costPower (e g r : ℕ) (z : ℝ) := g+3+((2*e+1)*⌈z⌉₊+r)

theorem redress (hp : 0≤z) (hd : 1≤d) (hw : d≤m) (hl : 6≤L) :
    (peak L m d e)^z * (L:ℝ)^r ≤
    Recursion.radius m d ^ z * (L:ℝ)^((2*e+1)*⌈z⌉₊+r) := by sorry

theorem cost_pay (hp : 0≤z) (hd : 1≤d) (hw : d≤m) (hl : 6≤L) (hP : P≤L) :
    ((2*(P*L^g*(1+⌈(peak L m d e)^z*(L:ℝ)^r⌉₊))*m:ℕ):ℝ) ≤
      weight z m d * (L:ℝ)^(costPower e g r z) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Node
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Supply row extensions at the requested capacity. The three physical child calls and both directions use the same list of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare prepare_charge ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

open Branch (unitCost base ordinary_bound)
variable (env : Context V T table t K e L m d α)
include env

theorem internal (hX : complete X (tolerance α L/8)) (x : Input L M u s w) (h : M≤m) (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork X T M u w (pack (L^2) L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by sorry

theorem payment (X : Family) (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Paid (joinBank table (L^2)) E.2 J X₀ (peak L m d e))
    (hf : Paid (joinBank table (L^2)) F.2 j Y (peak L m d e)) :
    let z := pack (L^2) L M u s w
    Strict.UniformStop.bothWays (joinBank table (L^2)) (fork X T M u w z E F)
      (J+j+Branch.base*(M*unitCost e L)+calls X L M u w)
      (X₀+Y+4*(M*unitCost e L)) (peak L m d e) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Encoders
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Four concrete generated services suffice for all nonrecursive pieces of the rectangular encoder. -/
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
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
open RecursiveTransform.Front (ordinary ordinary_print)

def tag (d v N : ℕ) := Nat.pair v (Lane.address (d*v) d N)
def depthAt (q : ℕ) := Lane.measure q.unpair.2
def count (q : ℕ) := Lane.sizeN q.unpair.2
def scale (q : ℕ) := Lane.sizeD q.unpair.2

theorem tag_fast {w : ℕ → ℕ} (hd : Fast f) (hv : Fast g) (hn : Small w) :
    Fast (fun x => tag (f x) (g x) (w x)) := by sorry

theorem count_fast : Fast count := by sorry

theorem scale_fast : Fast scale := by sorry

theorem precision_small : Small depthAt := by sorry

theorem large (q : ℕ) : 2≤count q := by sorry

theorem wide (q : ℕ) : 2≤scale q := by sorry

theorem positive (q : ℕ) : 1≤count q := by sorry

def parts (q : ℕ) := Lane.pieces (large q) (scale q) q.unpair.1 (depthAt q)
def columns (q : ℕ) := ordinary (large q) (wide q) (Lane.denominator (depthAt q))

def encoders : List Machine :=
  [columns,fun q => (parts q).init,fun q => (parts q).middle,fun q => (parts q).swap]

theorem encoder_print : ∀ U ∈ encoders, Printed U := by sorry

def partWord (q : ℕ) (u : Word) :=
  rectangleWord (count q) (scale q) (atom 0 q) (atom 1 q) (atom 2 q) (atom 3 q) u

theorem part_write {u : ℕ → Word} (hf : Fast f) (hu : WritesWord u) :
    WritesWord (fun x => partWord (f x) (u x)) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Run the actual forward circuit at the binary public precision, including integer ceilings. -/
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

open RowCircuitGenerator (clock depth ticks valid natural eps logSize factor)
open FourierSchur.Uniform (Instance)
open Recursion (weight)
open RecursionNode (Weighted charges)
variable {x : Instance} {P g r : ℕ} {z : ℝ}

def selected (T : Machine) (K : ℕ) (x : Instance) :=
  forward T (clock K x) (depth K x) 1 (natural x) (RowCircuitGenerator.width x)

def budget (K P : ℕ) := max 100 (max K P)

theorem adjusted {U : ℕ} (h : U=budget K P) (hx : valid x) :
    enough K (clock U x) (depth U x) 1 ∧ x.1 ≤ 2^depth U x ∧
    (x.1:ℝ) ≤ Real.exp (clock U x) ∧ gap 1 (clock U x) ≤ eps x ∧
    100≤clock U x ∧ P≤clock U x := by sorry

theorem paid_selected (hp : 0≤z) (h : Device T table K e P g)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges z ((L:ℝ)^r)))
    (hx : valid x) :
    let U := budget K P
    let C := selected T U x
    accepts C x.1 (RowCircuitGenerator.width x) (eps x) ∧
    (C.2.length:ℝ) ≤ weight z x.1 x.2.1 * (clock U x:ℝ)^(costPower e g r z) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Costs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Costs at the leaves and at the row split with the available local installations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable (env : Context V T table t K e L m d α) (pr : Rate C c e L D)
include pr
include env

theorem leaf_ok (hq : Site.leaf s w ∈ RecursionNode.program L m d) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α [.leaf s w]
      (Splice.leaf (job L (min m (s*w)) s w ⌈α⌉₊ 0)) s w := by sorry

theorem split_paid (hc : sameChild X d) (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Issued X (joinBank table (L^2)) L m D (peak L m d e) xs E)
    (b : Issued X (joinBank table (L^2)) L m D (peak L m d e) ys F) :
    Issued X (joinBank table (L^2)) L m D (peak L m d e)
      (xs++[.extend u s w]++ys) (split X T L m s w u E F) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decoding the same three child appearances, two reversed, in a fixed service table. -/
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
open Direct.Explicit
variable {l : List Machine} {read : Token → List ℕ} {u : Word}

def Standard (l : List Machine) (read : Token → List ℕ) :=
  ∀ q i o b, i<l.length → read (b,o,i,q) = [slot (b,o,i,q)]

theorem first_four {U : Machine} (h : Standard (encoders++l) read)
    (q : ℕ) (hi : i<4) (he : encoders.getD i Splice.small = U) :
    Represents (machine (encoders++l)) read (atom i q) (U q) := by sorry

theorem decoded (h : Standard (encoders++l) read) (q : ℕ)
    (hu : Represents (machine (encoders++l)) read u F) :
    Represents (machine (encoders++l)) read (partWord q u)
      (cell (large q) (wide q) q.unpair.1 (depthAt q) F) := by sorry

theorem at_tag (h : Standard (encoders++l) read) (d v N : ℕ)
    (hu : Represents (machine (encoders++l)) read u (X (d*v) v)) :
    Represents (machine (encoders++l)) read (partWord (tag d v N) u) (rectangle X N d v) := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Padded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print the full output register on every input and pay for traversal by cancelling gates. -/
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

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (natural valid eps padding padding_size padding_run cost)
open SmallCycleControl (registers)
open SchurSlice (W)
open Recursion (weight)
open TMList (Rows)
open SKInput (Slot description)
variable {x : Instance} {M₀ : Instance → Box} {plan : Instance → List ℕ}

def spare (M₀ : Instance → Box) (x : Instance) := (M₀ x).1 + registers 0
abbrev span (M₀ : Instance → Box) (x : Instance) := W x.1 + spare M₀ x

theorem pad_fit (M₀ : Instance → Box) (x : Instance) :
    registers 0 ≤ span M₀ x := by sorry

theorem source_fit (M₀ : Instance → Box) (x : Instance) :
    (M₀ x).1 ≤ span M₀ x := by sorry

def release (M₀ : Instance → Box) (x : Instance) : Circuit (span M₀ x) :=
  padding (pad_fit M₀ x) (natural x) ++ widen (source_fit M₀ x) (M₀ x).2

theorem release_length (M₀ : Instance → Box) (x : Instance) :
    (release M₀ x).length = 2*natural x + (M₀ x).2.length := by sorry

theorem release_action (hx : valid x) (hc : accepts (M₀ x) x.1 (RowCircuitGenerator.width x) (eps x))
    (u v : Space (W x.1)) (hu : (GateBounds.narrow Main.data x.1 x.2.1).valid u v) (hn : ‖u‖=1) :
    ‖run (release M₀ x) (clean _ (spare M₀ x) u) - clean _ (spare M₀ x) v‖ ≤ eps x := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end
