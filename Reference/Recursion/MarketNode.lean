import Reference.ExteriorPowers.ExteriorTintOperationPrint

-- Recursive Compiler Market Node
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physically substituted branch has three actual child charges. No term for the width of the Fourier workspace is billed as a gate. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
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

theorem fork_charge (x : Input L M u s w) (hm : (M:ℝ)≤Real.exp N)
    (q : Ledger.four T lib b₀ H (pack N L M u s w))
    (he : Paid lib E.2 J X₀ H) (hf : Paid lib F.2 j Y H)
    (hg : Paid lib (X (2*delta L u*width M u w) (width M u w)).2 l Z H) :
    let z := pack N L M u s w
    Strict.UniformStop.bothWays lib (fork X T M u w z E F)
      (J+j+ordinaryCost M N b₀+3*l) (X₀+Y+4*b₀+3*Z) H := by sorry

open Branch (Setup clocks ledger bank dimension unitCost base ordinary_bound)
variable (env : Setup V T table t K e L m d α)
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

def calls (X : Family) (L M u w : ℕ) :=
  3*(X (2*delta L u * width M u w) (width M u w)).2.length

theorem payment (X : Family) (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Paid (joinBank table (L^2)) E.2 J X₀ (peak L m d e))
    (hf : Paid (joinBank table (L^2)) F.2 j Y (peak L m d e)) :
    let z := pack (L^2) L M u s w
    Strict.UniformStop.bothWays (joinBank table (L^2)) (fork X T M u w z E F)
      (J+j+base*(M*unitCost e L)+calls X L M u w)
      (X₀+Y+4*(M*unitCost e L)) (peak L m d e) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Clip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Resolve every request to exactly the contracted capacity and width in the paper. Requests outside the contraction are filled only to make the recursive function total. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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

open Direct.Explicit
open RecursionNode (capacities requestList fourierChildren)
variable {m : ℕ} {ε : ℝ}

def active (m d n v : ℕ) : Prop := 2≤n ∧ 2*n≤m ∧ v≤d
def insert (L m d : ℕ) (X : Family) : Family :=
  fun n v => if active m d n v then X n (min d n) else Binary.callAt (L^2) n

theorem cap {F : Box} (hv : v≤d) (h : accepts F n (min d n) ε) :
    accepts F n v ε := by sorry

def supplied (X : Family) (m d : ℕ) (ε : ℝ) :=
  ∀ n, 2≤n → 2*n≤m → accepts (X n (min d n)) n (min d n) ε

theorem filled (ha : (B+1)*L≤((L^2:ℕ):ℝ)) (h : supplied X m d (tolerance B L/8)) :
    complete (insert L m d X) (tolerance B L/8) := by sorry

theorem used (hl : 100≤L) (hd : 1≤d) (hw : d≤m) (hm : m≤4^L)
    {p : ℕ × ℕ} (hp : p ∈ requestList L m d) :
    active m d p.1 p.2 := by sorry

theorem actual (hl : 100≤L) (hd : 1≤d) (hw : d≤m) (hm : m≤4^L)
    {p : ℕ × ℕ} (hp : p ∈ requestList L m d) (X : Family) :
    insert L m d X p.1 p.2 = X p.1 (min d p.1) := by sorry

theorem occurrences (hl : 100≤L) (hd : 1≤d) (hw : d≤m) (hm : m≤4^L) (X : Family) :
    (requestList L m d).map (fun p => insert L m d X p.1 p.2) =
      (fourierChildren L m d).map (fun p => X p.1 p.2) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Six
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count all six child gate lists with their actual widths. Removing just the two terminal blocks leaves the ordinary charge of the same halving machine. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

def lengths (X : Family) (p : ℕ × ℕ) := (X p.1 p.2).2.length
def total (X : Family) (L M r v : ℕ) := ((fourier L M r v).map (lengths X)).sum

theorem six (X : Family) (L M r v : ℕ) :
    total X L M r v = 3*(X (rect L M r v) v).2.length+
      3*(X (boundary L M r v) v).2.length := by sorry

theorem named (X : Family) (hd : 2≤d) (hw : 1≤w) (h : d*w ≤ M) (hm : (M:ℝ)≤Real.exp N) (v : ℕ) :
    (endcap X N d w v).2.length ≤ Lane.coefficient*M*(N+2)^5 + 3*(X (d*w) v).2.length := by sorry

theorem clipping (X : Family) (x : Input L M r v) (hm : (M:ℝ)≤Real.exp (L^2:ℕ)) (A i : ℕ) :
    let z := job L M r v A i
    (block X 3 z).2.length+(block X 2 z).2.length ≤
      2*(Lane.coefficient*M*(L^2+2)^5)+total X L M r v := by sorry

theorem net (X : Family) (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let z := job L M r v A i
    ∃ g ≤ material L M r A e + total X L M r v,
      Billed (Extended (Lock T)) (device X T z).2 g (PermutationCalls.codes L M r v A) := by sorry

theorem tariff (X : Family) (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : access V table t K)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device X T (job L M r v A i)
    let b := constant * scale M (L^2) e
    Strict.UniformStop.bothWays (joinBank table (L^2)) u
      (b + total X L M r v) (scale M (L^2) e) (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Orient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both permutation calls in each signed transposition and the final inverse share the same substituted children. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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

def portFee (X : Family) (L M r w e : ℕ) :=
  Permutation.constant*(M*L^(2*(e+8))) + total X L M r w

def siteFee (X : Family) (L M r w e : ℕ) :=
  portFee X L M w r e + portFee X L M r w e + (SignPost.cost M+SignSort.preCost M)

def orient (X : Family) (T : Machine) (q : ℕ) (E : Cell) :=
  steps q E (device X T (exchanged q)) (device X T q)

theorem orient_print (hX : printed X) (ht : Printed T) (hu : Printed U) :
    Printed (fun q => orient X T q (U q)) := by sorry

theorem site_port (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (hw : w ≤ d) (i : ℕ) :
    let z := job L M r w ⌈a⌉₊ i
    Permutation.exact_output x (device X T z) a ∧
    Paid (joinBank table (L^2)) (device X T z).2
      (portFee X L M r w e) (M*L^(2*(e+8))) (peak L M d e) := by sorry

theorem oriented (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (y : Input L M w r) (hw : w ≤ d) (hr : r ≤ d)
    (i : ℕ) (he : Enc E M w r (by have := (RowHalvingScale.data y).2.2.1; omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J k (peak L M d e)) :
    let z := orient X T (job L M r w ⌈a⌉₊ i) E
    Enc z M r w (by have := (RowHalvingScale.data x).2.2.1; omega)
      (δ+gap a L+gap a L) ∧
    bothWays (joinBank table (L^2)) z (J+siteFee X L M r w e)
      (k+2*(M*L^(2*(e+8)))) (peak L M d e) := by sorry

def close (X : Family) (T : Machine) (q : ℕ) (E : Cell) := Splice.terminal E (device X T q)

theorem close_print (hX : printed X) (ht : Printed T) (hu : Printed U) :
    Printed (fun q => close X T q (U q)) := by sorry

theorem closing (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((M*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M M w) (i : ℕ)
    (he : Enc E M M w (by have := (RowHalvingScale.data x).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J k (peak L M w e)) :
    let z := close X T (job L M M w ⌈a⌉₊ i) E
    (∃ hw : RectRegisters.W M ≤ z.1,
      Direct.Explicit.Restricted.Action (F:=directed z true) w hw (δ+gap a L)) ∧
    bothWays (joinBank table (L^2)) z (J+portFee X L M M w e)
      (k+M*L^(2*(e+8))) (peak L M w e) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At every step the terminal branch stays direct. Every internal node uses the same supplied Fourier family for signed permutations and row cuts. -/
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

def debit (X : Family) (L m : ℕ) (xs : List Site) :=
  ((xs.flatMap (Site.requests L m)).map (lengths X)).sum

theorem debit_append (L m : ℕ) (xs ys : List Site) :
    debit X L m (xs++ys) = debit X L m xs + debit X L m ys := by sorry

def sameChild (X : Family) (d : ℕ) :=
  ∀ n v w, v≤d → w≤d → X n v = X n w

theorem common (L m d : ℕ) (X : Family) : sameChild (insert L m d X) d := by sorry

theorem debit_row (hc : sameChild X d) (L m u s w : ℕ) (hw : w≤d) :
    debit X L m [.extend u s w] = calls X L (min m (s*w)) u w := by sorry

theorem debit_perm (L m u w : ℕ) (b : Bool) :
    debit X L m [.perm u w b] = total X L (min m (u*w)) u w := by sorry

theorem debit_turn (h : r<w) (L m : ℕ) :
    debit X L m (convertPair r w) =
      total X L (min m (r*w)) w r + total X L (min m (r*w)) r w := by sorry

def turn (X : Family) (T : Machine) (L m A s w : ℕ) (E : Cell) :=
  if s<w then orient X T (job L (min m (s*w)) s w A 0) E else E

def split (X : Family) (T : Machine) (L m s w u : ℕ) (E F : Cell) :=
  let M := min m (s*w)
  fork X T M u w (InteractionLayerNext.Rows.pack (L^2) L M u s w) E F

def compile (X : Family) (T : Machine) (L m A : ℕ) : ℕ → ℕ → ℕ → Cell :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → Cell) (fun _ _ => ⟨0,[]⟩) fun _ recCall s w =>
    if s ≤ (L^5)^2 then Splice.leaf (job L (min m (s*w)) s w A 0)
    else
      let u := up s 2
      let p := s-u+2*up u (L^5)
      let v := width (min m (s*w)) u w
      let E := recCall (max u w) (min u w)
      let F := recCall (max p v) (min p v)
      split X T L m s w u (turn X T L m A u w E) (turn X T L m A p v F)

def circuit (X : Family) (T : Machine) (L m w A : ℕ) :=
  let z := job L m m w A 0
  if m ≤ (L^5)^4 then directed (Splice.small z) true
  else close X T z (compile X T L m A (12*L) m w)

def bill (X : Family) (L m D : ℕ) (xs : List Site) := load m xs*D+debit X L m xs

def Issued (X : Family) (lib : Library) (L m D : ℕ) (H : ℝ) (xs : List Site) (E : Cell) :=
  Paid lib E.2 (bill X L m D xs) (load m xs*D) H

def Sound (X : Family) (lib : Library) (L m D : ℕ) (H α : ℝ) (xs : List Site) (E : Cell) (s w : ℕ) :=
  Issued X lib L m D H xs E ∧ ∃ (hs : 1≤s) (δ : ℝ), 0≤δ ∧ δ≤fee L m α xs ∧
    Enc E (min m (s*w)) s w hs δ

theorem bill_append (L m D : ℕ) (xs ys : List Site) :
    bill X L m D (xs++ys) = bill X L m D xs + bill X L m D ys := by sorry

theorem relaxation {x y : ℕ} (h : Paid lib E.2 x y H)
    (hx : x ≤ bill X L m D xs) (hy : y ≤ load m xs*D) :
    Issued X lib L m D H xs E := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Costs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Combine the true lists of direct children with the tensor payment. Signed transpositions use both permutation bills. -/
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

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include pr

theorem signed (h : s<w) (hn : 1≤m) (hm : m≤4^L) (hl : 100≤L)
    (ha : 1≤s) :
    siteFee X L (min m (s*w)) s w e ≤ bill X L m D (convertPair s w) := by sorry

theorem root_cost (hm : 1≤w) (m : ℕ) :
    portFee X L m m w e ≤ bill X L m D [.perm m w true] := by sorry

include env

theorem leaf_ok (hq : Site.leaf s w ∈ RecursionNode.program L m d) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α [.leaf s w]
      (Splice.leaf (job L (min m (s*w)) s w ⌈α⌉₊ 0)) s w := by sorry

theorem split_paid (hc : sameChild X d) (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Issued X (joinBank table (L^2)) L m D (peak L m d e) xs E)
    (b : Issued X (joinBank table (L^2)) L m D (peak L m d e) ys F) :
    Issued X (joinBank table (L^2)) L m D (peak L m d e)
      (xs++[.extend u s w]++ys) (split X T L m s w u E F) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Induct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two levels of accuracy account separately for real and rounded exponents. The induction uses actual gates at every conversion and row site. -/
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

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
  (hX : complete X (tolerance α L/8) ∧ complete X (tolerance ⌈α⌉₊ L/8) ∧ sameChild X d)
include env hX

theorem flip (x : RowHalvingScale.Input L M s w) (y : RowHalvingScale.Input L M w s)
    (hw : w≤d) (hs : s≤w) (hm : M≤m)
    (he : Enc E M w s (by have := (RowHalvingScale.data y).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 j k (peak L m d e)) :
    let z := orient X T (job L M s w ⌈α⌉₊ 0) E
    Enc z M s w (by have := (RowHalvingScale.data x).2.2.1;omega) (δ+gap α L+gap α L) ∧
    bothWays (joinBank table (L^2)) z (j+siteFee X L M s w e)
      (k+2*(M*unitCost e L)) (peak L m d e) := by sorry

include pr

theorem split_ok (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Sound X (joinBank table (L^2)) L m D (peak L m d e) α xs E u w)
    (b : Sound X (joinBank table (L^2)) L m D (peak L m d e) α ys F
      (RowRecursionPrice.rows L u s) (width (min m (s*w)) u w)) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α
      (xs++[.extend u s w]++ys) (split X T L m s w u E F) s w := by sorry

theorem turn_ok (hv : ∀ q ∈ convertPair s w, Site.Valid L m d q)
    (ha : Sound X (joinBank table (L^2)) L m D (peak L m d e) α xs E (max s w) (min s w)) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α (xs++convertPair s w)
      (turn X T L m ⌈α⌉₊ s w E) s w := by sorry

theorem induction_tree (plan : Plan (L^5) m d j s v B)
    (mem : ∀ q ∈ sites L m j s v, q ∈ RecursionNode.program L m d) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α (sites L m j s v)
      (compile X T L m ⌈α⌉₊ j s v) s v := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Boundary cases and the final signed permutation for a root with the supplied subroutines. -/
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

def Result (X : Family) (lib : Library) (L m d D : ℕ) (H α : ℝ) (E : Cell) :=
  let xs := RecursionNode.program L m d
  Issued X lib L m D H xs E ∧
  ∃ ht : RectRegisters.W m ≤ E.1,
    Direct.Explicit.Restricted.Action (F:=directed E true) d ht (fee L m α xs)

theorem bill_inverse (h : E.2.length ≤ bill X L m D xs) :
    Issued X lib L m D H xs (directed E true) := by sorry

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem small_root (h : m ≤ (L^5)^4) :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by sorry

variable (hX : complete X (tolerance α L/8) ∧ complete X (tolerance ⌈α⌉₊ L/8) ∧ sameChild X d)
include hX

theorem large_root (h : (L^5)^4 < m) :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by sorry

theorem root :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Invoke
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Contraction with multiplicity and exact accounting for the substitution by capacity. No Fourier child outside the shrinking list is needed. -/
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

open RecursionNode (fourierChildren requestList schedule valid_children)
open Direct.Explicit

def volume (X : Family) (L m d : ℕ) := ((fourierChildren L m d).map (lengths X)).sum

theorem volume_eq (hl : 100≤L) (hd : 1≤d) (hw : d≤m) (hm : m≤4^L) (X : Family) :
    volume X L m d = debit (insert L m d X) L m (RecursionNode.program L m d) := by sorry

def charge (X : Family) (T : Machine) (table : ℕ → ℕ → ℕ → Library) (e P g L m d : ℕ) (α : ℝ) :=
  let z := circuit (insert L m d X) T L m d ⌈α+4⌉₊
  let b := P*m*L^g
  let req := fourierChildren L m d
  Inverse z m d (gap α L) ∧
    bothWays (joinBank table (L^2)) z (b+volume X L m d) b (peak L m d e) ∧
    (∀ x ∈ req, 2≤x.1 ∧ x.1<m ∧ 1≤x.2 ∧ x.2=min d x.1) ∧
    req.length = (requestList L m d).length ∧ 2*(req.map Prod.fst).sum≤m

theorem strengthen (ha : 0<α) (hl : 1≤L) {β : ℝ} (hβ : β ≤ α+5) :
    gap (α+9) L ≤ tolerance β L/8 := by sorry

theorem supply (env : Setup V T table t K e L m d (α+4)) (ha : 0<α)
    (hX : supplied X m d (gap (α+9) L)) :
    complete (insert L m d X) (tolerance (α+4) L/8) ∧
      complete (insert L m d X) (tolerance ⌈α+4⌉₊ L/8) ∧ sameChild (insert L m d X) d := by sorry

theorem invoke (env : Setup V T table t K e L m d (α+4)) (ha : 0<α)
    (hc : Splice.cheap C c) (h : 10≤c) (hX : supplied X m d (gap (α+9) L)) :
    charge X T table e (5185*multiplier C) (degree e c+2) L m d α := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Depth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary precision controls all recursion levels. Each depth consumes nine units of error exponent and every genuine child has at most half the capacity. -/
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

open Direct.Explicit
open RecursionNode (fourierChildren)

def enough (K L j : ℕ) (α : ℝ) :=
  K≤L ∧ 2000+64*(α+9*j)≤(L:ℝ)

theorem here (h : enough K L j α) (ha : 0<α) : Tree.threshold K α ≤ L := by sorry

theorem descend (h : enough K L (j+1) α) : enough K L j (α+9) := by sorry

def body (T : Machine) (L : ℕ) (α : ℝ) (X : Family) (m d : ℕ) :=
  circuit (insert L m d X) T L m d ⌈α+4⌉₊

def forward (T : Machine) (L : ℕ) : ℕ → ℝ → Family :=
  Nat.rec (motive:=fun _ => ℝ → Family) (fun _ n _ => Binary.callAt (L^2) n)
    fun _ recCall α m d => directed (body T L α (recCall (α+9)) m d) true

theorem base (h : enough K L 0 α) (ha : 0<α) (n v : ℕ) :
    accepts (forward T L 0 α n v) n v (gap α L) := by sorry

theorem descendants (hm : m≤2^(j+1)) (hd : 1≤d)
    (h : ∀ {n v : ℕ}, n≤2^j → 1≤v → v≤n → accepts (X n v) n v δ) : supplied X m d δ := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end
