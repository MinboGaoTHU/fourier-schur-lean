import Reference.CircuitAssembly.Ticket
import Reference.CircuitAssembly.Budget
import Reference.Workspace.Core
import Reference.Recursion.TapePrice
import Reference.ExteriorPowers.ExteriorTintOperationPrint
import Reference.Recursion.BranchOut
import Reference.Recursion.MarketByCapInduct
import Reference.Recursion.MarketNode

-- Main Install Recursive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Replace the four children by a generated narrow family. The only
bounds imposed on that family refer to its own size and precision.
All parent address bounds and polynomial changes are derived here. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.MainInstall.Recursive
open Model Model.Generation EffectiveLibraryBits OriginalAlphabet
open PulseSlot.Variable.Physical.Digit.Unified (Published poolWith growthRate)
open SmallUniform (pvParameter pvOpen)
open SchurSlice (W)
open FourierSchur.Uniform (params)
open MainTensor (narrowAt Shears target_large child_range)
open ClockLift.Request (capacity)
open Tensor (quota radius)
open Ticket (spacing Tariff rescale)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {P Q : Polynomial ℕ} {S : ℕ → ℕ} {p τ A a X : ℝ} {m w : ℕ}

structure Narrow (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (P : Polynomial ℕ) : Prop where
  width : Fast (fun y => B (pvOpen y))
  prints : Uniform params (fun x => W x.1+B x) U
  valid : ∀ i q : ℕ, 2 ≤ i → 10 ≤ q → narrowAt i (U (i,i,q)) (1/(q:ℝ))
  tape : ∀ i q : ℕ, 2 ≤ i → 10 ≤ q → B (i,i,q) ≤ i*P.eval (Nat.clog 2 (2*i*q))

theorem low (S : ℕ → ℕ) (z d : ℕ) : 10 ≤ 3*quota S z d := by sorry

theorem Narrow.requests (h : Narrow U P) (S : ℕ → ℕ) : Requests U S := by sorry

theorem Narrow.fit (h : Narrow U P) (S : ℕ → ℕ) :
    ∀ z d i, Called S z i → B (slot S z d i) ≤ (capacity z)^2*(rescale P).eval (radius z d) := by sorry

theorem Narrow.replace (h : Narrow U P) (F : Shears τ) (D : MainCount.Driver)
    (hF : F.Compact D) (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    Family.Provides F D U S A r a := by sorry

theorem Narrow.step (h : Narrow U P) (F : Shears (2+p)) (D : MainCount.Driver)
    (hF : F.Compact D) (hq : Tariff F D 1 10 growthRate Q)
    (hm : 2 ≤ m) (hw : 1 ≤ w) (hx : 1 < X) :
    Family.Stage F D U Q m w X := by sorry

def Rate (p : ℝ) (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (Q : Polynomial ℕ) :=
  ∀ i q : ℕ, 2 ≤ i → 10 ≤ q →
    ((B (i,i,q) + (U (i,i,q)).length:ℕ):ℝ) ≤
      Recursion.weight p i i * ((Q.eval (Nat.clog 2 (2*i*q)):ℕ):ℝ)

theorem Rate.bound (hg : Rate p U Q) (hp : 0 < p) (hp' : p ≤ 1) (S : ℕ → ℕ) :
    ∀ z d, capacity z ≤ 2^d → ∀ i, Called S z i →
      B (slot S z d i) + (U (slot S z d i)).length ≤ (capacity z)^3*(rescale Q).eval d := by sorry

theorem Narrow.publish (h : Narrow U P) (hg : Rate p U Q)
    (hp : 0 < p) (hp' : p ≤ 1) (F : Shears τ) (D : MainCount.Driver) (hF : F.Compact D)
    (hτ : Rank.omega < τ) (ht : τ ≤ 3) (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ T V G R, Published A r a V G R
      (poolWith (engine:=installed F D U hs h.width h.prints (h.requests S) T) A r a) := by sorry

end FourierSchur.MainInstall.Recursive

end
end

-- Main Install Exit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both charges and the clean action belong to one generated gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainInstall.Recursive
open Model EffectiveLibraryBits
open SmallUniform (pvOpen targetCost)
open FourierSchur.Uniform (Instance params)
open Recursion (weight)
open SchurSlice (W)

def Output (p : ℝ) : Prop :=
  ∃ (B : Instance → ℕ) (U : ∀ x : Instance, Circuit (W x.1+B x)) (P : Polynomial ℕ) (J c : ℝ),
    0 < J ∧ 0 < c ∧ Fast (fun y => B (pvOpen y)) ∧ Generation.Uniform params _ U ∧
    ∀ i q : ℕ, 2 ≤ i → 10 ≤ q →
      let x : Instance := (i,i,q)
      MainTensor.narrowAt i (U x) (1/(q:ℝ)) ∧ B x ≤ i * P.eval (Nat.clog 2 (2*i*q)) ∧
      ((U x).length:ℝ) ≤ targetCost (weight p) J c x

theorem Output.finish {p : ℝ} (h : Output p) (hp : 0 < p) :
    ∃ (B : Instance → ℕ) (U : ∀ x : Instance, Circuit (W x.1+B x)) (P Q : Polynomial ℕ),
      Narrow U P ∧ Rate p U Q := by sorry

end FourierSchur.MainInstall.Recursive

end
end

-- Recursive Compiler Tensor Four
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each of the four slot calls costs its printed width in either direction. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open MainTensor.Live (Active liveCost billed_active)
open TransformReduction (Machine)
open InteractionLayerNext (chain Trace)
open InteractionLayerNext.Rows (directed)
open RowEncoding (Lock)
variable {T V : Machine} {J J' K K' n m : ℕ} {x y : Cell} {c f : Circuit n}
open InteractionLayerNext.Rows (execute)

def cellLine (T : Machine) (B : ℕ) (c : Cell) := c.1 ≤ B ∧ Cost T c.2 B

def four (T : Machine) (B z : ℕ) :=
  cellLine T B (execute T 0 z) ∧ cellLine T B (execute T 1 z) ∧
  cellLine T B (execute T 2 z) ∧ cellLine T B (execute T 3 z)

theorem line_of_execute (i z : ℕ) (h : (execute T i z).1 ≤ K) : cellLine T K (execute T i z) := by sorry

theorem narrow_four {lib : Library} {H : ℝ} {z : ℕ} (h : Ledger.four T lib K H z) : four T K z := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Pass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bounds for the register permutations around the ordered slots. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical RowExtensionPrinter
open InteractionLayerNext (chain chain_length)
open InteractionLayerNext.Rows (execute pack)
open RowRecursionPrice (Input width retained delta)
open TransformReduction (Machine)
variable {M r d c v B L u s w N : ℕ} {lib : Library} {H : ℝ} {T : Machine}

open Ledger (routes tail_routes)

theorem tail_pay (hm : 1≤M) (hs : r+c≤2*M) {a b : Cell}
    (ha : cellLine T B a) (hb : cellLine T B b) :
    Cost T (Tail.suffix hm hs a b).2 (AppendRoute.fee M+2*B) := by sorry

theorem last_pair (x : Input L M u s w) (h : four T B (pack N L M u s w)) :
    Cost T (Tail.printer T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) := by sorry

theorem pass_pay (hm : 1≤M) (hn : r+d≤2*M) (hv : v≤M) {a b : Cell}
    (ha : cellLine T B a) (hb : cellLine T B b) :
    Cost T (pass hm hn v a b).2 (AppendRoute.fee M+2*B) := by sorry

theorem first_pair (x : Input L M u s w) (h : four T B (pack N L M u s w)) :
    Cost T (binaryPass T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Insert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single occupied row in a rectangular splitting step. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical
open InteractionLayerNext (chain chain_length)
open RowExtensionPrinter.Stage (header)
open Insertion (openFrame openChild pathBody link merge)
open RowRecursionPrice (Input width retained delta)
open InteractionLayerNext.Rows (pack)
open TransformReduction (Machine)
variable {M n r d h c v J K j k L u s w N : ℕ} {lib : Library}
  {H : ℝ} {x E F : Cell} {T : Machine}

open Ledger (empty)

theorem frame (hm : 1≤M) (hn : 1≤n) (p : Cost T x.2 J) :
    Cost T (openFrame hm hn x).2 (J+(pathBody hm hn).2.length) := by sorry

theorem child (hm : 1≤M) (ha : 1≤RowRecursionChild.cap M c v) (p : Cost T x.2 J) :
    Cost T (openChild hm c v ha x).2
      ((Direct.shrink hm c v).2.length+(J+(pathBody hm ha).2.length)) := by sorry

theorem insertion (hm : 1≤M) (hc : d+h≤2*M) (ha : 1≤RowRecursionChild.cap M (d+h) v)
    (hb : 1≤d*v) (hv : d*v≤M) (r : ℕ) (e : Cost T E.2 J) (f : Cost T F.2 j) :
    Cost T (link hm r d h v ha hb E F).2 (AppendRoute.fee M+J+j) := by sorry

theorem linear (x : Input L M u s w) (p : four T J (pack N L M u s w))
    (E F : Machine) (e : Cost T (E (pack N L M u s w)).2 j)
    (f : Cost T (F (pack N L M u s w)).2 k ) :
    let z := pack N L M u s w
    Cost T (Insertion.program T E F z).2 (3*AppendRoute.fee M+4*J+j+k) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Triple
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge each of the three recursive transforms in a rectangle by the labels it uses. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model SmallUniform A2TM
open EffectiveLibraryBits hiding pack
open InteractionLayerNext (Printed PortAction chain chain_action chain_printed)
open InteractionLayerNext.Rows (directed pack)
open RowRecursionPrice (Input width delta tolerance)
open TransformReduction (Machine)
open QueryPhysical (Library)
open RecursiveTransform.Front (ordinary ordinary_print ordinary_actual ordinary_fee)
open Direct (Enc)
open Direct.Explicit
open Direct.Explicit.Lane
open RectRegisters (Item)
open NandCompiler (ket)
variable {L M N m n w v r d s u K J : ℕ} {A H : ℝ} {lib : Library}
variable {E F : Box} {T V : Machine} {f g l y : ℕ → ℕ}

theorem bundle_paid (n d : ℕ) (p : Lane.Pieces) (S : Box)
    (u : Cost T S.2 J) :
    Cost T (Lane.bundle n d p S).2 (Lane.fixed p + 3*J) := by sorry

theorem entry_paid (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N) (hs : d≤n)
    (p : Cost T F.2 J) :
    Cost T (Substitution.entry hn hd N F).2 (163000000*(4*6^4*n*(N+1)^5)+J) := by sorry

theorem cell_paid (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ)≤Real.exp N) (p : Cost T F.2 J) :
    Cost T (Substitution.cell hn hd v N F).2 (Lane.coefficient*n*(N+2)^5+3*J) := by sorry

open Substitution (Family)
variable {X : Family}

theorem full_bill (hd : 2≤d) (hv : 1≤v) (hx : d*v ≤ M) (hm : (M:ℝ)≤Real.exp N)
    (p : Cost T (X (d*v) v).2 J) :
    Cost T (Substitution.rectangle X N d v).2 (Lane.coefficient*M*(N+2)^5+3*J) := by sorry

theorem request_bill (x : Input L M r s w) (hm : (M:ℝ)≤Real.exp N)
    (p : Cost T (X (2*delta L r*width M r w) (width M r w)).2 J) :
    Cost T (Substitution.request X (pack N L M r s w)).2 (Lane.coefficient*M*(N+2)^5+3*J) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Upper
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preparation for a split preserves the bound for the upper child. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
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
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open Branch (pair_charge path_charge adjust_charge prepare adjust upper pairPath)
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}

theorem charge_plain {C : Cell} (h : RecursiveCompiler.amount C ≤ J) : Cost T C.2 J := by sorry

theorem prepare_charge (hm : 1≤M) (hn : 1≤n) (hu : u≤2*M) (h : n≤M)
    (he : Cost T E.2 J) :
    Cost T (prepare hm hn u E).2 (402000*allowance M+J) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Common
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common finite price on the union. It is used for installation only. Each gate is subsequently charged at its own dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 265000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical OriginalAlphabet
open TransformReduction (Machine)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open MainPhysical (joinBank)
open MainPhysical.Digital (row_printer row_program)
open MainInstall (Source)
variable [engine : Source] {V T : Machine} {G : Polynomial ℕ} {t e K N L M D : ℕ}

def stock := poolWith (engine:=engine) 1 10 growthRate

theorem finite_stock (N : ℕ) : ∃ R, Priced (joinBank (stock (engine:=engine)) N) R := by sorry

def stocked (V : Machine) (t K : ℕ) :=
  ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L →
    Substitution.Selective.InstalledAt V (stock (engine:=engine)) t L m

attribute [local irreducible] growthRate floorLevel QueryPulseThreshold.threshold Real.exp
theorem provisioned (l₀ : ℕ) (hp : Supplied (e:=engine) 1 10 growthRate V G) :
    ∃ T t K e, l₀ ≤ K ∧ row_program V T t K e ∧ stocked (engine:=engine) V t K := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Fork
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Account for the upper, lower and three rectangular child calls. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family request lower fork fork_eq calls)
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
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

variable {Y₀ : Family}

/-- The second family records the wire budget as a length for the existing
    occurrence sums. No gates from it are inserted into the implementation. -/
def Costs (T : Machine) (X Y : Family) :=
  ∀ n w : ℕ, Cost T (X n w).2 (Y n w).2.length

theorem fork_charge (x : Input L M u s w) (hm : (M:ℝ)≤Real.exp N)
    (q : Ledger.four T lib b₀ H (pack N L M u s w))
    (he : Cost T E.2 J) (hf : Cost T F.2 j)
    (hg : Cost T (X (2*delta L u*width M u w) (width M u w)).2 l) :
    let z := pack N L M u s w
    Cost T (fork X T M u w z E F).2 (J+j+ordinaryCost M N b₀+3*l) := by sorry

open Branch (Setup clocks ledger unitCost base ordinary_bound)
theorem payment (env : Substitution.Selective.Context V T table t K e L m d α) (hy : Costs T X Y₀)
    (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Cost T E.2 J) (hf : Cost T F.2 j) :
    let z := pack (L^2) L M u s w
    Cost T (fork X T M u w z E F).2
      (J+j+base*(M*unitCost e L)+calls Y₀ L M u w) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the register bound from the ordered execution on each actual code. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)

theorem call_width (hT : Ordered V T t K e) (hn : K ≤ N)
    (h : Input L M r v) {a : Call} (ha : a ∈ calls L M r v i)
    (hv : Valid M r N a) (hi : Ready V lib t N M a) :
    (T (PermutationNetwork.key N (PermutationNetwork.recover L r v a))).1 ≤ M*N^e := by sorry

theorem label_bound (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A) :
    ∀ b ∈ PermutationCalls.codes L M r v A, MainTensor.Live.liveCost T b ≤ M*(L^2)^e := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Roll
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count a permutation with both child lists present. The equality of transcript lengths cancels all gates inside the shared rows. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open MainTensor.Live (Active liveCost billed_active)
open TransformReduction (Machine)
open InteractionLayerNext (chain Trace)
open InteractionLayerNext.Rows (directed)
open RowEncoding (Lock)
variable {T V : Machine} {J J' K K' n m : ℕ} {x y : Cell} {c f : Circuit n}

open MainTensor.Live (liveCost)
open RowEncoding (locked_length)
variable {L M r v A : ℕ}

theorem after_weight (f : ℕ → ℕ) (a b : List ℕ) :
    ((PermutationCalls.after L M r v A a b).map f).sum =
      ((PermutationCalls.codes L M r v A).map f).sum+(a.map f).sum+(b.map f).sum := by sorry

theorem roll_cost {u x y z : Cell} {p q s h : ℕ}
    (a : Cost T x.2 p) (b : Cost T y.2 q)
    (f : ∀ l₁ l₂ j₁ j₂, Billed (Extended (Lock T)) x.2 j₁ l₁ →
      Billed (Extended (Lock T)) y.2 j₂ l₂ →
      PermutationCalls.Has T u (PermutationCalls.after L M r v A l₁ l₂))
    (g : PermutationCalls.Budget T z (PermutationCalls.codes L M r v A) s)
    (eq : u.2.length = z.2.length+x.2.length+y.2.length)
    (w : ((PermutationCalls.codes L M r v A).map (liveCost T)).sum ≤ h) :
    Cost T u.2 (s+h+p+q) := by sorry

theorem total_width {l : List ℕ} {b : ℕ} (h : ∀ z ∈ l,liveCost T z≤b) :
    (l.map (liveCost T)).sum ≤ l.length*b := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Perm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both capacities and all six child occurrences in the permutation subroutine. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family endcap block block_at six total device)
open Model QueryPhysical SmallUniform
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X Y : Family}

theorem named (hy : Costs T X Y) (hd : 2≤d) (hw : 1≤w)
    (h : d*w ≤ M) (hm : (M:ℝ)≤Real.exp N) (v : ℕ) :
    Cost T (endcap X N d w v).2 (Lane.coefficient*M*(N+2)^5 + 3*(Y (d*w) v).2.length) := by sorry

theorem tariff (hy : Costs T X Y) (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : Substitution.Selective.InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    Cost T (Substitution.device X T (job L M r v A i)).2
      (constant * scale M (L^2) e + total Y L M r v) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both orientations and the terminal inverse permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family endcap block block_at six total device)
open Model QueryPhysical SmallUniform
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X Y : Family}
open InteractionLayerNext.Rows (directed)
open SignedTransposition (steps tableaux images exchanged_job)
open Substitution (portFee siteFee orient)
open Permutation (start)
variable {E : Cell} {a : ℝ} {J k : ℕ}

theorem steps_paid {E P Q : Cell} (L r w A i M : ℕ) (he : Cost T E.2 J)
    (hp : Cost T P.2 j) (hq : Cost T Q.2 k) :
    Cost T (steps (job L M r w A i) E P Q).2
      (J+j+k+(SignPost.cost M+SignSort.preCost M)) := by sorry

theorem site_port (hy : Costs T X Y) (ht : Printed T) (ho : Ordered V T t K e) (h : Substitution.Selective.InstalledAt V table t L M)
    (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M r w) (i : ℕ) :
    Cost T (Substitution.device X T (job L M r w ⌈a⌉₊ i)).2 (portFee Y L M r w e) := by sorry

theorem oriented (hy : Costs T X Y) (ht : Printed T) (ho : Ordered V T t K e) (h : Substitution.Selective.InstalledAt V table t L M)
    (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M r w) (y : Input L M w r)
    (i : ℕ) (hp : Cost T E.2 J) :
    Cost T (orient X T (job L M r w ⌈a⌉₊ i) E).2 (J+siteFee Y L M r w e) := by sorry

theorem closing (hy : Costs T X Y) (ht : Printed T) (ho : Ordered V T t K e) (h : Substitution.Selective.InstalledAt V table t L M)
    (ha : 0<a) (hB : 0≤B) (hx : ((M*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M M w) (i : ℕ)
    (hp : Cost T E.2 J) :
    Cost T (Substitution.close X T (job L M M w ⌈a⌉₊ i) E).2 (J+portFee Y L M M w e) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One bound per leaf, split and change of orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family siteFee portFee bill bill_append sameChild debit_row calls turn split compile circuit volume volume_eq)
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

variable {Y₀ : Family}
variable (env : Substitution.Selective.Context V T table t K e L m d α) (pr : Rate C c e L D)
  (hX : Costs T X Y₀ ∧ sameChild Y₀ d)
include env pr hX

theorem leaf_ok (hq : Site.leaf s w ∈ RecursionNode.program L m d) :
    Cost T (Splice.leaf (job L (min m (s*w)) s w ⌈α⌉₊ 0)).2
      (Substitution.bill Y₀ L m D [.leaf s w]) := by sorry

theorem split_ok (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Cost T E.2 (Substitution.bill Y₀ L m D xs)) (b : Cost T F.2 (Substitution.bill Y₀ L m D ys)) :
    Cost T (Substitution.split X T L m s w u E F).2 (Substitution.bill Y₀ L m D (xs++[.extend u s w]++ys)) := by sorry

theorem turn_ok (hv : ∀ q ∈ convertPair s w, Site.Valid L m d q)
    (ha : Cost T E.2 (Substitution.bill Y₀ L m D xs)) :
    Cost T (Substitution.turn X T L m ⌈α⌉₊ s w E).2 (Substitution.bill Y₀ L m D (xs++convertPair s w)) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fold the register bound over the entire rectangular plan, including the direct base case. -/
set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family siteFee portFee bill bill_append sameChild debit_row calls turn split compile circuit volume volume_eq)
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

variable {Y₀ : Family}
variable (env : Substitution.Selective.Context V T table t K e L m d α) (pr : Rate C c e L D)
  (hX : Costs T X Y₀ ∧ sameChild Y₀ d)
include env pr hX

def cellCost (T : Machine) (c : Cell) (k : ℕ) := Cost T c.2 k

attribute [local irreducible] Cost Substitution.bill Splice.leaf Substitution.split Substitution.turn Substitution.close
theorem induction_tree (plan : Plan (L^5) m d j s v B)
    (mem : ∀ q ∈ sites L m j s v, q ∈ RecursionNode.program L m d) :
    cellCost T (Substitution.compile X T L m ⌈α⌉₊ j s v) (Substitution.bill Y₀ L m D (sites L m j s v)) := by sorry

theorem root :
    cellCost T (Substitution.circuit X T L m d ⌈α⌉₊) (Substitution.bill Y₀ L m D (RecursionNode.program L m d)) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end
