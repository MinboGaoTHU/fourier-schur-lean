import Reference.Recursion.RecursionNodeGlobalCircuit
import Reference.RowOperations.RowExtensionPrinterChain
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.Interactions.WindowMarks
import Reference.Recursion.RecursionNodeBatch
import Reference.CircuitPrimitives.PermutationNetworkPair
import Reference.AlphabetCircuits.Generators
import Reference.QueryCircuits.QueryNarrowBoth

-- Row Circuit Generator Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary public parameters of the narrow transform. The first bit-count is
for the schedule. The independent gate description precision goes through
the public encoding unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open RecursionNodePrint (bits index least_fast)
open EffectiveLibraryBits A2TM
open SmallUniform (callParse callKey)
open EffectiveLibraryBinary (nat_le)
open SmallEraseTM (parameters)
open Model (Circuit)

def valid (x : Instance) : Bool :=
  (decide (2 ≤ x.1) && decide (1 ≤ x.2.1)) && decide (10 ≤ x.2.2)

theorem valid_iff (x : Instance) :
    valid x = true ↔ 2 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 10 ≤ x.2.2 := by sorry

def natural (x : Instance) := if valid x then x.1 else 0
def width (x : Instance) := if valid x then min x.2.1 x.1 else 0
def reciprocal (x : Instance) := if valid x then x.2.2 else 0
def key (x : Instance) := index (reciprocal x) (natural x) (width x)
def ticks (K : ℕ) (x : Instance) := bits (natural x) (reciprocal x) + K
def clock (K : ℕ) (x : Instance) := 2000*ticks K x
def depth (K : ℕ) (x : Instance) := 2*ticks K x+1

theorem valid_fast : Fast (fun z => valid (callParse z)) := by sorry

theorem natural_fast : Fast (fun z => natural (callParse z)) := by sorry

theorem width_fast : Fast (fun z => width (callParse z)) := by sorry

theorem reciprocal_fast : Fast (fun z => reciprocal (callParse z)) := by sorry

theorem key_fast : Fast (fun z => key (callParse z)) := by sorry

theorem ticks_small (K : ℕ) : Small (fun z => ticks K (callParse z)) := by sorry

theorem clock_small (K : ℕ) : Small (fun z => clock K (callParse z)) := by sorry

theorem depth_small (K : ℕ) : Small (fun z => depth K (callParse z)) := by sorry

theorem pull {w : ℕ → ℕ} {C : ∀ z, Circuit (w z)}
    (h : Model.Generation.Uniform parameters w C) :
    Model.Generation.Uniform params (fun x => w (key x)) (fun x => C (key x)) ∧
    Model.Generation.Uniform params (fun x => w (key x)) (fun x => Model.dagger (C (key x))) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Reciprocal Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact reciprocal realization of an exponential accuracy schedule -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

def inputLog (x : Instance) := Real.log (2*x.1/reciprocal x.2.2)

theorem denominator_pos (hn : 2≤x.1) (ht : 10≤x.2.2) : 0 < denominator x := by sorry

theorem inputLog_eq (x : Instance) : inputLog x = Real.log (denominator x) := by sorry

theorem inputLog_le (hn : 2≤x.1) (ht : 10≤x.2.2) :
    2 ≤ inputLog x ∧ Real.log (x.2.1:ℝ) ≤ inputLog x ∨ x.1<x.2.1 := by sorry

theorem inputLog_bound (hn : 2≤x.1) (hm : x.2.1≤x.1) (ht : 10≤x.2.2) :
    2 ≤ inputLog x ∧ Real.log (x.2.1:ℝ) ≤ inputLog x := by sorry

theorem node_precision (hn : 2≤x.1) (ht : 10≤x.2.2) (b : ℕ) :
    reciprocal (denominator x ^ b) = error ((b:ℝ)-5) (inputLog x) := by sorry

theorem fromBaseAt (hn : 2≤x.1) (ht : 10≤x.2.2)
    (h : BaseAt x.2.1 (error ((b:ℝ)-5) (inputLog x)) G δ) :
    PacketBoth (nodeFit b x) (nodeQFT b x) G δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The integer schedule scale, including a fixed padding for device
thresholds. Capping the Young width changes neither task nor weight. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance)
open GateBounds (narrow)
open Recursion (weight)
open RecursionNodePrint (usable usable_iff)
variable {x : Instance}

def eps (x : Instance) := 1 / (x.2.2 : ℝ)
def logSize (x : Instance) := Real.log (2 * (x.1:ℝ) * x.2.2)

theorem precision (hx : valid x) : 0 < eps x ∧ eps x ≤ 1/10 := by sorry

theorem cap (hx : valid x) :
    1 ≤ width x ∧ width x ≤ x.1 ∧ natural x = x.1 ∧ reciprocal x = x.2.2 := by sorry

theorem task_cap (hx : valid x) :
    narrow Main.data x.1 (width x) = narrow Main.data x.1 x.2.1 := by sorry

theorem weight_cap (hx : valid x) (p : ℝ) :
    weight p x.1 (width x) = weight p x.1 x.2.1 := by sorry

theorem logSize_eq (x : Instance) : Real.log (2 * x.1 / eps x) = logSize x := by sorry

theorem logSize_ge (hx : valid x) : 1 ≤ logSize x := by sorry

theorem ticks_bounds (K : ℕ) (hx : valid x) :
    2 ≤ ticks K x ∧ Real.log (2*x.1/eps x) ≤ ticks K x ∧
      (ticks K x:ℝ) ≤ (8+K) * logSize x := by sorry

theorem capacity (K : ℕ) (hx : valid x) :
    usable (clock K x) x.1 (width x) ∧ (x.1:ℝ) ≤ Real.exp (clock K x) ∧
      1000+64*(1+7*((depth K x:ℕ):ℝ)) ≤ (clock K x:ℝ) ∧
      Real.exp (-(1:ℝ)*clock K x) ≤ eps x ∧ K ≤ (clock K x)^2 := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary-input printer for the whole ordered basis-call table.
Invalid public instances use no unary capacity and have an empty table. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open RecursionNodePrint (table Record usable_iff)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open SmallUniform (callParse callKey parse_call)
open Polynomial (X eval_X)
open Model (Circuit)

def cost (q : Instance × ℕ) := natural q.1 + q.2 + (params.encode q.1).length
def traversal (K : ℕ) (x : Instance) : Rows Record :=
  ⟨RecursionNodePrint.table (clock K x) (depth K x) (natural x) (width x) 1⟩
def entries (K : ℕ) (x : Instance) : Rows Ticket :=
  ⟨tape (clock K x) (depth K x) (natural x) (width x) 1⟩

theorem invalid (K : ℕ) {x : Instance} (h : valid x = false) :
    (traversal K x).vals = [] ∧ (entries K x).vals = [] := by sorry

theorem public_input : Writes cost (query params) (fun q => code (callKey q.1)) := by sorry

theorem binary {α : Type} [Data α] {f : Instance → α}
    (hf : Fast (fun z => f (callParse z))) :
    Writes cost (query params) (fun q => code (f q.1)) := by sorry

theorem bounded {f : Instance → ℕ} (hf : Fast (fun z => f (callParse z)))
    (h : ∀ x, f x ≤ natural x) :
    Writes cost (query params) (fun q => code (Ix.mk (f q.1))) := by sorry

theorem print_tree (K : ℕ) :
    Writes cost (query params) (fun q => code (traversal K q.1)) := by sorry

theorem print_entries (K : ℕ) :
    Writes cost (query params) (fun q => code (entries K q.1)) := by sorry

theorem print_charged (K : ℕ) {w : Instance → ℕ}
    (C : ∀ x, Circuit (w x)) (h : ∀ x, natural x ≤ (C x).length) :
    Writes (charge params C) (query params) (fun q => code (entries K q.1)) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Reciprocal Node
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform Algorithm 5.1 base node for every external binary tolerance -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

def NodePrinted (b : ℕ) : Prop :=
  Fast (fun z => nodeWidth b (callParse z)) ∧
  Uniform params (nodeWidth b) (nodeQFT b) ∧
  Uniform params (nodeWidth b) (fun x => dagger (nodeQFT b x))

theorem nodePrinted (b : ℕ) : NodePrinted b := by sorry

theorem uniform_small (r : ℕ) (ha : 0<A) :
    ∃ b : ℕ, NodePrinted b ∧ ∃ c₀ : ℝ, 1≤c₀ ∧ ∀ c : ℝ, c₀≤c → ∀ x : Instance,
      2≤x.1 → x.2.1≤x.1 → 10≤x.2.2 → (x.2.1:ℝ) ≤ (inputLog x)^r →
      PacketBoth (nodeFit b x) (nodeQFT b x)
        (x.2.1*inputLog x^c) (Real.exp (-(A*inputLog x))) := by sorry

theorem uniform_small_node (hp : 0 < p) :
    ∃ b : ℕ, NodePrinted b ∧ ∃ c₀ : ℝ, 1≤c₀ ∧ ∀ c : ℝ, c₀≤c → ∀ (x : Instance) (w : ℕ),
      2≤x.1 → 2≤x.2.1 → x.2.1≤x.1 → 10≤x.2.2 → (x.2.1:ℝ) ≤ (inputLog x^5)^4 →
      ∃ D : Node x.2.1 w (inputLog x^c), D.k=0 ∧ D.j=0 ∧
      ∀ (X : ℝ) (g e : ℕ → ℕ → ℝ),
      PacketBoth (nodeFit b x) (nodeQFT b x)
        (D.work p X+D.children X g)
        (localError x.1 (reciprocal x.2.2) p + D.children X e) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Public
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Public binary dispatch. An integer address, direction and error exponent
are emitted per occurrence of a change of basis, in chronological order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open RecursionNodePrint (table Record usable_iff)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open RecursionNode (Deck Tree)
open RowHalvingScale (Valid scale tolerance)
open GateBounds (narrow)

def dispatch (K : ℕ) (x : Instance) : Rows Address :=
  ⟨(entries K x).vals.map (address (clock K x))⟩

theorem print_addresses (K : ℕ) :
    Writes cost (query params) (fun q => code (dispatch K q.1)) := by sorry

theorem empty_dispatch (K : ℕ) {x : Instance} (h : valid x = false) :
    (dispatch K x).vals = [] := by sorry

theorem dispatch_eq (K : ℕ) {x : Instance} (h : valid x) {p : Deck}
    (ht : Tree (clock K x) (depth K x) x.1 (width x) 1 p) :
    (dispatch K x).vals.map (restore (clock K x) ∘ recover) = p.requests ∧
      (∀ G, (traversal K x).vals.map Prod.fst = (p.ledger G).map Prod.fst) := by sorry

theorem public_precision (K : ℕ) {x : Instance} (h : valid x) :
    let L := clock K x
    let d := depth K x
    ∃ p : Deck, Tree L d x.1 (width x) 1 p ∧
      (dispatch K x).vals.map (restore L ∘ recover) = p.requests ∧
      (∀ G, (traversal K x).vals.map Prod.fst = (p.ledger G).map Prod.fst) ∧
      (∀ z ∈ p.requests, z.1.change.cap ≤ x.1 ∧
        ∃ i : ℕ, i < d ∧ z.2 = tolerance (1+7*i+4) L ∧
          Valid z.1.change.cap 1 (4*L + scale (1+7*i+4) 2 L) z.1) ∧
      (∀ G, p.supplied G → (narrow Main.data x.1 x.2.1).both (p.fee G) (eps x)) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Reciprocal Leaf
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All Fourier oracles of terminal rectangles use one binary uniform family -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

theorem inputLog_lower (hn : 2≤x.1) (ht : 10≤x.2.2) : 2 ≤ inputLog x := by sorry

theorem uniform_leaf (ha : 0<A) :
    ∃ b : ℕ, NodePrinted b ∧ ∃ d : ℕ, ∀ x : Instance,
      2≤x.1 → 1≤x.2.1 → 10≤x.2.2 → (x.2.1:ℝ) ≤ (inputLog x)^20 →
      PacketBoth (nodeFit b x) (nodeQFT b x)
        (x.2.1*(20*inputLog x)^d) (Real.exp (-(A*inputLog x))/80) := by sorry

theorem uniform_terminal_fourier (ha : 0<A) :
    ∃ b : ℕ, NodePrinted b ∧ ∃ d : ℕ, ∀ (x : Instance) (r v : ℕ),
      2≤x.1 → 10≤x.2.2 → x.2.1=r*v → 1≤r → 1≤v → v≤r → (r:ℝ) ≤ (inputLog x^5)^2 →
      PacketBoth (nodeFit b x) (nodeQFT b x)
        (x.2.1*(20*inputLog x)^d) (Real.exp (-(A*inputLog x))/80) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Encoding Public
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Public, binary input. One table returns the exact stack program
for both directions of every occurrence of Algorithm 5.1, together
with the ordinary reduction table and its precise layer tickets. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding.Driver
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock depth natural width valid cost bounded natural_fast width_fast
  public_input clock_small depth_small traversal entries invalid sequence Ticket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open SmallUniform (callKey parse_call)
open Polynomial (X eval_X)
open Model (Circuit)

def output (K : ℕ) (x : Instance) : Rows Block :=
  ⟨inventory (clock K x) (depth K x) (natural x) (width x) 1⟩

theorem output_tree (K : ℕ) (x : Instance) :
    (output K x).vals.map Prod.fst = (traversal K x).vals := by sorry

theorem output_keys (K : ℕ) (x : Instance) :
    (output K x).vals.flatMap (fun v => RowCircuitGenerator.sequence v.1) = (entries K x).vals := by sorry

theorem invalid_empty (K : ℕ) {x : Instance} (h : valid x = false) :
    (output K x).vals = [] := by sorry

theorem binary (K : ℕ) :
    Writes cost (query params) (fun q => code (output K q.1)) := by sorry

theorem charged (K : ℕ) {w : Instance → ℕ}
    (C : ∀ x, Circuit (w x)) (h : ∀ x, natural x ≤ (C x).length) :
    Writes (charge params C) (query params) (fun q => code (output K q.1)) := by sorry

end FourierSchur.RowEncoding.Driver

namespace FourierSchur.RowEncoding
open FourierSchur.Uniform (Instance)
open Model QueryPhysical
open RowCircuitGenerator (Ticket clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity)
open RecursionNode (Weighted bound_dimension scaling)
open InteractionLayerNext (Layer61)
open RowHalvingScale (Bounded)
open TransformReduction (Machine ready)
open Recursion (radius)
open RowHalvingPrint (decode)
variable {K t e : ℕ} {V₀ T : Machine} {lib : Library} {x : Instance}

def script (K : ℕ) (x : Instance) (ts : Ticket → List ℕ) (b : Bool) :=
  Driver.readTree (clock K x) ts (Driver.output K x).vals (depth K x)
    (natural x) (width x) 1 b

def Issued (stop : Bool) (V₀ T : Machine) (lib : Library) (K e c : ℕ) (x : Instance) : Prop :=
  let D := GateBounds.narrow Main.data x.1 x.2.1
  let L := clock K x
  let d := depth K x
  let P := (L^2)^e
  ∃ (ts : Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k : ℕ),
    (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
    (script K x ts true).Perm ((entries K x).vals.flatMap ts) ∧
    (script K x ts true).reverse = script K x ts false ∧
    Bounded (2*L^6*x.1*P) (radius x.1 (width x)*P) (script K x ts true) ∧
    (k:ℝ) ≤ count L x.1 e c ∧
    Billed (Extended (level stop lib d)) u k (script K x ts true) ∧
    Billed (Extended (level stop lib d)) (dagger u) k (script K x ts false) ∧
    (∀ w : ℕ → ℝ, ∀ H : ℝ, 0 ≤ H → Weighted (level stop lib d) w →
      (∀ b : ℕ, (b:ℝ) ≤ radius x.1 (width x)*P → w b ≤ (b:ℝ)^2*H) →
      (u.length:ℝ) ≤ count L x.1 e c + (2*L^6*x.1*P:ℕ)*H ∧
      ((dagger u).length:ℝ) ≤ count L x.1 e c + (2*L^6*x.1*P:ℕ)*H) ∧
    ∀ y z, D.valid y z → ‖y‖ = 1 →
      ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
      ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x

theorem issue (stop : Bool) (layer : Layer61 V₀ T t K e) :
    ∃ c : ℕ, ∀ {lib : Library} {x : Instance}, valid x →
    (∀ z ∈ (entries K x).vals, ready V₀ lib t ((clock K x)^2) (decode z.1)) →
    Issued stop V₀ T lib K e c x := by sorry

/-- The infimum exponent enters only through the installed devices.
No rate is assumed polynomial in the bit precision alone. -/
theorem routed (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (rates : ∀ L : ℕ, 1000 ≤ L → K ≤ L^2 →
      TransformReduction.LocalRates V₀ t L v r) :
    ∃ c : ℕ, ∀ {x : Instance}, valid x →
    let L := clock K x
    let P := (L^2)^e
    let H := scaling x.1 (width x) P v * (L:ℝ)^r
    let D := GateBounds.narrow Main.data x.1 x.2.1
    let g := count L x.1 e c + (2*L^6*x.1*P:ℕ)*H
    ∃ (lib : Library) (ts : Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k : ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
      (script K x ts true).Perm ((entries K x).vals.flatMap ts) ∧
      (script K x ts true).reverse = script K x ts false ∧
      Bounded (2*L^6*x.1*P) (radius x.1 (width x)*P) (script K x ts true) ∧
      (k:ℝ) ≤ count L x.1 e c ∧
      Billed (Extended lib) u k (script K x ts true) ∧
      Billed (Extended lib) (dagger u) k (script K x ts false) ∧
      (u.length:ℝ) ≤ g ∧ ((dagger u).length:ℝ) ≤ g ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by sorry

end FourierSchur.RowEncoding

end
end

-- Row Circuit Generator Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One public-input machine emits actual gate descriptions for every
forward and inverse basis call at the caller's gate precision. The wire
count may vary per call. Duplicate invocations contribute separately. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {w : ℕ → ℕ} {C : ∀ j, Circuit (w j)}

def gates (C : ∀ j, Circuit (w j)) (a : Address) : Circuit (w a.1) :=
  if a.2.1 then dagger (C a.1) else C a.1

def volume (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) :=
  ((dispatch K x).vals.map fun a => (C a.1).length).sum

def chargeAll (K : ℕ) (C : ∀ j, Circuit (w j)) (q : Instance × ℕ) :=
  cost q + volume K C q.1

theorem volume_gates (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) :
    ((dispatch K x).vals.map fun a => (gates C a).length).sum = volume K C x := by sorry

theorem invalid_cost (K : ℕ) (C : ∀ j, Circuit (w j)) {x : Instance}
    (h : valid x = false) (p : ℕ) :
    chargeAll K C (x,p) = p + (params.encode x).length := by sorry

theorem public_bits : Writes cost (query params) (fun q => code (Ix.mk q.2)) := by sorry

theorem single_length (C : ∀ j, Circuit (w j)) {a : Address} {as : List Address}
    (h : a ∈ as) : (C a.1).length ≤ (as.map fun b => (C b.1).length).sum := by sorry

theorem emit (K : ℕ) (hu : Model.Generation.Uniform parameters w C) :
    ∃ S : ∀ a : Address, List (Slot (w a.1)),
      (∀ a, (S a).map Slot.g = gates C a) ∧
      Writes (chargeAll K C) (query params) (fun q =>
        code (Rows.mk ((dispatch K q.1).vals.map fun a => description (S a) q.2))) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Generated Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Converting a single simultaneous packet generator to Uniform.generated -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

variable {ok : ℕ → ℕ → Prop} {cost : ℕ → ℕ → ℝ}
variable {width : Instance → ℕ} {circ : ∀ x, Circuit (width x)}
variable {cut : ∀ n : ℕ, ℕ → Pairs n → Prop}

def cutTask (cut : ∀ n : ℕ, ℕ → Pairs n → Prop) (n v : ℕ) :=
  GateBounds.fourierTask YoungForm.young (FourierCode.code n) (cut n v)

def targetCost (cost : ℕ → ℕ → ℝ) (K c : ℝ) (x : Instance) :=
  cost x.1 x.2.1 * (K * Real.log (2 * (x.1 : ℝ) * x.2.2) ^ c)

theorem generated_cut_aux {J : ℝ}
    (a : Instance → ℕ) (e : width = fun x => W x.1 + a x)
    (hw : ∀ x : Instance, W x.1 ≤ width x) (h : Uniform params width circ)
    (hc : ∀ x : Instance, ok x.1 x.2.1 → 10≤x.2.2 →
      PacketBoth (hw x) (circ x) (targetCost cost J p x) (reciprocal x.2.2)) :
    FourierSchur.Uniform.generated (cutTask cut) ok cost J p := by sorry

theorem generated_cut {J : ℝ}
    (hw : ∀ x : Instance, W x.1 ≤ width x) (h : Uniform params width circ)
    (hc : ∀ x : Instance, ok x.1 x.2.1 → 10≤x.2.2 →
      PacketBoth (hw x) (circ x) (targetCost cost J p x) (reciprocal x.2.2)) :
    FourierSchur.Uniform.generated (cutTask cut) ok cost J p := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Encoding Named
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An address on the binary TM is a *gate-list* label. A locked
instruction can be placed, conjugated or reversed, but its seed is
literally the list printed by T at that address. Unpacking the lock
recovers a second, tensor-dimension bill on the very same circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open Model QueryPhysical
open RowCircuitGenerator (Ticket Address address address_read recover)
open TransformReduction (Machine)
open A2TM EffectiveLibraryBits TMList
variable {L n b g : ℕ} {T V₀ : Machine} {lib : Library}
  {u : Circuit n} {l : List ℕ}

def pack (a : Address) : ℕ :=
  Nat.pair a.1 (Nat.pair (if a.2.1 then 1 else 0) a.2.2)

def unpack (b : ℕ) : Address :=
  (b.unpair.1,b.unpair.2.unpair.1 == 1,b.unpair.2.unpair.2)

def label (L : ℕ) (z : Ticket) := pack (address L z)

def unlabel (b : ℕ) := recover (unpack b)

theorem unpack_pack (a : Address) : unpack (pack a) = a := by sorry

theorem tag_read (L : ℕ) (z : Ticket) : unlabel (label L z) = z ∧
    (label L z).unpair.1 = PermutationNetwork.key (L^2) z.1 := by sorry

theorem pack_fast : Fast pack := by sorry

inductive Lock (T : Machine) : Library
  | print (b : ℕ) : Lock T (T b.unpair.1).1 b (T b.unpair.1).2

theorem literal (h : Extended (Lock T) n b u) :
    u.length = (T b.unpair.1).2.length := by sorry

theorem locked_length (h : Billed (Extended (Lock T)) u g l) :
    u.length = g + (l.map (fun z => (T z.unpair.1).2.length)).sum := by sorry

theorem release_one (h : Extended (Lock T) n b u)
    (hc : Billed (Extended lib) (T b.unpair.1).2 g l) :
    ∃ s, s.Perm l ∧ Billed (Extended lib) u g s := by sorry

theorem release (h : Billed (Extended (Lock T)) u g l)
    {f : ℕ → ℕ} {r : ℕ → List ℕ}
    (hc : ∀ b ∈ l, Billed (Extended lib) (T b.unpair.1).2 (f b) (r b)) :
    ∃ s, s.Perm (l.flatMap r) ∧ Billed (Extended lib) u (g+(l.map f).sum) s := by sorry

end FourierSchur.RowEncoding

namespace FourierSchur.RowEncoding
open Model QueryPhysical
open RowCircuitGenerator (Ticket Address address restore)
open TransformReduction (Machine actual unit)
open RowHalvingPrint (decode)
open RecursionNode (volume)
variable {L n b g e : ℕ} {T V₀ : Machine} {lib : Library}
  {u : Circuit n} {l : List ℕ} {ts : Ticket → List ℕ}

def stamp (L : ℕ) (z : Ticket) : List ℕ := [label L z]

theorem all_stamps (L : ℕ) (xs : List Ticket) :
    xs.flatMap (stamp L) = xs.map (label L) := by sorry

theorem lock_shift {z : Ticket} (h : TransformReduction.actual V₀ T lib L e z l) :
    Segment (Lock T) L e z (stamp L z) := by sorry

theorem total_fee (xs : List Ticket) {f : Ticket → ℕ}
    (hf : ∀ z ∈ xs, f z ≤ (decode z.1).change.cap * ((L^2)^e)) :
    (xs.map f).sum ≤ volume (xs.map (restore L)) * ((L^2)^e) := by sorry

theorem release_tape {xs : List Ticket}
    (h : Billed (Extended (Lock T)) u g l) (hp : l.Perm (xs.map (label L)))
    (hs : ∀ z ∈ xs, TransformReduction.actual V₀ T lib L e z (ts z)) :
    ∃ j s, j ≤ g + volume (xs.map (restore L)) * ((L^2)^e) ∧
      s.Perm (xs.flatMap ts) ∧ Billed (Extended lib) u j s := by sorry

end FourierSchur.RowEncoding

/-! Public request stream. Interpreting its lock list over the printer
library yields the exact invocation lengths. Reinterpreting the same
circuit over the installed library gives the full volume estimate. -/
namespace FourierSchur.RowEncoding
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Ticket Address clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity cost dispatch print_addresses)
open RecursionNode (Weighted bound_dimension scaling basis_geometry treeRate_le)
open InteractionLayerNext (Layer61)
open RowHalvingScale (Bounded)
open TransformReduction (Machine ready tape_clock serve)
open Recursion (radius)
open RowHalvingPrint (decode)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
variable {K t e : ℕ} {V₀ T : Machine}

def markers (K : ℕ) (x : Instance) := (entries K x).vals.map (label (clock K x))

theorem markers_print (K : ℕ) :
    Writes cost (query params) (fun q => code (Rows.mk (markers K q.1))) := by sorry

def names (K : ℕ) (x : Instance) (b : Bool) := script K x (stamp (clock K x)) b

theorem identified (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (rates : ∀ L : ℕ, 1000 ≤ L → K ≤ L^2 →
      TransformReduction.LocalRates V₀ t L v r) :
    ∃ c : ℕ, ∀ {x : Instance}, valid x →
    let L := clock K x
    let P := (L^2)^e
    let H := scaling x.1 (width x) P v * (L:ℝ)^r
    let V := 2*L^6*x.1*P
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (lib : Library) (ts : Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
      (names K x true).Perm (markers K x) ∧ (names K x true).reverse = names K x false ∧
      Billed (Extended (Lock T)) u k (names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) k (names K x false) ∧
      u.length = k + ((markers K x).map (fun z => (T z.unpair.1).2.length)).sum ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧ Bounded V (Recursion.radius x.1 (width x)*P) s ∧
      Billed (Extended lib) u j s ∧ Billed (Extended lib) (dagger u) j s.reverse ∧
      (k:ℝ) ≤ count L x.1 e c ∧ j ≤ k+V ∧
      (u.length:ℝ) ≤ count L x.1 e c + (V:ℝ)*(1+H) ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by sorry

end FourierSchur.RowEncoding

end
end

-- Row Circuit Generator Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common-width gate stream for the chronological list of basis
invocations. Embedding keeps every active address and every gate record.
No routing between consecutive invocations is implicit. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Computability Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters Stream)
open SmallUniform (widen widenLayout widen_length widen_run)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {w : ℕ → ℕ} {C : ∀ j, Circuit (w j)} {m N : ℕ}

def register (w : ℕ → ℕ) (as : List Address) : ℕ :=
  max (SmallCycleControl.registers 0) (largest (as.map (fun a => w a.1)))

theorem fits (w : ℕ → ℕ) {as : List Address} {a : Address} (ha : a ∈ as) :
    w a.1 ≤ register w as := by sorry

def lineGate (C : ∀ j, Circuit (w j)) (N : ℕ) (a : Address) : Circuit N :=
  if h : w a.1 ≤ N then widen h (gates C a) else []

def block (C : ∀ j, Circuit (w j)) (N : ℕ) (as : List Address) : Circuit N :=
  as.flatMap (lineGate C N)

theorem line_run (C : ∀ j, Circuit (w j)) (a : Address) (ha : w a.1 ≤ N)
    (v : Space (w a.1)) :
    run (lineGate C N a) (ReachPad ha v) = ReachPad ha (run (gates C a) v) := by sorry

theorem block_length (C : ∀ j, Circuit (w j)) (as : List Address)
    (h : ∀ a ∈ as, w a.1 ≤ N) :
    (block C N as).length = (as.map (fun a => (C a.1).length)).sum := by sorry

theorem stream_widen (h : m ≤ N) (S : List (Slot m)) (p : ℕ) :
    Stream p (widen h (S.map Slot.g)) (S.flatMap fun s => s.tape p) := by sorry

def body (ds : Rows Tape) := ds.vals.flatMap TMParse.rest

theorem body_fast : Fast body := by sorry

def header (ds : Rows Tape) :=
  max (SmallCycleControl.registers 0) (largest (ds.vals.map TMParse.number))

theorem header_fast : Fast header := by sorry

theorem block_stream (C : ∀ j, Circuit (w j)) (S : ∀ a : Address, List (Slot (w a.1)))
    (hS : ∀ a, (S a).map Slot.g = gates C a) (as : List Address)
    (h : ∀ a ∈ as, w a.1 ≤ N) (p : ℕ) :
    Stream p (block C N as) (body (Rows.mk (as.map fun a => description (S a) p))) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Generated Call
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One physical circuit family indexed by capacity, width promise, and reciprocal error -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

variable {ok : ℕ → ℕ → Prop} {cost : ℕ → ℕ → ℝ}
variable {width : Instance → ℕ} {circ : ∀ x, Circuit (width x)}
variable {cut : ∀ n : ℕ, ℕ → Pairs n → Prop}

def rootKey (x : Instance) := coherentRequest (Nat.pair x.1 x.2.2)
theorem rootKey_fast : Fast (fun z => rootKey (callParse z)) := by sorry

def rootWidth (x : Instance) := rawWidth (rootKey x)
def rootQFT (x : Instance) : Circuit (rootWidth x) := rawCapacity (rootKey x)

theorem rootQFT_print : Uniform params rootWidth rootQFT := by sorry

theorem rootFit (x : Instance) : W x.1 ≤ rootWidth x := by sorry

theorem rootFromBase (ht : 10≤x.2.2) (h : BaseAt x.1 (reciprocal x.2.2) G δ) :
    PacketBoth (rootFit x) (rootQFT x) G δ := by sorry

theorem rootCost (hn : 2≤x.1) (ht : 10≤x.2.2) (hA : 0<A) (s : ℕ) :
    A*(x.1:ℝ)^4*Real.log (x.1/reciprocal x.2.2)^s ≤
      targetCost (fun n _ => (n:ℝ)^4) A ((s+1:ℕ):ℝ) x := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Fill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pay for unary traversal with exactly two cancelling gates per unit
of valid root capacity. On invalid instances this list is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters Stream)
open SmallUniform (widen widen_length)
open SmallCycleControl (bits registers)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {N : ℕ}

def probe (i : ℕ) : Circuit (registers i) := [SmallErase.tilt (bits i)]

def cancel (i : ℕ) := probe i ++ dagger (probe i)
def padding (h : registers 0 ≤ N) (n : ℕ) :=
  (List.replicate n (widen h (cancel 0))).flatten

theorem cancel_size (i : ℕ) : (cancel i).length = 2 := by sorry

theorem padding_size (h : registers 0 ≤ N) (n : ℕ) : (padding h n).length = 2*n := by sorry

theorem padding_run (h : registers 0 ≤ N) (n : ℕ) (v : Space N) :
    run (padding h n) v = v := by sorry

theorem padding_stream (h : registers 0 ≤ N) (n p : ℕ) (S : List (Slot (registers 0)))
    (hS : S.map Slot.g = cancel 0) :
    Stream p (padding h n) (List.replicate n (TMParse.rest (description S p))).flatten := by sorry

theorem output_cancel :
    ∃ S : List (Slot (registers 0)), S.map Slot.g = cancel 0 ∧
      Writes cost (query params) (fun q => TMParse.rest (description S q.2)) := by sorry

theorem output_padding :
    ∃ y, Writes cost (query params) y ∧
      ∀ (q : Instance × ℕ) (N : ℕ) (h : registers 0 ≤ N),
        Stream q.2 (padding h (natural q.1)) (y q) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Generated Scope
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform coherent direct transforms in the precise full, narrow, and short encodings -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

variable {ok : ℕ → ℕ → Prop} {cost : ℕ → ℕ → ℝ}
variable {width : Instance → ℕ} {circ : ∀ x, Circuit (width x)}
variable {cut : ∀ n : ℕ, ℕ → Pairs n → Prop}

theorem uniform_root_bounds :
    Fast (fun z => rootWidth (callParse z)) ∧ Uniform params rootWidth rootQFT ∧
    Uniform params rootWidth (fun x => dagger (rootQFT x)) ∧
    ∃ J c : ℝ, 0<J ∧ 0<c ∧ ∀ x : Instance, 2≤x.1 → 10≤x.2.2 →
      PacketBoth (rootFit x) (rootQFT x)
        (targetCost (fun n _ => (n:ℝ)^4) J c x) (reciprocal x.2.2) := by sorry

theorem uniform_generated_capacity :
    ∃ J c : ℝ, 0<J ∧ 0<c ∧ ∀ cut : ∀ n : ℕ, ℕ → Pairs n → Prop,
      FourierSchur.Uniform.generated (cutTask cut) (fun n _ => 2≤n)
        (fun n _ => (n:ℝ)^4) J c := by sorry

theorem coherent_direct_generated :
    ∃ J c : ℝ, 0<J ∧ 0<c ∧
      FourierSchur.Uniform.generated (fun n _ => full Main.data n) (fun n _ => 2≤n)
        (fun n _ => (n:ℝ)^4) J c ∧
      FourierSchur.Uniform.generated (narrow Main.data) (fun n _ => 2≤n)
        (fun n _ => (n:ℝ)^4) J c ∧
      FourierSchur.Uniform.generated (short Main.data) (fun n _ => 2≤n)
        (fun n _ => (n:ℝ)^4) J c := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform description of the entire sequence of physical basis
invocations, in either direction. No arbitrary orientation or rounding
witness is read from the input. The adjoint is the same list reversed
with adjointed gates. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters Stream)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {w : ℕ → ℕ} {C : ∀ j, Circuit (w j)}

def common (K : ℕ) (w : ℕ → ℕ) (x : Instance) :=
  register w (dispatch K x).vals

theorem common_fit (K : ℕ) (w : ℕ → ℕ) (x : Instance) :
    SmallCycleControl.registers 0 ≤ common K w x := by sorry

def machine (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) : Circuit (common K w x) :=
  padding (common_fit K w x) (natural x) ++
    block C (common K w x) (dispatch K x).vals

theorem machine_length (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) :
    (machine K C x).length = 2*natural x + volume K C x := by sorry

theorem machine_run (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) :
    run (machine K C x) = run (block C (common K w x) (dispatch K x).vals) := by sorry

theorem machine_empty (K : ℕ) (C : ∀ j, Circuit (w j)) {x : Instance}
    (h : valid x = false) : machine K C x = [] := by sorry

theorem header_eq (K : ℕ) (S : ∀ a : Address, List (Slot (w a.1))) (q : Instance × ℕ) :
    header (Rows.mk ((dispatch K q.1).vals.map fun a => description (S a) q.2)) =
      common K w q.1 := by sorry

theorem uniform_machine (K : ℕ) (hu : Model.Generation.Uniform parameters w C) :
    Model.Generation.Uniform params (common K w) (machine K C) ∧
    Model.Generation.Uniform params (common K w) (fun x => dagger (machine K C x)) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Leaf
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual directly generated gates in the whole small-capacity regime.
The logarithmic exponent absorbs the extra three powers of capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open SmallUniform (PacketBoth rootWidth rootQFT rootFit targetCost callParse)
open Recursion (weight weight_lower)
open Model (dagger)
open EffectiveLibraryBits A2TM
variable {x : Instance} {p : ℝ}

def factor (K : ℕ) : ℝ := 2000*(8+K)

theorem factor_pos (K : ℕ) : 0 < factor K := by sorry

theorem clock_budget (K : ℕ) (h : valid x) : (clock K x:ℝ) ≤ factor K * logSize x := by sorry

theorem leaf_price (hp : 0 < p) (K : ℕ) (h : valid x)
    (hl : x.1 ≤ ((clock K x)^5)^4) {J : ℝ} (hJ : 0 < J) (c : ℝ) :
    targetCost (fun n _ => (n:ℝ)^4) J c x ≤
      targetCost (weight p) (factor K ^ 60 * J) (60 + c) x := by sorry

theorem direct (K : ℕ) (hp : 0 < p) :
    Fast (fun z => rootWidth (callParse z)) ∧
    Model.Generation.Uniform params rootWidth rootQFT ∧
    Model.Generation.Uniform params rootWidth (fun x => dagger (rootQFT x)) ∧
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧ ∀ x : Instance, valid x →
      x.1 ≤ ((clock K x)^5)^4 →
      PacketBoth (rootFit x) (rootQFT x) (targetCost (weight p) J c x) (eps x) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Scope
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform.generated with the narrow weight in the direct root regime.
The domain is independent of the requested accuracy, by monotonicity. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance generated)
open GateBounds (narrow)
open Recursion (weight)
open SmallUniform (rootFit generated_cut)
variable {x : Instance} {τ : ℝ}

def leafScope (K n W : ℕ) :=
  2 ≤ n ∧ 1 ≤ W ∧ n ≤ ((clock K (n,W,10))^5)^4

theorem clock_mono (K : ℕ) (h : valid x) :
    clock K (x.1,x.2.1,10) ≤ clock K x := by sorry

theorem narrow_leaf (K : ℕ) (hτ : Rank.omega < τ) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
      generated (narrow Main.data) (leafScope K) (weight (τ-2)) J c := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Accuracy of every direct transform inside the recursive tree. The
same binary denominator works at all depths. Its bit count is quadratic
in the root scale. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallUniform (PacketBoth rootQFT rootFit targetCost)
open RecursionNodePrint (Record table usable usable_iff child_usable)
variable {L n W d A : ℕ} {r : Record} {x : Instance}

def den (L : ℕ) : ℕ := 2^(2*L^2)
def terminal (L : ℕ) (r : Record) : Instance := (r.1,r.2.1,den L)

theorem den_fast {α : Type} [Data α] {l : α → ℕ} (h : Small l) :
    Fast (fun a => den (l a)) := by sorry

theorem den_bounds (hL : 100 ≤ L) :
    10 ≤ den L ∧ (L:ℝ)^2 ≤ Real.log (den L) := by sorry

theorem terminal_size (h : usable L r.1 r.2.1) (hn : 2 ≤ r.1) (ha : r.2.2.1 ≤ L) :
    valid (terminal L r) ∧ logSize (terminal L r) ≤ 5*(L:ℝ)^2 ∧
      eps (terminal L r) ≤ Real.exp (-(r.2.2.1:ℝ)*L) := by sorry

theorem record_scale (h : usable L n W) (hn : 2 ≤ n) (ha : A+7*d ≤ L)
    (hr : r ∈ RecursionNodePrint.table L d n W A) : 2 ≤ r.1 ∧ r.2.2.1 ≤ L := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Transform Reduction Public
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary public inputs select the same exact T-gates as the gate
analysis, at length including the two padding runs. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open RowCircuitGenerator (valid natural width address eps ticks clock depth dispatch entries tape
  precision cap ticks_bounds capacity task_cap weight_cap logSize clock_budget factor factor_pos)
open InteractionLayerNext (Printed Layer61)
open Recursion (weight radius_nonneg)
open RecursionNode (scaling lift_dimension)
open FourierSchur.Uniform (Instance params)
open SmallUniform (targetCost)
open GateBounds (narrow)
open Model (Circuit)
variable {V T : Machine} {t N₀ e : ℕ} {x : Instance}

abbrev widths (T : Machine) (j : ℕ) := (T j).1
abbrev data (T : Machine) (j : ℕ) : Circuit (widths T j) := (T j).2

def streamCost (T : Machine) (K : ℕ) (x : Instance) :=
  2*natural x + RowCircuitGenerator.volume K (data T) x

theorem stream_eq (K : ℕ) (T : Machine) (h : valid x) :
    let L := clock K x
    let zs := tape L (depth K x) x.1 (width x) 1
    streamCost T K x = 2*x.1 + (zs.map (lengthAt T L)).sum := by sorry

theorem streams_empty (K : ℕ) (T : Machine) (h : valid x = false) :
    streamCost T K x = 0 := by sorry

theorem padded_cost {m n V L : ℕ} {P : ℝ} (hL : 3 ≤ L) (b : ℕ)
    (hV : V ≤ 2*L^6*n) (hP : 0 ≤ P) (hm : (m:ℝ) ≤ V*P) :
    ((2*n+m:ℕ):ℝ) ≤ n*(L:ℝ)^(b+7)*(1+P) := by sorry

theorem public_bounds (layer : Layer61 V T t N₀ e) {v : ℝ} (hv : 0 ≤ v) (r : ℕ) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
    ∀ x : Instance, valid x →
    let L := clock N₀ x
    LocalRates V t L v r →
      (streamCost T N₀ x:ℝ) ≤ targetCost (weight v) J c x ∧
      (narrow Main.data x.1 x.2.1).both (targetCost (weight v) J c x) (eps x) := by sorry

end FourierSchur.TransformReduction

end
end

-- Row Circuit Generator Terminal Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The direct-transform budget holds with a single polynomial for
all terminal records, including those whose exponent changes by depth. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open SmallUniform (PacketBoth rootQFT rootFit targetCost)
open RecursionNodePrint (Record table usable usable_iff all_records)
variable {L n W d A : ℕ} {r : Record} {x : Instance}

theorem direct_price {J c : ℝ} (hJ : 0 < J) (hx : valid x)
    (hm : x.1 ≤ ((L^5)^4)) (hl : logSize x ≤ 5*(L:ℝ)^2) :
    targetCost (fun n _ => (n:ℝ)^4) J c x ≤
      (x.1:ℝ)*(J*5^⌈c⌉₊)*(L:ℝ)^(60+2*⌈c⌉₊) := by sorry

theorem terminal_bounds :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ {n W L d A : ℕ}, usable L n W →
      2 ≤ n → A+7*d ≤ L →
      ∀ r ∈ table L d n W A, r.1 ≤ ((L^5)^4) →
        PacketBoth (rootFit (terminal L r)) (rootQFT (terminal L r))
          ((r.1:ℝ)*J*(L:ℝ)^e) (Real.exp (-(r.2.2.1:ℝ)*L)) := by sorry

theorem terminal_public :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ∀ r ∈ (traversal K x).vals, r.1 ≤ ((clock K x)^5)^4 →
        PacketBoth (rootFit (terminal (clock K x) r)) (rootQFT (terminal (clock K x) r))
          ((r.1:ℝ)*J*(clock K x:ℝ)^e) (Real.exp (-(r.2.2.1:ℝ)*clock K x)) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Transform Reduction Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Certification of the actual, common-width binary basis program.
The two inverse gates per capacity unit pay the traversal cost and
contribute no tensor calls. Every other gate is certified by placement
of the transcript at the same T key, with the same direction. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open Model QueryPhysical
open InteractionLayerNext (Printed Layer61)
open RowHalvingScale (Bounded)
open RecursionNode (Tree Deck volume)
open RowCircuitGenerator (Ticket valid tape clock depth width natural entries restore dispatch
  address register common largest largest_spec block lineGate machine padding padding_size)
open FourierSchur.Uniform (Instance params)
open Recursion (radius)
variable {V T : Machine} {lib : Library} {L e N K : ℕ} {ts : Ticket → List ℕ}
  {x : Instance} {zs : List Ticket}

theorem block_bill (book : Record V T lib L e zs ts)
    (fits : ∀ z ∈ zs, (unit T L z.1).1 ≤ N) :
    ∃ g ≤ volume (zs.map (restore L))*((L^2)^e),
      Billed (Extended lib) (block (data T) N (zs.map (address L))) g
        (zs.flatMap (worklist ts)) := by sorry

theorem common_bound (h : valid x) {p : Deck}
    (tree : Tree (clock K x) (depth K x) x.1 (width x) 1 p)
    (receipts : Record V T lib (clock K x) e
      (tape (clock K x) (depth K x) x.1 (width x) 1) ts) :
    common K (widths T) x ≤ max (SmallCycleControl.registers 0) (x.1*((clock K x)^2)^e) := by sorry

theorem machine_billed (h : valid x)
    (book : Record V T lib (clock K x) e
      (tape (clock K x) (depth K x) x.1 (width x) 1) ts) :
    let zs := tape (clock K x) (depth K x) x.1 (width x) 1
    let F := machine K (data T) x
    let l := zs.flatMap (worklist ts)
    ∃ g ≤ 2*x.1 + volume (zs.map (restore (clock K x)))*((clock K x)^2)^e,
      Billed (Extended lib) F g l ∧ Billed (Extended lib) (dagger F) g l.reverse := by sorry

theorem machine_uniform (hT : Printed T) (K : ℕ) :
    Model.Generation.Uniform params (common K (widths T)) (machine K (data T)) ∧
    Model.Generation.Uniform params (common K (widths T)) (fun x => dagger (machine K (data T) x)) := by sorry

end FourierSchur.TransformReduction

end
end

-- Row Circuit Generator Terminal Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One Turing machine for the direct Fourier calls in the printed tree.
Only the external gate precision goes to the numerical record reader. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallUniform (PacketBoth rootQFT rootFit rootKey rootWidth)
open RecursionNodePrint (Record)
open Polynomial (X eval_X)
open SKInput (Slot description)
variable {K : ℕ} {x z : Instance}

def tip (a : ℕ × ℕ) (r : Record) : Rows Instance :=
  if decide (r.1 ≤ a.1) then ⟨[(r.1,r.2.1,a.2)]⟩ else ⟨[]⟩

def settings (K : ℕ) (x : Instance) := (((clock K x)^5)^4,den (clock K x))

def terminals (K : ℕ) (x : Instance) : List Instance :=
  (traversal K x).vals.flatMap (fun r => (tip (settings K x) r).vals)

theorem terminals_iff :
    z ∈ terminals K x ↔ ∃ r ∈ (traversal K x).vals, r.1 ≤ ((clock K x)^5)^4 ∧
      z = terminal (clock K x) r := by sorry

theorem tip_fast : Fast (fun z : (ℕ × ℕ) × Record => tip z.1 z.2) := by sorry

theorem print_terminals (K : ℕ) :
    Writes cost (query params) (fun q => code (Rows.mk (terminals K q.1))) := by sorry

def directVolume (K : ℕ) (x : Instance) :=
  ((terminals K x).map fun z => (rootQFT z).length).sum

def directCharge (K : ℕ) (q : Instance × ℕ) := cost q + directVolume K q.1

theorem terminal_length {zs : List Instance} (h : z ∈ zs) :
    (rootQFT z).length ≤ (zs.map fun y => (rootQFT y).length).sum := by sorry

theorem terminal_streams (K : ℕ) (b : Bool) :
    ∃ S : ∀ z : Instance, List (Slot (rootWidth z)),
      (∀ z, (S z).map Slot.g = if b then dagger (rootQFT z) else rootQFT z) ∧
      Writes (directCharge K) (query params) (fun q => code
        (Rows.mk ((terminals K q.1).map fun z => description (S z) q.2))) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Row Encoding Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ordinary gate overhead, uniform basis program and recursive
circuit satisfy one *equality* of lengths. The padding pairs are
included, so the length of this very transform pays the public-input
program writer. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Ticket clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity cost dispatch print_addresses machine machine_length
  padding padding_run padding_size factor factor_pos weight_cap logSize clock_budget)
open RecursionNode (scaling)
open InteractionLayerNext (Layer61)
open RowHalvingScale (Bounded)
open TransformReduction (Machine streamCost data lengthAt directed_cost absorb)
open Recursion (radius weight)
open SmallUniform (targetCost)
variable {K t e : ℕ} {V₀ T : Machine} {x : Instance}

theorem marker_length (K : ℕ) (T : Machine) (h : valid x) :
    (machine K (data T) x).length = 2*x.1 +
      ((markers K x).map (fun b => (T b.unpair.1).2.length)).sum := by sorry

theorem fits (h : valid x) (a : ℕ) :
    SmallCycleControl.registers 0 ≤ (GateBounds.narrow Main.data x.1 x.2.1).wires + a := by sorry

theorem no_effect {n : ℕ} (h : SmallCycleControl.registers 0 ≤ n)
    (k : ℕ) (u : Circuit n) : run (padding h k ++ u) = run u := by sorry

theorem target (K c e r : ℕ) {v : ℝ} (hv : 0 ≤ v) (hx : valid x) :
    let L := clock K x
    let P := (L^2)^e
    let H := scaling x.1 (width x) P v * (L:ℝ)^r
    let V : ℕ := 2*L^6*x.1*P
    let d := c+7+2*e*(1+⌈v⌉₊)+r+1
    2*(x.1:ℝ) + (count L x.1 e c + (V:ℝ)*(1+H)) ≤
      targetCost (weight v) (factor K ^ d) d x := by sorry

/-- The padding has empty address and tensor logs. With that convention
the lengths of the recursive circuit and of the physical uniform layer
program differ by exactly the ordinary gates of Algorithm 5.1. -/
theorem transform (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (rates : ∀ L : ℕ, 1000 ≤ L → K ≤ L^2 →
      TransformReduction.LocalRates V₀ t L v r) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧ ∀ x : Instance, valid x →
    let L := clock K x
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (lib : Library) (ts : Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
      (names K x true).Perm (markers K x) ∧ (names K x true).reverse = names K x false ∧
      Billed (Extended (Lock T)) u (2*x.1+k) (names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) (2*x.1+k) (names K x false) ∧
      u.length = k + (machine K (data T) x).length ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧
      Bounded (2*L^6*x.1*((L^2)^e)) (radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
      Billed (Extended lib) u (2*x.1+j) s ∧ Billed (Extended lib) (dagger u) (2*x.1+j) s.reverse ∧
      natural x ≤ u.length ∧ (u.length:ℝ) ≤ targetCost (weight v) J c x ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by sorry

open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open Polynomial (X eval_X)

/-- Three printers at one clock. The complete stack program, all TM keys,
and both gate descriptions of the placed basis-call bank fit the clock
already charged as a summand of the transform length. -/
theorem charged_delivery (K : ℕ) (hT : InteractionLayerNext.Printed T) :
    let C := machine K (data T)
    let w := charge params C
    Writes w (query params) (fun q => code (Driver.output K q.1)) ∧
    Writes w (query params) (fun q => code (Rows.mk (markers K q.1))) ∧
    (∃ y, Writes w (query params) y ∧ ∀ q, describes C q (y q)) ∧
    (∃ y, Writes w (query params) y ∧ ∀ q, describes (fun x => dagger (C x)) q (y q)) := by sorry

end FourierSchur.RowEncoding

end
end

-- Transform Reduction Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One fixed T before the public key. The uniform circuit here is
the block of basis invocations only. Routed Fourier assembly and
the transformation implemented by the full circuit are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open InteractionLayerNext (Goal Printed Layer61 Rows52)
open RowCircuitGenerator (Ticket clock depth width tape dispatch restore recover valid
  eps cap precision ticks_bounds capacity common machine machine_length machine_empty)
open RecursionNode (Tree Deck Site program volume scaling)
open RowHalvingScale (Bounded)
open RecursionNodePrint (table)
open Recursion (radius radius_nonneg weight)
open FourierSchur.Uniform (Instance params)
open GateBounds (narrow)
open SmallUniform (targetCost)
open Model QueryPhysical
variable {V T : Machine} {t N₀ e r : ℕ} {v : ℝ} {x : Instance}

def Audit (V T : Machine) (K e : ℕ) (x : Instance) : Prop :=
  let L := clock K x
  let d := depth K x
  let W := width x
  let P := (L^2)^e
  let zs := tape L d x.1 W 1
  let C := machine K (data T) x
  common K (widths T) x ≤ max (SmallCycleControl.registers 0) (x.1*P) ∧
  ∃ (p : Deck) (lib : Library) (ts : Ticket → List ℕ),
    Tree L d x.1 W 1 p ∧
    (dispatch K x).vals.map (restore L ∘ recover) = p.requests ∧
    Record V T lib L e zs ts ∧
    volume p.requests ≤ 2*L^6*x.1 ∧
    (∀ i ∈ table L d x.1 W 1, ∀ u s w : ℕ,
      Site.extend u s w ∈ program L i.1 i.2.1 →
      FourRows V T lib L (min i.1 (s*w)) u s w (i.2.2.1+4) e) ∧
    let l := zs.flatMap (worklist ts)
    Bounded (volume p.requests * P) (radius x.1 W * P) l ∧
    ∃ g ≤ 2*x.1 + volume p.requests * P,
      Billed (Extended lib) C g l ∧ Billed (Extended lib) (dagger C) g l.reverse

theorem audit (layer : Layer61 V T t N₀ e) (rows : Rows52 V T t N₀ e)
    (hv : 0 ≤ v) (hx : valid x) (hs : LocalRates V t (clock N₀ x) v r) :
    Audit V T N₀ e x := by sorry

theorem fixed_printer (goal : Goal) (hV : Printed V) (ht : 2 ≤ t) :
    ∃ (K e : ℕ) (T : Machine), Printed T ∧ Layer61 V T t K e ∧ Rows52 V T t K e ∧
      Model.Generation.Uniform params (common K (widths T)) (machine K (data T)) ∧
      Model.Generation.Uniform params (common K (widths T))
        (fun x => dagger (machine K (data T) x)) ∧
      (∀ x, valid x = false → machine K (data T) x = []) ∧
      ∀ v : ℝ, 0 ≤ v → ∀ r : ℕ,
      ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
      ∀ x : Instance, valid x → LocalRates V t (clock K x) v r →
        Audit V T K e x ∧
        ((machine K (data T) x).length:ℝ) ≤ targetCost (weight v) J c x ∧
        (narrow Main.data x.1 x.2.1).both (targetCost (weight v) J c x) (eps x) := by sorry

end FourierSchur.TransformReduction

end
end

-- Row Circuit Generator Terminal Volume
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The cost of all terminal Fourier calls, with multiplicities in the
actual traversal, including the subtrees of every internal record. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open SmallUniform (PacketBoth rootQFT rootFit)
open RecursionNodePrint (Record table usable usable_iff child_usable)
variable {K L n W d A : ℕ} {x : Instance}

def total (rs : List Record) := (rs.map Prod.fst).sum

theorem total_children {xs : List (ℕ × ℕ)} (g : ℕ × ℕ → List Record)
    (h : ∀ i ∈ xs, total (g i) ≤ 2*i.1) :
    total (xs.flatMap g) ≤ 2*(xs.map Prod.fst).sum := by sorry

theorem forest_capacity (hu : usable L n W) (d A : ℕ) :
    total (table L d n W A) ≤ 2*n := by sorry

theorem sum_terminal {B : ℝ} (hB : 0 ≤ B) (rs : List Record)
    (h : ∀ r ∈ rs, r.1 ≤ ((clock K x)^5)^4 →
      ((rootQFT (terminal (clock K x) r)).length:ℝ) ≤ r.1*B) :
    (((rs.flatMap fun r => (tip (settings K x) r).vals).map
      (fun z => (rootQFT z).length)).sum:ℝ) ≤ total rs * B := by sorry

theorem volume_terminal :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      (directVolume K x:ℝ) ≤ 2*x.1*(J*(clock K x:ℝ)^e) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Terminal Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary direct calls in the depth-first traversal are already
concrete circuits. Each one, with its own precision, works on the same
clean common register and retains the same length after placement. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallUniform (PacketBoth rootQFT rootFit rootKey rootWidth rawWidth rawCapacity
  widen widen_run widen_length)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {K : ℕ} {x : Instance} {N m n : ℕ} {G δ : ℝ}

def directKey (x : Instance) : Address := (rootKey x,false,0)
def bank (K : ℕ) (x : Instance) := (terminals K x).map directKey
def wires (K : ℕ) (x : Instance) := register rawWidth (bank K x)

theorem bank_volume : ((bank K x).map fun a => (rawCapacity a.1).length).sum = directVolume K x := by sorry

theorem directKey_fast : Fast directKey := by sorry

theorem bank_print (K : ℕ) :
    Writes cost (query params) (fun q => code (Rows.mk (bank K q.1))) := by sorry

theorem bank_streams (K : ℕ) :
    ∃ S : ∀ a : Address, List (Slot (rawWidth a.1)),
      (∀ a, (S a).map Slot.g = gates rawCapacity a) ∧
      Writes (directCharge K) (query params) (fun q =>
        code (Rows.mk ((bank K q.1).map fun a => description (S a) q.2))) := by sorry

theorem widen_packet {hn : SchurSlice.W n ≤ m} {C : Circuit m}
    (h : PacketBoth hn C G δ) (hw : m ≤ N) :
    PacketBoth (hn.trans hw) (widen hw C) G δ := by sorry

theorem fitted {z : Instance} (h : z ∈ terminals K x) : rootWidth z ≤ wires K x := by sorry

theorem key_exact (z : Instance) :
    gates rawCapacity (directKey z) = rootQFT z := by sorry

theorem line_packet {z : Instance} (hw : rootWidth z ≤ N)
    (ht : PacketBoth (rootFit z) (rootQFT z) G δ) :
    PacketBoth ((rootFit z).trans hw) (lineGate rawCapacity N (directKey z)) G δ := by sorry

theorem placed_terminals :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ∀ z ∈ terminals K x, ∃ h : rootWidth z ≤ wires K x, ∃ A : ℕ,
        PacketBoth ((rootFit z).trans h)
          (lineGate rawCapacity (wires K x) (directKey z))
          ((z.1:ℝ)*J*(clock K x:ℝ)^e) (Real.exp (-(A:ℝ)*clock K x)) ∧
        ∃ r ∈ (traversal K x).vals, z = terminal (clock K x) r ∧ A = r.2.2.1 := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Terminal Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single public machine for the actual small Fourier subcircuits,
including the common width, adjoint output and total length. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (Stream)
open SmallUniform (rawCapacity rawWidth)
open SKInput (Slot description)
open Polynomial (X eval_X)

theorem wires_fit (K : ℕ) (x : Instance) :
    SmallCycleControl.registers 0 ≤ wires K x := by sorry

def directMachine (K : ℕ) (x : Instance) : Circuit (wires K x) :=
  padding (wires_fit K x) (natural x) ++
    block rawCapacity (wires K x) (bank K x)

theorem direct_length (K : ℕ) (x : Instance) :
    (directMachine K x).length = 2*natural x + directVolume K x := by sorry

theorem direct_empty (K : ℕ) {x : Instance} (h : valid x = false) :
    directMachine K x = [] := by sorry

theorem direct_run (K : ℕ) (x : Instance) :
    run (directMachine K x) = run (block rawCapacity (wires K x) (bank K x)) := by sorry

theorem uniform_direct (K : ℕ) :
    Model.Generation.Uniform params (wires K) (directMachine K) ∧
    Model.Generation.Uniform params (wires K) (fun x => dagger (directMachine K x)) := by sorry

theorem direct_size :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ((directMachine K x).length:ℝ) ≤ 2*x.1*(1+J*(clock K x:ℝ)^e) := by sorry

end FourierSchur.RowCircuitGenerator

end
end
