import Reference.Permutations.SignedTransposition
import Reference.Permutations.SignCost
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.CollectiveSwaps.Paths
import Reference.Recursion.RecursiveTransformMixed

-- Recursive Transform Resources
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Resource bounds for both directions of the actual interleaved gate
stream. All temporal and dimensional multiplicities are inferred from
the printed program. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open FourierSchur.Uniform (Instance params)
open Model QueryPhysical
open TransformReduction (Machine actual data)
open RowCircuitGenerator (Ticket clock valid entries restore directVolume)
open Recursion (radius)
open RowHalvingScale (Bounded)
open RowEncoding (script)
variable {K e : ℕ} {x : Instance} {V T : Machine} {lib : Library}
  {ts : Ticket → List ℕ}

theorem aggregate (K : ℕ) (hx : valid x) :
    let L := clock K x
    let rs := (entries K x).vals.map (restore L)
    RecursionNode.volume rs ≤ 2*L^6*x.1 ∧
      ∀ r ∈ rs, max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ radius x.1 (RowCircuitGenerator.width x) := by sorry

theorem expenses (hx : valid x)
    (ht : ∀ z ∈ (entries K x).vals, actual V T lib (clock K x) e z (ts z)) (b : Bool) :
    let L := clock K x
    let P := (L^2)^e
    let G := 2*L^6*x.1*P
    let port := radius x.1 (RowCircuitGenerator.width x) * (P:ℝ)
    let c := interleaved T K b x
    let l := script K x ts b
    ∃ g ≤ 2*x.1 + directVolume K x + G, Bounded G port l ∧
      Billed (Extended lib) c g l ∧ Billed (Extended lib) (dagger c) g l.reverse := by sorry

theorem counted (T : Machine) (K : ℕ) (hx : valid x) (b : Bool) :
    (interleaved T K b x).length =
      (RowCircuitGenerator.machine K (data T) x).length + directVolume K x := by sorry

theorem excess :
    ∃ J : ℝ, ∃ r : ℕ, 0 < J ∧ ∀ (T : Machine) (K : ℕ) (x : Instance), valid x → ∀ b,
      ((interleaved T K b x).length:ℝ) ≤
        (RowCircuitGenerator.machine K (data T) x).length + 2*x.1*(J*(clock K x:ℝ)^r) := by sorry

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Leaf Enc
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ordered encoder and its inverse at each public rectangle are
certified on a single physical circuit. Its Fourier keys are the very
three entries printed by the common-register machine. -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open Model
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (clock traversal valid den)
open RecursionNodePrint (Record usable usable_iff)
open RecursionNode (Site program)
open SmallUniform (rootQFT)
open RowEncoding (Lock)
open RecursiveCompiler.Direct.Hodge (base attached device Device)
open TransformReduction (Box)
variable {K d v L n M : ℕ} {x : Instance} {r : Record}

def Wired (L M d v : ℕ) (hd : 1 ≤ d) (B δ : ℝ) :=
  ∃ E : Box, Device (Lock bank) E M d v hd B δ
    ((plan L (d*v) v).map (fun a => a.2.2)) ∧
    ∃ zs : List (Interval bank E.1), ∃ c : Circuit E.1,
      Interval.fold zs c = E.2 ∧ zs.map Interval.code = plan L (d*v) v ∧
      (Interval.times zs c : ℝ) ≤ B ∧ E.2.length = Interval.times zs c + amount (plan L (d*v) v)

theorem wire {B δ : ℝ} {hd : 1 ≤ d} {E : Box}
    (h : Device (Lock bank) E M d v hd B δ ((plan L (d*v) v).map (fun a => a.2.2))) :
    Wired L M d v hd B δ := by sorry

theorem ordered :
    ∃ C J : ℝ, ∃ c e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ∀ r ∈ (traversal K x).vals, ∀ d v, Site.leaf d v ∈ program (clock K x) r.1 r.2.1 →
        let n := d*v
        let L := clock K x
        let δ := Real.exp (-(((r.2.2.1+7:ℕ):ℝ)*L))
        Located K x (n,v,den L) (n*J*(L:ℝ)^e) (δ/80) ∧
        ∀ M, 1 ≤ M → ∀ hd : 1 ≤ d, Wired L M d v hd (base M d v (C*n*(L:ℝ)^c)) δ := by sorry

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Recursive Compiler Splice Roles
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every valid permutation site has the required simultaneous width and square-root peak bound. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}

theorem raise_peak {n : ℕ} {C : Circuit n} {h : ℝ} (p : Paid lib C J X h) (h' : h≤H) :
    Paid lib C J X H := by sorry

def peak (L M d e : ℕ) := (3*min (d:ℝ) (Real.sqrt M))*(L:ℝ)^(2*e)

theorem shape (x : Input L M r w) (h : w≤d) :
    (M:ℝ)/r ≤ 3*min (d:ℝ) (Real.sqrt M) := by sorry

theorem peak_bound (x : Input L M r w) (h : w≤d) (e : ℕ) :
    ((M:ℝ)/r)*(L:ℝ)^(2*e) ≤ peak L M d e := by sorry

def portFee (L M r w e : ℕ) :=
  Permutation.constant*(M*L^(2*(e+8))) + total L M r w

def siteFee (L M r w e : ℕ) :=
  portFee L M w r e + portFee L M r w e + (SignPost.cost M+SignSort.preCost M)

def gap (a : ℝ) (L : ℕ) := Real.exp (-a*L)

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compose the actual permutation circuits on the public physical table in both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}

def orient (T : Machine) (q : ℕ) (E : Cell) :=
  steps q E (Permutation.device T (exchanged q)) (Permutation.device T q)

theorem orient_print (ht : Printed T) (hu : Printed U) :
    Printed (fun q => orient T q (U q)) := by sorry

theorem site_port (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (hw : w ≤ d) (i : ℕ) :
    let z := job L M r w ⌈a⌉₊ i
    Permutation.exact_output x (Permutation.device T z) a ∧
    Paid (joinBank table (L^2)) (Permutation.device T z).2
      (portFee L M r w e) (M*L^(2*(e+8))) (peak L M d e) := by sorry

theorem oriented (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (y : Input L M w r) (hw : w ≤ d) (hr : r ≤ d)
    (i : ℕ) (he : Enc E M w r (by have := (RowHalvingScale.data y).2.2.1; omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J X (peak L M d e)) :
    let z := orient T (job L M r w ⌈a⌉₊ i) E
    Enc z M r w (by have := (RowHalvingScale.data x).2.2.1; omega)
      (δ+gap a L+gap a L) ∧
    bothWays (joinBank table (L^2)) z (J+siteFee L M r w e)
      (X+2*(M*L^(2*(e+8)))) (peak L M d e) := by sorry

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Exit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From an ordered encoder at full height to one complementary permutation call on the same wires. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}

open RecursionNodeTrans (fourier all_height)
open RectRegisters (W)

def terminal (p u : Cell) := chain p (directed u true)

theorem terminal_move (hm : 2≤M) {p u : Cell} (h : Enc p M M w (by omega) δ)
    (g : ∀ x : Domain M M w, Maps u (InitWires.src x.val) (permuted hm x) ε)
    (x : Domain M M w) :
    Maps (terminal p u) (fourier x) (InitWires.src x.val) (δ+ε) := by sorry

theorem terminal_action (hm : 2≤M) {p u : Cell} (h : Enc p M M w (by omega) δ)
    (g : ∀ x : Domain M M w, Maps u (InitWires.src x.val) (permuted hm x) ε) :
    ∃ hw : W M ≤ (terminal p u).1,
      Direct.Explicit.Restricted.Action (F:=directed (terminal p u) true) w hw (δ+ε) := by sorry

end FourierSchur.RecursiveCompiler.Splice

end
end
