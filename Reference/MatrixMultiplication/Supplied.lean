import Reference.CircuitAssembly.Xor
import Reference.CircuitAssembly.Horner
import Reference.CollectiveSwaps.WideBranches
import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.MatrixMultiplication.Compact
import Reference.TensorPowers.Diagonal
import Reference.Workspace.Ledger
import Reference.TensorPowers.Rate
import Reference.TensorPowers.SubstituteExact
import Reference.CircuitAssembly.Budget
import Reference.TensorPowers.Depth
import Reference.ExteriorPowers.ExteriorTintPlace
import Reference.CollectiveSwaps.Seed
import Reference.CollectiveSwaps.WideOutput
import Reference.CircuitAssembly.Charge
import Reference.CircuitAssembly.DyadicBinary
import Reference.Interactions.CollectiveSimulation
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.RowOperations.RowHalvingPaidAssembly

-- Main Horner Supplied
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! If the matrix is already supplied, its two signed components are
extended directly to the accumulator width. No Taylor approximation is
made. Both directions preserve the exact bit pattern of the control. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family span)
open ShearGatesWords (Block pack read)
open ShearGatesNumbers (decode)
open ShearGatesCost (Reg)
open ShearGatesPhysical (relative)
open NandCompiler (join)
variable {n w p κ d q : ℕ} {τ : ℝ} {f g u e r : ℕ → ℕ}

theorem signed_extend (h : p ≤ w) (hw : 0 < w) (x : BitVec p) :
    (BitVec.ofInt w x.toInt).toInt = x.toInt := by sorry

theorem widen_decode (h : p ≤ w) (hw : 0 < w) (d : ℕ) (x : Block n p) :
    decode d (pack w (read x)) = decode d x := by sorry

def wrap (hn : 0 < n) (hp : 0 < p) (hw : 0 < w) (hq : 0 < q)
    (A : BinaryMap (regWidth n w q) (regWidth n w q)) :
    BinaryMap (regWidth n p q) (regWidth n p q) :=
  let X := duo (sp hn hp) (sp hn hp) (extend hn hp hw) (extend hn hp hw)
  let C := BinaryMap.fst (sz hn hp) (planeWidth n q)
  let Z := BinaryMap.snd (size n p) (pl hn hq)
  let B := BinaryMap.snd (size n w) (pl hn hq)
  C.pair (B.comp (A.comp ((X.comp C).pair Z)))

theorem wrap_run (hn : 0 < n) (hp : 0 < p) (hw : 0 < w) (hq : 0 < q)
    {A : BinaryMap (regWidth n w q) (regWidth n w q)} (x : Reg n p q) (y : Reg n w q)
    (ha : ComputesBits A (reg (pack w (read x.1),x.2)) (reg y)) :
    ComputesBits (wrap hn hp hw hq A) (reg x) (reg (x.1,y.2)) := by sorry

theorem wrap_print (hf : Fast f) (hp : Fast u) (hw : Fast g) (hq : Fast e)
    (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (h₂ : ∀ i, 0 < g i) (h₃ : ∀ i, 0 < e i)
    {A : ∀ i, BinaryMap (regWidth (f i) (g i) (e i)) (regWidth (f i) (g i) (e i))}
    (ha : WordPrinted A) :
    WordPrinted (fun i => wrap (hn i) (h₁ i) (h₂ i) (h₃ i) (A i)) := by sorry

theorem wrap_count (hn : 0 < n) (hp : 0 < p) (hw : 0 < w) (hq : 0 < q)
    (A : BinaryMap (regWidth n w q) (regWidth n w q)) :
    (wrap hn hp hw hq A).count = A.count := by sorry

def wide (p κ d : ℕ) := p+d+1+2*κ
theorem positive (p κ d : ℕ) : 0 < wide p κ d := by sorry

theorem fit (p κ d : ℕ) : d+1+2*κ ≤ wide p κ d := by sorry

theorem fits (p κ d : ℕ) : p ≤ wide p κ d := by sorry

variable (F : Family τ) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ)

def send (d : ℕ) :=
  wrap hn hp (positive p κ d) (two_pos hk)
    (pushTriple F hn (positive p κ d) (two_pos hk) (fit p κ d))

def undo (d : ℕ) :=
  wrap hn hp (positive p κ d) (two_pos hk)
    (pullTriple F hn (positive p κ d) (two_pos hk) (fit p κ d))

theorem send_run (d : ℕ) (x : Reg n p (2*κ)) :
    ComputesBits (send F hn hp hk d) (reg x) (reg (relative (decode d) (2*κ) x)) := by sorry

theorem undo_run (d : ℕ) (x : Reg n p (2*κ)) :
    ComputesBits (undo F hn hp hk d) (reg x) (reg ((relative (decode d) (2*κ)).symm x)) := by sorry

def wires (d : ℕ) := bridgeRoom (send F hn hp hk d) (undo F hn hp hk d)
def gates (d : ℕ) : Circuit (wires F hn hp hk d) := codec (send F hn hp hk d) (undo F hn hp hk d)

theorem space (d : ℕ) : regWidth n p (2*κ) ≤ wires F hn hp hk d := by sorry

theorem gates_run (d : ℕ) (x : Reg n p (2*κ)) :
    run (gates F hn hp hk d) (basisPad (wires F hn hp hk d) (reg x)) =
      basisPad (wires F hn hp hk d) (reg (relative (decode d) (2*κ) x)) := by sorry

end FourierSchur.MainHorner.Supplied

end
end

-- Main Horner Supplied Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The supplied-matrix circuit has no Taylor loop. Its width plus gate
count in either direction is bounded by a fixed sixth power. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family span)
open ShearGatesBudget (parameter)
variable {n p κ d : ℕ} {τ : ℝ} {f u e r : ℕ → ℕ}
variable (F : Family τ)

theorem cap_gates (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    wires F hn hp hk d + (gates F hn hp hk d).length ≤
      1600 * cap F hn (positive p κ d) := by sorry

def fee := (1600:ℝ) * (30+F.K) * 2^6

theorem fee_pos : 0 < fee F := by sorry

theorem charged (hτ : Rank.omega < τ) (hn : 0 < n) (hp : 0 < p)
    (hk : 2 ≤ κ) (hd : d ≤ p) :
    ((wires F hn hp hk d + (gates F hn hp hk d).length:ℕ):ℝ) ≤
      fee F * (n:ℝ)^τ * (parameter n p κ:ℝ)^6 := by sorry

theorem maps_print (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small r)
    (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i) :
    WordPrinted (fun i => send F (hn i) (h₁ i) (hk i) (r i)) ∧
    WordPrinted (fun i => undo F (hn i) (h₁ i) (hk i) (r i)) := by sorry

theorem gates_print (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small r)
    (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i) :
    Uniform parameters (fun i => wires F (hn i) (h₁ i) (hk i) (r i))
      (fun i => gates F (hn i) (h₁ i) (hk i) (r i)) := by sorry

theorem gates_binary (hf : Fast f) (hp : Fast u) (hκ : Fast e)
    (hd : Fast r) (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i)
    (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => wires F (hn i) (h₁ i) (hk i) (r i))
      (fun i => gates F (hn i) (h₁ i) (hk i) (r i)) := by sorry

end FourierSchur.MainHorner.Supplied

end
end

-- Main Horner Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generating the framed shear directly from binary word lengths. The output
contains a copy of each bit of the matrix. This pays for the unary loop
counter used by the Horner printer, including at one-bit precision. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family incoming outgoing)
open MainCount (Driver)
open DigitalPulse.Edge.Binary (result)

variable {τ : ℝ} {a p κ : ℕ} {l f u e r : ℕ → ℕ}

theorem output_copy {n m : ℕ} (F : BinaryMap n m) (G : BinaryMap m n) :
    m ≤ (codec F G).length := by sorry

theorem frame_capacity (ha : 2 ≤ a) (L p κ t b : ℕ) :
    p ≤ (frameGate ha L p κ t b).length := by sorry

theorem shear_capacity (F : Family τ) (D : Driver) (ha : 2 ≤ a)
    (hp : 0 < p) (hk : 2 ≤ κ) (L d : ℕ) :
    p ≤ (shear F D ha hp hk L d).length := by sorry

theorem shear_binary (F : Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Fast u) (hκ : Small e) (hd : Fast r)
    (ha : ∀ i, 2 ≤ f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i)
    (hv : ∀ i, LinearOccupationSort.bits (MainShearEnd.modes (f i)) ≤ e i+1)
    (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i))
      (fun i => shear F D (ha i) (h₁ i) (hk i) (l i) (r i)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Horner Compact Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generating the framed shear directly from binary word lengths. The output
contains a copy of each bit of the matrix. This pays for the unary loop
counter used by the Horner printer, including at one-bit precision. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open MainCount (Driver)

variable {τ : ℝ} {a p κ : ℕ} {l f u e r : ℕ → ℕ}

theorem shear_capacity (F : MainSpace.Family τ) (D : Driver) (ha : 2 ≤ a)
    (hp : 0 < p) (hk : 2 ≤ κ) (L d : ℕ) :
    p ≤ (shear F D ha hp hk L d).length := by sorry

theorem shear_binary (F : MainSpace.Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Fast u) (hκ : Small e) (hd : Fast r)
    (ha : ∀ i, 2 ≤ f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i)
    (hv : ∀ i, LinearOccupationSort.bits (MainShearEnd.modes (f i)) ≤ e i+1)
    (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i))
      (fun i => shear F D (ha i) (h₁ i) (hk i) (l i) (r i)) := by sorry

end FourierSchur.MainHorner.Compact

end
end

-- Main Tensor Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The unsegmented circuit on every positive capacity up to the square of
the alphabet. It has one missing-call template and four uses of the actual
binary Fourier program, or a local bypass for a single letter. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {a p d l q : ℕ} {τ : ℝ} (hτ : Rank.omega < τ)
variable {H L P E Q : ℕ → ℕ}

def algorithmWidth (l : ℕ) (ha : 2 ≤ a) (hp : 0 < p) (d q : ℕ) :=
  rowWidth (physical hτ) countDriver psRootExtra l ha hp d (12*q)

def algorithm (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d q : ℕ) :
    Circuit (algorithmWidth hτ l ha hp d q) :=
  row (physical hτ) countDriver psRoot hl ha hp d (12*q)

theorem algorithm_error (l : ℕ) (hq : 0 < q) :
    (multiplicity l:ℝ)*(1/((3*(12*q):ℕ):ℝ)) + 9/((12*q:ℕ):ℝ) ≤ 1/(q:ℝ) := by sorry

theorem algorithm_8_1 (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ)
    (ht : l ≤ a^2) (hq : 0 < q) :
    acts l p d ha (algorithm hτ hl ha hp d q) (1/(q:ℝ)) ∧
    (algorithm hτ hl ha hp d q).length =
      (row (physical hτ) countDriver omitted hl ha hp d (12*q)).length +
        multiplicity l * (psRoot (l,a,3*(12*q))).length := by sorry

theorem algorithm_8_1_generated (hL : Fast L) (hA : Fast H) (hP : Small P) (hD : Small E)
    (hQ : Fast Q) (hl : ∀ i, 0 < L i) (ha : ∀ i, 2 ≤ H i) (hp : ∀ i, 0 < P i) :
    Fast (fun i => algorithmWidth hτ (L i) (ha i) (hp i) (E i) (Q i)) ∧
    Uniform parameters (fun i => algorithmWidth hτ (L i) (ha i) (hp i) (E i) (Q i))
      (fun i => algorithm hτ (hl i) (ha i) (hp i) (E i) (Q i)) ∧
    Uniform parameters (fun i => algorithmWidth hτ (L i) (ha i) (hp i) (E i) (Q i))
      (fun i => dagger (algorithm hτ (hl i) (ha i) (hp i) (E i) (Q i))) := by sorry

theorem algorithm_8_1_gates :
    ∃ G, IsPolynomial G ∧ ∀ {a p l d q : ℕ} (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p),
      l ≤ a^2 → 0 < q → d ≤ p →
      ((algorithm hτ hl ha hp d q).length:ℝ) ≤
        (a:ℝ)^τ * (G (radix a p (12*q)):ℝ) +
          (multiplicity l:ℝ) * ((psRoot (l,a,3*(12*q))).length:ℝ) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Node
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Inserting the generated segment gate words into the node tariff. The
subtracted lengths are exactly those of the child programs, without their
widths, and every occurrence is charged even if requests coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open ElementarySize (IsPolynomial)
open SchurSlice (W)
open Recursion (Node segmentSize radius weight)
open RecursionNode (invoice residueCost)
open scoped Classical
variable {m w s R : ℕ} {p b X : ℝ} (F : Shears (2+p)) (D : MainCount.Driver)
variable {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))

def generatedLength (x : pvParameter) : ℝ := (U x).length

def rowLength (s : ℕ) (z : ℕ × ℕ) : ℝ :=
  if ha : 2 ≤ z.1 then
    ((substitute F D (diagonal U) ha (by omega : 0 < fractionAt z.2 + 3)
      (fractionAt z.2) (target z.1 s z.2) s).length:ℝ)
  else 0

def outerLength (s : ℕ) (z : ℕ × ℕ) : ℝ :=
  if ha : 2 ≤ z.1 then
    ((substitute F D omitted ha (by omega : 0 < fractionAt z.2 + 3)
      (fractionAt z.2) (target z.1 s z.2) s).length:ℝ)
  else 0

theorem row_length_eq (s : ℕ) (z : ℕ × ℕ) (ha : 2 ≤ z.1) :
    rowLength F D U s z = outerLength F D s z +
      ((keys z.1 s z.2).map (generatedLength U)).sum := by sorry

def generatedBill (w s : ℕ) (calls tensors : List (ℕ × ℕ)) : ℝ :=
  ((calls.map (fun c => (c.1,min w c.1,c.2))).map (generatedLength U)).sum +
    (tensors.map (rowLength F D U s)).sum

theorem row_list_eq (s : ℕ) (tensors : List (ℕ × ℕ))
    (ha : ∀ z ∈ tensors, 2 ≤ z.1) :
    (tensors.map (rowLength F D U s)).sum = (tensors.map (outerLength F D s)).sum +
      ((tensors.flatMap (fun z => keys z.1 s z.2)).map (generatedLength U)).sum := by sorry

theorem bill_eq (w s : ℕ) (calls tensors : List (ℕ × ℕ)) (ha : ∀ z ∈ tensors, 2 ≤ z.1) :
    generatedBill F D U w s calls tensors = (tensors.map (outerLength F D s)).sum +
      ((dispatch w s calls tensors).map (generatedLength U)).sum := by sorry

theorem map_le_total {α : Type} {f g : α → ℝ} (l : List α) (h : ∀ z ∈ l, f z ≤ g z) :
    (l.map f).sum ≤ (l.map g).sum := by sorry

theorem residue_charge (hτ : Rank.omega < 2+p) :
    ∃ G, IsPolynomial G ∧ ∀ {s R : ℕ} {b : ℝ}, 0 < s → (G R:ℝ) ≤ b →
      ∀ z : ℕ × ℕ, 2 ≤ z.1 → Nat.clog 2 z.1 ≤ R → z.2 ≤ R →
        outerLength F D s z ≤ residueCost p s z.1 * b := by sorry

theorem dispatch_children (Y : Node m w b) (X : ℝ) (g : ℕ → ℕ → ℝ)
    {calls tensors : List (ℕ × ℕ)}
    (hc : List.ofFn Y.d = calls.map Prod.fst) (ht : List.ofFn Y.a = tensors.map Prod.fst)
    (hg : ∀ z ∈ dispatch w (segmentSize (radius m w) X) calls tensors,
      generatedLength U z ≤ g z.1 z.2.1) :
    ((dispatch w (segmentSize (radius m w) X) calls tensors).map (generatedLength U)).sum
      ≤ Y.children X g := by sorry

theorem node_bill (hτ : Rank.omega < 2+p) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {m w R : ℕ} {b X : ℝ} (Y : Node m w b),
      (G R:ℝ) ≤ b → ∀ {calls tensors : List (ℕ × ℕ)},
      List.ofFn Y.d = calls.map Prod.fst → List.ofFn Y.a = tensors.map Prod.fst →
      (∀ z ∈ tensors, 2 ≤ z.1 ∧ Nat.clog 2 z.1 ≤ R ∧ z.2 ≤ R) →
      ∀ (g : ℕ → ℕ → ℝ),
      (∀ z ∈ dispatch w (segmentSize (radius m w) X) calls tensors,
        generatedLength U z ≤ g z.1 z.2.1) →
      m * b + generatedBill F D U w (segmentSize (radius m w) X) calls tensors ≤
        Y.work p X + Y.children X g := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Lemma33
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 3.3 with the actual matrix-controlled tensor program. The gate
identity counts every unrestricted Fourier call. A second statement records
the uniform precision sufficient for replacing those four circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open ElementarySize (IsPolynomial)
open SmallEraseTM (parameters)
open ShearEndEncoder (threshold)
open SchurSlice (W)
variable {τ : ℝ} (hτ : Rank.omega < τ) {L l a p d : ℕ}

theorem lemma_3_3 (A c : ℝ) :
    ∃ G, IsPolynomial G ∧ ∀ {L l a p d : ℕ} (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p),
      1 ≤ L → l ≤ a^2 → (a:ℝ) ≤ Real.exp (c * L) → (p:ℝ) ≤ (L:ℝ)^c → d ≤ p →
      let q := demand A L
      let T := algorithm hτ hl ha hp d q
      let u := (psRoot (l,a,3*(12*q))).length
      acts l p d ha T (Real.exp (-A*L)) ∧
      T.length = (row (physical hτ) countDriver omitted hl ha hp d (12*q)).length +
        multiplicity l * u ∧
      (T.length:ℝ) ≤ (a:ℝ)^τ * (G L:ℝ) + (multiplicity l:ℝ)*u ∧
      Real.exp (-((rate A:ℝ)+6)*L) ≤ 1/((3*(12*q):ℕ):ℝ) := by sorry

theorem lemma_3_3_replace {B : pvParameter → ℕ}
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (A : ℝ)
    (hL : 1 ≤ L) (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (ht : l ≤ a^2)
    (hu : 2 ≤ l → pvShort l a (U (l,a,3*(12*demand A L))) (Real.exp (-((rate A:ℝ)+6)*L))) :
    let q := demand A L
    let T := row (physical hτ) countDriver U hl ha hp d (12*q)
    acts l p d ha T (Real.exp (-A*L)) ∧
      T.length = (row (physical hτ) countDriver omitted hl ha hp d (12*q)).length +
        multiplicity l * (U (l,a,3*(12*q))).length := by sorry

theorem lemma_3_3_generated {H K P E R : ℕ → ℕ} (A : ℝ)
    (hL : Fast K) (hA : Fast H) (hP : Small P) (hD : Small E) (hR : Small R)
    (hl : ∀ i, 0 < K i) (ha : ∀ i, 2 ≤ H i) (hp : ∀ i, 0 < P i) :
    let w := fun i => algorithmWidth hτ (K i) (ha i) (hp i) (E i) (demand A (R i))
    let T := fun i => algorithm hτ (hl i) (ha i) (hp i) (E i) (demand A (R i))
    Fast w ∧ Uniform parameters w T ∧ Uniform parameters w (fun i => dagger (T i)) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Standalone
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit workspace and length of the standalone generated implementation
for arbitrary interval sizes, with no Fourier-family assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open RecursionNode (tensorCalls invoice segmentList fourierList)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open ElementarySize (IsPolynomial const)
open scoped Classical
variable {a s v R : ℕ} {τ : ℝ} (hτ : Rank.omega < τ)

theorem installed_width :
    ∃ G, IsPolynomial G ∧ ∀ {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      (installedWidth hτ ha (by omega : 0 < fractionAt v+3) (fractionAt v) s v:ℝ)
        ≤ (a:ℝ)^τ * (G R:ℝ) := by sorry

theorem installed_gates :
    ∃ P G, IsPolynomial P ∧ IsPolynomial G ∧ ∀ {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      ((installed hτ ha (by omega : 0 < fractionAt v+3) (fractionAt v) s v).length:ℝ) ≤
        (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (P R:ℝ)) +
          4 * (a:ℝ)^2 * (first a s:ℝ)^3 * (G R:ℝ) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Binary Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exponent used in the segment size is rounded once, independently
of the binary input. This avoids having to evaluate real powers on a TM.
The rounded parameter retains the contractive tariff on the actual keys. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits A2TM
open SchurSlice (W)
open ElementarySize (IsPolynomial)
open Recursion (radius segmentSize weight overhead)
variable {p : ℝ} {b m w : ℕ}

variable (F : Shears (2+p)) (D : MainCount.Driver)

theorem paid_node (hτ : Rank.omega < 2+p) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {m w R b : ℕ} (Y : Recursion.Node m w b),
      2 ≤ m → 1 ≤ w → 2 ≤ b → G R ≤ b → ∀ {calls tensors : List (ℕ × ℕ)},
      List.ofFn Y.d = calls.map Prod.fst → List.ofFn Y.a = tensors.map Prod.fst →
      (∀ z ∈ tensors, 2 ≤ z.1 ∧ Nat.clog 2 z.1 ≤ R ∧ z.2 ≤ R) →
      let s := binarySegment m w (compression p b)
      (∀ z ∈ dispatch w s calls tensors,
        generatedLength U z ≤ allowance p b z.1 z.2.1) →
      (m:ℝ) * b + generatedBill F D U w s calls tensors ≤ allowance p b m w := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Paid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The polynomial is selected before the child programs, the input, and
all depth labels. One larger tariff suffices for the generated words. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open EffectiveLibraryBits
open ElementarySize (IsPolynomial)
open SchurSlice (W)
open Recursion (Node)
variable {p : ℝ} (F : Shears (2+p)) (D : MainCount.Driver)

theorem paid_polynomial (hτ : Rank.omega < 2+p) :
    ∃ P : Polynomial ℕ, ∀ k,
      Fast (tariff P k) ∧ IsPolynomial (fun L => 16 * (tariff P k L)^ratePower p) ∧
      ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
        {m w L : ℕ} (Y : Node m w ((L:ℝ)^k)),
        2 ≤ m → 1 ≤ w → ∀ {calls tensors : List (ℕ × ℕ)},
        List.ofFn Y.d = calls.map Prod.fst → List.ofFn Y.a = tensors.map Prod.fst →
        (∀ z ∈ tensors, 2 ≤ z.1 ∧ Nat.clog 2 z.1 ≤ L ∧ z.2 ≤ depthBits L m) →
        let b := tariff P k L
        let s := binarySegment m w (compression p b)
        (∀ z ∈ dispatch w s calls tensors,
          generatedLength U z ≤ allowance p b z.1 z.2.1) →
        (m:ℝ) * (L:ℝ)^k + generatedBill F D U w s calls tensors ≤ allowance p b m w := by sorry

end FourierSchur.MainTensor

end
end

-- Main Swap Wide Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A full recursive encoding with the true native slot circuitry.
Every input with polylogarithmic radius uses only concrete ordinary
gates. No swap hypothesis or wider layer oracle is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open EffectiveLibraryBits
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (clock valid width eps entries machine)
open TransformReduction (Machine data)
open RecursionNode (digitalTolerance)
open RowEncoding (Lock names markers)
open Recursion (radius weight)
open SmallUniform (targetCost)
variable {V T : Machine} {k t K H L : ℕ}

def blank : Library := fun _ _ _ => False

def low (k L : ℕ) (R : ℝ) := R ≤ (((L^2)^k:ℕ):ℝ)

theorem sparse_enough (h : Ratio.Works V k t K) (ht : 2 ≤ t)
    (hk : K ≤ H) (hm : minimum ≤ H) :
    Enough V (fun _ => blank) t H 0 0 (low k) := by sorry

def Computation (V T : Machine) (H e : ℕ) (J c : ℝ) (x : Instance) :=
  let L := clock H x
  let Q := GateBounds.narrow Main.data x.1 x.2.1
  ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (U : Circuit (Q.wires+a)) (j : ℕ),
    (∀ z ∈ (entries H x).vals, Actual V T blank L e z (ts z)) ∧
    (RowEncoding.names H x true).Perm (markers H x) ∧ (RowEncoding.names H x true).reverse = RowEncoding.names H x false ∧
    Billed (Extended (Lock T)) U (2*x.1+j) (RowEncoding.names H x true) ∧
    Billed (Extended (Lock T)) (dagger U) (2*x.1+j) (RowEncoding.names H x false) ∧
    U.length = j + (RowCircuitGenerator.machine H (data T) x).length ∧
    x.1 ≤ U.length ∧ (U.length:ℝ) ≤ targetCost (fun n _ => (n:ℝ)) J c x ∧
    ∀ y z, Q.valid y z → ‖y‖ = 1 →
      ‖Model.run U (clean Q.wires a y) - clean Q.wires a z‖ ≤ eps x ∧
      ‖Model.run (dagger U) (clean Q.wires a z) - clean Q.wires a y‖ ≤ eps x

theorem bounded_radius (k : ℕ) :
    ∃ (V T : Machine) (t H e : ℕ) (J c : ℝ), Generated V ∧
      Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = room V e q) ∧
      Layer V T t H e ∧ 0 < J ∧ 0 < c ∧
      ∀ x : Instance, valid x → low k (clock H x) (radius x.1 (width x)) →
        Computation V T H e J c x := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Physical Unified
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The slot program is fixed before taking either traversal or the local
reduction. Its library still indexes the physical payload by both capacities
and by the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical OriginalAlphabet
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open TransformReduction (Machine)
open EffectiveLibraryBits (Fast)
variable {V T : Machine} {G R : Polynomial ℕ} {t K e : ℕ}
variable {lib : ℕ → ℕ → ℕ → Library}

theorem exact_pool.all (hp : exact_pool V lib G R t K) : access V lib t K := by sorry

theorem from_pool (hp : exact_pool V lib G R t K) (ht : 2 ≤ t)
    (hl : InteractionLayerNext.Layer61 V T t K e) :
    whole V T lib K e ∧ at_node V T lib K e := by sorry

theorem tensor_network {τ : ℝ} (hτ : Rank.omega < τ) :
    let cpu := MainTensor.compactSource hτ
    let market := poolWith (engine:=cpu) 1 10 growthRate
    ∃ (V T : Machine) (G R : Polynomial ℕ) (t K e : ℕ),
      2 ≤ t ∧ InteractionLayerNext.Printed V ∧ exact_pool V market G R t K ∧
      Fast (fun q => (T q).1) ∧ InteractionLayerNext.Layer61 V T t K e ∧
      InteractionLayerNext.Rows52 V T t K e ∧ execution V T K e ∧
      (∀ A B : ℝ, 0 < A → rows_run V T t K e A B) ∧
      whole V T market K e ∧ at_node V T market K e := by sorry

end FourierSchur.MainPhysical

end
end

-- Exterior Flow Widen Tariff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Translate a polynomial bill on an exponential precision parameter
to the reciprocal-accuracy tariff used by Corollary I.2. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Circuit dagger_cost)
open Control (place_length)
open SmallUniform (widen_length sendBits transferPrefix_length)
open ExteriorMask (Family)
open MainSwap (precision)
variable {b t c p q K n : ℕ} {τ : ℝ} {F : Circuit n}

theorem use_length (p q K b : ℕ) (F : Circuit n) :
    (useWide p q K b F).length = F.length + 2*(count p q+1) := by sorry

def tariff (c : ℕ) (P : Polynomial ℕ) := P + Polynomial.C (8*c) * Polynomial.X + 8

theorem issue_length {V : Family} {P : Polynomial ℕ} (hτ : 0 ≤ τ) (hb : 1 ≤ b)
    (h : ((V b (2*t)).2.length:ℝ) ≤ (b:ℝ)^τ * (P.eval t:ℕ)) (p c : ℕ) :
    ((issue V c b t p).2.length:ℝ) ≤ (b:ℝ)^τ * ((tariff c P).eval t:ℕ) := by sorry

def exponent (b q : ℕ) := Nat.clog 2 (max b q)

theorem range (hb : 2 ≤ b) (hq : 3 ≤ q) :
    1 ≤ exponent b q ∧ (b:ℝ) ≤ Real.exp (exponent b q) ∧
      Real.exp (-(exponent b q:ℝ)) ≤ 1/(q:ℝ) := by sorry

theorem level_log (hb : 2 ≤ b) (hq : 3 ≤ q) :
    (exponent b q:ℝ) ≤ (2/Real.log 2) * Real.log ((b:ℝ)*q) := by sorry

theorem logarithmic (P : Polynomial ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ b q : ℕ, 2 ≤ b → 3 ≤ q →
        ((P.eval (exponent b q):ℕ):ℝ) ≤ C * Real.log ((b:ℝ)*q)^d := by sorry

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end
