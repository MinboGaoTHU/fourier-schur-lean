import Reference.CircuitAssembly.Budget
import Reference.Interactions.LedgerChosen
import Reference.Workspace.Ledger
import Reference.Interactions.SharePulse
import Reference.TensorPowers.Rate
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.AlphabetCircuits.GridSurround
import Reference.QueryCircuits.QueryScanSort
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.NextPrintGrid

-- Main Tensor Depth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Precision of the physical replacement along an entire descent.
Each binary key needs only additively many bits per level. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits A2TM
open LabelConversion (digits)
open Recursion (Node)
open ElementarySize (IsPolynomial index const)
variable {m w a X L v : ℕ} {b : ℝ}

theorem bits_increment (s v : ℕ) (ha : Nat.clog 2 a ≤ L) :
    digits (3*target a s v) ≤ v + (2*L+8) := by sorry

theorem child_half {i : ℕ} (Y : Node m w b) {calls : List (ℕ × ℕ)}
    (hc : List.ofFn Y.d = calls.map Prod.fst) (hi : i ∈ calls.map Prod.fst) : 2*i ≤ m := by sorry

theorem key_half {z : FourierSchur.Uniform.Instance} (hX : 2 ≤ X)
    (hz : z ∈ keys a (binarySegment m w X) v) : 2*z.1 ≤ m := by sorry

def depthBits (L m : ℕ) := L + (L-Nat.clog 2 m)*(2*L+8)
def totalBits (L : ℕ) := L + L*(2*L+8)

theorem totalBits_poly : IsPolynomial totalBits := by sorry

theorem depthBits_le (L m : ℕ) : depthBits L m ≤ totalBits L := by sorry

theorem depth_step {i : ℕ} (hm : 2 ≤ m) (hi : 2*i ≤ m) (hL : Nat.clog 2 m ≤ L) :
    depthBits L m + (2*L+8) ≤ depthBits L i := by sorry

theorem precision_descent (Y : Node m w b) (hm : 2 ≤ m) (hX : 2 ≤ X)
    (hL : Nat.clog 2 m ≤ L) {calls tensors : List (ℕ × ℕ)}
    (hc : List.ofFn Y.d = calls.map Prod.fst)
    (hd : ∀ z ∈ calls, digits z.2 ≤ depthBits L m + (2*L+8))
    (ht : ∀ z ∈ tensors, Nat.clog 2 z.1 ≤ L ∧ z.2 ≤ depthBits L m)
    {x : FourierSchur.Uniform.Instance} (hx : x ∈ dispatch w (binarySegment m w X) calls tensors) :
    2*x.1 ≤ m ∧ digits x.2.2 ≤ depthBits L x.1 ∧ depthBits L x.1 ≤ totalBits L := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary implementation of the scheduled tensor lookup. The inputs
are the node capacity, width, tariff base, alphabet, precision denominator
and call index in that order. Invalid indices return the zero key. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.MainTensor.Binary
open SmallUniform A2TM EffectiveLibraryBits
open LabelConversion (digits)
open FourierSchur.Uniform (Instance)

def pack (m w b a q j : ℕ) :=
  Nat.pair m (Nat.pair w (Nat.pair b (Nat.pair a (Nat.pair q j))))
def m (z : ℕ) := z.unpair.1
def w (z : ℕ) := z.unpair.2.unpair.1
def b (z : ℕ) := z.unpair.2.unpair.2.unpair.1
def a (z : ℕ) := z.unpair.2.unpair.2.unpair.2.unpair.1
def q (z : ℕ) := z.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
def j (z : ℕ) := z.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

def clock (m b a q : ℕ) :=
  Nat.clog 2 m + Nat.clog 2 b + Nat.clog 2 a + digits q

def s (p : ℝ) (z : ℕ) := binarySegment (m z) (w z) (compression p (b z))
def v (z : ℕ) := depthBits (clock (m z) (b z) (a z) (q z)) (m z)
def answer (p : ℝ) (z : ℕ) : ℕ × Instance :=
  (count (a z) (s p z), lookup (a z) (s p z) (v z) (j z))

theorem inputs (p : ℝ) : Fast a ∧ Fast (s p) ∧ Small v ∧ Fast j := by sorry

theorem answer_fast (p : ℝ) : Fast (answer p) := by sorry

theorem answer_at (p : ℝ) (M W B C Q J : ℕ) :
    let out := answer p (pack M W B C Q J)
    let step := binarySegment M W (compression p B)
    let depth := depthBits (clock M B C Q) M
    let stream := keys C step depth
    out.1 = stream.length ∧
    stream[J]? = (if J < out.1 then some out.2 else none) ∧
    (out.1 ≤ J → out.2 = (0,0,0)) := by sorry

theorem answer_size (z : ℕ) :
    v z ≤ totalBits (clock (m z) (b z) (a z) (q z)) := by sorry

theorem answer_depth (z : ℕ) :
    Nat.clog 2 (a z) ≤ v z ∧ digits (q z) ≤ v z := by sorry

theorem numeric_error {k n : ℕ} (hk : digits n ≤ k) :
    ((2:ℝ)^k)⁻¹ ≤ 1/((n:ℝ)+1) := by sorry

theorem answer_error (z : ℕ) :
    ((2:ℝ)^v z)⁻¹ ≤ 1/((q z:ℝ)+1) := by sorry

end FourierSchur.MainTensor.Binary

end
end

-- Main Tensor Grow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single polynomial tariff pays for the node and every tensor site
at every permissible depth of the recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.MainTensor
open Recursion (Node)
open ElementarySize (IsPolynomial const index)
open EffectiveLibraryBits
open SmallUniform (polynomial_fast)
variable {m w : ℕ} {A B : ℝ}

def enlarge (Y : Node m w A) (h : A ≤ B) : Node m w B where
  k := Y.k
  d := Y.d
  j := Y.j
  a := Y.a
  nontrivial := Y.nontrivial
  half := Y.half
  mass := Y.mass.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))
  bound i := (Y.bound i).trans (mul_le_mul_of_nonneg_left h (Recursion.radius_nonneg ..))

def tariff (P : Polynomial ℕ) (k L : ℕ) := 2 + L^k + P.eval (totalBits L)

theorem tariff_facts (P : Polynomial ℕ) (k L : ℕ) :
    2 ≤ tariff P k L ∧ (L:ℝ)^k ≤ (tariff P k L:ℝ) ∧
    P.eval (totalBits L) ≤ tariff P k L := by sorry

theorem tariff_poly (P : Polynomial ℕ) (k : ℕ) : IsPolynomial (tariff P k) := by sorry

theorem tariff_fast (P : Polynomial ℕ) (k : ℕ) : Fast (tariff P k) := by sorry

theorem allowance_poly (p : ℝ) (P : Polynomial ℕ) (k : ℕ) :
    IsPolynomial (fun L => 16 * (tariff P k L)^ratePower p) := by sorry

theorem tariff_search {M W L : ℕ → ℕ} (p : ℝ) (P : Polynomial ℕ) (k : ℕ)
    (hm : Fast M) (hw : Fast W) (hl : Fast L) :
    Fast (fun i => binarySegment (M i) (W i) (compression p (tariff P k (L i)))) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error recurrence for arbitrary alphabets and actual segment requests.
At a child the precision increases by at most a fixed additive number of
bits per logarithmic scale. In particular there is no multiplication of
the required accuracy exponent at the next tensor step. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.MainTensor
open FourierSchur.Uniform (Instance)
open LabelConversion (digits)
variable {a m w L X v q : ℕ} {A c : ℝ}

def precisionRate (A : ℝ) := ⌈A / Real.log 2⌉₊

theorem precision_rate (hA : 0 ≤ A) :
    A ≤ (precisionRate A : ℝ)*Real.log 2 ∧
    (precisionRate A : ℝ)*Real.log 2 ≤ A + Real.log 2 := by sorry

theorem precision_error (hA : 0 ≤ A) (L : ℕ) :
    ((2:ℝ)^(precisionRate A*L))⁻¹ ≤ Real.exp (-A*L) := by sorry

def increment (c : ℝ) := (2*(rate c:ℝ) + 9)*Real.log 2

theorem segment_suffices (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (a:ℝ) ≤ Real.exp (c*L))
    (s : ℕ) :
    Real.exp (-(A + increment c)*L) ≤ 1/((3*target a s (precisionRate A*L):ℕ):ℝ) := by sorry

theorem digits_error (hq : 0 < q) (hv : digits q ≤ v) :
    ((2:ℝ)^v)⁻¹ ≤ 1/(q:ℝ) := by sorry

theorem child_error {z : Instance} (hm : 2 ≤ m) (hX : 2 ≤ X)
    (hL : Nat.clog 2 m ≤ L) (ha : Nat.clog 2 a ≤ L)
    (hz : z ∈ keys a (binarySegment m w X) (depthBits L m)) :
    ((2:ℝ)^depthBits L z.1)⁻¹ ≤ 1/(z.2.2:ℝ) := by sorry

end FourierSchur.MainTensor

end
end

-- Exterior Sparse Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Clean preparation of a one-bit exterior directory. One NOT per
vacant row writes the high address bit. The slot count and prefix
length are binary parameters of the generating machine. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Model.Generation
open SmallUniform (bitNot not_run uniform_not uniform_range)
open Toffoli (flipAt flip_same flip_other)
open NandCompiler (ket zeros)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical
variable {N m r : ℕ}

def offset (s p j : ℕ) := s + j*(p+1) + p

def high (s p m N : ℕ) : Bits N :=
  fun i => decide (∃ j < m, i.val = offset s p j)

theorem high_at (s p m : ℕ) (i : Fin N) :
    high s p m N i = true ↔ ∃ j < m, i.val = offset s p j := by sorry

def pin (s p : ℕ) (h : 0 < N) (j : ℕ) : Fin N :=
  ⟨offset s p j % N,Nat.mod_lt _ h⟩

theorem pin_val {s p i : ℕ} (h : 0 < N) (hc : s+m*(p+1) ≤ N) (hi : i < m) :
    (pin s p h i).val = offset s p i := by sorry

theorem high_update {s p : ℕ} (h : 0 < N) (hc : s+m*(p+1) ≤ N) (hr : r < m) :
    flipAt (pin s p h r) (high s p r N) = high s p (r+1) N := by sorry

def stage (s p m : ℕ) (h : 0 < N) : Circuit N :=
  (List.range m).flatMap fun j => [bitNot (pin s p h j)]

theorem stage_length (s p m : ℕ) (h : 0 < N) : (stage s p m h).length = m := by sorry

theorem stage_run (s p : ℕ) (h : 0 < N) (hc : s+m*(p+1) ≤ N) :
    run (stage s p m h) (ket (zeros N)) = ket (high s p m N) := by sorry

variable {S P M A : ℕ → ℕ}

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem stage_uniform (hs : Fast S) (hp : Fast P) (hm : Fast M) (ha : Fast A)
    (h : ∀ z, 0 < A z) :
    Uniform parameters A (fun z => stage (S z) (P z) (M z) (h z)) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Main Space Print Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Output-sensitive row generation with independently indexed subregisters -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5900
noncomputable section
namespace FourierSchur.MainInstall.Sequencer
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open SmallUniform SmallEraseTM
open InteractionLayerNext (Printed Installed Receipt reserve reserve_uniform reserve_eq slotLibrary)
variable {W K A : ℕ → ℕ} {n m M N d D G R a r : ℕ} {δ : ℝ}
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
variable {F : ℕ → ℕ → Σ n, Circuit n} {B : ℕ → ℕ → ℕ}

def row (n a : ℕ) (v : Σ n, Circuit n) : Circuit n :=
  reserve ⟨a+v.1,SchurControl.carry a v.2⟩ n

theorem row_eq (v : Σ n, Circuit n) (h : a+v.1 ≤ n) :
    row n a v = block a h v.2 := by sorry

theorem row_length (v : Σ n, Circuit n) (h : a+v.1 ≤ n) :
    (row n a v).length = v.2.length := by sorry

theorem row_uniform (hw : Fast W) (ha : Fast A) (hv : Printed V) :
    Uniform parameters W (fun q => row (W q) (A q) (V q)) := by sorry

def tape (n r : ℕ) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n) : Circuit n :=
  (List.range r).flatMap fun i => row n (off i) (cells i)

theorem tape_length (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (h : ∀ i<r, off i+(cells i).1 ≤ n) :
    (tape n r off cells).length =
      ((List.range r).map (fun i => (cells i).2.length)).sum := by sorry

theorem emits (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (h : ∀ i<r, off i+(cells i).1 ≤ n) (hp : ∀ i<r, 0<(cells i).2.length) :
    r ≤ (tape n r off cells).length := by sorry

def atIndex {α : Type} (f : ℕ → ℕ → α) (z : ℕ) := f z.unpair.1 z.unpair.2

theorem printed (hw : Fast W) (hk : Fast K)
    (ha : Fast (atIndex B)) (hf : Printed (atIndex F))
    (h : ∀ q, ∀ i<K q, B q i + (F q i).1 ≤ W q)
    (hp : ∀ q, ∀ i<K q, 0<(F q i).2.length) :
    Printed (fun q => ⟨W q,tape (W q) (K q) (B q) (F q)⟩) := by sorry

theorem bill (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (price : ℕ → ℕ) (calls : ℕ → List ℕ)
    (h : ∀ i<r, off i+(cells i).1 ≤ n)
    (hc : ∀ i<r, Billed (Extended lib) (cells i).2 (price i) (calls i)) :
    Billed (Extended lib) (tape n r off cells)
      ((List.range r).map price).sum ((List.range r).flatMap calls) := by sorry

theorem receipt (hi : Installed V lib N M D G R δ) (hd : d ≤ D)
    (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (price : ℕ → ℕ) (calls : ℕ → List ℕ)
    (h : ∀ i<r, off i+(cells i).1 ≤ n)
    (hc : ∀ i<r, Billed (Extended (slotLibrary V N M d D)) (cells i).2 (price i) (calls i)) :
    let indices := List.range r
    let k := (indices.map price).sum
    let ks := indices.flatMap calls
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) (tape n r off cells) k g ks l := by sorry

end FourierSchur.MainInstall.Sequencer

end
end

-- Main Space Print Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Total printing for an unbounded binary number of possibly empty calls

A cancelling two-gate pair pays for each index. On valid calls the action is
unchanged, even in superposition, and both bills include the extra gates. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainInstall.Sequencer
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open SmallUniform SmallEraseTM
open InteractionLayerNext (Printed Installed Receipt slotLibrary)
open InteractionLayerNext.Slot (stamp stamp_length stamp_run stamp_uniform)
variable {W K : ℕ → ℕ} {n M N d D G R r : ℕ} {δ : ℝ}
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
variable {F : ℕ → ℕ → Σ n, Circuit n} {B : ℕ → ℕ → ℕ}

def marked (h : 0<n) (r : ℕ) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n) : Circuit n :=
  (List.range r).flatMap fun i => row n (off i) (cells i) ++ stamp h

theorem marked_length (hn : 0<n) (r : ℕ) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n) :
    (marked hn r off cells).length = (tape n r off cells).length + 2*r := by sorry

theorem marked_run (hn : 0<n) (r : ℕ) (off : ℕ → ℕ)
    (cells : ℕ → Σ n, Circuit n) (x : Space n) :
    run (marked hn r off cells) x = run (tape n r off cells) x := by sorry

theorem marked_printed (hw : Fast W) (hn : ∀ q, 0<W q) (hk : Fast K)
    (ha : Fast (atIndex B)) (hf : Printed (atIndex F)) :
    Printed (fun q => ⟨W q,marked (hn q) (K q) (B q) (F q)⟩) := by sorry

theorem marked_bill (hn : 0<n) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (price : ℕ → ℕ) (calls : ℕ → List ℕ)
    (h : ∀ i<r, off i+(cells i).1 ≤ n)
    (hc : ∀ i<r, Billed (Extended lib) (cells i).2 (price i) (calls i)) :
    Billed (Extended lib) (marked hn r off cells)
      (((List.range r).map price).sum + 2*r) ((List.range r).flatMap calls) := by sorry

theorem marked_receipt (hi : Installed V lib N M D G R δ) (hd : d ≤ D)
    (hn : 0<n) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (price : ℕ → ℕ) (calls : ℕ → List ℕ)
    (h : ∀ i<r, off i+(cells i).1 ≤ n)
    (hc : ∀ i<r, Billed (Extended (slotLibrary V N M d D)) (cells i).2 (price i) (calls i)) :
    let indices := List.range r
    let k := (indices.map price).sum + 2*r
    let ks := indices.flatMap calls
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) (marked hn r off cells) k g ks l := by sorry

end FourierSchur.MainInstall.Sequencer

end
end

-- Main Space Print Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact accounting for the two orientations of each controlled call,
including the two identity gates reserved by the binary enumerator. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.MainInstall.Sequencer

def twiceKeys (r : ℕ) (K : ℕ → ℕ) :=
  (List.range r).flatMap (fun j => [K j,K j])

def volume (r : ℕ) (K : ℕ → ℕ) :=
  ((List.range r).map K).sum

theorem twice_sum (r : ℕ) (K : ℕ → ℕ) :
    (twiceKeys r K).sum = 2*volume r K := by sorry

theorem price_bound {r G : ℕ} {K w : ℕ → ℕ}
    (hb : ∀ j<r, 0<K j ∧ w j ≤ K j*G) :
    ((List.range r).map (fun j => 14*(w j+1))).sum + 2*r + (twiceKeys r K).sum*G ≤
      volume r K * (16*G+16) := by sorry

end FourierSchur.MainInstall.Sequencer

end
end

-- Main Space Print Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary requests with variable orientation, capacity and address.
No lower bound on the number of gates emitted by the recursive call
is needed for generation. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainInstall.Sequencer
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open InteractionLayerNext (slotKey slotKey_fast Printed Installed slotLibrary Receipt single_bill)
open InteractionLayerNext.Rows (directed printed_signed)
variable {N M d D G R n r : ℕ} {V : ℕ → Σ n, Circuit n} {lib : Library} {δ : ℝ}
variable {W K H Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

abbrev Item := ℕ × ℕ × Bool

def cell (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Item) :=
  directed (V (slotKey N x.1 D x.2.1)) x.2.2

def load (V : ℕ → Σ n, Circuit n) (N D : ℕ)
    (hn : 0<n) (r : ℕ) (off : ℕ → ℕ) (x : ℕ → Item) :=
  marked hn r off (fun j => cell V N D (x j))

theorem load_printed {x : ℕ → ℕ → Item}
    (hv : Printed V) (hh : Fast H) (hy : Fast Y)
    (hw : Fast W) (hn : ∀ q, 0<W q) (hk : Fast K)
    (ha : Fast (atIndex B)) (hx : Fast (atIndex x)) :
    Printed (fun q => ⟨W q,load V (H q) (Y q) (hn q) (K q) (B q) (x q)⟩) := by sorry

def eligible (M d : ℕ) (x : Item) :=
  0 < x.1 ∧ x.1 ≤ M ∧ 0 < x.2.1 ∧ x.2.1 ≤ d

theorem cell_bill {x : Item} (hx : eligible M d x) :
    Billed (Extended (slotLibrary V N M d D)) (cell V N D x).2 0 [x.1] := by sorry

theorem cell_length (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Item) :
    (cell V N D x).2.length = (V (slotKey N x.1 D x.2.1)).2.length := by sorry

theorem load_verified (h : Installed V lib N M D G R δ) (hd : d ≤ D)
    (hn : 0<n) {off : ℕ → ℕ} {x : ℕ → Item}
    (hx : ∀ j<r, eligible M d (x j)) (ho : ∀ j<r, off j + (x j).1*G ≤ n) :
    let ks := (List.range r).map (fun j => (x j).1)
    let c := load V N D hn r off x
    (∀ z, run c z = run (tape n r off (fun j => cell V N D (x j))) z) ∧
    c.length = ((List.range r).map (fun j =>
      (V (slotKey N (x j).1 D (x j).2.1)).2.length)).sum + 2*r ∧
    ∃ g ≤ 2*r + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) c (2*r) g ks l := by sorry

end FourierSchur.MainInstall.Sequencer

end
end
