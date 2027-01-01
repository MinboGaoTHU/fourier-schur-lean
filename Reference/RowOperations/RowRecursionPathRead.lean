import Reference.Interactions.PriceChecked
import Reference.RowOperations.RowCutBound
import Reference.RowOperations.RowRecursionSplitLength
import Reference.QueryCircuits.QueryKeyBase
import Reference.QueryCircuits.QueryKeyCost
import Reference.SchurTransform.RefinementCircuit
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.HarmonicAnalysis.HaarGramBound
import Reference.TensorPowers.ControlledTransform
import Reference.Interactions.LayoutReady
import Reference.Interactions.QueryCapacity
import Reference.SchurTransform.LabelConversion
import Reference.CircuitPrimitives.WidthSubset
import Reference.Interactions.ApproximateDesigns
import Reference.Hecke.PhaseCorrection

-- Row Recursion Path Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, lines 5–7. Extract both paths and the length from
the four coordinate fields of the genuine Fourier output packet. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPath
open Model BitCircuit RoutingCircuit CutWidthProjection
open AppendRoute (Digit Reg path paths encoded size digit_val)
open RowRecursionSplit (unitPrice moveDigit readPrice read_length)
open HeckeEncoding (Labels)
open CutRatioDelete (row row_lt)
open RectWire (Packet pkt)
variable {M N d v k : ℕ}

abbrev Item (M N d v : ℕ) := {q : Inputs M d v // q.1.val ≤ N}

def frame (i : Item M N d v) : Packet N :=
  pkt (AppendPort.resize i.val i.property).val

def clock (i : Item M N d v) := i.val.1

def compact (i : Item M N d v) := paths M i.val.2.val

def field (i : Item M N d v) (j : Fin N) (z : Fin 4) :=
  (frame i).data (finProdFinEquiv (j,z)).succ

def rowIndex (b : Bool) : Fin 4 := if b then 2 else 0

def colIndex (b : Bool) : Fin 4 := if b then 3 else 1

theorem row_field (i : Item M N d v) (b : Bool) (j : Fin N) (hj : j.val < (clock i).val) :
    (field i j (rowIndex b)).val = row i.val.2.val b ⟨j.val,hj⟩ := by sorry

theorem col_field (i : Item M N d v) (b : Bool) (j : Fin N) (hj : j.val < (clock i).val) :
    (field i j (colIndex b)).val =
    (Tableaux.col ((PathMarginals.turn b i.val.2.val).2.1.val.symm ⟨j.val,hj⟩)).val := by sorry

theorem field_pad (i : Item M N d v) (j : Fin N) (hj : (clock i).val ≤ j.val) (z : Fin 4) :
    field i j z = 0 := by sorry

theorem path_at (hc : d ≤ 2*M) (p : Labels k d) (b : Bool) (j : Fin M) (hj : j.val < k) :
    (path M p b j).val = row p b ⟨j.val,hj⟩ + 1 := by sorry

theorem path_pad (p : Labels k d) (b : Bool) (j : Fin M) (hj : k ≤ j.val) :
    path M p b j = 0 := by sorry

theorem path_pos (hc : d ≤ 2*M) (p : Labels k d) (b : Bool) (j : Fin M) :
    0 < path M p b j ↔ j.val < k := by sorry

def castCost (M : ℕ) := Nat.clog 2 (M+1)*2 + (7*Nat.clog 2 (M+1)+9)

theorem cast_clock {X D : Type} [Encoding D] {s : X → D}
    {x : X → Fin (N+1)} {y : X → Fin (M+1)} (h : From s x 0)
    (e : ∀ i, (x i).val = (y i).val) : From s y (castCost M) := by sorry

def readFee (M : ℕ) := castCost M + (M*unitPrice M + M*unitPrice M)

theorem extract_one (hc : d ≤ 2*M) (b : Bool) :
    From (fun i : Item M N d v => (clock i,frame i))
      (fun i => path M i.val.2.val b) (M*unitPrice M) := by sorry

theorem extract (hc : d ≤ 2*M) :
    From (frame (M:=M) (N:=N) (d:=d) (v:=v)) compact (readFee M) := by sorry

theorem recover_clock (hc : d ≤ 2*M) :
    From (compact (M:=M) (N:=N) (d:=d) (v:=v)) clock (readPrice M) := by sorry

end FourierSchur.RowRecursionPath

end
end

-- Discrete Gaussian Error Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A rational perturbation of π is allowed at the level of the Taylor
argument. Hence no lower bound on a nonzero Taylor coefficient is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian GridWindow MeasureTheory Finset Polynomial
open scoped Real

def Safe (c : ℕ) (q : ℝ) : Prop := π ≤ q ∧ q - π ≤ 2 * tolerance (2*c+16)

theorem perturbation (c : ℕ) {q : ℝ} (hq : Safe c q) :
    4 * (budget (c+4) 0 : ℝ) * (q / π - 1) ≤ tolerance (c+4+2) := by sorry

theorem exponent_budget (c : ℕ) {q x : ℝ} (hq : Safe c q)
    (hx : x^2 ≤ 8 * (budget (c+4) 0:ℝ)) :
    let y := √(q / π) * x
    x^2 ≤ y^2 ∧ y^2 ≤ 10 * (budget (c+4) 0 : ℝ) ∧
      (y^2 - x^2)/2 ≤ tolerance (c+4+2) := by sorry

theorem envelope_shift {x y d : ℝ} (hl : x^2 ≤ y^2) (hu : (y^2 - x^2)/2 ≤ d) :
    ‖envelope x - envelope y‖ ≤ d * ‖envelope x‖ ∧ ‖envelope y‖ ≤ ‖envelope x‖ := by sorry

def truncated (c : ℕ) (q x : ℝ) : ℂ :=
  (linePolynomial (c+4)).eval ((√(q/π) * x:ℝ):ℂ)

theorem shifted_relative (c : ℕ) {q x : ℝ} (hq : Safe c q)
    (hx : x^2 ≤ 8 * (budget (c+4) 0:ℝ)) :
    ‖gaussian x - truncated c q x‖ ≤ 3 * tolerance (c+4+2) * ‖gaussian x‖ := by sorry

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Error Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The entire retained support is representable in c + O(log c)
signed bits. A sign extension preserves the signed label exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian Model BinaryQFT NandCompiler

def extra (c : ℕ) := min (c/2) (Nat.clog 2 (4*(c+1)))
def width (c : ℕ) := c + 2 * extra c

theorem width_le (c : ℕ) : width c ≤ 2*c := by sorry

theorem budget_pow (c : ℕ) (hc : 4 ≤ c) :
    budget (c+4) 0 ≤ 2^(4*extra c - 2) := by sorry

theorem radius_width (c : ℕ) (hc : 4 ≤ c) : radius c ≤ 2^(width c - 1) := by sorry

theorem support (c : ℕ) (hc : 4 ≤ c) (t : ℤ) (ht : Within c t) :
    -(2:ℤ)^(width c - 1) ≤ t ∧ t < (2:ℤ)^(width c - 1) := by sorry

theorem constant_number (l : ℕ) (z : Bool) :
    (number (fun _ : Fin l => z) : ℤ) = ((2:ℤ)^l - 1) * z.toNat := by sorry

def signExtend {w : ℕ} (x : Bits (w+1)) (l : ℕ) :=
  join x (fun _ : Fin l => x (Fin.last w))

theorem sign_extension {w : ℕ} (x : Bits (w+1)) (l : ℕ) :
    signed (label (w+1+l) (signExtend x l)) = signed (label (w+1) x) := by sorry

theorem signed_bits_inj (n : ℕ) :
    Function.Injective (fun i : Bits n => signed (label n i)) := by sorry

theorem sign_image {w l : ℕ} (y : Bits (w+1+l))
    (hy : -(2:ℤ)^w ≤ signed (label _ y) ∧ signed (label _ y) < (2:ℤ)^w) :
    ∃ x : Bits (w+1), signExtend x l = y := by sorry

theorem sign_supported {c w l : ℕ} (hc : 4 ≤ c) (hw : width c = w+1)
    (y : Bits (w+1+l)) (hy : Within c (signed (label _ y))) :
    ∃ x : Bits (w+1), signExtend x l = y := by sorry

end FourierSchur.DiscreteGaussianError

end
end

-- Row Recursion Price Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common linear rescaling of the accuracy parameter supplies the
thresholds and gives explicit polynomial powers in the bounds of (5.4). -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowRecursionPrice
open QueryPulseThreshold (threshold base digits)
open QueryPhysical (squares Priced Proposition71)
variable {L M u s w H p G N r e g : ℕ} {δ C A : ℝ} {lib : QueryPhysical.Library}

def factor (A C : ℝ) (r : ℕ) := threshold A 1 r + ⌈C+1⌉₊ + 1

theorem rescale (h : Input L M u s w) (A C : ℝ) (r : ℕ) :
    let N := factor A C r * L
    L ≤ N ∧ (C+1)*L ≤ N ∧ threshold A 1 r ≤ N := by sorry

theorem polynomial (h : Input L M u s w) (ha : ((s*w:ℕ):ℝ) ≤ Real.exp (C*L))
    (hn : (C+1)*L ≤ N) (hN : threshold A 1 r ≤ N) (hH : H ≤ N^e) :
    allowance M H ≤ M * N^(5+e) := by sorry

/-- Bounds on compiled slot occurrences, without counting the recursive
calls or the surrounding reindexing circuits. -/
theorem tensor_budget (h : Input L M u s w) (ha : ((s*w:ℕ):ℝ) ≤ Real.exp (C*L))
    (hn : (C+1)*L ≤ N) (hN : threshold A 1 r ≤ N) (hH : H ≤ N^e) (hG : G ≤ N^g)
    {ts : List Table} (ht : List.Forall₂ (TableOK H) (changes L M u s w) ts)
    (l : List (Ticket lib p (s+w) G δ)) (hl : l.map Ticket.key = ledger (changes L M u s w) ts) :
    l.length ≤ M*N^(5+e) ∧
    (l.map Ticket.ordinary).sum ≤ M*N^(5+e+g) ∧
    squares (l.flatMap Ticket.calls) ≤ M*N^(5+e+g) ∧
    (∀ b ∈ l.flatMap Ticket.calls, (b:ℝ) ≤ max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^g) ∧
    (l.map Ticket.aux).sum ≤ M*N^(5+e+g) ∧
    (∀ R, Priced lib R → (l.map fun a => a.code.length).sum ≤ M*N^(5+e+g)*(1+R)) := by sorry

end FourierSchur.RowRecursionPrice

end
end

-- Half Overlap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Comparing the large-alphabet state to the expanded smaller state -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.HalfOverlap
open Matrix InitCoherent InitHalving InitDecay InitPromise
open InitLaunch (Domain)
open HalfRoute (Ix)
open HeckeEncoding (Labels)

variable {M k r d j v b : ℕ} {L t : ℝ}

def image (M : ℕ) (h : r ≤ d) (t : ℝ) : Matrix (Ix M d) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M => InitHalving.block (k:=i.val) h t

def expanded (M : ℕ) (h : r ≤ j) (hd : j ≤ d) (t : ℝ) :
    Matrix (Ix M d) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M => InitHalving.B (k:=i.val) h hd t

theorem image_iso (M : ℕ) (h : r ≤ d) (ht : 0 < t) :
    (image M h t)ᴴ * image M h t = 1 := by sorry

theorem expanded_iso (M : ℕ) (h : r ≤ j) (hd : j ≤ d) (ht : 0 < t) :
    (expanded M h hd t)ᴴ * expanded M h hd t = 1 := by sorry

theorem gram_halving (M : ℕ) (h : r ≤ j) (ht : 0 < t) :
    (image M (h.trans (show j ≤ 2*j by omega)) t)ᴴ *
      expanded M h (show j ≤ 2*j by omega) t =
      Matrix.diagonal (fun p => (amplitude M r j t p : ℂ)) := by sorry

theorem loss (M : ℕ) (hb : 1 ≤ b) (hj : 0 < j)
    (hr : r + Encoding.up r b ≤ j) (hl : 0 < L) :
    let D := image M (show r ≤ 2*j by omega) (parameter b j L) -
      expanded M (show r ≤ j by omega) (show j ≤ 2*j by omega) (parameter b j L)
    ‖D.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ 2 * (M * Real.exp (-2*Real.pi*L^2)) := by sorry

open AlphabetMask (Pair)
variable {X : Type} [AddCommMonoid X] [Module ℂ X]

theorem adjoint_sum (h : j ≤ d) (a : Pair k j → ℂ) (ket : Pair k d → X) :
    (∑ y, ((keep h)ᴴ *ᵥ a) y • ket y) = ∑ x, a x • ket (pair h x) := by sorry

theorem expanded_sum (h : r ≤ j) (hd : j ≤ d) (a : Inputs M r → ℂ)
    (ket : Ix M d → X) (t : ℝ) :
    (∑ y, (expanded M h hd t *ᵥ a) y • ket y) =
      ∑ z, (image M h t *ᵥ a) z • ket (HalfRoute.extend hd z) := by sorry

end FourierSchur.HalfOverlap

end
end

-- Haar Truncation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Weighted polynomial estimates on the initial seed state in H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar Finset
open scoped Classical

variable {g r k l m : ℕ}

structure Monomial (g r : ℕ) where
  b : ℕ
  c : ℕ
  n : ℕ
  P : OpenProduct b c g r n
  A : Numerical g r
  B : Numerical g r

def Monomial.degree (p : Monomial g r) := p.b + p.c

theorem Monomial.positive (p : Monomial g r) : 0 < p.degree := by sorry

def Monomial.weight (p : Monomial g r) (R : ℝ) := R^p.degree * (g:ℝ)^p.n

variable [NeZero g] [NeZero r]

structure Regime (m : ℕ) (D : Design (g*r)) (ψ : States k l g r) : Prop where
  hm : 1 ≤ m
  hs : 4*m ≤ g*r
  hk : k ≤ (g*r)*r
  hl : l ≤ (g*r)*r
  design : ∃ L a C : ℝ, 0 ≤ L ∧ Real.log ((g*r:ℕ):ℝ) ≤ a * L ∧ 32*a ≤ C ∧
    D.Good (4*m) (Real.exp (-(C*m*L)))
  unit : ‖ψ‖ = 1

variable {ι : Type*} [Fintype ι]
  {D : Design (g*r)} {ψ : States k l g r}

theorem Regime.term (h : Regime m D ψ) (p : Monomial g r) (hd : p.degree ≤ m+1) :
    ‖p.P.E p.A p.B D ψ‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * p.weight (radius m) ∧
    ‖p.P.trace p.A p.B D ψ‖ ≤ 2 * ((g*r:ℕ):ℝ) * p.weight (radius m) := by sorry

def polyMass (P : ι → Monomial g r) (z : ι → ℂ) (R : ℝ) : ℝ :=
  ∑ i, ‖z i‖ * (P i).weight R

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [NeZero g] [NeZero r] in
theorem polynomial_general (P : ι → Monomial g r) (z : ι → ℂ)
    (f : ι → H) (C : ℝ) (h : ∀ i, ‖f i‖ ≤ C * (P i).weight (radius m)) :
    ‖∑ i, z i • f i‖ ≤ C * polyMass P z (radius m) := by sorry

omit [NeZero g] [NeZero r] in
theorem truncate_general (P : ι → Monomial g r) (z : ι → ℂ)
    (f : ι → H) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, ‖f i‖ ≤ C * (P i).weight (radius m))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hR : radius m ≤ ρ) :
    ρ^m * ‖(∑ i, z i • f i) -
      (∑ i, if (P i).degree ≤ m then z i • f i else 0)‖ ≤
      C * polyMass P z (ρ^2) := by sorry

theorem polynomial_trace (h : Regime m D ψ) (P : ι → Monomial g r) (z : ι → ℂ)
    (hd : ∀ i, (P i).degree ≤ m+1) :
    ‖∑ i, z i • (P i).P.trace (P i).A (P i).B D ψ‖ ≤
      2 * ((g*r:ℕ):ℝ) * polyMass P z (radius m) := by sorry

theorem truncate_defect (h : Regime m D ψ) (P : ι → Monomial g r) (z : ι → ℂ)
    (hd : ∀ i, (P i).degree ≤ m+1)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hR : radius m ≤ ρ) :
    ρ^m * ‖(∑ i, z i • (P i).P.E (P i).A (P i).B D ψ) -
      (∑ i, if (P i).degree ≤ m then z i • (P i).P.E (P i).A (P i).B D ψ else 0)‖ ≤
      Real.sqrt (2 * ((g*r:ℕ):ℝ)) * polyMass P z (ρ^2) := by sorry

end FourierSchur.HaarLoops

end
end

-- Query Narrow Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At a cut, every future block is either underneath a present block
or outside every present block. No loss in the ceiling is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset QuerySegmentsParents QuerySegmentsTemplate QuerySegmentsStatic
open QueryCutLevel QueryCut QuerySegmentsAncestry QueryFlow MixedConnection
open QueryCutTemplate (Matches)
open QueryCapacity (Wire)
variable {S : Type} [Fintype S] [DecidableEq S] {n d w : ℕ} {e : Fin n ≃ S}
  {o : S → Bool} {A B : Finset S} {xs ys : Row S d} {rs : List (Row S d)}
  {v : Space S (Fin d)} {W : HilbertConnection.Op (Space S (Fin d))}

def Guard (e : Fin n ≃ S) (w : ℕ) (rs : List (Row S d)) (v : Space S (Fin d)) :=
  ∀ xs ∈ rs, ∀ A, Used xs A → v ∈ localWord e A d w

def Protects (e : Fin n ≃ S) (o : S → Bool) (w : ℕ) (xs : Row S d)
    (W : HilbertConnection.Op (Space S (Fin d))) :=
  ∀ B, (∀ z ∈ xs, Safe o B z) → ∀ v ∈ localWord e B d w, W v ∈ localWord e B d w

theorem row_protects (e : Fin n ≃ S) (w : ℕ) {zs : List (Wire S (Fin d))}
    {h : ℝ} {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}
    (hm : List.Forall₂ (Matches o h) xs zs)
    (hx : QueryCapacity.Batch o h E I sizes zs) :
    Protects e o w xs (zs.map Prod.snd).prod := by sorry

theorem guard_step (hx : Regular o xs) (hr : Later (xs::rs))
    (hp : Protects e o w xs W) (hg : Guard e w (xs::rs) v) :
    Guard e w rs (W v) := by sorry

theorem guard_sector (hg : Guard e w (xs::rs) v) :
    ∃ u : Sector (sector e xs w), embed e (sector e xs w) u = v := by sorry

end FourierSchur.QueryNarrow

end
end

-- Query Segments Session
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Common physical query budget for an entire retained phase script

The only timing tables required are those actually constructed for each
position in the script. Inverse and conjugate positions use the same
slot budget as forward positions.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsSession
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

abbrev Layers (J : Type) (k d w L r : ℕ) (A : ℝ) :=
  List (Layer J k d w (QuerySegmentsLayer.bits L 2 r (A+6) (1+1)))

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

def Priced (X : Type) (M D L r t : ℕ) (A : ℝ) (ys : Layers J k d w L r A) : Prop :=
  ∃ b f, b ≤ L^t ∧ f ≤ M*L^t ∧ ∀ y ∈ ys, Wired P X (callBits L (A+6) 1 r) M D b f y

def WellFormed (X : Type) (D L r : ℕ) (A : ℝ) (ys : Layers J k d w L r A) : Prop :=
  ys.length ≤ L^6 ∧ (∀ y ∈ ys, Allowed D y.s) ∧ (∀ y ∈ ys, Valid P X L 2 r (A+6) (1+1) y)

def Admissible {m : ℕ} (ys : Query → List (Layer J k d w m))
    (q : Query) (v : X → J → Full k d) :=
  k ≤ w ∨ Width (ys q) v

theorem run (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (hR : R ≤ L^t) (hP : RealEncoding P)
    (l : List Query) (hl : Inside (-1) l) :
    ∃ ys : Query → Layers J k d w L r A,
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      ((∀ q ∈ l, Priced P X M D L r t A (ys q)) →
        ∀ v : X → J → Full k d, normalized P v →
          Ready h (family k d) (Admissible ys) l v →
          TwoWay (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (PhaseLogCalls.run (family k d)
              (l.map (PhaseLogRetained.scale (-(h j))))) (v x j)))
            (l.length * (M * L^(pulseDegree (A+6) 1 r + 4*t + 18)))
            (l.length * Real.exp (-A*L))) := by sorry

end FourierSchur.QuerySegmentsSession

end
end

-- Interaction Layer Evolve Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reading a partial alphabet on the active subword. Terms at a site
outside the window vanish at every coefficient of this slice. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve.Chart
open QueryCapacityPack (Sector)
open Finset QueryPrecision MixedConnection
open Collective (swapSum contractSum dual)
variable {S : Type} [Fintype S] [DecidableEq S] {n d j : ℕ} {c : Chart S n d j}
  {o : S → Bool} {A B : Finset S} {L R : Finset (Fin n)} {a b : Bool}

theorem Side.direct (h : c.Side A L) (u v : Fin j) (x : Sector S d) :
    ∑ s ∈ A, c.slice (letter s (c.alphabet u) (c.alphabet v) x) =
      QueryPrecision.direct L u v (c.slice x) := by sorry

theorem Side.positive (h : c.Side A L) (ha : ∀ i ∈ A, o i = false)
    (u v : Fin j) (x : Sector S d) :
    c.slice (block o A (c.alphabet u) (c.alphabet v) x) =
      QueryPrecision.direct L u v (c.slice x) := by sorry

theorem Side.negative (h : c.Side A L) (ha : ∀ i ∈ A, o i = true)
    (u v : Fin j) (x : Sector S d) :
    c.slice (block o A (c.alphabet u) (c.alphabet v) x) =
      -QueryPrecision.direct L v u (c.slice x) := by sorry

theorem read_coupling (hL : c.Side A L) (hR : c.Side B R)
    (ha : ∀ i ∈ A, o i = a) (hb : ∀ i ∈ B, o i = b)
    (v : Sector S d) :
    c.slice (coupling o A B (univ.map c.alphabet) v) =
      (if a ^^ b then (-1:ℂ) else 1) • interaction j L R (a ^^ b) (c.slice v) := by sorry

end FourierSchur.InteractionLayerEvolve.Chart

end
end

-- Interaction Layer Evolve Expand
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conditioning an entangled state on all occupied letters outside one
slot. The decomposition uses each background word once and includes
the inactive lanes with their fixed zero letter. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve.Chart
open Finset
open Tableaux (Word)
open QueryCapacityPack (Sector)
variable {S : Type} {n d j : ℕ} (c : Chart S n d j)

def background (x : S → Fin d) : Chart S n d j := { c with base := x }
def erase (x : S → Fin d) := (c.background x).restore (fun _ => c.blank)
def take (x : S → Fin d) (i : Fin n) : Fin j :=
  if h : i ∈ c.active then
    Function.extend c.alphabet id (fun _ => c.blank) (x (c.axis ⟨i,h⟩))
  else c.blank

def Ready (x : S → Fin d) := ∀ a : ↥c.active, x (c.axis a) ∈ Set.range c.alphabet

theorem take_pad (x : S → Fin d) : c.Padded (c.take x) := by sorry

theorem take_at (x : S → Fin d) (a : ↥c.active) (u : Fin j)
    (h : x (c.axis a) = c.alphabet u) : c.take x a.val = u := by sorry

theorem take_restore (x : S → Fin d) {w : Word n j} (hw : c.Padded w) :
    c.take ((c.background x).restore w) = w := by sorry

theorem erase_restore (x : S → Fin d) (w : Word n j) :
    c.erase ((c.background x).restore w) = c.erase x := by sorry

theorem restore_take {x : S → Fin d} (h : c.Ready x) :
    (c.background (c.erase x)).restore (c.take x) = x := by sorry

variable (P : (S → Fin d) → Prop)

def Closed : Prop := ∀ x, P x → ∀ w, P ((c.background x).restore w)
abbrev Kept := {x : S → Fin d // P x ∧ c.erase x = x}
abbrev Words := {w : Word n j // c.Padded w}

def pairEquiv (hr : ∀ x, P x → c.Ready x) (hc : c.Closed P) :
    {x : S → Fin d // P x} ≃ c.Kept P × c.Words where
  toFun x :=
    (⟨c.erase x.val,hc _ x.property _,c.erase_restore _ _⟩,⟨c.take x.val,c.take_pad x.val⟩)
  invFun y := ⟨(c.background y.1.val).restore y.2.val,hc _ y.1.property.1 _⟩
  left_inv x := Subtype.ext (c.restore_take (hr _ x.property))
  right_inv y := Prod.ext
    (Subtype.ext ((c.erase_restore _ _).trans y.1.property.2))
    (Subtype.ext (c.take_restore _ y.2.property))

variable [Fintype S] [DecidableEq S] {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem expand (hr : ∀ x, P x → c.Ready x) (hc : c.Closed P) (v : Sector S d)
    (f : (S → Fin d) → E) :
    (∑ x : {x // P x}, v x.val • f x.val) =
      ∑ y : c.Kept P, ∑ w : Word n j,
        (c.background y.val).slice v w • f ((c.background y.val).restore w) := by sorry

end FourierSchur.InteractionLayerEvolve.Chart

end
end

-- Interaction Layer Width Chart
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transfer a sector width bound to a masked half of a physical bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve.Chart
open Tableaux WordCasimir SiteWidth BlockWidth Finset InteractionLayerWidth
variable {S : Type} [Fintype S] [DecidableEq S] {m n d j D : ℕ}
variable (c : Chart S n d j) (e : Fin m ≃ S) {A : Finset S} {L : Finset (Fin n)}

def pick (h : L ⊆ c.active) (i : Fin L.card) : ↥c.active :=
  ⟨(L.orderIsoOfFin rfl i).val,h (L.orderIsoOfFin rfl i).property⟩

def source (h : L ⊆ c.active) : Fin L.card ↪ Fin m where
  toFun i := e.symm (c.axis (c.pick h i))
  inj' := by
    intro i k he
    apply (L.orderIsoOfFin rfl).injective
    exact Subtype.ext (congrArg (fun a : ↥c.active => a.val) (c.axis.injective (e.symm.injective he)))

omit [Fintype S] [DecidableEq S] in
theorem source_le (hs : c.Side A L) :
    sites (c.source e hs.active) ⊆ A.map e.symm.toEmbedding := by sorry

omit [Fintype S] [DecidableEq S] in
theorem source_not (h : L ⊆ c.active) (a : ↥c.active) {b : Fin m}
    (ha : c.axis a = e b) (hb : b ∉ sites (c.source e h)) : a.val ∉ L := by sorry

theorem fits (hs : c.Side A L) {v : V m d} (hv : Bound (A.map e.symm.toEmbedding) D v) :
    QueryPhysical.fits D L (c.slice (QueryFlow.physical e v)) := by sorry

end FourierSchur.InteractionLayerEvolve.Chart

end
end

-- Interaction Layer Wire Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The common conjugating circuit removes the three-angle phases from
the bisection bank. The time passed to the unsigned pulse is negative. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerWire
open QuerySegmentsRotation QuerySegmentsTemplate QuerySegmentsParents
open QuerySegmentsBank QueryPulse
open QuerySegmentsLayer (Full)
open ModeDecomposition (rotation)
open QueryPrecision (evolution)
open QueryCutLevelRows (Strip Cuts)
open PrefixCoordinates (Sites)
variable {k d n p M D b f t : ℕ} {X J : Type} {xs : List (Strip k d)}

theorem cut_generator (hx : Cuts xs) (a : ℝ) (i : Fin 3) :
    QueryFlow.global (source k) (bank (source k) Prod.fst xs a i) =
      (a:ℂ)⁻¹ • TwistSites.turn (field xs) (QuerySegments.sample i) (hamiltonian xs) := by sorry

theorem cut_pulse (hx : Cuts xs) (a u : ℝ) (i : Fin 3) :
    rotation (QueryFlow.global (source k) (bank (source k) Prod.fst xs a i)) u =
      rotation (field xs) (QuerySegments.sample i) *
        evolution (hamiltonian xs) a (-u) *
        rotation (field xs) (-QuerySegments.sample i) := by sorry

theorem lay {n' g : ℕ} {x y : X → Model.Space n} {v w : X → Model.Space n'}
    (h : Layout p M d D b f v w) (hx : Reach x v g) (hy : Reach y w g) :
    Layout p M d D b (g+f) x y := by sorry

variable [Fintype J] {τ : J → Model.Bits t} (hτ : Function.Injective τ)

def raw (xs : List (Strip k d)) (i : Fin 3) (v : X → J → Full k d) (x : X) (j : J) :=
  rotation (field xs) (-QuerySegments.sample i) (v x j)

def mid (xs : List (Strip k d)) (a : ℝ) (u : J → ℝ) (i : Fin 3) (v : X → J → Full k d)
    (x : X) (j : J) :=
  evolution (hamiltonian xs) a (-u j) (raw xs i v x j)

def target (xs : List (Strip k d)) (a : ℝ) (u : J → ℝ) (i : Fin 3) (v : X → J → Full k d)
    (x : X) (j : J) :=
  rotation (QueryFlow.global (source k) (bank (source k) Prod.fst xs a i)) (u j) (v x j)

abbrev enc (d : ℕ) (hτ : Function.Injective τ) (v : X → J → Full k d) (x : X) :=
  QueryCapacityPack.embed d (source k) hτ (WithLp.toLp 2 (v x))

theorem conjugators (hx : Cuts xs) (a : ℝ) (u : J → ℝ) (i : Fin 3)
    (v : X → J → Full k d) :
    Reach (enc d hτ v) (enc d hτ (raw xs i v)) (phaseFee k d) ∧
    Reach (enc d hτ (mid xs a u i v)) (enc d hτ (target xs a u i v)) (phaseFee k d) := by sorry

theorem cut_layout (hx : Cuts xs) (u : J → ℝ) (i : Fin 3) (v : X → J → Full k d)
    (h : Layout p M d D b f (enc d hτ (raw xs i v)) (enc d hτ (mid xs D u i v))) :
    Layout p M d D b (phaseFee k d + f) (enc d hτ v) (enc d hτ (target xs D u i v)) := by sorry

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Share Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Serial composition of aligned routing, addressed query batches and
truncation of the digital pulse tables. Errors in a shared query are
charged once for the entire normalized vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical QueryCapacity
open SchurControl (store energy)
open SmallCycleControl (off off_injective)
open InteractionLayerPrice (Paid peak)
open QuerySegmentsBank (Bank reach_norm)
variable {n m b p D M d G R g W : ℕ} {X : Type} {δ ε : ℝ} {lib : Library}
  {u : X × Positive M → Space n} {v : X × Positive M → Space m}

theorem collect_mono (a : X → ℂ) (h : ∀ i, ‖v i‖ ≤ ‖u i‖) (i : X) :
    ‖collect a v i‖ ≤ ‖collect a u i‖ := by sorry

theorem collect_dist (a : X → ℂ) (u v : X × Positive M → Space n) (i : X) :
    ‖collect a u i - collect a v i‖^2 = ∑ k : Positive M, ‖u (i,k) - v (i,k)‖^2 := by sorry

theorem schedule_norm {l : List (ℕ × ℕ)} {v : X × Positive M → Space n}
    (h : Schedule p D l u v) (i : X × Positive M) : ‖v i‖ = ‖u i‖ := by sorry

/-- The two natural costs are ordinary work and the sum of requested
slot sizes. The real parameter records only the ideal numerical loss. -/
inductive Path (p D M d : ℕ) (X : Type) :
    {n m : ℕ} → (X × Positive M → Space n) → (X × Positive M → Space m) →
    ℕ → ℕ → ℝ → Prop
  | wire {n m g : ℕ} {u : X × Positive M → Space n} {v : X × Positive M → Space m} :
      Reach u v g → Path p D M d X u v (gateCost M g) 0 0
  | query {n : ℕ} {l : List (ℕ × ℕ)} {u v : X × Positive M → Space n} :
      Suitable M d l → Schedule p D l u v → Path p D M d X u v 0 (work l) 0
  | loss {n : ℕ} {ε : ℝ} {u v : X × Positive M → Space n} :
      0 ≤ ε → (∀ i, ‖v i‖ ≤ ‖u i‖) →
      (∀ a : X → ℂ, (∀ i, ‖collect a u i‖ ≤ 1) → ∀ i, ∑ k : Positive M, ‖u (i,k)-v (i,k)‖^2 ≤ ε^2) →
      Path p D M d X u v 0 0 ε
  | trans {n m b g f W V : ℕ} {ε η : ℝ} {u : X × Positive M → Space n}
      {v : X × Positive M → Space m} {z : X × Positive M → Space b} :
      Path p D M d X u v g W ε → Path p D M d X v z f V η →
      Path p D M d X u z (g+f) (W+V) (ε+η)
  | mono {n m g f W V : ℕ} {ε η : ℝ} {u : X × Positive M → Space n}
      {v : X × Positive M → Space m} :
      Path p D M d X u v g W ε → g ≤ f → W ≤ V → ε ≤ η → Path p D M d X u v f V η

theorem Path.contract (h : Path p D M d X u v g W ε) (i : X × Positive M) : ‖v i‖ ≤ ‖u i‖ := by sorry

theorem Path.paid (h : Path p D M d X u v g W ε) (hB : Bank lib p M d D G R δ)
    (a : X → ℂ) (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid lib (collect a u) (collect a v) (g + W*G) (W*G) (peak M D G)
      (ε + W*(δ + roundoff p M d D)) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Ledger Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single length can be activated coherently, preserving the ordered
list of calls. The multi-length version adds the actual costs of successive
tests and uses only the error estimate on each selected branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger
open Model Control BitCircuit NandCompiler RoutingCircuit GridFlagAux
open QueryPhysical (Library Extended Billed)
open SmallCycleControl SchurControl ShuffleLift
open SmallCapacity (flag stage fee mark)
open InteractionLayerPrice (Paid)
variable {n N m k B F g p q : ℕ} {X : Type} {H δ : ℝ}
  {lib : Library} {l : List ℕ}

theorem choose_one (i : Digit k) {c : Circuit N} (hc : Billed (Extended lib) c g l) :
    ∃ d : Circuit (registers k+N), ∃ f ≤ 22*g, Billed (Extended (Guard lib)) d f l ∧
    ∀ (j : Digit k) (x : Space N),
      run d (tagged (flag i j) x) = tagged (flag i j) (if j = i then run c x else x) := by sorry

theorem choose_error (i : Digit k) (h : m ≤ N) {c : Circuit N} (hc : Billed (Extended lib) c g l)
    (x y : X → Digit k → Space m) (err : X → ℝ)
    (other : ∀ b j, j ≠ i → x b j = y b j)
    (active : ∀ b, ‖run c (ReachPad h (x b i))-ReachPad h (y b i)‖ ≤ err b) :
    ∃ d : Circuit (registers k+N), ∃ f ≤ 22*g, Billed (Extended (Guard lib)) d f l ∧
      ∀ b, ‖run d (ReachPad (Nat.add_le_add_left h (registers k)) (store (flag i) (x b)))-
        ReachPad (Nat.add_le_add_left h (registers k)) (store (flag i) (y b))‖ ≤ err b := by sorry

theorem surround {x y : X → Space n} {u v : X → Space m}
    (a : Reach x u p) (b : Reach v y q)
    (h : Paid lib u v B F H δ) : Paid lib x y (p+B+q) F H δ := by sorry

theorem select (i : Digit k) (u v : X → Digit k → Space n)
    (same : ∀ b j, j ≠ i → u b j = v b j)
    (h : Paid lib (fun b => u b i) (fun b => v b i) B F H δ) :
    Paid (Guard lib) (fun b => store off (u b)) (fun b => store off (v b))
      (fee k + 22*B + fee k) F H δ := by sorry

theorem stages (u v : X → Digit k → Space n)
    (h : ∀ i, Paid lib (fun x => u x i) (fun x => v x i) B F H δ)
    (s : Finset (Digit k)) :
    Paid (Guard lib) (fun x => store off (u x)) (fun x => store off (stage u v s x))
      (s.card*(fee k+22*B+fee k)) (s.card*F) H (s.card*δ) := by sorry

theorem all (u v : X → Digit k → Space n)
    (h : ∀ i, Paid lib (fun x => u x i) (fun x => v x i) B F H δ) :
    Paid (Guard lib) (fun x => store off (u x)) (fun x => store off (v x))
      ((k+1)*(fee k+22*B+fee k)) ((k+1)*F) H (((k:ℝ)+1)*δ) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Small Convert Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge both external encodings. The two tableau records are in
entry order, with the length stored in the common Fourier frame. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit RoutingCircuit LabelConversion Model NandCompiler
open Tableaux hiding width
open RectWire (Packet)
open SmallValid (label Label)
open DecodeWiring (frame coords fee Frame)
variable {n : ℕ}

theorem in_fee (n : ℕ) :
    192*(n*(7*Nat.clog 2 n+9)+(n*4+1)*(digits n*2+2))
      +3*(width (Packet n)+width (Fin n → Fin n)) ≤ rowCost n := by sorry

theorem in_basis (hn : 0 < n) :
    Reach (fun g : Perm n => ket ((FourierCode.code n).input ⟨Fin.last n,g⟩))
      (fun g => ket (SmallDigits.digits n g)) (rowCost n+n*rowCost n) := by sorry

theorem packed (n : ℕ) : From (@coords n) label 0 := by sorry

theorem unpacked (n : ℕ) : From (@label n) coords 0 := by sorry

theorem out_fee (n : ℕ) :
    192*(4*n*fee n+0+(0+(n*4+1)*(digits n*2+2)))
      +3*(width (Frame n)+width (Label n)) ≤ rowCost n := by sorry

theorem out_basis (hn : 0 < n) :
    Reach (fun L : FourierLabel n => ket (code (label L)))
      (fun L => ket ((FourierCode.code n).output ⟨Fin.last n,L⟩)) (rowCost n) := by sorry

end FourierSchur.SmallConvert

end
end

-- Small Growth Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physically move a growth label to the leading wires, with no
register containing either the old paths or the chosen address left. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallGrowth
open Model NandCompiler BitCircuit SmallFourier
open SmallValid (Label)
open scoped Classical
variable {k n : ℕ}

def mapRoom (k : ℕ) :=
  width (Input k) + width (Label (k+1)) + max (forwardSpace k) (inverseSpace k)
def mapCost (k : ℕ) :=
  forwardCost k + (width (Input k) + width (Label (k+1))) + inverseCost k

theorem basis (hk : 0 < k) (hn : mapRoom k ≤ n)
    (hi : width (Input k) ≤ n) (ho : width (Label (k+1)) ≤ n) :
    ∃ c : Circuit n, c.length ≤ mapCost k ∧ ∀ p : Step k,
      run c (ReachPad hi (ket (code (pre p)))) = ReachPad ho (ket (code (post p))) := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Amplify TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Generating the variable-length amplitude amplification program

The round count can greatly exceed the bit length of the input. The
repetition machine tests for an empty body before expanding any counter,
so that a vacuous loop never needs time proportional to the round count.
The inverse is generated from the same program with the same precision.
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.SmallAmplifyTM
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryScan
open EffectiveLibrarySigned (nonemptyReader)
open EffectiveLibraryInteger (tuple)
open A2TM SmallEraseTM
open Polynomial (X eval_X)
open TMPlaceCore (fast_unsigned)
variable {α : Type} {n p : ℕ} {C : Circuit n} {s : Tape}

def copies (xs : List α) (r : ℕ) : List α :=
  (List.range r).flatMap (fun _ => xs)

theorem copies_succ (xs : List α) (r : ℕ) :
    copies xs (r+1) = copies xs r ++ xs := by sorry

theorem copies_length (xs : List α) (r : ℕ) : (copies xs r).length = r*xs.length := by sorry

theorem copies_stream (h : Stream p C s) (r : ℕ) :
    Stream p (copies C r) (copies s r) := by sorry

def count (s : Tape) (r : ℕ) := if !s.isEmpty then r else 0

theorem copies_count (s : Tape) (r : ℕ) : copies s (count s r) = copies s r := by sorry

theorem count_le (h : Stream p C s) (r : ℕ) : count s r ≤ (copies C r).length := by sorry

theorem nonempty_fast : Fast (fun s : Tape => !s.isEmpty) := by sorry

theorem count_fast : Fast (fun a : Tape × ℕ => count a.1 a.2) := by sorry

theorem copies_fast : Fast (fun a : Tape × Ix => copies a.1 a.2.val) := by sorry

variable {width : ℕ → ℕ} {D : ∀ k, Circuit (width k)} {r : ℕ → ℕ}

theorem counted_output {ι : Type} {w : ι → ℕ} {x body : ι → Tape} {reps : ι → ℕ}
    (hb : Writes w x body) (hr : Writes w x (fun i => code (reps i)))
    (hc : ∀ i, count (body i) (reps i) ≤ w i) :
    Writes w x (fun i => copies (body i) (reps i)) := by sorry

theorem uniform_copies (h : Generation.Uniform parameters width D) (hr : Fast r)
    (hr₁ : ∀ k, 1 ≤ r k) :
    Generation.Uniform parameters width (fun k => copies (D k) (r k)) := by sorry

theorem program_series (A S D : Circuit n) (r : ℕ) :
    SmallAmplify.program A S D r = A ++ copies (S ++ dagger A ++ D ++ A) r := by sorry

theorem uniform_program {A S : ∀ k, Circuit (width k)}
    (ha : Generation.Uniform parameters width A)
    (hs : Generation.Uniform parameters width S)
    (hd : Generation.Uniform parameters width D)
    (hr : Fast r) (hr₁ : ∀ k, 1 ≤ r k) :
    Generation.Uniform parameters width
      (fun k => SmallAmplify.program (A k) (S k) (D k) (r k)) := by sorry

theorem calls_fast : Fast SmallLayer.calls := by sorry

theorem uniform_walk_program {A S : ∀ k, Circuit (width k)}
    (ha : Generation.Uniform parameters width A)
    (hs : Generation.Uniform parameters width S)
    (hd : Generation.Uniform parameters width D) :
    Generation.Uniform parameters width
      (fun k => SmallAmplify.program (A k) (S k) (D k) (SmallLayer.calls k)) := by sorry

theorem uniform_walk_inverse {A S : ∀ k, Circuit (width k)}
    (ha : Generation.Uniform parameters width A)
    (hs : Generation.Uniform parameters width S)
    (hd : Generation.Uniform parameters width D) :
    Generation.Uniform parameters width
      (fun k => dagger (SmallAmplify.program (A k) (S k) (D k) (SmallLayer.calls k))) := by sorry

end FourierSchur.SmallAmplifyTM

end
end

-- Small Reflection TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Generating signed tests on a shared bank

The marker is printed for any pair of binary widths. Both signs use the
first wire following the data, before the test workspace. A test computes
the Boolean flag; the adjoint of that very test removes every changed bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallReflectionTM
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM SmallEraseTM
open TMPlaceCore (fast_unsigned cat)
open NandCompiler (ket join left right zeros clean_ket expand)
open SmallReflection (phase weight phase_ket)
open EffectiveLibraryBinary (nat_add)
variable {n a p : ℕ} {b : Bool}

def wire (n a : ℕ) : Fin (n+(1+a)) := right n (1+a) (left 1 a 0)

theorem wire_val (n a : ℕ) : (wire n a).val = n := by sorry

def marker (b : Bool) (n a : ℕ) : Gate (n+(1+a)) :=
  DyadicFlag.signGate (wire n a) b (-1) (by simp)

def localSign (b : Bool) : UnitaryOn 1 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Bits 1 =>
    if j 0 = b then Control.scalar (-1) (by simp) else LinearIsometryEquiv.refl ℂ ℂ)

theorem localSign_entry (b : Bool) (x y : Bits 1) :
    entry 1 (localSign b) x y = if x = y then weight (x 0) b else 0 := by sorry

theorem marker_numerators (b : Bool) :
    ∃ A : Ix → Numerators 1, Fast A ∧ ∀ i, Accurate (localSign b) (A i) i.val := by sorry

theorem marker_record (n a : ℕ) (A : Numerators 1) (h : Accurate (localSign b) A p) :
    Describes p (marker b n a) (recordOne n A) := by sorry

variable {w t : ℕ → ℕ}

theorem uniform_marker (b : Bool) (hw : Fast w) (ht : Fast t) :
    Generation.Uniform parameters (fun k => w k + (1 + t k))
      (fun k => [marker b (w k) (t k)]) := by sorry

theorem uniform_pair (b : Bool) :
    Generation.Uniform parameters (fun k => k.unpair.1 + (1+k.unpair.2))
      (fun k => [marker b k.unpair.1 k.unpair.2]) := by sorry

theorem uniform_pair_inverse (b : Bool) :
    Generation.Uniform parameters (fun k => k.unpair.1 + (1+k.unpair.2))
      (fun k => dagger [marker b k.unpair.1 k.unpair.2]) := by sorry

/-- Only the flag value on clean ancillary input is needed. Uncomputation
    uses the inverse of the identical test, even if other wires changed. -/
def Sets (f : Bits n → Bool) (T : Circuit (n+(1+a))) : Prop :=
  ∀ x : Bits n, ∃ y, run T (ket (join x (zeros (1+a)))) = ket y ∧ y (wire n a) = f x

def reflect (b : Bool) (T : Circuit (n+(1+a))) : Circuit (n+(1+a)) :=
  T ++ [marker b n a] ++ dagger T

theorem reflect_length (b : Bool) (T : Circuit (n+(1+a))) :
    (reflect b T).length = 2*T.length + 1 := by sorry

theorem reflect_run (b : Bool) {f : Bits n → Bool} {T : Circuit (n+(1+a))}
    (h : Sets f T) (v : Space n) :
    run (reflect b T) (clean n (1+a) v) = clean n (1+a) (phase f b v) := by sorry

theorem phase_twice (b : Bool) (f : Bits n → Bool) (v : Space n) :
    phase f b (phase f b v) = v := by sorry

theorem reflect_inverse_run (b : Bool) {f : Bits n → Bool} {T : Circuit (n+(1+a))}
    (h : Sets f T) (v : Space n) :
    run (dagger (reflect b T)) (clean n (1+a) v) = clean n (1+a) (phase f b v) := by sorry

variable {T : ∀ k, Circuit (w k + (1+t k))}

theorem uniform_reflect (b : Bool) (hw : Fast w) (ht : Fast t)
    (hT : Generation.Uniform parameters (fun k => w k + (1+t k)) T) :
    Generation.Uniform parameters (fun k => w k + (1+t k)) (fun k => reflect b (T k)) := by sorry

theorem uniform_reflect_inverse (b : Bool) (hw : Fast w) (ht : Fast t)
    (hT : Generation.Uniform parameters (fun k => w k + (1+t k)) T) :
    Generation.Uniform parameters (fun k => w k + (1+t k))
      (fun k => dagger (reflect b (T k))) := by sorry

end FourierSchur.SmallReflectionTM

end
end

-- Small Uniform Drop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Move the tableau paths across a blank digit by a canonical sequence of SWAPs -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model BinaryQFT SmallCycleControl SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

theorem switch_basis (a b : Fin n) (x : Bits n) :
    run (switchWires a b) (ket x) = ket (x ∘ Equiv.swap a b) := by sorry

def front (t : ℕ) (i : Fin n) : Fin (t+n) := ⟨i.val,by omega⟩
def back (t : ℕ) (i : Fin n) : Fin (t+n) := ⟨t+i.val,by omega⟩

theorem different (ht : 0 < t) (i : Fin n) : front t i ≠ back t i := by sorry

def pull (t n : ℕ) : (j : ℕ) → j ≤ n → Circuit (t+n)
  | 0, _ => []
  | j+1, h => pull t n j (Nat.le_of_succ_le h) ++
      switchWires (front t (⟨j,h⟩ : Fin n)) (back t ⟨j,h⟩)

def peek (x : Bits n) (i : ℕ) := if hi : i < n then x ⟨i,hi⟩ else false

def intermediate (t j : ℕ) (x : Bits n) : Bits (t+n) :=
  fun i => if i.val < j then peek x i.val else if i.val < t+j then false else peek x (i.val-t)

theorem initial (t : ℕ) (x : Bits n) :
    join (zeros t) x = intermediate t 0 x := by sorry

theorem final (t : ℕ) (x : Bits n) :
    intermediate t n x = Reach.leading (t+n) x := by sorry

theorem update (ht : 0 < t) (x : Bits n) (i : Fin n) :
    intermediate t i.val x ∘ Equiv.swap (front t i) (back t i) =
      intermediate t (i.val+1) x := by sorry

theorem pull_run (ht : 0 < t) (x : Bits n) (j : ℕ) (hj : j ≤ n) :
    run (pull t n j hj) (ket (join (zeros t) x)) = ket (intermediate t j x) := by sorry

theorem pull_length (ht : 0 < t) (hj : j ≤ n) :
    (pull t n j hj).length = j := by sorry

def shift (t n : ℕ) := pull t n n le_rfl

theorem shift_run (ht : 0 < t) (v : Space n) :
    run (shift t n) (slot (turn (flat t n)) (zeros t) v) =
      ReachPad (Nat.le_add_left n t) v := by sorry

def drop (k : ℕ) : Circuit (wires k) := shift (registers k) (after k)

theorem drop_length (k : ℕ) : (drop k).length = after k := by sorry

theorem drop_run (x : Vec (k+1)) :
    run (drop k) (goal k x) = ReachPad (Nat.le_add_left (after k) (registers k)) (fourier (k+1) x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Place
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Change the active addresses directly in a Definition 2.1 stream -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open TMAdjointGate (Entry raw large fast_raw)
open TMList (Rows)
open SKInput (Slot)
open EffectiveLibraryOutput (heading)

def reroute (f : ℕ → ℕ) (e : Entry) : Tape :=
  (if large e then [Γ'.bra] ++ unsigned 2 ++
      (unsigned (f (TMParse.wire e.g 0)) ++ unsigned (f (TMParse.wire e.g 1)))
    else [Γ'.bra] ++ unsigned 1 ++ unsigned (f (TMParse.wire e.g 0))) ++
    code e.A ++ [Γ'.ket]

theorem reroute_fast {α : Type} [Data α] {f : α → ℕ → ℕ}
    (hf : Fast (fun z : α × ℕ => f z.1 z.2)) :
    Fast (fun z : α × Entry => reroute (f z.1) z.2) := by sorry

theorem rewired (L : Layout N n t) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L (.inl i)).val = f i.val)
    (g : Gate n) (a : ℕ) (ha : a < g.active) :
    TMParse.wire (placeGate L g) a = f (TMParse.wire g a) := by sorry

theorem placed_record (L : Layout N n t) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L (.inl i)).val = f i.val)
    (s : Slot n) (p : ℕ) :
    Describes p (placeGate L s.g) (reroute f (TMAdjoint.packet s p)) := by sorry

theorem placed_list (L : Layout N n t) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L (.inl i)).val = f i.val)
    (S : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) (place L (S.map Slot.g))
      ((TMAdjoint.rows S p).2.vals.map (reroute f)) := by sorry

variable {ι α : Type} {params : Encoding ι Bool}
  {w u a : ι → ℕ} {C : ∀ i, Circuit (w i)}

theorem uniform_place [Data α] (hC : Uniform params w C) (L : ∀ i, Layout (u i) (w i) (a i))
    (param : ι → α) (f : α → ℕ → ℕ) (hf : Fast (fun z : α × ℕ => f z.1 z.2))
    (he : ∀ i j, (L i (.inl j)).val = f (param i) j.val)
    (hu : Writes (charge params C) (query params) (fun q => unsigned (u q.1)))
    (hp : Writes (charge params C) (query params) (fun q => code (param q.1))) :
    Uniform params u (fun i => place (L i) (C i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Unary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The one-letter Hecke matrix is independent of the deformation.  Its
single diagonal entry equals the ordinary character at every positive
parameter.  This fixes the phase on different lengths simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Tableaux HeckeEncoding HeckeTensor Matrix
open CutWidthProjection (Inputs)
open HeckeCharacter (realization)
open scoped Classical
variable {M d w k : ℕ} {t : ℝ}

theorem unary_tableau {s : Shape k} (hs : height s ≤ 1) (P Q : SYT s) : P = Q := by sorry

theorem unary_block {s : Shape k} (hs : height s ≤ 1) (ht : 0 < t) (P Q : SYT s) :
    (realization k 1).L t (unit P Q) = (realization k 1).L 1 (unit P Q) := by sorry

theorem unary_encode (k : ℕ) (ht : 0 < t) :
    HeckeFactor.encode k 1 t = HeckeFactor.encode k 1 1 := by sorry

theorem unary_column (hd : 1 ≤ 1) (ht : 0 < t) :
    AppendPort.column (M:=M) (v:=w) hd t = AppendPort.column hd 1 := by sorry

theorem vacuum_column (hd : 1 ≤ d) (t : ℝ) :
    AppendPort.column (M:=0) (v:=w) hd t = AppendPort.column hd 1 := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Length Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The single-sector wire change on the actual two padded words.
The site enumeration is the one used by the rotation compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLength
open Model BitCircuit NandCompiler RoutingCircuit
open PrefixCoordinates (β Sites)
open QuerySegmentsRotation (source)
open Tableaux (Word)
open AlphabetMask (Pair)
open RowRecursionBoundary (body)
open LabelRankBits (const)
open FisherParallel (Raw)
open RectRegisters (A)
variable {M d : ℕ}

def pad (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :=
  (k,body hd M ⟨k.val,x⟩)

theorem pad_code (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    code (pad hd k x) = RectOne.variableWord hd k x := by sorry

def port (hd : 1 ≤ d) (k : Fin (M+1)) (x : Pair k.val d) :=
  (pad hd k x.1,pad hd k x.2)

def seq (k : ℕ) (x : Pair k d) :=
  ((⟨zeros _⟩ : Raw 0), (β k d).symm x ∘ source k)

theorem seq_index {k : ℕ} (x : Pair k d) (b : Bool) (i : Fin k) :
    (seq k x).2 ((source k).symm (b,i)) = (if b then x.2 else x.1) i := by sorry

theorem make_port (hd : 1 ≤ d) (k : Fin (M+1)) :
    From (seq (d:=d) k.val) (port hd k) ((2+M*2)+(2+M*2)) := by sorry

theorem take_port (hd : 1 ≤ d) (k : Fin (M+1)) :
    From (port hd k) (seq k.val) (2+0) := by sorry

def adaptFee (M d k : ℕ) :=
  192*((2+0)+((2+M*2)+(2+M*2))) +
    3*((A M d + A M d) + (0 + width (Word (2*k) d)))

theorem adapt (hd : 1 ≤ d) (k : Fin (M+1)) :
    Reach (fun x => ket (code (port hd k x))) (fun x => ket (code (seq k.val x)))
      (adaptFee M d k.val) := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Row Recursion Boundary Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 5. Decode the projected boundary while preserving
all spectator wires, using the inverse of the actual rectangular encoder.
The width hypothesis is on the tableau support, not inferred from length. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionBoundary
open Model NandCompiler RectShift RectRegisters CutWidthProjection
open AppendPort (column Change label)
open GateBounds (narrow)
variable {M N d v w a : ℕ} {t g δ : ℝ}

def fit (q : Inputs M d v) : Inputs (d*v) d v :=
  ⟨⟨q.1.val,Nat.lt_succ_of_le (length_le q.2.val q.2.property)⟩, q.2⟩

abbrev Basis (M d v : ℕ) :=
  Σ q : Inputs M d v, AlphabetMask.Pair q.1.val d

def fstWord (i : Basis M d v) : Token d := ⟨i.1.1.val, i.2.1⟩
def sndWord (i : Basis M d v) : Token d := ⟨i.1.1.val, i.2.2⟩

theorem columns (M v : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    Move (column (M:=M) (v:=v) hd t) (fun q => column hd t (fit q))
      (price M (d*v) d) 0 := by sorry

theorem narrow_to_boundary (hvw : v ≤ w) (h : (narrow Main.data N w).has g δ) :
    (narrow Main.data N v).has g δ := by sorry

def path (q : Inputs M d v) : Bits (W (d*v)) := RectEncoder.input (label (fit q))

/-- Unconditional for undeformed boundary words except for the Fourier
subroutine explicitly charged in Lemma 5.5. -/
theorem decode_one (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
      Move (column (M:=M) (v:=v) hd 1) (fun q => ket (path q))
        (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)) (Real.exp (-(A*L))) := by sorry

/-- Only the specified basis change and recursive QFT are external calls.
The conversion between capacities uses clean work wires and zero error. -/
theorem decode (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    Change (d*v) d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
      Move (column (M:=M) (v:=v) hd t) (fun q => ket (path q))
        (price M (d*v) d + G + (3*g+C*(d*v:ℕ)*L^c))
        (δ + Real.exp (-(A*L))) := by sorry

theorem masked {X : Type} (hd : 1 ≤ d) (e : X → Inputs M d v) (z : X → Bits a)
    (hδ : 0 ≤ δ) (h : Move (column hd t) (fun q : Inputs M d v => ket (path q)) g δ) :
    Move (fun x => front (z x) (column hd t (e x)))
      (fun x => ket (join (z x) (path (e x)))) g δ := by sorry

/-- Includes all active word slots, output registers and intermediate work
wires. The size estimate applies to a boundary whose area fits in M. -/
theorem price_bound (hM : 1 ≤ M) (hN : N ≤ M) (hd : d ≤ M) :
    price M N d ≤ 3200*M*(Nat.clog 2 (M+1)+1) := by sorry

end FourierSchur.RowRecursionBoundary

end
end

-- Recursion Node Resize
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1. Relabel an entire rectangular encoder at its capped
capacity. No wires change when passing from a root cap to a parent cap
whose area dominates that of the child. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNodeResize
open Model NandCompiler RectShift CutWidthProjection
open AppendPort (label)
open RowRecursionChild (Encoder cap)
variable {m M N c s w v : ℕ} {g δ : ℝ} {hs : 1 ≤ s} {hc : 1 ≤ c}

def asInput (q : RectEncoder.Label M s w) : Inputs M s w :=
  ⟨q.val.1,⟨⟨q.val.2.1,q.property.1⟩,q.val.2.2⟩,q.property.2⟩

/-- Neither side loses any tableau, length, shape or coordinate. -/
def labels (M s w : ℕ) : Inputs M s w ≃ RectEncoder.Label M s w where
  toFun := label
  invFun := asInput
  left_inv _ := rfl
  right_inv _ := rfl

theorem to_encoder (hm : M = min m (s*w))
    (hx : Move (fun x : Inputs M s w => ket (RectEncoder.input (label x)))
      (fun x => RectEncoder.output hs (label x)) g δ) :
    Encoder m s w hs g δ := by sorry

theorem from_encoder (hm : M = min m (s*w)) (hx : Encoder m s w hs g δ) :
    Move (fun x : Inputs M s w => ket (RectEncoder.input (label x)))
      (fun x => RectEncoder.output hs (label x)) g δ := by sorry

theorem child_cap (hm : M = min m (s*w)) (h : c*v ≤ s*w) :
    cap M c v = cap m c v := by sorry

theorem child_size (hm : M = min m (s*w)) (h : c*v ≤ s*w)
    (hn : N = min m (c*v)) : N = min M (c*v) := by sorry

/-- A supplied child uses precisely the same physical register widths
and the same circuit under either ambient cap. -/
theorem rebase (hm : M = min m (s*w)) (h : c*v ≤ s*w) :
    Encoder M c v hc g δ ↔ Encoder m c v hc g δ := by sorry

theorem child_encoder (hm : M = min m (s*w)) (h : c*v ≤ s*w)
    (hn : N = min m (c*v))
    (hx : Move (fun x : Inputs N c v => ket (RectEncoder.input (label x)))
      (fun x => RectEncoder.output hc (label x)) g δ) :
    Encoder M c v hc g δ := by sorry

end FourierSchur.RecursionNodeResize

end
end

-- Row Recursion Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2. Keep the full and upper clocks, sparse lower paths and
both masks through the length test. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursion
open Model BitCircuit NandCompiler AlphabetMask AppendInsert
open RowRecursionSplit (marks)
open AppendRoute (digit_val)
variable {M r d k : ℕ}

theorem same_mask {j : Fin (k+1)} {a b : Mask k r j.val}
    (hk : k ≤ M) (hd : r+d ≤ 2*M) (he : marks M d a = marks M d b) :
    a = b := by sorry

def lowerClock (x : Key M) := (x.1,lowerReg x)

theorem lowerClock_inj : Function.Injective (lowerClock (M:=M)) := by sorry

abbrev TagReg (M : ℕ) := (Fin (M+1) × Bus M) × Fin (M+1) × Bus M

def clocks (i : Upper M r d) : TagReg M :=
  (lowerClock i.1, i.2.1, marks M d i.2.2.1.2.1, marks M d i.2.2.1.2.2)

def lengthField (i : Upper M r d) : Fin (M+1) :=
  ⟨len i,lt_of_le_of_lt (Nat.le_of_lt_succ i.2.2.1.1.isLt) i.2.1.isLt⟩

def contents (i : Upper M r d) : Words2 M d :=
  (⟨lengthField i, i.2.2.2.1⟩,⟨lengthField i, i.2.2.2.2⟩)

theorem unpack_inj (hd : r+d ≤ 2*M) :
    Function.Injective (fun i : Upper M r d => (clocks i,contents i)) := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Path Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reverse conversion recovers every column by counting earlier
visits to its row. A single stable rank circuit handles all rows. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPath
open Model BitCircuit RoutingCircuit CutWidthProjection
open AppendRoute (Digit Reg path paths encoded size)
open LabelRankBits (widen widen_cost)
open HeckeEncoding (Labels)
open Tableaux (Cell SYT Shape col row)
open BottomSort (rowAt)
open PulseRoute (earlier rank rankCost widthN)
variable {M N d v k : ℕ} {s : Shape k}

theorem before_iff (P : SYT s) (a b : Cell s) (hr : row a = row b) :
    P.val a < P.val b ↔ col a < col b := by sorry

theorem column_visit (P : SYT s) (u : Fin k) :
    (Finset.univ.filter fun j => j < u ∧ rowAt P j = rowAt P u).card =
      (col (P.val.symm u)).val := by sorry

def symbols (x : Reg M) := fun j => widen (x j)
def ordinals (x : Reg M) := rank (symbols x)

theorem ordinals_path (hc : d ≤ 2*M) (hk : k ≤ M) (p : Labels k d)
    (b : Bool) (u : Fin k) :
    (ordinals (path M p b) (Fin.castLE hk u)).val =
      (col ((PathMarginals.turn b p).2.1.val.symm u)).val := by sorry

def rankFee (M : ℕ) := rankCost (size M) M

theorem rank_from {X : Type} (x : X → Reg M) :
    From x (fun i => ordinals (x i)) (rankFee M) := by sorry

end FourierSchur.RowRecursionPath

end
end

-- Discrete Gaussian Error Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Evaluation of the cell integral using only real rational operations on
the discretized parameter. The common positive prefactor stays outside. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian GridWindow MeasureTheory Finset Polynomial
open DiscreteGaussianArithmetic
open scoped Real

def theta (c : ℕ) : ℝ := piHat (2*c+16) + tolerance (2*c+16)

theorem safe_theta (c : ℕ) : Safe c (theta c) := by sorry

def prefactor (c : ℕ) : ℝ := √(spacing (2^(2*c))) / √(√π)

def monomial (q : ℝ) (j : ℕ) (x : ℝ) :=
  (-q / π / 2)^j / j.factorial * x^(2*j)

theorem monomial_integral (c : ℕ) (q : ℝ) (t : ℤ) (j : ℕ) :
    (∫ x in cell (spacing (2^(2*c))) t, monomial q j x) =
    spacing (2^(2*c)) * (term c j q *
      (((t:ℝ)+1)^(2*j+1) - (t:ℝ)^(2*j+1))) := by sorry

theorem truncated_sum (c : ℕ) {q : ℝ} (hq : Safe c q) (x : ℝ) :
    truncated c q x = (√(√π):ℂ)⁻¹ *
      ((∑ j ∈ range (terms (c+4) 0), monomial q j x : ℝ) : ℂ) := by sorry

theorem cell_integral (c : ℕ) {q : ℝ} (hq : Safe c q) (t : ℤ) :
    (√(spacing (2^(2*c))):ℂ)⁻¹ *
      (∫ x in cell (spacing (2^(2*c))) t, truncated c q x) =
      ((prefactor c * (shape c q).eval (t:ℝ) : ℝ):ℂ) := by sorry

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Match Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pure characters for a short uniform register followed by sign extension. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DiscreteGaussianMatch
open Model BinaryQFT Grid DiscreteGaussianError
open FlagFourier (coeff)
open scoped Classical Real

def character (c n : ℕ) (x : Bits n) : ℂ :=
  if -(2:ℤ)^(width c-1) ≤ signed (label n x) ∧ signed (label n x) < 2^(width c-1)
  then coeff (width c) else 0

theorem character_eq (c w l : ℕ) (hw : width c = w+2) (y : Bits (w+2+l)) :
    character c (w+2+l) y =
      if ∃ x : Bits (w+2), signExtend x l = y then coeff (w+2) else 0 := by sorry

theorem character_bound (c n : ℕ) (x : Bits n) : ‖character c n x‖ ≤ 1 := by sorry

theorem bitvec_signed {n : ℕ} (hn : 1 ≤ n) (x : Bits n) :
    (GridFlagAux.bitvec n x).toInt = signed (label n x) := by sorry

end FourierSchur.DiscreteGaussianMatch

end
end

-- Half Route Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3, line 8. Reversible halving for the physical word
registers. A failed test retains the old data, including both lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace FourierSchur.HalfRoute
open Model BitCircuit NandCompiler RoutingCircuit
variable {M d j b : ℕ}

def tagFee (M j d : ℕ) :=
  192*(forwardCost M j d+reverseCost M d)+3*(width (Layout M d)+width (Result M j d))

theorem tagged (M : ℕ) (hj : 2 ≤ j) (h : j ≤ d) :
    Reach (fun x : Ix M d => ket (enc M d (hj.trans h) x))
      (fun x => ket (code (mark hj h (data (hj.trans h) x)))) (tagFee M j d) := by sorry

def totalFee (M j d : ℕ) :=
  tagFee M j d+ (192*(0+(0+2))+3*(width (Result M j d)+width (Layout M j)))

theorem shrink (M : ℕ) (hj : 2 ≤ j) (h : j ≤ d) :
    Reach (fun x : Ix M j => ket (enc M d (hj.trans h) (extend h x)))
      (fun x => ket (enc M j hj x)) (totalFee M j d) := by sorry

theorem width_side (M d : ℕ) :
    width (Side M d) = GateBounds.bits (M+1)+M*GateBounds.bits d := by sorry

theorem charge (hm : 2 ≤ M) (hj : 2 ≤ j) (h : j ≤ d) (hb : d+M ≤ 2^b) :
    totalFee M j d ≤ 200000*M*(b+1) := by sorry

end FourierSchur.HalfRoute

end
end
