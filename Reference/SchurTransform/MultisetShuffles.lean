import Reference.RowOperations.LastRow
import Reference.Encodings.RectCorner
import Reference.Arithmetic.FisherSampling
import Reference.CircuitPrimitives.WidthSubset
import Reference.Hecke.InitialState
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.SchurTransform.LabelConversion
import Reference.Hecke.SuccessiveMeasurements
import Reference.CircuitPrimitives.CountPhase
import Reference.CircuitPrimitives.SmallAmplify
import Reference.Interactions.AlphabetTransport
import Reference.Arithmetic.ModularOperations
import Reference.Interactions.ApproximateDesigns
import Reference.ExteriorPowers.MomentEstimates
import Reference.Fourier.RestrictedTransform
import Reference.QueryCircuits.QueryScanSort
import Reference.Uniformity.LetterEncoding
import Reference.Arithmetic.ConditionalProbabilities
import Reference.MainResults.TransformDefinitions
import Reference.RepresentationTheory.SchurEncoding
import Reference.RepresentationTheory.ExteriorRepresentation
import Reference.CircuitPrimitives.CapacityInput
import Reference.SchurTransform.TrimmingCost
import Reference.Interactions.PhaseLogCalls
import Mathlib.Data.Nat.Pairing

-- Count Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. A common precision budget for all count labels, all slots
and every intermediate erasure. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.CountRates
open CountBudget CountReadout CountQuant GridGaussian OccupationPreparation
open LinearOccupationSort
open scoped Real

variable {b m κ : ℕ}

theorem labels_le (m : ℕ) : (m:ℝ) ≤ 2^(bits m) := by sorry

theorem phase (hκ : 2 ≤ κ) (b : ℕ) :
    phaseErr κ (2^b) ≤ 10000*((2:ℝ)^b)^2*tolerance κ := by sorry

theorem erase (hκ : 2 ≤ κ) (m : ℕ) :
    CountArray.error m κ (bits m) ≤ CountBudget.budget κ (2^(bits m)) / 2 := by sorry

theorem prepare (m κ : ℕ) :
    (∑ i : Fin m, LinearOccupationOracle.accuracy κ (localBits i)) ≤
      CountBudget.budget κ (2^(bits m)) / 2 := by sorry

theorem exponential (hm : 0 < m) {A c L : ℝ} (hL : 1 ≤ L)
    (h : (m:ℝ) ≤ Real.exp (2*c*L)) (hk : slope A c * L ≤ (κ:ℝ)) :
    CountBudget.budget κ (2^(bits m)) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.CountRates

end
end

-- Count Encoding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Exact correspondence of finite registers with occupation arrays
and with the coordinates of the normalized cell integral. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CountEncoding
open Model Control BitCircuit GridFlagAux
open ExactThree (ket zeroBits)
open LinearOccupationParallel LinearOccupationSort
open LinearOccupationArray (N B payload)
open OccupationSigned ShearGatesDigits ShearCells MeasureTheory
open scoped ShearGatesPhysical

variable {a κ q : ℕ}

abbrev Coord (a : ℕ) := Fin a × Fin a

def Occ (a : ℕ) := {u : Coord a → ℕ // ∑ i, u i ≤ a^2}

def order (a : ℕ) : Fin (a^2) ≃ Coord a :=
  (Fintype.equivFinOfCardEq (by simp [Coord,sq])).symm

def register (u : Occ a) : Labels (a^2) :=
  fun i => BitVec.ofNat (bits (a^2)) (u.val (order a i))

theorem register_nat (u : Occ a) (i : Fin (a^2)) :
    (register u i).toNat = u.val (order a i) := by sorry

theorem register_inj : Function.Injective (register (a:=a)) := by sorry

theorem register_valid (u : Occ a) : valid (register u) := by sorry

instance finiteOcc (a : ℕ) : Fintype (Occ a) :=
  Fintype.ofInjective (fun u => code (register u))
    (fun _ _ h => register_inj (Encoding.inj h))

def allLabels (a : ℕ) : Finset (Labels (a^2)) :=
  Finset.univ.map ⟨register, register_inj⟩

theorem all_valid : ∀ x ∈ allLabels a, valid x := by sorry

def word (q : ℕ) : CountGate.Word q ≃ Bits (q+q) :=
  Equiv.ofBijective code (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj,?_⟩
    have h : Fintype.card (BitVec q) = 2^q := by
      simpa using Fintype.card_congr (BitVec.equivFin (m:=q)).toEquiv
    simp only [CountGate.Word,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,pow_add,h])

def cellWord (q : ℕ) : ZMod (2^q) × ZMod (2^q) ≃ BitVec (q+q) :=
  (Equiv.prodCongr (toMod q).symm.toEquiv (toMod q).symm.toEquiv).trans
    ((word q).trans (bitvec (q+q)))

theorem evaluate (u : ℕ) (k : ZMod (2^q) × ZMod (2^q)) :
    signedState q u (code (cellWord q k)) = CountCells.one u k := by sorry

def address (a κ : ℕ) : Code (2^(2*κ)) (Coord a) ≃ Bits (N (a^2) κ) :=
  (Equiv.arrowCongr (order a).symm (cellWord (2*κ))).trans (payload (a^2) κ)

theorem output_at (u : Occ a) (k : Code (2^(2*κ)) (Coord a)) :
    CountArray.output κ (register u) (address a κ k) = CountCells.many u.val k := by sorry

def image (κ : ℕ) (α : Occ a → ℂ) : Space (N (a^2) κ) :=
  ∑ u, α u • CountArray.output κ (register u)

theorem image_at (α : Occ a → ℂ) (k : Code (2^(2*κ)) (Coord a)) :
    image κ α (address a κ k) =
      ∑ u, α u * ((Grid.spacing (2^(2*κ)):ℂ)⁻¹ ^ (a^2) *
        ∫ z in boxC k, Shears.array u.val z) := by sorry

abbrev size (a κ t : ℕ) := N (a^2) κ+t+B (a^2)

def input (κ t : ℕ) (α : Occ a → ℂ) : Space (size a κ t) :=
  ∑ u, α u • branch (code (register u)) (ket (zeroBits (N (a^2) κ+t)))

def desired (κ t : ℕ) (α : Occ a → ℂ) : Space (size a κ t) :=
  branch (zeroBits (B (a^2))) (clean (N (a^2) κ) t (image κ α))

theorem transfer {t : ℕ} (H : Circuit (size a κ t)) {ε : ℝ}
    (h : ∀ β : Labels (a^2) → ℂ,
      ‖run H (∑ x ∈ allLabels a, β x • branch (code x) (ket (zeroBits (N (a^2) κ+t)))) -
        branch (zeroBits (B (a^2))) (clean (N (a^2) κ) t
          (∑ x ∈ allLabels a, β x • CountArray.output κ x))‖ ≤
        ε * Real.sqrt (∑ x ∈ allLabels a, ‖β x‖^2)) (α : Occ a → ℂ) :
    ‖run H (input κ t α) - desired κ t α‖ ≤ ε * Real.sqrt (∑ u, ‖α u‖^2) := by sorry

end FourierSchur.CountEncoding

end
end

-- Shear End Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3, static layout for the two arrays

A single array of twice the number of data coordinates includes the
vacuum slots. Its occupation encoder leaves each pair of real and
imaginary indices together. Matrix multiplication uses four separate
matrix blocks. The following wire equivalence reconciles the two.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ShearEndWires

open Model Control GridFlagAux BitCircuit ModularProduct
open ShearGatesWords (Block)
open ShearGatesNumbers ShearGatesReference ShearGatesFactors ShearGatesPhysical
open GridTensorCore GridTensor FiniteShears LinearOccupationParallel
open LinearOccupationSort OccupationSigned

variable {n p q κ : ℕ}

def modes (n : ℕ) := 2*n^2
abbrev controlWidth (n p : ℕ) := width (Block n p)
abbrev dataWidth (n q : ℕ) := width (Fin (modes n) → BitVec (q+q))

def order (n : ℕ) : Fin (modes n) ≃ Signals (Fin n) :=
  (Fintype.equivFinOfCardEq (by simp [Signals, modes, sq, two_mul])).symm

def words (n q : ℕ) : Wires (fun _ : Coordinate n => q) (width (Words n q)) :=
  (Equiv.sigmaEquivProd _ _).trans <|
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) (loc (Fin n) q)).trans (loc (Fin n) _)

theorem words_read (x : Words n q) (i : Coordinate n) :
    read (words n q) (code x) i = code (x i.2 i.1) := by sorry

def blocks (n q : ℕ) : Wires (fun _ : Coordinate n => q+q) (controlWidth n q) :=
  merge (words n q) (words n q)

theorem block_read (x : Block n q) (i : Coordinate n) :
    read (blocks n q) (code x) i =
      pack (flat q q) (code (x.2 i.2 i.1)) (code (x.1 i.2 i.1)) := by sorry

def planes (n q : ℕ) : Wires (fun _ : Signals (Fin n) => q+q) (width (Plane n q)) :=
  (Equiv.sumSigmaDistrib _).trans
    ((Equiv.sumCongr (blocks n q) (blocks n q)).trans (flat _ _))

theorem left_read (z : Plane n q) (i : Coordinate n) :
    read (planes n q) (code z) (Sum.inl i) = read (blocks n q) (code z.1) i := by sorry

theorem right_read (z : Plane n q) (i : Coordinate n) :
    read (planes n q) (code z) (Sum.inr i) = read (blocks n q) (code z.2) i := by sorry

def route (n q : ℕ) : Fin (dataWidth n q) ≃ Fin (width (Plane n q)) :=
  (GridTensor.array (Fin (modes n)) (q+q)).symm.trans <|
    (Equiv.sigmaCongr (order n) (fun _ => Equiv.refl _)).trans (planes n q)

def present (z : Plane n q) : Bits (dataWidth n q) := code z ∘ route n q

theorem read_present (z : Plane n q) (i : Fin (modes n)) :
    read (GridTensor.array _ (q+q)) (present z) i = read (planes n q) (code z) (order n i) := by sorry

def arrange (n p q : ℕ) : Fin (ShearGatesReference.size n p q) ≃ Fin (dataWidth n q + controlWidth n p) :=
  (flat (controlWidth n p) (width (Plane n q))).symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) (route n q).symm).trans (turn (flat _ _))

theorem aligned (h : Block n p) (z : Plane n q) :
    (pack (flat _ _) (code h) (present z)) ∘ arrange n p q = code (h,z) := by sorry

def label (u : Levels n) : Labels (modes n) :=
  fun i => BitVec.ofNat (bits (modes n)) (u (order n i))

theorem label_nat (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2) (i : Fin (modes n)) :
    (label u i).toNat = u (order n i) := by sorry

theorem label_valid (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2) :
    valid (label u) := by sorry

theorem label_inj (hn : 1 ≤ n) (u v : Levels n) (hu : ∑ i, u i ≤ n^2)
    (hv : ∑ i, v i ≤ n^2) (h : label u = label v) : u = v := by sorry

def out (κ : ℕ) (u : Levels n) : Space (dataWidth n (2*κ)) :=
  GridTensor.tensor (LinearOccupationParallel.target κ (label u))

theorem scalar (u : ℕ) (x : Block n q) (i : Coordinate n) :
    signedState q u (read (blocks n q) (code x) i) = CountCells.one u (grid n q x i) := by sorry

theorem output_at (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2)
    (z : Plane n (2*κ)) :
    out κ u (present z) = ShearCells.amplitude (identify n (2*κ) z)
      (fun p => Shears.array u (ShearTranslation.join p)) := by sorry

end FourierSchur.ShearEndWires

end
end

-- Tensor Rows Flat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. Letter-major flattening for the simultaneous array
encoder of Lemma E.2. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion BitCircuit RoutingCircuit
open LinearOccupationParallel (Labels valid)
variable {l a : ℕ}

def flat (z : Counts a) : Labels (a*a) := fun i => z (coord i).1 (coord i).2

theorem flat_slot (z : Counts a) (j r : Fin a) : flat z (slot j r) = z j r := by sorry

theorem flat_from (a : ℕ) : From (fun z : Counts a => z) flat 0 := by sorry

theorem from_flat (a : ℕ) : From (flat (a:=a)) (fun z => z) 0 := by sorry

theorem flat_sum (z : Counts a) :
    ∑ i, (flat z i).toNat = ∑ j, ∑ r, (z j r).toNat := by sorry

theorem flat_total (ha : 2 ≤ a) (hl : l ≤ a^2) (y : Source l a) :
    ∑ i, (flat (counts y) i).toNat = y.1.val := by sorry

theorem flat_valid (ha : 2 ≤ a) (hl : l ≤ a^2) (y : Source l a) :
    valid (flat (counts y)) := by sorry

end FourierSchur.TensorRows

end
end

-- Tensor Call
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3 and Figure 4. Two coherent Schur calls to encode, two to decode -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.TensorCall
open Model NandCompiler Control BitCircuit GateBounds
open Tableaux (Word SchurLabel)
open SchurFront (VariableInput variableSource)
open GridFlagAux (turn)
open scoped Classical

variable {l a N : ℕ} [NeZero l] [NeZero a] {B δ C ε : ℝ}

def exchange (l a : ℕ) := 100*l*(bits (l+1) + bits a)

theorem rewrite_label (l a : ℕ) [NeZero l] [NeZero a] :
    Reach (@tableauState l a _ _) staged (exchange l a) := by sorry

theorem inverse_parallel (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (h : Routed (@tableauState l a _ _) (variableSource ha) B δ) :
    Routed staged (encoded (l:=l) ha) B δ := by sorry

theorem encode (l a : ℕ) [NeZero l] [NeZero a] (ha : 2 ≤ a) (hδ : 0 ≤ δ)
    (h : RoutedBoth (variableSource ha) (@tableauState l a _ _) B δ) :
    RoutedBoth (variableSource ha) (encoded (l:=l) ha)
      (2*B+(exchange l a : ℝ)) (2*δ) := by sorry

end FourierSchur.TensorCall

end
end

-- Grid Word Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma G.3. Polynomials in the actual truncated word algebra

The amplitude jet is an ambient algebra. Both Q and its polynomial
inverse have every coefficient in the embedded subalgebra A_L.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse GridPrimitive Set

variable {ι : Type} {A : ℕ → Field ι} {Y : ℝ → Series ι} {S : Seed ι}
  {L k c D H p : ℕ} {ν P : ℝ}

def WordResult (L k c D H : ℕ) (ν : ℝ) (Y : ℝ → Series ι) (S : Seed ι) : Prop :=
  ∃ hρ : 0 < ((L:ℝ)^D)⁻¹,
    (∃ U, Dyson L hρ Y U) ∧
    ∀ U, Dyson L hρ Y U →
      WordConclusion L k ν ((L:ℝ)^H)⁻¹ ((L:ℝ)^D)⁻¹ 2
        (2*(growth L c)^(2*L)) S (U 1)

theorem word_expansion (hL : 4 ≤ L) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hD : 2*c+12 ≤ D) (hH : D+5 ≤ H) (hc : 4*c+41 ≤ H)
    (ha : SeedBounds L ((L:ℝ)^c) A) (hg : Graded L A)
    (hs : ExactSeed L k ν S A) (ho : Origin L ν A Y) :
    WordResult L k c D H ν Y S := by sorry

theorem WordResult.congr {T : Seed ι} {Z : ℝ → Series ι}
    (h : WordResult L k c D H ν Y S) (hν : 0 ≤ ν)
    (hz : Set.EqOn Y Z (Set.Ico 0 1)) (hs : SameSeed S T) : WordResult L k c D H ν Z T := by sorry

theorem amplitude_graded (L : ℕ) (k : ℕ) (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (v : Word (GridSeed.Tag ι)) :
    Graded L (fun n => PowerSeries.coeff n (GridSeed.amplitude k a g c v)) := by sorry

theorem quartic_words (hL : 4 ≤ L)
    (hD : 2*(4*p+31)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(4*p+31)+41 ≤ H)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, GridSeed.leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P) :
    WordResult L 4 (4*p+31) D H 0 (quarticGenerator l) (bracketSeed (GridCutoff.g L) l) := by sorry

theorem linear_words (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hD : 2*(2*p+25)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(2*p+25)+41 ≤ H)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1)) :
    WordResult L 1 (2*p+25) D H ν (linearGenerator l c ν) (linearSeed (GridCutoff.g L) c l) := by sorry

theorem sample_error (hL : 4 ≤ L) (c : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    16*localError L 2 (2*(growth L c)^(2*L)) z ≤
      (L:ℝ)^((4*c+30)*L) * z^L := by sorry

/-- Displayed estimate of Lemma G.3 for the literal ratio word at each
node. Both polynomial coefficients and inverse coefficients lie in
the actual truncated word algebra. -/
theorem WordResult.nodes (h : WordResult L k c D H ν Y S) (hL : 4 ≤ L)
    {hρ : 0 < ((L:ℝ)^D)⁻¹} {U : ℝ → Series ι} (hu : Dyson L hρ Y U) :
    let z := ((L:ℝ)^H)⁻¹
    let ρ := ((L:ℝ)^D)⁻¹
    ∃ (N : ℕ) (Q I : PowerSeries (Jet ι L)),
      Bounded N Q ∧ Bounded N I ∧ I*Q = 1 ∧ Q*I = 1 ∧
      (∀ j, PowerSeries.coeff j Q ∈ words ι L ∧ PowerSeries.coeff j I ∈ words ι L) ∧
      FreeWords.eval N 0 Q = cut L (U 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ ρ → jetMass ρ (FreeWords.eval N w Q) ≤ 3 ∧
        jetMass ρ (FreeWords.eval N w I) ≤ 3) ∧
      ∀ i < 2*L-1,
        let w := scale L (i+1) z
        jetMass ρ ((↑(run (pulseUnit L) (ratioWord S (steps L k z) k ν w)) : Jet ι L) -
          FreeWords.eval N w Q) ≤ (L:ℝ)^((4*c+30)*L)*z^L := by sorry

end FourierSchur.GridSymbol

end
end

-- Refine Input Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 4.2. The two boundary flags at each site are comparisons
with its fixed physical neighbours after the stable sort. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineInput
open BitCircuit RoutingCircuit RefineCode CBuildBase
open CBuildLists (previous previous_of encoded)
open CFourKernel (rank)

variable {n d L h : ℕ} {X I : Type} [Encoding I]

theorem previous_rank (b : Bool) (i : Fin n) (hi : rank b i ≠ 0) :
    rank b i = rank b (previous b i)+1 := by sorry

theorem previous_block (s : COneLaw.Lists n n) (b : Bool) (i : Fin n) :
    0 < rank b (s.ix.symm i).2 ↔
      rank b i ≠ 0 ∧ s.block i = s.block (previous b i) := by sorry

abbrev Record (d h L : ℕ) := (Fin d × Fin (2^h)) × (Bool → Tick L)

def row (A : Sites n d) (K : Keys n h) (L : ℕ) (i : Fin n) : Record d h L :=
  ((A.letter i,K i),tick n L (A.pos i))

def sorted (A : Sites n d) (K : Keys n h) (L : ℕ) := row A K L ∘ order A K

theorem mark (A : Sites n d) (K : Keys n h) (L : ℕ) (i : Fin n) (b : Bool) :
    (encoded (RefineLists.lists A K) L i).2 b =
      if rank b i = 0 then false
      else decide ((sorted A K L i).1 = (sorted A K L (previous b i)).1) := by sorry

theorem equal_fin {f : X → I} {i j : X → Fin n} (hi : From f i 0) (hj : From f j 0) :
    From f (fun x => decide (i x = j x)) (8*Nat.clog 2 n+11) := by sorry

def flagCost (d h : ℕ) := (8*Nat.clog 2 d+11)+(8*Nat.clog 2 (2^h)+11)+1

variable (A : X → Sites n d) (K : X → Keys n h) (L : ℕ)

theorem flags (i : Fin n) (b : Bool) :
    From (fun x => sorted (A x) (K x) L)
      (fun x => (encoded (RefineLists.lists (A x) (K x)) L i).2 b) (flagCost d h) := by sorry

theorem decode :
    From (fun x => sorted (A x) (K x) L)
      (fun x => encoded (RefineLists.lists (A x) (K x)) L) (n*(2*flagCost d h)) := by sorry

end FourierSchur.RefineInput

end
end

-- C Build Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Assemble the three signed blocks at a single site. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildBlocks
open CBuildBase CBuildBand CBuildFixed CBuildValues
open CBuildLists (Context)
open CFourSlots CFourKernel
open CFourCoeff (Deg)
open ElementaryFixed (val val_int ofNatWord)
variable {m L : ℕ}

def one (L : ℕ) : Scalar L := BitVec.ofInt _ (2^(p L))
def half (L : ℕ) : Scalar L := BitVec.ofInt _ (2^(p L-1))

def home (L : ℕ) (h : Option Bool) (x : Context L) : Lane L → Lane L → Scalar L
  | .inl _, .inr (.inl c) => if h = none then half L else if h = some c then one L else 0
  | .inr (.inl c), .inl _ => 0 - base L c x
  | .inr (.inl c), .inr (.inl d) => if c = d then one L else 0
  | .inr (.inl c), .inr (.inr (b,s,a)) => 0 - coeff L c b s a x
  | .inr (.inr (b,s,a)), .inl _ =>
    if s = none then 0 - ofNatWord (p L) ((x b).1.1.2 a) else 0
  | .inr (.inr t), .inr (.inr t') => if t = t' then one L else 0
  | _, _ => 0

def nextTo (L : ℕ) (d : Bool) (x : Context L) : Lane L → Lane L → Scalar L
  | .inr (.inr (b,s,a)), .inr (.inr (c,t,a')) =>
    if b = c ∧ a = a' ∧ c = d then
      if (x c).2 t s then 0 - one L else 0
    else 0
  | _, _ => 0

def blocks (L : ℕ) (h : Option Bool) (x : Context L) (k : Fin 3) : Lane L → Lane L → Scalar L :=
  if k = 0 then nextTo L true x else if k = 1 then home L h x else nextTo L false x

theorem one_eq (L : ℕ) : val (one L) = 1 := by sorry

theorem half_eq (hL : 1 ≤ L) : val (half L) = 1/2 := by sorry

theorem zero_eq (L : ℕ) : val (0 : Scalar L) = 0 := by sorry

theorem neg_eq (x : Scalar L) (h : |val x| ≤ 2^p L) :
    val ((0 : Scalar L) - x) = -val x := by sorry

theorem minus_eq (L : ℕ) : val (0 - one L) = -1 := by sorry

end FourierSchur.CBuildBlocks

end
end

-- C Build Correct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Evaluation of the dynamic coefficients meets the interval
system perturbation bounds, including all vacant cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.CBuildCorrect
open ElementaryFixed (val)
open CFourKernel CFourNumeric CFourSlots CBuildFixed CBuildBase CBuildPower CBuildValues
open CBuildLists (Context Valid)
open CFourCoeff (Deg)
open Finset hiding val
variable {m L : ℕ} {A : Sites m L} {i : Fin m} {x : Context L}

theorem live (hx : Valid A i x) {b : Bool} {j : Fin m} (h : rank b j < rank b i) :
    ((x b).1.2 (slot A b i j)).1 = true := by sorry

theorem vacant (hx : Valid A i x) (b : Bool) (s : Code L)
    (he : ¬(s ≠ none ∧ ((x b).1.2 s).1 = true)) :
    CFourLog.members A i (b,s) = ∅ := by sorry

theorem both (hx : Valid A i x) (c : Bool) (t : Bool × Code L) :
    |val (shifted L c t x) - CFourLog.evaluate A i (scale L c) t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ ∧
    |val (center L t x) - CFourLog.evaluate A i 0 t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ := by sorry

theorem base_error (hx : Valid A i x) (c : Bool) :
    |val (base L c x) - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ := by sorry

theorem coeff_error (hx : Valid A i x) (c b : Bool) {j : Fin m}
    (hj : rank b j < rank b i) (a : Deg L) :
    |val (coeff L c b (slot A b i j) a x) - CFourCoeff.raw A i c b j a| ≤
      ((2:ℝ)^(500*L^2))⁻¹ := by sorry

theorem empty (hx : Valid A i x) (c b : Bool) (s : Code L)
    (h : ∀ j, rank b j < rank b i → slot A b i j ≠ s) (a : Deg L) :
    coeff L c b s a x = 0 := by sorry

theorem grid (L : ℕ) : CFourNumeric.budget L = (2:ℝ)^(500*L^2) := by sorry

theorem valid (A : Sites m L) (y : Fin m → Context L)
    (h : ∀ i, Valid A i (y i)) : CBuildModel.Valid A (weights y) := by sorry

end FourierSchur.CBuildCorrect

end
end

-- C Build Values Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Boolean cost of the diagonal and off-diagonal site entries -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildValues

open BitCircuit CBuildBase CBuildFixed ElementaryFixed
open CFourCoeff (Deg)
open CFourSlots (Code)
open CBuildLists (Context)

variable {L : ℕ}

theorem context_cost (L : ℕ) (b : Bool) :
    HasCost (fun x : Context L => (x b).1) 0 := by sorry

theorem arg_cost (L : ℕ) (c b : Bool) (s : Code L) :
    HasCost (fun x : Context L => CBuildPower.evalArgs L c b s (x b).1)
      (CBuildPower.budget.eval L) := by sorry

def termCost (L : ℕ) := CBuildPower.budget.eval L + CBuildFixed.budget.eval L

theorem shifted_cost (L : ℕ) (c : Bool) (t : Bool × Code L) :
    HasCost (shifted L c t) (termCost L) := by sorry

theorem center_cost (L : ℕ) (t : Bool × Code L) : HasCost (center L t) (termCost L) := by sorry

theorem sum_cost {ι α : Type} [Encoding α] {n s : ℕ} (f : ι → α → W n)
    (hf : ∀ i, HasCost (f i) s) (S : Finset ι) :
    HasCost (fun x => ∑ i ∈ S, f i x) (2+S.card*(s+cost n)) := by sorry

def logCost (L : ℕ) :=
  2+2*((L+1)*3+1)*(termCost L+termCost L+cost (p L)+cost (p L))

theorem logs_cost (L : ℕ) (c : Bool) : HasCost (logs L c) (logCost L) := by sorry

def baseBill (L : ℕ) := logCost L+CBuildFixed.budget.eval L

theorem base_raw (L : ℕ) (c : Bool) : HasCost (base L c) (baseBill L) := by sorry

def argsBill (L : ℕ) :=
  baseBill L+(2+(CBuildPower.budget.eval L+CBuildPower.budget.eval L))

theorem raw_args_cost (L : ℕ) (c b : Bool) (s : Code L) :
    HasCost (argsRaw L c b s) (argsBill L) := by sorry

def coeffBill (L : ℕ) :=
  (argsBill L + CBuildFixed.budget.eval L + 2) + (2*p L+4)*3

theorem coeff_raw (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) :
    HasCost (coeff L c b s a) (coeffBill L) := by sorry

open Polynomial

def budget : Polynomial ℕ :=
  let r : Polynomial ℕ := 5000*X^2
  let c := 100000*(r+1)^4
  let u := CBuildPower.budget
  let v := CBuildFixed.budget
  let t := u+v
  let b := 2+2*((X+1)*3+1)*(t+t+c+c)+v
  b+(2+(u+u))+v+2+(2*r+4)*3

theorem budget_eval (L : ℕ) : budget.eval L = coeffBill L := by sorry

theorem base_cost (L : ℕ) (c : Bool) : HasCost (base L c) (budget.eval L) := by sorry

theorem coeff_cost (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) :
    HasCost (coeff L c b s a) (budget.eval L) := by sorry

end FourierSchur.CBuildValues

end
end

-- C Build Scan All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Shared directional scans, with an input flag at each link -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff BitCircuit RoutingCircuit RoutingNetwork
open scoped Classical

abbrev Chain (m L : ℕ) := Fin m → SiteInfo L × Bool

variable {m L : ℕ}

def advance (L : ℕ) (x : (SiteInfo L × Bool) × SlotState L) : SlotState L :=
  if x.1.2 then step L (x.2,x.1.1) else first L x.1.1

def position (b : Bool) (i : Fin m) : Fin m :=
  if b then i else ⟨m-1-i.val,by omega⟩

theorem rank_range (b : Bool) (i : Fin m) : rank b i < m := by sorry

theorem position_rank (b : Bool) (i : Fin m) :
    position b ⟨rank b i,rank_range b i⟩ = i := by sorry

def feed (b : Bool) (x : Chain m L) (k : ℕ) : SiteInfo L × Bool :=
  if hk : k < m then x (position b ⟨k,hk⟩) else ((0,fun _ => 0),false)

theorem feed_rank (b : Bool) (x : Chain m L) (i : Fin m) : feed b x (rank b i) = x i := by sorry

def blank (L : ℕ) : SlotState L := fun _ => (false,0,fun _ => 0)

def history (b : Bool) (x : Chain m L) : ℕ → SlotState L :=
  PrefixCircuit.accumulated (advance L) (blank L) (feed b x)

def all (m L : ℕ) (b : Bool) (x : Chain m L) (i : Fin m) : SlotState L :=
  history b x (rank b i+1)

theorem all_eq (b : Bool) (x : Chain m L) (i : Fin m) :
    all m L b x i = advance L (x i,history b x (rank b i)) := by sorry

theorem all_first (b : Bool) (x : Chain m L) (i : Fin m) (h : (x i).2 = false) :
    all m L b x i = first L (x i).1 := by sorry

theorem all_step (b : Bool) (x : Chain m L) (i j : Fin m) (h : (x i).2 = true)
    (hij : rank b i = rank b j + 1) :
    all m L b x i = step L (all m L b x j,(x i).1) := by sorry

open Polynomial

def running : Polynomial ℕ := budget + budget +
  (((X+1)*3+1)*(1+((X+2)+(100*X+1)*(500*X^2+2))))*3

def allBudget : Polynomial ℕ := 2 + running

theorem running_eval (L : ℕ) :
    running.eval L = budget.eval L + budget.eval L + width (SlotState L) * 3 := by sorry

theorem advance_cost (L : ℕ) : HasCost (advance L) (running.eval L) := by sorry

theorem feed_from (m L : ℕ) (b : Bool) :
    From (fun x : Chain m L => x) (fun x => take m (feed b x)) 0 := by sorry

theorem history_from (m L : ℕ) (b : Bool) :
    From (fun x : Chain m L => x) (fun x => take (m+1) (history b x))
      (2+m*running.eval L) := by sorry

theorem all_from (m L : ℕ) (b : Bool) :
    From (fun x : Chain m L => x) (all m L b) (m*allBudget.eval L) := by sorry

theorem all_cost (m L : ℕ) (b : Bool) : HasCost (all m L b) (m*allBudget.eval L) := by sorry

end FourierSchur.CBuildScan

end
end

-- Refine Repeat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Iteration of physically routed key extension -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.RefineRepeat
open RefineCode RefineKeys Model BitCircuit RoutingCircuit NandCompiler Control
open RefineBitStep
variable {n d h b : ℕ} {δ : ℝ}

def Built (A : Label n d → Sites n d) (h b : ℕ) (δ : ℝ) : Prop :=
  ∃ f : Label n d → Keys n h → ℂ,
    Reach (fun l => ket (code (data l)))
      (fun l => ∑ K, f l K • ket (code (data l,K))) b ∧
    ∀ l, ∑ K, ‖f l K - (Real.sqrt (weight (A l) K):ℂ)‖^2 ≤ δ^2

def start (n d : ℕ) :=
  192*(2+0)+3*(width (Data n d)+width (Data n d × Keys n 0))

theorem empty :
    Reach (fun l : Label n d => ket (code (data l)))
      (fun l => ∑ K : Keys n 0, (1:ℂ) • ket (code (data l,K))) (start n d) := by sorry

theorem grow (f : Label n d → Keys n h → ℂ) (g : Slice n d h → Bits n → ℂ)
    (hg : Reach (fun x => ket (code (saved x)))
      (fun x => ∑ z, g x z • ket (code (next (x,z)))) b) :
    Reach (fun l => ∑ K, f l K • ket (code (data l,K)))
      (fun l => ∑ Q, RefineAccum.lift (f l) (fun K => g (l,K)) Q •
        ket (code (data l,Q))) b := by sorry

theorem iterate (A : Label n d → Sites n d) (h b : ℕ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hstep : ∀ j < h, Step A j b δ) :
    ∃ f : Label n d → Keys n h → ℂ,
      Reach (fun l => ket (code (data l)))
        (fun l => ∑ K, f l K • ket (code (data l,K))) (h*b + start n d) ∧
      (∀ l, ∑ K, ‖f l K‖^2 = 1) ∧
      ∀ l, ∑ K, ‖f l K - (Real.sqrt (weight (A l) K):ℂ)‖^2 ≤ ((h:ℝ)*δ)^2 := by sorry

theorem repeat_keys (A : Label n d → Sites n d) (h b : ℕ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hstep : ∀ j < h, Step A j b δ) :
    Built A h (h*b + (192*(2+0)+3*(width (Data n d)+width (Data n d × Keys n 0))))
      ((h:ℝ)*δ) := by sorry

end FourierSchur.RefineRepeat

end
end

-- Small Prepare Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The conditional numerator and denominator on a dyadic score
table are computed by fan-in two Boolean circuits, without a memory oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace FourierSchur.SmallPrepare
open Model BitCircuit Finset RoutingCircuit CTwoRoundScalar
open scoped Classical
variable {N L : ℕ}

abbrev State (N L : ℕ) := Scores N L × Addr N

theorem test_cost (y : Addr N) (i : Fin (digits N)) (b : Bool) :
    HasCost (fun z : Addr N => decide (test z i b y)) (2*digits N+2) := by sorry

def selected (i : Fin (digits N)) (b : Bool) (j : Fin N) (z : State N L) : ℤ :=
  if test z.2 i b (code j) then ((z.1 j).toNat : ℤ) else 0

def piece (N L : ℕ) := 2*digits N+2 + (wide L*2 + 2) + wide L * 3

theorem selected_cost (i : Fin (digits N)) (b : Bool) (j : Fin N) :
    HasCost (fun z : State N L => BitVec.ofInt (wide L) (selected i b j z))
      (piece N L) := by sorry

def wordPrice (N L : ℕ) := 2+N*(piece N L+16*(wide L+1)^3)
def ratioPrice (N L : ℕ) := wordPrice N L + wordPrice N L +
  ElementaryRatio.divCharge (wide L) (12*L+1) + CTwoRound.clipCost (wide L) (12*L+1)

theorem word_cost (i : Fin (digits N)) (b : Bool) :
    HasCost (fun z : State N L => word z.1 z.2 i b) (wordPrice N L) := by sorry

theorem ratio_cost (i : Fin (digits N)) :
    HasCost (fun z : State N L => reading z.1 z.2 i) (ratioPrice N L) := by sorry

end FourierSchur.SmallPrepare

end
end

-- Small Young
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Approximate an adjacent Young generator on the entire valid
Fourier register. A common scratch bank suffices for all generators. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallYoung
open Tableaux SmallValid Model NandCompiler BitCircuit ShuffleLift
open scoped Classical
variable {k p R : ℕ} {i j : Fin k} {c s : BitVec (w k) → ℝ}

theorem placed (h : i.val+1 = j.val) (hr : Reflection (k:=k) c s R) :
    Reach (fun L : FourierLabel k => ket (code (label L))) (column i j c s)
      (preprocessing k + R + preprocessing k) := by sorry

theorem superposition (h : i.val+1 = j.val) (hr : Reflection (k:=k) c s R) :
    Reach input (image i j c s) (preprocessing k + R + preprocessing k) := by sorry

def fee (k p : ℕ) := preprocessing k + YoungRotation.B.eval (w k+(p+1)) + preprocessing k

theorem circuit (h : i.val+1 = j.val) (p : ℕ) :
    ∃ a, a ≤ fee k p ∧ ∃ C : Circuit (width (Label k)+a), C.length ≤ fee k p ∧
      ∀ z : FourierLabel k → ℂ,
        ‖run C (clean _ a (input z)) -
          clean _ a (input (SmallFourier.action (Equiv.swap i j) z))‖ ≤
            ((2:ℝ)^p)⁻¹ * ‖input z‖ := by sorry

theorem adjacent (h : i.val+1 = j.val) (p : ℕ) :
    Close (fun z : {z : FourierLabel k → ℂ // ‖input z‖ ≤ 1} => input z.val)
      (fun z => input (SmallFourier.action (Equiv.swap i j) z.val))
      (fee k p) ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.SmallYoung

end
end

-- Schur Pad Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 3.1. Reversible computation of the length-n Fourier frame.
A retained copy of the original length controls the inverse mask. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPad
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open Tableaux hiding width
open LabelConversion (digits Packed pack_cost_zero unpack_cost_zero)
open DecodeWiring (Frame Slot slot)
variable {n k d : ℕ}

def middle (p : Pairs n) := (start p,trace p)

def finish (p : Pairs n) := (p.1,frame (full p))

def fee (n : ℕ) := 7*digits n + 9

theorem fill_at (s : Slot n) :
    From (@middle n) (fun p => raw (full p) s) (fee n) := by sorry

theorem clear_at (s : Slot n) :
    From (@finish n) (fun p => raw p s) (fee n) := by sorry

def frameBill (n : ℕ) := (n*4+1)*fee n

theorem forward (n : ℕ) :
    From (@start n) finish (scanPrice n + frameBill n) := by sorry

theorem backward (n : ℕ) :
    From (@finish n) start (frameBill n) := by sorry

end FourierSchur.SchurPad

end
end

-- Hodge Route Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Size of the coherent column shuffles with all control registers -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HodgeRoute
open BitCircuit CosetCode
variable {N d v : ℕ}

def routeBudget (N : ℕ) := 10000000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3

theorem R_width (N d : ℕ) : width (R N d) = N*w (d+N) := by sorry

theorem P_width (N : ℕ) : width (P N) = 2^w N*w N := by sorry

theorem word_bound (hd : d ≤ N) : w (d+N) ≤ w (N+1)+1 := by sorry

theorem charges (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    firstFee (HodgeCode.Control N d v) N d v ≤ routeBudget N ∧
    lastFee (HodgeCode.Control N d v) N d v ≤ routeBudget N := by sorry

theorem first_bound (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    firstFee (HodgeCode.Control N d v) N d v ≤ routeBudget N := by sorry

theorem last_bound (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    lastFee (HodgeCode.Control N d v) N d v ≤ routeBudget N := by sorry

end FourierSchur.HodgeRoute

end
end

-- Query Scan Payload
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Carry a payload along a stable sorting permutation -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingCircuit RoutingRecord Capacity BitCircuit CosetRoute
open CosetCode (sortCost address Addr)
variable {n w d : ℕ}

theorem push_payload {m p : ℕ} {X A : Type} [Encoding A] {u : X → A} [NeZero d]
    (hn : 2 ≤ n) (hd : CosetCode.w d ≤ CosetCode.w m + CosetCode.w n)
    (g : X → Coset.Perm n) (data : X → Fin n → Fin d)
    (hg : From u (fun z => small (g z)) p) (hh : From u data 0) :
    From u (fun z => data z ∘ g z) (p+(2+sortCost n m)+sortCost n m) := by sorry

theorem push_side (hn : 2 ≤ n) (w : ℕ) :
    From (@src n w) (fun z => (digit ∘ side z) ∘ perm z)
      (3*budget n w+(2+sortCost n (2*n+1))+sortCost n (2*n+1)) := by sorry

theorem small_price {s b : ℕ} (hs : s ≤ b) (hb : 1 ≤ b) :
    3*b+(2+s)+s ≤ 7*b := by sorry

theorem read_side {X A : Type} [Encoding A] {u : X → A} {p : ℕ}
    (data : X → Fin n → Bool) (h : From u (fun z => digit ∘ data z) p) :
    From u data p := by sorry

theorem sorted_side (hn : 0 < n) (w : ℕ) :
    From (@src n w) (fun z => side z ∘ perm z) (7*budget n w) := by sorry

end FourierSchur.QueryScan

end
end

-- Tensor Factor Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Occupation superposition for an arbitrary linear output register -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorFactor
open Coset TensorFiber TensorBundle TensorPad
open scoped Classical
variable {l a b : ℕ} {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem average (g : State (Sorted l (Fin b))) (H : Sorted l (Fin b) → E) :
    ∑ μ, g μ • H μ =
      ∑ z, (amp (Orbit (sort z)) * symmetric l (Fin b) g z) • H (sort z) := by sorry

theorem sort_scatter (x : Data l a) (w : RowWord l a) :
    sort (scatter x w) = sort (put (sort w).val x) := by sorry

theorem merge {m : Tags l a} {f : Data l a → ℂ} (hf : Fixed m f)
    (H : Sorted l (Fin ((a+1)*a)) → E) (x : Data l a) :
    ∑ w : RowWord l a,
      (amp (Orbit (sort (scatter x w))) *
        symmetric l (Fin ((a+1)*a)) (compress row val m f) (scatter x w)) • H (sort (scatter x w)) =
    (f x / ∏ r, (Real.sqrt (Nat.multinomial Finset.univ (cnt m x r)) : ℂ)) •
      H (sort (put m.val x)) := by sorry

theorem folded {m : Tags l a} {f : Data l a → ℂ} (hf : Fixed m f)
    (H : Sorted l (Fin ((a+1)*a)) → E) :
    ∑ μ, compress row val m f μ • H μ =
    ∑ y, (f y / ∏ r, (Real.sqrt (Nat.multinomial Finset.univ (cnt m y r)) : ℂ)) •
      H (sort (put m.val y)) := by sorry

theorem sum_compress [NeZero a] (ha : 2 ≤ a) (x : SchurFront.VariableInput l a)
    (t : T l a) (H : Sorted l (Fin ((a+1)*a)) → E) :
    ∑ μ, compress row val (tag ha t) (f x t) μ • H μ =
    ∑ z, (TensorCall.block x t.val z / ∏ r : Fin a, (Real.sqrt
      (Nat.multinomial Finset.univ (cnt (tag ha t) (pad t z) r.castSucc)) : ℂ)) •
      H (sort (put (tag ha t).val (pad t z))) := by sorry

/-- On every occupied register the amplitude agrees with the actual decoded
letter-by-row count words computed by the reversible counting circuit. -/
theorem readout [NeZero a] (ha : 2 ≤ a) (hl : l ≤ a^2)
    (x : SchurFront.VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : compress row val (tag ha t) (f x t) μ ≠ 0) :
    compress row val (tag ha t) (f x t) μ =
      (∏ r : Fin a, (Real.sqrt (Nat.multinomial Finset.univ (fun j : Fin a =>
        (TensorRows.counts (t.val.1,TensorCall.rows ha t.val,val ∘ μ.val) j r).toNat)) : ℂ)) *
        f x t (val ∘ μ.val) := by sorry

end FourierSchur.TensorFactor

end
end

-- Tensor Pad Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Reversible passage from the paired shuffle to the occupation counter -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.TensorPad
open TensorCall (Header header rows)
open TensorBundle (row val)
open TensorPairWire (charge span Letters Joined joinSymbols)
open BitCircuit RoutingCircuit NandCompiler GateBounds
open scoped Classical

variable {l a : ℕ} {X : Type}

theorem join_pairs (ha : 2 ≤ a) (hl : l ≤ a^2) (t : X → T l a) (μ : X → Pairs l a)
    (hr : ∀ x, row ∘ (μ x).val = (tag ha (t x)).val) :
    From (fun x => ((t x).val.1,rows ha (t x).val,val ∘ (μ x).val)) (fun x => (μ x).val)
      (tagCost l a + charge ((a+1)*a) l (span a)) := by sorry

theorem split_pairs (hl : l ≤ a^2) (μ : X → Pairs l a) :
    From (fun x => (μ x).val) (fun x => val ∘ (μ x).val)
      (charge ((a+1)*a) l (span a)) := by sorry

variable [NeZero l]

theorem finish_charge (ha : 2 ≤ a) (hl : l ≤ a^2) :
    192*((rowCost l a+charge ((a+1)*a) l (span a))+
      (tagCost l a+charge ((a+1)*a) l (span a)))+
      3*(width (Header l × Joined l a) + width (Header l × TensorRows.Source l a)) ≤
      2000000000000*a^2*(bits a+1)^3 := by sorry

theorem finish (ha : 2 ≤ a) (hl : l ≤ a^2) (t : X → T l a) (μ : X → Pairs l a)
    (hr : ∀ x, row ∘ (μ x).val = (tag ha (t x)).val) :
    Reach (fun x => ket (code (header (t x).val,(μ x).val)))
      (fun x => ket (code (header (t x).val,((t x).val.1,rows ha (t x).val,val ∘ (μ x).val))))
      (2000000000000*a^2*(bits a+1)^3) := by sorry

end FourierSchur.TensorPad

end
end

-- Small Rows Profile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Compile the row-length vector from a path in entry order. The
profile uses fixed-width binary words capable of storing k itself. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCorner BitCircuit RoutingCircuit RoutingRecord SparseLookup Finset SmallBatch
open LabelConversion (idx digits idx_val idx_le expand Index plus plus_idx)
open SmallValid (Path chunks blocks spanSize)
open scoped Classical
variable {k : ℕ}

def recordPrice (k : ℕ) := k*(digits k*2 + (digits k*2 + 2 + (6*digits k+2)))

theorem records_cost (k : ℕ) : HasCost (@records k) (recordPrice k) := by sorry

abbrev Chunks (k : ℕ) := Fin (blocks k) → Arr (digits k) (spanSize k)

theorem location (hk : 0 < k) (i : Fin k) :
    ∃ z : Fin (blocks k) × Fin (spanSize k), chunks hk z.1 z.2 = i := by sorry

def locate (hk : 0 < k) (i : Fin k) := (location hk i).choose

theorem locate_eq (hk : 0 < k) (i : Fin k) :
    chunks hk (locate hk i).1 (locate hk i).2 = i := by sorry

def gather (hk : 0 < k) (z : Chunks k) (i : Fin k) : Index k :=
  z (locate hk i).1 (locate hk i).2

theorem gather_cost (hk : 0 < k) : HasCost (gather hk) 0 := by sorry

def lengthsOf (hk : 0 < k) (x : Path k) :=
  gather hk (fun a => query hk (group hk a) (records x))

theorem lengthsOf_path (hk : 0 < k) {s : Shape k} (T : SYT s) :
    lengthsOf hk (SmallValid.path T) = profile s := by sorry

def rowRoom (k : ℕ) := width (Table (digits k) k) + (16*recordPrice k +
  (width (Chunks k) + (scratch k (digits k) (spanSize k) + 16*0)))

def rowPrice (k : ℕ) := 2*(192*recordPrice k+width (Table (digits k) k)) +
  (2*(blocks k*price k (digits k) (spanSize k))+(192*0+width (Fin k → Index k)))

theorem rows_circuit (hk : 0 < k) :
    Realizes (lengthsOf hk) (rowRoom k) (rowPrice k) := by sorry

end FourierSchur.SmallRows

end
end

-- Multiset Shuffle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.4. Coherent uniform multiset shuffles

The first circuit retains the sorted input on its own wires at all times.
The second maps between the sorted word and the symmetric row alone. In
both cases the sums range over arbitrary coherent combinations of contents.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.ShuffleCopy FourierSchur.ShuffleRow FourierSchur.ShuffleOrdersCircuit
open FourierSchur.ShuffleControl FourierSchur.ShuffleCost
namespace FourierSchur.MultisetShuffle

def polynomial (b : ℕ) := CosetFirst.polynomial b + extra b

def budget (k d : ℕ) (δ : ℝ) := k*w d*polynomial (logBudget k δ)

theorem polynomial_mono : Monotone polynomial := by sorry

theorem allowance (k d b : ℕ) (δ : ℝ) (hd : 2 ≤ d) (hb : w k ≤ b)
    (hb' : b ≤ logBudget k δ) :
    CosetFirst.budget k d b + (3*(k*Fisher.polynomial b) + m k + 2*n k d) ≤ budget k d δ := by sorry

theorem tiny (k d : ℕ) (hk : k ≤ 1) :
    ∃ C : Circuit (wires k d 0 0), C.length ≤ k * w d ∧
      ∀ ψ : Row k d,
        let v := ∑ μ, ψ μ • blank 0 0 μ
        let z := ∑ μ, ψ μ • saved 0 0 μ
        run C v = z ∧ run (dagger C) z = v := by sorry

theorem prepare (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r, wires k d u r ≤ budget k d δ ∧
      ∃ c : Circuit (body k d u r), c.length + n k d ≤ budget k d δ ∧ Plain c δ := by sorry

theorem shuffle (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r, wires k d u r ≤ budget k d δ ∧
      ∃ C : Circuit (wires k d u r),
        C.length ≤ budget k d δ ∧ (dagger C).length ≤ budget k d δ ∧
        (∀ ψ : Row k d,
          let v := ∑ μ, ψ μ • blank u r μ
          let z := ∑ μ, ψ μ • saved u r μ
          ‖run C v - z‖ ≤ δ * ‖ψ‖ ∧ ‖run (dagger C) z - v‖ ≤ δ * ‖ψ‖) ∧
      ∃ D : Circuit (body k d u r),
        D.length ≤ budget k d δ ∧ (dagger D).length ≤ budget k d δ ∧
        ∀ ψ : Row k d,
          let v := clean _ r (initial u ψ)
          let z := ∑ μ, ψ μ • uniformRow u r μ
          ‖run D v - z‖ ≤ δ * ‖ψ‖ ∧ ‖run (dagger D) z - v‖ ≤ δ * ‖ψ‖ := by sorry

/-- The construction in the last sentence of the proof. Sorting is exact
and is paid for separately, before the controlled inverse is applied. -/
theorem via_sort (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r t, wires k d u r + t ≤ 2 * budget k d δ ∧
      ∃ D : Circuit (wires k d u r+t),
        D.length ≤ 2 * budget k d δ ∧ (dagger D).length ≤ 2 * budget k d δ ∧
        ∀ ψ : Row k d,
          let v := clean _ t (∑ μ, ψ μ • ShuffleRecovery.missing u r μ)
          let z := clean _ t (∑ μ, ψ μ • blank u r μ)
          ‖run D v - z‖ ≤ δ * ‖ψ‖ ∧ ‖run (dagger D) z - v‖ ≤ δ * ‖ψ‖ := by sorry

end FourierSchur.MultisetShuffle

end
end

-- Schur Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. A common exponent for the non-recursive gate costs -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchurBudget

/-- On a bit length bounded by eight times the logarithm, a cost is
dominated by one fixed power of that logarithm. -/
def Controlled (f : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ (b : ℕ) (L : ℝ), 2 ≤ L → (b:ℝ) ≤ 8*L → (f b:ℝ) ≤ L^c

theorem argument : Controlled (fun b => b) := by sorry

theorem constant (a : ℕ) : Controlled (fun _ => a) := by sorry

variable {f g : ℕ → ℕ}

theorem plus (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun b => f b + g b) := by sorry

theorem times (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun b => f b * g b) := by sorry

theorem power (e : ℕ) (hf : Controlled f) : Controlled (fun b => f b ^ e) := by sorry

def price (b : ℕ) :=
  CosetFirst.polynomial b + 6 + 2715*b + 5000000000*b^3

theorem price_controlled : Controlled price := by sorry

theorem precision (n : ℕ) (δ : ℝ) (hn : 2 ≤ n) (he : 0 < δ) (he' : δ ≤ 1/10) :
    Nat.clog 2 (n+1) ≤ Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊ ∧
    ((Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊ + 5 : ℕ):ℝ) ≤ 8 * Real.log (2*n/δ) := by sorry

theorem arithmetic (n d b : ℕ) (hd : 2 ≤ d) (hb : Nat.clog 2 (n+1) ≤ b) :
    n*Nat.clog 2 d*CosetFirst.polynomial (b+5)
      + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)
      + 5000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^3 ≤ n*Nat.clog 2 d*price (b+5) := by sorry

/-- A single natural exponent applies over all sizes and precisions. The
first three summands are the input circuit and the last one is the
non-recursive part of the output circuit. -/
theorem bound : ∃ c : ℕ, ∀ (n d : ℕ) (δ : ℝ), 2 ≤ n → 2 ≤ d → 0 < δ → δ ≤ 1/10 →
    ((n*Nat.clog 2 d*CosetFirst.polynomial (Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊+5)
      + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)
      + 5000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^3 : ℕ) : ℝ)
      ≤ n*(Nat.clog 2 d:ℝ)*Real.log (2*n/δ)^c := by sorry

theorem log_third {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (he : 0 < δ) (he' : δ ≤ 1/10) :
    0 ≤ Real.log (2*n/(δ/3)) ∧ Real.log (2*n/(δ/3)) ≤ Real.log (2*n/δ)^2 := by sorry

/-- Apply the bound at the error allocated to one of three stages. -/
theorem third : ∃ c : ℕ, ∀ (n d : ℕ) (δ : ℝ), 2 ≤ n → 2 ≤ d → 0 < δ → δ ≤ 1/10 →
    ((n*Nat.clog 2 d*CosetFirst.polynomial (Nat.clog 2 ⌈((n:ℝ)+2)/(δ/3)⌉₊+5)
      + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)
      + 5000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^3 : ℕ) : ℝ)
      ≤ n*(Nat.clog 2 d:ℝ)*Real.log (2*n/δ)^c := by sorry

theorem polynomial (P : Polynomial ℕ) : Controlled (fun b => P.eval b) := by sorry

theorem cutoff (n : ℕ) (δ : ℝ) (he : 0 < δ) (he' : δ ≤ 1/10) :
    let L := Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊ + 5
    32*n ≤ 2^L ∧ 2*(n:ℝ)/((2:ℝ)^L)^2 ≤ δ/3 := by sorry

/-- Add all four uses of a refinement circuit of arbitrary fixed
polynomial tariff. Choose its precision to meet a third of the error. -/
theorem full (tariff : Polynomial ℕ) :
    ∃ c : ℕ, ∀ (n d : ℕ) (δ : ℝ), 2 ≤ n → 2 ≤ d → 0 < δ → δ ≤ 1/10 →
    ∃ L : ℕ, 32*n ≤ 2^L ∧ 2*(n:ℝ)/((2:ℝ)^L)^2 ≤ δ/3 ∧
      ((n*Nat.clog 2 d*CosetFirst.polynomial (Nat.clog 2 ⌈((n:ℝ)+2)/(δ/3)⌉₊+5)
        + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)
        + 5000000000*n*Nat.clog 2 d*(Nat.clog 2 n+1)^3
        + 4*(n*Nat.clog 2 d*tariff.eval L) : ℕ) : ℝ)
        ≤ n*(Nat.clog 2 d:ℝ)*Real.log (2*n/δ)^c := by sorry

end FourierSchur.SchurBudget

end
end

-- Schur Front Coset
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. Coset preparation with dynamic sorted labels and padded images -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler GateBounds BitCircuit
open Tableaux (Word)
open Coset (Sorted Perm fullJ)
open CosetCode (images inCode outCode)
open scoped Classical

variable {n d u : ℕ}

def prec (n : ℕ) (δ : ℝ) := Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊ + 5

def cosetBill (n d : ℕ) (δ : ℝ) :=
  n*Nat.clog 2 d*CosetFirst.polynomial (prec n δ)

def imageState (a : Word n d → ℂ) : Space (CosetCode.n n d + CosetCode.m n) :=
  ∑ μ : Sorted n (Fin d), ∑ g : Perm n,
    fullJ a μ g • ket (join (code μ.val) (code (images g)))

theorem input_padded (a : Word n d → ℂ)
    (h : CosetCode.n n d ≤ CosetCode.n n d + CosetCode.m n + u) :
    ReachPad h (letters a) = ∑ x, a x • ket (inCode u x) := by sorry

theorem output_padded (a : Word n d → ℂ)
    (h : CosetCode.n n d + CosetCode.m n ≤ CosetCode.n n d + CosetCode.m n + u) :
    ReachPad h (imageState a) =
      ∑ μ : Sorted n (Fin d), ∑ g : Perm n, fullJ a μ g • ket (outCode u μ g) := by sorry

theorem price_mono : Monotone CosetFirst.polynomial := by sorry

theorem coset (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (fun a : UnitInput n d => letters a.val)
      (fun a => imageState a.val) (CosetCode.m n + cosetBill n d δ) δ := by sorry

end FourierSchur.SchurFront

end
end

-- Schur Middle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One height-d call with coherent spectators and no ancilla charge -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FourierSchur.SchurMiddle
open scoped Classical InnerProductSpace
open Model Control GateBounds Tableaux NandCompiler SchurSlice
open ShuffleLift (slot slot_run slot_block slot_ket)
open GridFlagAux (turn pack_turn)
variable {n d a : ℕ} {g δ : ℝ}

theorem scale (s t : Space (W n)) (h : (short Main.data n d).valid s t) (z : ℂ) :
    (short Main.data n d).valid (z • s) (z • t) := by sorry

theorem norm_eq (s t : Space (W n)) (h : (short Main.data n d).valid s t) :
    ‖s‖ = ‖t‖ := by sorry

theorem scaled (c : Circuit (W n+a))
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ a s) - clean _ a t‖ ≤ δ)
    (s t : Space (W n)) (h : (short Main.data n d).valid s t) :
    ‖run c (clean _ a s) - clean _ a t‖ ≤ δ * ‖s‖ := by sorry

abbrev S (n d : ℕ) := BitCircuit.width (Word n d)
abbrev UnitInput (n d : ℕ) :=
  {x : Word n d → ℂ // ‖load (SchurCode.code n d).input x‖ = 1}

def label (μ : Sorted n d) : Bits (S n d) := BitCircuit.code μ.val
theorem inj : Function.Injective (@label n d) := by sorry

theorem blocks (e : Layout (S n d+a) a (S n d)) (v : Sorted n d → Space a) :
    ‖∑ μ, slot e (label μ) (v μ)‖^2 = ∑ μ, ‖v μ‖^2 := by sorry

def held (v : Word n d → ℂ) (F : (Word n d → ℂ) → Sorted n d → Space (W n)) :=
  ∑ μ : Sorted n d, slot (turn (flat (S n d) (W n))) (label μ) (F v μ)

theorem stage (h : (short Main.data n d).has g δ) (hδ : 0 ≤ δ) :
    Routed (fun v : UnitInput n d => held v.val src)
      (fun v => held v.val dst) g δ := by sorry

def input (v : UnitInput n d) :=
  ∑ μ : Sorted n d, ∑ g : Perm n, Coset.fullJ v.val μ g •
    ket (join (label μ) ((FourierCode.code n).input ⟨Fin.last n,g⟩))

def output (v : UnitInput n d) :=
  ∑ μ : Sorted n d, ∑ L : FourierLabel n, CosetJoint.image v.val μ L.1 L.2.1 L.2.2 •
    ket (join (label μ) ((FourierCode.code n).output ⟨Fin.last n,L⟩))

theorem execute (h : (short Main.data n d).has g δ) (hδ : 0 ≤ δ) :
    Routed (@input n d) output g δ := by sorry

end FourierSchur.SchurMiddle

end
end

-- Decode Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Extending a coherent preparation to an arbitrary reference

A reference need not determine the input label. The pair of the reference
and input label suffices. This includes a spectator tableau whose valid
values depend on the shape. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.DecodeControl
open Model NandCompiler Control
open ShuffleLift (slot slot_ket slot_block slot_run)

variable {m n a : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem norm_sq_sum (e : Layout m n a) (v : Bits a → Space n) :
    ‖∑ r, slot e r (v r)‖ ^ 2 = ∑ r, ‖v r‖ ^ 2 := by sorry

theorem lifted (e : Layout m n a) (c : Circuit n) (v w : I → Space n)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ψ : I → ℂ, ‖run c (∑ i, ψ i • v i) - ∑ i, ψ i • w i‖ ≤
      δ * ‖WithLp.toLp 2 ψ‖)
    (r : J → Bits a) (p : J → I) (hi : Function.Injective (fun j => (r j,p j)))
    (α : J → ℂ) :
    ‖run (place e c) (∑ j, α j • slot e (r j) (v (p j))) -
      ∑ j, α j • slot e (r j) (w (p j))‖ ≤ δ * ‖WithLp.toLp 2 α‖ := by sorry

theorem unprepare (e : Layout m n a) (c : Circuit n) (v w : I → Space n)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ψ : I → ℂ, ‖run c (∑ i, ψ i • v i) - ∑ i, ψ i • w i‖ ≤
      δ * ‖WithLp.toLp 2 ψ‖)
    (r : J → Bits a) (p : J → I) (hi : Function.Injective (fun j => (r j,p j)))
    (α : J → ℂ) :
    ‖run (dagger (place e c)) (∑ j, α j • slot e (r j) (w (p j))) -
      ∑ j, α j • slot e (r j) (v (p j))‖ ≤ δ * ‖WithLp.toLp 2 α‖ := by sorry

end FourierSchur.DecodeControl

end
end

-- Original Alphabet Connected
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A neighborhood suffices for a finite-dimensional unitary group

A spectral path from the identity to each unitary avoids any choice of
additional coset representatives for the gate alphabet.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open DenseLibrary Matrix
open scoped Matrix.Norms.L2Operator Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def rename (e : ι ≃ κ) : GroupU ι ≃* GroupU κ :=
  let a := reindexAlgEquiv ℂ ℂ e
  let b : Mat ι ≃⋆* Mat κ :=
    { toFun := a
      invFun := a.symm
      left_inv := a.left_inv
      right_inv := a.right_inv
      map_mul' := map_mul a
      map_star' := fun M => (conjTranspose_reindex e e M).symm }
  (Unitary.mapEquiv b).toMulEquiv

theorem rename_continuous (e : ι ≃ κ) : Continuous (rename e) := by sorry

def diagonalPath (z : ι → ℂ) (t : ℝ) : GroupU ι :=
  let d := fun i => phase (t * (z i).arg)
  have h : star (diagonal d) = diagonal (fun i => star (d i)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij,Ne.symm hij]
  ⟨diagonal d,by
    constructor
    · rw [h,diagonal_mul_diagonal]
      simp only [d,← phase_neg,← phase_add,neg_add_cancel,phase_0,diagonal_one]
    · rw [h,diagonal_mul_diagonal]
      simp only [d,← phase_neg,← phase_add,add_neg_cancel,phase_0,diagonal_one]⟩

theorem diagonalPath_continuous (z : ι → ℂ) : Continuous (diagonalPath z) := by sorry

theorem diagonalPath_zero (z : ι → ℂ) : diagonalPath z 0 = 1 := by sorry

theorem diagonalPath_one (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (diagonalPath z 1).val = diagonal z := by sorry

theorem spectral_path (U : GroupU ι) :
    ∃ f : ℝ → GroupU ι, Continuous f ∧ f 0 = 1 ∧ f 1 = U := by sorry

theorem generate_all (H : Subgroup (GroupU ι)) (hc : IsClosed (H : Set (GroupU ι)))
    (hs : ∀ t : Tag ι, rotate (axis t) (4*angle) ∈ H) (U : GroupU ι) : U ∈ H := by sorry

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- SK Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Finite-precision synthesis, for an entire circuit -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKAlgorithm
open Model Generation Library SpecialLibrary SKCompiler EffectiveLibrary
variable {G : Alphabet} {n : ℕ}

def extra (B : Data G) (n T : ℕ) : Circuit (n+1) :=
  List.replicate T (Control.placeGate (LibrarySynthesis.lastFlag n) B.letter)

def compile (B : Data G) (Y : Access) (C : Circuit n) (A : Feed n) (r : ℕ) : Circuit (n+1) :=
  let w := extra B n C.length
  (C.flatMap (step B Y A (C.length*(r+3))) ++ w) ++ dagger w

theorem precision (T r : ℕ) :
    (T:ℝ) * (1 / (↑(T*(r+3) : ℕ)+1:ℝ)) ≤ 1 / ((r:ℝ)+3) := by sorry

theorem correct (hc : Closed G) (B : Data G) (Y : Access) (hy : Reliable G Y)
    (C : Circuit n) (A : Feed n) (ha : ∀ g ∈ C, ∀ p, Accurate g.U (A g p) p) (r : ℕ) :
    Witness G (B.b+2) 26 r C (compile B Y C A r) := by sorry

/-- The tables and every selection rule are fixed independently of T, r and
the target. All matrix tests in the algorithm are tests of integers. -/
theorem algorithm (hG : Good G) :
    ∃ B : Data G, ∀ Y : Access, Reliable G Y →
    ∀ (n : ℕ) (C : Circuit n) (A : Feed n), (∀ g ∈ C, ∀ p, Accurate g.U (A g p) p) →
    ∀ r : ℕ, Witness G (B.b+2) 26 r C (compile B Y C A r) ∧
      EffectiveLibraryOutput.Fixed (compile B Y C A r) := by sorry

end FourierSchur.SKAlgorithm

end
end

-- SK Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Per-occurrence access to target gates
Different occurrences of the same mathematical gate need not have identical
rounding rules. Retain the precise stream emitted at each position.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKInput
open Model Generation Library SKCompiler EffectiveLibrary EffectiveLibraryTime Computability
variable {G : Alphabet} {n : ℕ}

structure Slot (n : ℕ) where
  g : Gate n
  read : ℕ → Numerators g.active
  acc : ∀ p, Accurate g.U (read p) p

def Slot.tape (s : Slot n) (p : ℕ) := record s.g (s.read p)

theorem streams (C : Circuit n) (t : ℕ → List Tape) (h : ∀ p, List.Forall₂ (Describes p) C (t p)) :
    ∃ D : List (Slot n), D.map Slot.g = C ∧ ∀ p, D.map (fun s => s.tape p) = t p := by sorry

def description (L : List (Slot n)) (p : ℕ) :=
  unsigned n ++ L.flatMap (fun s => s.tape p)

theorem input {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    (C : ∀ i, Circuit (width i)) (hu : Generation.Uniform params width C) :
    ∃ L : ∀ i, List (Slot (width i)), (∀ i, (L i).map Slot.g = C i) ∧
      Writes (charge params C) (query params) (fun t => description (L t.1) t.2) := by sorry

def Supplied (G : Alphabet) (Y : Access) : Prop :=
  ∀ k, ∀ U ∈ G k, ∀ hk, SKAccess.Printed hk U (Y k U)

theorem supply (hG : Good G) : ∃ Y : Access, Reliable G Y ∧ Supplied G Y := by sorry

end FourierSchur.SKInput

end
end

-- TM Net
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Running local synthesis with a finite alphabet -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMNet
open Model Generation Library SKCompiler TMList TMLetter SKDictionary
variable {G : Alphabet} {n : ℕ}

abbrev W (G : Alphabet) (n : ℕ) := Rows (Letter G n)
abbrev Book (G : Alphabet) (n : ℕ) := Rows (W G n)

def out (w : W G n) : Circuit n := w.vals.map Letter.g
def view (t : Book G n) : Table n := t.vals.map out

theorem represent (c : Circuit n) (h : Allowed G c) : ∃ w : W G n, out w = c := by sorry

theorem book (D : Table n) (h : ∀ c ∈ D, Allowed G c) : ∃ T : Book G n, view T = D := by sorry

def cat (c d : W G n) : W G n := ⟨c.vals ++ d.vals⟩

def inv (h : Closed G) (c : W G n) : W G n :=
  ⟨c.vals.reverse.map (TMLetter.dagger h)⟩

def comm (h : Closed G) (c d : W G n) : W G n :=
  cat (cat (cat (inv h d) (inv h c)) d) c

def join (D E : Book G n) : Book G n :=
  ⟨D.vals.flatMap fun c => E.vals.map fun d => cat c d⟩

def pairs (h : Closed G) (D : Book G n) : Book G n :=
  ⟨D.vals.flatMap fun c => D.vals.map fun d => comm h c d⟩

def words (h : Closed G) (D : Book G n) : ℕ → Book G n
  | 0 => ⟨[⟨[]⟩]⟩
  | j+1 => join (pairs h D) (words h D j)

theorem out_cat (c d : W G n) : out (cat c d) = out c ++ out d := by sorry

theorem out_inv (h : Closed G) (c : W G n) : out (inv h c) = Model.dagger (out c) := by sorry

theorem out_comm (h : Closed G) (c d : W G n) :
    out (comm h c d) = SpecialLibrary.circuitComm (out c) (out d) := by sorry

theorem view_join (D E : Book G n) : view (join D E) = combine (view D) (view E) := by sorry

theorem view_pairs (h : Closed G) (D : Book G n) :
    view (pairs h D) = SKCandidates.pairs (view D) := by sorry

theorem view_words (h : Closed G) (D : Book G n) (j : ℕ) :
    view (words h D j) = SKCandidates.words (view D) j := by sorry

def check (M : SKSelect.Read n) (p t : ℕ) (A : Numerators n) (c : W G n) :=
  decide (SKReadout.Close (M (out c) p) A t)

def find (M : SKSelect.Read n) (p t : ℕ) (A : Numerators n) (D : Book G n) : W G n :=
  ((D.vals.filter (check M p t A))[0]?).getD ⟨[]⟩

theorem out_find (M : SKSelect.Read n) (p t : ℕ) (A : Numerators n) (D : Book G n) :
    out (find M p t A D) = SKSelect.search M p t A (view D) := by sorry

def squeeze (M : SKSelect.Read n) (k : ℕ) (D : Book G n) : Book G n :=
  ⟨(Finset.univ : Finset (SKSelect.Address n)).toList.map
    fun a => find M (k+32) 3 (SKSelect.encode (M [] (k+32)) a) D⟩

theorem view_squeeze (M : SKSelect.Read n) (k : ℕ) (D : Book G n) :
    view (squeeze M k D) = SKSelect.compress M k (view D) := by sorry

def improve (h : Closed G) (M : SKSelect.Read n) (k : ℕ) (D E F : Book G n) :=
  squeeze M k (words h (join D (join E F)) (2^n-1))

theorem view_improve (h : Closed G) (M : SKSelect.Read n) (k : ℕ) (D E F : Book G n) :
    view (improve h M k D E F) = SKRefine.make M k (view D) (view E) (view F) := by sorry

end FourierSchur.TMNet

end
end

-- TM Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary square roots and the parameter coding of Theorem 1.1 -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.TMPair
open Computability EffectiveLibraryBits EffectiveLibraryBinary TMRequest
open Polynomial

abbrev State := ℕ × ℕ × ℕ

def step (s : State) : State :=
  let w := s.2.1 / 2
  let y := s.2.2 + w
  (s.1,w,if y*y ≤ s.1 then y else s.2.2)

theorem fast_step : Fast step := by sorry

theorem bisection (n k a : ℕ) (hl : a ≤ Nat.sqrt n) (hh : Nat.sqrt n < a+2^k) :
    step^[k] (n,2^k,a) = (n,1,Nat.sqrt n) := by sorry

theorem prefix_size (n j : ℕ) : size (step^[j] (n,2^size n,0)) ≤ 5*size n + 4 := by sorry

theorem nat_sqrt : Fast Nat.sqrt := by sorry

theorem pair : Fast (fun s : ℕ × ℕ => Nat.pair s.1 s.2) := by sorry

theorem unpair : Fast Nat.unpair := by sorry

end FourierSchur.TMPair

end
end

-- TM List Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial-time enumeration and evaluation on a unary range -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMList
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryFrame EffectiveLibraryLoop EffectiveLibraryBits
open Polynomial

variable {ι : Type} {w k : ι → ℕ} {x aux : ι → Tape} {f : ι → ℕ → Tape}

theorem range_bound {m n : ℕ} (h : m ≤ n) :
    (store unary (List.range m)).length ≤ n * (2*n+1) := by sorry

theorem writes_range_unary (hk : Writes w x (fun i => unary (k i))) :
    Writes w x (fun i => store unary (List.range (k i))) := by sorry

theorem writes_range (hk : Writes w x (fun i => unary (k i))) :
    Writes w x (fun i => seq ((List.range (k i)).map unary)) := by sorry

theorem fast_range :
    Fast (fun l : List Bool => Rows.mk ((List.range l.length).map (fun j => List.replicate j false))) := by sorry

theorem writes_flat_tabulate (ha : Writes w x aux) (hk : Writes w x (fun i => unary (k i)))
    (hf : Writes (fun t : {p : ι × ℕ // p.2 < k p.1} => w t.val.1)
      (fun t => pack (aux t.val.1) (unary t.val.2)) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => (List.range (k i)).flatMap (f i)) := by sorry

theorem writes_tabulate (ha : Writes w x aux) (hk : Writes w x (fun i => unary (k i)))
    (hf : Writes (fun t : {p : ι × ℕ // p.2 < k p.1} => w t.val.1)
      (fun t => pack (aux t.val.1) (unary t.val.2)) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => seq ((List.range (k i)).map (f i))) := by sorry

end FourierSchur.TMList

end
end

-- TM Transpose Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Enumerating positions in polynomial time on a tagged list
Represent an index i by i false bits. The escaped representation of
0,1,…,m−1 then occupies exactly m² tape cells. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMTranspose
open Model.Generation EffectiveLibraryTime EffectiveLibraryBits TMList Polynomial

def tick (i : ℕ) := List.replicate i false

theorem tick_length (i : ℕ) : (tick i).length = i := by sorry

def positions (m : ℕ) : Rows (List Bool) := ⟨(List.range m).map tick⟩

def nextPos (r : Rows (List Bool)) : Rows (List Bool) := ⟨r.vals ++ [tick r.vals.length]⟩

theorem nextPos_fast : Fast nextPos := by sorry

theorem positions_succ (m : ℕ) : positions (m+1) = nextPos (positions m) := by sorry

theorem positions_iterate (m : ℕ) : nextPos^[m] (positions 0) = positions m := by sorry

theorem positions_size (m : ℕ) : size (positions m) = m*m := by sorry

theorem positions_fast : Fast (fun v : List Bool => positions v.length) := by sorry

end FourierSchur.TMTranspose

end
end

-- Twist Tree Comb
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Exposing adjacent siblings inside a prefix

A single rotation exposes the pair at the end of the relevant prefix.
The reversed dual word uses the inverse rotation. The suffix and the
opposite word only provide contexts, so they do not enlarge the support.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.TwistTree
open PrefixCoordinates HilbertConnection MixedConnection TwistSites Finset

theorem last_pair {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
    [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool)
    (xs : List S) (x y : S) (hv : (half b (xs ++ [x,y])).Valid) :
    ∃ s X, Move d I h (half b (xs ++ [x,y])) s X ∧
      Sibling (if b then y else x) (if b then x else y) s := by sorry

theorem Motion.prefix {k d n : ℕ} {X : O k d} {h : ℝ} {b : Bool}
    (hm : Motion Prod.fst univ h (PrefixWords.positions k b n) X) :
    X ∈ PrefixWords.algebra b n := by sorry

variable {k d : ℕ} {i j : Fin k}

theorem first_sites (k : ℕ) (b : Bool) (n : ℕ) :
    (half b ((word k b).take n)).support ⊆ PrefixWords.positions k b n := by sorry

theorem word_take (b : Bool) (hij : i.val+1 = j.val) :
    (word k b).take (j.val+1) = (word k b).take i.val ++ [(b,i),(b,j)] := by sorry

variable [Nonempty (Fin d)]

theorem half_sibling (h : ℝ) (b : Bool) (hij : i.val+1 = j.val) :
    ∃ (s : Site (Sites k)) (X : O k d),
      Move Prod.fst univ h (half b (word k b)) s X ∧
      Motion Prod.fst univ h (PrefixWords.positions k b (j.val+1)) X ∧
      Sibling (b,if b then j else i) (b,if b then i else j) s := by sorry

theorem comb_sibling (h : ℝ) (b : Bool) (hij : i.val+1 = j.val) :
    ∃ (s : Site (Sites k)) (X : O k d),
      Move Prod.fst univ h (comb k) s X ∧
      Motion Prod.fst univ h (PrefixWords.positions k b (j.val+1)) X ∧
      Sibling (b,if b then j else i) (b,if b then i else j) s := by sorry

end FourierSchur.TwistTree

end
end

-- Two Groups Ancestor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Moving a sibling projector through the site tree

At a strict ancestor the two sites lie in one child and the ordinary
exchange commutes with each total matrix unit. On a disjoint subtree
the deformed exchange itself commutes with each local matrix unit.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsAncestor
open Finset TwistTree TwistSites SiteConnection MixedConnection
open PrefixCoordinates TwoGroupsProjector

variable {k d : ℕ} {i j : Fin k} {b : Bool} {h : ℝ}
  {A B : Finset (Sites k)} {K : Finset (Fin d)} {W : O k d}

theorem ordinary (d : ℕ) (b : Bool) (hij : i.val+1 = j.val) :
    G 1 k d b i.val =
      omega (block Prod.fst {(b,i)}) (block Prod.fst {(b,j)}) univ := by sorry

theorem inner (hij : i.val+1 = j.val) (hi : (b,i) ∈ A) (hj : (b,j) ∈ A) (u v : Fin d) :
    Commute (G 1 k d b i.val) (block Prod.fst A u v) := by sorry

theorem letter_far (t : ℝ) (hij : i.val+1 = j.val) {r : Sites k}
    (hi : (b,i) ≠ r) (hj : (b,j) ≠ r) (u v : Fin d) :
    Commute (G t k d b i.val) (letter r u v) := by sorry

theorem outer (t : ℝ) (hij : i.val+1 = j.val)
    (hi : (b,i) ∉ A) (hj : (b,j) ∉ A) (u v : Fin d) :
    Commute (G t k d b i.val) (block Prod.fst A u v) := by sorry

theorem shift_commute {R : O k d} {t : ℝ} {u : ℕ}
    (hg : Commute (G t k d b u) R) : Commute (shift t k d b u) R := by sorry

theorem ancestor {t : TwistTree.Tree K} (hab : Disjoint A B)
    (hw : Product Prod.fst A B h t W) (hij : i.val+1 = j.val)
    (ha : ((b,i) ∈ A ↔ (b,j) ∈ A)) (hb : ((b,i) ∈ B ↔ (b,j) ∈ B)) :
    Commute (shift 1 k d b i.val) W := by sorry

theorem outside {t : TwistTree.Tree K} (hab : Disjoint A B)
    (hw : Product Prod.fst A B h t W) (q : ℝ) (hij : i.val+1 = j.val)
    (hi : (b,i) ∉ A ∪ B) (hj : (b,j) ∉ A ∪ B) :
    Commute (shift q k d b i.val) W := by sorry

variable [Nonempty (Fin d)]

theorem aside (t : TwistTree.Tree K) (h : ℝ) (q : ℝ) (hij : i.val+1 = j.val)
    {s : Site (Sites k)} (hs : s.Valid) (hi : (b,i) ∉ s.support) (hj : (b,j) ∉ s.support) :
    Commute (shift q k d b i.val) (eval Prod.fst h t s) := by sorry

end FourierSchur.TwoGroupsAncestor

end
end
