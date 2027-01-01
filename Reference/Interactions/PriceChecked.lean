import Reference.TensorPowers.ControlledTransform
import Reference.Interactions.LayoutReady
import Reference.CircuitPrimitives.DyadicFlag
import Reference.Uniformity.LetterEncoding
import Reference.Hecke.InitialState
import Reference.RowOperations.RowsRealize
import Reference.RowOperations.RowRecursionSplitLength
import Reference.SchurTransform.RefinementCircuit
import Reference.Hecke.SuccessiveMeasurements
import Reference.HarmonicAnalysis.PieriSpectrum
import Reference.RowOperations.RowCutBound
import Reference.CircuitPrimitives.CapacityInput
import Reference.Interactions.CommutatorIdentity
import Reference.Discretization.GridGroverInput
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Fourier.CosetCircuits
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Synthesis.UniformSynthesis
import Reference.QueryCircuits.QueryKeyCost
import Reference.Arithmetic.ConditionalProbabilities

-- Interaction Layer Price Checked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charged counterparts of Layer.Valid and its physical realization. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsLayer
open PrefixCoordinates QuerySegmentsFlow QuerySegmentsRotation QuerySegmentsRows
open QuerySegmentsBank QuerySegments QueryPulse QueryPhysical QueryFlow ElementaryFixed Model

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {J X : Type} {n k d w L p r a M D G R b f m : ℕ} {δ A C : ℝ}
  {lib : Library}

variable [Fintype J] [Nonempty J]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

def Checked (X : Type) (L p r : ℕ) (A C : ℝ) (y : Layer J k d w (bits L p r A C)) : Prop :=
  (∀ j, (y.z j).map Prod.fst =
    pattern L p y.s.q (y.s.g * meshSize L p 9 r (A+1) (5*C+1)) ∧
    (y.z j).length ≤ L^exponent p r A C ∧ ∀ u ∈ y.z j, |val u.2| ≤ 1) ∧
  ∀ {lib : Library} {a M D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
    accuracy a M d D δ ≤ tolerance L p r A C → Wired P X a M D b f y →
    ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → Admits y v →
      Paid lib (fun x => pack P (v x)) (fun x => pack P (step y v x))
        (tally L p r A C M b G 0 f)
            (L^exponent p r A C * (capBill M*G)) (peak M D G) (Real.exp (-A*L))

theorem stream {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q g : ℕ} {Y : Fin q → Duhamel.End E} (F : Duhamel.Flow Y)
    (e : E →ₗᵢ[ℂ] Full k d) (hL : 4 ≤ L) (T : J → O k d)
    (hc : ∀ j, Compiled e F L p 9 r g (A+1) (5*C+1) (T j)) :
    ∃ z : J → RegisterWord q (bits L p r A C),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p 9 r (A+1) (5*C+1)) ∧
      (z j).length ≤ L^exponent p r A C ∧ ∀ u ∈ z j, |val u.2| ≤ 1) ∧
      ∀ {lib : Library} {a M D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
        accuracy a M d D δ ≤ tolerance L p r A C → Fits F e P X a M d D b f z →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) →
          (∀ x j, ∃ u : E, e u = v x j) →
          Paid lib (fun x => pack P (v x)) (fun x => pack P (fun j => T j (v x j)))
            (tally L p r A C M b G 0 f)
            (L^exponent p r A C * (capBill M*G)) (peak M D G) (Real.exp (-A*L)) := by sorry

theorem sector_stream {T₀ : Submodule ℂ (WordCasimir.V (2*k) d)}
    {q g : ℕ} {Y : Fin q → Duhamel.End (Sector T₀)} (F : Duhamel.Flow Y)
    (e : Sector T₀ →ₗᵢ[ℂ] Full k d) (hL : 4 ≤ L) (T : J → O k d)
    (hc : ∀ j, Compiled (E := Sector T₀) (U := Full k d) (G := Y) e F L p 9 r g (A+1) (5*C+1) (T j)) :
    ∃ z : J → RegisterWord q (bits L p r A C),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p 9 r (A+1) (5*C+1)) ∧
      (z j).length ≤ L^exponent p r A C ∧ ∀ u ∈ z j, |val u.2| ≤ 1) ∧
      ∀ {lib : Library} {a M D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
        accuracy a M d D δ ≤ tolerance L p r A C → Fits (E := Sector T₀) (U := Full k d) (Y := Y) F e P X a M d D b f z →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) →
          (∀ x j, ∃ u : Sector T₀, e u = v x j) →
          Paid lib (fun x => pack P (v x)) (fun x => pack P (fun j => T j (v x j)))
            (tally L p r A C M b G 0 f)
            (L^exponent p r A C * (capBill M*G)) (peak M D G) (Real.exp (-A*L)) := by sorry

theorem realize (hL : 4 ≤ L) (s : Stage k d) (T : J → O k d)
    (hh : ∀ j, Works w L p r (A+1) C s (T j)) :
    ∃ y : Layer J k d w (bits L p r A C), y.s = s ∧ y.T = T ∧ Checked P X L p r A C y := by sorry

omit [Nonempty J] in
theorem Checked.valid {y : Layer J k d w (bits L p r A C)}
    (h : Checked P X L p r A C y) : Valid P X L p r A C y := by sorry

end FourierSchur.InteractionLayerPrice.Pulses

end
end

-- Interaction Layer Wire Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identification of a routed full-alphabet coupling with the physical
word interaction, with the correct signed time for each pair of arms. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerWire
open Finset QueryPrecision MixedConnection
open Collective (swapSum contractSum dual)
open QueryCapacityPack (Sector)
variable {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ} (e : Fin n ≃ S)
    {o : S → Bool} {A B : Finset S} {a b : Bool}

def readIso (e : Fin n ≃ S) (d : ℕ) :
    Sector S d →ₗᵢ[ℂ] EuclideanSpace ℂ (Tableaux.Word n d) where
  toFun v := WithLp.toLp 2 (fun z => v (z ∘ e.symm))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    let eq : Tableaux.Word n d ≃ (S → Fin d) :=
      ⟨fun z => z ∘ e.symm,fun w => w ∘ e,fun z => by funext i; simp,fun w => by funext i; simp⟩
    exact Fintype.sum_equiv eq _ _ (fun _ => rfl)

theorem read_apply (v : Sector S d) (w : Tableaux.Word n d) :
    readIso e d v w = v (w ∘ e.symm) := by sorry

theorem read_letter (s : S) (i j : Fin d) (v : Sector S d) :
    readIso e d (letter s i j v) = letter (e.symm s) i j (readIso e d v) := by sorry

theorem read_pos (ha : ∀ i ∈ A, o i = false) (i j : Fin d) (v : Sector S d) :
    readIso e d (block o A i j v) = direct (A.map e.symm.toEmbedding) i j (readIso e d v) := by sorry

theorem read_neg (ha : ∀ i ∈ A, o i = true) (i j : Fin d) (v : Sector S d) :
    readIso e d (block o A i j v) = -direct (A.map e.symm.toEmbedding) j i (readIso e d v) := by sorry

theorem read_coupling (ha : ∀ i ∈ A, o i = a) (hb : ∀ i ∈ B, o i = b)
    (v : Sector S d) :
    readIso e d (coupling o A B univ v) =
      (if a ^^ b then (-1:ℂ) else 1) •
        interaction d (A.map e.symm.toEmbedding) (B.map e.symm.toEmbedding)
          (a ^^ b) (readIso e d v) := by sorry

theorem read_evolution (ha : ∀ i ∈ A, o i = a) (hb : ∀ i ∈ B, o i = b)
    (D t : ℝ) (v : Sector S d) :
    readIso e d (evolution (coupling o A B univ) D t v) =
      evolution (interaction d (A.map e.symm.toEmbedding) (B.map e.symm.toEmbedding) (a ^^ b))
        D (if a ^^ b then -t else t) (readIso e d v) := by sorry

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Wire Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The simultaneous middle conjugation. Disjoint rectangles decouple
even for rows whose projections onto the sites are identical. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerWire
open Finset TwistSites MixedConnection QuerySegmentsTemplate
open QuerySegmentsWire (weighted rotated)
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts Strip)
open QueryCutLevel (Level)
variable {k d n : ℕ} (xs : List (Strip k d))

def number (i : Fin xs.length) := numberOp Prod.fst (rhs xs i) (child xs i)
def plain (i : Fin xs.length) := coupling Prod.fst (lhs xs i) (rhs xs i) (interval xs i)
def field := ∑ i, number xs i
def hamiltonian := ∑ i, plain xs i

variable {xs}

theorem diagonal_commute (i j : Fin xs.length) : Commute (number xs i) (number xs j) := by sorry

theorem away (hx : Cuts xs) (hl : Level n xs) {i j : Fin xs.length} (hij : i ≠ j) :
    Commute (number xs i) (plain xs j) := by sorry

theorem joint (hx : Cuts xs) (θ : ℝ) :
    turn (field xs) θ (hamiltonian xs) =
      ∑ i, weighted Prod.fst (lhs xs i) (rhs xs i) (interval xs i) (child xs i) θ := by sorry

def charge (xs : List (Strip k d)) (x : Sites k → Fin d) : ℤ :=
  ∑ i, total Prod.fst (rhs xs i) (child xs i) x

theorem field_apply (v : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    field xs v x = (charge xs x : ℂ) * v x := by sorry

def polarity (s : Sites k) : ℤ := if s.1 then -1 else 1

theorem charge_spec (hx : Cuts xs) (hl : Level n xs) (x : Sites k → Fin d) :
    charge xs x = ∑ s, if flag xs n s (x s) then polarity s else 0 := by sorry

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Wire Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clean phase circuit. All letter tests are on the actual input
word and are uncomputed before moving to the next site. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerWire
open Model NandCompiler RoutingCircuit BitCircuit
open PrefixCoordinates (Sites)
open QueryCapacityPack (label)
open Transport (cis)
variable {k d n s t : ℕ} {X A J : Type}

theorem phase_bit [Encoding A] (a₀ : X → A) (b : X → Bool) (h : From a₀ b s)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1) :
    Reach (fun i => ket (code (a₀ i)))
      (fun i => (if b i then ξ else 1) • ket (code (a₀ i))) (384*s+3) := by sorry

theorem amplitude {v w : X → Space n} (h : Reach v w s) (a : X → ℂ) :
    Reach (fun x => a x • v x) (fun x => a x • w x) s := by sorry

theorem product {v : X → Space n} {I : Type} (a : I → X → ℂ)
    (h : ∀ i, Reach v (fun x => a i x • v x) s) (u : Finset I) :
    Reach v (fun x => (∏ i ∈ u, a i x) • v x) (u.card * s) := by sorry

def site (xs : QueryKey.Layer (Sites k) d) (n : ℕ) (θ : ℝ) (s : Sites k)
    (x : Sites k → Fin d) : ℂ :=
  if flag xs n s (x s) then cis (if s.1 then -θ else θ) else 1

def phaseFee (k d : ℕ) := 2*k*(384*phaseRate d+3)

theorem phase_basis (e : Fin (2*k) ≃ Sites k) (τ : J → Bits t)
    (xs : QueryKey.Layer (Sites k) d) (hn : n ≤ Nat.clog 2 d) (θ : ℝ) :
    Reach (fun i : J × (Sites k → Fin d) => ket (label e τ i))
      (fun i => (∏ s, site xs n θ s i.2) • ket (label e τ i)) (phaseFee k d) := by sorry

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Wire Exp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Evaluating a diagonal exponential and conjugating a pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.InteractionLayerWire
open NormedSpace (exp exp_series_hasSum_exp')
open TwistSites ModeDecomposition

theorem coordinate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E) (π : E →L[ℂ] ℂ) (z : ℂ)
    (h : ∀ u, π (B u) = z * π u) (v : E) :
    π (exp B v) = Complex.exp z * π v := by sorry

theorem conjugated {R : Type} [CStarAlgebra R] (N H : R) (θ a : ℝ) :
    rotation (turn N θ H) a =
      rotation N θ * rotation H a * rotation N (-θ) := by sorry

end FourierSchur.InteractionLayerWire

end
end

-- Tensor Final
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Four unrestricted Fourier calls for variable tensor powers -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace FourierSchur.TensorFinal
open Model BitCircuit GateBounds
open TensorCall (Input exactInput exactOutput)
open ShearEndEncoder (threshold)
open scoped Classical ShearGatesPhysical

theorem charge {l a : ℕ} (ha : 2 ≤ a) (hl : l ≤ a^2)
    (s p κ : ℕ) (K τ g δ : ℝ) :
    4*g + TensorCall.overhead s l a δ +
      (2*(TensorBill.pass l a δ:ℝ)+ShearEndBudget.bound K τ a p κ) ≤
    4*g + TensorBudget.total s l a p κ K τ δ := by sorry

theorem lemma_3_3 {τ : ℝ} (hτ : Rank.omega < τ) {A c : ℝ} (hA : 0 < A) (_hc : 0 < c) :
    ∃ B : ℝ, ∃ C : ℕ, 0 < B ∧
    ∀ (l a p d : ℕ) (L g : ℝ) (ha : 2 ≤ a), 1 ≤ l → l ≤ a^2 → 1 ≤ L →
      (a:ℝ) ≤ Real.exp (c*L) → 1 ≤ p → (p:ℝ) ≤ L^c → d ≤ p →
      (full Main.data l).has g (Real.exp (-(A+12)*L)) →
      RoutedBoth (fun x : Input l a p d => exactInput ha x) (fun x => exactOutput ha x)
        (4*g+B*(a:ℝ)^τ*L^C) (Real.exp (-A*L)) := by sorry

end FourierSchur.TensorFinal

end
end

-- Interaction Layer Ledger Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Carry the physical transcript through the extra equality test in
the direct sum over lengths. A guarded call must exhibit an original
device, its exact controlled action and its ordinary length bound.
It keeps the dimension of that device. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open Model Control QueryPhysical
variable {lib : Library} {n R g : ℕ} {c : Circuit n} {l : List ℕ}

def Controls (c : Circuit n) (d : Circuit (n+1)) : Prop :=
  ∀ (ψ : Space (n+1)) (v : Bits 1),
    Model.split (flat n 1) (run d ψ) v =
      if v 0 = true then run c (Model.split (flat n 1) ψ v) else Model.split (flat n 1) ψ v

inductive Guard (lib : Library) : ∀ n : ℕ, ℕ → Circuit n → Prop
  | seed {n b : ℕ} {c : Circuit n} (h : Extended lib n b c) : Guard lib n b c
  | active {n b : ℕ} {c : Circuit n} {d : Circuit (n+1)} (h : Extended lib n b c)
      (hd : d.length ≤ 22*c.length) (he : Controls c d) : Guard lib (n+1) b d

theorem guard_priced (hp : Priced lib R) : Priced (Guard lib) (22*R) := by sorry

theorem controls_append {c d : Circuit n} {a b : Circuit (n+1)}
    (ha : Controls c a) (hb : Controls d b) : Controls (c++d) (a++b) := by sorry

theorem control (hc : Billed (Extended lib) c g l) :
    ∃ d : Circuit (n+1), ∃ f ≤ 22*g, Billed (Extended (Guard lib)) d f l ∧ Controls c d := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Share Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Shared pre- and post-routing. Only the vacuum is bypassed. A routing
valid for all positive sectors is controlled once and its marker erased. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control ShuffleLift
open GridFlagAux (turn)
open NandCompiler (zeros ket)
open SchurControl (store)
open SmallCycleControl (off registers bits tagged)
open SmallCapacity (flag fee mark)

variable {n m N M g : ℕ} {X : Type}

theorem bypass (c : Circuit N) (M : ℕ) :
    ∃ d : Circuit (registers M+N), d.length ≤ 22*c.length ∧
    ∀ (k : Fin (M+1)) (x : Space N),
      run d (tagged (flag 0 k) x) = tagged (flag 0 k) (if k = 0 then x else run c x) := by sorry

theorem pad_vacuum (h : n ≤ N) (a : ℂ) :
    ReachPad h (a • ket (zeros n)) = a • ket (zeros N) := by sorry

def gateCost (M g : ℕ) := fee M + 22*g + fee M

theorem route {x : X → Fin (M+1) → Space n} {y : X → Fin (M+1) → Space m} (a : X → ℂ)
    (hx : ∀ i, x i 0 = a i • ket (zeros n)) (hy : ∀ i, y i 0 = a i • ket (zeros m))
    (h : Reach (restrict x) (restrict y) g) :
    Reach (fun i => store off (x i)) (fun i => store off (y i)) (gateCost M g) := by sorry

def collect (a : X → ℂ) (u : X × Positive M → Space n) (i : X) :=
  store off (fun k => insert a u (i,k))

theorem inserted (a : X → ℂ) (u : X × Positive M → Space n) :
    restrict (fun i k => insert a u (i,k)) = u := by sorry

theorem collect_reach (a : X → ℂ) {u : X × Positive M → Space n} {v : X × Positive M → Space m}
    (h : Reach u v g) : Reach (collect a u) (collect a v) (gateCost M g) := by sorry

theorem collect_schedule {p D : ℕ} {l : List (ℕ × ℕ)} (a : X → ℂ)
    {u v : X × Positive M → Space n} (hj : ∀ q ∈ l, 0 < q.2)
    (h : QueryPhysical.Schedule p D l u v) :
    QueryPhysical.Schedule p D l (collect a u) (collect a v) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Small Capacity Approx
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Length-only accounting for synthesis steps whose scratch registers
can have different widths, with all scratch returned in the error test. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler SmallCycleControl SchurControl
variable {X Y : Type} {m n k p q : ℕ} {g f δ ε : ℝ}

def Approx (x y : X → Space n) (g δ : ℝ) : Prop :=
  ∃ a, ∃ c : Circuit (n+a), (c.length:ℝ) ≤ g ∧
    ∀ i, ‖run c (clean n a (x i))-clean n a (y i)‖ ≤ δ

namespace Approx
variable {x y z : X → Space n}

theorem refl (x : X → Space n) : Approx x x 0 0 := by sorry

theorem trans (u : Approx x y g δ) (v : Approx y z f ε) :
    Approx x z (g+f) (δ+ε) := by sorry

theorem surround {u v : X → Space m} (a : Reach x u p) (b : Reach v y q)
    (h : Approx u v g δ) : Approx x y (p+g+q) δ := by sorry

theorem select (i : Digit k) (u v : X → Digit k → Space n)
    (same : ∀ b j, j ≠ i → u b j = v b j)
    (h : Approx (fun b => u b i) (fun b => v b i) g δ) :
    Approx (fun b => store off (u b)) (fun b => store off (v b))
      (fee k + 22*g + fee k) δ := by sorry

end Approx

end FourierSchur.SmallCapacity

end
end

-- Small Convert Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extract the largest coset digit and erase the old image list
reversibly. The leading register includes the clean recursion flag. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit RoutingCircuit LabelConversion Tableaux
open Model NandCompiler SmallCycleControl GridFlagAux
variable {n : ℕ}

def images (g : Perm n) : Fin n → Fin n := fun i => g i

def split (g : Perm (n+1)) : (Fin (n+1) × Bool) × (Fin n → Fin n) :=
  let p := Errors.removeDigit n g
  ((p.1,false),images p.2)

theorem forward (hn : 0 < n) :
    From images (@split n) (2+n*item n) := by sorry

theorem backward (n : ℕ) :
    From (@split n) images ((n+1)*item n) := by sorry

def rowCost (n : ℕ) := 100000*(n+1)*(digits n+1)^3

theorem row_bound (n : ℕ) : 192*(2+n*item n+(n+1)*item n)+3*(
    width (Fin (n+1) → Fin (n+1)) + width ((Fin (n+1) × Bool) × (Fin n → Fin n))) ≤
    rowCost n := by sorry

theorem split_row (hn : 0 < n) :
    Reach (fun g : Perm (n+1) => ket (code (images g)))
      (fun g => ket (code (split g))) (rowCost n) := by sorry

end FourierSchur.SmallConvert

end
end

-- Small Growth Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Clean growth is a bijection on the active branch labels, even though
it need not be one on the padded register. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.SmallGrowth
open SmallFourier SmallCornersBits BitCircuit SmallBatch
open SmallValid (Label Path label)
open scoped Classical
variable {k : ℕ}

abbrev Input (k : ℕ) := Label k × Slot k
abbrev Middle (k : ℕ) := Label k × CellPos k
def pre (p : Step k) : Input k := (label p.1,up p.1.1 p.2)
def post (p : Step k) := label (pair p)

def table (hk : 0 < k) (x : Label k) : Data k := SmallRows.diagram hk x.1
def growBoth (hk : 0 < k) (x : Input k) : Label (k+1) :=
  attach x.1 (fetch (table hk x.1,x.2))
def recover (hk : 0 < k) (y : Label (k+1)) : Input k :=
  (both hk y,locate (table hk (both hk y),last y))

theorem forward (hk : 0 < k) (p : Step k) : growBoth hk (pre p) = post p := by sorry

theorem inverse (hk : 0 < k) (p : Step k) : recover hk (post p) = pre p := by sorry

def tableSpace (k : ℕ) := width (Path k) + SmallRows.diagramRoom k
def tableCost (k : ℕ) := 2*width (Path k) + SmallRows.diagramPrice k

theorem table_circuit (hk : 0 < k) :
    Realizes (table hk) (tableSpace k) (tableCost k) := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Cost Score
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A polynomial in precision that bounds the cost of one fixed-point
factor, uniformly in the diagram and the slot. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace FourierSchur.SmallCost
open ElementarySize
open SmallProbability (minusPrice width contentPrice deltaPrice divPrice termPrice multPrice scorePrice)
open SmallPrepare (precision)
open ElementaryRatio (divCharge)
open SmallCornersBits (cap)
variable {k L : ℕ}

theorem division_mono {w v p q : ℕ} (h : w ≤ v) (g : p ≤ q) :
    divCharge w p ≤ divCharge v q := by sorry

theorem prec_poly : IsPolynomial precision := by sorry

def content (b : ℕ) := b*2+b*2+minusPrice b
def delta (b : ℕ) := content b + content b + minusPrice b
def term (L : ℕ) :=
  let b := L+3
  let p := precision L
  delta b + delta b + divCharge b p + (p+1)*2 + 2 + (p+1)*3
def score (L : ℕ) := 2+(term L + multPrice (precision L))+2+(precision L+1)*3

theorem minus_poly {b : ℕ → ℕ} (h : IsPolynomial b) :
    IsPolynomial (fun i => minusPrice (b i)) := by sorry

theorem term_poly : IsPolynomial term := by sorry

theorem score_poly : IsPolynomial score := by sorry

theorem term_le (h : LabelConversion.digits k ≤ L) :
    termPrice k (precision L) ≤ term L := by sorry

theorem cap_pos (k : ℕ) : 1 ≤ cap k := by sorry

theorem score_le (h : LabelConversion.digits k ≤ L) :
    scorePrice k (precision L) ≤ cap k * score L := by sorry

end FourierSchur.SmallCost

end
end

-- Small Erase TM Fourier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7 and A.8. Definition 2.1 for the binary Fourier and digit circuits

Two input encodings are used. In the digit routine the binary input k
already has the desired number of bits. For the stand-alone binary QFT
the width itself is in binary. Its unary expansion is paid for by the
actual number of Hadamard gates. In both cases the inverse printer
operates on the very same gate list as the forward printer.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallEraseTM
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT
open TMPlaceCore (cat fast_unsigned)
open SmallCycleControl (bits registers)
open Polynomial (X eval_X)

variable {α : Type} [Data α] {n d p j i : α → ℕ}

theorem fast_recordOne {A : α → Numerators 1} (hi : Fast i) (hA : Fast A) :
    Fast (fun x => recordOne (i x) (A x)) := by sorry

theorem fast_recordTwo {A : α → Numerators 2} (hi : Fast i) (hj : Fast j) (hA : Fast A) :
    Fast (fun x => recordTwo (i x) (j x) (A x)) := by sorry

theorem fast_destination (hn : Small n) (hd : Small d) (hi : Small i) :
    Fast (fun x => destination (n x) (d x) (i x)) := by sorry

theorem fast_phaseTape (T : FourierTables) (hn : Small n) (hp : Small p) (hj : Small j)
    (hi : Small i) :
    Fast (fun x => phaseTape T (n x) (p x) (j x) (i x)) := by sorry

theorem fast_range (hn : Small n) (f : α → ℕ → Tape)
    (hf : Fast (fun z : α × Ix => f z.1 z.2.val)) :
    Fast (fun x => (List.range (n x)).flatMap (f x)) := by sorry

theorem fast_rowTape (T : FourierTables) (hn : Small n) (hp : Small p) (hj : Small j) :
    Fast (fun x => rowTape T (n x) (p x) (j x)) := by sorry

theorem fast_transformTape (T : FourierTables) (hn : Small n) (hp : Small p) :
    Fast (fun x => transformTape T (n x) (p x)) := by sorry

theorem uniform_transform (w : ℕ → ℕ)
    (h : Writes (charge parameters (fun k => transform (w k))) (query parameters)
      (fun t => code (Ix.mk (w t.1),Ix.mk t.2))) :
    Generation.Uniform parameters w (fun k => transform (w k)) := by sorry

theorem count_hadamards {m r : ℕ} (w v : Fin r ↪ Fin m) :
    r ≤ (compile w v).length := by sorry

theorem uniform_binary : Generation.Uniform parameters (fun m => m) transform := by sorry

theorem uniform_binary_inverse : Generation.Uniform parameters (fun m => m)
    (fun m => dagger (transform m)) := by sorry

theorem uniform_digit_fourier : Generation.Uniform parameters bits
    (fun k => transform (bits k)) := by sorry

theorem uniform_digit : Generation.Uniform parameters registers
    (fun k => SmallErase.digit (bits k)) := by sorry

theorem uniform_digit_inverse : Generation.Uniform parameters registers
    (fun k => dagger (SmallErase.digit (bits k))) := by sorry

end FourierSchur.SmallEraseTM

end
end

-- Interaction Layer Route Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One simultaneous query on arbitrary finite linear combinations.
Terms with equal controls are accumulated before applying the two width
promises. An independent coefficient is allowed for each spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model QueryPhysical QueryPrecision ElementaryFixed InteractionLayerLayout
variable {k j K p D : ℕ} {I : Type} [Fintype I]

theorem fits_sum (s : Finset (Fin k)) (a : I → ℂ)
    (v : I → EuclideanSpace ℂ (Tableaux.Word k j)) (hv : ∀ i, fits D s (v i)) :
    fits D s (∑ i, a i • v i) := by sorry

theorem fits_zero (s : Finset (Fin k)) : fits D s (0 : EuclideanSpace ℂ (Tableaux.Word k j)) := by sorry

structure Packet (K j : ℕ) where
  neg : Bool
  lo : Bits K
  hi : Bits K
  v : Words K j

namespace Packet
def ctrl (p : ℕ) (s : Bool → ℝ) (u : Packet K j) : Controls p K :=
  (quant p (s u.neg),u.neg,u.lo,u.hi)

def good (D : ℕ) (u : Packet K j) :=
  fits D (left (ctrl 0 (fun _ => 0) u)) u.v ∧ fits D (right (ctrl 0 (fun _ => 0) u)) u.v

def before (p : ℕ) (s : Bool → ℝ) (u : Packet K j) := state (sectionAt (ctrl p s u) u.v)

def after (p D : ℕ) (s : Bool → ℝ) (u : Packet K j) :=
  state (sectionAt (ctrl p s u) (act D (ctrl p s u) (s u.neg) u.v))

theorem terms (s : Bool → ℝ) (u : Packet K j) :
    pulse D (fun c : Controls p K => s c.2.1) (sectionAt (ctrl p s u) u.v) =
      sectionAt (ctrl p s u) (act D (ctrl p s u) (s u.neg) u.v) := by sorry

theorem state_sum (a : I → ℂ) (v : I → Sections p K j) :
    state (∑ i, a i • v i) = ∑ i, a i • state (v i) := by sorry

theorem apply_sum (s : Bool → ℝ) (u : I → Packet K j) (a : I → ℂ) :
    pulse D (fun c : Controls p K => s c.2.1) (∑ i, a i • sectionAt (ctrl p s (u i)) (u i).v) =
      ∑ i, a i • sectionAt (ctrl p s (u i))
        (act D (ctrl p s (u i)) (s (u i).neg) (u i).v) := by sorry

theorem ideal (p : ℕ) (s : Bool → ℝ) (hs : ∀ b, |s b| ≤ 1)
    (u : I → Packet K j) (hu : ∀ i, (u i).good D) (a : I → ℂ) :
    idealStep p K j D (∑ i, a i • before p s (u i)) (∑ i, a i • after p D s (u i)) := by sorry

end Packet
end FourierSchur.InteractionLayerRoute

end
end

-- Append Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.5. Shared labels and wire encodings for the Hecke calls -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.AppendPort
open Model NandCompiler RectShift RectRegisters
open CutWidthProjection
open AppendInsert (Source Bus lowerReg key restrict)
variable {M N v w r d h : ℕ}

/-- Resize only the capacity field. Both tableaux retain their positions. -/
def resize (q : Inputs M d v) (hN : q.1.val ≤ N) : RectEncoder.Label N d v :=
  ⟨⟨⟨q.1.val,by omega⟩,q.2.val.1.val,q.2.val.2⟩,q.2.val.1.property,q.2.property⟩

def label (q : Inputs M d v) : RectEncoder.Label M d v :=
  resize q (Nat.le_of_lt_succ q.1.isLt)

def lower (r d h : ℕ) (q : Source M r d h w) : Bits (BitCircuit.width (Bus M)) :=
  BitCircuit.code (lowerReg (key (r+d) q))

def column (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d v) : Space (A M d + A M d) :=
  ∑ x, ∑ y, HeckeFactor.encode q.1.val d t (x,y) q.2.val •
    ket (join (RectOne.variableWord hd q.1 x) (RectOne.variableWord hd q.1 y))

theorem column_one (hd : 1 ≤ d) :
    column (M:=M) (v:=v) hd 1 = fun q => RectEncoder.output hd (label q) := by sorry

def Change (M d v : ℕ) (hd : 1 ≤ d) (t g δ : ℝ) : Prop :=
  Move (fun q : Inputs M d v => RectEncoder.output hd (label q)) (column hd t) g δ

def weaken (r d h : ℕ) (x : Inputs M (r+d) w) : Source M r d h w :=
  ⟨x.1,InitHalving.jump (by omega) x.2.val,x.2.property⟩

def Extension (M r d h w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+h)) (g δ : ℝ) : Prop :=
  Move (fun q : Source M r d h w =>
    front (lower r d h q) (RectEncoder.output hu (label (restrict r d h q))))
    (fun q => RectEncoder.output hs (label q)) g δ

end FourierSchur.AppendPort

end
end

-- Discrete Gaussian Error Small
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At c = 2 and c = 3 all registers may be left untouched. For c = 3
the nonnegative real overlap is needed since 5h is less than 2. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open MeasureTheory Grid GridGaussian Model ExactThree
open scoped Real

theorem cell_nonnegative (n : ℕ) (i : Bits n) : 0 ≤ (signedState n i).re := by sorry

theorem empty_error (c a : ℕ) (hc : 2 ≤ c) (h : c ≤ 3) :
    ‖run [] (ket (zeroBits (2*c+a))) - clean (2*c) a (signedState (2*c))‖ ≤
      5 * spacing (2^(2*c)) := by sorry

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Error Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A cell window computed entirely with natural numbers. Its bounds do not
require comparing the fractional part of a quantity involving π to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian GridWindow
open scoped Real

def radius (c : ℕ) := Nat.sqrt (2^(2*c) * budget (c+4) 0)

theorem radius_nat (c : ℕ) (hc : 2 ≤ c) :
    2 * (2^(2*c) * budget (c+4) 0) ≤ 3 * radius c ^ 2 ∧
    radius c ^ 2 ≤ 2^(2*c) * budget (c+4) 0 := by sorry

theorem radius_bounds (c : ℕ) (hc : 2 ≤ c) :
    4 * (budget (c+4) 0:ℝ) ≤ ((radius c : ℝ) * spacing (2^(2*c)))^2 ∧
    ((radius c : ℝ) * spacing (2^(2*c)))^2 ≤ 8 * (budget (c+4) 0:ℝ) := by sorry

def Within (c : ℕ) (t : ℤ) : Prop := -(radius c : ℤ) ≤ t ∧ t < (radius c : ℤ)

instance withinDecidable (c : ℕ) (t : ℤ) : Decidable (Within c t) :=
  inferInstanceAs (Decidable (-(radius c : ℤ) ≤ t ∧ t < (radius c : ℤ)))

theorem inside {c : ℕ} (hc : 2 ≤ c) {t : ℤ} {x : ℝ}
    (hx : x ∈ cell (spacing (2^(2*c))) t) (hi : Within c t) :
    x^2 ≤ 8 * (budget (c+4) 0:ℝ) := by sorry

theorem outside {c : ℕ} (hc : 2 ≤ c) {t : ℤ} {x : ℝ}
    (hx : x ∈ cell (spacing (2^(2*c))) t) (hi : ¬ Within c t) :
    4 * (budget (c+4) 0:ℝ) ≤ x^2 := by sorry

end FourierSchur.DiscreteGaussianError

end
end

-- Row Recursion Price Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Common external scale and signed deformation for all four calls of
Algorithm 5.2. The same scale is used for the small boundary and the
large alphabet. The two inverse calls still have nonpositive h. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowRecursionPrice
variable {L M u s w : ℕ} {C : ℝ}

def deformation (L u : ℕ) : ℝ := -((L:ℝ)^2 / delta L u)

theorem parameter_eq (L u : ℕ) :
    Real.exp (-Real.pi * deformation L u) = AppendInsert.parameter L (delta L u) := by sorry

theorem time_ok (h : Input L M u s w) :
    -1 ≤ deformation L u ∧ deformation L u ≤ 0 ∧
    ((s+w:ℕ):ℝ) * |deformation L u| ≤ (L:ℝ)^10 := by sorry

theorem scale_ok (h : Input L M u s w) (ha : ((s*w:ℕ):ℝ) ≤ Real.exp (C*L)) :
    M ≤ (s+w)^2 ∧ (M:ℝ) ≤ Real.exp (C*L) ∧
    ((s+w:ℕ):ℝ) ≤ Real.exp ((C+1)*L) := by sorry

/-- A single enlarged integer time parameter N works at every call site
and every k through the local capacity. This matches the input inequalities
of QueryNarrow.promises, with query exponent 10. -/
theorem admissible (h : Input L M u s w) (ha : ((s*w:ℕ):ℝ) ≤ Real.exp (C*L))
    {N : ℕ} (hl : L ≤ N) (hn : (C+1)*L ≤ N)
    (c : Change) (hc : c ∈ changes L M u s w) :
    0 < c.cap ∧ (c.cap:ℝ) ≤ Real.exp N ∧ c.cap ≤ (s+w)^2 ∧
    0 < c.limit ∧ c.limit ≤ s+w ∧ 0 < c.alphabet ∧ c.alphabet ≤ s+w ∧
    ((s+w:ℕ):ℝ) ≤ Real.exp N ∧ -1 ≤ deformation L u ∧ deformation L u ≤ 0 ∧
    ((s+w:ℕ):ℝ) * |deformation L u| ≤ (N:ℝ)^10 := by sorry

end FourierSchur.RowRecursionPrice

end
end

-- Row Recursion Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 4. Carry the length estimate through the actual
residual encoder, with both masks, the sparse lower data and all input
lengths retained. The width projection is used only in the analysis. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open AppendInsert Matrix
open CutLaw (act act_apply)
open RowCut (Words)
open CutWidth (cutoff)
variable {M r d h w v Δ : ℕ} {t A C L : ℝ}

abbrev Upper (M r d : ℕ) := Σ _ : Key M, Slots M r d

def len (i : Upper M r d) : ℕ := i.2.2.1.1.val

theorem preserves_len {y : Upper M r d} {i : Stage M r d}
    (hn : upperEncoder M r d t y i ≠ 0) :
    len y = i.2.2.1.1.val := by sorry

theorem good_pass (ψ : Words (Source M r d h w)) (y : Upper M r d)
    (hne : act (upperEncoder M r d t) (preGood M w r d h v t ψ) y ≠ 0) :
    len y ≤ d*v := by sorry

def spill (M r d h w v : ℕ) (t : ℝ) :=
  act (AppendInsert.project (fun i => d*v < len i) (upperWords M w r d h t))

theorem spill_le (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖spill M r d h w v t ψ‖ ≤
      ‖act (upperWords M w r d h t) ψ -
        act (upperEncoder M r d t) (preGood M w r d h v t ψ)‖ := by sorry

/-- Uniform bound on the norm, not just the probability, of the bypassed branch. -/
theorem spill_bound (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r + 2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    ‖spill M r (2*Δ) h w (cutoff M (r+2*Δ) w) (parameter L Δ) ψ‖ ≤
      Real.exp (-A*L) * ‖ψ‖ := by sorry

end FourierSchur.RowRecursion

end
end

-- Half Frames
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Returning the occupied words to the two tagged word registers -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.HalfFrames
open Model BitCircuit RoutingCircuit NandCompiler
open HalfRoute (Ix)
open GateBounds (bits)

variable {M d b : ℕ}

def plain (z : Ix M d) : InitPacking.Out M d := ⟨z.1,Sum.inl z.2⟩

def compact (hd : 2 ≤ d) (z : Ix M d) := InitFlatten.frame hd (plain z)

theorem forward (M : ℕ) (hd : 2 ≤ d) :
    From (@compact M d hd) (HalfRoute.data hd) 0 := by sorry

theorem backward (M : ℕ) (hd : 2 ≤ d) :
    From (@HalfRoute.data M d hd) (compact hd) 2 := by sorry

def fee (M d : ℕ) := 192*(0+2) +
  3*(width (InitFlatten.Output M d) + width (HalfRoute.Layout M d))

theorem route (M : ℕ) (hd : 2 ≤ d) :
    Reach (fun z => ket (InitFlatten.encoding M d hd (plain z)))
      (fun z => ket (HalfRoute.enc M d hd z)) (fee M d) := by sorry

theorem charge (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    fee M d ≤ 100000*M*(b+1) := by sorry

theorem clear (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    Reach (fun z => ket (InitMasks.enc M d hd (plain z)))
      (fun z => ket (HalfRoute.enc M d hd z)) (200000*M*(b+1)) := by sorry

end FourierSchur.HalfFrames

end
end

-- Init Launch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.3. Initial physical state in the common labels of all halving steps -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.InitLaunch
open InitPromise InitSchedule InitCapacity

variable {M r v d B : ℕ} {L A C : ℝ}

abbrev Domain (M r v : ℕ) := {x : InitLayout.Input M // support r v x}

def prepared (hd : 2 ≤ d) (hr : r ≤ d) (x : Domain M r v) : InitCompiled.state M d :=
  InitCompiled.embed hd (InitPromise.clean M hr *ᵥ coeff r x.val)

theorem identity (hd : 2 ≤ d) (hr : r ≤ d) (x : Domain M r v) :
    InitCompiled.desired hd x.val = prepared hd hr x := by sorry

theorem launch (hm : 2 ≤ M) (hr : 0 < r) (hrm : r ≤ M) (hb : 0 < B)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hu : (M:ℝ) ≤ Real.exp (C*L)) (v : ℕ) :
    let d := r + Encoding.up r B
    let q := precision A L
    ∃ J : ℕ, (∀ j < J, ¬ fits M q (size d j)) ∧ fits M q (size d J) ∧
      (J:ℝ) ≤ factor A C * L ∧ ∃ hd : M ≤ size d J, ∃ c : ℕ,
      (c:ℝ) ≤ 10^53 * M * (factor A C * L)^20 ∧
      Close (fun x : Domain M r v => InitWires.src x.val)
        (prepared (hm.trans hd) (hrm.trans hd)) c (Real.exp (-A*L)/2) := by sorry

end FourierSchur.InitLaunch

end
end

-- Query Narrow Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The entire signed interpolation script satisfies the forward
tableau-column promise, pointwise in each retained control. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
open scoped Classical
namespace FourierSchur.QueryNarrow
open QuerySegmentsFlags PhaseLogCalls PhaseLogResult QuerySegmentsTargets
open TwoGroupsCoherent Tableaux
variable {X J : Type} {k d w : ℕ} [Nonempty (Fin d)]

theorem append (h : J → ℝ) (l r : List Query) (f : X → J → U k d) :
    evolve h k d (l++r) f = evolve h k d r (evolve h k d l f) ∧
    (Ready h (family k d) (domain w) (l++r) f ↔
      Ready h (family k d) (domain w) l f ∧
      Ready h (family k d) (domain w) r (evolve h k d l f)) := by sorry

def Through (w : ℕ) (h : J → ℝ) (l : List Query) (X : Type) (k d : ℕ)
    [Nonempty (Fin d)] : Prop :=
  ∀ f : X → J → U k d, OnBasis w f →
    Ready h (family k d) (domain w) l f ∧ OnBasis w (evolve h k d l f)

theorem series_safe {h : J → ℝ} (g : ℕ → List Query) (n : ℕ)
    (hg : ∀ i, Through w h (g i) X k d) : Through w h (series g n) X k d := by sorry

theorem script_ready (h : J → ℝ) (hh : ∀ j, h j ∈ Set.Icc (-1:ℝ) 0)
    {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Set.Icc (-1:ℝ) 0) (m p : ℕ)
    {f : X → J → U k d} (hf : OnBasis w f) :
    Ready h (family k d) (domain w) (script t m p) f := by sorry

theorem all_queries (h : J → ℝ) (hh : ∀ j, h j ∈ Set.Icc (-1:ℝ) 0)
    (n p : ℕ) (x : X → Coeff J k d)
    (hx : ∀ b j a, w < width a.1.val → x b j a = 0) :
    Ready h (family k d) (domain w) (PhaseLogResult.program n p (-1))
      (fun b => data (fun _ => 0) (x b)) := by sorry

end FourierSchur.QueryNarrow

end
end

-- Query Narrow Used
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Under the row alignment condition a parent is protected against every
entry in its row. The bound then descends to all of its children. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset QuerySegmentsParents QuerySegmentsTemplate QuerySegmentsStatic
open QueryCutLevel QueryCut QuerySegmentsAncestry QueryFlow MixedConnection
variable {S : Type} [Fintype S] [DecidableEq S] {n d w : ℕ} {e : Fin n ≃ S}
  {o : S → Bool} {A B : Finset S} {xs ys : Row S d}

def Used (xs : Row S d) (A : Finset S) : Prop :=
  ∃ z ∈ xs, A = z.1.A ∨ A = z.1.B

theorem used_iff : Used xs A ↔ ∃ a : Parent (lhs xs) (rhs xs), a.val = A := by sorry

theorem solid (hx : Regular o xs) (ha : Used xs A) : Solid o A := by sorry

theorem separate (e : Fin n ≃ S) (hx : Regular o xs) (ha : Used xs A) (hb : Used xs B) :
    A = B ∨ Disjoint A B := by sorry

theorem safe_self (e : Fin n ≃ S) (hx : Regular o xs) (hb : Used xs B) : ∀ z ∈ xs, Safe o B z := by sorry

theorem descendant (ha : B ⊆ A) {v : Space S (Fin d)} (hv : v ∈ localWord e A d w) :
    v ∈ localWord e B d w := by sorry

theorem follows (hy : ∀ g ∈ xs, ∀ z ∈ ys, Covers g z) (hb : Used ys B)
    (ha : Used xs A) : Refines A B := by sorry

end FourierSchur.QueryNarrow

end
end

-- Query Segments Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The gate and digit counts for a controlled query to the full operator S -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.QuerySegmentsLayer
open QuerySegmentsRows QueryPulseThreshold QuerySegmentsBank QueryPulse
open QueryPhysical PrefixCoordinates Model
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L r M D G R t : ℕ}
  [Nonempty (Fin d)] {A C δ : ℝ} {lib : Library}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem query (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : threshold (A+6) C r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp (C*L)) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) C r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) C r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (hR : R ≤ L^t) :
    ∃ ys : List (Layer J k d w (QuerySegmentsLayer.bits L 2 r (A+6) (C+1))),
      ys.length ≤ L^6 ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L 2 r (A+6) (C+1) y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ {b f : ℕ}, b ≤ L^t → f ≤ M*L^t →
        (∀ y ∈ ys, Wired P X (callBits L (A+6) C r) M D b f y) →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → (k ≤ w ∨ Width ys v) →
          TwoWay (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (family k d (h j)) (v x j)))
            (M * L^(pulseDegree (A+6) C r + 4*t + 18)) (Real.exp (-A*L)) := by sorry

end FourierSchur.QuerySegmentsLayer

end
end

-- Interaction Layer Price Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Billed layer sequences, before and after transport through the shared
phase register. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsLayer
open PrefixCoordinates QuerySegmentsFlow QuerySegmentsRotation QuerySegmentsRows
open QuerySegmentsBank QuerySegments QueryPulse QueryPhysical QueryFlow ElementaryFixed Model
open TwoGroupsCoherent (family)
open QuerySegmentsControl

variable {J X : Type} {n k d w L p r a M D G R b f m : ℕ} {δ A C : ℝ}
  {lib : Library}

variable [Fintype J] [Nonempty J] (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

omit [Nonempty J] in
theorem sequence (hB : Bank lib a M d D G R δ)
    (hh : accuracy a M d D δ ≤ tolerance L p r A C)
    {ys : List (Layer J k d w (bits L p r A C))}
    (hy : ∀ y ∈ ys, Checked P X L p r A C y)
    (hu : ∀ y ∈ ys, Wired P X a M D b f y) (v : X → J → Full k d)
    (hv : ∀ x, ‖pack P (v x)‖ ≤ 1) (hw : Width ys v) :
    Paid lib (fun x => pack P (v x))
      (fun x => pack P (fun j => total ys j (v x j)))
      (ys.length * tally L p r A C M b G 0 f)
      (ys.length * (L^exponent p r A C * (capBill M*G))) (peak M D G) (ys.length * Real.exp (-A*L)) := by sorry

theorem prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C (D:ℝ) (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Checked P X L p r A C y) ∧
      ∀ j, total ys j = op k d (family k d (h j)) := by sorry

end FourierSchur.InteractionLayerPrice.Pulses

end
end

-- Interaction Layer Evolve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical slot in a capacity bucket. Active positions name actual sites,
the others are padded. The alphabet injection can start at any offset. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open QueryCapacityPack (Sector)
open Tableaux (Word)
open Finset MixedConnection
structure Chart (S : Type) (n d j : ℕ) where
  active : Finset (Fin n)
  axis : ↥active ↪ S
  alphabet : Fin j ↪ Fin d
  base : S → Fin d
  blank : Fin j

namespace Chart
variable {S : Type} {n d j : ℕ} (c : Chart S n d j)

def restore (w : Word n j) : S → Fin d :=
  Function.extend c.axis (fun a => c.alphabet (w a.val)) c.base

def Padded (w : Word n j) : Prop := ∀ i ∉ c.active, w i = c.blank

theorem at_axis (w : Word n j) (a : ↥c.active) :
    c.restore w (c.axis a) = c.alphabet (w a.val) := by sorry

theorem away (w : Word n j) {s : S} (h : s ∉ Set.range c.axis) :
    c.restore w s = c.base s := by sorry

theorem padded_update (w : Word n j) (a : ↥c.active) (u : Fin j) :
    c.Padded (Function.update w a.val u) ↔ c.Padded w := by sorry

variable [DecidableEq S]

theorem update (w : Word n j) (a : ↥c.active) (u : Fin j) :
    c.restore (Function.update w a.val u) =
      Function.update (c.restore w) (c.axis a) (c.alphabet u) := by sorry

structure Side (A : Finset S) (L : Finset (Fin n)) : Prop where
  active : L ⊆ c.active
  image : ∀ a : ↥c.active, a.val ∈ L ↔ c.axis a ∈ A
  cover : ∀ i ∈ A, c.base i ∈ Set.range c.alphabet → i ∈ Set.range c.axis

variable [Fintype S]
abbrev Local (n j : ℕ) := EuclideanSpace ℂ (Word n j)

def restrict : Sector S d →ₗ[ℂ] Local n j where
  toFun v := WithLp.toLp 2 fun w => if c.Padded w then v (c.restore w) else 0
  map_add' v u := by
    apply PiLp.ext
    intro w
    simp only [PiLp.add_apply]
    split <;> simp
  map_smul' a v := by
    apply PiLp.ext
    intro w
    simp only [PiLp.smul_apply,RingHom.id_apply]
    split <;> simp

def slice : Sector S d →L[ℂ] Local n j := c.restrict.toContinuousLinearMap

theorem slice_apply (v : Sector S d) (w : Word n j) :
    c.slice v w = if c.Padded w then v (c.restore w) else 0 := by sorry

theorem read_letter (a : ↥c.active) (u v : Fin j) (x : Sector S d) :
    c.slice (letter (c.axis a) (c.alphabet u) (c.alphabet v) x) =
      letter a.val u v (c.slice x) := by sorry

theorem miss (s : S) (hs : s ∉ Set.range c.axis) (h : c.base s ∉ Set.range c.alphabet)
    (u v : Fin j) (x : Sector S d) :
    c.slice (letter s (c.alphabet u) (c.alphabet v) x) = 0 := by sorry

end Chart
end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Wire Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact complex phases on arbitrary coherent input amplitudes. The
turn on the full Hilbert space is compiled into a product of one-bit
phases applied to reversible site predicates. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerWire
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts Strip)
open QueryCutLevel (Level)
open QuerySegmentsLayer (Full)
open ModeDecomposition (rotation)
variable {k d n t : ℕ} {J X : Type} {xs : List (Strip k d)}

theorem phase_apply (hx : Cuts xs) (hl : Level n xs)
    (θ : ℝ) (v : Full k d) (x : Sites k → Fin d) :
    rotation (field xs) θ v x = (∏ s, site xs n θ s x) * v x := by sorry

theorem phase [Fintype J] (e : Fin (2*k) ≃ Sites k) {τ : J → Model.Bits t}
    (hτ : Function.Injective τ) (hx : Cuts xs) (θ : ℝ) (v : X → J → Full k d) :
    Reach (fun x => QueryCapacityPack.embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => QueryCapacityPack.embed d e hτ (WithLp.toLp 2 (fun j => rotation (field xs) θ (v x j))))
      (phaseFee k d) := by sorry

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Share Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed physical placement per occurrence. The live words, masks, times
and dormant occurrences can all vary with the coherent length. This
module builds one shared schedule and one paid circuit for those runs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical QueryCapacity
open NandCompiler (zeros ket)
open InteractionLayerLayout (sectionAt act section_ideal idle_ideal wires_le)
open InteractionLayerPrice (Paid peak assemble)
open QuerySegmentsBank (Bank)
open ElementaryFixed (quant)
variable {n p K j D M d G R : ℕ} {X : Type} {δ : ℝ} {lib : Library}

structure Slot (p n : ℕ) where
  size : ℕ × ℕ
  rest : ℕ
  wires : Model.Layout n (wiresCount p size.1 size.2) rest

def atSlot (D : ℕ) (s : Slot p n) (u v : Space n) :=
  ∀ z, idealStep p s.size.1 s.size.2 D (split s.wires u z) (split s.wires v z)

theorem blank_at (D : ℕ) (s : Slot p n) (hj : 0 < s.size.2) (a : ℂ) :
    atSlot D s (a • ket (zeros n)) (a • ket (zeros n)) := by sorry

/-- An inactive fiber may have an arbitrary amplitude. The two live
masks and even their common pulse time can depend on the spectator. -/
theorem masked_at {u v : Space n} (s : Slot p n) (hj : 0 < s.size.2)
    (h : ∀ z, (∃ a : ℂ, split s.wires u z = a • ket (zeros _) ∧
        split s.wires v z = a • ket (zeros _)) ∨
      (∃ (c : Controls p s.size.1) (w : Words s.size.1 s.size.2) (t : ℝ),
        |t| ≤ 1 ∧ quant p t = c.1 ∧
        (fits D (left c) w ∧ fits D (right c) w) ∧
        split s.wires u z = state (sectionAt c w) ∧
        split s.wires v z = state (sectionAt c (act D c t w)))) : atSlot D s u v := by sorry

def Runs (D : ℕ) : List (Slot p n) → Space n → Space n → Prop
  | [], u, v => u = v
  | s :: l, u, v => ∃ m, atSlot D s u m ∧ Runs D l m v

theorem runs_schedule {l : List (Slot p n)} {u v : X → Space n} (h : ∀ i, Runs D l (u i) (v i)) :
    Schedule p D (l.map Slot.size) u v := by sorry

theorem of_schedule {l : List (ℕ × ℕ)} {u v : X → Space n}
    (h : Schedule p D l u v) :
    ∃ a : List (Slot p n), a.map Slot.size = l ∧ ∀ i, Runs D a (u i) (v i) := by sorry

theorem positions (p : ℕ) {l : List (ℕ × ℕ)} (hs : Suitable M d l) :
    ∃ a : List (Slot p (wiresCount p M d)), a.map Slot.size = l := by sorry

theorem request_sizes (hM : 0 < M) {sizes : Finset ℕ}
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) : Suitable M d (requests M sizes) := by sorry

theorem run_paid (hB : Bank lib p M d D G R δ) {l : List (ℕ × ℕ)} (a : X → ℂ)
    {u v : X × Positive M → Space n} (hs : Suitable M d l) (hz : Schedule p D l u v)
    (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid lib (collect a u) (collect a v) (work l*G) (work l*G) (peak M D G)
      (l.length * (δ + roundoff p M d D)) := by sorry

theorem shared_bank (hB : Bank lib p M d D G R δ) (a : X → ℂ)
    {sizes : Finset ℕ} (hs : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {l : List (Slot p n)} (hl : l.map Slot.size = requests M sizes)
    {u v : X × Positive M → Space n}
    (h : ∀ (k : Positive M) (i : X), Runs D l (u (i,k)) (v (i,k)))
    (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid lib (collect a u) (collect a v) (capBill M*G) (capBill M*G)
      (peak M D G) (accuracy p M d D δ) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Small Capacity All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Run one guarded block for each length. A telescoping estimate
works without any assumption on the rejected sectors of the oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model SmallCycleControl SchurControl
open scoped Classical
variable {X : Type} {n k : ℕ} {g δ : ℝ}

def stage (u v : X → Digit k → Space n) (s : Finset (Digit k)) (x : X) (i : Digit k) :=
  if i ∈ s then v x i else u x i

theorem stages (u v : X → Digit k → Space n)
    (h : ∀ i, Approx (fun x => u x i) (fun x => v x i) g δ)
    (s : Finset (Digit k)) :
    Approx (fun x => store off (u x)) (fun x => store off (stage u v s x))
      (s.card*(fee k+22*g+fee k)) (s.card*δ) := by sorry

theorem all (u v : X → Digit k → Space n)
    (h : ∀ i, Approx (fun x => u x i) (fun x => v x i) g δ) :
    Approx (fun x => store off (u x)) (fun x => store off (v x))
      (((k:ℝ)+1)*(fee k+22*g+fee k)) (((k:ℝ)+1)*δ) := by sorry

end FourierSchur.SmallCapacity

end
end

-- Small Convert Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Iterate the reversible image list update. Each of the at most n
rows uses n polylog(n) gates, including the erasure circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit LabelConversion Tableaux Model NandCompiler
open SmallCycleControl Control GridFlagAux ShuffleLift

theorem row_mono {n m : ℕ} (h : n ≤ m) : rowCost n ≤ rowCost m := by sorry

theorem combine {n s : ℕ} (e :
    Reach (fun g : Perm (n+1) => ket (code (images g)))
      (fun g => ket (SmallDigits.digits (n+1) g)) s) :
    Reach (fun g : Perm (n+2) => ket (code (images g)))
      (fun g => ket (SmallDigits.digits (n+2) g)) (rowCost (n+1)+s) := by sorry

theorem to_digits {n : ℕ} (hn : 0 < n) :
    Reach (fun g : Perm n => ket (code (images g)))
      (fun g => ket (SmallDigits.digits n g)) (n*rowCost n) := by sorry

end FourierSchur.SmallConvert

end
end

-- Small Convert Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Wire the physical Fourier input (length, image and zero fields)
to a dense array of n images and back. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit RoutingCircuit LabelConversion Model
open Tableaux hiding width
open RectWire (Packet)
variable {n : ℕ}

def packet (g : Perm n) : Packet n :=
  ⟨FourierCode.fields (FourierCode.images (n:=n) ⟨Fin.last n,g⟩)⟩

theorem packet_code (g : Perm n) :
    code (packet g) = (FourierCode.code n).input ⟨Fin.last n,g⟩ := by sorry

theorem entry (g : Perm n) (i : Fin n) (j : Fin 4) :
    (packet g).data (finProdFinEquiv (i,j)).succ =
      if j = 0 then (g i).castSucc else 0 := by sorry

theorem unpack (hn : 0 < n) :
    From (@packet n) images (n*(7*Nat.clog 2 n+9)) := by sorry

theorem repack (n : ℕ) :
    From (@images n) packet ((n*4+1)*(digits n*2+2)) := by sorry

end FourierSchur.SmallConvert

end
end

-- Small Growth Dual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common reversible circuit for both directions of table access. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.SmallGrowth
open SmallCornersBits BitCircuit SmallBatch
open SmallValid (Label)
variable {k H : ℕ} {B C : Type} [Encoding B] [Encoding C]

def viaSpace (k : ℕ) (B : Type) [Encoding B] (H : ℕ) :=
  width (Data k × B) + (max (width (Label k) + tableSpace k) 0 + 16*H)
def viaCost (k : ℕ) (B C : Type) [Encoding B] [Encoding C] (H : ℕ) :=
  2*((2*width (Label k)+tableCost k)+width B)+(192*H+width C)

theorem via_table (hk : 0 < k) {f : Data k × B → C} (h : HasCost f H) :
    Realizes (fun p : Label k × B => f (table hk p.1,p.2)) (viaSpace k B H)
      (viaCost k B C H) := by sorry

def forwardSpace (k : ℕ) := width (Middle k) +
  (max 0 (viaSpace k (Slot k) (fetchPrice k)) + 16*(attachPrice k+attachPrice k))
def forwardCost (k : ℕ) :=
  2*(width (Label k)+viaCost k (Slot k) (CellPos k) (fetchPrice k))+
    (192*(attachPrice k+attachPrice k)+width (Label (k+1)))

theorem forward_circuit (hk : 0 < k) :
    Realizes (growBoth hk) (forwardSpace k) (forwardCost k) := by sorry

def inverseSpace (k : ℕ) := width (Middle k) +
  (16*(cutPrice k+cutPrice k)+max 0 (viaSpace k (CellPos k) (locatePrice k)))
def inverseCost (k : ℕ) :=
  2*(192*(cutPrice k+cutPrice k)+width (Middle k))+
    (width (Label k)+viaCost k (CellPos k) (Slot k) (locatePrice k))

theorem inverse_circuit (hk : 0 < k) :
    Realizes (recover hk) (inverseSpace k) (inverseCost k) := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Growth Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reindex the ideal column over valid growth steps only. The equality
is in the physical bit Hilbert space, including all padded addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
noncomputable section
namespace FourierSchur.SmallGrowth
open Model NandCompiler BitCircuit SmallFourier SmallCornersBits
open Tableaux (FourierLabel Shape)
open SmallColumn (ideal)
open SmallValid (label)
open SmallProbability (prob prob_else prob_up)
open Finset
open scoped Classical
variable {k : ℕ}

theorem valid (x : FourierLabel k) (u : Up x.1) :
    ideal x (address u) = (coefficient x.1 u.val : ℂ) := by sorry

theorem invalid (x : FourierLabel k) (z : Addr k)
    (hz : ∀ u : Up x.1, z ≠ address u) : ideal x z = 0 := by sorry

theorem address_injective (s : Shape k) : Function.Injective (address (s:=s)) := by sorry

def amplitude (z : FourierLabel k → ℂ) (p : Step k) : ℂ :=
  (coefficient p.1.1 p.2.val : ℂ) * z p.1

theorem expand (z : FourierLabel k → ℂ) :
    intermediate z = ∑ p : Step k, amplitude z p • ket (code (pre p)) := by sorry

theorem assemble (z : FourierLabel k → ℂ) :
    SmallYoung.input (branch z) =
      ∑ p : Step k, amplitude z p • ket (code (post p)) := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Cost Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The conditional mass tree uses linear space in the number of slots
times a polynomial in precision. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SmallCost
open ElementarySize BitCircuit
open SmallPrepare (precision digits Scores Addr wide piece wordPrice ratioPrice capacity price)
variable {N L : ℕ}

def word (L : ℕ) :=
  2 + ((2*L+2 + (wide L*2 + 2) + wide L * 3)+16*(wide L+1)^3)
def ratio (L : ℕ) := word L+word L+ElementaryRatio.divCharge (wide L) (12*L+1) +
  CTwoRound.clipCost (wide L) (12*L+1)
def store (L : ℕ) := 2+ratio L+(precision L+1)+L
def tree (L : ℕ) := (L+1)*COneCost.per (store L) L

theorem wide_poly : IsPolynomial wide := by sorry

theorem word_poly : IsPolynomial word := by sorry

theorem ratio_poly : IsPolynomial ratio := by sorry

theorem tree_poly : IsPolynomial tree := by sorry

theorem scores_width (N L : ℕ) :
    width (Scores N L) = N*(precision L+1) := by sorry

theorem addr_width (N : ℕ) : width (Addr N) = digits N := by sorry

theorem word_le (hp : 1 ≤ N) (h : digits N ≤ L) : wordPrice N L ≤ N * word L := by sorry

theorem ratio_le (hp : 1 ≤ N) (h : digits N ≤ L) : ratioPrice N L ≤ N * ratio L := by sorry

theorem store_le (hp : 1 ≤ N) (h : digits N ≤ L) : capacity N L ≤ N * store L := by sorry

theorem tree_le (hp : 1 ≤ N) (h : digits N ≤ L) : price N L ≤ N * tree L := by sorry

end FourierSchur.SmallCost

end
end

-- Small Erase TM Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Generation of the digit erasure step on the entire tableau bank

The binary header counts all qubits, including two length-(k+1) tableau paths.
The generator never expands k to a unary counter. The only gates act on
the first register. This matters because the number of idle qubits can
be exponential in the input length and in the square root of the gate count.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallEraseTM
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_add nat_mul)
open SmallCycleControl (bits registers wires)
open SmallLayer (erase after)
open TMPlaceCore (fast_unsigned)
open A2TM BinaryQFT

theorem flat_description {n p : ℕ} (a : ℕ) {g : Gate n} {s : Tape}
    (h : Describes p g s) : Describes p (placeGate (flat n a) g) s := by sorry

theorem flat_list {n p : ℕ} (a : ℕ) {C : Circuit n} {ts : List Tape}
    (hs : List.Forall₂ (Describes p) C ts) :
    List.Forall₂ (Describes p) (place (flat n a) C) ts := by sorry

/-- Replacing the binary header does not charge the number of unused qubits. -/
theorem uniform_flat {width : ℕ → ℕ} {C : ∀ k, Circuit (width k)}
    (h : Generation.Uniform parameters width C) (a : ℕ → ℕ)
    (hw : Fast (fun k => width k + a k)) :
    Generation.Uniform parameters (fun k => width k + a k)
      (fun k => place (flat (width k) (a k)) (C k)) := by sorry

theorem bits_small : Small bits := by sorry

theorem table_width (k : ℕ) : after k = 4 * (k+1) * bits k := by sorry

theorem erase_width (k : ℕ) : wires k = bits k + 1 + 4 * (k+1) * bits k := by sorry

theorem width_formula_fast {f : ℕ → ℕ} (hf : Fast f) :
    Fast (fun k => f k + 1 + 4 * (k+1) * f k) := by sorry

theorem wires_fast : Fast wires := by sorry

theorem uniform_erase : Generation.Uniform parameters wires erase := by sorry

theorem uniform_erase_inverse : Generation.Uniform parameters wires
    (fun k => dagger (erase k)) := by sorry

/-- The first j Fourier rows contribute 1+...+j phases and Hadamards
    combined. Swaps start only after the halfway point. -/
theorem compile_length {n j : ℕ} (hn : j ≤ n) (w v : Fin j ↪ Fin n)
    (hw : ∀ i, (w i).val = n-j+i.val)
    (hv : ∀ i, (v i).val = destination n (n-j) i.val) :
    (compile w v).length = j*(j+1)/2 + (j-(n+1)/2) := by sorry

theorem transform_length (m : ℕ) :
    (transform m).length = m*(m+1)/2 + m/2 := by sorry

theorem erase_length (k : ℕ) :
    (erase k).length = 1 + (bits k * (bits k + 1) / 2 + bits k / 2) := by sorry

theorem erase_inverse_length (k : ℕ) :
    (dagger (erase k)).length = 1 + (bits k * (bits k + 1) / 2 + bits k / 2) := by sorry

end FourierSchur.SmallEraseTM

end
end

-- Interaction Layer Evolve Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherently summing over dynamic scan keys. Different keys may use
different masks, but every slot derives its time from the same flag. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Model QueryPhysical InteractionLayerRoute InteractionLayerLayout
open NandCompiler (ket zeros)
open BitCircuit (code)
open ElementaryFixed (quant)
variable {K j p D : ℕ} {s : Bool → ℝ}

def Mixture (p K j D : ℕ) (s : Bool → ℝ)
    (x y : Space (wiresCount p K j)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : I → Packet K j) (a : I → ℂ),
    (∀ i, (u i).good D) ∧ x = ∑ i, a i • (u i).before p s ∧
      y = ∑ i, a i • (u i).after p D s

theorem Mixture.ideal (hs : ∀ b, |s b| ≤ 1)
    {x y : Space (wiresCount p K j)} (h : Mixture p K j D s x y) :
    idealStep p K j D x y := by sorry

theorem Mixture.sum {J : Type} [Fintype J] {x y : J → Space (wiresCount p K j)}
    (h : ∀ r, Mixture p K j D s (x r) (y r)) :
    Mixture p K j D s (∑ r, x r) (∑ r, y r) := by sorry

def spare (K : ℕ) (hj : 0 < j) : Packet K j :=
  ⟨false,zeros K,zeros K,
    EuclideanSpace.single (fun _ => (⟨0,hj⟩ : Fin j)) 1⟩

theorem spare_good (K D : ℕ) (hj : 0 < j) : (spare K hj).good D := by sorry

theorem spare_before (p K : ℕ) (s : Bool → ℝ) (hj : 0 < j) :
    (spare K hj).before p s =
      ket (code (((quant p (s false),false,zeros K,zeros K) : Controls p K),
        (fun _ : Fin (K+K) => (⟨0,hj⟩ : Fin j)))) := by sorry

theorem spare_after (p K D : ℕ) (s : Bool → ℝ) (hj : 0 < j) :
    (spare K hj).after p D s = (spare K hj).before p s := by sorry

theorem spare_mixture (p K D : ℕ) (s : Bool → ℝ) (hj : 0 < j) (a : ℂ) :
    Mixture p K j D s (a • (spare K hj).before p s) (a • (spare K hj).before p s) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Row Halving Empty
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3, line 12. The empty lower paths really occupy zero wires.
The inverse extension may use a nonzero number of padding wires, so include
a physical wire permutation and charge its forward and inverse cost. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalving
open Model NandCompiler BitCircuit RectShift
open CutWidthProjection (Inputs Input)
open AppendInsert (Bus)
variable {M r d h v : ℕ}

theorem row_weaken (r d h : ℕ) (q : Inputs M (r+d) v) (b : Bool) (i : Fin q.1.val) :
    CutRatioDelete.row (AppendPort.weaken r d h q).2.val b i =
      CutRatioDelete.row q.2.val b i := by sorry

theorem upper_id (r d h : ℕ) (q : Inputs M (r+d) v) :
    CutInsert.Upper (AppendPort.weaken r d h q).2.val q.2.val (fun _ => id) := by sorry

theorem restrict_weaken (r d h : ℕ) (q : Inputs M (r+d) v) :
    AppendInsert.restrict r d h (AppendPort.weaken r d h q) = q := by sorry

theorem sparse_empty (r d h : ℕ) (q : Inputs M (r+d) v) (b : Bool) :
    code (AppendRoute.sparse M (r+d) (AppendPort.weaken r d h q).2.val b) =
      zeros (width (AppendRoute.Reg M)) := by sorry

theorem empty_lower (r d h : ℕ) (q : Inputs M (r+d) v) :
    AppendPort.lower r d h (AppendPort.weaken r d h q) = zeros (width (Bus M)) := by sorry

theorem add_prefix (n t : ℕ) :
    Reach (id : Space n → Space n) (front (zeros t)) (n+t) := by sorry

end FourierSchur.RowHalving

end
end

-- Interaction Layer Length Zero
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The empty word contributes the exact identity. Its phase agrees
with nonempty columns, including in superpositions of several lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Tableaux HeckeEncoding HeckeTensor Matrix
open CutWidthProjection (Inputs Input)
open AppendPort (column)
open Model NandCompiler
variable {M d w : ℕ}

theorem empty_unit {s : Shape 0} (P Q : SYT s) : unit P Q = 1 := by sorry

theorem empty_encode (d : ℕ) (t : ℝ) : HeckeFactor.encode 0 d t = HeckeFactor.encode 0 d 1 := by sorry

theorem empty_column (hd : 1 ≤ d) (t : ℝ) (i : Inputs M d w) (hi : i.1.val = 0) :
    column hd t i = column hd 1 i := by sorry

theorem change_empty (hd : 1 ≤ d) (t : ℝ) (w : ℕ) :
    AppendPort.Change 0 d w hd t 0 0 := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Row Recursion Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 5. Exact reversible changes of word capacity on
both physical length-tagged registers. The two lengths need not agree,
and the new capacity need not be smaller than the old one. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowRecursionBoundary
open BitCircuit RoutingCircuit Model NandCompiler RectRegisters
open FisherParallel (Raw)
open Tableaux (Word)
variable {X D : Type} [BitCircuit.Encoding D] {M N d : ℕ}

abbrev Token (d : ℕ) := Σ k : ℕ, Word k d
abbrev Entry (n d : ℕ) := Raw (Nat.clog 2 (n+1)) × Word n d

def headBits (n k : ℕ) : Raw (Nat.clog 2 (n+1)) :=
  ⟨fun i => k.testBit i.val⟩

def body (hd : 1 ≤ d) (n : ℕ) (z : Token d) : Word n d :=
  fun i => if hi : i.val < z.1 then z.2 ⟨i.val,hi⟩ else ⟨0,hd⟩

def entry (hd : 1 ≤ d) (n : ℕ) (z : Token d) : Entry n d :=
  (headBits n z.1, body hd n z)

theorem head_code (n k : ℕ) (hk : k ≤ n) :
    code (headBits n k) = code (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n+1)) := by sorry

theorem entry_code (hd : 1 ≤ d) (n : ℕ) (z : Token d) (hz : z.1 ≤ n) :
    code (entry hd n z) =
      RectOne.variableWord hd (⟨z.1, Nat.lt_succ_of_le hz⟩ : Fin (n+1)) z.2 := by sorry

def fee (n : ℕ) := Nat.clog 2 (n+1) * 2 + n * 2

theorem route_one (hd : 1 ≤ d) {x : X → D} {z : X → Token d}
    (p : From x (fun i => entry hd M (z i)) 0)
    (hz : ∀ i, (z i).1 ≤ M) (N : ℕ) :
    From x (fun i => entry hd N (z i)) (fee N) := by sorry

def pair (hd : 1 ≤ d) (n : ℕ) (x y : Token d) :=
  (entry hd n x,entry hd n y)

theorem route (hd : 1 ≤ d) (x y : X → Token d)
    (hx : ∀ i, (x i).1 ≤ M) (hy : ∀ i, (y i).1 ≤ M) (N : ℕ) :
    From (fun i => pair hd M (x i) (y i)) (fun i => pair hd N (x i) (y i))
      (fee N + fee N) := by sorry

def price (M N d : ℕ) :=
  192 * (fee N + fee N + (fee M + fee M)) +
  3 * ((A M d + A M d) + (A N d + A N d))

def wire (hd : 1 ≤ d) (n : ℕ) (z : Token d) (hz : z.1 ≤ n) : Bits (A n d) :=
  RectOne.variableWord hd (⟨z.1,Nat.lt_succ_of_le hz⟩ : Fin (n+1)) z.2

theorem pair_code (hd : 1 ≤ d) (x y : Token d)
    (hx : x.1 ≤ M) (hy : y.1 ≤ M) :
    code (pair hd M x y) = join (wire hd M x hx) (wire hd M y hy) := by sorry

theorem repack (hd : 1 ≤ d) (x y : X → Token d)
    (hx : ∀ i, (x i).1 ≤ M) (hy : ∀ i, (y i).1 ≤ M)
    (hx' : ∀ i, (x i).1 ≤ N) (hy' : ∀ i, (y i).1 ≤ N) :
    Reach (fun i => ket (join (wire hd M (x i) (hx i)) (wire hd M (y i) (hy i))))
      (fun i => ket (join (wire hd N (x i) (hx' i)) (wire hd N (y i) (hy' i))))
      (price M N d) := by sorry

end FourierSchur.RowRecursionBoundary

end
end

-- Row Recursion Child
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, step 6. The residual paths are supplied to the
recursive encoder at the actual capacity min M (c*v). The original
length and both masks remain in a separate spectator register. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionChild
open Model NandCompiler BitCircuit RectShift CutWidthProjection AppendInsert
open RowCut (Words)
open RowRecursionSplit (marks)
variable {M r c v d h w : ℕ}

abbrev Live (M r c v : ℕ) := {y : Outputs M r c // postWidth y ≤ v}

abbrev TagReg (M : ℕ) := Fin (M+1) × Bus M

def tag (y : Outputs M r c) : TagReg M :=
  (y.1, marks M c y.2.1.2.1, marks M c y.2.1.2.2)

def res (i : Live M r c v) : Inputs M c v :=
  ⟨⟨i.val.2.1.1.val,lt_of_le_of_lt
    (Nat.le_of_lt_succ i.val.2.1.1.isLt) i.val.1.isLt⟩, i.val.2.2,i.property⟩

abbrev cap (M c v : ℕ) := min M (c*v)

theorem bound (i : Live M r c v) : (res i).1.val ≤ cap M c v := by sorry

def input (i : Live M r c v) :=
  ket (NandCompiler.join (code (tag i.val)) (RectEncoder.input (AppendPort.resize (res i) (bound i))))

def output (hc : 1 ≤ c) (t : ℝ) (i : Live M r c v) :=
  front (code (tag i.val)) (AppendPort.column hc t (res i))

def start (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r (d+h) v, postGood M w r d h v t ψ i.val • input i

def encoded (hc : 1 ≤ d+h) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r (d+h) v, postGood M w r d h v t ψ i.val • output hc t i

/-- The recursive interface used at a child of height c and width v. -/
def Encoder (M c v : ℕ) (hc : 1 ≤ c) (g δ : ℝ) : Prop :=
  Move (fun q : RectEncoder.Label (cap M c v) c v => ket (RectEncoder.input q))
    (RectEncoder.output hc) g δ

end FourierSchur.RowRecursionChild

end
end

-- Row Recursion Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 4. Test both independent length fields on the actual
padded word registers. There is no equality or width promise on the two inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RowRecursion
open Model NandCompiler BitCircuit RoutingCircuit FisherParallel
open RectRegisters (A)
variable {M d b n : ℕ}

def overflow (b : ℕ) (i j : Fin (M+1)) : Bool :=
  decide (b < i.val) || decide (b < j.val)

theorem overflow_spec (b : ℕ) (i j : Fin (M+1)) :
    overflow b i j = true ↔ b < max i.val j.val := by sorry

theorem pass_spec (b : ℕ) (i j : Fin (M+1)) :
    overflow b i j = false ↔ i.val ≤ b ∧ j.val ≤ b := by sorry

/-- The threshold may exceed M. Saturation never changes the strict test. -/
theorem test_cost {X D : Type} [BitCircuit.Encoding D] {x : X → D}
    {f : X → Fin (M+1)} (hf : From x f 0) (b : ℕ) :
    From x (fun i => decide (b < (f i).val)) (RectSlide.compareBill M) := by sorry

abbrev Block (M n : ℕ) := Fin (M+1) × Raw n
abbrev Registers (M n : ℕ) := Block M n × Block M n

def flag (b : ℕ) (x : Registers M n) := overflow b x.1.1 x.2.1

def tests (M : ℕ) := RectSlide.compareBill M + RectSlide.compareBill M + 1

theorem flag_cost (M n b : ℕ) :
    From (id : Registers M n → Registers M n) (flag b) (tests M) := by sorry

def price (M n : ℕ) := 192 * tests M + 3 * (2 * width (Registers M n) + 1)

theorem mark (M n b : ℕ) :
    Reach (fun x : Registers M n => ket (code x))
      (fun x => ket (join (code x) (code (flag b x)))) (price M n) := by sorry

def blockOf (_hd : 1 ≤ d) (x : SchurFront.VarWord M d) : Block M (CosetCode.n M d) :=
  (x.1, ⟨if h : 2 ≤ d then code (SchurFront.zeroWord h x.1 x.2) else zeros _⟩)

theorem block_code (hd : 1 ≤ d) (x : SchurFront.VarWord M d) :
    code (blockOf hd x) = RectOne.variableWord hd x.1 x.2 := by sorry

abbrev Words2 (M d : ℕ) := SchurFront.VarWord M d × SchurFront.VarWord M d

def wires (hd : 1 ≤ d) (x : Words2 M d) : Bits (A M d + A M d) :=
  join (RectOne.variableWord hd x.1.1 x.1.2) (RectOne.variableWord hd x.2.1 x.2.2)

def tagged (hd : 1 ≤ d) (b : ℕ) (x : Words2 M d) :=
  join (wires hd x) (code (overflow b x.1.1 x.2.1))

theorem mark_words (M b : ℕ) (hd : 1 ≤ d) :
    Reach (fun x : Words2 M d => ket (wires hd x))
      (fun x => ket (tagged hd b x)) (price M (CosetCode.n M d)) := by sorry

theorem price_bound (hm : 1 ≤ M) (hd : d ≤ 2*M) :
    price M (CosetCode.n M d) ≤ 5000 * M * (Nat.clog 2 (M+1) + 1) := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Length
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover the full clock from either sparse row path and the upper clock.
The count is computed by a bounded-width modular addition at each slot. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RowRecursionLength
open AppendInsert AppendRoute BitCircuit RoutingCircuit Finset LabelRankBits
open CutRatioDelete (row)
variable {M r d h w : ℕ}

theorem total (x : Source M r d h w) (b : Bool) :
    (restrict r d h x).1.val +
    (univ.filter fun i => 0 < record (key (r+d) x) b i).card = x.1.val := by sorry

def price (M : ℕ) := Nat.clog 2 (M+1)*2 + M*(40*(Nat.clog 2 (M+1)+1)^2)
  + (7*Nat.clog 2 (M+1)+9)

theorem count {X D : Type} [BitCircuit.Encoding D] {a : X → D}
    {u k : X → Fin (M+1)} {x : X → Reg M}
    (hu : From a u 0) (hx : From a x 0)
    (he : ∀ z, (u z).val + (univ.filter fun i => 0 < x z i).card = (k z).val) :
    From a k (price M) := by sorry

end FourierSchur.RowRecursionLength

end
end
