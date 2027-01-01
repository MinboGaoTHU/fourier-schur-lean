import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Interactions.CommutatorIdentity
import Reference.HarmonicAnalysis.FockExpansion
import Reference.Foundations.FreeWords
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.Uniformity.GeneratedCircuits
import Reference.ExteriorPowers.MomentEstimates
import Reference.Arithmetic.ModularOperations
import Reference.Interactions.TwoGroupCoupling
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Reference.Uniformity.ReversibleEvaluation
import Reference.RepresentationTheory.YoungClassification

-- Count Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Binary powers of a scalar rotation give a physical phase oracle.
The rotation is compiled once per count bit. Its workspace may be
nonzero on the error component, even at intermediate iterations. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountPhase
open Model Control
open BinaryQFT (number label)
open ZMod (stdAddChar)
open Finset
open GridFlagAux (branch)
open ExactThree (zeroBits)
open CountErase

variable {n b K : ℕ} {δ : ℝ}

theorem digit (c : Circuit n) (i : Fin b) :
    ∃ d : Circuit (n+b), d.length ≤ 22*c.length ∧
      ∀ (x : Space (n+b)) (t : Bits b),
        split (flat n b) (run d x) t =
          if t i then run c (split (flat n b) x t) else split (flat n b) x t := by sorry

def root (i : Fin b) : ℂ := stdAddChar ((2:ZMod (2^b))^i.val)

def letters (t : Bits b) (s : Finset (Fin b)) : ℂ :=
  ∏ j ∈ s, if t j then root j else 1

theorem letters_norm (t : Bits b) (s : Finset (Fin b)) : ‖letters t s‖ = 1 := by sorry

theorem letters_sum (t : Bits b) (s : Finset (Fin b)) :
    letters t s = stdAddChar ((∑ j ∈ s, 2^j.val*(t j).toNat : ℕ) : ZMod (2^b)) := by sorry

theorem letters_univ (t i : Bits b) :
    letters t univ ^ number i = stdAddChar (label b t * label b i) := by sorry

theorem accumulation (v : Bits b → Space n) (hδ : 0 ≤ δ)
    (h : ∀ j : Fin b, ∃ c : Circuit n, c.length ≤ K ∧
      ∀ i, ‖run c (v i) - root j ^ number i • v i‖ ≤ δ)
    (s : Finset (Fin b)) :
    ∃ (c : Circuit (n+b)) (R : Bits b → UnitaryOn n),
      c.length ≤ s.card * (22*K) ∧ run c = multiplex (flat n b) R ∧
      ∀ i t, ‖R t (v i) - letters t s ^ number i • v i‖ ≤ (s.card:ℝ) * δ := by sorry

theorem erase_occupation (v : Bits b → Space n) (hδ : 0 ≤ δ)
    (h : ∀ j : Fin b, ∃ c : Circuit n, c.length ≤ K ∧
      ∀ i, ‖run c (v i) - root j ^ number i • v i‖ ≤ δ) :
    ∃ d : Circuit (n+b), d.length ≤ b*(22*K) + 2*(b^2+b) ∧
      ∀ i, ‖run d (branch i (v i)) - branch (zeroBits b) (v i)‖ ≤ (b:ℝ)*δ := by sorry

end FourierSchur.CountPhase

end
end

-- Count Parallel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Stable erasure on a coherent array. Conditional amplitudes
on all other wires serve as coefficients for one slot. This avoids
charging a factor for the dimension of the entire occupation space. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CountParallel
open Model Control GridFlagAux GridTensorCore
open ExactThree (zeroBits)
open Finset
open scoped Classical

variable {n b N a : ℕ} {X ι : Type} [Fintype ι] {δ : ℝ}

def low (v : Bits b → Space n) (i : Bits b) := branch i (v i)
def erased (v : Bits b → Space n) (i : Bits b) := branch (zeroBits b) (v i)

theorem coeff (v : Bits b → Space n) (hv : ∀ i, 1/2 ≤ ‖v i‖) (x : Bits b → ℂ) (i : Bits b) :
    ‖x i‖ ≤ 2*‖∑ j, x j • low v j‖ := by sorry

def factor (b : ℕ) (δ : ℝ) := (2:ℝ)^b * 2 * δ

theorem local_error (v : Bits b → Space n) (hv : ∀ i, 1/2 ≤ ‖v i‖)
    (c : Circuit (n+b))
    (h : ∀ i, ‖run c (low v i) - erased v i‖ ≤ δ) (x : Bits b → ℂ) :
    ‖run c (∑ i, x i • low v i) - ∑ i, x i • erased v i‖ ≤
      factor b δ * ‖∑ i, x i • low v i‖ := by sorry

theorem group (S : Finset X) (f : X → Bits b) (β : X → ℂ) (w : Bits b → Space n) :
    ∑ x ∈ S, β x • w (f x) =
      ∑ i, (∑ x ∈ S, if i = f x then β x else 0) • w i := by sorry

variable (L : Wires (fun _ : ι => n+b) N)
  (v : Bits b → Space n) (c : Circuit (n+b))
  (S : Finset X) (f : X → ι → Bits b) (α : X → ℂ)

def oneSlot (s : Finset ι) (x : X) (i : ι) : Space (n+b) :=
  if i ∈ s then erased v (f x i) else low v (f x i)

def partialState (s : Finset ι) :=
  ∑ x ∈ S, α x • state L (oneSlot v f s x)

theorem split_state (i : ι) (e : Layout N (n+b) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩)
    (t : Bits a) (w : ι → Space (n+b)) :
    split e (state L w) t =
      (∏ j ∈ univ.erase i, w j (read L (pack e t (zeroBits _)) j)) • w i := by sorry

theorem coefficient (s : Finset ι) (i : ι) (hi : i ∉ s)
    (e : Layout N (n+b) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩) (t : Bits a) :
    ∃ β : Bits b → ℂ,
      split e (partialState L v S f α s) t = ∑ k, β k • low v k ∧
      split e (partialState L v S f α (insert i s)) t = ∑ k, β k • erased v k := by sorry

theorem step (s : Finset ι) (i : ι) (hi : i ∉ s)
    (e : Layout N (n+b) a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩)
    (hv : ∀ j, 1/2 ≤ ‖v j‖) (hδ : 0 ≤ δ)
    (h : ∀ j, ‖run c (low v j) - erased v j‖ ≤ δ) :
    ‖run (place e c) (partialState L v S f α s) - partialState L v S f α (insert i s)‖ ≤
      factor b δ * ‖partialState L v S f α s‖ := by sorry

theorem synthesis (hv : ∀ j, 1/2 ≤ ‖v j‖) (hδ : 0 ≤ δ)
    (h : ∀ j, ‖run c (low v j) - erased v j‖ ≤ δ)
    (hsmall : 2*Fintype.card ι*factor b δ ≤ 1)
    (s : Finset ι) :
    ∃ d : Circuit N, d.length = s.card * c.length ∧
      ∀ α : X → ℂ, ‖run d (partialState L v S f α ∅) - partialState L v S f α s‖ ≤
        2*(s.card:ℝ)*factor b δ * ‖partialState L v S f α ∅‖ := by sorry

end FourierSchur.CountParallel

end
end

-- Grid Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma E.2, simultaneous preparation of all grid slots

The physical ordering is all data, then all scratch, then all controls.
Wire selections use the existing bit encoding for arrays and the disjoint
union of the possibly unequal scratch registers.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.GridTensor
open Model Control ExactThree BitCircuit GridTensorCore
open GridFlagAux (branch branch_at)

variable {ι X : Type} [Fintype ι] {u v : ι → ℕ} {m n q : ℕ}

def array (ι : Type) [Fintype ι] (m : ℕ) :
    Wires (fun _ : ι => m) (width (ι → BitVec m)) :=
  (Equiv.sigmaEquivProd _ _).trans (loc ι m)

def scratch (t : ι → ℕ) : Wires t (∑ i, t i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

theorem read_code (b : ι → BitVec m) : read (array ι m) (code b) = fun i => code (b i) := by sorry

def tensor (v : ι → Space m) : Space (width (ι → BitVec m)) :=
  state (array ι m) v

theorem tensor_code (v : ι → Space m) (u : ι → BitVec m) :
    tensor v (code u) = ∏ i, v i (code (u i)) := by sorry

theorem tensor_norm (v : ι → Space m) : ‖tensor v‖ = ∏ i, ‖v i‖ := by sorry

def merge (L : Wires u m) (R : Wires v n) : Wires (fun i => u i + v i) (m+n) :=
  ((Equiv.sigmaCongrRight (fun i => (flat (u i) (v i)).symm)).trans
    (Equiv.sigmaSumDistrib _ _)).trans ((Equiv.sumCongr L R).trans (flat m n))

omit [Fintype ι] in
theorem merge_left (L : Wires u m) (R : Wires v n) (i : ι) (k : Fin (u i)) :
    merge L R ⟨i,flat (u i) (v i) (.inl k)⟩ = flat m n (.inl (L ⟨i,k⟩)) := by sorry

omit [Fintype ι] in
theorem merge_right (L : Wires u m) (R : Wires v n) (i : ι) (k : Fin (v i)) :
    merge L R ⟨i,flat (u i) (v i) (.inr k)⟩ = flat m n (.inr (R ⟨i,k⟩)) := by sorry

omit [Fintype ι] in
theorem read_pack (L : Wires u m) (R : Wires v n) (x : Bits m) (y : Bits n) (i : ι) :
    read (merge L R) (pack (flat m n) y x) i =
      pack (flat (u i) (v i)) (read R y i) (read L x i) := by sorry

theorem branch_pack (y r : Bits n) (x : Bits m) (ψ : Space m) :
    branch y ψ (pack (flat m n) r x) = if r = y then ψ x else 0 := by sorry

theorem branch_norm (y : Bits n) (ψ : Space m) : ‖branch y ψ‖ = ‖ψ‖ := by sorry

theorem state_branch (L : Wires u m) (R : Wires v n) (y : Bits n) (ψ : ∀ i, Space (u i)) :
    state (merge L R) (fun i => branch (read R y i) (ψ i)) = branch y (state L ψ) := by sorry

theorem state_clean (L : Wires u m) (R : Wires v n) (ψ : ∀ i, Space (u i)) :
    state (merge L R) (fun i => clean (u i) (v i) (ψ i)) = clean m n (state L ψ) := by sorry

theorem state_zero (L : Wires u m) :
    state L (fun i => ket (zeroBits (u i))) = ket (zeroBits m) := by sorry

theorem parallel (t : ι → ℕ) (C : ∀ i, Circuit (m+t i+q)) (v : X → ι → Space m)
    (label : X → ι → BitVec q) (δ : ι → ℝ)
    (h : ∀ i x, ‖run (C i) (branch (code (label x i)) (ket (zeroBits (m+t i)))) -
      branch (code (label x i)) (clean m (t i) (v x i))‖ ≤ δ i)
    (hv : ∀ x i, ‖v x i‖ ≤ 1) :
    ∃ T : ℕ, T ≤ ∑ i, t i ∧
      ∃ D : Circuit (width (ι → BitVec m) + T + width (ι → BitVec q)),
        D.length ≤ ∑ i, (C i).length ∧
        ∀ x, ‖run D (branch (code (label x))
          (ket (zeroBits (width (ι → BitVec m)+T)))) -
          branch (code (label x)) (clean (width (ι → BitVec m)) T (tensor (v x)))‖ ≤
            ∑ i, δ i := by sorry

end FourierSchur.GridTensor

end
end

-- C One Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. Boolean updates and two-outcome rotations on arbitrary subregisters. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneAddress
open Model NandCompiler BitCircuit RoutingCircuit

variable {X A B ι : Type} [Encoding A] [Encoding B] {N m n a s : ℕ}

def view (e : ι ≃ Fin N) (x : ι → Bool) : Bits N := x ∘ e.symm

theorem at_wire (e : ι ≃ Fin N) (x : ι → Bool) (i : ι) : view e x (e i) = x i := by sorry

def Sep (x : Fin n → ι) (y : Fin m → ι) : Prop := ∀ i j, x i ≠ y j

theorem sep_append {x : Fin n → ι} {y : Fin m → ι} {z : Fin a → ι} :
    Sep (Fin.append x y) z ↔ Sep x z ∧ Sep y z := by sorry

theorem append_inj {x : Fin n → ι} {y : Fin m → ι}
    (hx : Function.Injective x) (hy : Function.Injective y) (he : Sep x y) :
    Function.Injective (Fin.append x y) := by sorry

theorem read_append (f : ι → Bool) (x : Fin n → ι) (y : Fin m → ι) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by sorry

theorem read_pair (f : ι → Bool) (x : Fin (width A) → ι) (y : Fin (width B) → ι)
    (u : A) (v : B) (hx : f ∘ x = code u) (hy : f ∘ y = code v) :
    f ∘ Fin.append x y = code (u,v) := by sorry

/-- The input addresses are read-only and may repeat. Work is restored
exactly. The output is written to an initially blank register. -/
theorem write (e : ι ≃ Fin N) {u : X → A} {v : X → B} (h : From u v s)
    (x : Fin (width A) → ι) (y : Fin (width B) → ι) (z : Fin a → ι)
    (ha : 16*s ≤ a) (hy : Function.Injective y) (hz : Function.Injective z)
    (hxy : Sep x y) (hxz : Sep x z) (hyz : Sep y z) :
    ∃ c : Circuit N, c.length ≤ 192*s+width B ∧ ∀ (i : X) (b r : ι → Bool),
      b ∘ x = code (u i) → (∀ j, b (y j) = false) → (∀ j, b (z j) = false) →
      r ∘ y = code (v i) → (∀ l, (∀ j, y j ≠ l) → r l = b l) →
      run c (ket (view e b)) = ket (view e r) := by sorry

theorem rotate (e : ι ≃ Fin N) (w : Fin n → ι) (hw : Function.Injective w)
    (c : Circuit n) :
    ∃ d : Circuit N, d.length = c.length ∧
      ∀ (x : ι → Bool) (y : Bool → ι → Bool) (a : Bool → ℂ),
        run c (ket (x ∘ w)) = (∑ b : Bool, a b • ket (y b ∘ w)) →
        (∀ b l, (∀ j, w j ≠ l) → y b l = x l) →
        run d (ket (view e x)) = (∑ b : Bool, a b • ket (view e (y b))) := by sorry

end FourierSchur.COneAddress

end
end

-- C One Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. From individual coefficient bounds to an operator bound for all
superpositions indexed by distinct retained classical controls. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneCoherent
open Model NandCompiler BitCircuit Finset

variable {X I J : Type} [Encoding I] [Fintype J] {m a u v : ℕ} {input : J → I}
  (hinj : Function.Injective input)

theorem join_inj {x y : Bits u} {z w : Bits v} (h : join x z = join y w) : x = y ∧ z = w := by sorry

def super (key : J → I) (f : J → Bits m → ℂ) (ψ : EuclideanSpace ℂ J) : Space (width I+m) :=
  ∑ i, ∑ z, (ψ i * f i z) • ket (join (code (key i)) z)

include hinj in
theorem energy (f : J → Bits m → ℂ) (ψ : EuclideanSpace ℂ J) :
    ‖super input f ψ‖^2 = ∑ i, ‖ψ i‖^2 * (∑ z, ‖f i z‖^2) := by sorry

theorem difference (key : J → I) (f g : J → Bits m → ℂ) (ψ : EuclideanSpace ℂ J) :
    super key f ψ - super key g ψ = super key (fun i z => f i z - g i z) ψ := by sorry

def source (k : ℕ) : EuclideanSpace ℂ J →ₗᵢ[ℂ] Space (width I+k) where
  toFun ψ := ∑ i, ψ i • ket (join (code (input i)) (zeros k))
  map_add' ψ φ := by simp only [PiLp.add_apply,add_smul,sum_add_distrib]
  map_smul' c ψ := by simp only [smul_sum,PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
  norm_map' ψ := ShuffleLift.norm_basis (fun i => join (code (input i)) (zeros k))
    (fun _ _ h => hinj (Encoding.inj (join_inj h).1)) ψ.ofLp

def target (d : J → Bits m → ℝ) (hd : ∀ i z, 0 ≤ d i z) (hs : ∀ i, ∑ z, d i z = 1) :
    EuclideanSpace ℂ J →ₗᵢ[ℂ] Space (width I+m) where
  toFun ψ := super input (fun i z => (Real.sqrt (d i z) : ℂ)) ψ
  map_add' ψ φ := by simp only [super,PiLp.add_apply,add_mul,add_smul,sum_add_distrib]
  map_smul' c ψ := by
    simp only [super,smul_sum,PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
  norm_map' ψ := by
    change ‖super input (fun i z => (Real.sqrt (d i z) : ℂ)) ψ‖ = ‖ψ‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),energy hinj,PiLp.norm_sq_eq_of_L2]
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hd _ _),hs,mul_one]

theorem run_source (c : Circuit (width I+m+a)) (f : J → Bits m → ℂ)
    (h : ∀ i, run c (ket (join (join (code (input i)) (zeros m)) (zeros a))) =
      ∑ z, f i z • ket (join (join (code (input i)) z) (zeros a))) (ψ : EuclideanSpace ℂ J) :
    run c (clean _ a (source hinj m ψ)) = clean _ a (super input f ψ) := by sorry

theorem realize (c : Circuit (width I+m+a)) (f : J → Bits m → ℂ)
    (h : ∀ i, run c (ket (join (join (code (input i)) (zeros m)) (zeros a))) =
      ∑ z, f i z • ket (join (join (code (input i)) z) (zeros a)))
    (d : J → Bits m → ℝ) (hd : ∀ i z, 0 ≤ d i z) (hs : ∀ i, ∑ z, d i z = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (he : ∀ i, ∑ z, ‖f i z - (Real.sqrt (d i z) : ℂ)‖^2 ≤ δ^2) :
    Implements c ((clean _ a).comp (source hinj m)) ((clean _ a).comp (target hinj d hd hs)) δ := by sorry

end FourierSchur.COneCoherent

end
end

-- Shuffle Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.4. Moving the image subregister onto the coset wires -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.Control
namespace FourierSchur.ShuffleWire

variable {I J : Type} {n k a m : ℕ}

def route (p : Fin m ↪ Fin k) (q : Fin m ↪ Fin n) (j : Fin k) : Fin (n+k) :=
  if h : j ∈ Set.range p then left n k (q h.choose) else right n k j

theorem route_hit (p : Fin m ↪ Fin k) (q : Fin m ↪ Fin n) (i : Fin m) :
    route p q (p i) = left n k (q i) := by sorry

theorem route_inj (p : Fin m ↪ Fin k) (q : Fin m ↪ Fin n) :
    Function.Injective (route p q) := by sorry

def Reads (p : Fin m ↪ Fin k) (z : Bits m → Bits k) : Prop :=
  (∀ x i, z x (p i) = x i) ∧ ∀ x j, j ∉ Set.range p → z x j = z (zeros m) j

theorem layout (p : Fin m ↪ Fin k) (q : Fin m ↪ Fin n)
    (z : Bits m → Bits k) (f : I → Bits m → Bits n)
    (hp : Reads p z) (hz : z (zeros m) = zeros k)
    (hq : ∀ i, Reads q (f i)) (hf : Function.Injective (fun i => f i (zeros m))) :
    ∃ a, ∃ e : Layout (n+k) k a, ∃ r : I → Bits a, Function.Injective r ∧
      ∀ i x, pack e (r i) (z x) = join (f i x) (zeros k) := by sorry

def Window (f : I → Bits m → Bits n) : Prop :=
  ∃ q : Fin m ↪ Fin n, ∀ i, Reads q (f i)

theorem identity (I : Type) (m : ℕ) : Window (fun (_ : I) (x : Bits m) => x) := by sorry

theorem Window.back {f : I → Bits m → Bits n} (h : Window f) (v : I → Bits k) :
    Window (fun i x => join (f i x) (v i)) := by sorry

theorem Window.front {f : I → Bits m → Bits n} (h : Window f) (v : I → Bits k) :
    Window (fun i x => join (v i) (f i x)) := by sorry

end FourierSchur.ShuffleWire

end
end

-- Count Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Identification of the tensor of E.1 output amplitudes with
the many-coordinate cell averages used by the rounded shears. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountCells
open MeasureTheory Grid Shears ShearDisplacement ShearCells ShearTranslation OccupationSigned
open Finset

variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I]

def one (u : ℕ) (k : ZMod N × ZMod N) : ℂ :=
  tensor u (spacing N) (signed k.1) (signed k.2)

def many (u : I → ℕ) (k : Code N I) : ℂ := ∏ i, one (u i) (k i)

theorem one_eq (u : ℕ) (k : ZMod N × ZMod N) :
    one u k = (spacing N:ℂ)⁻¹ * ∫ z in {z | inCell k z}, occupation u z := by sorry

theorem many_eq [DecidableEq I] (u : I → ℕ) (k : Code N I) :
    many u k = (spacing N:ℂ)⁻¹ ^ Fintype.card I * ∫ z in boxC k, array u z := by sorry

theorem tensor_amplitude [DecidableEq I] (u v : I → ℕ) (k : Code N I × Code N I) :
    amplitude k (fun p => array u p.1 * array v p.2) = many u k.1 * many v k.2 := by sorry

end FourierSchur.CountCells

end
end

-- Grid Flag Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.1. A single pair of NOT gates changes the origin on both grid axes.
It is independent of the retained count, including for coherent inputs. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridFlagSigned
open Model Control MPSCoordinates MPSControl
open Grid GridWindow GridGaussian OccupationPreparation OccupationSigned
open GridFlagAux (turn pack_turn pack_surj)
open Toffoli (flipAt)

theorem shared (p : ℕ) (hp : 0 < p) :
    ∃ c : Circuit (p+p), c.length ≤ 2 ∧ ∀ u : ℕ,
      run c (plane p (planeSample u (2^p/2) (spacing (2^p)))) = signedState p u := by sorry

variable {n k t : ℕ}

theorem clean_place (c : Circuit n) (v : Space n) :
    run (place (flat n t) c) (clean n t v) = clean n t (run c v) := by sorry

theorem loaded_place (c : Circuit n) (f : Bits k → Space n) (α : Space k) :
    run (place (flat (n+t) k) (place (flat n t) c)) (loaded (fun j => clean n t (f j)) α) =
      loaded (fun j => clean n t (run c (f j))) α := by sorry

theorem convert {κ b a t : ℕ} (hκ : 2 ≤ κ)
    (G : Circuit (2*κ+2*κ+t+(b+a))) (ε : ℝ)
    (h : ∀ α : Space b, ‖run G (start (2*κ+2*κ+t) (clean b a α)) -
      loaded (fun j => clean (2*κ+2*κ) t (family κ b ((splitBits (flat b a) j).2)))
        (clean b a α)‖ ≤ ε * ‖α‖) :
    ∃ H : Circuit (2*κ+2*κ+t+(b+a)), H.length ≤ G.length+2 ∧
      ∀ α : Space b, ‖run H (start (2*κ+2*κ+t) (clean b a α)) -
        loaded (fun j => clean (2*κ+2*κ) t (signedFamily κ b ((splitBits (flat b a) j).2)))
          (clean b a α)‖ ≤ ε*‖α‖ := by sorry

end FourierSchur.GridFlagSigned

end
end

-- Grid Endpoint Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix G. The inverse-power grid scale and frequency reflection -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Pulse DuhamelPower Finset
variable {ι : Type*} {L k D H c : ℕ} {ν K C₀ r M B : ℝ}
variable {E A : ℕ → Field ι} {S : Seed ι} {U : ℝ → Series ι}

theorem assemble_threshold (hL : 4 ≤ L) (hD : D+5 ≤ H) (hc : c+13 ≤ H)
    (hρ : 0 < ((L:ℝ)^D)⁻¹) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hm : 4*Real.exp (4*K)*C₀ ≤ (L:ℝ)^(c*L))
    (hs : ((L:ℝ)^D)⁻¹*M ≤ 1/8) (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hd : Dynamics hρ L ν E A U) (hl : Localized hρ L k ν ((L:ℝ)^H)⁻¹ K C₀ E S) :
    GridConclusion L k ν ((L:ℝ)^H)⁻¹ ((L:ℝ)^D)⁻¹ K C₀ S (U 1) ∧
    weight L ((L:ℝ)^D)⁻¹ (series (pulseWord S L k ν ((L:ℝ)^H)⁻¹).reverse - U 1) ≤
      ((L:ℝ)^(2*L))⁻¹ := by sorry

theorem swap_modes {X : Type*} [AddCommMonoid X] (f : ℤ → X) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, f (-m)) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, f m := by sorry

theorem negative_frequency {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (a : ℤ → ℝ → X) (ν t : ℝ) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m ((-ν)*t) • a (-m) t) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m (ν*t) • a m t := by sorry

theorem swap_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℤ → ℝ → X) (p : ℕ) (t : ℝ) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, ‖iteratedDeriv p (a (-m)) t‖) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, ‖iteratedDeriv p (a m) t‖ := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Endpoint Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Endpoint polynomials in the truncated word subalgebra -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Finset PowerSeries Pulse
variable {ι : Type*} {L k : ℕ} {B r M t ν ρ K C₀ z : ℝ}

theorem endpoint_words {E : ℕ → Field ι} (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hp : ∀ n ≤ L, ∀ t θ w, DuhamelDynkin.Pure n (E n t θ w))
    (ht : t ≤ 1) (θ : ℝ) :
    ∃ (N : ℕ) (a : PowerSeries (Jet ι L)), Bounded N a ∧
      (∀ j ≤ N, Majorized M j (coeff j (1-a))) ∧
      (∀ w : ℂ, FreeWords.eval N w a = cut L (PowerSeries.mk fun n => E n t θ w)) ∧
      ∀ j, coeff j a ∈ words ι L := by sorry

variable {S : Seed ι} {E A : ℕ → Field ι} {U : ℝ → Series ι} {hρ : 0 < ρ}

theorem prepare_words (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hp : ∀ n ≤ L, ∀ t θ w, DuhamelDynkin.Pure n (E n t θ w))
    (hd : Dynamics hρ L ν E A U) (hl : Localized hρ L k ν z K C₀ E S) :
    ∃ (N : ℕ) (a b : PowerSeries (Jet ι L)), Ready hρ N L k ν z K C₀ M E S U a b ∧
      ∀ j, coeff j a ∈ words ι L ∧ coeff j b ∈ words ι L := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Solve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma G.3. Inverse translation on noncommutative coefficients

Apply scalar inverse averaging mode by mode and test the derivative
against arbitrary linear maps into complex normed spaces.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridSymbol

open GridPrimitive FreeWords Finset

variable {ι : Type} {B C D ν r : ℝ} {L n j k : ℕ} {m : ℤ}
  {F G H : Field ι}

def Step (k L : ℕ) (ν r D : ℝ) (F H : Field ι) : Prop :=
  ∀ (t θ w : ℝ), 0 < w → w ≤ r → t + w^k*(a ν+w) ≤ 1 →
    mass (H (t+w^k*(a ν+w)) (θ+w^k*b ν) w - H t θ w -
      ((w^k*(a ν+w):ℝ):ℂ) • F t θ w) ≤ D*(w/r)^(2*L)

theorem Step.weaken (h : Step k L ν r C F H) (hd : C ≤ D) : Step k L ν r D F H := by sorry

theorem Step.add {I : Field ι} (h : Step k L ν r C F H) (h' : Step k L ν r D G I) :
    Step k L ν r (C+D) (F+G) (H+I) := by sorry

theorem observe_start (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) (f : ℝ → ℂ) (t θ w : ℝ) :
    observe Probe.start ν k m j f t θ w = (w:ℂ)^j * phase m θ * f t := by sorry

theorem solve_atom {u : Poly ι} (h : Params L k ν B r) (hn : n ≤ L)
    {f : ℝ → ℂ} (hm : m.natAbs ≤ n) (hu : mass u ≤ 1)
    (hf : Profile (4*L-2*j) B True C f) :
    ∃ H : Field ι, Expansion (4*L) B r n True (48*(C*r^j)) H ∧
      tangent ν H (atom f m j u) ∧ Step k L ν r (4*(C*r^j)) (atom f m j u) H := by sorry

theorem solve (h : Params L k ν B r) (hn : n ≤ L)
    (hf : Expansion (4*L) B r n True C F) :
    ∃ H : Field ι, Expansion (4*L) B r n True (48*C) H ∧ tangent ν H F ∧
      Step k L ν r (4*C) F H := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Symbol Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform jet mass estimates from the grid coefficient bounds -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Finset GridPrimitive
variable {ι : Type} {N n L k : ℕ} {C B ρ M r ν w t θ : ℝ}
  {F : Field ι} {A E : ℕ → Field ι}

theorem Expansion.flat_eval (h : Expansion N B r n True C F) (ht : t ≤ -1)
    (θ : ℝ) (z : ℂ) : F t θ z = 0 := by sorry

theorem Expansion.mass_eval (h : Expansion N B r n True C F) (ht : t ≤ 1)
    (θ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ r) : mass (F t θ z) ≤ C := by sorry

theorem total_before_E (h₀ : E 0 = 1)
    (hE : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (ht : t ≤ -1) (θ : ℝ) (z : ℂ) : total L E t θ z = 1 := by sorry

theorem total_before_A (h₀ : A 0 = 0)
    (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    (ht : t ≤ -1) (θ : ℝ) (z : ℂ) : total L A t θ z = 0 := by sorry

theorem jet_coeff_bound {u : Series ι} (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8)
    (hC : 0 ≤ C) (hu : ∀ n ≤ L, mass (PowerSeries.coeff n u) ≤ M^n * C) :
    jetMass ρ (cut L u) ≤ 2*C := by sorry

theorem total_mass (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8) (h₀ : A 0 = 0)
    (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    (ht : t ≤ 1) (θ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    jetMass ρ (total L A t θ z) ≤ 2 := by sorry

theorem slope_mass (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8) (hr : 0 ≤ r)
    (h₀ : A 0 = 0) (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    (ν : ℝ) (ht : t ≤ 1) : jetMass ρ (specialize L A t (ν*t) 0) ≤ 2 := by sorry

theorem total_defect (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8)
    (h : ∀ n ≤ L, mass (E n (t+w^k*(a ν+w)) (θ+w^k*b ν) w - E n t θ w -
      ((w^k*(a ν+w):ℝ):ℂ) • ((∑ p ∈ antidiagonal n, A p.1 * E p.2) t θ w))
        ≤ M^n * (w/r)^(2*L)) :
    jetMass ρ (total L E (t+w^k*(a ν+w)) (θ+w^k*b ν) w -
      (1 + ((w^k*(a ν+w):ℝ):ℂ) • total L A t θ w) * total L E t θ w) ≤
        2*(r⁻¹)^(2*L) * w^(2*L) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Seed Delta
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Divide by the marked factor without dividing a function -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords
variable {ι : Type*}

def body (b : ι → ℂ) : List (Tag ι) → Poly ι
  | [] => 1
  | i :: l => (if i.2 then b i.1 • letter i.1 else letter i.1) * body b l

/-- The first marked letter omits the factor x. Words without a mark
contribute zero, including the empty word. -/
def delta (b : ι → ℂ) (x : ℂ) : List (Tag ι) → Poly ι
  | [] => 0
  | i :: l => if i.2 then (b i.1 • letter i.1) * body (fun j => x*b j) l
      else letter i.1 * delta b x l

theorem delta_spec (b : ι → ℂ) (x : ℂ) (l : List (Tag ι)) :
    x • delta b x l = body (fun i => x*b i) l - body (fun _ => 0) l := by sorry

theorem body_spec (b : ι → ℝ) (l : List (Tag ι)) :
    (l.map (tagged b)).prod = body (fun i => (b i:ℂ)) l := by sorry

def reduced (b : ι → ℂ) (x : ℂ) (P : Poly (Tag ι)) : Poly ι :=
  ∑ u ∈ P.coeff.support, P.coeff u • delta b x u.toList

theorem reduced_spec (b : ι → ℝ) (x : ℝ) (P : Poly (Tag ι)) :
    (x:ℂ) • reduced (fun i => (b i:ℂ)) x P =
      subst (fun i => x*b i) P - subst (fun _ => 0) P := by sorry

theorem reduced_zero (b : ι → ℂ) (x : ℂ) :
    reduced b x 0 = (0 : Poly ι) := by sorry

theorem delta_zero (x : ℂ) (l : List (Tag ι)) :
    delta (fun _ => 0) x l = 0 := by sorry

theorem reduced_flat (x : ℂ) (P : Poly (Tag ι)) :
    reduced (fun _ => 0) x P = 0 := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Seed Quartic Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. The quartic Lie element and its unscaled pulse costs -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords
variable {ι : Type*}

def treeForm : (p : Pulse.Tree ι) → LieForm ι (leaves p)
  | .letter i => .letter i
  | .fork p q => .bracket (treeForm p) (treeForm q)

theorem treeForm_value (p : Pulse.Tree ι) : (treeForm p).value letter = treeValue p := by sorry

theorem quartic_lie [Nonempty ι] (l : List (ℝ × Pulse.Tree ι))
    (hl : ∀ r ∈ l, leaves r.2 = 4) :
    ∃ V : LieForm ι 4, V.value letter = quarticY l := by sorry

theorem leaves_pos (p : Pulse.Tree ι) : 0 < leaves p := by sorry

theorem paint_cost (p : Pulse.Tree ι) (m : Bool) :
    Pulse.count (paint p m) ≤ leaves p * 2^(leaves p) := by sorry

theorem quartic_length (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4) :
    (quartic l).length ≤ 64*l.length := by sorry

theorem leaf_charge (p : Pulse.Tree ι) {M : ℝ} (hM : 1 ≤ M) (c : ℝ) (hc : |c| ≤ M) :
    charge id (compile p c 1) ≤ (Pulse.count p:ℝ) * M := by sorry

theorem quartic_charge (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4)
    {M : ℝ} (hM : 1 ≤ M) (hb : ∀ r ∈ l, |r.1| ≤ M) :
    charge id (quartic l) ≤ 64*l.length*M := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Seed Realize
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Evaluation of marked pulse coefficients -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelPower DuhamelJet DuhamelSeries PowerSeries Finset

variable {ι : Type*}

theorem pulse_realize (b : ι → ℝ) (w c : ℝ) (i : Tag ι) (n : ℕ) :
    coeff n (pulseSeries i.1 (c*active b i*w)) =
      (w:ℂ)^n • subst b (coeff n (pulseSeries i c)) := by sorry

theorem coeff_realize (v : Word (Tag ι)) (b : ι → ℝ) (w : ℝ) (n : ℕ) :
    coeff n (series (realize v b w).reverse) =
      (w:ℂ)^n • subst b (coeff n (series v.reverse)) := by sorry

theorem erased_coeff (v : Word (Tag ι))
    (hv : series (realize v (fun _ => 0) 1).reverse = 1) (n : ℕ) :
    subst (fun _ => 0) (coeff n (series v.reverse)) = coeff n 1 := by sorry

theorem pulse_zero (i : ι) : unit i 0 = 1 := by sorry

def linearY (l : List ι) (b : ι → ℝ) : Poly ι :=
  (l.map fun i => (b i : ℂ) • letter i).sum

theorem linear_realize (l : List ι) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (t θ x w : ℝ) :
    realize (linear l) (fun i => x*g t*c i t θ) w = linearSeed g c l t θ x w := by sorry

theorem linear_erase (l : List ι) :
    series (realize (linear l) (fun _ => 0) 1).reverse = 1 := by sorry

theorem linear_lead (l : List ι) : ∃ P, Lead (series (linear l).reverse) 1 P ∧
    ∀ b : ι → ℝ, subst b P = linearY l b := by sorry

end FourierSchur.GridSeed

end
end

-- Shear Gates Numbers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact integer dot products for rounded shears

Each grid center is encoded by the odd integer twice its signed index
plus one. The grid spacing cancels before rounding. The real and imaginary
dot products can therefore be evaluated modulo a fixed power of two.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ShearGatesNumbers

open Finset Matrix ShearGatesWords ShearGatesDigits FiniteShears ShearDisplacement ShearCells
variable {n q p w b : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev GridCode (n q : ℕ) := Code (2^q) (Fin n × Fin n)

def grid (n q : ℕ) : Block n q ≃+ GridCode n q where
  toFun x ri := (toMod q (x.1 ri.2 ri.1), toMod q (x.2 ri.2 ri.1))
  invFun y := (fun i j => (toMod q).symm (y (j,i)).1, fun i j => (toMod q).symm (y (j,i)).2)
  left_inv x := by simp
  right_inv y := by funext ri; simp
  map_add' x y := by
    funext ri
    simp [Prod.mk_add_mk]

def gauss (X : ZPair n) : Mat n := Matrix.of fun i j => complexInteger (X.1 i j) (X.2 i j)

def scaled (b : ℕ) (X : ZPair n) : Mat n := ((2:ℂ)^b)⁻¹ • gauss X

def decode (b : ℕ) (x : Block n p) : Mat n := scaled b (read x)

theorem gauss_add (X Y : ZPair n) : gauss (X+Y) = gauss X + gauss Y := by sorry

theorem gauss_mul (X Y : ZPair n) : gauss (zmul X Y) = gauss X * gauss Y := by sorry

def turned (t : Bool) (X : ZPair n) : ZPair n :=
  if t then (X.1ᵀ,X.2ᵀ) else (-X.1,X.2)

def operator (t : Bool) (U : Mat n) : Mat n := if t then Uᵀ else -(U.map star)

theorem scaled_turned (t : Bool) (b : ℕ) (X : ZPair n) :
    scaled b (turned t X) = operator t (scaled b X) := by sorry

def offset (n : ℕ) : ZPair n := (Matrix.of (fun _ _ => 1), Matrix.of (fun _ _ => 1))

def oddTable (x : Block n q) : ZPair n := read x + read x + offset n

theorem oddTable_entry (x : Block n q) (j r : Fin n) :
    gauss (oddTable x) j r = complexInteger (2*(x.1 j r).toInt+1) (2*(x.2 j r).toInt+1) := by sorry

theorem center_entry (hq : 1 ≤ q) (x : Block n q) (j r : Fin n) :
    position (grid n q x (r,j)) = gauss (oddTable x) j r * (Grid.spacing (2^q) : ℂ) / 2 := by sorry

theorem row_dot (hq : 1 ≤ q) (b : ℕ) (X : ZPair n) (x : Block n q) (r i : Fin n) :
    rows (scaled b X) (position ∘ grid n q x) (r,i) =
    gauss (zmul X (oddTable x)) i r * (Grid.spacing (2^q) : ℂ) / 2^(b+1) := by sorry

def slice (q b : ℕ) (x : Block n w) : Block n q :=
  (fun i j => select q b (x.1 i j), fun i j => select q b (x.2 i j))

def shiftWords (w b : ℕ) (t : Bool) (a : Block n p) (x : Block n q) : Block n q :=
  slice q b (bmul (pack w (turned t (read a))) (pack w (oddTable x)))

theorem shift_exact (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (t : Bool) (a : Block n p) (x : Block n q) :
    grid n q (shiftWords w b t a x) =
      encodeDelta (2^q) (displacement (2^q) (operator t (decode b a)) (grid n q x)) := by sorry

end FourierSchur.ShearGatesNumbers

end
end

-- Design Interval Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. A uniform comparison for the physical nearest-neighbor walk -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model DesignWalk Finset

variable {I : Type*} [Fintype I] {t n k a i j ℓ : ℕ} {C : ℝ}
  (S : I → UnitaryOn 2)

theorem projection_congr {K L : Submodule ℂ (Vec t n)}
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) :
    K.starProjection = L.starProjection := by sorry

theorem decreasing (t n : ℕ) : DesignGap.Decreasing (U t n) n := by sorry

theorem short (hi : i ≤ j) (hj : j ≤ n) (hC : 0 ≤ C)
    (hs : ∀ u v : Vec t (j-i), ‖u-(fixed (rep t (2^(j-i)))).starProjection u‖^2 ≤
      C * local_energy S t (j-i) u v) (x y : Vec t n) :
    ‖x - (U t n i j).starProjection x‖^2 ≤ C * local_energy S t n x y := by sorry

theorem gap (hn : 2 ≤ n) (hl : 1 ≤ ℓ) (ha : DesignGap.Overlap (U t n) n ℓ)
    (hC : 0 ≤ C)
    (hs : ∀ b, 2 ≤ b → b ≤ 4*ℓ → ∀ u v : Vec t b,
      ‖u-(fixed (rep t (2^b))).starProjection u‖^2 ≤ C * local_energy S t b u v)
    (x y : Vec t n) :
    ‖x-(fixed (rep t (2^n))).starProjection x‖^2 ≤ (n:ℝ)^3 * C * local_energy S t n x y := by sorry

theorem fixed_physical (t n : ℕ) :
    fixed ((rep t _).comp (asMatrix n).toMonoidHom) = fixed (rep t (2^n)) := by sorry

theorem comparison_iff :
    Comparison ((rep t _).comp (asMatrix n).toMonoidHom) (DesignLocal.letter S n) C ↔
    ∀ x y : Vec t n, ‖x-(fixed (rep t (2^n))).starProjection x‖^2 ≤
      C * local_energy S t n x y := by sorry

theorem comparison (hn : 2 ≤ n) (hl : 1 ≤ ℓ) (ha : DesignGap.Overlap (U t n) n ℓ)
    (hC : 0 ≤ C)
    (hs : ∀ b, 2 ≤ b → b ≤ 4*ℓ →
      Comparison ((rep t _).comp (asMatrix b).toMonoidHom) (DesignLocal.letter S b) C) :
    Comparison ((rep t _).comp (asMatrix n).toMonoidHom) (DesignLocal.letter S n)
      ((n:ℝ)^3*C) := by sorry

end FourierSchur.DesignInterval

end
end

-- Design Triple
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. The two interval fixed spaces and the full permutation vectors

The same relabeling simultaneously works for the left, right and total
intervals. The decomposition only requires the middle block to be in
the stable range, and the untouched coordinates are arbitrary.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DesignTriple
open Model Control DesignInterval
open DesignGram (e)
open DesignWalk (fixed rep)
open scoped Classical

theorem triple {i a j b n t : ℕ} (hi : i < a) (ha : a < j) (hj : j < b)
    (hb : b ≤ n) (ht : t ≤ 2^(j-a)) :
    ∃ E : Ix t n ≃ (Ix t (a-i) × Ix t (j-a) × Ix t (b-j)) × Ix t (n-(b-i)),
      (∀ x ∈ U t n i j, ∀ r C, ∃ c : Equiv.Perm (Fin t) → ℂ, ∀ A B,
        x (E.symm ((A,B,C),r)) =
          ∑ π, c π * (e (2^(a-i)) t π A * e (2^(j-a)) t π B)) ∧
      (∀ x ∈ U t n a b, ∀ r A, ∃ c : Equiv.Perm (Fin t) → ℂ, ∀ B C,
        x (E.symm ((A,B,C),r)) =
          ∑ π, c π * (e (2^(j-a)) t π B * e (2^(b-j)) t π C)) ∧
      (∀ π r, WithLp.toLp 2 (fun w => if (E w).2 = r then
        e (2^(a-i)) t π (E w).1.1 * e (2^(j-a)) t π (E w).1.2.1 *
        e (2^(b-j)) t π (E w).1.2.2 else 0) ∈ U t n i b) := by sorry

end FourierSchur.DesignTriple

end
end

-- Twist Far
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. The large transverse edge -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFar

open Set Filter Topology
open FourierSchur.Infinity FourierSchur.ConnectionCommute
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistTransverse
open FourierSchur.TwistRectangle FourierSchur.TwistScale

variable {A : Type*} [CStarAlgebra A] {X Y : Signal A} {F G H : A} {U : ℝ → ℝ → A}

def endpiece (X : Signal A) (V : ℝ → A) (t : ℝ) : A :=
  star (frame X.b t) * seg V (b t) t * frame X.value (b t)

def flip (U : ℝ → ℝ → A) (t x : ℝ) : A := U t (r t-x)

theorem endpoint (hf : X.limit F)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    Near (fun t => endpiece X (U t) t) (fun _ => F) := by sorry

theorem reflected
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across Y X (r t)) (flip U t) := by sorry

theorem middle (hg : Phi X.b Y.b G)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    Near (fun t => trim X.b Y.b (seg (U t) t (r t-t)) t)
      (fun t => trim X.b Y.b G (r t)) := by sorry

theorem join {P Q L M N X Y : A} (hp : P ∈ unitary A) (hq : Q ∈ unitary A) :
    star (star Q * N * Y) * (star Q * M * P) * (star P * L * X) =
      star Y * (star N * M * L) * X := by sorry

theorem cut_eq {t : ℝ} (ht : 4 ≤ t)
    (hu : Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    star (endpiece Y (flip U t) t) * trim X.b Y.b (seg (U t) t (r t-t)) t *
      endpiece X (U t) t = cut X Y (U t) (r t) (b t) := by sorry

theorem far (hf : X.limit F) (hh : Y.limit H) (hg : Phi X.b Y.b G)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    Near (fun t => cut X Y (U t) (r t) (b t))
      (fun t => star H * trim X.b Y.b G (r t) * F) := by sorry

end FourierSchur.TwistFar

end
end

-- Twist Fixed Cross
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # (F.5). Regularized transverse transport at a fixed separation -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFixed

open Set Filter Topology FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistFrame
open FourierSchur.TwistFlow FourierSchur.TwistNear FourierSchur.TwistRectangle

variable {A : Type*} [CStarAlgebra A] {X Y : Signal A}
  {x b : ℝ} {U V : ℝ → A} {E : A}

def Transverse (X Y : Signal A) (x : ℝ) (E : A) : Prop :=
  E ∈ unitary A ∧ ∃ U, Flow (Ioo 0 x) (across X Y x) U ∧
    Tendsto (cut X Y U x) (𝓝[>] 0) (𝓝 E)

theorem cross_exists [Nontrivial A] (X Y : Signal A) (hx : 0 < x) :
    ∃ U, Flow (Ioo 0 x) (across X Y x) U := by sorry

theorem reflected (h : Flow (Ioo 0 x) (across X Y x) U) :
    Flow (Ioo 0 x) (across Y X x) (fun t => U (x-t)) := by sorry

theorem cross_endpoint (hx : 0 < x) (h : Flow (Ioo 0 x) (across X Y x) U) :
    ∃ u ∈ unitary A, Tendsto (stripped X.value U) (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Ioc 0 (x/2), ‖stripped X.value U t - u‖ ≤ (cost X + (x/2)⁻¹*cost Y)*t := by sorry

theorem cut_formula (X Y : Signal A) (U : ℝ → A) (x b : ℝ) :
    cut X Y U x b = stripped Y.value (fun v => U (x-v)) b * star (stripped X.value U b) := by sorry

theorem transverse_exists [Nontrivial A] (X Y : Signal A) (hx : 0 < x) :
    ∃ E, Transverse X Y x E := by sorry

theorem cut_eq (hU : Flow (Icc b (x-b)) (across X Y x) U)
    (hV : Flow (Ioo 0 x) (across X Y x) V) (hb : 0 < b) (hx : 2*b < x) :
    cut X Y U x b = cut X Y V x b := by sorry

end FourierSchur.TwistFixed

end
end

-- Twist Fixed Sides
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # (F.5). Longitudinal convergence on a fixed compact interval -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFixed

open Set Filter Topology FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistFrame
open FourierSchur.TwistFlow FourierSchur.TwistNear FourierSchur.TwistRectangle
open FourierSchur.TwistCommute

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A}
  {a b r : ℝ} {U V : ℝ → A}

def shiftCost (Y : Signal A) (a : ℝ) :=
  ((a/2)⁻¹ + (a/2)⁻¹*a⁻¹)*cost Y

theorem shifted_bound (Y : Signal A) (hb : 0 < b) (ha : 2*b < a) {x : ℝ} (hx : a ≤ x) :
    ‖Y.coeff (x-b) - Y.coeff x‖ ≤ shiftCost Y a*b := by sorry

theorem side_bound (h : Balanced X Y Z) (hb : 0 < b) (ha : 2*b < a) (har : a ≤ r)
    (hu : Flow (Icc a r) (along Y Z b) U)
    (hv : Flow (Ioi 0) (combine Y Z).coeff V) :
    ‖side X U a r b - seg V a r‖ ≤ (shiftCost Y a*(r-a))*b := by sorry

theorem side_limit (h : Balanced X Y Z) (ha : 0 < a) (har : a ≤ r)
    {W : ℝ → ℝ → A}
    (hu : ∀ᶠ b in 𝓝[>] (0:ℝ), Flow (Icc a r) (along Y Z b) (W b))
    (hv : Flow (Ioi 0) (combine Y Z).coeff V) :
    Tendsto (fun b => side X (W b) a r b) (𝓝[>] 0) (𝓝 (seg V a r)) := by sorry

theorem long_exists [Nontrivial A] (X : Signal A) :
    ∃ V, V 1 = 1 ∧ Flow (Ioi 0) X.coeff V := by sorry

end FourierSchur.TwistFixed

end
end

-- Holomorphic Radial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4, matching complex radial flows to the prescribed real ODEs

The finite-pole equation uses x = exp(-s)/2. The half-line equation
uses x = exp(±s), with a left rotation in the incoming chart.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HolomorphicRadial
open Set ModeDecomposition HolomorphicGauge HolomorphicRadialBase
open Connection (residue)

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] {K : ℝ} {H J N : A}

theorem phi_full (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hJ : IsSelfAdjoint J)
    (hnH : ‖H‖ ≤ K) (hnJ : ‖J‖ ≤ K) :
    ∃ U : ℝ → ℂ → A,
      Radial K (fun s z => -Z (-H) z + (Real.exp (-s) /
        (1 - (1/2:ℝ)*Real.exp (-s))) • ((-1/2:ℝ) • Z J z)) U ∧
      ∀ (h : ℝ), h ∈ Ioo (-2:ℝ) 2 → ∀ V : ℝ → A, V (1/2) = 1 →
        (∀ t ∈ Ioo (0:ℝ) 1, V t ∈ unitary A) →
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt V
          (Connection.phi (residue h H) (residue h J) t * V t) t) →
        ∀ s > 0, U s h = V (Real.exp (-s) / 2) := by sorry

theorem twist_full (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hN : IsSelfAdjoint N)
    (hnH : ‖H‖ ≤ K) (_hnN : ‖N‖ ≤ K) :
    ∃ U W : ℝ → ℂ → A,
      Radial K (fun s z => -Z (-H) z +
        (Real.exp (-s) / (1 - (0:ℝ)*Real.exp (-s))) • (Complex.I • N)) U ∧
      Radial K (fun s z => -(rotation N (Real.exp s) * Z H z * rotation N (-Real.exp s))) W ∧
      ∀ (h : ℝ), h ∈ Ioo (-2:ℝ) 2 → ∀ V : ℝ → A, V 1 = 1 →
        (∀ t > (0:ℝ), V t ∈ unitary A) →
        (∀ t > (0:ℝ), HasDerivAt V
          (t⁻¹ • (rotation N t * residue h H * rotation N (-t) * V t)) t) →
        ∀ s > 0, U s h = rotation N (-Real.exp (-s)) * V (Real.exp (-s)) ∧
          W s h = V (Real.exp s) := by sorry

end FourierSchur.HolomorphicRadial

end
end

-- Holomorphic Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4. One step of the expansion at infinity

The off-diagonal equation is solved with J.  One chooses the equal-charge
blocks by applying the commutator resolvent.  The resulting next defect
has again vanishing equal-charge blocks.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicStep

open FourierSchur.ModeDecomposition
open FourierSchur.Transport (Ω)
open FourierSchur.HolomorphicResolvent FourierSchur.HolomorphicGauge
open FourierSchur.HolomorphicModes FourierSchur.HolomorphicSeries
open FourierSchur.HolomorphicBudget

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι] {E : ι → A} {n : ι → ℤ}
variable {K : ℝ} {B H : A}

theorem comm_Z (hB : number E n * B = B * number E n) (z : ℂ) :
    number E n * Z B z = Z B z * number E n := by sorry

theorem P_Z (E : ι → A) (n : ι → ℤ) (H : A) (z : ℂ) : P E n (Z H z) = Z (P E n H) z := by sorry

theorem P_idem (hE : Resolution E) (n : ι → ℤ) (T : A) : P E n (P E n T) = P E n T := by sorry

theorem P_source (hE : Resolution E) (hp : P E n H = B) (j : ℝ) (z : ℂ) (T : A) :
    P E n (source B H j z (P E n T)) = P E n (pencil (-B) j z T) := by sorry

theorem source_sub (B H : A) (j : ℝ) (z : ℂ) (X Y : A) :
    source B H j z (X-Y) = source B H j z X - source B H j z Y := by sorry

theorem source_diff {X : ℂ → A} (hx : DifferentiableOn ℂ X (Ω K)) (B H : A) (j : ℝ) :
    DifferentiableOn ℂ (fun z => source B H j z (X z)) (Ω K) := by sorry

theorem ad_sub_P (hE : Resolution E) (n : ι → ℤ) (X T : A) :
    ad (number E n) (X-P E n T) = ad (number E n) X := by sorry

variable [FiniteDimensional ℂ A]

theorem successor (hK : 2 ≤ K) (hE : Resolution E) (hc : (Fintype.card ι:ℝ) ≤ Real.exp K)
    (hB : IsSelfAdjoint B) (hp : P E n H = B) (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K)
    {p : ℕ} (hi : p+1 ≤ order K) {S : ℂ → A} (hd : DifferentiableOn ℂ S (Ω K))
    (hs : ∀ z ∈ Ω K, ‖S z‖ ≤ majorant K p) (h0 : ∀ z ∈ Ω K, P E n (S z) = 0) :
    ∃ W : ℂ → A, DifferentiableOn ℂ W (Ω K) ∧ ∀ z ∈ Ω K,
      Complex.I • ad (number E n) (W z) = S z ∧
      P E n (source B H (p+1:ℕ) z (W z)) = 0 ∧
      ‖W z‖ ≤ cap K p 16 ∧ ‖source B H (p+1:ℕ) z (W z)‖ ≤ majorant K (p+1) := by sorry

end FourierSchur.HolomorphicStep

end
end

-- Twist Tree Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix F. Products on a full binary alphabet tree

A cut uses its right alphabet as a mask. Splits into intervals are covered
by allowing every mask. A leaf represents at most one surviving letter.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites

inductive Tree {α : Type*} [DecidableEq α] : Finset α → Type _ where
  | leaf {K : Finset α} (hK : K.card ≤ 1) : Tree K
  | branch {K : Finset α} (J : Finset α) (l : Tree (left K J)) (r : Tree (right K J)) : Tree K

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {K : Finset α}

def Product (d : S → Bool) (A B : Finset S) (h : ℝ) {I : Finset α} :
    Tree I → Op (Space S α) → Prop
  | .leaf _, U => U = 1
  | .branch J l r, U => ∃ R L W,
    Product d A B h r R ∧ Product d A B h l L ∧ C d A B I J h W ∧ U = R * L * W

theorem exists_product [Nonempty α] (d : S → Bool) {A B : Finset S} (hab : Disjoint A B)
    (h : ℝ) (t : Tree K) : ∃ U, Product d A B h t U := by sorry

theorem product_unitary {d : S → Bool} {A B : Finset S} {h : ℝ}
    {t : Tree K} {U : Op (Space S α)} (hu : Product d A B h t U) :
    U ∈ unitary (Op (Space S α)) := by sorry

end FourierSchur.TwistTree

end
end

-- Two Groups Frame Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Restricting mixed word blocks to two visible letters

The two letters may be separated by slots carrying an invariant vector.
The hypotheses below are ordinary actions of matrix units, prior to
introducing the ODE or either of its frames.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsFrameSites
open Finset TwistSites HilbertConnection MixedConnection
open FourierSchur.Connection FourierSchur.SiteConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

def act (b : Bool) (u v : α) (X : α → Space S α) (j : α) : Space S α :=
  if b then (if u = j then -X v else 0) else (if v = j then X u else 0)

structure Frame (o : S → Bool) (A D : Finset S) (a b : Bool)
    (X : α → α → Space S α) : Prop where
  left : ∀ u v i j, block o A u v (X i j) = act a u v (fun l => X l j) i
  right : ∀ u v i j, block o D u v (X i j) = act b u v (X i) j

variable {o : S → Bool} {A D : Finset S} {a b : Bool} {X : α → α → Space S α}

def freq (b : Bool) (J : Finset α) (j : α) : ℤ :=
  if j ∈ J then (if b then 1 else -1) else 0

theorem Frame.number (hx : Frame o A D a b X) (J : Finset α) (i j : α) :
    numberOp o D J (X i j) = -(freq b J j : ℂ) • X i j := by sorry

theorem Frame.exchange (hx : Frame o A D b b X) (K : Finset α) (i j : α) :
    coupling o A D K (X i j) = if i ∈ K ∧ j ∈ K then X j i else 0 := by sorry

theorem Frame.contract (hx : Frame o A D false true X) (K : Finset α) (j : α) :
    coupling o A D K (X j j) = if j ∈ K then -(∑ i ∈ K, X i i) else 0 := by sorry

theorem Frame.cup (hx : Frame o A D false true X) (had : Disjoint A D) (u v : α) :
    block o (A ∪ D) u v (∑ j, X j j) = 0 := by sorry

end FourierSchur.TwoGroupsFrameSites

end
end

-- C Two Det Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.2. A Boolean DAG for the division-free recurrence. All matrix
products are evaluated modulo the output register modulus. In particular
the previous matrix is shared between every entry at the next level. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.CTwoDet
open BitCircuit
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Encoding A] {w p k s : ℕ}

def gates (p : ℕ) := 16*(p+1)^3

theorem plus (p : ℕ) :
    HasCost (fun x : BitVec p × BitVec p => x.1 + x.2) (gates p) := by sorry

omit [Fintype ι] [DecidableEq ι] in
theorem summed (f : ι → A → BitVec p) (h : ∀ i, HasCost (f i) s) (S : Finset ι) :
    HasCost (fun x => ∑ i ∈ S, f i x) (2+S.card*(s+gates p)) := by sorry

omit [DecidableEq ι] in
theorem tabulate (f : A → Words ι p) (h : ∀ i j, HasCost (fun x => f x i j) s) :
    HasCost f (Fintype.card ι * (Fintype.card ι * s)) := by sorry

def tr (x : Words ι p) := ∑ i, x i i

def mm (x : Words ι p × Words ι p) : Words ι p :=
  fun i j => ∑ k, x.1 i k * x.2 k j

def update (k : ℕ) (x : Words ι p) : Words ι p :=
  fun i j => tr x * (((1 : Matrix ι ι ℤ) i j) : BitVec p) +
    ((-((k:ℤ)+1)):BitVec p) * x i j

def trFee (r p : ℕ) := 2+r*(0+gates p)

def mmFee (r p : ℕ) := r*(r*(2+r*(gates p+gates p)))

def updateFee (r p : ℕ) :=
  r*(r*((trFee r p+2+gates p)+(2+0+gates p)+gates p))

def recurFee (r p k : ℕ) := 2+k*(mmFee r p+updateFee r p)

omit [DecidableEq ι] in
theorem trace_cost (ι : Type) [Fintype ι] (p : ℕ) :
    HasCost (tr (ι:=ι) (p:=p)) (trFee (Fintype.card ι) p) := by sorry

omit [DecidableEq ι] in
theorem product_cost (ι : Type) [Fintype ι] (p : ℕ) :
    HasCost (mm (ι:=ι) (p:=p)) (mmFee (Fintype.card ι) p) := by sorry

theorem update_cost (ι : Type) [Fintype ι] [DecidableEq ι] (p k : ℕ) :
    HasCost (update (ι:=ι) (p:=p) k) (updateFee (Fintype.card ι) p) := by sorry

omit [DecidableEq ι] in
theorem cast_prod (p : ℕ) (M N : Matrix ι ι ℤ) :
    mm (encode p M,encode p N) = encode p (M*N) := by sorry

omit [DecidableEq ι] in
theorem cast_tr (p : ℕ) (M : Matrix ι ι ℤ) : tr (encode p M) = (M.trace : BitVec p) := by sorry

theorem cast_update (p k : ℕ) (M : Matrix ι ι ℤ) :
    update k (mm (encode p (recur M k),encode p M)) = encode p (recur M (k+1)) := by sorry

omit [DecidableEq ι] in
theorem enlarge (ι : Type) [Fintype ι] (p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : Words ι w => encode p (decode x)) 0 := by sorry

theorem recurrence_cost (ι : Type) [Fintype ι] [DecidableEq ι]
    (p k : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : Words ι w => encode p (recur (decode x) k))
      (recurFee (Fintype.card ι) p k) := by sorry

omit [DecidableEq ι] in
theorem scale_cost (ι : Type) [Fintype ι] (p : ℕ) (a : ℤ) :
    HasCost (fun x : Words ι p => fun i j => (a:BitVec p) * x i j)
      (Fintype.card ι*(Fintype.card ι*(2+0+gates p))) := by sorry

theorem numerator_cost (ι : Type) [Fintype ι] [DecidableEq ι]
    (p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : Words ι w => encode p (numerator (decode x)))
      (recurFee (Fintype.card ι) p (Fintype.card ι-1) +
        Fintype.card ι*(Fintype.card ι*(2+0+gates p))) := by sorry

theorem denominator_cost (ι : Type) [Fintype ι] [DecidableEq ι]
    (p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : Words ι w => (denominator (decode x) : BitVec p))
      (recurFee (Fintype.card ι) p (Fintype.card ι-1)+0+
        mmFee (Fintype.card ι) p+trFee (Fintype.card ι) p) := by sorry

theorem cost_bound (r p : ℕ) :
    recurFee r p (r-1) + r*(r*(2+0+gates p)) +
      (recurFee r p (r-1)+0+mmFee r p+trFee r p) ≤ 100000*(r+1)^8*(p+1)^3 := by sorry

theorem cost (ι : Type) [Fintype ι] [DecidableEq ι] {w : ℕ} (hw : 1 ≤ w) :
    HasCost (compute (ι:=ι) (w:=w)) (fee (Fintype.card ι) w) := by sorry

end FourierSchur.CTwoDet

end
end

-- C Two Round Defs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Binary interfaces for the two rounded inverse operations -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoRound
open BitCircuit

abbrev W (w : ℕ) := ElementaryFixed.W w
abbrev M (I : Type) (w : ℕ) := I → I → W w

def decode {I : Type} {w : ℕ} (x : M I w) : Matrix I I ℝ :=
  Matrix.of (fun i j => ElementaryFixed.val (x i j))

def wide (w : ℕ) := 2*w+4+4
def determinantBits (r w : ℕ) := (r+1)*(wide w+2*r+5)+2
def full (r w : ℕ) := determinantBits r w+2*(2*w+4)+2*r+w+8
def subCost (d : ℕ) := 2+16*(d+1)^3+8*(d+1)^2
def mulCost (d : ℕ) := 2+16*(d+1)^3
def numCost (r v : ℕ) := 2+(r*r)*(2*(16*(v+1)^3)+16*(v+1)^3)
def signCost (w : ℕ) := 100*(2*w+5)^3
def clipCost (v p : ℕ) := 100*(v+p+2)^3

def scalarCost (r w L : ℕ) :=
  let v := full r w
  numCost r v + 3*mulCost v + ElementaryRatio.divCharge v w +
    ElementaryRatio.divCharge v (12*L+1) + signCost w + clipCost v (12*L+1)

def cost (r w L : ℕ) :=
  (r*(r*(2*subCost (wide w)))) + 100000*(r+1)^8*(determinantBits r w+1)^3 +
    (r*r+1)*scalarCost r w L

structure Kernel (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) where
  product : M I w × M I w × M I w × M I w → M I w
  finish : (L : ℕ) → I → I → M I w × M I w × M I w → BitVec (12*L+2)
  product_cost : HasCost product (cost (Fintype.card I) w 0)
  finish_cost (L : ℕ) (i j : I) : HasCost (finish L i j) (cost (Fintype.card I) w L)
  product_error (D F A B : M I w) (h : IsUnit (decode D - decode F).det) (i j : I)
      (ht : |(decode A * (decode D - decode F)⁻¹ * decode B) i j| ≤ (2:ℝ)^w) :
      |decode (product (D,F,A,B)) i j - (decode A * (decode D - decode F)⁻¹ * decode B) i j| ≤
        ((2:ℝ)^w)⁻¹
  finish_error (D F G : M I w) (h : IsUnit (decode D - decode F - decode G).det)
      (L : ℕ) (i j : I) :
      |((finish L i j (D,F,G)).toNat:ℝ)/2^(12*L+1) -
        min 1 (max 0 (((decode D - decode F - decode G)⁻¹ i j)/2))| ≤
        ((2:ℝ)^(12*L+1))⁻¹
  finish_bound (L : ℕ) (i j : I) (z : M I w × M I w × M I w) :
    (finish L i j z).toNat ≤ 2^(12*L+1)

end FourierSchur.CTwoRound

end
end

-- Elementary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.2. Elementary functions on dyadic inputs

Theorems give Boolean DAG sizes and coherent reversible evaluation including
workspace. The radius R can be chosen as a fixed number or enlarged linearly
in the desired precision. Polynomial coefficients are hardwired constants. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.Elementary
open FourierSchur.Model FourierSchur.BitCircuit FourierSchur.NandCompiler
open FourierSchur.ElementaryFixed (W val)
open FourierSchur.ElementaryPolynomial FourierSchur.ElementaryArithmetic
open FourierSchur.ElementaryFunctions (input Bounded boundedCost logNode)
open FourierSchur.ElementarySeries (expTerms arcLength)
open FourierSchur.ElementaryRatio (signedVal divCharge sqrtCharge)
open FourierSchur.ElementaryRatio (division sqrtWord)

variable {A B : Type} [Encoding A] [Encoding B]

def Compiled (f : A → B) (s : ℕ) : Prop :=
  HasCost f s ∧
  ∃ g : Bits (width A) → Bits (width B), (∀ x, g (code x) = code (f x)) ∧
  ∃ u, u ≤ 16*s ∧ ∃ c : Circuit (width A+width B+u),
    c.length ≤ 192*s + width B ∧ Bennett.BothWays c (xorPerm g) ∧
    ∀ C : Submodule ℂ (Space (width A+width B)),
      CleanImplements c C ((quantum (xorPerm g)).toLinearIsometry.comp C.subtypeₗᵢ) 0

theorem compile {c : A → B} {s : ℕ} (hc : HasCost c s) : Compiled c s := by sorry

def Computes (read : B → ℝ) (target : A → ℝ) (domain : A → Prop) (s p : ℕ) : Prop :=
  ∃ c : A → B, Compiled c s ∧
    (∀ x, domain x → |read (c x) - target x| ≤ ((2:ℝ)^p)⁻¹) ∧
    (∀ x y, ¬ domain x → ¬ domain y → c x = c y)

theorem compact {w d p R n q : ℕ} {f : ℝ → ℝ}
    (hf : Bounded w d (p+1) R n q f) (hm : ∀ x : ℝ, |x| ≤ R → |f x| ≤ 2^q) :
    Computes (val (p:=p+q+1)) (fun x : BitVec w => f (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R n q) p := by sorry

theorem exponential (w d p R : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+2*R+1)) (fun x : BitVec w => Real.exp (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R (expTerms (p+1) R) (2*R)) p := by sorry

theorem sine (w d p R : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+1)) (fun x : BitVec w => Real.sin (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R (expTerms (p+1) R) 0) p := by sorry

theorem cosine (w d p R : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+1)) (fun x : BitVec w => Real.cos (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R (expTerms (p+1) R) 0) p := by sorry

theorem arctangent (w d p R : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+1+1)) (fun x : BitVec w => Real.arctan (input d x))
      (fun x => |input d x| ≤ R) (boundedCost w d (p+1) R (arcLength (p+1) R*2+2) 1) p := by sorry

theorem logarithm (w d p : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+(w+d)+1)) (fun x : BitVec w => Real.log (input d x))
      (fun x => 0 < input d x) (2+w*logNode w d (p+1)) p := by sorry

theorem arithmetic (w d : ℕ) (hw : 1 ≤ w) :
    Compiled (plus (w:=w)) (8*(w+4)^2) ∧
    Compiled (minus (w:=w)) (2+16*(w+4)^3+8*(w+4)^2) ∧
    Compiled (times (w:=w)) (16*(2*w+3)^3) ∧
    ∀ x y : BitVec w, decode d (plus (x,y)) = input d x + input d y ∧
      decode d (minus (x,y)) = input d x - input d y ∧
      decode (d+d) (times (x,y)) = input d x * input d y := by sorry

theorem square_root (w d p : ℕ) (hw : 1 ≤ w) :
    Computes (fun y : BitVec (w+p+1) => (y.toNat:ℝ)/2^p)
      (fun x : BitVec w => Real.sqrt (input d x)) (fun x => 0 ≤ input d x)
      (sqrtCharge w d p) p := by sorry

theorem divide (w d p : ℕ) (hw : 1 ≤ w) :
    Computes (signedVal (n:=w+p+1) p)
      (fun z : BitVec w × BitVec w => input d z.1 / input d z.2)
      (fun z => input d z.2 ≠ 0) (divCharge w p) p := by sorry

end FourierSchur.Elementary

end
end

-- SK Evaluate Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Boolean evaluation from local coefficient records -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluateLocal
open Model Model.Generation SKEvaluateCore SKEvaluateWord SKEvaluateInput BitCircuit
open IntegerGates (wordCost arithmetic_gates word_le)

variable {n m w : ℕ}

theorem load_cost (hn : n ≤ 3) (w : ℕ) :
    HasCost (load (n:=n) (w:=w)) (32768*wordCost w) := by sorry

def runLocal (n p m : ℕ) (r : Fin m → Record n (size p m)) : Mat n (size p m) :=
  machine n p m (fun i => load (r i))

theorem local_cost (hn : n ≤ 3) (p m : ℕ) :
    HasCost (runLocal n p m) (655360*(m+1)*(size p m+1)^3) := by sorry

theorem local_eq (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (SKEvaluate.precision p C.length))
      (SKEvaluate.precision p C.length)) :
    signed (runLocal n p C.length (records num C (size p C.length)
      (SKEvaluate.precision p C.length))) = SKEvaluate.eval num C p := by sorry

theorem local_accurate (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (SKEvaluate.precision p C.length))
      (SKEvaluate.precision p C.length)) :
    Accurate (run C) (signed (runLocal n p C.length (records num C (size p C.length)
      (SKEvaluate.precision p C.length)))) p := by sorry

end FourierSchur.SKEvaluateLocal

end
end

-- Refine Match Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Exact factorization at every strictly sorted key record

The standard refinements alone exhaust the probability in the entire
fiber. Hence all remaining orders, including invalid tableaux, have
zero amplitude there. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys Model BitCircuit NandCompiler
variable {n d h : ℕ}

def fiber (l : Label n d) (K : Keys n h) :=
  univ.filter (fun J => RefineSorted.keys (sites l) J = K)

def hits (l : Label n d) (K : Keys n h) :=
  (univ.filter (Refines l.2)).image (fun T => unsort l T K)

theorem inj_refinements (l : Label n d) (K : Keys n h) (hk : good l K) :
    Set.InjOn (fun T => unsort l T K) ↑(univ.filter (Refines l.2)) := by sorry

theorem hits_subset (l : Label n d) (K : Keys n h) (hk : good l K) :
    hits l K ⊆ fiber l K := by sorry

theorem hits_mass (l : Label n d) (K : Keys n h) (hk : good l K) :
    (∑ J ∈ hits l K, weight (sites l) J) = weight (consecutive l) K := by sorry

theorem unmatched_zero (l : Label n d) (K : Keys n h) (hk : good l K) (J : Keys n h)
    (hj : J ∈ fiber l K) (ht : J ∉ hits l K) : weight (sites l) J = 0 := by sorry

theorem conditional_law (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T)
    (K : Keys n h) (hk : good l K) :
    weight (sites l) (unsort l T K) / (∑ J ∈ fiber l K, weight (sites l) J) =
      StripLaw.law l.2 T := by sorry

theorem factor (l : Label n d) (K : Keys n h) (hk : good l K) :
    (∑ J ∈ fiber l K, (Real.sqrt (weight (sites l) J):ℂ) • ket (code (sorted l J))) =
      (Real.sqrt (weight (consecutive l) K):ℂ) •
        ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) • ket (code (data l,K,tab T)) := by sorry

end FourierSchur.RefineMatch

end
end

-- Schur Trim Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. Reconstructing every padding cell from its sorted rank -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SchurTrim
open Tableaux RefinementPad
open LabelConversion (Packed Record raw tableau fullInput)
variable {n d : ℕ}

def extend (x : Label n d) := SchurPadLabel.extend (fits x) x.2
def padded (x : Label n d) : Layout n (d+n) := (x.1, fullInput (extend x))
def high (x : Label n d) := raw (tableau (extend x))
def tab (x : Label n d) := SchurCode.position (extend x)
def addr (x : Label n d) := (perm (fits x) x.2.1).symm
def flat (x : Label n d) := high x ∘ addr x
def flag (x : Label n d) (i : Fin n) := decide (d ≤ (high x i).2.val)

theorem read_flat (x : Label n d) (i : Fin n) :
    flat x i = ((source (fits x) x.2.1 i).val,
      (ssyt (fits x) x.2.2.1).val (source (fits x) x.2.1 i)) := by sorry

theorem read_old (x : Label n d) (i : Fin n) (hi : i.val < x.1.val) :
    let r := raw (tableau x.2) ⟨i.val,hi⟩
    flat x i = (keep (fits x) r.1, Fin.castLE (Nat.le_add_right d n) r.2) := by sorry

variable [NeZero n]

theorem read_new (x : Label n d) (i : Fin n) (hi : x.1.val ≤ i.val) :
    flat x i = ((0,addr x i), Fin.natAdd d i) := by sorry

theorem restore (x : Label n d) : Tuple.sort (flag x) = addr x := by sorry

omit [NeZero n] in
theorem tab_old (x : Label n d) (i : Fin n) (hi : i.val < x.1.val) :
    tab x i = keep (fits x) (SchurCode.position x.2 ⟨i.val,hi⟩) := by sorry

theorem tab_new (x : Label n d) (i : Fin n) (hi : x.1.val ≤ i.val) :
    tab x i = (0,addr x i) := by sorry

variable [NeZero d]

def rows (x : Label n d) := fun i => (records x i).1.1

theorem rows_eq (x : Label n d) (i : Fin n) :
    rows x i = row (source (fits x) x.2.1 i) := by sorry

theorem insert (x : Label n d) : Tuple.sort (rows x) = (addr x).symm := by sorry

theorem route (x : Label n d) : flat x ∘ Tuple.sort (rows x) = high x := by sorry

theorem restore_record (x : Label n d) (i : Fin n) :
    (if i.val < x.1.val then
      ((records x i).1,Fin.castLE (Nat.le_add_right d n) (records x i).2)
      else ((0,addr x i),Fin.natAdd d i)) = flat x i := by sorry

omit [NeZero d] in
theorem restore_position (x : Label n d) (i : Fin n) :
    (if i.val < x.1.val then positions x i else (0,addr x i)) = tab x i := by sorry

end FourierSchur.SchurTrim

end
end

-- Small Valid Geometry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. The local predecessor conditions decide the entire tableau promise -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallValid
open Tableaux Finset
open scoped Classical
variable {k m : ℕ} {s : Shape k} {x : Array k m}

theorem Valid.bound (h : Valid x) (i : Fin k) (b : Bool) :
    edge b (x i) ≤ i.val := by sorry

theorem Valid.down (h : Valid x) (i : Fin k) (p : Point m) (hp : p ≤ x i) :
    ∃ j ≤ i, x j = p := by sorry

theorem Valid.lt (h : Valid x) {i j : Fin k} (hp : x i < x j) : i < j := by sorry

theorem valid_path (T : SYT s) : Valid (path T).data := by sorry

variable {u v : Array k k}

def shape (h : Valid u) : Shape k :=
  ⟨univ.image u,by rw [card_image_of_injective _ h.1,card_univ,Fintype.card_fin], by
    intro p q hqp hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,hj⟩ := h.down i q hqp
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩⟩

def locate (h : Valid u) : Fin k ≃ Cell (shape h) :=
  Equiv.ofBijective (fun i => ⟨u i,mem_image_of_mem u (mem_univ i)⟩) (by
    refine ⟨fun _ _ e => h.1 (congrArg Subtype.val e),?_⟩
    intro p
    obtain ⟨i,_,he⟩ := mem_image.mp p.property
    exact ⟨i,Subtype.ext he⟩)

def tableau (h : Valid u) : SYT (shape h) :=
  ⟨(locate h).symm,by
    intro p q hpq
    apply h.lt
    change ((locate h) ((locate h).symm p)).val < ((locate h) ((locate h).symm q)).val
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact hpq⟩

theorem path_tableau (h : Valid u) : (path (tableau h)).data = u := by sorry

theorem valid_pair_iff : PairValid u v ↔
    ∃ z : FourierLabel k, (label z).1.data = u ∧ (label z).2.data = v := by sorry

end FourierSchur.SmallValid

end
end
