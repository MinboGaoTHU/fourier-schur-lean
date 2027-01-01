import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Reference.Foundations.MatrixMultiplication
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Reference.Hecke.Algebra
import Reference.Foundations.GateBounds
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

-- Hecke Reduction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Type A Hecke normal forms. The parameter c specializes to t − t⁻¹.
The argument simultaneously tracks a word in permutations and in the algebra.
A quadratic shortening gives a linear combination of two shorter words. -/

set_option autoImplicit false

noncomputable section
namespace FourierSchur.HeckeReduction
open Equiv FourierSchur.Orthogonality.TypeA

structure Relations {K B : Type} [Field K] [Ring B] [Algebra K B]
    (n : ℕ) (c : K) (s : ℕ → B) : Prop where
  quad : ∀ i, i+1 < n → s i * s i = c • s i + 1
  far : ∀ i j, i+1 < j → j+1 < n → s j * s i = s i * s j
  braid : ∀ i, i+2 < n → s i * s (i+1) * s i = s (i+1) * s i * s (i+1)
  outside : ∀ i, n ≤ i+1 → s i = 1

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
variable {n t i j : ℕ} {c : K} {s : ℕ → B}

theorem move_after (r : Relations n c s) (h : i < j) (hj : j + 1 < n) :
    s j * move s t i = move s t i * s j := by sorry

theorem move_before (r : Relations n c s) (ht : t ≤ j) (h : j + 1 < i) (hi : i < n) :
    s j * move s t i = move s t i * s (j+1) := by sorry

def path (t : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => if t ≤ i then i :: path t i else []

theorem path_length (t i : ℕ) : (path t i).length = i - t := by sorry

theorem path_allowed (t : ℕ) (hi : i < n) : Allowed n t (path t i) := by sorry

theorem eval_path {M : Type} [Monoid M] (a : ℕ → M) (t i : ℕ) :
    eval a (path t i) = move a t i := by sorry

theorem eval_append {M : Type} [Monoid M] (a : ℕ → M) (u v : List ℕ) :
    eval a (u ++ v) = eval a u * eval a v := by sorry

theorem path_append_allowed (hi : i < n) {v : List ℕ} (hv : Allowed n (t+1) v) :
    Allowed n t (path t i ++ v) := by sorry

/-- Split off the image of the lowest active index without changing the length. -/
def Split (n t : ℕ) (s : ℕ → B) (w : List ℕ) : Prop :=
  ∃ i v, t ≤ i ∧ i < n ∧ Allowed n (t+1) v ∧
    w.length = (i-t) + v.length ∧
    eval (adjacent n) w = move (adjacent n) t i * eval (adjacent n) v ∧
    eval s w = move s t i * eval s v

/-- The quadratic branch of the reduction retains both linear-combination terms.
The second term also has the original permutation. -/
def Shorter (n t : ℕ) (c : K) (s : ℕ → B) (w : List ℕ) : Prop :=
  ∃ u v, Allowed n t u ∧ Allowed n t v ∧ u.length < w.length ∧ v.length < w.length ∧
    eval (adjacent n) w = eval (adjacent n) v ∧
    eval s w = c • eval s u + eval s v

theorem factor_or_shorten (r : Relations n c s) (ht : t < n)
    (w : List ℕ) (hw : Allowed n t w) : Split n t s w ∨ Shorter n t c s w := by sorry

def Reduced (n t : ℕ) (w : List ℕ) : Prop :=
  Allowed n t w ∧ ∀ v, Allowed n t v → eval (adjacent n) w = eval (adjacent n) v →
    w.length ≤ v.length

theorem exists_reduced {g : Perm (Fin n)}
    (h : ∃ w, Allowed n t w ∧ eval (adjacent n) w = g) :
    ∃ w, Reduced n t w ∧ eval (adjacent n) w = g := by sorry

def word (g : Perm (Fin n)) : List ℕ :=
  (exists_reduced (generates g)).choose

theorem word_spec (g : Perm (Fin n)) :
    Reduced n 0 (word g) ∧ eval (adjacent n) (word g) = g := by sorry

theorem split_reduced (r : Relations n c s) (ht : t < n) {w : List ℕ}
    (hw : Reduced n t w) :
    ∃ i v, t ≤ i ∧ i < n ∧ Reduced n (t+1) v ∧
      w.length = (i-t) + v.length ∧
      eval (adjacent n) w = move (adjacent n) t i * eval (adjacent n) v ∧
      eval s w = move s t i * eval s v := by sorry

theorem moves_unique (ht : t < n) {v w : List ℕ} (hit : t ≤ i) (hin : i < n)
    (hjt : t ≤ j) (hjn : j < n) (hv : Allowed n (t+1) v) (hw : Allowed n (t+1) w)
    (he : move (adjacent n) t i * eval (adjacent n) v =
      move (adjacent n) t j * eval (adjacent n) w) :
    i = j ∧ eval (adjacent n) v = eval (adjacent n) w := by sorry

theorem empty_tail {w : List ℕ} (hw : Allowed n t w) (ht : ¬t < n) : w = [] := by sorry

/-- Independence of the chosen reduced expression (Matsumoto's property). -/
theorem reduced_unique {t : ℕ} (r : Relations n c s) {w v : List ℕ} (hw : Reduced n t w)
    (hv : Reduced n t v) (he : eval (adjacent n) w = eval (adjacent n) v) :
    eval s w = eval s v := by sorry

/-- Every nonreduced word admits a quadratic reduction after braid moves. -/
theorem reduced_or_shorter {t : ℕ} (r : Relations n c s) (w : List ℕ) (hw : Allowed n t w) :
    Reduced n t w ∨ Shorter n t c s w := by sorry

theorem eval_mem_span (r : Relations n c s) (w : List ℕ) (hw : Allowed n 0 w) :
    eval s w ∈ Submodule.span K
      (Set.range (fun g : Perm (Fin n) => eval s (word g))) := by sorry

def products (n : ℕ) (s : ℕ → B) : Submonoid B where
  carrier b := ∃ w, Allowed n 0 w ∧ eval s w = b
  one_mem' := ⟨[], by simp [Allowed], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u ++ v,?_,eval_append _ _ _⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (hu i) (hv i)

theorem closure_le_products (r : Relations n c s) :
    Submonoid.closure (Set.range s) ≤ products n s := by sorry

theorem eval_mem_adjoin (K : Type) [Field K] [Algebra K B] (s : ℕ → B) (w : List ℕ) :
    eval s w ∈ Algebra.adjoin K (Set.range s) := by sorry

/-- The algebra is spanned by one reduced product per permutation. -/
theorem adjoin_eq_span (r : Relations n c s) :
    (Algebra.adjoin K (Set.range s)).toSubmodule =
      Submodule.span K (Set.range (fun g : Perm (Fin n) => eval s (word g))) := by sorry

theorem finite_adjoin (r : Relations n c s) :
    Module.Finite K (Algebra.adjoin K (Set.range s)) := by sorry

theorem finrank_adjoin_le (r : Relations n c s) :
    Module.finrank K (Algebra.adjoin K (Set.range s)) ≤ n.factorial := by sorry

variable {C : Type} [Ring C] [Algebra K C] {u : ℕ → C}

theorem paired (r : Relations n c s) (r' : Relations n c u) :
    Relations n c (fun i => (s i,u i)) := by sorry

/-- If one model attains the dimension bound, every other family satisfying the same
relations receives a unique representation of the model. Apply the dimension bound
to the simultaneous image in the product algebra. Its first projection is onto and
hence bijective. The second projection then gives the desired morphism. -/
theorem lift_existsUnique (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) (r' : Relations n c u) :
    ∃! f : B →ₐ[K] C, ∀ i, f (s i) = u i := by sorry

theorem reduced_span (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤) :
    Submodule.span K (Set.range (fun g : Perm (Fin n) => eval s (word g))) = ⊤ := by sorry

theorem reduced_linearIndependent (r : Relations n c s)
    (htop : Algebra.adjoin K (Set.range s) = ⊤) (hdim : Module.finrank K B = n.factorial) :
    LinearIndependent K (fun g : Perm (Fin n) => eval s (word g)) := by sorry

def reducedBasis (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) : Module.Basis (Perm (Fin n)) K B :=
  Module.Basis.mk (reduced_linearIndependent r htop hdim) (reduced_span r htop).ge

theorem reducedBasis_apply (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) (g : Perm (Fin n)) :
    reducedBasis r htop hdim g = eval s (word g) := by sorry

/-- Every reduced expression evaluates to the basis element indexed by its permutation. -/
theorem eval_reduced (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) {w : List ℕ} (hw : Reduced n 0 w) :
    eval s w = reducedBasis r htop hdim (eval (adjacent n) w) := by sorry

/-- Conversion from the factored quadratic relation printed in Appendix D. -/
theorem quadratic_iff {a : K} (ha : a ≠ 0) (x : B) :
    (x - algebraMap K B a) * (x + algebraMap K B a⁻¹) = 0 ↔
    x*x = (a-a⁻¹) • x + 1 := by sorry

theorem map_eval (f : B →ₐ[K] C) (hf : ∀ i, f (s i) = u i) (w : List ℕ) :
    f (eval s w) = eval u w := by sorry

/-- Any two full models are uniquely isomorphic by matching their generators. -/
theorem full_models_equivalent (r : Relations n c s) (htop : Algebra.adjoin K (Set.range s) = ⊤)
    (hdim : Module.finrank K B = n.factorial) (r' : Relations n c u)
    (htop' : Algebra.adjoin K (Set.range u) = ⊤) (hdim' : Module.finrank K C = n.factorial) :
    ∃! e : B ≃ₐ[K] C, ∀ i, e (s i) = u i := by sorry

end FourierSchur.HeckeReduction

end
end

-- Hecke Form
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The normalized Hecke action on all standard Young tableaux. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeForm
open Tableaux Matrix Hecke YoungRelations
section Local
variable {k : ℕ} {s : Shape k} {i j l r : Fin k} {t : ℝ}

theorem q_one (ht : 0 < t) : qInteger t 1 = 1 := by sorry

theorem q_add (ht : 0 < t) (a b : ℤ) :
    qInteger t (a+b) = t^a * qInteger t b + t^(-b) * qInteger t a := by sorry

theorem p_add (ht : 0 < t) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0) :
    p t a * p t b = (p t a + p t b - (t - t⁻¹)) * p t (a+b) := by sorry

theorem p_neg (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    p t (-a) = (t - t⁻¹) - p t a := by sorry

theorem off_neg (t : ℝ) (a : ℤ) : offDiag t (-a) = offDiag t a := by sorry

theorem off_one (ht : 0 < t) : offDiag t 1 = 0 := by sorry

theorem off_pos (ht : 0 < t) (T : SYT s) (h : i.val+1 = j.val) (hw : CanSwap T i j) :
    0 < offDiag t (axial T i j) := by sorry

theorem coeff (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    p t a ^ 2 + offDiag t a ^ 2 = (t - t⁻¹) * p t a + 1 := by sorry

def gen (t : ℝ) (s : Shape k) (i j : Fin k) : Matrix (SYT s) (SYT s) ℝ :=
  Matrix.of fun U T =>
    (if U = T then p t (axial T i j) else 0) +
    if U.val = T.val.trans (Equiv.swap i j) then offDiag t (axial T i j) else 0

theorem gen_at_one (s : Shape k) (i j : Fin k) : gen 1 s i j = generator s i j := by sorry

theorem gen_cont (T U : SYT s) (h : i.val+1 = j.val) :
    ContinuousOn (fun t => gen t s i j U T) (Set.Ioi 0) := by sorry

theorem symmetric (t : ℝ) (s : Shape k) (i j : Fin k) (U T : SYT s) :
    gen t s i j U T = gen t s i j T U := by sorry

def action (t : ℝ) (i j : Fin k) (f : Filling s → ℝ) (T : Filling s) : ℝ :=
  p t (gap T i j) * f T + offDiag t (gap T i j) * f (swap T i j)

theorem restrict_action (ht : 0 < t) (h : i.val+1 = j.val) (f : Filling s → ℝ) :
    gen t s i j *ᵥ restrict f = restrict (action t i j f) := by sorry

theorem quadratic (ht : 0 < t) (s : Shape k) (h : i.val+1 = j.val) :
    gen t s i j * gen t s i j = (t - t⁻¹) • gen t s i j + 1 := by sorry

theorem far (ht : 0 < t) (s : Shape k) (hi : i.val+1 = j.val) (hl : l.val+1 = r.val)
    (hf : j < l) :
    gen t s l r * gen t s i j = gen t s i j * gen t s l r := by sorry

theorem six (d x y z A B C f u v w t m : ℝ) (h : x * y = (x + y - d) * z)
    (hA : x ^ 2 + A ^ 2 = d * x + 1) (hB : y ^ 2 + B ^ 2 = d * y + 1) :
    x * (y * (x * f + A * u) + B * (z * v + C * w)) +
      A * (z * ((d-x) * u + A * f) + C * (y * t + B * m)) =
    y * (x * (y * f + B * v) + A * (z * u + C * t)) +
      B * (z * ((d-y) * v + B * f) + C * (x * w + A * m)) := by sorry

theorem braid (ht : 0 < t) (s : Shape k) (h : i.val + 1 = j.val)
    (h' : j.val + 1 = l.val) :
    gen t s i j * gen t s j l * gen t s i j =
    gen t s j l * gen t s i j * gen t s j l := by sorry

end Local

abbrev Blocks (k : ℕ) := ∀ s : Shape k, Matrix (SYT s) (SYT s) ℂ

def family (t : ℝ) (k : ℕ) (u : ℕ) : Blocks k :=
  if h : u + 1 < k then
    fun (S : Shape k) => Complex.ofRealHom.mapMatrix (gen t S ⟨u,by omega⟩ ⟨u+1,h⟩)
  else 1

variable {k : ℕ} {s : Shape k} {i j : Fin k} {t : ℝ}

theorem family_adj (t : ℝ) (s : Shape k) (h : i.val + 1 = j.val) :
    family t k i.val s = Complex.ofRealHom.mapMatrix (gen t s i j) := by sorry

theorem family_entry (t : ℝ) (U T : SYT s) (h : i.val + 1 = j.val) :
    family t k i.val s U T = (gen t s i j U T : ℂ) := by sorry

theorem family_cont (u : ℕ) (U T : SYT s) :
    ContinuousOn (fun t => family t k u s U T) (Set.Ioi 0) := by sorry

theorem family_star (t : ℝ) (u : ℕ) (s : Shape k) :
    (family t k u s)ᴴ = family t k u s := by sorry

theorem relations (ht : 0 < t) (k : ℕ) :
    HeckeReduction.Relations k ((t-t⁻¹ : ℝ) : ℂ) (family t k) := by sorry

end FourierSchur.HeckeForm

end
end

-- Hecke Units
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Simultaneous matrix units in seminormal Hecke coordinates

The additive Jucys–Murphy generator has eigenvalue t^c [c] on content c.
Unlike the usual multiplicative generator it still separates contents at t=1.
This gives one expression, with continuous scalar coefficients on (0,∞),
for every matrix unit across the whole deformation.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeUnits
open Tableaux Matrix HeckeForm Hecke
open YoungIrrep (colVal)
variable {k : ℕ} {s : Shape k} {i j : Fin k} {t : ℝ}

def eigen (t : ℝ) (a : ℤ) : ℝ := t ^ a * qInteger t a

theorem eigen_cont (a : ℤ) : ContinuousOn (fun t => eigen t a) (Set.Ioi 0) := by sorry

theorem eigen_add (ht : 0 < t) (a b : ℤ) :
    eigen t (a+b) = eigen t a + (t^a) ^ 2 * eigen t b := by sorry

theorem eigen_injective (ht : 0 < t) : Function.Injective (eigen t) := by sorry

theorem eigen_gap (ht : 0 < t) {a b : ℤ} (h : b - a ≠ 0) :
    (eigen t b - eigen t a) * p t (b-a) = (t-t⁻¹) * eigen t b + 1 := by sorry

def diagFamily (f : (Σ s : Shape k, SYT s) → ℂ) : Blocks k :=
  fun S => Matrix.diagonal (fun U => f ⟨S,U⟩)

def D (i : Fin k) (t : ℝ) : Blocks k :=
  diagFamily fun m => (eigen t (colVal m.2 i) : ℂ)

theorem d_zero (hi : i.val = 0) (t : ℝ) : D i t = 0 := by sorry

theorem jucys_entry (ht : 0 < t) (h : i.val + 1 = j.val) (U T : SYT s) :
    ((eigen t (colVal U j) : ℂ) - (eigen t (colVal T i) : ℂ)) *
      family t k i.val s U T =
    if U = T then ((t-t⁻¹:ℝ) : ℂ) * (eigen t (colVal U j) : ℂ) + 1 else 0 := by sorry

theorem jucys_comm (ht : 0 < t) (h : i.val + 1 = j.val) :
    D j t * family t k i.val = family t k i.val * D i t +
      ((t-t⁻¹:ℝ) : ℂ) • D j t + 1 := by sorry

theorem jucys_step (ht : 0 < t) (h : i.val + 1 = j.val) :
    D j t = family t k i.val * D i t * family t k i.val + family t k i.val := by sorry

/-- Finite expressions in the generators with continuous scalar coefficients. -/
inductive Built : (ℝ → Blocks k) → Prop
  | one : Built (fun _ => 1)
  | atom (u : ℕ) : Built (fun t => family t k u)
  | add {A B} : Built A → Built B → Built (fun t => A t + B t)
  | sub {A B} : Built A → Built B → Built (fun t => A t - B t)
  | mul {A B} : Built A → Built B → Built (fun t => A t * B t)
  | scale {A} (f : ℝ → ℂ) : ContinuousOn f (Set.Ioi 0) → Built A → Built (fun t => f t • A t)
  | congr {A B} : Built A → (∀ t : ℝ, 0 < t → A t = B t) → Built B

theorem d_built (i : Fin k) : Built (D i) := by sorry

abbrev Path (k : ℕ) := Σ s : Shape k, SYT s

theorem separate {u v : Path k} (hne : u ≠ v) :
    ∃ i, colVal u.2 i ≠ colVal v.2 i := by sorry

def value (i : Fin k) (u : Path k) (t : ℝ) : ℂ := eigen t (colVal u.2 i)

theorem value_cont (i : Fin k) (u : Path k) :
    ContinuousOn (value i u) (Set.Ioi 0) := by sorry

theorem linear_filter (u v : Path k) (hne : v ≠ u) :
    ∃ F : ℝ → Path k → ℂ, Built (fun t => diagFamily (F t)) ∧
      (∀ t : ℝ, 0 < t → F t u = 1) ∧ (∀ t : ℝ, 0 < t → F t v = 0) := by sorry

theorem filter_set (u : Path k) (S : Finset (Path k)) :
    ∃ F : ℝ → Path k → ℂ, Built (fun t => diagFamily (F t)) ∧
      (∀ t : ℝ, 0 < t → F t u = 1) ∧ (∀ t : ℝ, 0 < t → ∀ v ∈ S, v ≠ u → F t v = 0) := by sorry

/-- A matrix unit extended by zero in every other shape. -/
def unitBlock (T U : SYT s) : Blocks k :=
  Pi.single s (Matrix.single T U (1 : ℂ))

theorem block_same (T U : SYT s) : unitBlock T U s = Matrix.single T U 1 := by sorry

theorem block_other {s' : Shape k} (T U : SYT s) (h : s' ≠ s) : unitBlock T U s' = 0 := by sorry

theorem diagonal_built (T : SYT s) : Built (fun _ => unitBlock T T) := by sorry

theorem family_swap (T U : SYT s) (h : i.val + 1 = j.val)
    (he : U.val = T.val.trans (Equiv.swap i j)) (t : ℝ) :
    family t k i.val s U T = (offDiag t (axial T i j) : ℂ) := by sorry

theorem unit_built (U V : SYT s) : Built (fun _ => unitBlock U V) := by sorry

theorem expansion (A : Blocks k) :
    (∑ v : FourierLabel k, A v.1 v.2.1 v.2.2 • unitBlock v.2.1 v.2.2) = A := by sorry

theorem built_sum {ι : Type} (S : Finset ι) (A : ι → Blocks k)
    (h : ∀ i, Built (fun _ => A i)) : Built (fun _ => ∑ i ∈ S, A i) := by sorry

theorem all_built (A : Blocks k) : Built (fun _ => A) := by sorry

theorem Built.mem {A : ℝ → Blocks k} (h : Built A) (ht : 0 < t) :
    A t ∈ Algebra.adjoin ℂ (Set.range (family t k)) := by sorry

theorem generated (ht : 0 < t) (k : ℕ) : Algebra.adjoin ℂ (Set.range (family t k)) = ⊤ := by sorry

theorem dimension (k : ℕ) : Module.finrank ℂ (Blocks k) = k.factorial := by sorry

theorem universal {B : Type} [Ring B] [Algebra ℂ B] {u : ℕ → B} (ht : 0 < t)
    (hu : HeckeReduction.Relations k ((t-t⁻¹:ℝ):ℂ) u) :
    ∃! f : Blocks k →ₐ[ℂ] B, ∀ i, f (family t k i) = u i := by sorry

open Orthogonality.TypeA in
theorem reduced_basis (ht : 0 < t) (k : ℕ) :
    ∃ b : Module.Basis (Perm k) ℂ (Blocks k), ∀ w : List ℕ, HeckeReduction.Reduced k 0 w →
      eval (family t k) w = b (eval (adjacent k) w) := by sorry

section MatrixRepresentations
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (k : ℕ) (ρ : ℝ → ℕ → Matrix ι ι ℂ)
  (hρ : ∀ t : ℝ, 0 < t → HeckeReduction.Relations k ((t-t⁻¹:ℝ):ℂ) (ρ t))

/-- The extension on nonpositive parameters is fixed at 1. -/
def lift (t : ℝ) : Blocks k →ₐ[ℂ] Matrix ι ι ℂ :=
  if ht : 0 < t then (universal ht (hρ t ht)).exists.choose
  else (universal zero_lt_one (hρ 1 zero_lt_one)).exists.choose

theorem lift_generator {t : ℝ} (ht : 0 < t) (i : ℕ) :
    lift k ρ hρ t (family t k i) = ρ t i := by sorry

theorem lift_built_cont (hc : ∀ i x y, ContinuousOn (fun t => ρ t i x y) (Set.Ioi 0))
    {A : ℝ → Blocks k} (hA : Built A) :
    ∀ x y, ContinuousOn (fun t => lift k ρ hρ t (A t) x y) (Set.Ioi 0) := by sorry

theorem lift_cont (hc : ∀ i x y, ContinuousOn (fun t => ρ t i x y) (Set.Ioi 0))
    (A : Blocks k) (x y : ι) :
    ContinuousOn (fun t => lift k ρ hρ t A x y) (Set.Ioi 0) := by sorry

end MatrixRepresentations
end FourierSchur.HeckeUnits

end
end
