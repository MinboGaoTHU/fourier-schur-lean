import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import FourierSchur.Hecke.Algebra
import Mathlib.Data.Finset.Sort

-- Character Iso
section

/-! A trace criterion for finite dimensional semisimple representations over ℂ.
The group is arbitrary. Jacobson density separates disjoint simple constituents
on the product module. A repeated cancellation argument gives the equivalence. -/
set_option autoImplicit false
noncomputable section
open scoped Classical MonoidAlgebra
open Module
namespace FourierSchur.CharacterIso

section Modules
variable {R : Type} [Ring R] [Algebra ℂ R]
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
  [AddCommGroup W] [Module ℂ W] [Module R W] [IsScalarTower ℂ R W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def tr (V : Type) [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    (r : R) : ℂ :=
  LinearMap.trace ℂ V (Algebra.lsmul ℂ ℂ V r)

theorem tr_one (V : Type) [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] [FiniteDimensional ℂ V] :
    tr V (1 : R) = (finrank ℂ V : ℂ) := by
  rw [tr, map_one, LinearMap.trace_one]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem tr_iso (e : V ≃ₗ[R] W) (r : R) : tr W r = tr V r := by
  have h : (e.restrictScalars ℂ).conj (Algebra.lsmul ℂ ℂ V r) =
      Algebra.lsmul ℂ ℂ W r := by
    ext w
    change e (r • e.symm w) = r • w
    rw [map_smul, e.apply_symm_apply]
  rw [tr, ← h, LinearMap.trace_conj', tr]

theorem tr_prod (V W : Type) [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    [AddCommGroup W] [Module ℂ W] [Module R W] [IsScalarTower ℂ R W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (r : R) :
    tr (V × W) r = tr V r + tr W r :=
  LinearMap.trace_prodMap' (Algebra.lsmul ℂ ℂ V r) (Algebra.lsmul ℂ ℂ W r)

variable [IsSemisimpleModule R V] [IsSemisimpleModule R W]

theorem prod_semisimple (R V W : Type) [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [IsSemisimpleModule R V] [IsSemisimpleModule R W] :
    IsSemisimpleModule R (V × W) := by
  have h := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl R V W))
    (IsSemisimpleModule.range (LinearMap.inr R V W))
  rw [LinearMap.sup_range_inl_inr] at h
  exact IsSemisimpleModule.congr Submodule.topEquiv.symm

/-- Projection onto the first factor is in the bicommutant if there are
no nonzero homomorphisms between the factors in either direction. -/
def separateProj (h₁ : ∀ f : V →ₗ[R] W, f = 0) (h₂ : ∀ f : W →ₗ[R] V, f = 0) :
    End (End R (V × W)) (V × W) where
  toFun x := (x.1,0)
  map_add' x y := by simp
  map_smul' f x := by
    obtain ⟨x,y⟩ := x
    have h₂' := DFunLike.congr_fun (h₂ ((LinearMap.fst R V W).comp
      (f.comp (LinearMap.inr R V W)))) y
    have h₁' := DFunLike.congr_fun (h₁ ((LinearMap.snd R V W).comp
      (f.comp (LinearMap.inl R V W)))) x
    change (f (0,y)).1 = 0 at h₂'
    change (f (x,0)).2 = 0 at h₁'
    change ((f (x,y)).1, 0) = f (x,0)
    have he : f (x,y) = f (x,0) + f (0,y) := by rw [← map_add]; simp
    exact Prod.ext (by simp [he, h₂']) h₁'.symm

theorem disjoint_trace (h₁ : ∀ f : V →ₗ[R] W, f = 0) (h₂ : ∀ f : W →ₗ[R] V, f = 0) :
    ∃ r : R, tr V r = (finrank ℂ V : ℂ) ∧ tr W r = 0 := by
  have := prod_semisimple R V W
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  obtain ⟨r,hr⟩ := jacobson_density (separateProj h₁ h₂)
    (Finset.univ.image (fun i => (b i,(0 : W))) ∪ Finset.univ.image (fun i => ((0 : V),c i)))
  have hb : Algebra.lsmul ℂ ℂ V r = 1 := by
    apply b.ext
    intro i
    exact (congrArg Prod.fst (hr (b i,0) (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))).symm
  have hc : Algebra.lsmul ℂ ℂ W r = 0 := by
    apply c.ext
    intro i
    exact (congrArg Prod.snd (hr (0,c i) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))).symm
  exact ⟨r, by rw [tr,hb,LinearMap.trace_one], by rw [tr,hc,map_zero]⟩

omit [Algebra ℂ R] [Module ℂ V] [IsScalarTower ℂ R V] [Module ℂ W] [IsScalarTower ℂ R W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [IsSemisimpleModule R W] in
theorem summand_of_map (f : V →ₗ[R] W) (hf : f ≠ 0) :
    ∃ (A : Submodule R V) (B : Submodule R W), Nontrivial A ∧ Nontrivial B ∧
      Nonempty (A ≃ₗ[R] B) := by
  obtain ⟨A,hA⟩ := exists_isCompl (LinearMap.ker f)
  let e := ((LinearMap.ker f).quotientEquivOfIsCompl A hA).symm.trans f.quotKerEquivRange
  have hB : Nontrivial (LinearMap.range f) :=
    Submodule.nontrivial_iff_ne_bot.mpr fun h => hf (LinearMap.range_eq_bot.mp h)
  exact ⟨A,LinearMap.range f,e.symm.injective.nontrivial,hB,⟨e⟩⟩

theorem common_summand (hpos : 0 < finrank ℂ V) (htr : ∀ r : R, tr V r = tr W r) :
    ∃ (A : Submodule R V) (B : Submodule R W), Nontrivial A ∧ Nontrivial B ∧
      Nonempty (A ≃ₗ[R] B) := by
  by_cases h : ∀ f : V →ₗ[R] W, f = 0
  · by_cases h' : ∀ f : W →ₗ[R] V, f = 0
    · obtain ⟨r,hV,hW⟩ := disjoint_trace h h'
      have hz : (finrank ℂ V : ℂ) = 0 := hV.symm.trans ((htr r).trans hW)
      exact (hpos.ne' (by exact_mod_cast hz)).elim
    · obtain ⟨f,hf⟩ := not_forall.mp h'
      obtain ⟨B,A,hb,ha,⟨e⟩⟩ := summand_of_map f hf
      exact ⟨A,B,ha,hb,⟨e.symm⟩⟩
  · obtain ⟨f,hf⟩ := not_forall.mp h
    exact summand_of_map f hf

theorem module_equiv (n : ℕ) (hsize : finrank ℂ V ≤ n) (htr : ∀ r : R, tr V r = tr W r) :
    Nonempty (V ≃ₗ[R] W) := by
  induction n generalizing V W with
  | zero =>
    have he := htr 1
    rw [tr_one, tr_one] at he
    have hdim : finrank ℂ V = finrank ℂ W := by exact_mod_cast he
    have : Subsingleton V := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hsize)
    have : Subsingleton W := finrank_zero_iff.mp (hdim.symm.trans (Nat.eq_zero_of_le_zero hsize))
    exact ⟨LinearEquiv.ofSubsingleton V W⟩
  | succ n ih =>
    by_cases hsmall : finrank ℂ V ≤ n
    · exact ih hsmall htr
    obtain ⟨A,B,hA,_,⟨e⟩⟩ := common_summand (by omega) htr
    obtain ⟨C,hC⟩ := exists_isCompl A
    obtain ⟨D,hD⟩ := exists_isCompl B
    have : FiniteDimensional ℂ ↥A := inferInstanceAs (FiniteDimensional ℂ ↥(A.restrictScalars ℂ))
    have : FiniteDimensional ℂ ↥B := inferInstanceAs (FiniteDimensional ℂ ↥(B.restrictScalars ℂ))
    have : FiniteDimensional ℂ ↥C := inferInstanceAs (FiniteDimensional ℂ ↥(C.restrictScalars ℂ))
    have : FiniteDimensional ℂ ↥D := inferInstanceAs (FiniteDimensional ℂ ↥(D.restrictScalars ℂ))
    let i := A.prodEquivOfIsCompl C hC
    let j := B.prodEquivOfIsCompl D hD
    have ht (r : R) : tr C r = tr D r := by
      have he := htr r
      rw [tr_iso i, tr_iso j, tr_prod, tr_prod, tr_iso e] at he
      exact add_left_cancel he
    have hdim : finrank ℂ C ≤ n := by
      have hi := (i.restrictScalars ℂ).finrank_eq
      rw [finrank_prod] at hi
      have hp : 0 < finrank ℂ A := finrank_pos_iff.mpr hA
      omega
    obtain ⟨f⟩ := ih hdim ht
    exact ⟨i.symm.trans ((e.prodCongr f).trans j)⟩

end Modules

section Character
variable {G V W : Type} [Group G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
theorem trace_asModule (ρ : Representation ℂ G V) (r : ℂ[G]) :
    tr ρ.asModule r = LinearMap.trace ℂ V (ρ.asAlgebraHom r) := by
  have he : ρ.asModuleEquiv.conj (Algebra.lsmul ℂ ℂ ρ.asModule r) = ρ.asAlgebraHom r := by
    ext v
    change ρ.asModuleEquiv (r • ρ.asModuleEquiv.symm v) = _
    rw [ρ.asModuleEquiv_map_smul, ρ.asModuleEquiv.apply_symm_apply]
  rw [← he, LinearMap.trace_conj', tr]

theorem equiv_of_character (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation)
    (h : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  have ht (r : ℂ[G]) : tr ρ.asModule r = tr σ.asModule r := by
    rw [trace_asModule, trace_asModule]
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single g a =>
      simp only [Representation.asAlgebraHom_single, map_smul]
      exact congrArg (a • ·) (congrFun h g)
  have := (ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule).mp hρ
  have := (σ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule).mp hσ
  obtain ⟨e⟩ := module_equiv _ le_rfl ht
  let f := (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm e.toLinearMap
  exact ⟨f.ofBijective e.bijective⟩

end Character

section Unitary

open Matrix
open scoped InnerProductSpace

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]

theorem inner_unitary {U : Matrix I I ℂ} (hu : U ∈ unitary (Matrix I I ℂ)) (x y : I → ℂ) :
    (U *ᵥ y) ⬝ᵥ star (U *ᵥ x) = y ⬝ᵥ star x := by
  have ht : Uᴴ * U = 1 := hu.1
  rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ht, Matrix.one_mulVec, dotProduct_comm]

theorem semisimple_of_unitary (ρ : Representation ℂ G (I → ℂ))
    (h : ∀ g, Matrix.toLin'.symm (ρ g) ∈ unitary (Matrix I I ℂ)) :
    ρ.IsSemisimpleRepresentation := by
  let e : (I → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ I := (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm
  have hinner (g : G) (x y : I → ℂ) : inner ℂ (e (ρ g x)) (e (ρ g y)) = inner ℂ (e x) (e y) := by
    have hu := inner_unitary (h g) x y
    rw [← Matrix.toLin'_apply, ← Matrix.toLin'_apply, Matrix.toLin'.apply_symm_apply] at hu
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    exact hu
  constructor
  intro W
  let E := Submodule.orderIsoMapComap e
  let K := E W.toSubmodule
  let L : Subrepresentation ρ :=
    { toSubmodule := E.symm Kᗮ
      apply_mem_toSubmodule := by
        intro g y hy
        change e (ρ g y) ∈ Kᗮ
        change e y ∈ Kᗮ at hy
        rw [Submodule.mem_orthogonal] at hy ⊢
        rintro _ ⟨x,hx,rfl⟩
        have hz := hy (e (ρ g⁻¹ x)) ⟨_,W.apply_mem_toSubmodule g⁻¹ hx,rfl⟩
        rw [← hinner g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at hz
        exact hz }
  have hc : IsCompl W.toSubmodule L.toSubmodule := by
    apply (E.isCompl_iff).mpr
    change IsCompl K (E (E.symm Kᗮ))
    rw [E.apply_symm_apply]
    exact K.isCompl_orthogonal
  exact ⟨L, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩

end Unitary

end FourierSchur.CharacterIso

end
end

-- Primitives
section

/-! Appendix A. The network syntax has fixed wiring. Threshold testing is done in the
correctness proof only, never by the compiler. All results on wires are pointwise. -/

set_option autoImplicit false

namespace FourierSchur.Primitives

section Bennett

abbrev Bits := ℕ → Bool
abbrev Gate := ℕ × ℕ

def nandAt (g : Gate) (x : Bits) : Bool := !(x g.1 && x g.2)

def push (b : Bool) (x : Bits) : Bits
  | 0 => b
  | i+1 => x i

def tail (x : Bits) : Bits := fun i => x (i+1)

theorem push_tail (x : Bits) : push (x 0) (tail x) = x := by
  funext i
  cases i <;> rfl

/-- A NAND list. Both addresses refer to the currently available wires, most recent
first. An input of finite width can be embedded in the stream by zero extension. -/
def eval : List Gate → Bits → Bits
  | [], x => x
  | g :: gs, x => eval gs (push (nandAt g x) x)

/-- Push/pop are static renamings of wires. The only change of bit values is an
X and a doubly controlled X (a CNOT when the two controls coincide). -/
def step (g : Gate) (s : Bits × Bits) : Bits × Bits :=
  (push (s.2 0 ^^ nandAt g s.1) s.1, tail s.2)

def unstep (g : Gate) (s : Bits × Bits) : Bits × Bits :=
  (tail s.1, push (s.1 0 ^^ nandAt g (tail s.1)) s.2)

theorem unstep_step (g : Gate) (s : Bits × Bits) : unstep g (step g s) = s := by
  change (s.1, push ((s.2 0 ^^ nandAt g s.1) ^^ nandAt g s.1) (tail s.2)) = s
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, push_tail]

theorem step_unstep (g : Gate) (s : Bits × Bits) : step g (unstep g s) = s := by
  change (push ((s.1 0 ^^ nandAt g (tail s.1)) ^^ nandAt g (tail s.1)) (tail s.1), s.2) = s
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, push_tail]

def compute : List Gate → Bits × Bits → Bits × Bits
  | [], s => s
  | g :: gs, s => compute gs (step g s)

def uncompute : List Gate → Bits × Bits → Bits × Bits
  | [], s => s
  | g :: gs, s => unstep g (uncompute gs s)

theorem uncompute_compute (p : List Gate) (s : Bits × Bits) :
    uncompute p (compute p s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons g gs ih => rw [compute, uncompute, ih, unstep_step]

theorem compute_uncompute (p : List Gate) (s : Bits × Bits) :
    compute p (uncompute p s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons g gs ih => rw [compute, uncompute, step_unstep, ih]

def blank : Bits := fun _ => false

theorem compute_blank (p : List Gate) (x : Bits) :
    compute p (x, blank) = (eval p x, blank) := by
  induction p generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [compute, eval]
    change compute gs (push (false ^^ nandAt g x) x, blank) = _
    rw [ih, Bool.false_xor]

/-- The middle copy consists of one CNOT per output. -/
def bennett {n : ℕ} (p : List Gate) (out : Fin n → ℕ) (x : Bits) (y : Fin n → Bool) (w : Bits) :
    (Bits × Bits) × (Fin n → Bool) :=
  let t := compute p (x, w)
  (uncompute p t, fun i => y i ^^ t.1 (out i))

theorem bennett_correct {n : ℕ} (p : List Gate) (out : Fin n → ℕ)
    (x : Bits) (y : Fin n → Bool) :
    bennett p out x y blank = ((x, blank), fun i => y i ^^ eval p x (out i)) := by
  unfold bennett
  dsimp only
  rw [uncompute_compute, compute_blank]

/-- Counts X, Toffoli, CNOT as elementary Boolean gates. -/
def bennettSize (p : List Gate) (n : ℕ) : ℕ := 2 * p.length + n + 2 * p.length

theorem bennett_linear (p : List Gate) (n : ℕ) :
    bennettSize p n ≤ 4 * (p.length + n) := by
  unfold bennettSize
  omega

def xorInto {ι : Type*} (f : (ι → Bool) → ι → Bool) (x y : ι → Bool) : ι → Bool :=
  fun i => y i ^^ f x i

/-- Copy f, swap registers, erase the old input with the inverse. -/
theorem bijection_in_place {ι : Type*} (f g : (ι → Bool) → ι → Bool)
    (hg : Function.LeftInverse g f) (x : ι → Bool) :
    let z := xorInto f x (fun _ => false)
    (z, xorInto g z x) = (f x, fun _ => false) := by
  have hz : xorInto f x (fun _ => false) = f x := by
    funext i
    simp [xorInto]
  dsimp only
  rw [hz]
  congr 1
  funext i
  simp [xorInto, hg x]

end Bennett

section Sorting

/-- Batcher odd-even merge network. Array arguments outside the indicated width
are ignored. The two parallel constructors split contiguous halves or parity lanes.
The final layer compares the pairs (1,2), (3,4), ..., (2n-3,2n-2). -/
inductive Net : ℕ → Type where
  | one : Net 1
  | cmp : Net 2
  | halves {n : ℕ} : Net n → Net n → Net (2*n)
  | lanes {n : ℕ} : Net n → Net n → Net (2*n)
  | last (n : ℕ) : Net (2*n)
  | seq {n : ℕ} : Net n → Net n → Net n

def Net.cost : {n : ℕ} → Net n → ℕ
  | _, .one => 0
  | _, .cmp => 1
  | _, .halves a b => a.cost + b.cost
  | _, .lanes a b => a.cost + b.cost
  | _, .last n => n-1
  | _, .seq a b => a.cost + b.cost

def width : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 * width k

theorem width_pow (k : ℕ) : width k = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [width, ih, pow_succ, mul_comm]

def merger : (k : ℕ) → Net (2 * width k)
  | 0 => .cmp
  | k+1 => .seq (.lanes (merger k) (merger k)) (.last (2 * width k))

def sorter : (k : ℕ) → Net (width k)
  | 0 => .one
  | k+1 => .seq (.halves (sorter k) (sorter k)) (merger k)

theorem merger_cost (k : ℕ) : (merger k).cost ≤ (k+1) * width k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [merger, Net.cost, width]
    have h : 2 * ((k+1) * width k) + 2 * width k = (k+1+1) * (2 * width k) := by ring
    omega

theorem sorter_cost (k : ℕ) : (sorter k).cost ≤ k^2 * width k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [sorter, Net.cost, width]
    have h := merger_cost k
    have h' : 2 * (k^2 * width k) + (k+1) * width k ≤ (k+1)^2 * (2 * width k) := by
      nlinarith [Nat.zero_le (k * width k)]
    omega

variable {α : Type*} [LinearOrder α]

def lastLayer (n : ℕ) (x : ℕ → α) (i : ℕ) : α :=
  if i = 0 ∨ i+1 = 2*n then x i else
  if i % 2 = 1 then min (x i) (x (i+1)) else max (x (i-1)) (x i)

def Net.run : {n : ℕ} → Net n → (ℕ → α) → ℕ → α
  | _, .one, x, i => x i
  | _, .cmp, x, i => if i = 0 then min (x 0) (x 1) else max (x 0) (x 1)
  | _, .halves (n := n) a b, x, i =>
    if i < n then a.run x i else b.run (fun j => x (n+j)) (i-n)
  | _, .lanes a b, x, i =>
    if i % 2 = 0 then a.run (fun j => x (2*j)) (i/2)
    else b.run (fun j => x (2*j+1)) (i/2)
  | _, .last n, x, i => lastLayer n x i
  | _, .seq a b, x, i => b.run (a.run x) i

def Prefix (n t : ℕ) (x : ℕ → α) (c : α) : Prop :=
  ∀ i, i < n → (x i ≤ c ↔ i < t)

/-- The even-indexed lane has zero, one or two more small entries than the odd lane.
A single fixed layer restores order. -/
theorem last_prefix (n a b : ℕ) (hab : b ≤ a) (hgap : a ≤ b+2) (ha : a ≤ n)
    (x : ℕ → α) (c : α)
    (he : Prefix n a (fun i => x (2*i)) c)
    (ho : Prefix n b (fun i => x (2*i+1)) c) :
    Prefix (2*n) (a+b) (lastLayer n x) c := by
  intro i hi
  simp only [Prefix] at he ho
  unfold lastLayer
  split
  · rename_i h
    rcases h with h | h
    · subst i
      rw [show x 0 ≤ c ↔ 0 < a from he 0 (by omega)]
      omega
    · have h' := ho (i/2) (by omega)
      rw [show 2*(i/2)+1 = i by omega] at h'
      rw [h']
      omega
  · split
    · have h₁ := ho (i/2) (by omega)
      have h₂ := he ((i+1)/2) (by omega)
      rw [show 2*(i/2)+1 = i by omega] at h₁
      rw [show 2*((i+1)/2) = i+1 by omega] at h₂
      rw [min_le_iff, h₁, h₂]
      omega
    · have h₁ := ho ((i-1)/2) (by omega)
      have h₂ := he (i/2) (by omega)
      rw [show 2*((i-1)/2)+1 = i-1 by omega] at h₁
      rw [show 2*(i/2) = i by omega] at h₂
      rw [max_le_iff, h₁, h₂]
      omega

theorem merger_prefix (k a b : ℕ) (ha : a ≤ width k) (hb : b ≤ width k)
    (x : ℕ → α) (c : α)
    (hl : Prefix (width k) a x c)
    (hr : Prefix (width k) b (fun i => x (width k + i)) c) :
    Prefix (2*width k) (a+b) ((merger k).run x) c := by
  induction k generalizing a b x with
  | zero =>
    simp only [width] at ha hb hl hr
    have h₀ := hl 0 (by decide)
    have h₁ : x 1 ≤ c ↔ 0 < b := hr 0 (by decide)
    intro i hi
    simp only [width] at hi
    simp only [merger, Net.run]
    split
    · rw [min_le_iff, h₀, h₁]
      omega
    · rw [max_le_iff, h₀, h₁]
      omega
  | succ k ih =>
    simp only [width, Prefix] at ha hb hl hr
    have even := ih ((a+1)/2) ((b+1)/2) (by omega) (by omega) (fun i => x (2*i))
      (by
        intro i hi
        rw [hl (2*i) (by omega)]
        omega)
      (by
        intro i hi
        dsimp only
        rw [show 2*(width k+i) = 2*width k+2*i by omega, hr _ (by omega)]
        omega)
    have odd := ih (a/2) (b/2) (by omega) (by omega) (fun i => x (2*i+1))
      (by
        intro i hi
        rw [hl (2*i+1) (by omega)]
        omega)
      (by
        intro i hi
        dsimp only
        rw [show 2*(width k+i)+1 = 2*width k+(2*i+1) by omega, hr _ (by omega)]
        omega)
    rw [show a+b = ((a+1)/2+(b+1)/2)+(a/2+b/2) by omega]
    simp only [merger, Net.run]
    apply last_prefix (2*width k) _ _ (by omega) (by omega) (by omega)
    · intro i hi
      simpa only [Net.run, show 2*i%2 = 0 by omega, if_true, show 2*i/2 = i by omega]
        using! even i hi
    · intro i hi
      simpa only [Net.run, show ¬(2*i+1)%2 = 0 by omega, if_false, show (2*i+1)/2 = i by omega]
        using! odd i hi

def lowCount (n : ℕ) (x : ℕ → α) (c : α) : ℕ :=
  ∑ i ∈ Finset.range n, if x i ≤ c then 1 else 0

theorem lowCount_add (n m : ℕ) (x : ℕ → α) (c : α) :
    lowCount (n+m) x c = lowCount n x c + lowCount m (fun i => x (n+i)) c := by
  unfold lowCount
  rw [Finset.sum_range_add]

theorem lowCount_le (n : ℕ) (x : ℕ → α) (c : α) : lowCount n x c ≤ n := by
  induction n with
  | zero => simp [lowCount]
  | succ n ih =>
    rw [lowCount_add]
    have h : lowCount 1 (fun i => x (n+i)) c ≤ 1 := by
      simp only [lowCount, Finset.sum_range_one]
      split <;> omega
    omega

/-- At every threshold, output positions below it form a prefix of exactly the
input count. This simultaneously certifies order and multiplicities. -/
theorem sorter_prefix (k : ℕ) (x : ℕ → α) (c : α) :
    Prefix (width k) (lowCount (width k) x c) ((sorter k).run x) c := by
  induction k generalizing x with
  | zero =>
    intro i hi
    have hi' : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    simp only [width, lowCount, sorter, Net.run, Finset.sum_range_one]
    split <;> simp_all
  | succ k ih =>
    have hc : lowCount (width (k+1)) x c =
        lowCount (width k) x c + lowCount (width k) (fun i => x (width k+i)) c := by
      rw [width, two_mul, lowCount_add]
    rw [hc]
    simp only [sorter, Net.run]
    apply merger_prefix k _ _ (lowCount_le _ _ _) (lowCount_le _ _ _)
    · intro i hi
      simpa only [Net.run, if_pos hi] using ih x i hi
    · intro i hi
      simpa only [Net.run, if_neg (show ¬width k + i < width k by omega), Nat.add_sub_cancel_left]
        using ih (fun j => x (width k+j)) i hi

theorem sorter_ordered (k : ℕ) (x : ℕ → α) (i j : ℕ) (h : i ≤ j) (hj : j < width k) :
    (sorter k).run x i ≤ (sorter k).run x j := by
  have hp := sorter_prefix k x ((sorter k).run x j)
  exact (hp i (by omega)).mpr (lt_of_le_of_lt h ((hp j hj).mp le_rfl))

def pad (m : ℕ) (x : ℕ → α) (i : ℕ) : WithTop α := if i < m then ↑(x i) else ⊤

theorem width_clog (m : ℕ) : m ≤ width (Nat.clog 2 m) := by
  rw [width_pow]
  exact Nat.le_pow_clog (by decide) m

theorem width_clog_lt (m : ℕ) (hm : 1 < m) : width (Nat.clog 2 m) < 2*m := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hm
  have h' := Nat.clog_pos (b := 2) (by decide) hm
  rw [width_pow, ← Nat.succ_pred_eq_of_pos h', pow_succ]
  omega

theorem pad_count (m : ℕ) (x : ℕ → α) (c : α) :
    lowCount (width (Nat.clog 2 m)) (pad m x) (↑c : WithTop α) = lowCount m x c := by
  have h := width_clog m
  rw [← Nat.add_sub_of_le h, lowCount_add]
  have hzero (r : ℕ) : lowCount r (fun i => pad m x (m+i)) (↑c : WithTop α) = 0 := by
    simp [lowCount, pad]
  rw [hzero, add_zero]
  unfold lowCount
  apply Finset.sum_congr rfl
  intro i hi
  simp [pad, Finset.mem_range.mp hi]

theorem sorting_network (m : ℕ) (hm : 1 < m) :
    let t := sorter (Nat.clog 2 m)
    t.cost ≤ 2*m*(Nat.clog 2 m)^2 ∧
    ∀ (x : ℕ → α) (c : α) (i : ℕ), i < m →
      (t.run (pad m x) i ≤ (↑c : WithTop α) ↔ i < lowCount m x c) := by
  dsimp only
  constructor
  · apply (sorter_cost _).trans
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (width_clog_lt m hm).le
  · intro x c i hi
    rw [← pad_count]
    exact sorter_prefix _ _ _ i (hi.trans_le (width_clog m))

end Sorting

section Routing

abbrev LogBits (n : ℕ) := Fin n → Bool

def joinBits {n m : ℕ} (u : LogBits n) (v : LogBits m) : LogBits (n+m) :=
  fun i => if h : i.val < n then u ⟨i, h⟩ else v ⟨i-n, by omega⟩

def leftBits {n m : ℕ} (w : LogBits (n+m)) : LogBits n :=
  fun i => w ⟨i, by omega⟩

def rightBits {n m : ℕ} (w : LogBits (n+m)) : LogBits m :=
  fun i => w ⟨n+i.val, by omega⟩

@[simp] theorem left_join {n m : ℕ} (u : LogBits n) (v : LogBits m) :
    leftBits (joinBits u v) = u := by
  funext i
  simp [leftBits, joinBits]

@[simp] theorem right_join {n m : ℕ} (u : LogBits n) (v : LogBits m) :
    rightBits (joinBits u v) = v := by
  funext i
  simp [rightBits, joinBits]

variable {α : Type*} [LinearOrder α]

/-- One retained bit per comparator, including parallel stages. -/
def Net.trace : {n : ℕ} → (t : Net n) → (ℕ → α) → LogBits t.cost
  | _, .one, _ => fun _ => false
  | _, .cmp, x => fun _ => decide (x 1 < x 0)
  | _, .halves (n := n) a b, x =>
    joinBits (a.trace x) (b.trace fun j => x (n+j))
  | _, .lanes a b, x =>
    joinBits (a.trace fun j => x (2*j)) (b.trace fun j => x (2*j+1))
  | _, .last _, x => fun j => decide (x (2*j.val+2) < x (2*j.val+1))
  | _, .seq a b, x => joinBits (a.trace x) (b.trace (a.run x))

/-- The backward network also works on a payload type independent of the keys. -/
def undoLast {β : Type*} (n : ℕ) (w : LogBits (n-1)) (y : ℕ → β) (i : ℕ) : β :=
  if h : 0 < i ∧ i+1 < 2*n then
    if w ⟨(i-1)/2, by omega⟩ then
      if i%2 = 1 then y (i+1) else y (i-1)
    else y i
  else y i

def Net.undo {β : Type*} : {n : ℕ} → (t : Net n) → LogBits t.cost → (ℕ → β) → ℕ → β
  | _, .one, _, y, i => y i
  | _, .cmp, w, y, i => if w ⟨0, by exact Nat.zero_lt_one⟩ then y (1-i) else y i
  | _, .halves (n := n) a b, w, y, i =>
    if i < n then a.undo (leftBits w) y i
    else b.undo (rightBits w) (fun j => y (n+j)) (i-n)
  | _, .lanes a b, w, y, i =>
    if i%2 = 0 then a.undo (leftBits w) (fun j => y (2*j)) (i/2)
    else b.undo (rightBits w) (fun j => y (2*j+1)) (i/2)
  | _, .last n, w, y, i => undoLast n w y i
  | _, .seq a b, w, y, i => a.undo (leftBits w) (b.undo (rightBits w) y) i

theorem undoLast_correct (n : ℕ) (x y : ℕ → α)
    (h : ∀ j, j < 2*n → y j = lastLayer n x j) (i : ℕ) (hi : i < 2*n) :
    undoLast n (fun j => decide (x (2*j.val+2) < x (2*j.val+1))) y i = x i := by
  unfold undoLast
  split
  · rename_i hh
    by_cases hp : i%2 = 1
    · simp only [show 2*((i-1)/2)+2 = i+1 by omega, show 2*((i-1)/2)+1 = i by omega,
        hp, if_true, decide_eq_true_eq, h i hi, h (i+1) hh.2, lastLayer,
        if_neg (show ¬(i = 0 ∨ i+1 = 2*n) by omega),
        if_neg (show ¬(i+1 = 0 ∨ i+1+1 = 2*n) by omega), if_neg (show ¬(i+1)%2 = 1 by omega),
        Nat.add_sub_cancel]
      split
      · rename_i hx
        exact max_eq_left hx.le
      · rename_i hx
        exact min_eq_left (le_of_not_gt hx)
    · simp only [show 2*((i-1)/2)+2 = i by omega, show 2*((i-1)/2)+1 = i-1 by omega,
        hp, if_false, decide_eq_true_eq, h i hi, h (i-1) (by omega), lastLayer,
        if_neg (show ¬(i = 0 ∨ i+1 = 2*n) by omega),
        if_neg (show ¬(i-1 = 0 ∨ i = 2*n) by omega), if_pos (show (i-1)%2 = 1 by omega),
        show i-1+1 = i by omega]
      split
      · rename_i hx
        exact min_eq_right hx.le
      · rename_i hx
        exact max_eq_right (le_of_not_gt hx)
  · rw [h i hi, lastLayer, if_pos (by omega)]

theorem undo_on_range {n : ℕ} (t : Net n) (x y : ℕ → α)
    (h : ∀ j, j < n → y j = t.run x j) (i : ℕ) (hi : i < n) :
    t.undo (t.trace x) y i = x i := by
  induction t generalizing x y i with
  | one => exact h i hi
  | cmp =>
    have h₀ := h 0 (by decide)
    have h₁ := h 1 (by decide)
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> by_cases hx : x 1 < x 0
    all_goals
      first
      | simp [Net.undo, Net.trace, Net.run, h₀, h₁, hx, min_eq_right hx.le, max_eq_left hx.le]
      | simp [Net.undo, Net.trace, Net.run, h₀, h₁, hx, min_eq_left (le_of_not_gt hx),
          max_eq_right (le_of_not_gt hx)]
  | @halves n a b ia ib =>
    simp only [Net.undo, Net.trace, left_join, right_join]
    split
    · rename_i hi'
      refine ia x y ?_ i hi'
      intro j hj
      rw [h _ (by omega), Net.run, if_pos hj]
    · have g := ib (fun j => x (n+j)) (fun j => y (n+j))
        (by
          intro j hj
          rw [h _ (by omega), Net.run, if_neg (by omega), Nat.add_sub_cancel_left]) (i-n) (by omega)
      rw [g, Nat.add_sub_of_le (by omega)]
  | @lanes n a b ia ib =>
    simp only [Net.undo, Net.trace, left_join, right_join]
    split
    · have g := ia (fun j => x (2*j)) (fun j => y (2*j))
        (by
          intro j hj
          rw [h _ (by omega), Net.run, if_pos (by omega), show 2*j/2 = j by omega]) (i/2) (by omega)
      rw [g, show 2*(i/2) = i by omega]
    · have g := ib (fun j => x (2*j+1)) (fun j => y (2*j+1))
        (by
          intro j hj
          rw [h _ (by omega), Net.run, if_neg (by omega), show (2*j+1)/2 = j by omega]) (i/2) (by omega)
      rw [g, show 2*(i/2)+1 = i by omega]
  | last n => exact undoLast_correct n x y h i hi
  | seq a b ia ib =>
    simp only [Net.undo, Net.trace, left_join, right_join]
    exact ia x _ (ib (a.run x) y h) i hi

theorem reverse_routing {n : ℕ} (t : Net n) (x : ℕ → α) (i : ℕ) (hi : i < n) :
    t.undo (t.trace x) (t.run x) i = x i :=
  undo_on_range t x _ (fun _ _ => rfl) i hi

end Routing

section Schedules

def mark {α : Type*} (x : ℕ → α) (i : ℕ) : α ×ₗ ℕ := toLex (x i, i)

/-- A stable tie break. In the sorted list of tagged keys, the original index
of an earlier record with equal key cannot be larger. -/
theorem stable_ties {α : Type*} [LinearOrder α] (m : ℕ) (x : ℕ → α) (i j a b : ℕ)
    (hij : i ≤ j) (hj : j < m)
    (hi : (sorter (Nat.clog 2 m)).run (pad m (mark x)) i = ↑(mark x a))
    (hj' : (sorter (Nat.clog 2 m)).run (pad m (mark x)) j = ↑(mark x b))
    (he : x a = x b) : a ≤ b := by
  have h := sorter_ordered (Nat.clog 2 m) (pad m (mark x)) i j hij (hj.trans_le (width_clog m))
  rw [hi, hj', WithTop.coe_le_coe, mark, mark, Prod.Lex.toLex_le_toLex] at h
  simpa [he] using h

/-- One forward and one reverse operation per comparator, each given a linear
cost budget in payload bits plus the bits of the position tag. -/
theorem reversible_cost (m a C : ℕ) (hm : 1 < m) :
    2 * (sorter (Nat.clog 2 m)).cost * (C * (a + Nat.clog 2 m)) ≤
      4*C*m*(a + Nat.clog 2 m)*(Nat.clog 2 m)^2 := by
  have h := (sorting_network (α := ℕ) m hm).1
  calc
    _ ≤ 2 * (2*m*(Nat.clog 2 m)^2) * (C * (a+Nat.clog 2 m)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

def inBin (u n : ℕ) : Bool := decide (u < 2*n ∧ n ≤ u)

theorem assigned_bin (n m : ℕ) (hn : 0 < n) (hm : n ≤ m) :
    inBin (2^Nat.clog 2 n) n = true ∧ Nat.clog 2 n ≤ Nat.clog 2 m := by
  refine ⟨?_, Nat.clog_mono_right _ hm⟩
  simp only [inBin, decide_eq_true_eq]
  refine ⟨?_, Nat.le_pow_clog (by decide) _⟩
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with h | h
  · subst n
    simp
  · rw [← width_pow]
    exact width_clog_lt n h

theorem bin_mass (u : ℕ) (ns : List ℕ) :
    (ns.filter (inBin u)).length * u ≤ 2 * ns.sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    by_cases hn : inBin u n = true
    · simp only [List.filter_cons, hn, if_true, List.length_cons, Nat.succ_mul, List.sum_cons]
      simp only [inBin, decide_eq_true_eq] at hn
      omega
    · simp only [List.filter_cons, if_neg hn, List.sum_cons]
      omega

theorem bin_slots (u m : ℕ) (hu : 0 < u) (ns : List ℕ) (hm : ns.sum ≤ m) :
    (ns.filter (inBin u)).length ≤ 2*m/u := by
  rw [Nat.le_div_iff_mul_le hu]
  exact (bin_mass u ns).trans (Nat.mul_le_mul_left _ hm)

def reserved (m k : ℕ) : ℕ := 2*m/2^k * 2^k

theorem reserved_per_bin (m k : ℕ) : reserved m k ≤ 2*m := Nat.div_mul_le_self _ _

theorem reserved_sum (m s : ℕ) :
    (∑ k ∈ Finset.range s, reserved m k) ≤ 2*m*s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ]
    exact Nat.add_le_add ih (reserved_per_bin m s)

theorem dyadic_schedule (m : ℕ) (ns : List ℕ) (hm : ns.sum ≤ m) :
    (∀ k : ℕ, (ns.filter (inBin (2^k))).length ≤ 2*m/2^k) ∧
    (∑ k ∈ Finset.range (Nat.clog 2 m + 1), reserved m k) ≤ 2*m*(Nat.clog 2 m + 1) := by
  exact ⟨fun k => bin_slots _ _ (Nat.pow_pos (by decide)) ns hm, reserved_sum _ _⟩

end Schedules

section Dyadic

/-- For nonnegative dyadics a/2^p and b/2^p, the p-fractional-bit quotient is
q/2^p. The error guarantee below is written after clearing denominators. -/
def divDigits (a b p : ℕ) : ℕ := a*2^p/b

theorem div_digits_bound (a b p : ℕ) (hb : 1 ≤ b) :
    divDigits a b p * b ≤ a*2^p ∧ a*2^p < (divDigits a b p + 1) * b := by
  unfold divDigits
  exact ⟨Nat.div_mul_le_self _ _, Nat.div_lt_iff_lt_mul hb |>.mp (Nat.lt_succ_self _)⟩

theorem div_output_bits (a b p : ℕ) (ha : a < 2^p) : divDigits a b p < 2^(p+p) := by
  unfold divDigits
  rw [pow_add]
  exact (Nat.div_le_self _ _).trans_lt (Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide)))

/-- The true square root of a/2^p lies in [q/2^p, (q+1)/2^p). -/
def sqrtDigits (a p : ℕ) : ℕ := Nat.sqrt (a*2^p)

theorem sqrt_digits_bound (a p : ℕ) :
    sqrtDigits a p ^ 2 ≤ a*2^p ∧ a*2^p < (sqrtDigits a p + 1)^2 :=
  Nat.eq_sqrt'.mp rfl

theorem sqrt_output_bits (a p : ℕ) (ha : a < 2^p) : sqrtDigits a p < 2^p := by
  apply Nat.sqrt_lt.mpr
  exact Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide))

/-- Binary-search invariant. All quantities are integers after scaling.
An odd candidate is selected precisely when it still satisfies the test. -/
def refineDigit (valid : ℕ → Bool) (q : ℕ) : ℕ :=
  if valid (2*q+1) then 2*q+1 else 2*q

def digits (valid : ℕ → Bool) (s : ℕ) : ℕ :=
  match s with
  | 0 => 0
  | n+1 => refineDigit valid (digits (fun i => valid (2*i)) n)

theorem digits_exact (valid : ℕ → Bool) (s q : ℕ) (hq : q < 2^s)
    (hv : ∀ i, valid i = true ↔ i ≤ q) : digits valid s = q := by
  induction s generalizing q valid with
  | zero => rw [digits]; simp only [pow_zero] at hq; omega
  | succ s ih =>
    rw [pow_succ] at hq
    have hr := ih (fun i => valid (2*i)) (q/2) (by omega) (by
      intro i
      rw [hv]
      omega)
    rw [digits, hr, refineDigit, if_congr (hv _) rfl rfl]
    split <;> omega

theorem div_by_digits (a b p : ℕ) (ha : a < 2^p) (hb : 1 ≤ b) :
    digits (fun q => decide (q*b ≤ a*2^p)) (p+p) = divDigits a b p := by
  apply digits_exact _ _ _ (div_output_bits a b p ha)
  intro i
  simp only [decide_eq_true_eq, divDigits, Nat.le_div_iff_mul_le hb]

theorem sqrt_by_digits (a p : ℕ) (ha : a < 2^p) :
    digits (fun q => decide (q^2 ≤ a*2^p)) p = sqrtDigits a p := by
  apply digits_exact _ _ _ (sqrt_output_bits a p ha)
  intro i
  simp only [decide_eq_true_eq, sqrtDigits, Nat.le_sqrt']

end Dyadic

section Controls

/-- On each of the four control sectors, three singly controlled target operations
and two CNOTs realize a doubly controlled operation exactly. The equalities are
equalities of maps, so they also constrain the phase. -/
def controlled {β : Type*} (v : β → β) (bit : Bool) (x : β) : β := if bit then v x else x

def doubleControl {β : Type*} (v w : β → β) (a b : Bool) (x : β) : Bool × Bool × β :=
  let y := controlled v b x
  let c := b ^^ a
  let z := controlled w c y
  (a, c ^^ a, controlled v a z)

theorem double_control_exact {β : Type*} (u v w : β → β) (hwv : Function.LeftInverse w v)
    (hvw : Function.RightInverse w v) (hsq : ∀ x, v (v x) = u x)
    (a b : Bool) (x : β) :
    doubleControl v w a b x = (a, b, controlled u (a && b) x) := by
  cases a <;> cases b <;> simp [doubleControl, controlled, hwv x, hvw x, hsq]

/-- Each pair is a retained bit and its fixed angle. Signed weights are allowed. -/
def angle {R : Type*} [AddMonoid R] : List (Bool × R) → R
  | [] => 0
  | (b, t) :: rest => (if b then t else 0) + angle rest

def controlledRotations {R β : Type*} (rot : R → β → β) : List (Bool × R) → β → β
  | [], x => x
  | (b, t) :: rest, x => controlled (rot t) b (controlledRotations rot rest x)

theorem rotations_exact {R β : Type*} [AddMonoid R] (rot : R → β → β)
    (hzero : ∀ x, rot 0 x = x) (hadd : ∀ a b x, rot (a+b) x = rot a (rot b x))
    (ts : List (Bool × R)) (x : β) : controlledRotations rot ts x = rot (angle ts) x := by
  induction ts with
  | nil => exact (hzero x).symm
  | cons t ts ih =>
    rcases t with ⟨b,t⟩
    cases b <;> simp [angle, controlledRotations, ih, controlled, hadd]

/-- Square root of X and its inverse, evaluated on the two amplitudes of the target. -/
noncomputable def rootX (z : ℂ × ℂ) : ℂ × ℂ :=
  (((1 + Complex.I) * z.1 + (1 - Complex.I) * z.2)/2,
   ((1 - Complex.I) * z.1 + (1 + Complex.I) * z.2)/2)

noncomputable def invRootX (z : ℂ × ℂ) : ℂ × ℂ :=
  (((1 - Complex.I) * z.1 + (1 + Complex.I) * z.2)/2,
   ((1 + Complex.I) * z.1 + (1 - Complex.I) * z.2)/2)

theorem rootX_sq (z : ℂ × ℂ) : rootX (rootX z) = z.swap := by
  apply Prod.ext <;> simp only [rootX, Prod.fst_swap, Prod.snd_swap] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem invRootX_left : Function.LeftInverse invRootX rootX := by
  intro z
  exact congrArg Prod.swap (rootX_sq z)

theorem invRootX_right : Function.RightInverse invRootX rootX := by
  intro z
  apply Prod.ext <;> simp only [rootX, invRootX] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem rootX_inner (z w : ℂ × ℂ) :
    star (rootX z).1 * (rootX w).1 + star (rootX z).2 * (rootX w).2 =
      star z.1 * w.1 + star z.2 * w.2 := by
  simp [rootX]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem toffoli_exact (a b : Bool) (z : ℂ × ℂ) :
    doubleControl rootX invRootX a b z = (a, b, if a && b then z.swap else z) :=
  double_control_exact Prod.swap rootX invRootX invRootX_left invRootX_right rootX_sq a b z

/-- Upper bound obtained by charging six elementary gates for every NAND update. -/
theorem bennett_qubit_budget (p : List Gate) (n : ℕ) :
    6 * p.length + n + 6 * p.length ≤ 12 * (p.length + n) := by
  omega

end Controls

section BitComparison

/-- Read little-endian wires and compare by propagating a one-bit result from
less significant to more significant positions. -/
def bitVal (b : Bool) : ℕ := if b then 1 else 0

def wordVal (x : Bits) : ℕ → ℕ
  | 0 => 0
  | n+1 => wordVal x n + 2^n * bitVal (x n)

def ltStep (a b carry : Bool) : Bool :=
  (!a && b) || ((!(a ^^ b)) && carry)

def ltBits (x y : Bits) : ℕ → Bool
  | 0 => false
  | n+1 => ltStep (x n) (y n) (ltBits x y n)

theorem word_lt (x : Bits) (n : ℕ) : wordVal x n < 2^n := by
  induction n with
  | zero => simp [wordVal]
  | succ n ih =>
    rw [wordVal, pow_succ]
    cases he : x n <;> simp [bitVal] <;> omega

theorem comparison_exact (x y : Bits) (n : ℕ) :
    ltBits x y n = true ↔ wordVal x n < wordVal y n := by
  induction n with
  | zero => simp [ltBits, wordVal]
  | succ n ih =>
    have hx := word_lt x n
    have hy := word_lt y n
    rw [ltBits, wordVal, wordVal]
    cases he : x n <;> cases hf : y n <;> simp [ltStep, bitVal, ih] <;> omega

/-- Controlled exchange on one bit with two CNOTs and one Toffoli. -/
def fredkin (c a b : Bool) : Bool × Bool :=
  let t := a ^^ b
  let s := a ^^ (c && t)
  (s, s ^^ t)

theorem fredkin_exact (c a b : Bool) : fredkin c a b = if c then (b,a) else (a,b) := by
  cases c <;> cases a <;> cases b <;> rfl

def compSwap (x y : Bits) (n : ℕ) : Bool × (ℕ → Bool × Bool) :=
  let c := ltBits y x n
  (c, fun i => fredkin c (x i) (y i))

theorem compSwap_exact (x y : Bits) (n : ℕ) :
    compSwap x y n = if wordVal y n < wordVal x n
      then (true, fun i => (y i, x i)) else (false, fun i => (x i, y i)) := by
  unfold compSwap
  dsimp only
  by_cases h : wordVal y n < wordVal x n
  · simp [h, (comparison_exact y x n).2 h, fredkin_exact]
  · have h' : ltBits y x n = false := Bool.eq_false_iff.mpr (mt (comparison_exact y x n).mp h)
    simp [h, h', fredkin_exact]

/-- Segmented scan. An aggregate records whether its block contains a reset
and the sum since the last reset. -/
def segCombine {R : Type*} [AddMonoid R] (a b : Bool × R) : Bool × R :=
  (a.1 || b.1, if b.1 then b.2 else a.2 + b.2)

theorem segCombine_assoc {R : Type*} [AddMonoid R] (a b c : Bool × R) :
    segCombine (segCombine a b) c = segCombine a (segCombine b c) := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  rcases c with ⟨c,z⟩
  cases a <;> cases b <;> cases c <;> simp [segCombine, add_assoc]

def segTotal {R : Type*} [AddMonoid R] (xs : List (Bool × R)) : Bool × R :=
  xs.foldr segCombine (false,0)

theorem segTotal_append {R : Type*} [AddMonoid R] (xs ys : List (Bool × R)) :
    segTotal (xs ++ ys) = segCombine (segTotal xs) (segTotal ys) := by
  induction xs with
  | nil => simp [segTotal, segCombine]
  | cons x xs ih =>
    change segCombine x (segTotal (xs ++ ys)) = segCombine (segCombine x (segTotal xs)) (segTotal ys)
    rw [ih, segCombine_assoc]

theorem segTotal_suffix {R : Type*} [AddMonoid R] (xs : List (Bool × R)) (y : R) (zs : List R) :
    segTotal (xs ++ (true,y) :: zs.map (fun z => (false,z))) = (true, y + zs.sum) := by
  have hz : segTotal (zs.map (fun z => (false,z))) = (false,zs.sum) := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      change segCombine (false,z) (segTotal (zs.map (fun z => (false,z)))) = _
      simp [ih, segCombine]
  rw [segTotal_append]
  change segCombine (segTotal xs) (segCombine (true,y) (segTotal (zs.map (fun z => (false,z))))) = _
  simp [hz, segCombine]

end BitComparison

section Elementary
noncomputable section

/-- A finite Taylor polynomial valid also for inputs whose size grows with
precision. The choice m = p + 1 + 2*s^2 suffices when the norm is at most s. -/
def expPoly (z : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m+m), z ^ j / j.factorial

theorem exp_digits (z : ℂ) (p m : ℕ) (hp : p+1 ≤ m) (hm : 2*‖z‖^2 ≤ m) :
    ‖Complex.exp z - expPoly z m‖ ≤ 1/(2:ℝ)^p := by
  have hz : ‖z‖ / (↑(m+m+1 : ℕ) : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [sq_nonneg (‖z‖ - 1/2)]
  have hb : (m+1)^m ≤ (m+m).factorial := by
    calc
      _ ≤ m.factorial * (m+1)^m :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  have hpow : ‖z‖^(m+m) * (2:ℝ)^(p+1) ≤ ((m+m).factorial : ℝ) := by
    calc
      _ ≤ ‖z‖^(m+m) * (2:ℝ)^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hp) (by positivity)
      _ = (2*‖z‖^2)^m := by rw [mul_pow, ← pow_mul, two_mul, mul_comm]
      _ ≤ ((m:ℝ)+1)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ ((m+m).factorial : ℝ) := by exact_mod_cast hb
  apply (Complex.exp_bound' (n := m+m) hz).trans
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [pow_succ] at hpow
  linarith

theorem exp_sin_cos_digits (x : ℝ) (p s : ℕ) (hx : |x| ≤ s) :
    let m := p+1+2*s^2
    |Real.exp x - (expPoly x m).re| ≤ 1/(2:ℝ)^p ∧
    |Real.sin x - (expPoly (x*Complex.I) m).im| ≤ 1/(2:ℝ)^p ∧
    |Real.cos x - (expPoly (x*Complex.I) m).re| ≤ 1/(2:ℝ)^p := by
  let m := p+1+2*s^2
  have hm : 2*|x|^2 ≤ (m:ℝ) := by
    dsimp [m]
    push_cast
    nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2]
  have h := exp_digits x p m (by dsimp [m]; omega) (by simpa using hm)
  have hi := exp_digits (x*Complex.I) p m (by dsimp [m]; omega) (by simpa using hm)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Complex.sub_re, Complex.exp_ofReal_re] using (Complex.abs_re_le_norm _).trans h
  · simpa only [Complex.sub_im, Complex.exp_ofReal_mul_I_im] using (Complex.abs_im_le_norm _).trans hi
  · simpa only [Complex.sub_re, Complex.exp_ofReal_mul_I_re] using (Complex.abs_re_le_norm _).trans hi

def logPoly (y : ℝ) (p : ℕ) : ℝ :=
  -(∑ i ∈ Finset.range p, (1-y) ^ (i+1) / (i+1 : ℝ))

theorem log_digits (y : ℝ) (p : ℕ) (hy : 1/2 ≤ y) (hy' : y ≤ 1) :
    |Real.log y - logPoly y p| ≤ 1/(2:ℝ)^p := by
  have h : |1-y| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
  have h' := Real.abs_log_sub_add_sum_range_le (show |1-y| < 1 by linarith) p
  rw [sub_sub_cancel] at h'
  unfold logPoly
  rw [sub_neg_eq_add, add_comm (Real.log _)]
  apply h'.trans
  calc
    _ ≤ (1/2 : ℝ)^(p+1) / (1/2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) h _)
        (by norm_num) (by linarith)
    _ = _ := by rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num), one_div_pow]

def scaledLogPoly (y : ℝ) (p k : ℕ) : ℝ :=
  logPoly y (p+k) + k * logPoly (1/2) (p+k)

/-- Binary scaling into [1/2,1] with at most one guard bit per shift. -/
theorem scaled_log_digits (y : ℝ) (p k : ℕ) (hy : 1/2 ≤ y) (hy' : y ≤ 1) :
    |Real.log (y/(2:ℝ)^k) - scaledLogPoly y p k| ≤ 1/(2:ℝ)^p := by
  have h₁ := log_digits y (p+k) hy hy'
  have h₂ := log_digits (1/2) (p+k) le_rfl (by norm_num)
  have h₃ : (1:ℝ) + k ≤ 2^k := by
    have h : 1+k ≤ 2^k := by have := k.lt_two_pow_self; omega
    exact_mod_cast h
  rw [div_eq_mul_one_div, ← one_div_pow, Real.log_mul (by linarith) (by positivity),
    Real.log_pow, scaledLogPoly]
  rw [show Real.log y + (k:ℝ) * Real.log (1/2) -
        (logPoly y (p+k) + k * logPoly (1/2) (p+k)) =
        (Real.log y - logPoly y (p+k)) + k * (Real.log (1/2) - logPoly (1/2) (p+k)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, Nat.abs_cast]
  calc
    _ ≤ 1/(2:ℝ)^(p+k) + k * (1/(2:ℝ)^(p+k)) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = (1+k : ℝ) / (2:ℝ)^(p+k) := by ring
    _ ≤ (2:ℝ)^k / 2^(p+k) := div_le_div_of_nonneg_right h₃ (by positivity)
    _ = _ := by rw [pow_add]; field_simp

end
end Elementary

section Arctan
noncomputable section

def atanTerm (x : ℝ) (n : ℕ) : ℝ := x^(2*n+1) / ↑(2*n+1 : ℕ)
def atanPoly (x : ℝ) (p : ℕ) : ℝ := ∑ i ∈ Finset.range p, (-1)^i * atanTerm x i

theorem atan_digits (x : ℝ) (p : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |Real.arctan x - atanPoly x p| ≤ 1/(2:ℝ)^p := by
  have hm : Antitone (atanTerm x) := by
    intro i j hij
    unfold atanTerm
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one hx (by linarith) (by omega)
    · exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
  have hs : HasSum (fun i => (-1:ℝ)^i * atanTerm x i) (Real.arctan x) := by
    simpa only [atanTerm, mul_div_assoc] using
      Real.hasSum_arctan (show ‖x‖ < 1 by rw [Real.norm_of_nonneg hx]; linarith)
  have hat : Summable (atanTerm x) := by
    have h := hs.summable.norm
    change Summable (fun n => x^(2*n+1) / ↑(2*n+1 : ℕ))
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_nonneg hx, atanTerm,
      Nat.abs_cast, abs_neg, abs_one, one_pow, one_mul] using h
  rw [← hs.tsum_eq, atanPoly]
  apply (alternating_series_error_bound _ hm hat p).trans
  unfold atanTerm
  calc
    _ ≤ x^(2*p+1) := div_le_self (by positivity) (by norm_cast; omega)
    _ ≤ (1/2 : ℝ)^p :=
      (pow_le_pow_of_le_one hx (by linarith) (show p ≤ 2*p+1 by omega)).trans
        (pow_le_pow_left₀ hx hx' _)
    _ = _ := one_div_pow _ _

def remAngle (x : ℝ) : ℝ := (x-1/2)/(1+x/2)

theorem remAngle_bounds (x : ℝ) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    0 ≤ remAngle x ∧ remAngle x ≤ 1/2 ∧
    Real.arctan x = Real.arctan (1/2) + Real.arctan (remAngle x) := by
  have h : 0 < 1+x/2 := by linarith
  have h₁ : 0 ≤ remAngle x := div_nonneg (by linarith) h.le
  have h₂ : remAngle x ≤ 1/2 := (div_le_iff₀ h).mpr (by linarith)
  refine ⟨h₁, h₂, ?_⟩
  rw [Real.arctan_add (show (1/2) * remAngle x < 1 by linarith)]
  congr 1
  apply (eq_div_iff (show 1 - 1/2 * remAngle x ≠ 0 by linarith)).mpr
  unfold remAngle
  field_simp
  ring

def atanUnit (x : ℝ) (p : ℕ) : ℝ :=
  if x ≤ 1/2 then atanPoly x p
  else atanPoly (1/2) (p+1) + atanPoly (remAngle x) (p+1)

theorem atan_unit_digits (x : ℝ) (p : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |Real.arctan x - atanUnit x p| ≤ 1/(2:ℝ)^p := by
  unfold atanUnit
  split
  · exact atan_digits _ _ hx (by assumption)
  · obtain ⟨h₁, h₂, h₃⟩ := remAngle_bounds x (by linarith) hx'
    rw [h₃, add_sub_add_comm]
    apply (abs_add_le _ _).trans
    apply (add_le_add (atan_digits _ _ (by norm_num) le_rfl) (atan_digits _ _ h₁ h₂)).trans
    rw [pow_succ]
    field_simp
    linarith

def atanPos (x : ℝ) (p : ℕ) : ℝ :=
  if x ≤ 1 then atanUnit x p
  else 2 * atanUnit 1 (p+2) - atanUnit x⁻¹ (p+1)

theorem atan_pos_digits (x : ℝ) (p : ℕ) (hx : 0 ≤ x) :
    |Real.arctan x - atanPos x p| ≤ 1/(2:ℝ)^p := by
  unfold atanPos
  split
  · exact atan_unit_digits _ _ hx (by assumption)
  · have h := Real.arctan_inv_of_pos (show 0 < x by linarith)
    have h₁ := abs_le.mp (atan_unit_digits 1 (p+2) (by norm_num) le_rfl)
    have h₂ := abs_le.mp (atan_unit_digits x⁻¹ (p+1) (by positivity)
      (inv_le_one_of_one_le₀ (by linarith)))
    have hr₁ : 1/(2:ℝ)^(p+2) = (1/2^p)/4 := by rw [pow_add]; ring
    have hr₂ : 1/(2:ℝ)^(p+1) = (1/2^p)/2 := by rw [pow_succ]; ring
    rw [hr₁, Real.arctan_one] at h₁
    rw [hr₂, h] at h₂
    rw [abs_le]
    constructor <;> linarith

def atanAll (x : ℝ) (p : ℕ) : ℝ := if 0 ≤ x then atanPos x p else -atanPos (-x) p

theorem atan_all_digits (x : ℝ) (p : ℕ) :
    |Real.arctan x - atanAll x p| ≤ 1/(2:ℝ)^p := by
  unfold atanAll
  split
  · exact atan_pos_digits _ _ (by assumption)
  · have h := atan_pos_digits (-x) p (by linarith)
    rw [Real.arctan_neg, show -Real.arctan x - atanPos (-x) p = -(Real.arctan x - -atanPos (-x) p) by ring,
      abs_neg] at h
    exact h

end
end Arctan

section SpectralControl

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A change of basis for an arbitrary unitary, obtained by simultaneously
diagonalizing its Hermitian real and imaginary parts. -/
theorem unitary_coordinates {n : ℕ} (U : E ≃ₗᵢ[ℂ] E) (hd : Module.finrank ℂ E = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ E) (z : Fin n → ℂ),
      (∀ i, ‖z i‖ = 1) ∧ ∀ x i, b.repr (U x) i = z i * b.repr x i := by
  classical
  let A := U.toLinearMap + U.symm.toLinearMap
  let B := Complex.I • (U.toLinearMap - U.symm.toLinearMap)
  have hA : A.IsSymmetric := by
    intro x y
    change ⟪U x + U.symm x, y⟫_ℂ = ⟪x, U y + U.symm y⟫_ℂ
    rw [inner_add_left, inner_add_right, U.inner_map_eq_flip, U.symm.inner_map_eq_flip]
    exact add_comm _ _
  have hB : B.IsSymmetric := by
    intro x y
    change ⟪Complex.I • (U x - U.symm x), y⟫_ℂ =
      ⟪x, Complex.I • (U y - U.symm y)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, U.inner_map_eq_flip,
      U.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, Complex.conj_I]
    ring
  have hc : Commute A B := by
    change A.comp B = B.comp A
    ext x
    change U (Complex.I • (U x - U.symm x)) + U.symm (Complex.I • (U x - U.symm x)) =
      Complex.I • (U (U x + U.symm x) - U.symm (U x + U.symm x))
    simp only [map_smul, map_sub, map_add, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply]
    module
  let J := Module.End.Eigenvalues B × Module.End.Eigenvalues A
  let f : J → ℂ × ℂ := fun j => (j.1.val,j.2.val)
  have hf : Function.Injective f := by
    intro i j h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  let V := fun j : J => Module.End.eigenspace A (f j).2 ⊓ Module.End.eigenspace B (f j).1
  have O : OrthogonalFamily ℂ (fun j => V j) (fun j => (V j).subtypeₗᵢ) :=
    (hA.orthogonalFamily_eigenspace_inf_eigenspace hB).comp hf
  have H : DirectSum.IsInternal V := by
    apply O.isInternal_iff.mpr
    rw [Submodule.orthogonal_eq_bot_iff]
    apply top_unique
    rw [← hA.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hB hc]
    refine iSup_le fun a => iSup_le fun b => ?_
    by_cases ha : Module.End.eigenspace A a = ⊥
    · simp [ha]
    by_cases hb : Module.End.eigenspace B b = ⊥
    · simp [hb]
    exact le_iSup V ((⟨b,hb⟩, ⟨a,ha⟩) : J)
  let b := H.subordinateOrthonormalBasis hd O
  let v := fun i => f (H.subordinateOrthonormalBasisIndex hd i O)
  let l := fun i => ((v i).2 + Complex.I * (v i).1) / 2
  have he (i : Fin n) : U.symm (b i) = l i • b i := by
    have hv : b i ∈ Module.End.eigenspace A (v i).2 ⊓ Module.End.eigenspace B (v i).1 :=
      H.subordinateOrthonormalBasis_subordinate hd i O
    have ha : U (b i) + U.symm (b i) = (v i).2 • b i := Module.End.mem_eigenspace_iff.mp hv.1
    have hb : Complex.I • (U (b i) - U.symm (b i)) = (v i).1 • b i :=
      Module.End.mem_eigenspace_iff.mp hv.2
    calc
      _ = (1/2 : ℂ) • ((U (b i) + U.symm (b i)) +
          Complex.I • (Complex.I • (U (b i) - U.symm (b i)))) := by
        rw [smul_smul, Complex.I_mul_I]
        module
      _ = _ := by rw [ha, hb]; unfold l; module
  refine ⟨b, fun i => star (l i), ?_, ?_⟩
  · intro i
    have hi := U.symm.norm_map (b i)
    rw [he, norm_smul, b.orthonormal.1 i, mul_one] at hi
    simpa only [norm_star] using hi
  · intro x i
    have hi := U.symm.inner_map_eq_flip (b i) x
    rw [LinearIsometryEquiv.symm_symm, he, inner_smul_left] at hi
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact hi.symm

/-- A two-qubit gate is diagonalized by a two-qubit change of basis. On
each control sector the middle circuit consists of four selective phases. -/
theorem controlled_four_levels (U : E ≃ₗᵢ[ℂ] E) (hd : Module.finrank ℂ E = 4) :
    ∃ (b : OrthonormalBasis (Fin 4) ℂ E) (r : Fin 4 → ℂ),
      (∀ i, ‖r i‖ = 1) ∧
      ∀ (c : Bool) (x : E) (i : Fin 4),
        b.repr (controlled U c x) i = if c then r i * (r i * b.repr x i) else b.repr x i := by
  obtain ⟨b, z, hz, hb⟩ := unitary_coordinates U hd
  let r := fun i => Complex.exp (Complex.log (z i) / 2)
  have hr (i : Fin 4) : r i * r i = z i := by
    have hn : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    unfold r
    rw [← Complex.exp_add, add_halves, Complex.exp_log hn]
  refine ⟨b,r,?_,?_⟩
  · intro i
    have h := hz i
    rw [← hr, norm_mul] at h
    nlinarith [norm_nonneg (r i)]
  · intro c x i
    cases c <;> simp [controlled, hb, ← mul_assoc, hr]

end SpectralControl

section ConditionalPhases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Binary address of a computational basis vector of two qubits. -/
def tagHi (j : Fin 4) : Bool := decide (2 ≤ j.val)
def tagLo (j : Fin 4) : Bool := decide (j.val % 2 = 1)

theorem tags_exact (i j : Fin 4) :
    (tagHi i = tagHi j ∧ tagLo i = tagLo j) ↔ i = j := by
  revert i j
  decide

/-- Target-qubit diagonal phase on a chosen one of the two coordinates. -/
noncomputable def phaseEntry (r : ℂ) (s t : Bool) (x : ℂ) : ℂ :=
  if t = s then r*x else x

theorem phase_modulus (r : ℂ) (hr : ‖r‖ = 1) (s t : Bool) (x : ℂ) :
    ‖phaseEntry r s t x‖ = ‖x‖ := by
  unfold phaseEntry
  split
  · rw [norm_mul, hr, one_mul]
  · rfl

/-- c controls a phase at one address j. Negative high-bit controls use a
fixed basis flip. The two target amplitudes share the same control circuit. -/
noncomputable def selectPhase (r : ℂ) (j : Fin 4) (c : Bool) (i : Fin 4) (x : ℂ) : ℂ :=
  (doubleControl (phaseEntry r (tagLo j) (tagLo i)) (phaseEntry r⁻¹ (tagLo j) (tagLo i))
    c (decide (tagHi i = tagHi j)) x).2.2

theorem select_phase_exact (r : ℂ) (hr : ‖r‖ = 1) (j : Fin 4) (c : Bool) (i : Fin 4) (x : ℂ) :
    selectPhase r j c i x = if c = true ∧ i = j then r*(r*x) else x := by
  have hn : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; norm_num)
  let v := phaseEntry r (tagLo j) (tagLo i)
  let w := phaseEntry r⁻¹ (tagLo j) (tagLo i)
  have hl : Function.LeftInverse w v := by
    intro z
    by_cases h : tagLo i = tagLo j <;> simp [v,w,phaseEntry,h,hn]
  have hr' : Function.RightInverse w v := by
    intro z
    by_cases h : tagLo i = tagLo j <;> simp [v,w,phaseEntry,h,hn]
  unfold selectPhase
  rw [double_control_exact (fun z => v (v z)) v w hl hr' (fun _ => rfl)]
  simp only [← tags_exact i j]
  by_cases hh : tagHi i = tagHi j <;> by_cases h : tagLo i = tagLo j <;>
    cases c <;> simp [v,controlled,phaseEntry,h,hh]

noncomputable def phaseCircuit (r : Fin 4 → ℂ) (c : Bool) (i : Fin 4) (x : ℂ) : ℂ :=
  selectPhase (r 3) 3 c i (selectPhase (r 2) 2 c i
    (selectPhase (r 1) 1 c i (selectPhase (r 0) 0 c i x)))

theorem phase_circuit_exact (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (c : Bool) (i : Fin 4) (x : ℂ) :
    phaseCircuit r c i x = if c then r i * (r i * x) else x := by
  unfold phaseCircuit
  rw [select_phase_exact _ (hr 3), select_phase_exact _ (hr 2),
    select_phase_exact _ (hr 1), select_phase_exact _ (hr 0)]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl <;> cases c <;> simp

/-- Two changes of basis and four selective phases. Each selective phase
uses the five operations of doubleControl and at most two basis flips. -/
theorem controlled_two_qubit (U : E ≃ₗᵢ[ℂ] E) (hd : Module.finrank ℂ E = 4) :
    ∃ (b : OrthonormalBasis (Fin 4) ℂ E) (r : Fin 4 → ℂ),
      (∀ i, ‖r i‖ = 1) ∧ ∀ (c : Bool) (x : E),
      b.repr.symm (WithLp.toLp 2 (fun i => phaseCircuit r c i (b.repr x i))) =
        controlled U c x := by
  obtain ⟨b,r,hr,h⟩ := controlled_four_levels U hd
  refine ⟨b,r,hr,fun c x => ?_⟩
  apply b.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  exact (phase_circuit_exact r hr c i (b.repr x i)).trans (h c x i).symm

end ConditionalPhases

end FourierSchur.Primitives

end

-- Unitary Operations
section

/-! Coordinate tensor products, direct sums and contragredients
of unitary representations. -/
set_option autoImplicit false
open scoped Classical Kronecker
open Matrix
noncomputable section
namespace FourierSchur.UnitaryOperations

variable {G I J : Type} [Group G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Rep (G I : Type) [Group G] := Representation ℂ G (I → ℂ)

def coeff (ρ : Rep G I) (g : G) := LinearMap.toMatrix' (ρ g)

def IsUnitary (ρ : Rep G I) : Prop :=
  ∀ g, coeff ρ g ∈ unitary (Matrix I I ℂ)

theorem coeff_one (ρ : Rep G I) : coeff ρ 1 = 1 := by
  rw [coeff, map_one, LinearMap.toMatrix'_one]

theorem coeff_mul (ρ : Rep G I) (g h : G) :
    coeff ρ (g * h) = coeff ρ g * coeff ρ h := by
  rw [coeff,map_mul,LinearMap.toMatrix'_mul]
  rfl

theorem coeff_inv {ρ : Rep G I} (h : IsUnitary ρ) (g : G) :
    coeff ρ g⁻¹ = (coeff ρ g)ᴴ := by
  have hm : (coeff ρ g)ᴴ * coeff ρ g = 1 := (h g).1
  rw [← one_mul (coeff ρ g⁻¹), ← hm, Matrix.mul_assoc, ← coeff_mul, mul_inv_cancel,
    coeff_one, Matrix.mul_one]

theorem coeff_trace (ρ : Rep G I) (g : G) : (coeff ρ g).trace = ρ.character g := by
  rw [Representation.character, ← Matrix.trace_toLin'_eq, coeff, Matrix.toLin'_toMatrix']

def productRep (ρ : Rep G I) (σ : Rep G J) : Rep G (I × J) where
  toFun g := (coeff ρ g ⊗ₖ coeff σ g).toLin'
  map_one' := by rw [coeff_one,coeff_one,one_kronecker_one,Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [coeff_mul,coeff_mul,mul_kronecker_mul,Matrix.toLin'_mul]; rfl

theorem product_coeff (ρ : Rep G I) (σ : Rep G J) (g : G) :
    coeff (productRep ρ σ) g = coeff ρ g ⊗ₖ coeff σ g :=
  LinearMap.toMatrix'_toLin' _

theorem product_character (ρ : Rep G I) (σ : Rep G J) (g : G) :
    (productRep ρ σ).character g = ρ.character g * σ.character g := by
  rw [← coeff_trace, product_coeff, trace_kronecker, coeff_trace, coeff_trace]

theorem unitary_of_inv (ρ : Rep G I) (h : ∀ g, (coeff ρ g)ᴴ = coeff ρ g⁻¹) :
    IsUnitary ρ := by
  intro g
  change (coeff ρ g)ᴴ * coeff ρ g = 1 ∧ coeff ρ g * (coeff ρ g)ᴴ = 1
  rw [h, ← coeff_mul, ← coeff_mul, inv_mul_cancel, mul_inv_cancel, coeff_one]
  exact ⟨rfl,rfl⟩

theorem product_unitary {ρ : Rep G I} {σ : Rep G J} (hρ : IsUnitary ρ)
    (hσ : IsUnitary σ) : IsUnitary (productRep ρ σ) := by
  apply unitary_of_inv
  intro g
  rw [product_coeff, product_coeff, conjTranspose_kronecker, coeff_inv hρ, coeff_inv hσ]

def contra (ρ : Rep G I) : Rep G I where
  toFun g := (coeff ρ g⁻¹)ᵀ.toLin'
  map_one' := by rw [inv_one,coeff_one,transpose_one,Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [_root_.mul_inv_rev,coeff_mul,transpose_mul,Matrix.toLin'_mul]; rfl

theorem contra_coeff (ρ : Rep G I) (g : G) :
    coeff (contra ρ) g = (coeff ρ g⁻¹)ᵀ :=
  LinearMap.toMatrix'_toLin' _

theorem contra_character (ρ : Rep G I) (g : G) :
    (contra ρ).character g = ρ.character g⁻¹ := by
  rw [← coeff_trace, contra_coeff, trace_transpose, coeff_trace]

theorem contra_unitary {ρ : Rep G I} (hρ : IsUnitary ρ) :
    IsUnitary (contra ρ) := by
  apply unitary_of_inv
  intro g
  rw [contra_coeff, contra_coeff, coeff_inv hρ (g⁻¹)]
  ext i j
  rfl

section Family
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]

def sumRep (ρ : ∀ i, Rep G (E i)) : Rep G (Σ i, E i) where
  toFun g := (blockDiagonal' fun i => coeff (ρ i) g).toLin'
  map_one' := by
    simp only [coeff_one]
    rw [show (fun i => (1 : Matrix (E i) (E i) ℂ)) = 1 from rfl,
      blockDiagonal'_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    simp only [coeff_mul,blockDiagonal'_mul,Matrix.toLin'_mul]
    rfl

theorem sum_coeff (ρ : ∀ i, Rep G (E i)) (g : G) :
    coeff (sumRep ρ) g = blockDiagonal' fun i => coeff (ρ i) g :=
  LinearMap.toMatrix'_toLin' _

theorem sum_unitary {ρ : ∀ i, Rep G (E i)} (h : ∀ i, IsUnitary (ρ i)) :
    IsUnitary (sumRep ρ) := by
  apply unitary_of_inv
  intro g
  rw [sum_coeff,sum_coeff,blockDiagonal'_conjTranspose]
  exact congrArg blockDiagonal' (funext fun i => (coeff_inv (h i) g).symm)

theorem sum_character (ρ : ∀ i, Rep G (E i)) (g : G) :
    (sumRep ρ).character g = ∑ i, (ρ i).character g := by
  rw [← coeff_trace,sum_coeff,Matrix.trace_blockDiagonal']
  exact Finset.sum_congr rfl fun i _ => coeff_trace (ρ i) g

end Family
end FourierSchur.UnitaryOperations

end
end

-- Alphabet Mask
section

/-! A reversible alphabet split with variable residual length. Retained positions
carry their letters, and residual positions carry their ordered slot numbers. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.AlphabetMask
open Hecke

abbrev Word (k d : ℕ) := Fin k → Fin d
abbrev Mask (k a m : ℕ) := {u : Fin k → Fin a ⊕ Fin m // MaskOK u}
abbrev Packed (k a b : ℕ) := Σ m : Fin (k+1), Mask k a m.val × Word m.val b
abbrev Tag (k a : ℕ) := Σ m : Fin (k+1), Mask k a m.val × Mask k a m.val
abbrev Pair (k d : ℕ) := Word k d × Word k d
abbrev Paired (k a b : ℕ) := Σ z : Tag k a, Pair z.1.val b

structure Cut (a b d : ℕ) where
  l : Fin a → Fin d
  r : Fin b → Fin d
  hl : Function.Injective l
  hr : StrictMono r
  sep : Separated l r
  covers : ∀ i, (∃ x, l x = i) ∨ (∃ y, r y = i)

variable {a b d k : ℕ}

def merge (C : Cut a b d) (z : Packed k a b) : Word k d :=
  fill C.l C.r z.2.1.val z.2.2

theorem merge_length (C : Cut a b d) (z : Packed k a b) :
    weight (fun i => if i ∈ Set.range C.r then 2 else 1) (merge C z) = 2^z.1.val := by
  have hl : ∀ x, (if C.l x ∈ Set.range C.r then (2:ℂ) else 1) = 1 := by
    intro x
    apply if_neg
    rintro ⟨y,h⟩
    exact C.sep.ne x y h.symm
  simpa [merge] using weight_mask_count
    (l := C.l) (r := C.r) (fun i => if i ∈ Set.range C.r then 2 else 1)
    hl (fun y => if_pos (Set.mem_range_self _)) z.2.1.property z.2.2

theorem merge_injective (C : Cut a b d) : Function.Injective (merge (k := k) C) := by
  rintro ⟨m,u,x⟩ ⟨n,v,y⟩ h
  have hn : m = n := by
    have e := merge_length C (k := k) ⟨m,u,x⟩
    rw [h, merge_length] at e
    have he : (2:ℕ)^n.val = 2^m.val := by exact_mod_cast e
    exact Fin.ext ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective he.symm)
  subst n
  obtain ⟨hu,hx⟩ := fill_unique C.hl C.hr C.sep u.property v.property h
  change x = y at hx
  rw [Subtype.ext hu,hx]

theorem merge_surjective (C : Cut a b d) : Function.Surjective (merge (k := k) C) := by
  intro w
  let S := Finset.univ.filter fun i => w i ∈ Set.range C.r
  let m : Fin (k+1) := ⟨S.card,Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
  let e : Fin m.val ≃o S := S.orderIsoOfFin rfl
  have hS : ∀ i : S, ∃ y, C.r y = w i := fun i => (Finset.mem_filter.mp i.property).2
  have hT : ∀ i, i ∉ S → ∃ x, C.l x = w i := by
    intro i hi
    exact (C.covers (w i)).resolve_right (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  let u := fun i => if hi : i ∈ S then Sum.inr (e.symm ⟨i,hi⟩)
    else Sum.inl (hT i hi).choose
  have hu : MaskOK u := by
    constructor
    · intro i j p q hij hi hj
      unfold u at hi hj
      split at hi
      · split at hj
        · rw [← Sum.inr.inj hi, ← Sum.inr.inj hj]
          exact e.symm.strictMono hij
        · contradiction
      · contradiction
    · intro p
      refine ⟨(e p).val, ?_⟩
      unfold u
      rw [dif_pos (e p).property]
      simp
  refine ⟨⟨m,⟨u,hu⟩,fun p => (hS (e p)).choose⟩, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp [merge, fill, u, hi]
    exact (hS ⟨i,hi⟩).choose_spec
  · simp [merge, fill, u, hi]
    exact (hT i hi).choose_spec

def unpack (C : Cut a b d) (k : ℕ) : Packed k a b ≃ Word k d :=
  Equiv.ofBijective _ ⟨merge_injective C,merge_surjective C⟩

def mergePair (C : Cut a b d) (z : Paired k a b) : Pair k d :=
  (fill C.l C.r z.1.2.1.val z.2.1, fill C.l C.r z.1.2.2.val z.2.2)

theorem pair_injective (C : Cut a b d) : Function.Injective (mergePair (k := k) C) := by
  rintro ⟨⟨m,u,v⟩,x,y⟩ ⟨⟨n,u',v'⟩,x',y'⟩ h
  have h₁ : (⟨m,u,x⟩ : Packed k a b) = ⟨n,u',x'⟩ :=
    merge_injective C (congrArg Prod.fst h)
  have h₂ : (⟨m,v,y⟩ : Packed k a b) = ⟨n,v',y'⟩ :=
    merge_injective C (congrArg Prod.snd h)
  have he : m = n := congrArg Sigma.fst h₁
  subst n
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h₁ h₂
  obtain ⟨_,rfl,rfl⟩ := h₁
  obtain ⟨_,rfl,rfl⟩ := h₂
  rfl

def low (a b : ℕ) : Cut a b (a+b) where
  l := Fin.castAdd b
  r := Fin.natAdd a
  hl := by intro i j h; exact Fin.ext (congrArg (@Fin.val (a+b)) h)
  hr := by intro i j h; exact Nat.add_lt_add_left h a
  sep := Or.inl (by intro i j; change i.val < a+j.val; omega)
  covers := by
    intro i
    obtain ⟨x|y,e⟩ := finSumFinEquiv.surjective i
    · exact Or.inl ⟨x,e⟩
    · exact Or.inr ⟨y,e⟩

def high (a b : ℕ) : Cut a b (b+a) where
  l := Fin.natAdd b
  r := Fin.castAdd a
  hl := by intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (b+a)) h))
  hr := by intro i j h; exact h
  sep := Or.inr (by intro i j; change j.val < b+i.val; omega)
  covers := by
    intro i
    obtain ⟨x|y,e⟩ := finSumFinEquiv.surjective i
    · exact Or.inr ⟨x,e⟩
    · exact Or.inl ⟨y,e⟩

end FourierSchur.AlphabetMask

end
end
