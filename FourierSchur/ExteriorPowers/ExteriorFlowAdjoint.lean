import FourierSchur.ExteriorPowers.ExteriorFlowParameters
import FourierSchur.HarmonicAnalysis.HaarPolyWeight
import FourierSchur.HarmonicAnalysis.HaarGramBound
import FourierSchur.ExteriorPowers.ExteriorFlow
import FourierSchur.HarmonicAnalysis.HaarFinalTraceGroup

-- Exterior Flow Adjoint
section

/-! Construction of the actual pulse from independent matrix units.
Adjoints are checked on both alphabets, including the pinched data.
This also identifies the generator on the diagonal column embedding. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective Finset
open scoped InnerProductSpace

section Adjoint
variable {g r : ℕ} {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    {A B : Alphabet g r → Alphabet g r → R}

theorem transposed_adj (hA : AdjointUnits A) : AdjointUnits (HaarPulse.T r A) := by
  intro i j
  simp only [HaarPulse.T,star_smul,star_inv₀,star_natCast,hA _ _]

theorem coupling_self (hA : AdjointUnits A) (hB : AdjointUnits B) (hi : Independent A B) :
    IsSelfAdjoint (coupling r A B) := by
  have hi' : Independent A (HaarPulse.T r B) := fun i j x y => (hi i j y x).smul_right _
  rw [isSelfAdjoint_iff,coupling,adjoint_J hA hi',Collective.J]
  simp only [transposed_adj hB _ _]
  rw [sum_comm]

end Adjoint

variable {g r n L c : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
  {D : Seed (HaarAction.Mat g r W) g r} {φ : Fin n → W}

theorem lift_self (n : ℕ) (X : HaarAction.Mat g r W) (h : AdjointUnits fun i j => X i j) :
    IsSelfAdjoint (lift (g:=g) (r:=r) (W:=W) n X) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  change ⟪x,HaarAction.act n X y⟫_ℂ = ⟪HaarAction.act n X x,y⟫_ℂ
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun z _ => ?_
  have he (i j : Alphabet g r) (x y : W) : ⟪X i j x,y⟫_ℂ = ⟪x,X j i y⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,h i j]
  simp only [PiLp.inner_apply,HaarAction.act_entry,inner_sum,sum_inner,he]
  rw [sum_comm]

omit [CompleteSpace W] in
theorem scalar_adj (K : Module.End ℂ W) (h : IsSelfAdjoint K) :
    AdjointUnits (fun i j : Alphabet g r => Matrix.scalar _ K i j) := by
  intro i j
  by_cases e : i = j
  · subst j
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq]
    exact h
  · simp [e,Ne.symm e]

omit [CompleteSpace W] in
theorem pin_adj (X : HaarAction.Mat g r W) (h : AdjointUnits fun i j => X i j) :
    AdjointUnits fun i j => pinch group X i j := by
  intro i j
  by_cases h' : group i = group j
  · simp only [pinch,Matrix.of_apply,Matrix.of_apply,if_pos h',if_pos h'.symm]
    exact h i j
  · simp [pinch,h',Ne.symm h']

def Physical.hamilton (p : Physical D) : Op W := LinearMap.toContinuousLinearMap p.H

theorem Physical.self (p : Physical D) (hA : AdjointUnits p.A) (hB : AdjointUnits p.B) :
    IsSelfAdjoint p.hamilton := by
  apply (LinearMap.isSelfAdjoint_toContinuousLinearMap_iff p.H).mpr
  exact coupling_self hA hB p.independent

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Reference
section

/-! An arbitrary reference register through initialization, evolution and measurement. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

variable {I : Type*} {M : ℝ}

theorem spectator {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (B : E →ₗ[ℂ] V)
    (f : E → V) (he : ∀ x, B x = f x)
    (hB : ∀ y, ‖y‖ = 1 → ‖f y‖ ≤ M) (x : I → E) (hx : HasSum (fun i => ‖x i‖^2) 1) :
    (Summable fun i => ‖f (x i)‖^2) ∧ Real.sqrt (∑' i, ‖f (x i)‖^2) ≤ M := by
  have eqB : f = B := (funext he).symm
  subst f
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! he
    have hz := hx.tsum_eq
    simp [he] at hz
  obtain ⟨i,hi⟩ := hn
  have hM : 0 ≤ M := by
    have hb := HaarDynamics.norm_bound_on_unit B hB (x i)
    by_contra! h
    exact (not_lt.mpr ((norm_nonneg _).trans hb)) (mul_neg_of_pos_of_neg
      (norm_pos_iff.mpr hi) h)
  exact (HaarDynamics.reference_lift B B (fun _ => rfl) hB x).2 hM hx

open ExteriorFlow (measured)
variable (dual : Bool) (D : Design (g*r)) (H : ℕ → Op (W k l g r)) (t : ℕ → ℝ)
    (h : ℕ) (A : Module.End ℂ (W k l g r))

def measuredAction : States k l g r →ₗ[ℂ] FockUnitary.Multi (Fin D.n) (W k l g r) where
  toFun ψ := measured H t h (seed dual D ψ) A
  map_add' ψ φ := by
    apply PiLp.ext
    intro z
    change A (ExteriorFlow.run H t (seed dual D (ψ + φ) z) h) =
      A (ExteriorFlow.run H t (seed dual D ψ z) h) + A (ExteriorFlow.run H t (seed dual D φ z) h)
    rw [← map_add]
    apply congrArg A
    induction h with
    | zero =>
      apply PiLp.ext
      intro i
      simp [ExteriorFlow.run,seed,retained,initial,pureTensor,smul_add]
    | succ h ih => rw [ExteriorFlow.run,ih,map_add,ExteriorFlow.run,ExteriorFlow.run]
  map_smul' c ψ := by
    apply PiLp.ext
    intro z
    change A (ExteriorFlow.run H t (seed dual D (c • ψ) z) h) = c • A (ExteriorFlow.run H t (seed dual D ψ z) h)
    rw [← map_smul]
    apply congrArg A
    induction h with
    | zero =>
      have he : retained D (c • ψ) z = c • retained D ψ z := smul_comm _ _ _
      apply PiLp.ext
      intro i
      simp [ExteriorFlow.run,seed,he,initial,pureTensor,smul_comm c]
    | succ h ih => rw [ExteriorFlow.run,ih,map_smul,ExteriorFlow.run]

theorem measured_reference
    (ha : ∀ ψ : States k l g r, ‖ψ‖ = 1 → ‖measured H t h (seed dual D ψ) A‖ ≤ M)
    (x : I → States k l g r) (hx : HasSum (fun i => ‖x i‖^2) 1) :
    let y := fun i => measured H t h (seed dual D (x i)) A
    (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ M :=
  spectator (E:=States k l g r) (V:=FockUnitary.Multi (Fin D.n) (W k l g r))
    (M:=M) (measuredAction dual D H t h A)
    (fun ψ => measured H t h (seed dual D ψ) A) (fun _ => rfl) ha x hx

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Native
section

/-! Realizing the entire pulse family on the retained seed columns.
All bound and adjoint proofs here come from the initial data and the
ordinary matrix-unit laws of each physical pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective Finset HaarFinalParam
variable {g r n h L c : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
  {D : Seed (HaarAction.Mat g r W) g r} {φ : Fin n → W}
  {t : ℕ → ℝ} {a : ℝ}

def Physical.pulse (p : Physical D)
    (hi : Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c)
    (hA : AdjointUnits p.A) (hB : AdjointUnits p.B) :
    Pulse (D.lift n) (crude g r) := by
  let V := lift (g:=g) (r:=r) (W:=W) n
  have hn : ∀ a, V (num (Module.End ℂ W) a) = (D.lift n).num a := fun a => by
    change V _ = V (D.num a)
    rw [p.numerical]
  have hx : V (entry r p.A) = (D.lift n).num p.a * (D.lift n).data p.w * (D.lift n).num p.b := by
    rw [p.source,map_mul,map_mul]
    rfl
  have hc : V (entry r p.B) = (D.lift n).aux p.q := by
    rw [p.auxiliaries]
    rfl
  have he : (D.lift n).num p.b * (D.lift n).num p.a = 1 := by
    change V (D.num p.b) * V (D.num p.a) = 1
    rw [← map_mul,p.undo,map_one]
  refine Pulse.of_units V p.law p.blocks p.independent hn p.w p.q p.a p.b he hx hc
    (fun i e => (p.other i e).map V) (fun i e => (p.idle i e).map V) ?_ ?_ ?_ ?_ ?_
  · rw [hx]
    have b := ((hi.num p.a).mul (hi.data p.w) zero_le_one).mul (hi.num p.b)
      (mul_nonneg zero_le_one (crude_nonneg g r))
    rw [one_mul,mul_one] at b
    exact b
  · rw [hc]
    exact hi.aux p.q
  · exact lift_self n _ (pin_adj _ (transposed_adj hA))
  · exact lift_self n _ (transposed_adj hB)
  · exact lift_self n _ (scalar_adj _ (coupling_self hA hB p.independent))

theorem columns_of_physical (p : ℕ → Physical D)
    (hi : Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c)
    (hA : ∀ i, AdjointUnits (p i).A) (hB : ∀ i, AdjointUnits (p i).B) :
    OnColumns (fun i => (p i).pulse hi (hA i) (hB i)) (fun i => (p i).hamilton) := by
  intro i
  rfl

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Bounds
section

/-! Joint conclusion of (7.7) and the data part of (7.8) for an
arbitrary signed physical pulse prefix. Only the time-zero estimate
uses the seed and vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective Finset HaarFinalParam
open HaarFlow (Bounded)
variable {g r n h L c : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
  {D : Seed (HaarAction.Mat g r W) g r} {φ : Fin n → W}
  {t : ℕ → ℝ} {a : ℝ}

theorem moments [NeZero g] [NeZero r] (p : ℕ → Physical D)
    (hA : ∀ i, AdjointUnits (p i).A) (hB : ∀ i, AdjointUnits (p i).B)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hn : D.num = HaarAction.num W)
    (hx : ∀ w i j, Bounded (3*((g*r:ℕ):ℝ)) (D.data w i j))
    (hc : ∀ q i j, Bounded (3*((g*r:ℕ):ℝ)) (D.aux q i j))
    (hφ : ∀ d u X, Product D d u X → d ≤ cut L c + 1 →
      Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (φ z)‖^2) ≤
        Real.sqrt (2*((g*r:ℕ):ℝ)) * (radius L c^d * g^u)) :
    (∀ (q : Physical D) (ps : List (Physical D)), ps.length+1 ≤ L+1 →
       ‖measured (fun i => (p i).hamilton) t h φ (nested q ps)‖ ≤
         Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^(ps.length+1)) ∧
    (∀ q : Physical D,
       ‖measured (fun i => (p i).hamilton) t h φ ((pinch group q.X)^(2*L)).trace‖ ≤
         Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L) := by
  have hi := lift_ready hL hn hx hc hφ
  have hp := columns_of_physical p hi hA hB
  have hH := fun i => (p i).self (hA i) (hB i)
  exact ⟨bracket_moment hp hH hi hL ha hl hs hh ht,
    data_moment hp hH hi hL ha hl hs hh ht⟩

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Letter
section

/-! The exact moving-basis entries on the two physical input words.
Changes of basis are performed before tensoring the auxiliary register. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops HaarPulse Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {dual : Bool}

theorem source_letter (k l : ℕ) (dual w : Bool) (i j : Alphabet g r) :
    letter k l 1 dual w i j =
      (r:ℂ)⁻¹ • collective k l g r dual w (letterIndex j) (letterIndex i) := by
  rw [letter,Haar.rotated,Matrix.of_apply]
  have he := trivial_block (s:=g*r) (E:=Op (States k l g r))
    (block k l (g*r) r dual w i.1 j.1) (finProdFinEquiv i.2) (finProdFinEquiv j.2)
  erw [he]
  simp only [HaarLoops.block,Matrix.of_apply,Haar.letters,Complex.ofReal_natCast]
  rfl

theorem source_bound [NeZero g] [NeZero r] (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (dual w : Bool) (i j : Alphabet g r) :
    ‖letter k l 1 dual w i j‖ ≤ 3*((g*r:ℕ):ℝ) := by
  rw [source_letter]
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ r)
  have hn : (HaarPair.length k l w:ℝ) ≤ ((g*r:ℕ):ℝ)*r := by
    cases w
    · exact_mod_cast hk
    · exact_mod_cast hl
  have hh := (HaarPair.sectors k l (2*(g*r)) (g*r) w).full hr hn (w && dual)
  have he := block_entry (by positivity) hh.2.1 (letterIndex i) (letterIndex j)
  simpa only [collective,Complex.ofReal_natCast,Haar.wordMatrix,Matrix.transpose_apply,Matrix.of_apply] using
    reduce_scale (H:=States k l g r) he hr

theorem free_letter (k l : ℕ) (p : HaarPulse.Pulse g r) (w : Bool) (hw : w ≠ p.which)
    (i j : Letter g r) (u v : Alphabet g r) :
    Commute (p.inBasis k l i j) (letter k l 1 p.dual w u v) := by
  have hi : Independent (collective k l g r p.dual p.which) (collective k l g r p.dual w) :=
    Haar.oriented_independent (HaarPair.different p.which w (Ne.symm hw)) _ _
  simp only [source_letter,HaarPulse.Pulse.inBasis,HaarPulse.moved,Haar.conjugateBlock,smul_sum]
  apply Commute.sum_left
  intro x _
  apply Commute.sum_left
  intro y _
  exact ((hi _ _ _ _).smul_right _).smul_left _ |>.smul_left _

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Tint
section

/-! The two physical basis choices at all four angles in Appendix I.
A choice consists of the data word, the auxiliary bank and the angle. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops HaarExpand Finset
open ExteriorPulse (turn turn_eq)
open scoped Matrix
variable {g r : ℕ} {hg : ∃ b : ℕ, g = 2^b}

abbrev Choice := Bool × Bool × Fin 4

def tint (g : ℕ) (u : Fin 4) : Haar.Group g :=
  ⟨turn u • (1 : Haar.Mat g), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have hz : turn u * star (turn u) = 1 := by
      rw [turn_eq,star_pow,← mul_pow]
      simp
    rw [star_smul,star_one,smul_mul_assoc,mul_smul_comm,smul_smul,hz,one_smul,one_mul]⟩

def swap (v : Choice) : Equiv.Perm (Fin 2) :=
  if v.2.1 then 1 else Equiv.swap 0 1

def colors (hg : ∃ b : ℕ, g = 2^b) (v : Choice) (i : Fin 2) : Haar.Group g :=
  if i = 0 then 1 else tint g v.2.2 * if v.2.1 then (HaarDynamics.walshGroup g hg)⁻¹ else 1

def mix (r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (v : Choice) :=
  HaarExpand.rotation r (swap v) (colors hg v)

def tag (r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (v : Choice) :=
  blocks r (swap v) (colors hg v)

theorem mix_entry (v : Choice) (i j : Alphabet g r) :
    (mix r hg v).val (letterIndex i) (letterIndex j) = (tag r hg v).matrix i j :=
  rotation_apply _ _ _ _

theorem undo (r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (v : Choice) (R : Type) [Ring R] [Algebra ℂ R] :
    num R (tag r hg v).dagger * num R (tag r hg v) = 1 := by
  apply Matrix.ext
  intro i j
  have hu : star (mix r hg v).val * (mix r hg v).val = 1 := (mix r hg v).property.1
  have he := congrArg (fun M : Haar.Mat (2*(g*r)) => M (alphabet g r i) (alphabet g r j)) hu
  change (star (mix r hg v).val * (mix r hg v).val) _ _ = (1 : Haar.Mat (2*(g*r))) _ _ at he
  rw [Matrix.mul_apply,← (alphabet g r).sum_comp,Matrix.one_apply] at he
  simp only [(alphabet g r).injective.eq_iff] at he
  simp only [Matrix.star_apply,alphabet_apply,mix_entry] at he
  simp only [Matrix.mul_apply,num,Matrix.of_apply,Numerical.dagger_matrix,Matrix.conjTranspose_apply,
    smul_mul_assoc,one_mul,smul_smul,← sum_smul]
  rw [he,Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Moved
section

/-! The rotated collective matrix on the physical finite register.
The row and column equivalence retains the auxiliary set label. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix
attribute [local instance 9000] space_complete
variable {g r : ℕ} {hg : ∃ b : ℕ, g = 2^b}

theorem sandwich {R : Type} [Ring R] [Algebra ℂ R]
    (v : Choice) (X : HaarPulse.Letter g r → HaarPulse.Letter g r → R)
    (i j : Alphabet g r) :
    (num R (tag r hg v) * Matrix.of (fun i j => X (letterIndex i) (letterIndex j)) *
        num R (tag r hg v).dagger) i j =
      ∑ x, ∑ y, (mix r hg v).val (letterIndex i) x •
        star ((mix r hg v).val (letterIndex j) y) • X x y := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,← (HaarExpand.alphabet g r).sum_comp]
  apply sum_congr rfl
  intro x _
  rw [Matrix.mul_apply,← (HaarExpand.alphabet g r).sum_comp]
  simp only [num,Matrix.of_apply,HaarExpand.alphabet_apply,Numerical.dagger_matrix,
    Matrix.conjTranspose_apply,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    smul_sum,mix_entry]

theorem moved_source (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice) :
    entry r (movedData k l dual v.1 (mix r hg v)) =
      num _ (tag r hg v) * dataWord k l g r dual v.1 * num _ (tag r hg v).dagger := by
  let F := onData (ExteriorHaar.Register g r) (States k l g r)
  let A := HaarPulse.collective k l g r dual v.1
  let T := fun i j => F ((r:ℂ)⁻¹ • A j i)
  have hx : dataWord k l g r dual v.1 =
      Matrix.of (fun i j => T (letterIndex i) (letterIndex j)) :=
    Matrix.ext (fun i j => ExteriorHaar.data_entry dual v.1 i j)
  rw [hx]
  apply Matrix.ext
  intro i j
  rw [sandwich]
  simp only [entry,Matrix.of_apply,HaarPulse.T,movedData,HaarPulse.moved,
    Haar.conjugateBlock,T,A,F,map_sum,map_smul,smul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [smul_comm ((r:ℂ)⁻¹),smul_comm ((r:ℂ)⁻¹)]

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Install
section

/-! The inactive word and the other auxiliary bank commute with each
full pulse. The two assertions include the dual data representation. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

theorem spectators {R : Type} [Ring R] [Algebra ℂ R]
    {A B : Alphabet g r → Alphabet g r → R} {Z : Mat g r R}
    (hA : Independent A (fun i j => Z i j)) (hB : Independent B (fun i j => Z i j)) :
    Commute (Matrix.scalar _ (coupling r A B)) Z := by
  change _ * _ = _ * _
  apply Matrix.ext
  intro i j
  rw [Matrix.scalar_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  exact sub_eq_zero.mp (HaarPulse.fixed _ (fun x y => hA x y i j)
    (fun x y => (hB y x i j).smul_left _))

theorem hidden {R : Type} [Ring R] [Algebra ℂ R]
    {A B C : Alphabet g r → Alphabet g r → R}
    (hA : Independent A C) (hB : Independent B C) :
    Commute (Matrix.scalar _ (coupling r A B)) (entry r C) :=
  spectators (Z:=entry r C) (fun a b x y => (hA a b y x).smul_right ((r:ℂ)⁻¹))
    (fun a b x y => (hB a b y x).smul_right ((r:ℂ)⁻¹))

def install (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice) :
    Physical (generators k l g r dual) where
  w := v.1
  q := v.2.1
  a := tag r hg v
  b := (tag r hg v).dagger
  A := movedData k l dual v.1 (mix r hg v)
  B := fieldUnits k l g r v.2.1
  law := moved_law_data k l dual v.1 (mix r hg v)
  blocks := field_blocks k l g r v.2.1
  independent := field_moved k l dual v.1 v.2.1 (mix r hg v)
  undo := undo r hg v _
  source := moved_source k l r hg dual v
  auxiliaries := ExteriorHaar.field_entry k l g r v.2.1
  numerical _ := rfl
  other i hi := spectators
    (fun a b x y => moved_other k l dual v.1 (mix r hg v) (Ne.symm hi) a b x y)
    (fun a b x y => (field_data k l g r dual i v.2.1 x y a b).symm)
  idle i hi := by
    change Commute _ (fieldWord k l g r i)
    rw [← ExteriorHaar.field_entry]
    exact hidden (field_moved k l dual v.1 i (mix r hg v))
      (field_independent k l g r (Ne.symm hi))

theorem install_data (v : Choice) (dual : Bool) :
    AdjointUnits (install k l r hg dual v).A :=
  moved_adj_data k l dual v.1 (mix r hg v)

theorem install_field (v : Choice) (dual : Bool) :
    AdjointUnits (install k l r hg dual v).B :=
  field_adj k l g r v.2.1

end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Groups Pulse
section

/-! Factor the very Hamiltonian used in the prefix estimates into local
pulses. Groups may be taken in any order, also in the contragredient case. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open ExteriorFlow (phase install mix Choice)
open NormedSpace (exp)
variable {hg : ∃ b : ℕ, g = 2^b}

def continuousEnd (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Module.End ℂ E →ₐ[ℂ] Op E where
  toFun := LinearMap.toContinuousLinearMap
  map_zero' := by ext; rfl
  map_one' := by ext; rfl
  map_add' A B := by ext; rfl
  map_mul' A B := by ext; rfl
  commutes' z := by ext; rfl

theorem phase_groups {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (F : Fin g → R) (h : Pairwise (fun i j => Commute (F i) (F j)))
    (L : List (Fin g)) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ) :
    phase (∑ i, F i) (-t) = (L.map fun i => phase (F i) (-t)).prod := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  have he : (univ : Finset (Fin g)) = L.toFinset := by
    ext i
    simp [hfull]
  unfold phase
  rw [he,smul_sum,NormedSpace.exp_sum_of_commute _
    _ (fun i _ j _ e => ((h e).smul_left _).smul_right _)]
  exact noncommProd_toFinset _ _ _ hL

def groupHamilton (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r))) (γ : Fin g) :
    Op (W k l g r) :=
  continuousEnd (W k l g r) (groupInteraction k l d w q U γ)

theorem install_hamilton (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Choice) :
    (install k l r hg d v).hamilton =
      ∑ γ, groupHamilton k l d v.1 v.2.1 (mix r hg v) γ := by
  change continuousEnd (W k l g r)
    (ExteriorFlow.coupling r (movedData k l d v.1 (mix r hg v)) (fieldUnits k l g r v.2.1)) = _
  rw [grouped_coupling,map_sum]
  rfl

theorem install_groups (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Choice)
    (L : List (Fin g)) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ) :
    phase (install k l r hg d v).hamilton (-t) =
      (L.map fun γ => phase (groupHamilton k l d v.1 v.2.1 (mix r hg v) γ) (-t)).prod := by
  rw [install_hamilton]
  exact phase_groups _ (fun i j h => (grouped_commute k l d v.1 v.2.1
    (mix r hg v) h).map (continuousEnd (W k l g r))) L hL hfull t

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Retained
section

/-! Both moment estimates for the actual exterior vacuum, the actual
four phases, the retained seed and independently chosen observables. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

open HaarFinalParam
variable {h L c : ℕ} {a : ℝ}
theorem physical_moments [NeZero g] [NeZero r] {D : Haar.Design (g*r)}
    (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (p : ℕ → Choice) (t : ℕ → ℝ) (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hR : FullRegime (cut L c) D)
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    let op := install k l r hg dual
    let Y := measured (fun i => (op (p i)).hamilton) t h (ExteriorHaar.seed dual D ψ)
    (∀ (q : Choice) (ps : List Choice), ps.length+1 ≤ L+1 →
       ‖Y (nested (op q) (ps.map op))‖ ≤
         Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^(ps.length+1)) ∧
    (∀ q : Choice, ‖Y ((pinch group (op q).X)^(2*L)).trace‖ ≤
         Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L) := by
  intro op Y
  have he := moments (fun i => op (p i)) (fun i => install_data (p i) dual)
    (fun i => install_field (p i) dual) hL ha hl hs hh ht rfl
    (ExteriorHaar.data_bound hk hk' dual) (field_bound k l dual)
    (initial_moment hL hR hk hk' dual ψ hψ)
  refine ⟨?_,fun q => he.2 (op q)⟩
  intro q ps hj
  simpa only [List.length_map] using he.1 (op q) (ps.map op) (by simpa using hj)

end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Groups Unitary
section

/-! Every individual group factor in the ordered product is unitary, and
the same group order realizes every retained time in the joint space. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open ExteriorFlow (phase install mix Choice)
open ExteriorPulse (Row)
variable {A : Family k l g r} {q : Bool}

theorem swap_self {I R : Type} [Fintype I] [Ring R] [StarRing R] {X Y : I → I → R}
    (hx : AdjointUnits X) (hy : AdjointUnits Y) (hi : Independent X Y) :
    IsSelfAdjoint (swapSum X Y) := by
  rw [isSelfAdjoint_iff,swapSum]
  simp only [star_sum,star_mul,hx _ _,hy _ _,(hi _ _ _ _).symm.eq]
  rw [sum_comm]

theorem local_field_adj (k l r : ℕ) (q : Bool) (γ : Fin g) :
    AdjointUnits (localField k l r q γ) := by
  intro i j
  have h := field_adj k l g r q (lettersByGroup g r (γ,i)) (lettersByGroup g r (γ,j))
  simpa only [in_group,if_true] using h

theorem group_self (ha : AdjointUnits A) (hi : Independent A (fieldUnits k l g r q))
    (γ : Fin g) : IsSelfAdjoint (groupTerm A q γ) := by
  have h := swap_self (X:=localData A γ) (fun i j => ha _ _)
    (local_field_adj k l r q γ) (cross_independent hi γ γ)
  rw [isSelfAdjoint_iff,groupTerm,star_smul,star_inv₀,star_natCast,h]

theorem group_hamilton_self (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r)))
    (γ : Fin g) : IsSelfAdjoint (groupHamilton k l d w q U γ) := by
  rw [groupHamilton,groupInteraction_eq]
  exact (LinearMap.isSelfAdjoint_toContinuousLinearMap_iff _).mpr
    (group_self (moved_adj_data k l d w U) (field_moved k l d w q U) γ)

theorem group_unitary (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r)))
    (γ : Fin g) (t : ℝ) :
    phase (groupHamilton k l d w q U γ) (-t) ∈ unitary (Op (W k l g r)) :=
  ExteriorFlow.phase_unitary (E:=W k l g r) (groupHamilton k l d w q U γ)
    (group_hamilton_self k l d w q U γ) (-t)

def groupSchedule (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Choice)
    (t : ℝ) : List (Op (W k l g r)) :=
  (List.finRange g).map fun γ => phase (groupHamilton k l d v.1 v.2.1 (mix r hg v) γ) (-t)

theorem groupSchedule_exact (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Choice)
    (t : ℝ) :
    let F := groupSchedule k l r hg d v t
    F.length = g ∧ (∀ U ∈ F, U ∈ unitary (Op (W k l g r))) ∧
      F.prod = phase (install k l r hg d v).hamilton (-t) := by
  refine ⟨by simp [groupSchedule],?_,(install_groups k l r hg d v _
    (List.nodup_finRange _) List.mem_finRange t).symm⟩
  intro U hU
  obtain ⟨γ,_,rfl⟩ := List.mem_map.mp hU
  exact group_unitary k l d v.1 v.2.1 (mix r hg v) γ t

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Hamilton
section

/-! The generator fed to the actual exponentials is the original
J_R(M† C_a M). The following calculation uses normalized auxiliary
entries and unscaled data units in the original coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

variable {R : Type} [Ring R] [Algebra ℂ R]

theorem reindex_J {I S : Type} [Fintype I] [Fintype S]
    (e : I ≃ S) (A C : S → S → R) :
    J (fun i j => A (e i) (e j)) (fun i j => C (e i) (e j)) = J A C := by
  rw [J,J,← e.sum_comp (fun i => ∑ j, A i j * C i j)]
  apply sum_congr rfl
  intro i _
  exact e.sum_comp (fun j => A (e i) j * C (e i) j)

theorem changed (v : Choice) (Z : Mat g r R) (i j : Alphabet g r) :
    (num R (tag r hg v).dagger * Z * num R (tag r hg v)) i j =
      HaarPulse.pullback (mix r hg v)
        (fun x y => Z ((HaarExpand.alphabet g r).symm x) ((HaarExpand.alphabet g r).symm y))
        (letterIndex i) (letterIndex j) := by
  rw [HaarPulse.pullback,← (HaarExpand.alphabet g r).sum_comp,Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_congr rfl
  intro x _
  rw [← (HaarExpand.alphabet g r).sum_comp,Matrix.mul_apply]
  simp only [Equiv.symm_apply_apply]
  simp only [num,Matrix.of_apply,HaarExpand.alphabet_apply,Numerical.dagger_matrix,
    Matrix.conjTranspose_apply,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    smul_sum,mix_entry,mul_smul]

def JR (k l : ℕ) (dual w : Bool) (Z : ExteriorHaar.Word k l g r) :=
  J (fun i j : Alphabet g r => onData (ExteriorHaar.Register g r) (States k l g r)
       (HaarPulse.collective k l g r dual w (letterIndex i) (letterIndex j)))
    (fun i j => Z i j)

theorem install_H (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice) :
    (install k l r hg dual v).H =
      JR k l dual v.1 (num _ (tag r hg v).dagger * fieldWord k l g r v.2.1 * num _ (tag r hg v)) := by
  let e := HaarExpand.alphabet g r
  let F := onData (ExteriorHaar.Register g r) (States k l g r)
  let A := HaarPulse.collective k l g r dual v.1
  let C := fieldWord k l g r v.2.1
  let Z := fun x y => C (e.symm x) (e.symm y)
  have he : (fun i j => Z (e i) (e j)) = (fun i j => HaarPulse.T r (fieldUnits k l g r v.2.1) i j) := by
    funext i j
    simp only [Z,C,Equiv.symm_apply_apply,← ExteriorHaar.field_entry,entry,Matrix.of_apply]
  have h := reindex_J e (fun x y => F (HaarPulse.moved (mix r hg v) A x y)) Z
  rw [HaarPulse.moving_generator,he,
    ← reindex_J e _ (HaarPulse.pullback _ Z)] at h
  rw [JR]
  simp only [changed]
  exact h

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Schedule
section

/-! Appendix I at the rounded group sizes. Both estimates hold on
arbitrary reference systems and every physical prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

open HaarFinalParam
variable {L c K D j h : ℕ} {a C : ℝ}

theorem schedule {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → Choice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := HaarDynamics.chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hj : j ≤ D) (hk : k ≤ K) (hm : l ≤ K) (hk' : k ≤ j*D) (hm' : l ≤ j*D)
    (hh : h ≤ cap L c) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (ht : ∀ i < h, |t i| ≤ duration L c) :
    let op := install k l r (HaarDynamics.chosen_count hg) dual
    let H := fun i => (op (p i)).hamilton
    let test := fun (A : Module.End ℂ (W k l g r)) (b : ℝ) =>
      let y := fun i => measured H t h (ExteriorHaar.seed dual dist (x i)) A
      (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ b
    let M := fun n : ℕ => Real.exp ((4*(a+1))*L) * ((L:ℝ)^(degree c))^n
    (∀ (q : Choice) (ps : List Choice), ps.length+1 ≤ L+1 →
      test (nested (op q) (ps.map op)) (M (ps.length+1))) ∧
    (∀ q : Choice, test ((pinch group (op q).X)^(2*L)).trace (M L)) := by
  intro op H test M
  obtain ⟨hg₀,hr₀,hs,hcap⟩ := grouped_sizes hg hr hL ha hD
  have hr' := grouped_regime hg hr hL ha hD hC hd
  have hφ := physical_moments (HaarDynamics.chosen_count hg) dual p t hL
    (show (power c:ℝ) ≤ a+1 by linarith) hl hs hr' hh ht
    (hcap k j hj hk hk') (hcap l j hj hm hm')
  constructor
  · intro q ps hj
    exact measured_reference dual dist H t h _ (fun ψ hψ => (hφ ψ hψ).1 q ps hj) x hx
  · intro q
    exact measured_reference dual dist H t h _ (fun ψ hψ => (hφ ψ hψ).2 q) x hx

end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Groups Prefix
section

/-! Chronological prefixes used by the physical moment estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open ExteriorFlow (phase install mix Choice run measured)

noncomputable def groupPrefix (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : ℕ → Choice)
    (t : ℕ → ℝ) : ℕ → List (Op (W k l g r))
  | 0 => []
  | n+1 => groupSchedule k l r hg d (v n) (t n) ++ groupPrefix k l r hg d v t n

theorem prefix_groups (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : ℕ → Choice)
    (t : ℕ → ℝ) (n : ℕ) :
    let F := groupPrefix k l r hg d v t n
    let H := fun i => (install k l r hg d (v i)).hamilton
    F.length = n*g ∧ (∀ U ∈ F, U ∈ unitary (Op (W k l g r))) ∧
      ∀ x, F.prod x = run H t x n := by
  induction n with
  | zero => simp [groupPrefix,ExteriorFlow.run]
  | succ n ih =>
    obtain ⟨hi,hu,hx⟩ := ih
    obtain ⟨hl,hm,he⟩ := groupSchedule_exact k l r hg d (v n) (t n)
    dsimp only
    rw [groupPrefix,List.length_append,hl,hi,Nat.succ_mul,add_comm]
    refine ⟨rfl,?_,?_⟩
    · intro U hU
      exact (List.mem_append.mp hU).elim (hm _) (hu _)
    intro x
    rw [List.prod_append,he,mul_apply_eq_comp,hx]
    rfl

theorem measured_group_prefix {n m : ℕ} (hg : ∃ b : ℕ, g = 2^b) (d : Bool)
    (v : ℕ → Choice) (t : ℕ → ℝ) (φ : Fin m → W k l g r)
    (A : Module.End ℂ (W k l g r)) (z : Fin m) :
    measured (fun i => (install k l r hg d (v i)).hamilton) t n φ A z =
      A ((groupPrefix k l r hg d v t n).prod (φ z)) := by
  rw [(prefix_groups k l r hg d v t n).2.2]
  rfl

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Basis
section

/-! Matching the sum-indexed exterior vacuum proof and the
product-indexed moment proof at their four actual phases. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

open ExteriorPulse (turn)
open FockBasis (M₁ M₂)

def split : Alphabet g r ≃ FockBasis.Alphabet g r where
  toFun i := if i.1 = 0 then .inl i.2 else .inr i.2
  invFun := Sum.elim (fun j => (0,j)) (fun j => (1,j))
  left_inv := by
    rintro ⟨i,x⟩
    fin_cases i <;> simp
  right_inv := by
    rintro (i|i) <;> simp

def letterM (g r : ℕ) (v : Choice) : FockBasis.Full ℂ g r :=
  ExteriorPulse.D _ _ (turn v.2.2) * (if v.2.1 then M₂ ℂ g r else M₁ ℂ g r)

theorem color_entry (hg : ∃ b : ℕ, g = 2^b) (v : Choice) (x y : Fin g) :
    (colors hg v 1).val x y =
      turn v.2.2 * (if v.2.1 then star (FockCoupling.walsh y x) else (1 : Haar.Mat g) x y) := by
  have h : ((HaarDynamics.walshGroup g hg)⁻¹).val =
      star (HaarDynamics.walshGroup g hg).val := rfl
  rcases v with ⟨w,q,t⟩
  cases q <;> simp [colors,tint,smul_mul_assoc,h,HaarDynamics.walshGroup_entry]

theorem basis_entry (hg : ∃ b : ℕ, g = 2^b) (v : Choice) (i j : Alphabet g r) :
    (tag r hg v).matrix i j = letterM g r v (split i) (split j) := by
  rcases v with ⟨w,q,t⟩
  rcases i with ⟨i,x,u⟩
  rcases j with ⟨j,y,v⟩
  have hx (s : Choice) : (colors hg s 0).val = 1 := by simp [colors]
  fin_cases i <;> fin_cases j <;> cases q <;>
    simp [letterM,ExteriorPulse.D,M₁,M₂,Matrix.fromBlocks_multiply,FockBasis.W,
      split,tag,HaarExpand.blocks,Numerical.matrix,color_entry,hx,
      swap,Matrix.one_apply,smul_mul_assoc,Equiv.swap_apply_def]
  all_goals by_cases e : u = v <;> by_cases d : x = y <;> simp [e,Ne.symm,d]

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Raw
section

/-! A common interface to the Fourier pulses and the schedule.
M and H in this file are independent of the group-size certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

open FockBasis (change)

def M (k l g r : ℕ) (v : Choice) : ExteriorHaar.Word k l g r :=
  Matrix.of fun i j => letterM g r v (split i) (split j) • 1

theorem M_eq (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (v : Choice) :
    M k l g r v = num _ (tag r hg v) := by
  apply Matrix.ext
  intro i j
  simp only [num,M,Matrix.of_apply,basis_entry]

theorem M_dagger (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (v : Choice) :
    (M k l g r v)ᴴ = num _ (tag r hg v).dagger := by
  rw [M_eq k l r hg]
  apply Matrix.ext
  intro i j
  simp only [num,Numerical.dagger_matrix,Matrix.conjTranspose_apply,Matrix.of_apply,star_smul,star_one]

def H (k l g r : ℕ) (dual : Bool) (v : Choice) : Module.End ℂ (W k l g r) :=
  JR k l dual v.1 (change (M k l g r v) (fieldWord k l g r v.2.1))

def T (k l g r : ℕ) (dual : Bool) (v : Choice) : ExteriorHaar.Word k l g r :=
  M k l g r v * dataWord k l g r dual v.1 * (M k l g r v)ᴴ

theorem actual_H (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice) :
    (install k l r hg dual v).H = H k l g r dual v := by
  rw [install_H,H,change,M_dagger k l r hg,M_eq k l r hg]

theorem actual_T (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice) :
    (install k l r hg dual v).X = T k l g r dual v := by
  rw [T,M_dagger k l r hg,M_eq k l r hg]
  exact moved_source k l r hg dual v

def generator (k l g r : ℕ) (dual : Bool) (v : Choice) : Op (W k l g r) :=
  LinearMap.toContinuousLinearMap (H k l g r dual v)

theorem actual_generator (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice) :
    (install k l r hg dual v).hamilton = generator k l g r dual v := by
  rw [Physical.hamilton,actual_H,generator]

theorem actual_self (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice) :
    IsSelfAdjoint (generator k l g r dual v) := by
  rw [← actual_generator k l r hg]
  exact Physical.self _ (install_data v dual) (install_field v dual)

noncomputable def bracketList (k l g r : ℕ) (dual : Bool) (v : Choice) : List Choice → Module.End ℂ (W k l g r)
  | [] => H k l g r dual v
  | p::ps => bracket (H k l g r dual p) (bracketList k l g r dual v ps)

theorem actual_nested (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice)
    (ps : List Choice) :
    nested (install k l r hg dual v) (ps.map (install k l r hg dual)) =
      bracketList k l g r dual v ps := by
  induction ps with
  | nil => exact actual_H k l r hg dual v
  | cons _ _ ih => rw [List.map_cons,nested,bracketList,ih,actual_H]

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Estimates
section

/-! The moment estimates in the original letters. All matrix angles
are concrete. The measurements take place after an arbitrary variable
prefix, with the spectator and randomness retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

open HaarFinalParam
variable {L c K D j h : ℕ} {a C : ℝ}

def pulseOp {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (K : Op V) (t : ℝ) : Op V := NormedSpace.exp (((-Complex.I)*(t:ℂ)) • K)

theorem pulse_signed {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (K : Op V) (t : ℝ) : pulseOp K t = phase K (-t) := by
  rw [pulseOp,phase,Complex.ofReal_neg,neg_mul,neg_mul,mul_comm Complex.I]

def trajectory (dual : Bool) (dist : Haar.Design (g*r))
    (p : ℕ → Choice) (t : ℕ → ℝ) (h : ℕ) (ψ : States k l g r) (z : Fin dist.n) :=
  run (generator k l g r dual ∘ p) t (ExteriorHaar.seed dual dist ψ z) h

theorem trajectory_succ (dual : Bool) (dist : Haar.Design (g*r))
    (p : ℕ → Choice) (t : ℕ → ℝ) (h : ℕ) (ψ : States k l g r) (z : Fin dist.n) :
    trajectory dual dist p t (h+1) ψ z =
    pulseOp (generator k l g r dual (p h)) (t h)
      (trajectory dual dist p t h ψ z) := by
  rw [trajectory,run,pulse_signed]
  rfl

theorem trajectory_zero (dual : Bool) (dist : Haar.Design (g*r))
    (p : ℕ → Choice) (t : ℕ → ℝ) (ψ : States k l g r) (z : Fin dist.n) :
    trajectory dual dist p t 0 ψ z =
      initial (HaarPair.basisChange k l dual (dist.U z) (retained dist ψ z)) := rfl

theorem moment_estimates {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → Choice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := HaarDynamics.chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hj : j ≤ D) (hk : k ≤ K) (hm : l ≤ K) (hk' : k ≤ j*D) (hm' : l ≤ j*D)
    (hh : h ≤ cap L c) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (ht : ∀ i < h, |t i| ≤ duration L c) :
    let test := fun (A : Module.End ℂ (W k l g r)) (b : ℝ) =>
      let y := fun i => WithLp.toLp 2 (fun z => A (trajectory dual dist p t h (x i) z))
      (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ b
    let M := fun n : ℕ => Real.exp ((4*(a+1))*L) * ((L:ℝ)^(degree c))^n
    (∀ (q : Choice) (ps : List Choice), ps.length+1 ≤ L+1 →
      test (bracketList k l g r dual q ps) (M (ps.length+1))) ∧
    (∀ q : Choice, test ((pinch group (T k l g r dual q))^(2*L)).trace (M L)) := by
  have z := schedule hg hr dual dist x p t hL ha hl hD hC hd hj hk hm hk' hm' hh hx ht
  simp only [actual_generator,actual_nested,actual_T] at z
  exact z

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Counts
section

/-! Signed group numbers commute with every pinched matrix entry, the
full pulse Hamiltonian and the even trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)

def count (a : Fin g) : Module.End ℂ E :=
  ∑ i ∈ HaarTail.group r a, p.A i i

def Y := pinch group p.X

theorem count_entry (a : Fin g) (i j : Alphabet g r) (hi : group i = group j) :
    Commute (p.count a) (p.A i j) := by
  apply sub_eq_zero.mp
  change bracket (∑ b ∈ HaarTail.group r a, p.A b b) (p.A i j) = 0
  rw [bracket_sum_left]
  simp only [p.law _ _ _ _,sum_sub_distrib,sum_ite_eq',sum_ite_eq]
  unfold group at hi
  simp [HaarTail.group,hi]

theorem count_commute (a b : Fin g) : Commute (p.count a) (p.count b) :=
  Commute.sum_right _ _ _ fun i _ => p.count_entry a i i rfl

theorem count_hamiltonian (a : Fin g) : Commute (p.count a) p.H := by
  unfold H coupling J
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases hi : group i = group j
  · refine (p.count_entry a i j hi).mul_right ?_
    apply Commute.smul_right
    exact Commute.sum_left _ _ _ fun x _ => p.independent x x j i
  · rw [HaarPulse.T,p.blocks.outside _ _ (Ne.symm hi),smul_zero,mul_zero]
    exact Commute.zero_right _

theorem Y_entry (i j : Alphabet g r) :
    p.Y i j = if group i = group j then (r:ℂ)⁻¹ • p.A j i else 0 := rfl

theorem count_power (a : Fin g) (n : ℕ) (i j : Alphabet g r) :
    Commute (p.count a) ((p.Y^n) i j) := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply Commute.sum_right
    intro u _
    refine (ih i u).mul_right ?_
    rw [p.Y_entry]
    split
    · next h => exact (p.count_entry a j u h.symm).smul_right _
    · exact Commute.zero_right _

theorem count_trace (a : Fin g) (n : ℕ) :
    Commute (p.count a) (p.Y^n).trace :=
  Commute.sum_right _ _ _ fun i _ => p.count_power a n i i

theorem trace_count (a : Fin g) :
    (∑ i ∈ HaarTail.group r a, p.Y i i) = (r:ℂ)⁻¹ • p.count a := by
  simp only [count,Y_entry,if_true,smul_sum]

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Central
section

/-! Invariance of the full trace under every generator of each
within-group unitary action. This permits the highest-weight estimate
to be applied throughout the corresponding cyclic module. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)

theorem block_central (i j : Alphabet g r) :
    Commute (Matrix.scalar _ (p.A i j) + Matrix.single i j 1) p.X := by
  change _ * _ = _ * _
  apply Matrix.ext
  intro x y
  rw [add_mul,mul_add,Matrix.add_apply,Matrix.add_apply,Matrix.scalar_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  have he : p.A i j * p.X x y - p.X x y * p.A i j =
      (p.X * Matrix.single i j (1 : Module.End ℂ E)) x y -
        (Matrix.single i j (1 : Module.End ℂ E) * p.X) x y := by
    change bracket (p.A i j) _ = _
    rw [X,entry,Matrix.of_apply,HaarPulse.T,HaarQuadrature.br_scale,p.law]
    by_cases hx : x = i <;> by_cases hy : y = j <;>
      simp [Matrix.mul_apply,Matrix.single_apply,entry,HaarPulse.T,hx,hy,
        eq_comm (a:=i) (b:=x),eq_comm (a:=j) (b:=y),ite_and,mul_ite,ite_mul,smul_sub]
  exact (sub_eq_sub_iff_add_eq_add.mp he).trans (add_comm _ _)

theorem central (n : ℕ) (i j : Alphabet g r) (h : group i = group j) :
    Commute (p.A i j) (p.Y^n).trace := by
  have hs : Supported group (Matrix.single i j (1 : Module.End ℂ E)) := by
    intro x y he
    simp only [Matrix.single_apply]
    split
    · next e => exact False.elim (he (by rw [←e.1,←e.2,h]))
    · rfl
  have hy := (pin_commute hs (p.block_central i j)).pow_right n
  have he := congrArg Matrix.trace hy.eq
  rw [add_mul,mul_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_single_mul,
    Matrix.trace_mul_single,one_smul,MulOpposite.op_one,one_smul,add_left_inj] at he
  apply sub_eq_zero.mp
  change bracket (p.A i j) (p.Y^n).trace = 0
  rw [scalar_trace,bracket,Matrix.trace_sub]
  exact sub_eq_zero.mpr he

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Sectors
section

/-! Finite spectral cuts for the collective exterior system. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)

open HaarTail (Sectors Flag)
variable [FiniteDimensional ℂ E] [CompleteSpace E]

def bare : Op E →ₐ[ℂ] Module.End ℂ E where
  toFun A := A.toLinearMap
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def sectors (N : Module.End ℂ E) (h : IsSelfAdjoint N) : Sectors N :=
  HaarTail.decompose (bare (E:=E)) (LinearMap.toContinuousLinearMap N)
    ((LinearMap.isSelfAdjoint_toContinuousLinearMap_iff N).mpr h)

omit [CompleteSpace E] in
theorem symm {N : Module.End ℂ E} (h : IsSelfAdjoint N) (x y : E) :
    ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,show star N = N from h]

variable (ha : AdjointUnits p.A)
omit [CompleteSpace E] in
theorem Y_adjoint (ha : AdjointUnits p.A) : p.Yᴴ = p.Y := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply]
  exact pin_adj p.X (transposed_adj ha) j i

omit [CompleteSpace E] in
theorem paired (ha : AdjointUnits p.A) : HaarTail.Paired p.Y := by
  intro i j x y
  rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint]
  exact congrArg (fun A : Module.End ℂ E => ⟪x,A y⟫_ℂ) (pin_adj p.X (transposed_adj ha) i j)

omit [CompleteSpace E] in
theorem trace_self (ha : AdjointUnits p.A) (n : ℕ) :
    IsSelfAdjoint (p.Y^n).trace := by
  rw [isSelfAdjoint_iff,← Matrix.trace_conjTranspose,Matrix.conjTranspose_pow,p.Y_adjoint ha]

omit [CompleteSpace E] in
theorem count_self (ha : AdjointUnits p.A) (a : Fin g) : IsSelfAdjoint (p.count a) := by
  rw [isSelfAdjoint_iff,count,star_sum]
  exact sum_congr rfl fun i _ => ha i i

def cutFlag (N : Module.End ℂ E) (h : IsSelfAdjoint N) (B : ℝ) : Module.End ℂ E :=
  (sectors N h).high B

theorem cut_flag (N : Module.End ℂ E) (h : IsSelfAdjoint N) (B : ℝ) : Flag (cutFlag N h B) :=
  ⟨(sectors N h).high_self (symm h) B,(sectors N h).high_idempotent (symm h) B⟩

theorem cut_commute {N T : Module.End ℂ E} (h : IsSelfAdjoint N) (B : ℝ)
    (ht : Commute N T) : Commute (cutFlag N h B) T :=
  (sectors N h).high_commute (symm h) B ht

end FourierSchur.ExteriorFlow.Physical

end
end
