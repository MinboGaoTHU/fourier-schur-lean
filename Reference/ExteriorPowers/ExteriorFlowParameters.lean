import Reference.ExteriorPowers.ExteriorHaarOpen
import Reference.HarmonicAnalysis.HaarGramBound
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.HarmonicAnalysis.HaarFinalTraceGroup

-- Exterior Flow Parameters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same m, ρ and duration as in H.3 suffice for the exterior
conjugations. We use HaarFinalParam.weak_decay without changing the
degree or duration exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarFinalParam
open HaarFlow (factor err err_nonneg)
variable {g r h d c L n : ℕ} {a M : ℝ}

def crude (g r : ℕ) : ℝ := 2*((g*r:ℕ):ℝ)*(3*((g*r:ℕ):ℝ))

theorem crude_nonneg (g r : ℕ) : 0 ≤ crude g r := by sorry

theorem time_small (hL : 240 ≤ L) (hh : h ≤ cap L c) :
    h * (2*duration L c * (1 + 8*radius L c^2)) ≤ 1/2 := by sorry

theorem charge_room {T ρ : ℝ} (hT : 0 ≤ T) (hρ : 1 ≤ ρ) :
    crude g r ≤ loss g r h d ρ T ∧ (g:ℝ) ≤ loss g r h d ρ T ∧
    g*(2*ρ^2) ≤ loss g r h d ρ T := by sorry

theorem trace_error [NeZero g] [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hd : d ≤ 2*L+2) (hn : n ≤ 2*d) :
    let ρ := radius L c
    let B := loss g r h d ρ (duration L c)
    let δ := factor g (crude g r)^h * err (cut L c) g r ρ
    (2*((g*r:ℕ):ℝ))^2*(d*B^n*δ) ≤ Real.exp (-(L:ℝ)) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform exterior second moment, with the extra matching multiplicity absorbed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

variable [NeZero g] [NeZero r] {D : Design (g*r)}

theorem sandwich_bound (P : OpenProduct b c g r n) (A B : Numerical g r)
    (hR : FullRegime m D) (hd : 0 < d) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 3*d) (hb : b ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ‖evaluate P.dual D ψ (num A k l * matrix P k l * num B k l)‖ ^ 2 ≤
      2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) * 2^(c+c) := by sorry

theorem absorb (h : c ≤ 3*d) :
    (48*d:ℝ)^(48*d) * 2^(c+c) ≤ (60*d:ℝ)^(48*d) := by sorry

variable {dual : Bool} {X : Word k l g r}
theorem h_one (h : ExteriorFlow.Product (generators k l g r dual) d u X)
    (hR : FullRegime m D) (hdm : d ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ‖evaluate dual D ψ X‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (60*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Moments
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Analogue of H.3 for the exterior pulse prefix, with the original
powers of L and the original cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops HaarFinalParam
open HaarFlow (Bounded factor err err_nonneg)
variable {g r m d u n h c L : ℕ} {a : ℝ}
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Seed (Op E) g r} {ψ : E} {X : Op E} {tr : E →ₗ[ℂ] V}

theorem Word.pull {U : unitary (Op E)} (hw : Word Ω (start Ω) d u n X) (hu : Fixed Ω U) :
    Word Ω (frame Ω U) d u n (pull U X) := by sorry

structure Ready (Ω : Seed (Op E) g r) (ψ : E) (tr : E →ₗ[ℂ] V) (L c : ℕ) : Prop where
  initial : Initial Ω (cut L c) (radius L c) (observe ψ) tr
  num : ∀ j, Bounded 1 (Ω.num j).toLinearMap
  data : ∀ w, Bounded (crude g r) (Ω.data w).toLinearMap
  aux : ∀ q, Bounded (crude g r) (Ω.aux q).toLinearMap
  trace : ∀ x, ‖tr x‖ ≤ (2*((g*r:ℕ):ℝ))^2 * ‖x‖

variable [NeZero g] [NeZero r]

theorem trace_bound (p : ℕ → Pulse Ω (crude g r)) (t : ℕ → ℝ)
    (hi : Ready Ω ψ tr L c) (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hd : d ≤ 2*L+2) (hn : n ≤ 2*d) (hw : Word Ω (start Ω) d u n X) :
    ‖tr (pull (prior p t h) X ψ)‖ ≤
      2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^d * (g:ℝ)^u) + Real.exp (-(L:ℝ)) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Moment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The initial hypothesis of H.3 for arbitrary exterior products, with the paper's radius. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open HaarFinalParam (cut cap)
variable {L : ℕ}
theorem cut_tight (hL : 240 ≤ L) (c : ℕ) :
    60*(cut L c + 1) ≤ L^(c+4) := by sorry

theorem radius_bound (hL : 240 ≤ L) (hd : d ≤ cut L c+1) :
    (60*d:ℝ)^(48*d) ≤ (HaarFinalParam.radius L c ^ d) ^ 2 := by sorry

variable [NeZero g] [NeZero r] {D : Design (g*r)}
theorem initial_moment (hL : 240 ≤ L) (hR : FullRegime (cut L c) D)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (dual : Bool)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) (d u : ℕ) (X : Word k l g r)
    (h : ExteriorFlow.Product (generators k l g r dual) d u X) (hd : d ≤ cut L c + 1) :
    Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (seed dual D ψ z)‖^2) ≤
      Real.sqrt (2*((g*r:ℕ):ℝ)) * (HaarFinalParam.radius L c^d * g^u) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Columns
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Column amplification with all design seeds retained. The action of a
monomial on the diagonal initial columns has precisely its matrix-entry
second moment, so that H.1 needs to provide only the latter estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Finset HaarLoops
open HaarAction (Space)
variable {g r n d u m : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def columns (φ : Fin n → W) : Space g r n W :=
  WithLp.toLp 2 fun z => WithLp.toLp 2 fun i => if i = z.2 then φ z.1 else 0

variable [FiniteDimensional ℂ W]

def lift (n : ℕ) : HaarAction.Mat g r W →ₐ[ℂ] Op (Space g r n W) where
  toFun X := LinearMap.toContinuousLinearMap (HaarAction.act n X)
  map_one' := by ext x : 1; change HaarAction.act n 1 x = _; rw [map_one]; rfl
  map_zero' := by ext x : 1; change HaarAction.act n 0 x = _; rw [map_zero]; rfl
  map_add' A B := by
    ext x : 1
    change HaarAction.act n (A+B) x = _
    rw [map_add]
    rfl
  map_mul' A B := by
    ext x : 1
    change HaarAction.act n (A*B) x = _
    rw [map_mul]
    rfl
  commutes' c := by
    ext x : 1
    change HaarAction.act n (algebraMap ℂ _ c) x = _
    rw [AlgHom.commutes]
    rfl

def Seed.lift (D : Seed (HaarAction.Mat g r W) g r) (n : ℕ) :
    Seed (Op (Space g r n W)) g r where
  data w := ExteriorFlow.lift (g:=g) (r:=r) (W:=W) n (D.data w)
  aux q := ExteriorFlow.lift (g:=g) (r:=r) (W:=W) n (D.aux q)
  num a := ExteriorFlow.lift (g:=g) (r:=r) (W:=W) n (D.num a)

variable {D : Seed (HaarAction.Mat g r W) g r}

theorem lift_pin (D : Seed (HaarAction.Mat g r W) g r)
    (n : ℕ) (X : HaarAction.Mat g r W) :
    lift (g:=g) (r:=r) (W:=W) n (D.pin X) = (D.lift n).pin (lift (g:=g) (r:=r) (W:=W) n X) := by sorry

theorem Product.descend {X : Op (Space g r n W)} (h : Product (D.lift n) d u X) :
    ∃ Y, Product D d u Y ∧ lift (g:=g) (r:=r) (W:=W) n Y = X := by sorry

theorem lift_entry (φ : Fin n → W) (X : HaarAction.Mat g r W)
    (z : Fin n × Alphabet g r) (i : Alphabet g r) :
    lift (g:=g) (r:=r) (W:=W) n X (columns φ) z i = X i z.2 (φ z.1) := by sorry

theorem lift_norm (φ : Fin n → W) (X : HaarAction.Mat g r W) :
    ‖lift (g:=g) (r:=r) (W:=W) n X (columns φ)‖ =
      Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (φ z)‖^2) := by sorry

theorem lift_trace (φ : Fin n → W) (X : HaarAction.Mat g r W) (z : Fin n) :
    HaarAction.trace g r n W (lift (g:=g) (r:=r) (W:=W) n X (columns φ)) z = ∑ i, X i i (φ z) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Converting the auxiliary/data moment estimates to the common
hypotheses of H.3. The diagonal trace estimate follows from the ordinary
matrix-entry estimate by Cauchy–Schwarz. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Finset HaarLoops HaarFinalParam
open HaarAction (Space)
open HaarFlow (Bounded)
variable {g r n m L c : ℕ} {ρ : ℝ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {φ : Fin n → W} {D : Seed (HaarAction.Mat g r W) g r}

theorem lift_initial (hr : 1 ≤ ρ)
    (ha : ∀ d u X, Product D d u X → d ≤ m+1 →
      Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (φ z)‖^2) ≤
        Real.sqrt (2*((g*r:ℕ):ℝ)) * (ρ^d * g^u)) :
    Initial (D.lift n) m ρ (observe (columns φ)) (HaarAction.trace g r n W) := by sorry

theorem lift_bound (n : ℕ) (X : HaarAction.Mat g r W)
    (hX : ∀ i j, Bounded (3*((g*r:ℕ):ℝ)) (X i j)) :
    Bounded (crude g r) (lift (g:=g) (r:=r) (W:=W) n X).toLinearMap := by sorry

theorem lift_ready [NeZero g] [NeZero r] (hL : 240 ≤ L)
    (hn : D.num = HaarAction.num W)
    (hx : ∀ w i j, Bounded (3*((g*r:ℕ):ℝ)) (D.data w i j))
    (hc : ∀ q i j, Bounded (3*((g*r:ℕ):ℝ)) (D.aux q i j))
    (ha : ∀ d u X, Product D d u X → d ≤ cut L c + 1 →
      Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (φ z)‖^2) ≤
        Real.sqrt (2*((g*r:ℕ):ℝ)) * (radius L c^d * g^u)) :
    Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar On Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The data action on every alternating-register fiber. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

variable {H X : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem pair_right_one (D : Op H) (v : Fibers X H) (i : X) :
    pair D (1 : Fock.Op X) v i = D (v i) := by sorry

def onData (X H : Type) [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Op H →ₐ[ℂ] Module.End ℂ (Fibers X H) where
  toFun D := pair D 1
  map_one' := pair_one
  map_mul' D E := by rw [← pair_mul,one_mul]
  map_zero' := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [pair_right_one]
  map_add' D E := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [pair_right_one]
  commutes' z := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [Algebra.algebraMap_eq_smul_one,pair_right_one]

theorem onData_apply (D : Op H) (v : Fibers X H) (i : X) :
    onData X H D v i = D (v i) := by sorry

theorem onData_bounded (D : Op H) {K : ℝ} (h : ‖D‖ ≤ K) (v : Fibers X H) :
    ‖onData X H D v‖ ≤ K * ‖v‖ := by sorry

theorem onData_star [FiniteDimensional ℂ H] [CompleteSpace H] (D : Op H) :
    star (onData X H D) = onData X H (star D) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Removing the extra alphabet and column indices in the physical
moment estimate. At each prefix the exact state sees exp(-itH) in
chronological order, including the retained seed register. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset
open HaarAction (Space)
variable {g r n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
  {Ω : Seed (Op (Space g r n W)) g r} {M : ℝ}

def read (z : Fin n × Alphabet g r) (i : Alphabet g r) : Space g r n W →L[ℂ] W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x z i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit [CompleteSpace W] in
theorem scalar_action (K : Op W) (z : Fin n × Alphabet g r) (i : Alphabet g r)
    (x : Space g r n W) :
    lift (g:=g) (r:=r) (W:=W) n (Matrix.scalar _ K.toLinearMap) x z i = K (x z i) := by sorry

theorem phase_action (K : Op W) (t : ℝ) (z : Fin n × Alphabet g r) (i : Alphabet g r)
    (x : Space g r n W) :
    phase (lift (g:=g) (r:=r) (W:=W) n (Matrix.scalar _ K.toLinearMap)) t x z i =
      phase K t (x z i) := by sorry

noncomputable def run (H : ℕ → Op W) (t : ℕ → ℝ) (x : W) : ℕ → W
  | 0 => x
  | i+1 => phase (H i) (-(t i)) (run H t x i)

def OnColumns (p : ℕ → Pulse Ω M) (H : ℕ → Op W) :=
  ∀ i, (p i).H = lift (g:=g) (r:=r) (W:=W) n (Matrix.scalar _ (H i).toLinearMap)

variable {p : ℕ → Pulse Ω M} {H : ℕ → Op W}

theorem prior_apply (hp : OnColumns p H) (t : ℕ → ℝ) (h : ℕ)
    (z : Fin n × Alphabet g r) (i : Alphabet g r) (x : Space g r n W) :
    star (prior p t h : Op (Space g r n W)) x z i = run H t (x z i) h := by sorry

theorem prior_columns (hp : OnColumns p H) (t : ℕ → ℝ) (h : ℕ) (φ : Fin n → W) :
    star (prior p t h : Op (Space g r n W)) (columns φ) =
      columns (g:=g) (r:=r) (fun z => run H t (φ z) h) := by sorry

theorem trace_unitary (hp : OnColumns p H) (hh : ∀ i, IsSelfAdjoint (H i))
    (t : ℕ → ℝ) (h : ℕ) (x : Space g r n W) :
    ‖HaarAction.trace g r n W ((prior p t h : Op (Space g r n W)) x)‖ =
      ‖HaarAction.trace g r n W x‖ := by sorry

theorem actual_norm (hp : OnColumns p H) (hh : ∀ i, IsSelfAdjoint (H i))
    (t : ℕ → ℝ) (h : ℕ) (φ : Fin n → W) (X : HaarAction.Mat g r W) :
    ‖HaarAction.trace g r n W
      (pull (prior p t h) (lift (g:=g) (r:=r) (W:=W) n X) (columns φ))‖ =
      Real.sqrt (∑ z, ‖X.trace (run H t (φ z) h)‖^2) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unscaled moved data units, the transposed normalized matrix and the common global bound. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open HaarPulse (collective collective_law collective_star moved moved_law moved_star)
open Collective (Independent UnitsLaw AdjointUnits bracket)

theorem data_entry (dual w : Bool) (i j : Alphabet g r) :
    dataWord k l g r dual w i j =
      onData (Register g r) (States k l g r)
        ((r:ℂ)⁻¹ • collective k l g r dual w (letterIndex j) (letterIndex i)) := by sorry

theorem data_bound [NeZero g] [NeZero r] (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (dual w : Bool) (i j : Alphabet g r) :
    HaarFlow.Bounded (3*((g*r:ℕ):ℝ)) ((generators k l g r dual).data w i j) := by sorry

scoped instance (priority := 1200) starEnd :
    StarRing (Module.End ℂ (W k l g r)) :=
  @LinearMap.instStarRingId ℂ (W k l g r) _ _ _ _

scoped instance (priority := 1200) starModuleEnd :
    StarModule ℂ (Module.End ℂ (W k l g r)) :=
  @LinearMap.instStarModuleId ℂ (W k l g r) _ _ _ _

variable (k l : ℕ) (dual w : Bool) (U : Haar.Group (2*(g*r)))

def movedData (i j : Alphabet g r) : Module.End ℂ (W k l g r) :=
  onData (Register g r) (States k l g r)
    (moved U (collective k l g r dual w) (letterIndex i) (letterIndex j))

theorem moved_law_data : UnitsLaw (movedData k l dual w U) := by sorry

theorem moved_adj_data : AdjointUnits (movedData k l dual w U) := by sorry

theorem moved_other {w' : Bool} (h : w ≠ w') (i j x y : Alphabet g r) :
    Commute (movedData k l dual w U i j) ((generators k l g r dual).data w' x y) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Expression
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Homogeneous trace expressions for Appendix I. The output of
one pinching may be reused as an unexposed auxiliary coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective
variable {g r d e u w : ℕ} {R : Type} [Ring R] [Algebra ℂ R]
variable {D : Seed (Mat g r R) g r} {X Y : Mat g r R}

/-- Numerical factors are free. Each pin removes one exposed letter. -/
inductive Expr (D : Seed (Mat g r R) g r) : ℕ → ℕ → Mat g r R → Prop
  | unit : Expr D 0 0 1
  | num (a : Numerical g r) : Expr D 0 0 (D.num a)
  | data (w : Bool) : Expr D 1 1 (D.data w)
  | aux (q : Bool) : Expr D 1 0 (D.aux q)
  | mul {d e u w : ℕ} {X Y : Mat g r R} :
      Expr D d u X → Expr D e w Y → Expr D (d+e) (u+w) (X*Y)
  | pin {d : ℕ} {X : Mat g r R} : Expr D d 1 X → Expr D d 0 (D.pin X)

theorem Expr.power (hx : Expr D 1 0 X) (i : ℕ) : Expr D i 0 (X^i) := by sorry

theorem Expr.allowed (h : Expr D d u X) : Product D d u X := by sorry

theorem Expr.lifted {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {D : Seed (HaarAction.Mat g r W) g r}
    {X : HaarAction.Mat g r W} (h : Expr D d u X) (n : ℕ) :
    ∃ j, j+u ≤ 2*d ∧ Word (D.lift n) (start (D.lift n)) d u j
      (lift (g:=g) (r:=r) (W:=W) n X) := by sorry

/-- The coefficient bound is an l¹ sum over the displayed expression.
Identical terms do not have to be collected. -/
inductive Expansion (D : Seed (Mat g r R) g r) (d u : ℕ) : ℝ → Mat g r R → Prop
  | atom {X : Mat g r R} : Expr D d u X → Expansion D d u 1 X
  | zero : Expansion D d u 0 0
  | add {a b : ℝ} {X Y : Mat g r R} : Expansion D d u a X → Expansion D d u b Y →
      Expansion D d u (a+b) (X+Y)
  | neg {a : ℝ} {X : Mat g r R} : Expansion D d u a X → Expansion D d u a (-X)

variable {a b : ℝ}

theorem Expansion.sub (hx : Expansion D d u a X) (hy : Expansion D d u b Y) :
    Expansion D d u (a+b) (X-Y) := by sorry

theorem Expansion.right (hx : Expansion D d u a X) (hy : Expr D e w Y) :
    Expansion D (d+e) (u+w) a (X*Y) := by sorry

theorem Expansion.left (hy : Expansion D e w a Y) (hx : Expr D d u X) :
    Expansion D (d+e) (u+w) a (X*Y) := by sorry

theorem Expansion.pin (hx : Expansion D d 1 a X) :
    Expansion D d 0 a (D.pin X) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical, unscaled group units have the adjoints and independence
needed for the two pulse channels. Their transpose divided by r is the
auxiliary matrix in the initial moment estimates. -/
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

open ExteriorFlow (group Blocks)

theorem field_adj (k l g r : ℕ) (q : Bool) : AdjointUnits (fieldUnits k l g r q) := by sorry

theorem field_independent (k l g r : ℕ) {a b : Bool} (h : a ≠ b) :
    Independent (fieldUnits k l g r a) (fieldUnits k l g r b) := by sorry

theorem field_commute (D : Op (States k l g r)) (q : Bool) (i j : Alphabet g r) :
    Commute (pair D 1) (fieldUnits k l g r q i j) := by sorry

theorem field_blocks (k l g r : ℕ) (q : Bool) : Blocks group (fieldUnits k l g r q) := by sorry

theorem field_entry (k l g r : ℕ) (q : Bool) :
    ExteriorFlow.entry r (fieldUnits k l g r q) = fieldWord k l g r q := by sorry

theorem field_moved (k l : ℕ) (dual w q : Bool) (U : Haar.Group (2*(g*r))) :
    Independent (movedData k l dual w U) (fieldUnits k l g r q) := by sorry

theorem field_data (k l g r : ℕ) (dual w q : Bool) :
    Independent (fun i j => dataWord k l g r dual w i j) (fieldUnits k l g r q) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Haar Regime
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The initial moment for rounded groups and promised capacities. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open HaarFinalParam (cut power bits)
variable {L K D j : ℕ} {a C : ℝ}

theorem grouped_sizes (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    NeZero g ∧ NeZero r ∧ ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L) ∧
    (∀ m j : ℕ, j ≤ D → m ≤ K → m ≤ j*D → m ≤ g*r*r) := by sorry

theorem grouped_regime [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    {dist : Haar.Design (g*r)} (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) :
    FullRegime (cut L c) dist := by sorry

theorem grouped_initial (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    {dist : Haar.Design (g*r)} (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := HaarDynamics.chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hj : j ≤ D) (hk : k ≤ K) (hl : l ≤ K) (hk' : k ≤ j*D) (hl' : l ≤ j*D)
    (dual : Bool) (ψ : States k l g r) (hψ : ‖ψ‖ = 1) (d u : ℕ) (X : Word k l g r)
    (h : ExteriorFlow.Product (generators k l g r dual) d u X) (hdm : d ≤ cut L c + 1) :
    Real.sqrt (∑ z, ∑ i, ∑ y, ‖X i y (seed dual dist ψ z)‖^2) ≤
      Real.sqrt (2*((g*r:ℕ):ℝ)) * (HaarFinalParam.radius L c^d * g^u) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Matrix expressions at a physical pulse in the moving basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective Finset
variable {g r : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {D : Seed (Mat g r R) g r}

structure Physical (D : Seed (Mat g r R) g r) where
  w : Bool
  q : Bool
  a : Numerical g r
  b : Numerical g r
  A : Alphabet g r → Alphabet g r → R
  B : Alphabet g r → Alphabet g r → R
  law : UnitsLaw A
  blocks : Blocks group B
  independent : Independent A B
  undo : D.num b * D.num a = 1
  source : entry r A = D.num a * D.data w * D.num b
  auxiliaries : entry r B = D.aux q
  numerical : ∀ i, D.num i = num R i
  other : ∀ i, i ≠ w → Commute (Matrix.scalar _ (coupling r A B)) (D.data i)
  idle : ∀ i, i ≠ q → Commute (Matrix.scalar _ (coupling r A B)) (D.aux i)

namespace Physical
variable (p : Physical D)

def H := coupling r p.A p.B
def S : Mat g r R := Matrix.scalar _ p.H
def X := entry r p.A
def C := entry r p.B
def P := D.pin p.X

theorem lawX : Commute (p.S+p.C) p.X := by sorry

theorem pinned_eq : pinch group p.X = p.P := by sorry

theorem lawP : Commute (p.S+p.C) p.P := by sorry

theorem lawC : Commute (p.S+p.P) p.C := by sorry

theorem scalar (i : Numerical g r) : Commute p.S (D.num i) := by sorry

theorem exprX : Expr D 1 1 p.X := by sorry

theorem exprC : Expr D 1 0 p.C := by sorry

theorem exprP : Expr D 1 0 p.P := by sorry

theorem moving : D.data p.w = D.num p.b * p.X * D.num p.a := by sorry

theorem hamiltonian [NeZero r] : p.H = (r:ℂ) • (p.X*p.C).trace := by sorry

end Physical
end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform full-space bound in the normalization of the moving frame. -/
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

open HaarFlow (Bounded)

theorem field_bound_exact (k l g r : ℕ) [NeZero r] (q : Bool) (i j : Alphabet g r) :
    Bounded (E:=W k l g r) (r:ℝ) (fieldWord k l g r q i j) := by sorry

theorem field_bound (k l : ℕ) [NeZero g] [NeZero r] (dual q : Bool) (i j : Alphabet g r) :
    Bounded (3*((g*r:ℕ):ℝ)) ((generators k l g r dual).aux q i j) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Bracket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All iterated brackets for the exterior coupling. Each active entry
splits into two signed products, preserving the exposed data count. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective Finset
variable {g r d u : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {D : Seed (Mat g r R) g r}
  {X Y : Mat g r R}

omit [Algebra ℂ R] in
theorem comm_from_law {H X Y : R} (h : Commute (H+Y) X) :
    bracket H X = X*Y-Y*X := by sorry

omit [Algebra ℂ R] in
theorem bracket_sandwich {H A B : R} (ha : Commute H A) (hb : Commute H B) (X : R) :
    bracket H (A*X*B) = A*bracket H X*B := by sorry

theorem empty_two {H : Mat g r R} (hx : Expr D d u X) (h : Commute H X) :
    Expansion D (d+1) u (1+1) (bracket H X) := by sorry

namespace Physical
variable (p : Physical D)

theorem on_word (w : Bool) : Expansion D 2 1 (1+1) (bracket p.S (D.data w)) := by sorry

theorem on_array (q : Bool) : Expansion D 2 0 (1+1) (bracket p.S (D.aux q)) := by sorry

theorem pin_comm (X : Mat g r R) : bracket p.S (D.pin X) = D.pin (bracket p.S X) := by sorry

theorem expand (hx : Expr D d u X) :
    Expansion D (d+1) u (2*d) (bracket p.S X) := by sorry

theorem expand_sum {a : ℝ} (h : Expansion D d u a X) :
    Expansion D (d+1) u (2*d*a) (bracket p.S X) := by sorry

end Physical
end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Groups
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Group decomposition in the very same space used for the moment bound. -/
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

open ExteriorPulse (Row)
open ExteriorFlow (coupling group)

def lettersByGroup (g r : ℕ) : Fin g × Row r ≃ Alphabet g r where
  toFun e := Sum.elim (fun i => (0,e.1,i)) (fun i => (1,e.1,i)) e.2
  invFun x := (group x,rowOf x)
  left_inv := by rintro ⟨γ,i|i⟩ <;> rfl
  right_inv := by rintro ⟨z,γ,i⟩; fin_cases z <;> rfl

abbrev Family (k l g r : ℕ) :=
  Alphabet g r → Alphabet g r → Module.End ℂ (W k l g r)

def localData (A : Family k l g r) (γ : Fin g) (i j : Row r) :=
  A (lettersByGroup g r (γ,i)) (lettersByGroup g r (γ,j))

def localField (k l r : ℕ) (q : Bool) (γ : Fin g) (i j : Row r) :=
  fibersAux (States k l g r) (sectorUnits (q,γ) i j)

theorem group_letter (γ : Fin g) (i : Row r) :
    group (lettersByGroup g r (γ,i)) = γ := by sorry

theorem row_letter (γ : Fin g) (i : Row r) :
    rowOf (lettersByGroup g r (γ,i)) = i := by sorry

theorem in_group (k l : ℕ) (q : Bool) (γ η : Fin g) (i j : Row r) :
    fieldUnits k l g r q (lettersByGroup g r (γ,i)) (lettersByGroup g r (η,j)) =
      if γ = η then localField k l r q γ i j else 0 := by sorry

def groupTerm (A : Family k l g r) (q : Bool) (γ : Fin g) :=
  (r:ℂ)⁻¹ • swapSum (localData A γ) (localField k l r q γ)

theorem split_groups (A : Family k l g r) (q : Bool) :
    coupling r A (fieldUnits k l g r q) = ∑ γ, groupTerm A q γ := by sorry

theorem split_dual_group (A : Family k l g r) (q : Bool) (γ : Fin g) :
    groupTerm (dual A) q γ =
      -(r:ℂ)⁻¹ • contractSum (localData A γ) (localField k l r q γ) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Trace expansion and absolute coefficient count for (7.7). -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective Finset
variable {g r : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {D : Seed (Mat g r R) g r}

noncomputable def nested (q : Physical D) : List (Physical D) → R
  | [] => q.H
  | p::ps => bracket p.H (nested q ps)

noncomputable def terms (q : Physical D) : List (Physical D) → Mat g r R
  | [] => q.X*q.C
  | p::ps => bracket p.S (terms q ps)

theorem scalar_trace (H : R) (X : Mat g r R) :
    bracket H X.trace = (bracket (Matrix.scalar _ H) X).trace := by sorry

theorem nested_trace [NeZero r] (q : Physical D) (ps : List (Physical D)) :
    nested q ps = (r:ℂ) • (terms q ps).trace := by sorry

theorem terms_estimate (q : Physical D) (ps : List (Physical D)) :
    Expansion D (ps.length+2) 1 ((2:ℝ)^ps.length * (ps.length+1).factorial) (terms q ps) := by sorry

theorem terms_count (k : ℕ) :
    (2:ℝ)^k * (k+1).factorial ≤ (4:ℝ)^(k+1) * (k+1).factorial := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Groups Commute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Different physical groups commute on arbitrary input states. -/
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

open ExteriorPulse (Row)
open ExteriorFlow (group)
variable {γ η : Fin g} {A : Family k l g r} {q : Bool}

theorem local_data_independent (ha : UnitsLaw A) (h : γ ≠ η) :
    Independent (localData A γ) (localData A η) := by sorry

theorem local_field_independent (k l r : ℕ) (q : Bool) (h : γ ≠ η) :
    Independent (localField k l r q γ) (localField k l r q η) := by sorry

theorem cross_independent (hi : Independent A (fieldUnits k l g r q)) (γ η : Fin g) :
    Independent (localData A γ) (localField k l r q η) := by sorry

theorem group_commute (ha : UnitsLaw A) (hi : Independent A (fieldUnits k l g r q))
    (h : γ ≠ η) : Commute (groupTerm A q γ) (groupTerm A q η) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Theorem
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both H.3 moment bounds at a common physical exterior prefix.
The alternating initial estimate enters only through Ready. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset HaarFinalParam FockUnitary
variable {g r n d u h L c : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
  {D : Seed (HaarAction.Mat g r W) g r} {φ : Fin n → W}
  {p : ℕ → Pulse (D.lift n) (crude g r)} {H : ℕ → Op W} {t : ℕ → ℝ}
  {a b : ℝ} {X : HaarAction.Mat g r W}

def measured (H : ℕ → Op W) (t : ℕ → ℝ) (h : ℕ) (φ : Fin n → W) :
    Module.End ℂ W →ₗ[ℂ] Multi (Fin n) W where
  toFun Y := WithLp.toLp 2 fun z => Y (run H t (φ z) h)
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl

variable [NeZero g] [NeZero r]

theorem norm_expression (hp : OnColumns p H) (hH : ∀ i, IsSelfAdjoint (H i))
    (hi : Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hd : d ≤ 2*L+2) (hw : Expr D d u X) :
    ‖measured H t h φ X.trace‖ ≤ 2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^d * (g:ℝ)^u) + 1 := by sorry

omit [FiniteDimensional ℂ W] [CompleteSpace W] [NeZero g] [NeZero r] in
theorem norm_expansion (M : ℝ) (Y : Module.End ℂ W →ₗ[ℂ] Multi (Fin n) W)
    (hw : ∀ Z, Expr D d u Z → ‖Y Z.trace‖ ≤ M)
    (hx : Expansion D d u b X) : ‖Y X.trace‖ ≤ b*M := by sorry

theorem bracket_moment (hp : OnColumns p H) (hH : ∀ i, IsSelfAdjoint (H i))
    (hi : Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : Physical D) (ps : List (Physical D)) (hj : ps.length+1 ≤ L+1) :
    ‖measured H t h φ (nested q ps)‖ ≤
      Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^(ps.length+1) := by sorry

theorem data_moment (hp : OnColumns p H) (hH : ∀ i, IsSelfAdjoint (H i))
    (hi : Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : Physical D) :
    ‖measured H t h φ ((pinch group q.X)^(2*L)).trace‖ ≤
      Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Groups Dual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The contragredient pulse uses the conjugate change of basis.
This accounts for the sign and transpose before reducing it to a swap. -/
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

open ExteriorFlow (coupling)
open HaarPulse (moved collective)

theorem moved_dual {s : ℕ} {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
    (U : Haar.Group s) (A : Fin s → Fin s → E) :
    moved U (dual A) = dual (moved (Matrix.UnitaryGroup.map_star U) A) := by sorry

theorem moved_data_dual (k l : ℕ) (U : Haar.Group (2*(g*r))) :
    movedData k l true true U =
      dual (movedData k l false true (Matrix.UnitaryGroup.map_star U)) := by sorry

def groupInteraction (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r))) (γ : Fin g) :=
  if w && d then
    -(r:ℂ)⁻¹ • contractSum
      (localData (movedData k l false w (Matrix.UnitaryGroup.map_star U)) γ)
      (localField k l r q γ)
  else
    (r:ℂ)⁻¹ • swapSum (localData (movedData k l false w U) γ) (localField k l r q γ)

theorem groupInteraction_eq (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r)))
    (γ : Fin g) :
    groupInteraction k l d w q U γ = groupTerm (movedData k l d w U) q γ := by sorry

theorem grouped_coupling (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r))) :
    coupling r (movedData k l d w U) (fieldUnits k l g r q) =
      ∑ γ, groupInteraction k l d w q U γ := by sorry

theorem grouped_commute (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r))) :
    Pairwise (fun γ η => Commute (groupInteraction k l d w q U γ)
      (groupInteraction k l d w q U η)) := by sorry

end FourierSchur.ExteriorHaar

end
end
