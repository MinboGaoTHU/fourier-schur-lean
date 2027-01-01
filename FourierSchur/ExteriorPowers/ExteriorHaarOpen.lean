import FourierSchur.ExteriorPowers.ExteriorSeedOrder
import FourierSchur.ExteriorPowers.ExteriorFlow
import FourierSchur.HarmonicAnalysis.HaarDesign
import FourierSchur.HarmonicAnalysis.Oscillator
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import FourierSchur.HarmonicAnalysis.HaarPolyWeight

-- Exterior Haar Open
section

/-! Closing endpoints across the adjoint and direct legs of a word. -/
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
open Assignment
abbrev Register (g r : ℕ) := ExteriorPulse.Register Unit (Bool × Fin g) r

def block (a idle : Bool) (x y : Alphabet g r) : Fock.Op (Register g r) :=
  ExteriorSeed.slot Unit a (flag x.1) (flag y.1) idle y.2.1 x.2.2 y.2.2

theorem block_star (a idle : Bool) (x y : Alphabet g r) (h : x.2.1 = y.2.1) :
    block a idle y x = star (block a idle x y) := by
  cases idle
  · simp [block,ExteriorSeed.slot,ExteriorSeed.entry,h,ExteriorPulse.C_star]
  · by_cases he : x.2.2 = y.2.2
    · simp [block,ExteriorSeed.slot,he]
    · simp [block,ExteriorSeed.slot,he,Ne.symm he]

variable (P : OpenProduct b c g r n) (x y : Assignment b c g r)

def aux := ordered fun j =>
  block (P.array j) (P.idle j) (x.1 (.inr j)) (x.2 (.inr j))

def setOK : Prop :=
  ∀ j, P.idle j = true → (x.1 (.inr j)).1 = (x.2 (.inr j)).1

def legal := setOK P x ∧ P.pinOK x ∧ OpenProduct.localOK x

theorem closed_sets :
    allows P.closed (sets (blend x y)) ↔ setOK P x ∧ setOK P y := by
  constructor
  · intro h
    exact ⟨fun j => by simpa only [OpenProduct.closed,sets,blend,left_aux,stitch_mirror,
        glue_left,eq_comm] using h (mirror j),
      fun j => by simpa only [OpenProduct.closed,sets,blend,right_aux,stitch_direct,
        glue_right] using h (direct j)⟩
  · intro h
    apply both
    · intro j
      simpa only [OpenProduct.closed,sets,blend,left_aux,stitch_mirror,glue_left,eq_comm] using h.1 j
    · intro j
      simpa only [OpenProduct.closed,sets,blend,right_aux,stitch_direct,glue_right] using h.2 j

theorem closed_legal :
    permits P.closed (blend x y) ↔ legal P x ∧ legal P y := by
  change allows P.closed (sets (blend x y)) ∧
    (∀ e ∈ P.closed.K, (lab (blend x y).1).1 e.1 = (lab (blend x y).2).1 e.2) ∧
      OpenProduct.localOK (blend x y) ↔ _
  rw [closed_sets,P.closed_pin x y,OpenProduct.closed_local]
  unfold legal
  tauto

theorem closed_aux (hu : OpenProduct.localOK x) :
    kernel P.closed (sets (blend x y)) (lab (blend x y).1) (lab (blend x y).2) =
      ExteriorSeed.expect (ExteriorPulse.vacuum (Bool × Fin g) r ()) (star (aux P x) * aux P y) := by
  have he : ordered (fun j => block (P.closed.array j) (P.closed.idle j)
        ((blend x y).1 (.inr j)) ((blend x y).2 (.inr j))) =
      star (aux P x) * aux P y := by
    apply ordered_gram
    · intro i
      simp only [OpenProduct.closed,blend,stitch_mirror,left_aux,glue_left]
      exact block_star _ _ _ _ (hu i)
    · intro i
      simp only [OpenProduct.closed,blend,stitch_direct,right_aux,glue_right]
  rw [← he]
  rfl

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Pulse
section

/-! The quantitative transport bound for signed physical pulses.
The commutation conditions will be supplied by the two unit laws. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.ExteriorFlow
open FockUnitary
open HaarFlow (Bounded factor conjugateAct)
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m : ℕ} {Ω : Seed 𝔸 g r}
   {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {L : 𝔸 →ₗ[ℂ] E} {R M v t δ : ℝ} {X C P H : Op E}

theorem signed_phase (t : ℝ) :
    ∃ a : ℝ, |t| *a = t ∧ ‖(a*Complex.I : ℂ)‖ ≤ 1 := by
  rcases le_total 0 t with h|h
  · exact ⟨1,by rw [abs_of_nonneg h,mul_one],by simp⟩
  · exact ⟨-1,by rw [abs_of_nonpos h,mul_neg_one,neg_neg],by simp⟩

variable [NeZero g]

theorem step_at (N : NumericalAction Ω L)
    (hX : Approx Ω L m 1 R (g*v) δ X.toLinearMap)
    (hC : Approx Ω L m 0 R v δ C.toLinearMap)
    (bx : Bounded M X.toLinearMap) (bc : Bounded M C.toLinearMap)
    (hp : P.toLinearMap = N.pinch X.toLinearMap)
    (sp : IsSelfAdjoint P) (sk : IsSelfAdjoint (P+C))
    (h₁ : Commute (H+C) X) (h₂ : Commute (H+C) P) (h₃ : Commute (H+P) C)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (hs : |t| *v ≤ 1/8) (ht : |t| ≤ 1/8) :
    Approx Ω L m 1 R (g*growth v |t|) (factor g M*δ) (evolve H t X).toLinearMap ∧
    Approx Ω L m 0 R (growth v |t|) (factor g M*δ) (evolve H t C).toLinearMap := by
  obtain ⟨a,ha,hz⟩ := signed_phase t
  have h := step (t:=|t|) N hX hC bx bc hz
  rw [← hp,← neg_mul,← Complex.ofReal_neg] at h
  have e := h (flow P sp a) (flow P sp (-a)) (flow (P+C) sk (-a)) (flow (P+C) sk a)
    hR hM hv hd (abs_nonneg t) hs ht
  have f (Y : Op E) :
      conjugateAct (flow (P+C) sk (-a)) (flow (P+C) sk a) Y.toLinearMap |t| =
        (evolve (P+C) (-t) Y).toLinearMap := by
    ext x
    change phase (P+C) (|t| * -a) (Y (phase (P+C) (|t| *a) x)) =
      phase (P+C) (-t) (Y (phase (P+C) (- -t) x))
    rw [mul_neg,ha,neg_neg]
  have first := conjugate_flow P sp a |t| X
  rw [ha] at first
  obtain ⟨_,hc,hx,_⟩ := solution h₁ h₂ h₃ t
  rw [hx,hc]
  rw [first,f,f] at e
  exact e

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Tensor
section

/-! Entrywise realization on the finite auxiliary register and all input data. -/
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

open FockDomain
variable {X H : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Fibers (X H : Type) [Fintype X] [NormedAddCommGroup H] := PiLp 2 fun _ : X => H

def pureTensor (v : Fock.Vec X) (x : H) : Fibers X H :=
  WithLp.toLp 2 (fun i => v i • x)

def pair (D : Op H) (A : Fock.Op X) : Module.End ℂ (Fibers X H) where
  toFun x := WithLp.toLp 2 (fun i => ∑ j, Fock.act A (Fock.basis j) i • D (x j))
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [smul_add,sum_add_distrib]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp [smul_sum,smul_comm c]

theorem pair_apply (D : Op H) (A : Fock.Op X) (v : Fibers X H) (i : X) :
    pair D A v i = ∑ j, Fock.act A (Fock.basis j) i • D (v j) := rfl

theorem pair_one : pair (1 : Op H) (1 : Fock.Op X) = 1 := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp [pair_apply,Fock.act_one,Fock.basis,Finsupp.single_apply,ite_smul]

theorem pair_mul (D E : Op H) (A B : Fock.Op X) :
    pair (D*E) (A*B) = pair D A * pair E B := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp only [Module.End.mul_apply,pair_apply,mul_apply_eq_comp,Fock.act_mul,
    map_sum,map_smul,smul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Fock.expand _ _ univ (subset_univ _) i,sum_smul]
  exact sum_congr rfl fun h _ => by rw [mul_comm, mul_smul]

theorem pair_pure (D : Op H) (A : Fock.Op X) (v : Fock.Vec X) (x : H) :
    pair D A (pureTensor v x) = pureTensor (Fock.act A v) (D x) := by
  apply PiLp.ext
  intro i
  rw [pair_apply]
  change (∑ j, Fock.act A (Fock.basis j) i • D (v j • x)) = (Fock.act A v i) • D x
  rw [Fock.expand _ _ univ (subset_univ _) i,sum_smul]
  exact sum_congr rfl fun j _ => by rw [map_smul, mul_comm, mul_smul]

theorem pure_inner (v w : Fock.Vec X) (x y : H) :
    inner ℂ (pureTensor v x) (pureTensor w y) =
      inner ℂ (inclusion X v) (inclusion X w) * inner ℂ x y := by
  rw [PiLp.inner_apply,lp.inner_eq_tsum,tsum_fintype,sum_mul]
  apply sum_congr rfl
  intro i _
  change inner ℂ (v i • x) (w i • y) = inner ℂ (v i) (w i) * _
  rw [inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

theorem pair_inner [CompleteSpace H] (D E : Op H) (A B : Fock.Op X) (v : Fock.Vec X) (x : H) :
    inner ℂ (pair D A (pureTensor v x)) (pair E B (pureTensor v x)) =
      ExteriorSeed.expect v (star A * B) * inner ℂ x ((star D * E) x) := by
  rw [pair_pure,pair_pure,pure_inner,ExteriorSeed.expect_adj,star_star,
    mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Stage
section

/-! Propagation along a signed physical prefix. The same time and the
same propagator transport the two words and both exterior arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops
open HaarFlow (Bounded err err_nonneg factor)
variable {g r m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {Ω : Seed (Op E) g r} {L : Op E →ₗ[ℂ] E} {R M v t δ : ℝ}

def observe (ψ : E) : Op E →ₗ[ℂ] E := (ContinuousLinearMap.apply ℂ E ψ).toLinearMap

def action (Ω : Seed (Op E) g r) (h : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (ψ : E) : NumericalAction Ω (observe ψ) where
  act a := (Ω.num a).toLinearMap
  bound := h
  exact_action _ _ := rfl

structure Frame (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  data : Bool → Op E
  aux : Bool → Op E

def start (Ω : Seed (Op E) g r) : Frame E := ⟨Ω.data,Ω.aux⟩
def moved (F : Frame E) (H : Op E) (t : ℝ) : Frame E :=
  ⟨fun i => evolve H t (F.data i),fun i => evolve H t (F.aux i)⟩

structure Stage (Ω : Seed (Op E) g r) (L : Op E →ₗ[ℂ] E)
    (m : ℕ) (R v δ : ℝ) (F : Frame E) : Prop where
  data : ∀ w, Approx Ω L m 1 R (g*v) δ (F.data w).toLinearMap
  aux : ∀ q, Approx Ω L m 0 R v δ (F.aux q).toLinearMap

variable {F : Frame E}

omit [CompleteSpace E] in
theorem Stage.mono {w ε : ℝ} (h : Stage Ω L m R v δ F)
    (hR : 0 ≤ R) (hv : v ≤ w) (hd : δ ≤ ε) :
    Stage Ω L m R w ε F :=
  ⟨fun i => (h.data i).mono hR (mul_le_mul_of_nonneg_left hv (by positivity)) hd,
   fun q => (h.aux q).mono hR hv hd⟩

variable [NeZero g] {ψ : E}

omit [CompleteSpace E] in
theorem initial_stage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {tr : E →ₗ[ℂ] V} {ρ : ℝ} (hi : Initial Ω m ρ (observe ψ) tr) :
    Stage Ω (observe ψ) m (ρ^2) (ρ^2) (err m g r ρ) (start Ω) := by
  constructor
  · intro w
    let p : Formula Ω := ⟨1,1,_,.data w⟩
    refine ⟨_,Poly.atom_order p,?_,hi.cutoff p rfl le_rfl _ (fun _ => rfl)⟩
    simp [Poly.atom_mass,p,Formula.weight,mul_comm]
  · intro q
    let p : Formula Ω := ⟨1,0,_,.aux q⟩
    refine ⟨_,Poly.atom_order p,?_,hi.cutoff p rfl (by exact Nat.zero_le _) _ (fun _ => rfl)⟩
    simp [Poly.atom_mass,p,Formula.weight]

omit [NeZero g] [CompleteSpace E] in
theorem observe_pin (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap) (ψ : E) (X : Op E) :
    (Ω.pin X).toLinearMap = (action Ω hn ψ).pinch X.toLinearMap := by
  ext x
  simp only [Seed.pin,NumericalAction.pinch,action,LinearMap.sum_apply,
    ContinuousLinearMap.coe_coe,_root_.sum_apply,mul_apply_eq_comp,
    Module.End.mul_apply]

theorem advance {H : Op E} (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (h : Stage Ω (observe ψ) m R v δ F)
    (w q : Bool) (a b : Numerical g r)
    (ha : Commute H (Ω.num a)) (hb : Commute H (Ω.num b))
    (hcancel : Ω.num b * Ω.num a = 1)
    (hw : ∀ i, i ≠ w → Commute H (F.data i))
    (hq : ∀ i, i ≠ q → Commute H (F.aux i))
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (hs : |t| *v ≤ 1/8) (ht : |t| ≤ 1/8) :
    let X := Ω.num a * F.data w * Ω.num b
    let C := F.aux q
    let P := Ω.pin X
    Bounded M X.toLinearMap → Bounded M C.toLinearMap →
    IsSelfAdjoint P → IsSelfAdjoint (P+C) →
    Commute (H+C) X → Commute (H+C) P → Commute (H+P) C →
    Stage Ω (observe ψ) m R (growth v |t|) (factor g M*δ) (moved F H t) := by
  intro X C P bx bc sp sk h₁ h₂ h₃
  let N := action Ω hn ψ
  have hx : Approx Ω (observe ψ) m 1 R (g*v) δ X.toLinearMap :=
    (h.data w).sandwich N a b
  obtain ⟨hd',hc'⟩ := step_at N hx (h.aux q) bx bc (observe_pin hn ψ X)
    sp sk h₁ h₂ h₃ hR hM hv hd hs ht
  have hf : 1 ≤ factor g M := le_add_of_nonneg_right (by positivity)
  have hy := h.mono hR (growth_ge hv (abs_nonneg t)) (le_mul_of_one_le_left hd hf)
  constructor
  · intro i
    change Approx _ _ _ _ _ _ _ (evolve H t (F.data i)).toLinearMap
    by_cases hi : i = w
    · subst i
      have he : evolve H t (F.data w) = Ω.num b * evolve H t X * Ω.num a := by
        unfold X
        rw [evolve_mul,evolve_mul,evolve_fixed ha,evolve_fixed hb]
        simp only [mul_assoc,← mul_assoc (Ω.num b) (Ω.num a),hcancel,one_mul,mul_one]
      rw [he]
      exact hd'.sandwich N b a
    · rw [evolve_fixed (hw i hi)]
      exact hy.data i
  · intro i
    change Approx _ _ _ _ _ _ _ (evolve H t (F.aux i)).toLinearMap
    by_cases hi : i = q
    · subst i
      exact hc'
    · rw [evolve_fixed (hq i hi)]
      exact hy.aux i

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Gram
section

/-! The energy of an actual matrix word is the cyclic Gram sum. -/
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

open Assignment
abbrev W (k l g r : ℕ) := Fibers (Register g r) (States k l g r)
abbrev Word (k l g r : ℕ) := HaarAction.Mat g r (W k l g r)
def initial (x : States k l g r) : W k l g r :=
  pureTensor (ExteriorPulse.vacuum (Bool × Fin g) r ()) x

def value (P : OpenProduct b c g r n) (u : Assignment b c g r) (k l : ℕ) :
    Module.End ℂ (W k l g r) :=
  (if legal P u then P.weight u else 0) • pair (P.data u k l 1) (aux P u)

def matrix (P : OpenProduct b c g r n) (k l : ℕ) : Word k l g r :=
  Matrix.of fun i j => ∑ u, if P.row u = i ∧ P.col u = j then value P u k l else 0

theorem sum_norm {I J H : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (row col : J → I) (term : J → Module.End ℂ H) (x : H) :
    (∑ i, ∑ j, ‖(∑ u : J, if row u = i ∧ col u = j then term u else 0) x‖^2) =
    (∑ u, ∑ v, if row u = row v ∧ col u = col v
      then inner ℂ (term u x) (term v x) else 0).re := by
  let T (a : I × I) (u : J) := (if row u = a.1 ∧ col u = a.2 then term u else 0) x
  have h (u v : J) : (∑ a : I × I, inner ℂ (T a u) (T a v)) =
      if row u = row v ∧ col u = col v then inner ℂ (term u x) (term v x) else 0 := by
    rw [sum_eq_single_of_mem (row v,col v) (mem_univ _)]
    · by_cases e : row u = row v ∧ col u = col v <;> simp [T,e]
    · rintro ⟨i,j⟩ _ ha
      have hh : ¬ (row v = i ∧ col v = j) := fun p => ha (Prod.ext p.1 p.2).symm
      simp [T,hh]
  simp_rw [← h]
  rw [← Fintype.sum_prod_type' (fun i j => ‖(∑ u : J, if row u = i ∧ col u = j then term u else 0) x‖^2)]
  conv_rhs => rw [← Fintype.sum_prod_type' (fun u v => ∑ a : I × I, inner ℂ (T a u) (T a v))]
  simp only [norm_sq_eq_re_inner (𝕜:=ℂ),LinearMap.sum_apply,sum_inner,inner_sum]
  conv_rhs => rw [sum_comm]
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

theorem weighted {X H : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D E : Op H) (A B : Fock.Op X) (v : Fock.Vec X) (x : H) (z w : ℂ) :
    inner ℂ (z • pair D A (pureTensor v x)) (w • pair E B (pureTensor v x)) =
      inner ℂ x ((star z * w * ExteriorSeed.expect v (star A * B)) • (star D * E) x) := by
  rw [inner_smul_left,inner_smul_right,inner_smul_right,pair_inner]
  simp only [starRingEnd_apply]
  ring

variable (P : OpenProduct b c g r n) (x y : Assignment b c g r)
theorem gram_summand (ψ : States k l g r) :
    (if P.row x = P.row y ∧ P.col x = P.col y then
      inner ℂ (value P x k l (initial ψ)) (value P y k l (initial ψ)) else 0) =
    inner ℂ ψ (summand P.closed k l 1 (blend x y) ψ) := by
  rw [summand,closed_legal,P.closed_weight]
  by_cases e : P.row x = P.row y ∧ P.col x = P.col y
  · by_cases hx : legal P x
    · by_cases hy : legal P y
      · rw [if_pos e,if_pos ⟨hx,hy⟩,if_pos e,P.closed_data,closed_aux P x y hx.2.2]
        simp only [value,if_pos hx,if_pos hy,LinearMap.smul_apply,initial,_root_.smul_apply]
        exact weighted _ _ _ _ _ ψ _ _
      · simp [value,hy]
    · simp [value,hx]
  · simp [e]

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Prefix
section

/-! Prefixes of the actual Heisenberg evolution. A physical pulse only
has to be checked on the initial operators. The transports, bounds and
matrix-unit identities are then inherited by every intermediate frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops NormedSpace
open HaarFlow (Bounded)
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {Ω : Seed (Op E) g r} {M : ℝ}

abbrev pull (U : unitary (Op E)) := Unitary.conjStarAlgAut ℂ (Op E) U

theorem phase_star {H : Op E} (h : IsSelfAdjoint H) (t : ℝ) : star (phase H t) = phase H (-t) := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℂ _
  change star H = H at h
  simp [phase,star_exp,star_smul,h]

theorem pull_phase (U : unitary (Op E)) (H : Op E) (t : ℝ) :
    pull U (phase H t) = phase (pull U H) t := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℂ _
  have hc : Continuous (pull U) :=
    (continuous_const.mul continuous_id).mul continuous_const
  rw [phase,phase,NormedSpace.map_exp _ hc,map_smul]

theorem pull_evolve (U : unitary (Op E)) (H : Op E) (t : ℝ) (X : Op E) :
    pull U (evolve H t X) = evolve (pull U H) t (pull U X) := by
  rw [evolve,evolve,map_mul,map_mul,pull_phase,pull_phase]

theorem pull_norm (U : unitary (Op E)) (X : Op E) (x : E) :
    ‖pull U X x‖ = ‖X (star (U:Op E) x)‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary U.property _

theorem pull_bound (U : unitary (Op E)) {X : Op E} (h : Bounded M X.toLinearMap) :
    Bounded M (pull U X).toLinearMap := by
  intro x
  change ‖pull U X x‖ ≤ M * ‖x‖
  rw [pull_norm]
  exact (h _).trans_eq (by rw [ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.star_mem U.property)])

def frame (Ω : Seed (Op E) g r) (U : unitary (Op E)) : Frame E :=
  ⟨fun i => pull U (Ω.data i),fun i => pull U (Ω.aux i)⟩

structure Pulse (Ω : Seed (Op E) g r) (M : ℝ) where
  H : Op E
  self : IsSelfAdjoint H
  w : Bool
  q : Bool
  a : Numerical g r
  b : Numerical g r
  undo : Ω.num b * Ω.num a = 1
  scalar : ∀ n, Commute H (Ω.num n)
  other : ∀ i, i ≠ w → Commute H (Ω.data i)
  idle : ∀ i, i ≠ q → Commute H (Ω.aux i)
  dataBound : Bounded M (Ω.num a * Ω.data w * Ω.num b).toLinearMap
  auxBound : Bounded M (Ω.aux q).toLinearMap
  pinned : IsSelfAdjoint (Ω.pin (Ω.num a * Ω.data w * Ω.num b))
  localSelf : IsSelfAdjoint (Ω.aux q)
  dataLaw : Commute (H+Ω.aux q) (Ω.num a * Ω.data w * Ω.num b)
  pinLaw : Commute (H+Ω.aux q) (Ω.pin (Ω.num a * Ω.data w * Ω.num b))
  auxLaw : Commute (H+Ω.pin (Ω.num a * Ω.data w * Ω.num b)) (Ω.aux q)

def Pulse.gate (p : Pulse Ω M) (t : ℝ) : unitary (Op E) :=
  ⟨phase p.H t, phase_unitary _ p.self t⟩

theorem frame_gate (p : Pulse Ω M) (U : unitary (Op E)) (t : ℝ) :
    frame Ω (U * p.gate t) = moved (frame Ω U) (pull U p.H) t := by
  have hx (X : Op E) : pull (U * p.gate t) X = evolve (pull U p.H) t (pull U X) := by
    rw [← pull_evolve, pull,Unitary.conjStarAlgAut_mul_apply]
    change pull U (phase p.H t * X * star (phase p.H t)) = _
    rw [phase_star p.self]
    rfl
  simp only [frame,moved,hx]

def Fixed (Ω : Seed (Op E) g r) (U : unitary (Op E)) : Prop := ∀ a, pull U (Ω.num a) = Ω.num a

theorem fixed_gate (p : Pulse Ω M) (t : ℝ) : Fixed Ω (p.gate t) := by
  intro a
  change phase p.H t * Ω.num a * star (phase p.H t) = _
  rw [phase_star p.self]
  exact evolve_fixed (p.scalar a) t

noncomputable def prior (p : ℕ → Pulse Ω M) (t : ℕ → ℝ) : ℕ → unitary (Op E)
  | 0 => 1
  | n+1 => prior p t n * (p n).gate (t n)

theorem prior_fixed (p : ℕ → Pulse Ω M) (t : ℕ → ℝ) (n : ℕ) : Fixed Ω (prior p t n) := by
  induction n with
  | zero => intro a; simp [prior,pull]
  | succ n ih =>
    intro a
    rw [prior,pull,Unitary.conjStarAlgAut_mul_apply]
    exact (congrArg _ (fixed_gate (p n) (t n) a)).trans (ih a)

theorem pull_pin {U : unitary (Op E)} (h : Fixed Ω U) (X : Op E) :
    pull U (Ω.pin X) = Ω.pin (pull U X) := by
  simp only [Seed.pin,map_sum,map_mul,h _]

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Splice
section

/-! Multiplication, numerical transitions and group pinches of exterior words. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
open Assignment
abbrev num (A : Numerical g r) (k l : ℕ) : Word k l g r := HaarAction.num (W k l g r) A

theorem num_unit : num (Numerical.unit g r) k l = 1 := by
  apply Matrix.ext
  intro i j
  simp [num,HaarAction.num,Numerical.unit_matrix,Matrix.one_apply,ite_smul]

theorem num_append (A B : Numerical g r) :
    num (A.append B) k l = num A k l * num B k l := by
  apply Matrix.ext
  intro i j
  simp only [num,HaarAction.num,Numerical.append_matrix,Matrix.of_apply,Matrix.mul_apply,sum_smul,
    smul_mul_assoc,mul_smul_comm,one_mul,smul_smul]
  exact sum_congr rfl fun x _ => by rw [mul_comm (A.matrix i x)]

def pinchWord (M : Word k l g r) : Word k l g r :=
  Matrix.of fun x y => if x.2.1 = y.2.1 then M x y else 0

variable {a : ℕ}
variable (P : OpenProduct a c g r n) (Q : OpenProduct b d g r m)
  (A : Numerical g r) (u : Assignment a c g r) (v : Assignment b d g r)
theorem join_aux :
    aux (P.join Q A) (splice u v) = aux P u * aux Q v := by
  apply ordered_join
  · intro i
    simp only [OpenProduct.join,splice,inr_lhs,Fin.append_left,combine_lhs]
  · intro i
    simp only [OpenProduct.join,splice,inr_rhs,Fin.append_right,combine_rhs]

theorem join_sets :
    setOK (P.join Q A) (splice u v) ↔ setOK P u ∧ setOK Q v := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [OpenProduct.join,splice,inr_lhs,Fin.append_left,combine_lhs] using h (i.castAdd d)
    · intro i
      simpa only [OpenProduct.join,splice,inr_rhs,Fin.append_right,combine_rhs] using h (i.natAdd c)
  · intro h
    apply halves_cases
    · intro i
      simpa only [OpenProduct.join,splice,inr_lhs,Fin.append_left,combine_lhs] using h.1 i
    · intro i
      simpa only [OpenProduct.join,splice,inr_rhs,Fin.append_right,combine_rhs] using h.2 i
theorem join_legal :
    legal (P.join Q A) (splice u v) ↔ legal P u ∧ legal Q v := by
  unfold legal
  rw [join_sets,OpenProduct.join_pins,OpenProduct.join_local]
  tauto

theorem pin_legal (h : n ≤ 1) :
    legal (P.pin h) u ↔ legal P u ∧ (P.row u).2.1 = (P.col u).2.1 := by
  simp only [legal,OpenProduct.pin,OpenProduct.pinOK,setOK,Schedule.pin,List.forall_mem_cons,OpenProduct.row,OpenProduct.col]
  tauto

theorem matrix_apply (i j : Alphabet g r) :
    matrix P k l i j = ∑ u, if P.row u = i ∧ P.col u = j then value P u k l else 0 := by
  rfl

theorem matrix_single :
    matrix P k l = ∑ u, Matrix.single (P.row u) (P.col u) (value P u k l) := by
  apply Matrix.ext
  intro i j
  rw [matrix_apply P,Matrix.sum_apply]
  simp only [Matrix.single_apply]

theorem join_value (hd : P.dual = Q.dual) :
    value (P.join Q A) (splice u v) k l =
      value P u k l * (num A k l (P.col u) (Q.row v)) * value Q v k l := by
  simp only [value,join_legal,OpenProduct.join_weight,OpenProduct.join_data _ _ _ _ _ hd,join_aux,pair_mul,
    num,HaarAction.num,Matrix.of_apply]
  by_cases hu : legal P u <;> by_cases hv : legal Q v <;>
    simp only [hu,hv,and_self,false_and,and_false,if_true,if_false,zero_smul,smul_zero,zero_mul,
      mul_zero,smul_mul_assoc,mul_smul_comm,mul_one,smul_smul]
  congr 1
  ring

theorem join_matrix (hd : P.dual = Q.dual) :
    matrix (P.join Q A) k l = matrix P k l * num A k l * matrix Q k l := by
  rw [matrix_single,matrix_single P,matrix_single Q,← Equiv.sum_comp (spliceEquiv a b c d g r)
    (fun z => Matrix.single ((P.join Q A).row z) ((P.join Q A).col z)
      (value (P.join Q A) z k l)),Fintype.sum_prod_type,sum_mul,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [spliceEquiv,Equiv.coe_fn_mk,OpenProduct.join_row,OpenProduct.join_col,join_value _ _ _ _ _ hd,
    Matrix.single_mul_mul_single]

theorem pin_value (h : n ≤ 1) :
    value (P.pin h) u k l =
    if (P.row u).2.1 = (P.col u).2.1 then value P u k l else 0 := by
  rw [value,pin_legal P]
  by_cases he : (P.row u).2.1 = (P.col u).2.1
  · rw [if_pos he, and_iff_left he]
    rfl
  · rw [if_neg he,if_neg (fun hh => he hh.2),zero_smul]

theorem pin_matrix (h : n ≤ 1) : matrix (P.pin h) k l = pinchWord (matrix P k l) := by
  apply Matrix.ext
  intro i j
  simp only [matrix_apply,pinchWord,Matrix.of_apply]
  change (∑ u, if P.row u = i ∧ P.col u = j then value (P.pin h) u k l else 0) = _
  by_cases hij : i.2.1 = j.2.1
  · rw [if_pos hij]
    apply sum_congr rfl
    intro u _
    by_cases he : P.row u = i ∧ P.col u = j
    · rw [if_pos he,if_pos he,pin_value P,he.1,he.2,if_pos hij]
    · simp [he]
  · rw [if_neg hij]
    apply sum_eq_zero
    intro u _
    by_cases he : P.row u = i ∧ P.col u = j
    · rw [if_pos he,pin_value P,he.1,he.2,if_neg hij]
    · simp [he]

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Iterate
section

/-! A common prefix, including an arbitrary spectator space. The extra
factor two in the time envelope pays for the second conjugation. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops
open HaarFlow (Bounded err err_nonneg factor weights weights_nonneg weights_upper)
variable {g r m h : ℕ} [NeZero g]
   {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {Ω : Seed (Op E) g r} {ψ : E} {R M v t T δ : ℝ}

theorem advance_gate (p : Pulse Ω M) {U : unitary (Op E)}
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap) (hu : Fixed Ω U)
    (h : Stage Ω (observe ψ) m R v δ (frame Ω U))
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (hs : |t| *v ≤ 1/8) (ht : |t| ≤ 1/8) :
    Stage Ω (observe ψ) m R (growth v |t|) (factor g M*δ) (frame Ω (U * p.gate t)) := by
  have hn' (a : Numerical g r) : Commute (pull U p.H) (Ω.num a) := by
    simpa only [hu a] using (p.scalar a).map (pull U)
  rw [frame_gate]
  apply advance hn h p.w p.q p.a p.b (hn' p.a) (hn' p.b) p.undo
    (fun i e => (p.other i e).map (pull U)) (fun i e => (p.idle i e).map (pull U))
    hR hM hv hd hs ht
  · simpa only [frame,map_mul,hu _] using pull_bound U p.dataBound
  · exact pull_bound U p.auxBound
  · simpa only [frame,pull_pin hu,map_mul,hu _] using p.pinned.map (pull U)
  · simpa only [frame,pull_pin hu,map_add,map_mul,hu _] using
      (p.pinned.add p.localSelf).map (pull U)
  · simpa only [frame,map_add,map_mul,hu _] using p.dataLaw.map (pull U)
  · simpa only [frame,pull_pin hu,map_add,map_mul,hu _] using p.pinLaw.map (pull U)
  · simpa only [frame,pull_pin hu,map_add,map_mul,hu _] using p.auxLaw.map (pull U)

theorem growth_upper (hv : 0 ≤ v) (ht : |t| ≤ T) :
    growth v |t| ≤ HaarFlow.growth v (2*T) := by
  have ht₀ := (abs_nonneg t).trans ht
  exact mul_le_mul (le_mul_of_one_le_left hv (by linarith : 1 ≤ 1+2*T))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : 6*|t| ≤ 4*(2*T)) hv))
    (Real.exp_pos _).le (by positivity)

theorem iterate (p : ℕ → Pulse Ω M) (t : ℕ → ℝ)
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (hR : 1 ≤ R) (hM : 0 ≤ M) (hd : 0 ≤ δ)
    (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (hs : h*(2*T*(1+8*R)) ≤ 1/2)
    (hstart : Stage Ω (observe ψ) m R R δ (start Ω)) :
    Stage Ω (observe ψ) m R (2*R) (factor g M^h*δ) (frame Ω (prior p t h)) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have ht' : 0 ≤ 2*T := by positivity
  have hcap := weights_upper hr ht' hs
  have hf : 0 ≤ factor g M := by unfold factor; positivity
  suffices ∀ i ≤ h, Stage Ω (observe ψ) m R (weights R (2*T) i) (factor g M^i*δ)
      (frame Ω (prior p t i)) from (this h le_rfl).mono hr.le (hcap _ le_rfl) le_rfl
  intro i hi
  induction i with
  | zero => simpa [weights,frame,prior,pull,start] using hstart
  | succ i ih =>
    have hv := weights_nonneg hr ht' i
    have hh : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    have ht₀ := abs_nonneg (t i)
    have hi' := ht i hi
    have hl : 2*|t i| *(1+8*R) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℝ) ≤ 2))
        (by positivity : 0 ≤ 1+8*R)).trans ((le_mul_of_one_le_left (by positivity) hh).trans hs)
    have hs' : |t i| * weights R (2*T) i ≤ 1/8 :=
      (mul_le_mul_of_nonneg_left (hcap i (Nat.le_of_lt hi)) ht₀).trans (by nlinarith)
    have hs'' : |t i| ≤ 1/8 := by nlinarith
    have hx := advance_gate (p i) hn (prior_fixed p t i) (ih (Nat.le_of_lt hi))
      hr.le hM hv (by positivity) hs' hs''
    rw [weights,prior,pow_succ',mul_assoc]
    exact hx.mono hr.le (growth_upper hv hi') le_rfl

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Energy
section

/-! Second moment in the physical seed coordinates. -/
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

open Assignment
variable (P : OpenProduct b c g r n)

theorem gram_cycle (ψ : States k l g r) :
    (∑ i, ∑ j, ‖matrix P k l i j (initial ψ)‖^2) =
      (inner ℂ ψ (expanded P.closed 1 k l ψ)).re := by
  unfold matrix
  simp only [Matrix.of_apply]
  rw [sum_norm P.row P.col (fun u => value P u k l) (initial ψ),sum_assignments,
    ← Equiv.sum_comp (double b c g r) (summand P.closed k l 1)]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [gram_summand,_root_.sum_apply,inner_sum]
  rfl

def seed (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) (z : Fin D.n) : W k l g r :=
  initial (HaarPair.basisChange k l dual (D.U z) (retained D ψ z))

def test {t : ℕ} (X : Word k l g r) (φ : Fin t → W k l g r) :=
  Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (φ z)‖^2)

theorem physical_cycle (D : Design (g*r)) (ψ : States k l g r) :
    (∑ z, ∑ i, ∑ j, ‖matrix P k l i j (seed P.dual D ψ z)‖^2) =
    (∑ z, inner ℂ (retained D ψ z) (expanded P.closed (D.U z) k l (retained D ψ z))).re := by
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro z _
  rw [seed,gram_cycle]
  change (inner ℂ (HaarPair.basisChange k l P.closed.dual (D.U z) (retained D ψ z))
    (expanded P.closed 1 k l
      (HaarPair.basisChange k l P.closed.dual (D.U z) (retained D ψ z)))).re = _
  rw [expanded_move,HaarPair.basisChange_inner]

def Resolved (g r : ℕ) : Prop :=
  ∀ {b c n : ℕ} (Q : Closed b c g r n) z, Resolution (kernel Q z)

theorem physical_padded [NeZero g] [NeZero r]
    (hA : Resolved g r)
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 3*d) (hb : b ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, ∑ i, ∑ j, ‖matrix P k l i j (seed P.dual D ψ z)‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) * 2^(c+c) := by
  rw [physical_cycle]
  have hd' : 0 < 3*d := by omega
  have ht : b+b+(c+c) ≤ 2*(3*d) := by omega
  have hm' := padded_mass_budget hm hs (by omega : 3*d ≤ 3*(m+1)) ht
  have ha := estimate_of_mass P.closed (hA P.closed) hd' hs (by omega) ht (by omega : n+n ≤ 2*u)
    hk hl hD (by positivity) ((mul_le_mul_of_nonneg_right hm' (by positivity)).trans
      (padded_exponential_budget (NeZero.pos _) hL hlog hc)) ψ hψ
  rw [show 16*(3*d) = 48*d by omega] at ha
  rw [Nat.cast_mul (3:ℕ) d,Nat.cast_ofNat] at ha
  rwa [show 16*((3:ℝ)*d) = 48*d by ring] at ha

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Groups
section

/-! Lifting the independent local exterior representations to group
matrices on the shared padded alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective Finset
variable {I G J R : Type*} [DecidableEq I] [DecidableEq G] [DecidableEq J] [Ring R]

def grouped (f : I → G) (j : I → J) (B : G → J → J → R) (x y : I) : R :=
  if f x = f y then B (f x) (j x) (j y) else 0

theorem grouped_law {f : I → G} {j : I → J} (hj : Function.Injective fun i => (f i,j i))
    {B : G → J → J → R} (hb : ∀ z, UnitsLaw (B z))
    (hi : ∀ z w, z ≠ w → Independent (B z) (B w)) : Blocks f (grouped f j B) := by
  constructor
  · intro x y h
    exact if_neg h
  intro x y a b e
  by_cases h : f x = f y
  · rw [grouped,if_pos h,grouped,if_pos e]
    by_cases h' : f x = f a
    · have e₁ : j y = j a ↔ y = a :=
        ⟨fun z => hj (Prod.ext (h.symm.trans h') z),congrArg j⟩
      have e₂ : j b = j x ↔ b = x :=
        ⟨fun z => hj (Prod.ext (h'.trans e).symm z),congrArg j⟩
      rw [h',hb _ _ _ _ _]
      simp only [e₁,e₂]
      rw [grouped,if_pos (h'.trans e),
        grouped,if_pos (h'.symm.trans h),h']
    · have h₁ : y ≠ a := fun z => h' (h.trans (congrArg f z))
      have h₂ : b ≠ x := fun z => h' ((congrArg f z.symm).trans e.symm)
      rw [if_neg h₁,if_neg h₂,sub_zero]
      exact sub_eq_zero.mpr (hi _ _ h' _ _ _ _).eq
  · rw [grouped,if_neg h,bracket,mul_zero,zero_mul,sub_zero]
    by_cases h₁ : y = a
    · subst y
      have h₂ : b ≠ x := fun z => h ((congrArg f z.symm).trans e.symm)
      have h₃ : f x ≠ f b := fun z => h (z.trans e.symm)
      rw [if_pos rfl,if_neg h₂,grouped,if_neg h₃,sub_zero]
    · rw [if_neg h₁]
      by_cases h₂ : b = x
      · subst b
        have h₃ : f a ≠ f y := fun z => h (e.symm.trans z)
        rw [if_pos rfl,grouped,if_neg h₃,sub_zero]
      · rw [if_neg h₂,sub_zero]

omit [DecidableEq J] [DecidableEq G] in
theorem sum_blocks {K : Type*} {f : I → G} (s : Finset K) {B : K → I → I → R}
    (h : ∀ k, Blocks f (B k)) (hi : ∀ k l, k ≠ l → Independent (B k) (B l)) :
    Blocks f (fun i j => ∑ k ∈ s, B k i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simp
    · simp [bracket]
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    apply (h x).sum ih
    intro i j u v
    exact Commute.sum_right _ _ _ fun y hy => hi x y (by rintro rfl; contradiction) i j u v

open HaarLoops

theorem exterior_blocks {g r : ℕ} {B : Fin r → Fin g → (Fin 2 × Fin r) → (Fin 2 × Fin r) → R}
    (hb : ∀ k z, UnitsLaw (B k z))
    (hG : ∀ k z w, z ≠ w → Independent (B k z) (B k w))
    (hK : ∀ k l, k ≠ l → ∀ z w, Independent (B k z) (B l w)) :
    Blocks (fun i : Alphabet g r => i.2.1)
      (fun i j => ∑ k, grouped (fun x : Alphabet g r => x.2.1) (fun x => (x.1,x.2.2)) (B k) i j) := by
  apply sum_blocks (B:=fun k => grouped (fun x : Alphabet g r => x.2.1)
    (fun x => (x.1,x.2.2)) (B k))
  · intro k
    apply grouped_law _ (hb k) (hG k)
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ he
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨he.2.1,he.1,he.2.2⟩
  · intro k l hkl x y u v
    simp only [grouped]
    split_ifs
    · exact hK k l hkl _ _ _ _ _ _
    all_goals simp

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Leaves
section

/-! Single data, exterior and identity leaves on the full physical space. -/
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

def dataWord (k l g r : ℕ) (dual which : Bool) : Word k l g r :=
  Matrix.of fun x y => pair (letter k l 1 dual which x y) 1

def fieldWord (k l g r : ℕ) (h : Bool) : Word k l g r :=
  Matrix.of fun x y =>
    if x.2.1 = y.2.1 then pair 1 (block h false x y) else 0

def generators (k l g r : ℕ) (dual : Bool) : ExteriorFlow.Seed (Word k l g r) g r :=
  ⟨dataWord k l g r dual,fieldWord k l g r,HaarAction.num (W k l g r)⟩

theorem pair_zero {X H : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Op H) : pair D (0 : Fock.Op X) = 0 := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp [pair_apply,Fock.act_zero]

open OpenProduct (singleData singleAux constant)
theorem lone (P : OpenProduct b c g r n) (h : P.path = [P.plan.first]) (x y : Alphabet g r) :
    matrix P k l x y =
      if legal P (constant b c x y) then
        pair (P.data (constant b c x y) k l 1) (aux P (constant b c x y)) else 0 := by
  have hx (z : Ports b c) : z = P.plan.first := List.mem_singleton.mp (h ▸ P.full z)
  have hw (u : Assignment b c g r) : P.weight u = 1 := by
    apply prod_eq_one
    intro z _
    exact if_pos ((hx z).trans (hx _).symm)
  rw [matrix_apply P,sum_eq_single_of_mem (constant b c x y) (mem_univ _)]
  · rw [if_pos ⟨rfl,rfl⟩,value,hw]
    split <;> simp
  · intro u _ hu
    refine if_neg fun he => hu ?_
    apply Prod.ext
    · funext i
      rw [hx i]
      exact he.1
    · funext i
      rw [show i = P.plan.last from (hx i).trans (hx _).symm]
      exact he.2

theorem lone_data (dual w : Bool) :
    matrix (singleData g r dual w) k l = dataWord k l g r dual w := by
  apply Matrix.ext
  intro x y
  rw [lone _ rfl]
  have hp : legal (singleData g r dual w) (constant 1 0 x y) := by
    refine ⟨fun i => i.elim0,?_,fun i => i.elim0⟩
    simp [OpenProduct.pinOK,singleData]
  rw [if_pos hp]
  simp [dataWord,OpenProduct.data,aux,ordered,singleData,constant]

theorem lone_aux (dual q t h free : Bool) (x y : Alphabet g r) :
    matrix (singleAux g r dual q t h free) k l x y =
      if (free = true → x.1 = y.1) ∧ x.2.1 = y.2.1 then
        pair 1 (block h free x y) else 0 := by
  rw [lone _ rfl]
  have hp : legal (singleAux g r dual q t h free) (constant 0 1 x y) ↔
      (free = true → x.1 = y.1) ∧ x.2.1 = y.2.1 := by
    simp [legal,OpenProduct.pinOK,setOK,OpenProduct.localOK,singleAux,constant]
  simp only [hp]
  simp [OpenProduct.data,aux,ordered,singleAux,constant]

theorem lone_field (dual q t h : Bool) :
    matrix (singleAux g r dual q t h false) k l = fieldWord k l g r h := by
  apply Matrix.ext
  intro x y
  simp [lone_aux,fieldWord]

theorem lone_identity (dual : Bool) : matrix (OpenProduct.identity g r dual) k l = 1 := by
  apply Matrix.ext
  rintro ⟨i,x,p⟩ ⟨j,y,q⟩
  rw [OpenProduct.identity,lone_aux,Matrix.one_apply]
  by_cases hi : i = j <;> by_cases hx : x = y <;> by_cases hp : p = q <;>
    simp [block,ExteriorSeed.slot,hi,hx,hp,pair_one,pair_zero]

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Realize
section

/-! The physical pulse constructor. Coordinates use the same group
projection and numerical matrices as in H.3. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops Finset
open HaarFlow (Bounded projection)
variable {g r : ℕ} {R : Type} [Ring R] [Algebra ℂ R]
abbrev Mat (g r : ℕ) (R : Type) := Matrix (Alphabet g r) (Alphabet g r) R

def group (i : Alphabet g r) := i.2.1
def num (R : Type) [Ring R] [Algebra ℂ R] (a : Numerical g r) : Mat g r R :=
  Matrix.of fun i j => a.matrix i j • 1

theorem scalar_num (H : R) (a : Numerical g r) :
    Commute (Matrix.scalar (Alphabet g r) H) (num R a) := by
  change _ * _ = _ * _
  ext i j
  rw [Matrix.scalar_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    num,Matrix.of_apply,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

theorem proj_matrix (u : Fin g) :
    num R (projection r u) =
      Matrix.diagonal (fun i : Alphabet g r => if group i = u then (1:R) else 0) := by
  ext ⟨i,x,p⟩ ⟨j,y,q⟩
  by_cases hi : i = j <;> by_cases hx : x = y <;> by_cases hp : p = q <;>
    simp [projection,num,Numerical.matrix,group,Matrix.diagonal_apply,Matrix.one_apply,
      hi,hx,hp,ite_smul]
  split <;> simp_all

omit [Algebra ℂ R] in
theorem diagonal_pin (X : Mat g r R) :
    pinch group X =
    ∑ u : Fin g, (Matrix.diagonal (fun i : Alphabet g r => if group i = u then (1:R) else 0)
      * X * Matrix.diagonal (fun i : Alphabet g r => if group i = u then (1:R) else 0)) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,pinch,Matrix.of_apply]
  rw [sum_eq_single_of_mem (group i) (mem_univ _)]
  · by_cases e : group i = group j
    · simp [e]
    · simp [e,Ne.symm e]
  · intro u _ h
    simp [Ne.symm h]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {Ω : Seed (Op E) g r} {M : ℝ}
   {A B : Alphabet g r → Alphabet g r → R}

omit [CompleteSpace E] in
theorem realize_pin (V : Mat g r R →ₐ[ℂ] Op E)
    (hn : ∀ n, V (num R n) = Ω.num n) (X : Mat g r R) :
    V (pinch group X) = Ω.pin (V X) := by
  rw [diagonal_pin,map_sum,Seed.pin]
  refine sum_congr rfl fun i _ => ?_
  rw [← proj_matrix,map_mul,map_mul,hn]

/-- The matrix-unit laws provide all three commutations in the propagation
induction. The spectral bounds here apply only to the initial matrices. -/
def Pulse.of_units (V : Mat g r R →ₐ[ℂ] Op E)
    (hA : UnitsLaw A) (hB : Blocks group B) (hi : Independent A B)
    (hn : ∀ n, V (num R n) = Ω.num n)
    (w q : Bool) (a b : Numerical g r) (hc : Ω.num b * Ω.num a = 1)
    (hX : V (entry r A) = Ω.num a * Ω.data w * Ω.num b)
    (hC : V (entry r B) = Ω.aux q)
    (hw : ∀ i, i ≠ w → Commute (V (Matrix.scalar _ (coupling r A B))) (Ω.data i))
    (hq : ∀ i, i ≠ q → Commute (V (Matrix.scalar _ (coupling r A B))) (Ω.aux i))
    (bx : Bounded M (V (entry r A)).toLinearMap)
    (bc : Bounded M (V (entry r B)).toLinearMap)
    (sp : IsSelfAdjoint (V (pinch group (entry r A))))
    (sc : IsSelfAdjoint (V (entry r B)))
    (sh : IsSelfAdjoint (V (Matrix.scalar _ (coupling r A B)))) : Pulse Ω M where
  H := V (Matrix.scalar _ (coupling r A B))
  self := sh
  w := w
  q := q
  a := a
  b := b
  undo := hc
  scalar n := by rw [← hn]; exact (scalar_num _ _).map V
  other := hw
  idle := hq
  dataBound := hX ▸ bx
  auxBound := hC ▸ bc
  pinned := by rw [realize_pin V hn,hX] at sp; exact sp
  localSelf := hC ▸ sc
  dataLaw := by simpa only [map_add,hC,hX] using (on_data r hA hi).map V
  pinLaw := by
    have e := pin_commute (auxiliary_support r hB.outside) (on_data r hA hi)
    simpa only [map_add,realize_pin V hn,hC,hX] using e.map V
  auxLaw := by
    simpa only [map_add,realize_pin V hn,hC,hX] using (on_auxiliary r hB hi).map V

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Pin
section

/-! Shared-sign representation for all retained projections. -/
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
theorem num_signs (σ : Signs g) (i j : Alphabet g r) :
    num (Numerical.signs σ r) k l i j =
      if i = j then sign σ i.2.1 • (1 : Module.End ℂ (W k l g r)) else 0 := by
  rcases i with ⟨i,x,p⟩
  rcases j with ⟨j,y,q⟩
  by_cases hi : i = j <;> by_cases hx : x = y <;> by_cases hp : p = q <;>
    simp [num,HaarAction.num,Numerical.signs,Numerical.matrix,Matrix.diagonal_apply,Matrix.one_apply,hi,hx,hp]

def meanWord (F : Signs g → Word k l g r) : Word k l g r :=
  (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ

theorem meanWord_apply (F : Signs g → Word k l g r) (i j : Alphabet g r) :
    meanWord F i j = (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ i j := by
  rw [meanWord,Matrix.smul_apply,Matrix.sum_apply]

theorem meanWord_mul (F : Signs g → Word k l g r) (M : Word k l g r) :
    meanWord F * M = meanWord (fun σ => F σ * M) := by
  rw [meanWord,smul_mul_assoc,sum_mul]
  rfl

theorem mul_meanWord (M : Word k l g r) (F : Signs g → Word k l g r) :
    M * meanWord F = meanWord (fun σ => M * F σ) := by
  rw [meanWord,mul_smul_comm,mul_sum]
  rfl

theorem pinch_meanWord (F : Signs g → Word k l g r) :
    pinchWord (meanWord F) = meanWord (fun σ => pinchWord (F σ)) := by
  apply Matrix.ext
  intro i j
  by_cases h : i.2.1 = j.2.1 <;> simp [pinchWord,meanWord_apply,h]

theorem signs_conjugate (M : Word k l g r) (σ : Signs g) (i j : Alphabet g r) :
    (num (Numerical.signs σ r) k l * M * num (Numerical.signs σ r) k l) i j =
    (sign σ i.2.1 * sign σ j.2.1) • M i j := by
  simp only [Matrix.mul_apply,num_signs,ite_mul,zero_mul,mul_ite,mul_zero,
    sum_ite_eq',sum_ite_eq,mem_univ,if_true,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    smul_smul]
  rw [mul_comm (sign σ j.2.1)]

theorem pinch_average (M : Word k l g r) :
    pinchWord M = meanWord (fun σ => num (Numerical.signs σ r) k l * M *
      num (Numerical.signs σ r) k l) := by
  apply Matrix.ext
  intro i j
  rw [pinchWord,Matrix.of_apply,meanWord_apply]
  simp only [signs_conjugate,← sum_smul,sign_identity]
  by_cases h : i.2.1 = j.2.1 <;> simp [h]

theorem num_projection (a : Fin g) :
    num (HaarFlow.projection r a) k l =
    (Matrix.diagonal fun i => if i.2.1 = a then 1 else 0 : Word k l g r) := by
  apply Matrix.ext
  rintro ⟨i,x,p⟩ ⟨j,y,q⟩
  by_cases hi : i = j <;> by_cases hx : x = y <;> by_cases hp : p = q <;>
    simp [HaarFlow.projection,num,HaarAction.num,Numerical.matrix,Matrix.diagonal_apply,
      Matrix.one_apply,hi,hx,hp,ite_smul]

theorem pin_eq (dual : Bool) (X : Word k l g r) :
    (generators k l g r dual).pin X = pinchWord X := by
  change (∑ a : Fin g, num (HaarFlow.projection r a) k l * X * num (HaarFlow.projection r a) k l) = _
  apply Matrix.ext
  intro i j
  simp only [pinchWord,Matrix.of_apply,Matrix.sum_apply,num_projection,Matrix.diagonal_mul,
    Matrix.mul_diagonal,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
  rw [sum_eq_single_of_mem j.2.1 (mem_univ _)]
  · simp
  · intro a _ h
    simp [Ne.symm h]

end FourierSchur.ExteriorHaar

end
end

-- Exterior Field Map
section

/-! Representation of exterior matrix units on the physical data fibers. -/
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

variable {X H : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem fibersAux_add (A B : Fock.Op X) :
    pair (1 : Op H) (A+B) = pair 1 A + pair 1 B := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    simp [pair_apply,Fock.act_add,add_smul,sum_add_distrib]

theorem fibersAux_mul (A B : Fock.Op X) :
    pair (1 : Op H) (A*B) = pair 1 A * pair 1 B := by simpa using pair_mul (1 : Op H) 1 A B

theorem fibersAux_scalar (c : ℂ) :
    pair (1 : Op H) (algebraMap ℂ (Fock.Op X) c) =
      algebraMap ℂ (Module.End ℂ (Fibers X H)) c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [← pair_one (H:=H) (X:=X)]
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    simp [pair_apply,Fock.act_smul,mul_smul,smul_sum]

def fibersAux (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Fock.Op X →ₐ[ℂ] Module.End ℂ (Fibers X H) where
  toFun A := pair 1 A
  map_zero' := pair_zero 1
  map_one' := pair_one
  map_add' := fibersAux_add (H:=H)
  map_mul' := fibersAux_mul (H:=H)
  commutes' := fibersAux_scalar (H:=H) (X:=X)

theorem fibersAux_apply (A : Fock.Op X) : fibersAux H A = pair 1 A := rfl

theorem fibersAux_commute (D : Op H) (A : Fock.Op X) :
    Commute (pair D 1) (fibersAux H A) := by
  change pair D 1 * pair 1 A = pair 1 A * pair D 1
  rw [← pair_mul,← pair_mul,one_mul,one_mul,mul_one,mul_one]

theorem fibersAux_star [FiniteDimensional ℂ H] (A : Fock.Op X) :
    star (fibersAux H A) = fibersAux H (star A) := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply,fibersAux_apply,pair_apply,one_apply_eq_self,Fock.act_star,
    inner_sum,sum_inner,inner_smul_left,inner_smul_right,starRingEnd_apply,star_star]
  rw [sum_comm]

theorem fibersAux_independent (A B : Fock.Op X) (h : Commute A B) :
    Commute (fibersAux H A) (fibersAux H B) := h.map _

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Word
section

/-! Trace expressions in the transported data and exterior coordinates.
The third index counts leaves and pinchings. Every time one unpinched
data factor disappears a factor g is saved in the formal sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset
open HaarFlow (Bounded)
variable {g r m d e u w n j : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   {Ω : Seed (Op E) g r} {ψ : E} {R M v δ : ℝ} {F : Frame E} {X Y : Op E}

inductive Word (Ω : Seed (Op E) g r) (F : Frame E) : ℕ → ℕ → ℕ → Op E → Prop
  | empty : Word Ω F 0 0 0 1
  | num (a : Numerical g r) : Word Ω F 0 0 0 (Ω.num a)
  | data (a : Bool) : Word Ω F 1 1 1 (F.data a)
  | aux (a : Bool) : Word Ω F 1 0 1 (F.aux a)
  | mul {d u n e w j : ℕ} {X Y : Op E} :
      Word Ω F d u n X → Word Ω F e w j Y → Word Ω F (d+e) (u+w) (n+j) (X*Y)
  | pin {d u n : ℕ} {X : Op E} :
      Word Ω F d u n X → u ≤ 1 → Word Ω F d 0 (n+1) (Ω.pin X)

theorem Word.power (h : Word Ω F d 0 n X) (i : ℕ) :
    Word Ω F (i*d) 0 (i*n) (X^i) := by
  induction i with
  | zero => rw [zero_mul,zero_mul,pow_zero]; exact .empty
  | succ i ih => rw [Nat.succ_mul,Nat.succ_mul,pow_succ]; exact ih.mul h

theorem pin_bound (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (h : Bounded M X.toLinearMap) (hm : 0 ≤ M) :
    Bounded (g*M) (Ω.pin X).toLinearMap := by
  intro x
  change ‖Ω.pin X x‖ ≤ _
  rw [Seed.pin,_root_.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hb (i : Fin g) :=
    ((hn (HaarFlow.projection r i)).mul h zero_le_one).mul
      (hn (HaarFlow.projection r i)) (by positivity)
  have hs := sum_le_sum (s:=univ) (fun i _ => hb i x)
  simpa only [one_mul,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using! hs

theorem Word.bound (h : Word Ω F d u n X)
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (hx : ∀ w, Bounded M (F.data w).toLinearMap)
    (hc : ∀ q, Bounded M (F.aux q).toLinearMap) (hg : (g:ℝ) ≤ M) :
    Bounded (M^n) X.toLinearMap := by
  have hm := (Nat.cast_nonneg g).trans hg
  induction h with
  | empty => intro x; simp
  | num a => rw [pow_zero]; exact hn a
  | data a => rw [pow_one]; exact hx a
  | aux a => rw [pow_one]; exact hc a
  | mul _ _ ih ih' => rw [pow_add]; exact ih.mul ih' (by positivity)
  | pin _ _ ih =>
    intro x
    rw [pow_succ']
    exact (pin_bound hn ih (by positivity) x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity)) (norm_nonneg _))

theorem Poly.value_right_empty {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸]
    {Ω : Seed 𝔸 g r} (P : Poly Ω) :
    (P.times (empty Ω)).value m = P.value m := by
  simp [value,empty,times,Formula.times,atom,Fintype.sum_prod_type]

def Match (Ω : Seed (Op E) g r) (ψ : E) (m : ℕ) (R M v δ : ℝ)
    (d u n : ℕ) (X : Op E) : Prop :=
  ∃ P : Poly Ω, P.Order d u ∧ P.mass R ≤ v^d * g^u ∧ P.mass R ≤ M^n ∧
    Defect (observe ψ) m R P X.toLinearMap (d * M^n * δ)

abbrev Poly.pinLe (P : Poly Ω) (ho : P.Order d u) (hu : u ≤ 1) :
    Poly Ω :=
  {P with term := fun i => (P.term i).pin ((ho i).2.le.trans hu)}

theorem Poly.Order.pinLe {P : Poly Ω} (ho : P.Order d u) (hu : u ≤ 1) :
    (P.pinLe ho hu).Order d 0 := fun i => ⟨(ho i).1,rfl⟩

theorem Poly.mass_pinLe (P : Poly Ω) (ho : P.Order d u) (hu : u ≤ 1) (R : ℝ) :
    P.mass R = (P.pinLe ho hu).mass R * (g:ℝ)^u := by
  simp only [mass,Formula.mass,pinLe,Formula.pin,Formula.weight,pow_zero,mul_one,sum_mul]
  exact sum_congr rfl fun i _ => by rw [(ho i).2,mul_assoc]

theorem Poly.value_pinLe (P S : Poly Ω) (h : P.Order d u) (hu : u ≤ 1) :
    ((P.pinLe h hu).times S).value m =
    ∑ a : Fin g, Ω.num (HaarFlow.projection r a) *
      (P.times ((numerical Ω (HaarFlow.projection r a)).times S)).value m := by
  simp only [value,times,pinLe,numerical,atom,Formula.times,Formula.pin,Fintype.sum_prod_type,
    zero_add,one_mul,Fintype.sum_unique,mul_sum,mul_ite,mul_zero,mul_smul_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hi : (P.term i).degree + (S.term j).degree ≤ m
  · simp only [if_pos hi,Seed.pin,sum_mul,smul_sum,mul_assoc]
  · simp [hi]

namespace NumericalAction
variable {L : Op E →ₗ[ℂ] E} {P : Poly Ω} {A : Module.End ℂ E}
variable (N : NumericalAction Ω L)

theorem pinLe (h : Defect L m R P A δ) (hp : P.Order d u) (hu : u ≤ 1) :
    Defect L m R (P.pinLe hp hu) (N.pinch A) (g * δ) := by
  intro S
  rw [pinch,LinearMap.sum_apply,Poly.value_pinLe,map_sum,← sum_sub_distrib]
  have hh (a : Fin g) := N.left (N.right h (HaarFlow.projection r a)) (HaarFlow.projection r a)
  have H (a : Fin g) :
      ‖(N.act (HaarFlow.projection r a) * (A * N.act (HaarFlow.projection r a))) (L (S.value m)) -
        L (Ω.num (HaarFlow.projection r a) *
          (P.times ((Poly.numerical Ω (HaarFlow.projection r a)).times S)).value m)‖ ≤
        δ * S.mass R := by
    simpa only [Poly.value_left_numerical,Poly.value_assoc] using hh a S
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    using sum_le_sum (s:=univ) (fun a _ => H a)

end NumericalAction

theorem Match.mul (h : Match Ω ψ m R M v δ d u n X)
    (h' : Match Ω ψ m R M v δ e w j Y) (hX : Bounded (M^n) X.toLinearMap)
    (hR : 0 ≤ R) (hm : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ) :
    Match Ω ψ m R M v δ (d+e) (u+w) (n+j) (X*Y) := by
  obtain ⟨P,hp,hP,hp',ha⟩ := h
  obtain ⟨Q,hq,hQ,hq',hb⟩ := h'
  refine ⟨_,hp.times hq,?_,?_,(ha.mul hb hX (by positivity)).mono hR ?_⟩
  · rw [Poly.mass_times,pow_add,pow_add,mul_mul_mul_comm]
    exact mul_le_mul hP hQ (Q.mass_nonneg R hR) (by positivity)
  · rw [Poly.mass_times,pow_add]
    exact mul_le_mul hp' hq' (Q.mass_nonneg R hR) (by positivity)
  · refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hq' (by positivity))).trans_eq ?_
    rw [Nat.cast_add,pow_add]
    ring

variable [NeZero g]

theorem Match.pin (h : Match Ω ψ m R M v δ d u n X) (hu : u ≤ 1)
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (hR : 0 ≤ R) (hg : (g:ℝ) ≤ M) (hd : 0 ≤ δ) :
    Match Ω ψ m R M v δ d 0 (n+1) (Ω.pin X) := by
  have hg' := group_ge g
  have hm := hg'.trans hg
  have hm' : 0 ≤ M := zero_le_one.trans hm
  obtain ⟨P,hp,hP,hp',ha⟩ := h
  have hx := (action Ω hn ψ).pinLe ha hp hu
  rw [← observe_pin] at hx
  rw [Poly.mass_pinLe _ hp hu] at hP
  rw [Poly.mass_pinLe _ hp hu] at hp'
  refine ⟨_,hp.pinLe hu,?_,?_,hx.mono hR ?_⟩
  · rw [pow_zero,mul_one]
    exact le_of_mul_le_mul_right hP (by positivity)
  · exact ((le_mul_of_one_le_right ((P.pinLe hp hu).mass_nonneg R hR) (one_le_pow₀ hg')).trans hp').trans
      (pow_le_pow_right₀ hm (by omega))
  · rw [pow_succ',← mul_assoc,← mul_assoc,mul_comm (g:ℝ) (d:ℝ),mul_assoc (d:ℝ)]
    gcongr

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Normal
section

/-! Reduction of all exterior products including nested pinches and arbitrary numerical factors. -/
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
variable {v : ℕ} {dual : Bool} {X Y : Word k l g r}

inductive Reduced (dual : Bool) : ℕ → ℕ → Word k l g r → Prop where
  | numerical (A : Numerical g r) : Reduced dual 0 0 (num A k l)
  | indexed {b c d u : ℕ} (A : Numerical g r) (P : OpenProduct b c g r u)
      (B : Numerical g r) (h : P.dual = dual) (hd : 0 < d) (hb : b ≤ d)
      (ht : b+c+2*u ≤ 3*d) :
      Reduced dual d u (num A k l * matrix P k l * num B k l)

inductive Normal (dual : Bool) (d u : ℕ) : Word k l g r → Prop where
  | base {X : Word k l g r} : Reduced dual d u X → Normal dual d u X
  | mean (F : Signs g → Word k l g r) : (∀ σ, Normal dual d u (F σ)) →
      Normal dual d u (meanWord F)

theorem Reduced.mul (hx : Reduced dual d u X) (hy : Reduced dual n m Y) :
    Reduced dual (d+n) (u+m) (X*Y) := by
  cases hx with
  | numerical A =>
    rw [zero_add,zero_add]
    cases hy with
    | numerical B =>
      rw [← num_append]
      exact .numerical _
    | indexed B P C hp hd hb ht =>
      rw [← mul_assoc (num A k l),← mul_assoc (num A k l),← num_append]
      exact .indexed _ P _ hp hd hb ht
  | indexed A P B hp hd hb ht =>
    cases hy with
    | numerical C =>
      rw [mul_assoc,← num_append]
      exact .indexed _ P _ hp hd hb ht
    | indexed C Q D hq hn ha hu =>
      have hh := hp.trans hq.symm
      have hi : (P.join Q (B.append C)).dual = dual := hp
      have hr : Reduced dual _ _ _ :=
        Reduced.indexed (k:=k) (l:=l) (d:=_+_) A (P.join Q (B.append C)) D hi
          (Nat.add_pos_left hd _) (Nat.add_le_add hb ha) (by omega)
      rw [join_matrix _ _ _ hh,num_append] at hr
      simpa only [mul_assoc] using hr

theorem Normal.mul (hx : Normal dual d u X) (hy : Normal dual n m Y) :
    Normal dual (d+n) (u+m) (X*Y) := by
  induction hx with
  | mean F _ ih =>
    rw [meanWord_mul]
    exact .mean _ ih
  | base hx =>
    induction hy with
    | mean F _ ih =>
      rw [mul_meanWord]
      exact .mean _ ih
    | base hy => exact .base (hx.mul hy)

theorem Reduced.pin_one (hx : Reduced dual d 1 X) :
    Reduced dual d 0 (pinchWord X) := by
  cases hx with
  | indexed A P B hp hd hb ht =>
    let I := OpenProduct.identity g r dual
    have hi : I.dual = dual := rfl
    let Q := (I.join P A).join I B
    have he : matrix Q k l = num A k l * matrix P k l * num B k l := by
      dsimp only [Q]
      rw [join_matrix _ _ _ (show (I.join P A).dual = I.dual from rfl),
        join_matrix _ _ _ (hi.trans hp.symm)]
      simp only [I,lone_identity,one_mul,mul_one]
    have hQ : Q.dual = dual := rfl
    let R := Q.pin (by decide)
    have hr := Reduced.indexed (k:=k) (l:=l) (d:=d) (Numerical.unit g r) R
      (Numerical.unit g r) (show R.dual = dual from hQ) hd (by omega) (by omega)
    simpa only [R,num_unit,one_mul,mul_one,pin_matrix,he] using hr

theorem Normal.pin (hx : Normal dual d u X) (hu : u ≤ 1) :
    Normal dual d 0 (pinchWord X) := by
  induction hx with
  | mean F _ ih =>
    rw [pinch_meanWord]
    exact .mean _ ih
  | @base M hx =>
    rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
    · rw [pinch_average]
      apply Normal.mean
      intro σ
      have hn : Reduced dual 0 0 (num (Numerical.signs σ r) k l) := .numerical _
      simpa only [zero_add,add_zero] using Normal.base ((hn.mul hx).mul hn)
    · exact .base hx.pin_one

theorem normalize (h : ExteriorFlow.Product (generators k l g r dual) d u X) : Normal dual d u X := by
  induction h with
  | empty => rw [← num_unit]; exact .base (.numerical _)
  | numerical A => exact .base (.numerical A)
  | data w =>
    have hp := Reduced.indexed (k:=k) (l:=l) (d:=1) (Numerical.unit g r)
      (OpenProduct.singleData g r dual w) (Numerical.unit g r) (dual:=dual)
      rfl (by decide) (by decide) (by decide)
    simpa only [generators,num_unit,lone_data,one_mul,mul_one] using Normal.base hp
  | aux h =>
    have hp := Reduced.indexed (k:=k) (l:=l) (d:=1) (Numerical.unit g r)
      (OpenProduct.singleAux g r dual false false h false) (Numerical.unit g r) (dual:=dual)
      rfl (by decide) (by decide) (by decide)
    simpa only [generators,num_unit,lone_field,one_mul,mul_one] using Normal.base hp
  | mul _ _ ih ih' => exact ih.mul ih'
  | pinch _ hu ih => rw [pin_eq]; exact ih.pin hu

end FourierSchur.ExteriorHaar

end
end

-- Exterior Field Units
section

/-! The alphabet block used by each auxiliary pulse, with zero entries
between groups and r unscaled exterior copies within one group. -/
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

open ExteriorPulse (Row unit unit_star unit_commute)
open ExteriorFlow (group Blocks)

def rowOf (x : Alphabet g r) : Row r := ExteriorSeed.row (flag x.1) x.2.2

theorem rowOf_eq {x y : Alphabet g r} (h : group x = group y) : rowOf x = rowOf y ↔ x = y := by
  rw [rowOf,rowOf,ExteriorSeed.row_eq]
  have inj : Function.Injective flag := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [flag]
  exact ⟨fun e => Prod.ext (inj e.1) (Prod.ext h e.2),by rintro rfl; exact ⟨rfl,rfl⟩⟩

def sectorUnits (γ : Bool × Fin g) (i j : Row r) : Fock.Op (Register g r) :=
  ∑ t : Fin r, unit Unit (γ,t) i j

theorem sector_independent {γ η : Bool × Fin g} (h : γ ≠ η) :
    Independent (sectorUnits (r:=r) γ) (sectorUnits η) := by
  intro i j k l
  unfold sectorUnits
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    unit_commute _ (fun e => h (congrArg Prod.fst e)) _ _ _ _

def rawFieldUnits (q : Bool) (i j : Alphabet g r) : Fock.Op (Register g r) :=
  if group i = group j then sectorUnits (q, group i) (rowOf i) (rowOf j) else 0

def fieldUnits (k l g r : ℕ) (q : Bool) (i j : Alphabet g r) : Module.End ℂ (W k l g r) :=
  fibersAux (States k l g r) (rawFieldUnits q i j)

theorem rawField_adj (q : Bool) : AdjointUnits (rawFieldUnits (g:=g) (r:=r) q) := by
  intro i j
  by_cases h : group i = group j
  · simp [rawFieldUnits,h,sectorUnits,star_sum,unit_star]
  simp [rawFieldUnits,h,Ne.symm h]

theorem rawField_independent {a b : Bool} (h : a ≠ b) :
    Independent (rawFieldUnits (g:=g) (r:=r) a) (rawFieldUnits b) := by
  intro i j v w
  unfold rawFieldUnits
  split_ifs
  · exact sector_independent (fun e => h (congrArg Prod.fst e)) _ _ _ _
  all_goals simp [Commute,SemiconjBy]

theorem rawField_blocks (q : Bool) : Blocks group (rawFieldUnits (g:=g) (r:=r) q) := by
  constructor
  · exact fun _ _ h => if_neg h
  intro i j a b hab
  by_cases hij : group i = group j
  · by_cases hja : group j = group a
    · have hia := hij.trans hja
      have hbi := hab.symm.trans hia.symm
      have hl : UnitsLaw (sectorUnits (r:=r) (q,group b)) :=
        ExteriorSeed.group_law Unit _
      simp only [rawFieldUnits,hij,hja,hab,if_true,hl _ _ _ _,rowOf_eq hja,rowOf_eq hbi]
    have hne : group i ≠ group a := fun h => hja (hij.symm.trans h)
    have hj : j ≠ a := fun e => hja (congrArg group e)
    have hb : b ≠ i := fun e => hne ((congrArg group e).symm.trans hab.symm)
    rw [if_neg hj,if_neg hb,sub_zero]
    apply sub_eq_zero.mpr
    simp only [rawFieldUnits,if_pos hij,if_pos hab]
    exact sector_independent (fun e => hne (congrArg Prod.snd e)) _ _ _ _
  have h1 : (if j = a then rawFieldUnits q i b else 0) = 0 := by
    split
    next e =>
      apply if_neg
      exact fun h => hij (h.trans (hab.symm.trans (congrArg group e).symm))
    rfl
  have h2 : (if b = i then rawFieldUnits q a j else 0) = 0 := by
    split
    next e =>
      apply if_neg
      exact fun h => hij ((congrArg group e).symm.trans (hab.symm.trans h))
    rfl
  rw [h1,h2,show rawFieldUnits q i j = 0 from if_neg hij]
  simp [bracket]

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Trace
section

/-! Trace replacement for bounded exterior entries. Unlike quadratures,
each exterior entry is bounded on the full state space. Thus the defect
can be estimated directly on the ket before taking the trace. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops
open HaarFlow (Bounded)
variable {g r m d u n : ℕ} [NeZero g]
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Seed (Op E) g r} {ψ : E} {R M v δ ρ : ℝ} {F : Frame E} {X : Op E}
    {tr : E →ₗ[ℂ] V}

theorem Word.matched (h : Word Ω F d u n X)
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (hx : ∀ w, Bounded M (F.data w).toLinearMap)
    (hc : ∀ q, Bounded M (F.aux q).toLinearMap)
    (hs : Stage Ω (observe ψ) m R v δ F)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (hg : (g:ℝ) ≤ M) (hw : g*v ≤ M) :
    Match Ω ψ m R M v δ d u n X := by
  have hm := (group_ge g).trans hg
  have hm₀ : 0 ≤ M := zero_le_one.trans hm
  induction h with
  | empty =>
    refine ⟨Poly.empty Ω,Poly.empty_order,?_,?_,?_⟩
    · simp [Poly.empty_mass]
    · simp [Poly.empty_mass]
    · intro S
      change ‖(1:Op E) _ - _‖ ≤ _
      simp [Poly.value_left_empty]
  | num a =>
    refine ⟨Poly.numerical Ω a,Poly.numerical_order a,?_,?_,?_⟩
    · simp [Poly.numerical_mass]
    · simp [Poly.numerical_mass]
    · rw [Nat.cast_zero,zero_mul,zero_mul]
      exact (action Ω hn ψ).numerical a
  | data a =>
    obtain ⟨P,hp,hP,ha⟩ := hs.data a
    refine ⟨P,hp,?_,?_,ha.mono hR ?_⟩
    · rwa [pow_one,pow_one,mul_comm]
    · rw [pow_one]; exact hP.trans hw
    · rw [Nat.cast_one,one_mul,pow_one]
      exact le_mul_of_one_le_left hd hm
  | aux a =>
    obtain ⟨P,hp,hP,ha⟩ := hs.aux a
    refine ⟨P,hp,?_,?_,ha.mono hR ?_⟩
    · rwa [pow_one,pow_zero,mul_one]
    · rw [pow_one]; exact hP.trans ((le_mul_of_one_le_left hv (group_ge g)).trans hw)
    · rw [Nat.cast_one,one_mul,pow_one]
      exact le_mul_of_one_le_left hd hm
  | mul h _ ih ih' =>
    exact ih.mul ih' (h.bound hn hx hc hg) hR hm₀ hv hd
  | pin _ hu ih => exact ih.pin hu hn hR hg hd

omit [NeZero g] in
theorem Match.trace (h : Match Ω ψ m (ρ^2) M v δ d u n X)
    (hi : Initial Ω m ρ (observe ψ) tr)
    (ht : ∀ x, ‖tr x‖ ≤ (2*((g*r:ℕ):ℝ))^2 * ‖x‖) :
    ‖tr (X ψ)‖ ≤ 2*((g*r:ℕ):ℝ) * (v^d * g^u) + (2*((g*r:ℕ):ℝ))^2*(d*M^n*δ) := by
  obtain ⟨P,_,hP,_,ha⟩ := h
  have he := ha (Poly.empty Ω)
  rw [Poly.value_empty,Poly.value_right_empty,Poly.empty_mass,mul_one] at he
  have h₀ : ‖X ψ - observe ψ (P.value m)‖ ≤ d*M^n*δ := he
  have h₁ := (hi.bound P).trans (mul_le_mul_of_nonneg_left hP (by positivity))
  refine (norm_le_norm_add_norm_sub (tr (observe ψ (P.value m))) (tr (X ψ))).trans ?_
  rw [norm_sub_rev,← map_sub]
  exact add_le_add h₁ ((ht _).trans (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)))

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Evaluate
section

/-! Evaluation of a word in the true exterior vacuum and coherent seed. -/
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
abbrev Total (k l g r : ℕ) (D : Design (g*r)) :=
  PiLp 2 (fun _ : Alphabet g r × Alphabet g r => PiLp 2 (fun _ : Fin D.n => W k l g r))

def evaluate (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) (X : Word k l g r) :
    Total k l g r D :=
  WithLp.toLp 2 (fun ij => WithLp.toLp 2 (fun z =>
    X ij.1 ij.2 (seed dual D ψ z)))

theorem evaluate_energy (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Word k l g r) :
    ‖evaluate dual D ψ X‖ ^ 2 =
      ∑ i, ∑ j, ∑ z, ‖X i j (seed dual D ψ z)‖ ^ 2 := by
  refine (PiLp.norm_sq_eq_of_L2 _ (evaluate dual D ψ X)).trans ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    PiLp.norm_sq_eq_of_L2 _ ((evaluate dual D ψ X) (i,j))
theorem evaluate_mean (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (F : Signs g → Word k l g r) :
    evaluate dual D ψ (meanWord F) =
    (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, evaluate dual D ψ (F σ) := by
  apply PiLp.ext
  intro ij
  apply PiLp.ext
  intro z
  simp only [evaluate,PiLp.toLp_apply,WithLp.ofLp_smul,Pi.smul_apply,WithLp.ofLp_sum,Finset.sum_apply,meanWord_apply,
    LinearMap.smul_apply,LinearMap.sum_apply]

theorem resolved [NeZero r] : Resolved g r := by
  intro b c n Q z
  exact ExteriorSeed.aux_kernel Q.array (fun j => flag (z (.inr j)).1)
    (fun j => flag (z (.inr j)).2) Q.idle

theorem initial_inner (ψ φ : States k l g r) :
    inner ℂ (initial ψ) (initial φ) = inner ℂ ψ φ := by
  rw [initial,initial,pure_inner,inner_self_eq_norm_sq_to_K,ExteriorPulse.vacuum_normalized]
  simp

theorem seed_energy (D : Design (g*r)) (dual : Bool) (ψ : States k l g r) (h : ‖ψ‖ = 1) :
    (∑ z, ‖seed dual D ψ z‖^2) = 1 := by
  refine Eq.trans ?_ (retained_unit D ψ h)
  apply sum_congr rfl
  intro z _
  rw [seed,norm_sq_eq_re_inner (𝕜:=ℂ),initial_inner,
    HaarPair.basisChange_inner,← norm_sq_eq_re_inner]

theorem evaluate_numerical (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (hψ : ‖ψ‖ = 1) (A : Numerical g r) :
    ‖evaluate dual D ψ (num A k l)‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) := by
  rw [evaluate_energy]
  simp only [num,HaarAction.num,Matrix.of_apply,LinearMap.smul_apply,Module.End.one_apply]
  refine le_trans (le_of_eq ?_) A.frobenius
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ z, ‖A.matrix i j‖^2 * ‖seed dual D ψ z‖^2 := by
      exact sum_congr rfl fun z _ => (congrArg (· ^ 2)
        (norm_smul_inner (H:=W k l g r) (A.matrix i j) (seed dual D ψ z))).trans (mul_pow _ _ _)
    _ = _ := by rw [← mul_sum,seed_energy D dual ψ hψ,mul_one]

theorem sum_rotate {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    (F : I → J → Z → ℝ) :
    (∑ i, ∑ j, ∑ z, F i j z) = ∑ z, ∑ i, ∑ j, F i j z := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_comm)

end FourierSchur.ExteriorHaar

end
end

-- Exterior Field Bound
section

/-! An individual exterior site is contractive on all fibers, including
the orthogonal complement of the prepared alternating subspace. -/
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
open ExteriorPulse (Row Slot site_star)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem partial_contract [FiniteDimensional ℂ H] {A : Module.End ℂ H}
    (h : A * star A * A = A) (x : H) : ‖A x‖ ≤ ‖x‖ := by
  let v := star A (A x)
  have hv : A v = A x := DFunLike.congr_fun h x
  have hp (y : H) : ⟪y,v⟫_ℂ = ⟪A y,A x⟫_ℂ := by
    rw [show v = star A (A x) from rfl,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  have hs := sq_nonneg ‖x-v‖
  rw [norm_sub_sq (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ) v,hp x,hp v,hv,
    ← norm_sq_eq_re_inner] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

theorem site_contract [FiniteDimensional ℂ H] {Γ : Type} [DecidableEq Γ] [Fintype Γ]
    (s : Slot Γ r) (i j : Row r)
    (x : Fibers (ExteriorPulse.Register Unit Γ r) H) :
    ‖fibersAux H (ExteriorPulse.site Unit s i j) x‖ ≤ ‖x‖ := by
  apply partial_contract
  rw [fibersAux_star,site_star,← map_mul,← map_mul,ExteriorSeed.site_mul,if_pos rfl,
    ExteriorSeed.site_mul,if_pos rfl]

theorem sector_bound (γ : Bool × Fin g) (i j : Row r) [FiniteDimensional ℂ H]
    (x : Fibers (Register g r) H) :
    ‖fibersAux H (sectorUnits γ i j) x‖ ≤ (r:ℝ) * ((r:ℝ) * ‖x‖) := by
  simp only [sectorUnits,ExteriorPulse.unit,map_sum,LinearMap.sum_apply]
  calc
    _ ≤ ∑ _ : Fin r, ∑ _ : Fin r, ‖x‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => site_contract _ _ _ x)
    _ = _ := by simp

theorem field_unit_bound (k l g r : ℕ) (q : Bool) (i j : Alphabet g r) :
    Bounded (E:=W k l g r) ((r:ℝ)*r) (fieldUnits k l g r q i j) := by
  intro x
  rw [fieldUnits,rawFieldUnits,mul_assoc]
  split
  · exact sector_bound _ _ _ x
  rw [map_zero,LinearMap.zero_apply,norm_zero]
  positivity

end FourierSchur.ExteriorHaar

end
end
