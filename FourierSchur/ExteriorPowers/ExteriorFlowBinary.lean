import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress
import FourierSchur.ExteriorPowers.ExteriorFieldGroupsStandard
import FourierSchur.CollectiveSwaps.RatioLarge
import FourierSchur.ExteriorPowers.ExteriorFlowFlags
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.AlphabetCircuits.ScheduleCutoff

-- Exterior Flow Binary
section

/-! Exact conversion from the selected clock word to the retained
H⁺ clock at half the time, including sign extension and extra precision.
There is no further rounding at this conversion. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

theorem half_quant (hp : τ+1 ≤ p) (ht : clock τ t = t) :
    quant p (t/2) = (clockWord τ t).signExtend (2*p+4) <<< (p-(τ+1)) := by
  have hz : t * (2:ℝ)^τ = (clockWord τ t).toInt := by
    conv_lhs => lhs; rw [← ht]
    rw [clock,div_mul_cancel₀ _ (by positivity : (2:ℝ)^τ ≠ 0)]
  have hh : t/2 * (2:ℝ)^p =
      ((clockWord τ t).toInt * (2:ℤ)^(p-(τ+1)):ℤ) := by
    push_cast
    rw [← hz]
    have he : (2:ℝ)^p = 2^τ*2*2^(p-(τ+1)) := by
      rw [← pow_succ,← pow_add,Nat.add_sub_of_le hp]
    rw [he]
    ring
  rw [quant,hh,Int.floor_intCast,BitVec.ofInt_mul,BitVec.signExtend,
    BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow]
  rw [show (2:ℤ)^(p-(τ+1)) = ((2:ℕ)^(p-(τ+1)):ℕ) by norm_cast,
    BitVec.ofInt_natCast,BitVec.toNat_ofNat]

def source (τ : ℕ) (i : ℕ) : Fin (τ+2) := ⟨min i (τ+1),by omega⟩

theorem source_spec (w : BitVec (τ+2)) (i : ℕ) :
    code w (source τ i) = if i < τ+2 then w.getLsbD i else w.msb := by
  change w.getLsbD (min i (τ+1)) = _
  split
  · rw [min_eq_left (by omega)]
  · rw [min_eq_right (by omega)]
    rfl

def slice (τ p : ℕ) (w : BitVec (τ+2)) : Bits (2*p+4) :=
  fun i => if i.val < p-(τ+1) then false else code w (source τ (i.val-(p-(τ+1))))

theorem slice_exact (hp : τ+1 ≤ p) (ht : clock τ t = t) :
    slice τ p (clockWord τ t) = code (quant p (t/2)) := by
  rw [half_quant hp ht]
  funext i
  change _ = ((clockWord τ t).signExtend (2*p+4) <<< (p-(τ+1))).getLsbD i.val
  rw [slice,source_spec,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend]
  have hi := i.isLt
  by_cases h : i.val < p-(τ+1) <;>
    simp [h,hi,show i.val-(p-(τ+1)) < 2*p+4 by omega]

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Transfer
section

/-! A reversible copy from an arbitrary addressed tape row to the
leading signed digits of the retained local clock. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

def count (τ p : ℕ) := 2*p+3-(p-(τ+1))
def destination (τ p : ℕ) (i : Fin (count τ p+1)) : Fin (2*p+4) :=
  ⟨i.val + (p-(τ+1)),by have := i.isLt; unfold count at this; omega⟩

theorem destination_injective (τ p : ℕ) : Function.Injective (destination τ p) := by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

def wiring (p : ℕ) (f : Fin (τ+2) → Fin a) : Transfers (count τ p) (a+(2*p+4)) where
  src i := left a (2*p+4) (f (source τ i.val))
  dst i := right a (2*p+4) (destination τ p i)
  apart _ _ := separate _ _ _ _
  distinct := (right_inj a _).comp (destination_injective τ p)

def load (p : ℕ) (f : Fin (τ+2) → Fin a) : Circuit (a+(2*p+4)) :=
  sendBits (wiring p f)

theorem cost (p : ℕ) (f : Fin (τ+2) → Fin a) :
    (load p f).length ≤ 2*p+4 := by
  rw [load,sendBits,transferPrefix_length,count]
  omega

theorem read_active (p : ℕ) (w : BitVec (τ+2)) (i : Fin (count τ p+1)) :
    slice τ p w (destination τ p i) = code w (source τ i.val) := by
  simp [slice,destination]

theorem read_passive (p : ℕ) (w : BitVec (τ+2)) (j : Fin (2*p+4))
    (h : ∀ i : Fin (count τ p+1), destination τ p i ≠ j) :
    slice τ p w j = false := by
  have hj : j.val < p-(τ+1) := by
    by_contra! hj
    exact h ⟨j.val - (p-(τ+1)),by unfold count; omega⟩
      (Fin.ext (Nat.sub_add_cancel hj))
  exact if_pos hj

theorem load_run (hp : τ+1 ≤ p) (f : Fin (τ+2) → Fin a) (x : Bits a)
    (ht : clock τ t = t) (hx : x ∘ f = code (clockWord τ t)) :
    Model.run (load p f) (ket (join x (zeros (2*p+4)))) =
      ket (join x (code (quant p (t/2)))) := by
  obtain ⟨y,hy,hw,he⟩ := sendBits_run (wiring p f) (join x (zeros (2*p+4)))
  rw [load,hy,← slice_exact hp ht]
  apply congrArg ket
  apply bits_ext
  · intro i
    have hv := he (left a (2*p+4) i)
      (fun j => (separate a (2*p+4) i (destination τ p j)).symm)
    exact hv.trans ((join_left x (zeros (2*p+4)) i).trans
      (join_left x (slice τ p (clockWord τ t)) i).symm)
  · intro j
    refine Eq.trans ?_ (join_right x (slice τ p (clockWord τ t)) j).symm
    by_cases hit : ∃ i, destination τ p i = j
    · obtain ⟨i,rfl⟩ := hit
      rw [read_active]
      have hi := hw i
      simp only [wiring,join_right,join_left,zeros,Bool.false_xor] at hi
      exact hi.trans (congrFun hx _)
    · have hv := he (right a (2*p+4) j)
        (fun i => (right_inj a (2*p+4)).ne (not_exists.mp hit i))
      exact hv.trans ((join_right x (zeros (2*p+4)) j).trans
        (read_passive p _ j (not_exists.mp hit)).symm)

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Slice Counts
section

/-! Stability of the spectral cuts under every auxiliary operation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)
variable [FiniteDimensional ℂ E] [CompleteSpace E]

theorem bad_independent (ha : AdjointUnits p.A) (L b : ℕ) (M : ℝ) (P : Module.End ℂ E)
    (h : ∀ i j, Commute (p.A i j) P) : Commute (p.bad ha L b M) P := by
  have hc (a : Fin g) : Commute (p.count a) P := Commute.sum_left _ _ _ fun i _ => h i i
  have ho : Commute (p.overflow ha b) P := by
    apply Commute.sub_left (Commute.one_left _)
    exact (HaarTail.keep_commute (bad:=p.long ha b)
      (fun a => (cut_commute (p.count_self ha a) _ (hc a)).symm) _).symm
  have hp (n : ℕ) (i j : Alphabet g r) : Commute ((p.Y^n) i j) P := by
    induction n generalizing i j with
    | zero =>
      rw [pow_zero,Matrix.one_apply]
      split
      · exact Commute.one_left _
      · exact Commute.zero_left _
    | succ n ih =>
      rw [pow_succ,Matrix.mul_apply]
      apply Commute.sum_left
      intro u _
      refine (ih i u).mul_left ?_
      rw [p.Y_entry]
      split
      · exact (h j u).smul_left _
      · exact Commute.zero_left _
  have hw : Commute (p.wide ha L M) P :=
    cut_commute (p.trace_self ha (2*L)) _ (Commute.sum_left _ _ _ fun i _ => hp (2*L) i i)
  exact (Commute.one_left _).sub_left
    (((Commute.one_left _).sub_left ho).mul_left ((Commute.one_left _).sub_left hw))

end FourierSchur.ExteriorFlow.Physical

/-! The good subspace is invariant at every intermediate group in the physical sequence, including prefixes in arbitrary order. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open ExteriorHaar (W Register localData standardData route routing route_data lettersByGroup group_letter)
open ExteriorFlow (Choice install install_data)
open TransportWords (filtration)
open WordCasimir (vec E V)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l g r m L b : ℕ} {M : ℝ} {d : Bool} {v : Choice} {hg : ∃ n : ℕ, g = 2^n}

open ExteriorFlow (phase mix)
open ExteriorHaar (groupHamilton groupInteraction_eq groupTerm continuousEnd localField rawGroups)

theorem bad_group (k l r : ℕ) (hg : ∃ n : ℕ, g = 2^n) (d : Bool) (v : Choice)
    (L b : ℕ) (M : ℝ) (a : Fin g) :
    let op := install k l r hg d v
    Commute (op.bad (install_data v d) L b M) (groupTerm op.A v.2.1 a) := by
  intro op
  let ha : AdjointUnits op.A := install_data v d
  have hf (i j : ExteriorPulse.Row r) :
      Commute (op.bad ha L b M) (localField k l r v.2.1 a i j) := by
    have he : localField k l r v.2.1 a i j =
        op.B (lettersByGroup g r (a,i)) (lettersByGroup g r (a,j)) :=
      ((ExteriorHaar.in_group k l v.2.1 a a i j).trans (if_pos rfl)).symm
    rw [he]
    exact op.bad_independent ha L b M _ (fun _ _ => op.independent _ _ _ _)
  unfold groupTerm swapSum
  apply Commute.smul_right
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  exact (op.bad_entry ha L b M _ _ ((group_letter a j).trans (group_letter a i).symm)).mul_right
    (hf _ _)

theorem bad_exp {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {A P : Op X} (h : Commute P A) (t : ℝ) :
    Commute P (phase A t) := by
  let B := (t * Complex.I : ℂ) • A
  have hc : Commute P B := h.smul_right _
  apply ContinuousLinearMap.ext
  intro x
  exact (OriginalAlphabet.exp_intertwine P B B (fun y => DFunLike.congr_fun hc.eq.symm y) x).symm

theorem bad_local (k l r : ℕ) (hg : ∃ n : ℕ, g = 2^n) (d : Bool) (v : Choice)
    (L b : ℕ) (M : ℝ) (a : Fin g) (t : ℝ) :
    let op := install k l r hg d v
    Commute (continuousEnd (W k l g r) (op.bad (install_data v d) L b M))
      (phase (groupHamilton k l d v.1 v.2.1 (mix r hg v) a) t) := by
  intro op
  rw [groupHamilton,groupInteraction_eq]
  exact bad_exp ((bad_group k l r hg d v L b M a).map (continuousEnd (W k l g r))) t

theorem good_prefix {x : W k l g r}
    (hx : (install k l r hg d v).bad (install_data v d) L b M x = 0)
    (G : List (Fin g)) (t : ℝ) :
    ∃ y, (install k l r hg d v).bad (install_data v d) L b M y = 0 ∧
      rawGroups k l r d v G t (route k l (routing r hg d v) x) =
        route k l (routing r hg d v) y := by
  let F := fun a => phase (groupHamilton k l d v.1 v.2.1 (mix r hg v) a) (-t)
  let P := (install k l r hg d v).bad (install_data v d) L b M
  have hc : Commute (continuousEnd (W k l g r) P) (G.map F).prod := by
    induction G with
    | nil => exact Commute.one_right _
    | cons a G ih => exact (bad_local k l r hg d v L b M a (-t)).mul_right ih
  refine ⟨(G.map F).prod x,?_,ExteriorHaar.route_product (routing r hg d v) G t x⟩
  have he : P ((G.map F).prod x) = (G.map F).prod (P x) := DFunLike.congr_fun hc.eq x
  exact he.trans ((congrArg (G.map F).prod hx).trans (map_zero _))

end FourierSchur.ExteriorTint.Local

end
end
end

-- Exterior Flow Continuous Loop
section

/-! The end point and pulse count. The subdivision count is
independent of the real time, including the zero branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open PaddedPhysical (orbit orbit_norm SetZero schedule iterate_bound blockHamiltonian)
open HaarDynamics (chosen_count chosen_regime)

variable [NeZero g] [NeZero r]

theorem continuous_loop
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : SetZero ψ)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖ψ‖ = 1)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4+1))^2 ≤ L) :
    let n := repetitions L A a
    let σ := PaddedTime.scale y n / 2
    let T := Duhamel.evolve (E:=Total k l g r D.n) (grid k l r D.n (chosen_count hg) dual)
      (PaddedPhysical.schedule L dual y) σ
    ‖(T^(4*n)) (ready dual D ψ) -
      ready dual D
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤
      Real.exp (-A*L) := by
  intro n σ T
  have heq : g*r = 2^bits L countPower d := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hd heq (smallPower (A+1) (a+1))
  obtain ⟨hm,hs',_⟩ := chosen_regime hL ha hs hg hr
  let P := fun x : States k l g r => SetZero x ∧ ‖x‖ = 1
  let f := fun x : States k l g r => orbit dual y x (4*σ^4)
  let e := ready (k:=k) (l:=l) dual D
  have hT (x : Total k l g r D.n) : ‖T x‖ = ‖x‖ :=
    Duhamel.evolve_norm (E:=Total k l g r D.n) _ _ _ x
  have hf (x : States k l g r) (h : P x) : P (f x) :=
    ⟨h.1.orbit _ _ _,(orbit_norm dual y x _).trans h.2⟩
  have he' (x : States k l g r) (h : P x) :
      ‖T (e x) - e (f x)‖ ≤ Real.exp (-(A+1)*L) :=
    continuous_step (k:=k) (l:=l) (g:=g) (r:=r) (a:=a+1) (A:=A+1) (σ:=σ)
      (chosen_count hg) dual y D x h.1 hL (by linarith) hl hm hs' hC hD hk hk' h.2 (half_bound (hN.2 y hy).1)
  have hb := iterate_bound (E:=States k l g r) (W:=Total k l g r D.n)
    P f e T _ hT hf he' ψ ⟨hψ,hn⟩ (4*n)
  have hend : f^[4*n] ψ = QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ :=
    ideal_end dual y n hN.1 ψ
  rw [hend] at hb
  exact hb.trans (loop_error hL he)

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Timing Budget
section

/-! Accounting for the resolved time, spectral cutoff, and fourfold
repetition. Constants use the same binary tape budget as 7.1. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarFinalParam
open PaddedPhysical (countPower smallPower repetitions)
variable {L c : ℕ} {a A : ℝ}
open PulseGrid (quality clockDepth clock_bounds)

theorem power_limit (L d : ℕ) : (L:ℝ)^d ≤ Real.exp (d*(L:ℝ)) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (L:ℝ)]) _

theorem timing_budget (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    {s t : ℝ} (hs : |s-t| ≤ ((2:ℝ)^clockDepth a A L c)⁻¹) :
    |s/2-t/2| * (Real.exp ((4*(a+1))*L) * (L:ℝ)^(degree c)) ≤
      Real.exp (-(A+1)*L) := by
  rw [← sub_div]
  apply (mul_le_mul ((half_bound hs).trans (clock_bounds hL ha hA).2)
    (mul_le_mul_of_nonneg_left (power_limit L (degree c)) (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (degree c)) (Nat.cast_nonneg (α:=ℝ) L)]

theorem charge_segment (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    {m : ℕ} (hm : m ≤ L^c) :
    (m:ℝ)*(4*Real.exp (-(quality A a c+1)*L)) ≤ Real.exp (-A*L) := by
  have hp : (m:ℝ) ≤ Real.exp (c*L:ℝ) :=
    le_trans (by exact_mod_cast hm) (power_limit L c)
  have h4 : (4:ℝ) ≤ Real.exp L := by
    linarith [Real.add_one_le_exp (L:ℝ), show (240:ℝ) ≤ L by exact_mod_cast hL]
  apply (mul_le_mul hp (mul_le_mul_of_nonneg_right h4 (by positivity))
    (by positivity) (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,quality]
  have ha' := (Nat.cast_nonneg (α:=ℝ) (power c)).trans ha
  nlinarith [mul_nonneg ha' (Nat.cast_nonneg (α:=ℝ) L)]

theorem charge_all (hL : 240 ≤ L)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    ((4*repetitions L A a:ℕ):ℝ) * (2*Real.exp (-(A+1)*L)) ≤ Real.exp (-(A-1)*L) := by
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hh : (8:ℝ) ≤ Real.exp L := by
    linarith [Real.add_one_le_exp (L:ℝ),show (240:ℝ) ≤ L by exact_mod_cast hL]
  rw [show -(A-1)*L = (L:ℝ) + (-A*L) by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul hh (PaddedPhysical.schedule_error hL he)
    (by positivity) (by positivity))
  exact le_of_eq (by ring)

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Dense Order
section

/-! The physically exposed row equals the stable sorter's bit order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorDual.Dense
open Model NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_sub nat_lt)
open OriginalAlphabet.GridPrinter (fadd)
open PulseRoutePlace (transport transport_ket)
variable {s d u e n : ℕ} {S E : ℕ → ℕ}

def move (s e d u i : ℕ) :=
  if i < d then s+e+i else
  if i < d+s then i-d else
  if i < d+s+u then e+i else
  if i < d+s+u+e then s+(i-(d+s+u)) else i

def order (h : d+s+u+e ≤ n) : Equiv.Perm (Fin n) := by
  let f : Fin n → Fin n := fun i => ⟨move s e d u i.val,by unfold move;split_ifs <;> omega⟩
  have hi : Function.Injective f := by
    intro i j h
    have he := congrArg Fin.val h
    change move s e d u i.val = move s e d u j.val at he
    apply Fin.ext
    unfold move at he
    split_ifs at he <;> omega
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

theorem order_val (h : d+s+u+e ≤ n) (i : Fin n) : (order h i).val = move s e d u i.val := rfl

theorem order_clock (h : d+s+u+e ≤ n) (i : Fin s) :
    (order h ⟨d+i.val,by omega⟩).val = i.val := by
  simp only [order_val,move]
  split_ifs <;> omega

theorem order_aux (h : d+s+u+e ≤ n) (i : Fin e) :
    (order h ⟨d+s+u+i.val,by omega⟩).val = s+i.val := by
  simp only [order_val,move]
  split_ifs <;> omega

theorem order_count (h : d+s+u+e ≤ n) (i : Fin d) :
    (order h ⟨i.val,by omega⟩).val = s+e+i.val := by
  simp only [order_val,move]
  split_ifs <;> omega

theorem order_word (h : d+s+u+e ≤ n) (i : Fin u) :
    (order h ⟨d+s+i.val,by omega⟩).val = s+e+d+i.val := by
  simp only [order_val,move]
  split_ifs <;> omega

theorem order_tail (h : d+s+u+e ≤ n) (i : Fin n) (hi : d+s+u+e ≤ i.val) :
    order h i = i := by
  apply Fin.ext
  simp only [order_val,move]
  split_ifs <;> omega

variable {D A : ℕ → ℕ}

theorem move_fast (hs : Fast S) (he : Fast E) (hd : Fast D) (hu : Fast A) :
    Fast (fun z : ℕ × ℕ => move (S z.1) (E z.1) (D z.1) (A z.1) z.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have a := hs.comp h.fst
  have b := he.comp h.fst
  have c := hd.comp h.fst
  have f := fadd c a
  have k := fadd f (hu.comp h.fst)
  exact A2TM.choose (nat_lt.comp (h.snd.pair c)) (fadd (fadd a b) h.snd)
    (A2TM.choose (nat_lt.comp (h.snd.pair f)) (nat_sub.comp (h.snd.pair c))
      (A2TM.choose (nat_lt.comp (h.snd.pair k)) (fadd b h.snd)
        (A2TM.choose (nat_lt.comp (h.snd.pair (fadd k b)))
          (fadd a (nat_sub.comp (h.snd.pair k))) h.snd)))

theorem move_payload (h : d+u ≤ n)
    (hp : d+s+u+e ≤ s+(e+n)) (hw : d+(s+u+e) ≤ s+(e+n))
    (x : Bits s) (y : Bits e) (a : Bits d) (v : Bits u) :
    transport (order hp) (ReachPad hw (ket (join a (join (join x v) y)))) =
      ket (join x (join y (Select.padded h (join a v)))) := by
  rw [ReachPad_ket,transport_ket]
  apply congrArg ket
  apply bits_ext
  · intro i
    have he : (order hp).symm (left s (e+n) i) =
        ⟨d+i.val,by omega⟩ := (order hp).symm_apply_eq.mpr (Fin.ext (order_clock hp i).symm)
    rw [Function.comp_apply,he,join_left]
    simp only [dif_pos (show d+i.val < d+(s+u+e) by omega)]
    change join a (join (join x v) y) (right d (s+u+e) (left (s+u) e (left s u i))) = _
    rw [join_right,join_left,join_left]
  intro i
  rw [join_right]
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin e ⊕ Fin n ≃ _).surjective i
  cases i with
  | inl i =>
    have he : (order hp).symm (right s _ (left e n i)) =
        ⟨d+s+u+i.val,by omega⟩ := (order hp).symm_apply_eq.mpr
      (Fin.ext ((order_aux hp i).symm))
    have hr : finSumFinEquiv (Sum.inl i : Fin e ⊕ Fin n) = left _ _ i := rfl
    rw [hr,Function.comp_apply,he,join_left]
    simp only [dif_pos (show d+s+u+i.val < d+(s+u+e) by omega)]
    have hi : (⟨d+s+u+i.val,by omega⟩ : Fin (d+(s+u+e))) = right d _ (right (s+u) _ i) :=
      Fin.ext (by change d+s+u+i.val = d+(s+u+i.val);omega)
    rw [hi,join_right,join_right]
  | inr i =>
    have hr : finSumFinEquiv (Sum.inr i : Fin e ⊕ Fin n) = right _ _ i := rfl
    rw [hr,Function.comp_apply,join_right,Select.padded]
    by_cases hi : i.val < d
    · let j : Fin d := ⟨i.val,hi⟩
      have he : (order hp).symm (right s _ (right e _ i)) = ⟨j.val,by omega⟩ :=
        (order hp).symm_apply_eq.mpr (Fin.ext (by
          rw [order_count]
          change s+(e+i.val) = s+e+i.val
          omega))
      rw [he]
      simp only [dif_pos (show j.val < d+(s+u+e) by omega),dif_pos (show i.val < d+u by omega)]
      exact (join_left a _ j).trans (join_left a v j).symm
    by_cases hj : i.val < d+u
    · let j : Fin u := ⟨i.val-d, by omega⟩
      have he : (order hp).symm (right s _ (right e _ i)) = ⟨d+s+j.val,by omega⟩ :=
        (order hp).symm_apply_eq.mpr (Fin.ext (by
          rw [order_word]
          change s+(e+i.val) = s+e+d+(i.val-d)
          omega))
      rw [he]
      simp only [dif_pos (show d+s+j.val < d+(s+u+e) by omega),dif_pos hj]
      have hj₁ : (⟨d+s+j.val,by omega⟩ : Fin (d+(s+u+e))) =
          right d _ (left _ _ (right s u j)) := Fin.ext (by change d+s+j.val = d+(s+j.val);omega)
      have hj₂ : (⟨i.val,hj⟩ : Fin (d+u)) = right d _ j :=
        Fin.ext (by change i.val = d+(i.val-d);omega)
      rw [hj₁,hj₂,join_right,join_left,join_right,join_right]
    let j := right s (e+n) (right e n i)
    have hv : j.val = s+(e+i.val) := rfl
    have he : (order hp).symm j = j :=
      (order hp).symm_apply_eq.mpr (order_tail hp j (by omega)).symm
    rw [dif_neg hj]
    change Select.padded hw _ ((order hp).symm j) = false
    rw [he,Select.padded,dif_neg (by omega)]

end FourierSchur.ExteriorDual.Dense

end
end

-- Exterior Flow Transfer Print
section

/-! A single binary-parameter machine prints the local clock copy
and its inverse for every pulse address. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

open EffectiveLibraryBinary (nat_sub nat_le)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallUniform (item uniform_sendBits)

def row (τ : ℕ) (j : Fin m) (i : Fin (τ+2)) : Fin (m*(τ+2)) :=
  finProdFinEquiv (j,i)

variable {T P N : ℕ → ℕ}

theorem fast_min {f h : ℕ → ℕ} (hf : Fast f) (hh : Fast h) :
    Fast (fun z => min (f z) (h z)) := by
  simp only [min_def]
  exact A2TM.choose (nat_le.comp (hf.pair hh)) hf hh

theorem print (j : ∀ z, Fin (N z)) (hj : Fast (fun z => (j z).val))
    (hn : Fast N) (ht : Fast T) (hp : Fast P) :
    Uniform parameters (fun z => N z*(T z+2)+(2*P z+4))
      (fun z => load (P z) (row (T z) (j z))) := by
  have hd := nat_sub.comp (hp.pair (fadd ht (fast_const 1)))
  have hc : Fast (fun z => count (T z) (P z)) :=
    nat_sub.comp ((fadd (fmul (fast_const 2) hp) (fast_const 3)).pair hd)
  have i := fast_min TMPair.unpair.snd (hc.comp TMPair.unpair.fst)
  have hs := fadd ht (fast_const 2)
  have hw := fmul hn hs
  refine uniform_sendBits (B:=fun z => wiring (P z) (row (T z) (j z)))
    (fadd hw (fadd (fmul (fast_const 2) hp) (fast_const 4))) hc ⟨?_,?_⟩
  · exact fadd (fast_min i ((fadd ht (fast_const 1)).comp TMPair.unpair.fst))
      ((fmul hs hj).comp TMPair.unpair.fst)
  · exact fadd (hw.comp TMPair.unpair.fst) (fadd i (hd.comp TMPair.unpair.fst))

theorem unprint (j : ∀ z, Fin (N z)) (hj : Fast (fun z => (j z).val))
    (hn : Fast N) (ht : Fast T) (hp : Fast P) :
    Uniform parameters (fun z => N z*(T z+2)+(2*P z+4))
      (fun z => dagger (load (P z) (row (T z) (j z)))) :=
  TMAdjoint.uniform_dagger (print j hj hn ht hp)

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Select Print
section

/-! Binary-time printing of the physical wire injection. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.ExteriorDual.Select
open Model NandCompiler
open Control (place place_length)
open BinaryQFT (localLayout layout_active)
variable {s d a e n u : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_sub nat_lt)
variable {S D A E N U : ℕ → ℕ}

theorem addr_fast (hs : Fast S) (hd : Fast D) (ha : Fast A) (he : Fast E)
    (bankSide wordSide : Bool) :
    Fast (fun z : ℕ × ℕ => addr (S z.1) (D z.1) (A z.1) (E z.1) bankSide wordSide z.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have a := hs.comp h.fst
  have b := hd.comp h.fst
  have c := ha.comp h.fst
  have e := he.comp h.fst
  have he₁ : Fast (fun z : ℕ × ℕ => if bankSide then E z.1 else 0) := by
    cases bankSide
    · exact fast_const 0
    exact e
  have hd₁ : Fast (fun z : ℕ × ℕ => if wordSide then D z.1 else 0) := by
    cases wordSide
    · exact fast_const 0
    exact b
  have r := fadd a e
  have t := fadd r b
  have f := fadd (fadd b b) c
  exact A2TM.choose (nat_lt.comp (h.snd.pair a)) h.snd
    (A2TM.choose (nat_lt.comp (h.snd.pair r))
      (fadd (fadd (fadd a f) he₁) (nat_sub.comp (h.snd.pair a)))
      (A2TM.choose (nat_lt.comp (h.snd.pair t))
        (fadd (fadd a hd₁) (nat_sub.comp (h.snd.pair r)))
        (fadd (fadd a (fadd f (fadd e e))) (nat_sub.comp (h.snd.pair t)))))

theorem route_print (hs : Fast S) (hd : Fast D) (ha : Fast A) (he : Fast E) (hn : Fast N)
    (bankSide wordSide : Bool) (hu : ∀ z, D z ≤ U z) (hv : ∀ z, U z-D z ≤ N z)
    {F : ∀ z, Circuit (S z+E z+U z)} (hF : Uniform parameters _ F) :
    Uniform parameters _ (fun z => route (S z) (D z) (A z) (E z) (N z)
      bankSide wordSide (hu z) (hv z) (F z)) := by
  have hL : Fast (fun z => size (S z) (D z) (A z) (E z) (N z)) :=
    fadd (fadd hs (fadd (fadd (fadd hd hd) ha) (fadd he he))) hn
  unfold route
  exact Rewire.uniform (M:=fun z => size (S z) (D z) (A z) (E z) (N z)) hF
    (fun z => localLayout (pins (S z) (D z) (A z) (E z) (N z)
      bankSide wordSide (hu z) (hv z))) id (SmallUniform.binary_k _) _ hL (fun _ => rfl)
    (fun z => addr (S z) (D z) (A z) (E z) bankSide wordSide)
    (addr_fast hs hd ha he bankSide wordSide) (fun z i => by rw [layout_active];rfl)

end FourierSchur.ExteriorDual.Select

end
end

-- Exterior Flow Fire
section

/-! Load the selected time address, run the local gates, and restore
that clock. The external tape is a genuine spectator of the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

open Control (pack flat nest place place_length pack_nest)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_run slot_ket)
variable {b n d : ℕ}

def rack (n : ℕ) (z : Bits d) : Space b →ₗᵢ[ℂ] Space (d+b+n) :=
  (Model.clean (d+b) n).comp (slot (turn (flat d b)) z)

theorem rack_ket (n : ℕ) (z : Bits d) (v : Bits b) :
    rack n z (ket v) = ket (join (join z v) (zeros n)) := by
  change Model.clean (d+b) n (slot (turn (flat d b)) z (ket v)) = _
  rw [slot_ket,pack_turn,NandCompiler.clean_ket]
  rfl

def wires (a d b n : ℕ) : Layout (a+d+b+n) (d+b+n) a :=
  turn (nest (flat (a+d+b) n) (nest (flat (a+d) b) (flat a d)))

def prepare (b n p : ℕ) (f : Fin (τ+2) → Fin a) :=
  place (flat (a+(2*p+4)+b) n)
    (place (flat (a+(2*p+4)) b) (load p f))

theorem wire_bits (x : Bits a) (u : Bits d) (v : Bits b) (n : ℕ) :
    pack (wires a d b n) x (join (join u v) (zeros n)) =
      join (join (join x u) v) (zeros n) := by
  rw [wires,pack_turn]
  change pack _ (pack (flat _ n) (zeros n) (pack (flat d b) v u)) x = _
  rw [pack_nest,pack_nest]
  rfl

theorem wire_slot (x : Bits a) (u : Bits d) (n : ℕ) (v : Space b) :
    slot (wires a d b n) x (rack n u v) = rack n (join x u) v := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,rack_ket,slot_ket,wire_bits]

theorem open_clock (hp : τ+1 ≤ p) (f : Fin (τ+2) → Fin a) (x : Bits a)
    (ht : clock τ t = t) (hx : x ∘ f = code (clockWord τ t)) (v : Space b) :
    Model.run (prepare b n p f) (rack n (join x (zeros (2*p+4))) v) =
      slot (wires a (2*p+4) b n) x (rack n (code (quant p (t/2))) v) := by
  rw [wire_slot]
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,rack_ket]
  apply Finset.sum_congr rfl
  intro y _
  apply congrArg (fun z => v y • z)
  have he : ∀ (u : Bits (a+(2*p+4))), ket (join (join u y) (zeros n)) =
      slot (flat _ n) (zeros n) (slot (flat _ b) y (ket u)) := by
    intro u
    rw [slot_ket,slot_ket]
    rfl
  rw [he,he,prepare,slot_run,slot_run,load_run hp f x ht hx]

def fire (b n p : ℕ) (f : Fin (τ+2) → Fin a) (U : Circuit (2*p+4+b+n)) :=
  prepare b n p f ++ place (wires a (2*p+4) b n) U ++ dagger (prepare b n p f)

theorem fired (hp : τ+1 ≤ p) (f : Fin (τ+2) → Fin a) (x : Bits a)
    (ht : clock τ t = t) (hx : x ∘ f = code (clockWord τ t)) (v w : Space b)
    (U : Circuit (2*p+4+b+n)) :
    ‖Model.run (fire b n p f U) (rack n (join x (zeros (2*p+4))) v) -
      rack n (join x (zeros (2*p+4))) w‖ =
    ‖Model.run U (rack n (code (quant p (t/2))) v) -
      rack n (code (quant p (t/2))) w‖ := by
  rw [fire,run_append,run_append,run_dagger,
    ← LinearIsometryEquiv.norm_map (Model.run (prepare b n p f)) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,open_clock hp f x ht hx,open_clock hp f x ht hx,
    slot_run,← map_sub,LinearIsometry.norm_map]

theorem fire_cost (f : Fin (τ+2) → Fin a) (U : Circuit (2*p+4+b+n)) :
    (fire b n p f U).length ≤ U.length + 2*(2*p+4) := by
  rw [fire,append_cost,append_cost,dagger_cost,place_length,
    prepare,place_length,place_length]
  have he := cost p f
  omega

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Tape
section

/-! Tensor-to-bit identification for the prepared pulse bank.
The same bit positions consumed by the clock loader occur in the tensor
product of physically prepared word states. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model GridTensorCore
open OriginalAlphabet.Hot (rows)
open NandCompiler (ket)
open BitCircuit (code)
open PulseCompact (clockWord)
open scoped Classical
variable {n τ : ℕ}

def tape (τ : ℕ) (s : Fin n → ℝ) : Bits (n*(τ+2)) :=
  (GridTensorCore.read (rows n (τ+2))).symm (fun i => code (clockWord τ (s i)))

theorem tape_read (τ : ℕ) (s : Fin n → ℝ) (j : Fin n) :
    tape τ s ∘ row τ j = code (clockWord τ (s j)) :=
  congrFun ((GridTensorCore.read (rows n (τ+2))).apply_symm_apply (fun i => code (clockWord τ (s i)))) j

theorem tape_tensor (τ : ℕ) (s : Fin n → ℝ) :
    state (rows n (τ+2)) (fun i => ket (code (clockWord τ (s i)))) = ket (tape τ s) := by
  apply PiLp.ext
  intro b
  rw [state_at]
  have ht : GridTensorCore.read (rows n (τ+2)) (tape τ s) = (fun i => code (clockWord τ (s i))) :=
    (GridTensorCore.read _).apply_symm_apply _
  by_cases h : b = tape τ s
  · subst b
    simp [ht,ket]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ((GridTensorCore.read (rows n (τ+2))).injective.ne h)
    rw [ht] at hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ket,hi])]
    simp [ket,h]

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Widen Bits
section

/-! A wider exchange primitive can be called from a shorter clock.
The low-order new bits stay zero, and sign bits are copied only to
the exposed high-order part. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Bits Circuit run)
open Model.Generation (Uniform)
open EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open ElementaryFixed (W)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate
  left_inj right_inj)
open SmallUniform (Transfers sendBits sendBits_run uniform_sendBits)
open EffectiveLibraryBinary (nat_sub)
open OriginalAlphabet.GridPrinter (fadd fmul)
open Timer (fast_min source source_spec)
open scoped Classical
variable {p q d m n : ℕ}

def count (p q : ℕ) := 2*q+3-(q-p)
def dst (p q : ℕ) (i : Fin (count p q+1)) : Fin (2*q+4) :=
  ⟨i.val + (q-p),by have := i.isLt; unfold count at this; omega⟩

theorem dst_injective (p q : ℕ) : Function.Injective (dst p q) := by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

def wiring (p q d m n : ℕ) : Transfers (count p q) (2*p+4+d+m+(2*q+4+n)) where
  src i := left _ _ (left _ _ (left _ d (source (2*p+2) i.val)))
  dst i := right _ _ (left _ n (dst p q i))
  apart _ _ := separate _ _ _ _
  distinct := (right_inj _ _).comp ((left_inj _ _).comp (dst_injective p q))

def load (p q d m n : ℕ) := sendBits (wiring p q d m n)

theorem slice (w : W p) (j : Fin (2*q+4)) :
    code (CTwoPackFixed.promote q w) j =
      if j.val < q-p then false else code w (source (2*p+2) (j.val-(q-p))) := by
  change (w.signExtend (2*q+4) <<< (q-p)).getLsbD j.val = _
  rw [source_spec,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend]
  have hj := j.isLt
  by_cases h : j.val < q-p <;>
    simp [h,hj,show j.val-(q-p) < 2*q+4 by omega]

theorem load_run (w : W p) (u : Bits d) (v : Bits m) (q n : ℕ) :
    Model.run (load p q d m n) (ket (join (join (join (code w) u) v) (zeros (2*q+4+n)))) =
      ket (join (join (join (code w) u) v)
        (join (code (CTwoPackFixed.promote q w)) (zeros n))) := by
  let x : Bits (2*p+4+d+m) := join (join (code w) u) v
  let z : Bits (2*q+4) := code (CTwoPackFixed.promote q w)
  let a := 2*p+4+d+m
  let b := 2*q+4+n
  obtain ⟨y,hy,hw,he⟩ := sendBits_run (wiring p q d m n) (join x (zeros b))
  rw [load,hy]
  apply congrArg ket
  apply bits_ext
  · intro i
    have hv := he (left a b i)
      (fun j => (separate a b i (left _ n (dst p q j))).symm)
    exact hv.trans ((join_left x (zeros b) i).trans (join_left x (join z (zeros n)) i).symm)
  · intro j
    refine Eq.trans ?_ (join_right x (join z (zeros n)) j).symm
    suffices y ∘ right a b = join z (zeros n) from congrFun this j
    apply bits_ext
    · intro k
      rw [join_left z (zeros n) k]
      by_cases hit : ∃ i, dst p q i = k
      · obtain ⟨i,rfl⟩ := hit
        have hi := hw i
        simp only [wiring,x,join_right,join_left,zeros,Bool.false_xor] at hi
        exact hi.trans (by simp [z,slice,dst])
      · have hk : k.val < q-p := by
          by_contra! hk
          exact hit ⟨⟨k.val-(q-p),by unfold count; omega⟩, Fin.ext (Nat.sub_add_cancel hk)⟩
        have hv := he (right a b (left _ n k)) (fun i =>
          (right_inj a b).ne ((left_inj _ n).ne (not_exists.mp hit i)))
        exact hv.trans ((join_right x (zeros b) _).trans (by simp [z,slice,hk,zeros]))
    · intro k
      have hv := he (right a b (right _ n k)) (fun i =>
        (right_inj a b).ne (separate _ n (dst p q i) k))
      exact hv.trans ((join_right x (zeros b) _).trans (join_right z (zeros n) k).symm)

variable {P Q D M N : ℕ → ℕ}

theorem print_load (hp : Fast P) (hq : Fast Q) (hd : Fast D) (hm : Fast M) (hn : Fast N) :
    Uniform parameters (fun z => 2*P z+4+D z+M z+(2*Q z+4+N z))
      (fun z => load (P z) (Q z) (D z) (M z) (N z)) := by
  have hg := nat_sub.comp (hq.pair hp)
  have hc : Fast (fun z => count (P z) (Q z)) :=
    nat_sub.comp ((fadd (fmul (fast_const 2) hq) (fast_const 3)).pair hg)
  have i := fast_min TMPair.unpair.snd (hc.comp TMPair.unpair.fst)
  have hw := fadd (fadd (fadd (fmul (fast_const 2) hp) (fast_const 4)) hd) hm
  refine uniform_sendBits (B:=fun z => wiring (P z) (Q z) (D z) (M z) (N z))
    (fadd hw (fadd (fadd (fmul (fast_const 2) hq) (fast_const 4)) hn)) hc ⟨?_,?_⟩
  · exact fast_min i ((fadd (fmul (fast_const 2) hp) (fast_const 3)).comp TMPair.unpair.fst)
  · exact fadd (hw.comp TMPair.unpair.fst) (fadd i (hg.comp TMPair.unpair.fst))

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Main Swap Raw
section

/-! The slot key stores N−1 with N=L². Recover L by a binary square
root to invoke the same precision-indexed swap circuit at L³. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SmallUniform (npow)
open OriginalAlphabet

def rawKey (L u j B : ℕ) :=
  Nat.pair (OriginalAlphabet.GridPrinter.Request.key (0,0,u,B,L^2-1)) j

abbrev Raw := ℕ × ℕ × ℕ × ℕ

def parse (q : ℕ) : Raw :=
  let i := GridPrinter.Request.parse q.unpair.1
  (Nat.sqrt (GridPrinter.Request.precision i), i.2.2.1, q.unpair.2, i.2.2.2.1)

theorem parse_key {L u j B : ℕ} (hL : 1 ≤ L) :
    parse (rawKey L u j B) = (L,u,j,B) := by
  have h : 1 ≤ L^2 := Nat.one_le_pow 2 _ hL
  simp only [parse,rawKey,Nat.unpair_pair,GridPrinter.Request.parse_key,
    GridPrinter.Request.precision,Nat.sub_add_cancel h,Nat.sqrt_eq']

theorem parse_fast : Fast parse := by
  have h := GridPrinter.Request.parse_fast.comp TMPair.unpair.fst
  have n := TMPair.nat_sqrt.comp (GridPrinter.Request.precision_fast.comp h)
  exact n.pair (h.snd.snd.fst.pair (TMPair.unpair.snd.pair h.snd.snd.snd.fst))

theorem key_fast {α : Type} [Data α] {l u j b : α → ℕ}
    (hl : Fast l) (hu : Fast u) (hj : Fast j) (hb : Fast b) :
    Fast (fun x => rawKey (l x) (u x) (j x) (b x)) := by
  have pair {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
      Fast (fun q => Nat.pair (f q) (g q)) := TMPair.pair.comp (hf.pair hg)
  have hs : Fast (fun x => l x ^ 2 - 1) :=
    EffectiveLibraryBinary.nat_sub.comp ((npow hl 2).pair (fast_const 1))
  unfold rawKey GridPrinter.Request.key
  dsimp only
  exact pair (pair (pair (fast_const 0) (fast_const 0)) (pair (pair hu hb) hs)) hj

def send (b : Raw → ℕ) (q : ℕ) := cubeKey (parse q).1 (b (parse q))

theorem send_key (b : Raw → ℕ) {L u j B : ℕ} (hL : 1 ≤ L) :
    send b (rawKey L u j B) = Nat.pair (b (L,u,j,B)) (L^3) := by
  rw [send,parse_key hL]
  rfl

theorem send_uniform {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
    {b : Raw → ℕ} (hb : Fast b) (hw : Fast w) (hf : Generation.Uniform parameters w D) :
    Fast (fun q => w (send b q)) ∧
    Generation.Uniform parameters (fun q => w (send b q)) (fun q => D (send b q)) ∧
    Generation.Uniform parameters (fun q => w (send b q))
      (fun q => dagger (D (send b q))) :=
  cube_uniform parse_fast.fst (hb.comp parse_fast) hw hf

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Flow Fire Print
section

/-! The binary machine replaces the active addresses by a contiguous
offset. The loader and inverse use identical row addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

open Control (flat nest place)
open GridFlagAux (turn)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (uniform_flat)
open TMAdjoint (uniform_append uniform_dagger)
variable {b n d : ℕ}

theorem addresses (i : Fin (d+b+n)) :
    a+i.val = (wires a d b n (.inl i)).val := by
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv (m:=d+b) (n:=n)).surjective i
  · obtain ⟨j|j,rfl⟩ := (finSumFinEquiv (m:=d) (n:=b)).surjective i
    · simp [wires,turn,nest,flat]
    · simp [wires,turn,nest,flat,Nat.add_assoc]
  · simp [wires,turn,nest,flat,Nat.add_assoc]

variable {T P N B F : ℕ → ℕ}
theorem fire_print (j : ∀ z, Fin (N z)) (hj : Fast (fun z => (j z).val))
    (hn : Fast N) (ht : Fast T) (hp : Fast P) (hb : Fast B) (hf : Fast F)
    {U : ∀ z, Circuit (2*P z+4+B z+F z)} (hu : Uniform parameters _ U) :
    Uniform parameters _ (fun z => fire (B z) (F z) (P z) (row (T z) (j z)) (U z)) := by
  have hx := fmul hn (fadd ht (fast_const 2))
  have hc := fadd (fmul (fast_const 2) hp) (fast_const 4)
  have hd := fadd (fadd hx hc) hb
  have hw := fadd hd hf
  have hv := uniform_flat (uniform_flat (print j hj hn ht hp) B hd) F hw
  have Hi := fast_id (α:=ℕ × ℕ)
  have hr := OriginalAlphabet.Rewire.uniform hu (fun z =>
    wires (N z*(T z+2)) (2*P z+4) (B z) (F z)) id (SmallUniform.binary_k _) _
    hw (fun _ => rfl) (fun z i => N z*(T z+2)+i)
    (fadd (hx.comp Hi.fst) Hi.snd) (fun z i => addresses i)
  exact uniform_append (uniform_append hv hr) (uniform_dagger hv)

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Loader
section

/-! Prepare all signed times once, use the domain of the loaded bank for
each pulse and reset the bank after the last pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation Control EffectiveLibraryBits
open NandCompiler (join ket zeros)
open ShuffleLift (slot slot_run slot_ket)
open SmallEraseTM (parameters uniform_flat)
open OriginalAlphabet.GridPrinter (fadd)
variable {e d b m h : ℕ}

def loadAt (d b m h : ℕ) (Q : Circuit e) :=
  place (flat (e+d+b+m) h) (place (flat (e+d+b) m)
    (place (flat (e+d) b) (place (flat e d) Q)))

theorem loadAt_run (Q : Circuit e) (z : Bits h) (v : Space b) (y : Bits d) (t s : Bits e)
    (ht : Model.run Q (ket t) = ket s) :
    Model.run (loadAt d b m h Q) (slot (flat (e+d+b+m) h) z (rack m (join t y) v)) =
      slot (flat (e+d+b+m) h) z (rack m (join s y) v) := by
  rw [loadAt,slot_run,← NandCompiler.expand v]
  simp only [map_sum,map_smul,rack_ket]
  apply Finset.sum_congr rfl
  intro i _
  have he (u : Bits e) : ket (join (join (join u y) i) (zeros m)) =
      slot (flat _ m) (zeros m) (slot (flat _ b) i (slot (flat _ d) y (ket u))) := by
    rw [slot_ket,slot_ket,slot_ket]
    rfl
  rw [he,he,slot_run,slot_run,slot_run,ht]

def withBank (Q : Circuit e) (d b m h : ℕ) (S : Circuit (e+d+b+m+h)) :=
  loadAt d b m h Q ++ S ++ dagger (loadAt d b m h Q)

theorem withBank_cost (Q : Circuit e) (d b m h : ℕ) (S : Circuit (e+d+b+m+h)) :
    (withBank Q d b m h S).length = S.length + (Q.length+(dagger Q).length) := by
  simp only [withBank,append_cost,dagger_cost,loadAt,place_length]
  omega

theorem withBank_error (Q : Circuit e) (d b m h : ℕ) (S : Circuit (e+d+b+m+h))
    {v v' w w' : Space (e+d+b+m+h)}
    (hv : Model.run (loadAt d b m h Q) v = v') (hw : Model.run (loadAt d b m h Q) w = w') :
    ‖Model.run (withBank Q d b m h S) v-w‖ = ‖Model.run S v'-w'‖ ∧
    ‖Model.run (dagger (withBank Q d b m h S)) w-v‖ = ‖Model.run S v'-w'‖ := by
  have he : ‖Model.run (withBank Q d b m h S) v-w‖ = ‖Model.run S v'-w'‖ := by
    rw [withBank,run_append,run_append,run_dagger,hv,
      ← LinearIsometryEquiv.norm_map (Model.run (loadAt d b m h Q)) (_-_),
      map_sub,LinearIsometryEquiv.apply_symm_apply,hw]
  refine ⟨he,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (Model.run (withBank Q d b m h S)) (_-_),
    map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev,he]

variable {E D B M H : ℕ → ℕ}

theorem withBank_print (he : Fast E) (hd : Fast D) (hb : Fast B) (hm : Fast M) (hh : Fast H)
    {Q : ∀ z, Circuit (E z)} (hq : Uniform parameters _ Q)
    {S : ∀ z, Circuit (E z + D z + B z + M z + H z)} (hs : Uniform parameters _ S) :
    let V := fun z => withBank (Q z) (D z) (B z) (M z) (H z) (S z)
    Uniform parameters _ V ∧ Uniform parameters _ (fun z => dagger (V z)) := by
  intro V
  have h₁ := fadd he hd
  have h₂ := fadd h₁ hb
  have h₃ := fadd h₂ hm
  have hp := uniform_flat (uniform_flat (uniform_flat (uniform_flat hq D h₁) B h₂) M h₃)
    H (fadd h₃ hh)
  have hv : Uniform parameters _ V :=
    TMAdjoint.uniform_append (TMAdjoint.uniform_append hp hs) (TMAdjoint.uniform_dagger hp)
  exact ⟨hv,TMAdjoint.uniform_dagger hv⟩

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Sequence
section

/-! The address sequence used by the evolution and both its resource and error proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Model Control
open PaddedPhysical (repetitions)
open Timer (fire)
variable {b m e h M τ p : ℕ}

theorem Timer.fire_positive (f : Fin (τ+2) → Fin e) (U : Circuit (2*p+4+b+m)) :
    0 < (fire b m p f U).length := by
  rw [fire,append_cost,append_cost,dagger_cost,
    Timer.prepare,place_length,place_length,Timer.load,SmallUniform.sendBits,
    SmallUniform.transferPrefix_length]
  omega

namespace Program

def instanceList (layout : Layout M (e+(2*p+4)+b+m) h)
    (address : ℕ → Fin (τ+2) → Fin e) (U : ℕ → Circuit (2*p+4+b+m)) (i : ℕ) :=
  place layout (fire b m p (address i) (U i))

def period (A a : ℝ) (L : ℕ) :=
  4*repetitions L (A+1) a

def segment (A a : ℝ) (L : ℕ)
    (layout : Layout M (e+(2*p+4)+b+m) h)
    (address : ℕ → Fin (τ+2) → Fin e) (U : ℕ → Circuit (2*p+4+b+m)) :=
  batch (instanceList layout address U) (OriginalAlphabet.PulseAddress.total L) (period A a L)

end Program
end FourierSchur.ExteriorFlow

end
end
