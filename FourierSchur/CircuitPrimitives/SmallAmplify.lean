import Mathlib.Tactic.Module
import FourierSchur.Arithmetic.FisherSampling
import FourierSchur.Foundations.CircuitModel
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.Foundations.FreeWords
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Interactions.TwoGroupCoupling
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Arithmetic.ModularOperations
import Mathlib.Algebra.Order.Group.MinMax
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.CircuitPrimitives.DyadicFlag
import Mathlib.Algebra.Polynomial.Eval.Defs

-- Small Amplify
section

/-! # Appendix A.7. Oblivious amplification for one induction step

The two reflection identities hold on the input and output subspaces.
No reflection about an unknown input vector is used. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SmallAmplify
open Model Real GridAmplification
variable {n : ℕ}

def step (U S D : UnitaryOn n) := (S.trans U.symm).trans (D.trans U)

theorem sin_next (a θ : ℝ) :
    sin (a+θ) = 2*cos a*sin θ + sin (a-θ) := by
  rw [sin_add,sin_sub]
  ring

theorem cos_next (a θ : ℝ) :
    cos (a+θ) = cos (a-θ) - 2*sin a*sin θ := by
  rw [cos_add,cos_sub]
  ring

/-- The unnormalized two-vector recurrence avoids division by sin θ. -/
theorem evolve (U S D : UnitaryOn n) (x y : Space n) (θ : ℝ)
    (hs : S (U x) = U x - (2*(sin θ:ℂ)) • y)
    (hy : S y = -y)
    (hd : D x = x)
    (hx : D (U.symm y) = (2*(sin θ:ℂ)) • x - U.symm y)
    (a : ℝ) :
    step U S D ((cos a:ℂ) • U x + (sin (a-θ):ℂ) • y) =
      (cos (a+θ+θ):ℂ) • U x + (sin (a+θ):ℂ) • y := by
  have h : S ((cos a:ℂ) • U x + (sin (a-θ):ℂ) • y) =
      (cos a:ℂ) • U x - (sin (a+θ):ℂ) • y := by
    rw [map_add,map_smul,map_smul,hs,hy,sin_next]
    push_cast
    module
  simp only [step,LinearIsometryEquiv.trans_apply,h,map_sub,map_smul,
    LinearIsometryEquiv.symm_apply_apply,hd,hx,LinearIsometryEquiv.apply_symm_apply]
  rw [cos_next (a+θ),add_sub_cancel_right]
  push_cast
  module

theorem iterate (U S D : UnitaryOn n) (x y : Space n) (θ : ℝ)
    (hs : S (U x) = U x - (2*(sin θ:ℂ)) • y)
    (hy : S y = -y)
    (hd : D x = x)
    (hx : D (U.symm y) = (2*(sin θ:ℂ)) • x - U.symm y)
    (k : ℕ) :
    (cos θ:ℂ) • (step U S D)^[k] (U x) =
      (cos ((2*k+1)*θ):ℂ) • U x + (sin ((2*k+1)*θ-θ):ℂ) • y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',← map_smul, ih, evolve U S D x y θ hs hy hd hx]
    simp only [Nat.cast_succ]
    rw [show (2*((k:ℝ)+1)+1)*θ = (2*k+1)*θ+θ+θ by ring,add_sub_cancel_right]

theorem exact (U S D : UnitaryOn n) (x y : Space n) {p : ℕ} (hp : 1 ≤ p)
    (hs : S (U x) = U x - (2*(sin (angle p):ℂ)) • y)
    (hy : S y = -y) (hd : D x = x)
    (hx : D (U.symm y) = (2*(sin (angle p):ℂ)) • x - U.symm y) :
    (step U S D)^[p] (U x) = y := by
  obtain ⟨ha,hb,hc⟩ := angle_bounds hp
  have h := iterate U S D x y (angle p) hs hy hd hx p
  rw [hc,cos_pi_div_two,sin_pi_div_two_sub,Complex.ofReal_zero,zero_smul,zero_add] at h
  have hcos := Real.cos_pos_of_mem_Ioo (show angle p ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hcos.ne') h

def program (A S D : Circuit n) : ℕ → Circuit n
  | 0 => A
  | k+1 => program A S D k ++ S ++ dagger A ++ D ++ A

theorem cost (A S D : Circuit n) (k : ℕ) :
    (program A S D k).length = (2*k+1)*A.length + k*(S.length+D.length) := by
  induction k with
  | zero => simp [program]
  | succ k ih =>
    simp only [program,List.length_append,dagger_cost,ih]
    ring

theorem run_program (A S D : Circuit n) (x : Space n) (k : ℕ) :
    run (program A S D k) x = (step (run A) (run S) (run D))^[k] (run A x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [program,Function.iterate_succ_apply']
    simp only [run_append,run_dagger,ih,step,LinearIsometryEquiv.trans_apply]

theorem control (k : ℕ) (hk : 1 ≤ k) :
    let p := ⌈Real.sqrt k⌉₊
    1 ≤ p ∧ (p:ℝ) ≤ 2 * Real.sqrt k ∧
      sin (angle p) * Real.sqrt k ∈ Set.Icc (0:ℝ) 1 := by
  let p := ⌈Real.sqrt k⌉₊
  have h₁ : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have h₂ : Real.sqrt k ≤ p := Nat.le_ceil _
  have hp : 1 ≤ p := by exact_mod_cast (h₁.trans h₂)
  obtain ⟨h₃,h₄⟩ := sin_bounds hp
  refine ⟨hp,?_,mul_nonneg h₃ (Real.sqrt_nonneg _),?_⟩
  · have h₅ := Nat.ceil_lt_add_one (Real.sqrt_nonneg (k:ℝ))
    dsimp [p] at *
    linarith
  · exact (mul_le_mul h₄ h₂ (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity))

end FourierSchur.SmallAmplify

end
end

-- Query Precision Phase
section

/-! # Exact one-bit phase at a signed, retained fixed-point time -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryPrecision
open Model BitCircuit Control Finset ElementaryFixed
variable {n p : ℕ}

def signIndex (p : ℕ) : Fin (2*p+4) := ⟨2*p+4-1,by omega⟩

def bitValue (p : ℕ) (i : Fin (2*p+4)) : ℝ :=
  (2*(2:ℝ)^i.val/2^p - if i = signIndex p then 2*2^(2*p+4)/2^p else 0)/2

theorem val_bits (u : W p) :
    (∑ i : Fin (2*p+4), if code u i then bitValue p i else 0) = val u := by
  have hm : code u (signIndex p) = u.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    rfl
  have ht : (∑ i : Fin (2*p+4), if code u i then 2*(2:ℝ)^i.val/2^p else 0) =
      2*(u.toNat:ℝ)/2^p := COneRotation.nat_angle u p
  calc
    _ = ((∑ i : Fin (2*p+4), if code u i then 2*(2:ℝ)^i.val/2^p else 0) -
      ∑ i : Fin (2*p+4), if i = signIndex p then
        (if code u i then (2:ℝ)*2^(2*p+4)/2^p else 0) else 0) / 2 := by
      rw [← sum_sub_distrib,sum_div]
      refine sum_congr rfl fun i _ => ?_
      unfold bitValue
      split_ifs <;> ring
    _ = _ := by
      rw [ht,sum_ite_eq',if_pos (mem_univ _),hm,ElementaryFixed.val,COneRotation.signed_real]
      split <;> ring

theorem phase_circuit (p : ℕ) (e : Layout n 1 (2*p+4)) (f : Bits 1 → ℝ) :
    ∃ c : Circuit n, c.length = 2*p+4 ∧
      ∀ (ψ : Space n) (u : W p) (b : Bits 1), split e (run c ψ) (code u) b =
        Complex.exp (((f b * val u : ℝ):ℂ) * Complex.I) * split e ψ (code u) b := by
  obtain ⟨c,hc,he⟩ := angle_register e (wave f) (wave_zero f) (wave_add f) (bitValue p)
  refine ⟨c,hc,fun ψ u b => ?_⟩
  rw [he,val_bits (p:=p) u,wave_apply]

theorem phase_error (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) (a : ℝ) :
    ‖Complex.exp (((a * time p x : ℝ):ℂ) * Complex.I) -
      Complex.exp (((a * x : ℝ):ℂ) * Complex.I)‖ ≤ |a| * ((2:ℝ)^p)⁻¹ := by
  let F := fun t : ℝ => Complex.exp ((t:ℂ) * Complex.I)
  have he (s t : ℝ) : ‖F s - F t‖ ≤ |s-t| := by
    have eq : F s - F t = F t * (Complex.exp (Complex.I * ((s-t:ℝ):ℂ)) - 1) := by
      rw [mul_sub,mul_one]
      unfold F
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [eq,norm_mul,show ‖F t‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
    simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=s-t))
  refine (he _ _).trans ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (time_error p hx) (abs_nonneg _)

end FourierSchur.QueryPrecision

end
end

-- C One Machine
section

/-! C.1. Shared Boolean logic for each branch. A single scratch area serves
both the offline circuit and all subsequent updates. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneMachine
open Model NandCompiler BitCircuit RoutingCircuit COneFlow COneAddress

variable {X I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m L s t : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}
  (p : Plan input out s t B S) (a : ℕ)

theorem causal_state (x : X) (z z' : Bits m) (k : ℕ) (hk : k ≤ m)
    (h : ∀ j : Fin m, j.val < k → z j = z' j) : p.state x z k = p.state x z' k := by
  induction k with
  | zero =>
    obtain ⟨f,_,hf⟩ := p.init
    exact congrArg Prod.snd ((hf (x,z)).symm.trans (hf (x,z')))
  | succ k ih =>
    obtain ⟨f,_,hf⟩ := p.next ⟨k,hk⟩
    exact (hf (x,z)).symm.trans ((congrArg f (show
      (p.base x,p.state x z k,z ⟨k,hk⟩) = (p.base x,p.state x z' k,z' ⟨k,hk⟩) by
        rw [ih (by omega) (fun j hj => h j (by omega)),h _ (Nat.lt_succ_self k)])).trans
          (hf (x,z')))

include p in
theorem causal_out (x : X) (z z' : Bits m) (i : Fin m)
    (h : ∀ j : Fin m, j < i → z j = z' j) : out x z i = out x z' i := by
  obtain ⟨f,_,hf⟩ := p.current i
  exact (hf (x,z)).symm.trans ((congrArg f (show
    (p.base x,p.state x z i.val) = (p.base x,p.state x z' i.val) by
      rw [causal_state p x z z' _ i.isLt.le h])).trans (hf (x,z')))

abbrev Aux (_ : Plan input out s t B S) (r : ℕ) :=
  Fin (width B) ⊕ ((Fin (m+1) × Fin (width S)) ⊕
     (Fin (width (Prob L)) ⊕ (Fin (16*(s+t)) ⊕ Fin r)))

abbrev Addr (q : Plan input out s t B S) (r : ℕ) :=
  (Fin (width I) ⊕ Fin m) ⊕ Aux q r

abbrev scratch (q : Plan input out s t B S) (r : ℕ) := Fintype.card (Aux q r)

theorem scratch_eq :
    scratch p a = width B + ((m+1)*width S + (width (Prob L) + (16*(s+t)+a))) := by
  simp only [scratch,Aux,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

def layout : Addr p a ≃ Fin (width I + m + scratch p a) :=
  (finSumFinEquiv.sumCongr (Fintype.equivFin _)).trans finSumFinEquiv

def src (i : Fin (width I)) : Addr p a := .inl (.inl i)
def dst (i : Fin m) : Addr p a := .inl (.inr i)
def shared (i : Fin (width B)) : Addr p a := .inr (.inl i)
def hist (k : Fin (m+1)) (i : Fin (width S)) : Addr p a := .inr (.inr (.inl (k,i)))
def pr (i : Fin (width (Prob L))) : Addr p a := .inr (.inr (.inr (.inl i)))
def work (i : Fin (16*(s+t))) : Addr p a := .inr (.inr (.inr (.inr (.inl i))))
def aux (i : Fin a) : Addr p a := .inr (.inr (.inr (.inr (.inr i))))

def blank (x : X) (z : Bits m) : Addr p a → Bool
  | .inl (.inl i) => code (input x) i
  | .inl (.inr i) => z i
  | .inr _ => false

def tape (x : X) (z : Bits m) (k : ℕ) (v : Bits (width (Prob L))) : Addr p a → Bool
  | .inl (.inl i) => code (input x) i
  | .inl (.inr i) => z i
  | .inr (.inl i) => code (p.base x) i
  | .inr (.inr (.inl (j,i))) => if j.val ≤ k then code (p.state x z j.val) i else false
  | .inr (.inr (.inr (.inl i))) => v i
  | .inr (.inr (.inr (.inr _))) => false

def stage (x : X) (z : Bits m) (k : ℕ) := tape p a x z k (zeros _)
def mark (x : X) (z : Bits m) (i : Fin m) := tape p a x z i.val (code (out x z i))

theorem blank_eq (x : X) (z : Bits m) :
    view (layout p a) (blank p a x z) = join (join (code (input x)) z) (zeros (scratch p a)) := by
  apply bits_ext
  · intro j
    rw [join_left]
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin (width I) ⊕ Fin m ≃ _).surjective j
    cases i with
    | inl i => exact (at_wire (layout p a) _ (src p a i)).trans (join_left _ _ i).symm
    | inr i => exact (at_wire (layout p a) _ (dst p a i)).trans (join_right _ _ i).symm
  · intro j
    rw [join_right]
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Aux p a)).surjective j
    exact at_wire (layout p a) _ (.inr i)

theorem read_hist (x : X) (z : Bits m) (j : Fin (m+1)) :
    stage p a x z j.val ∘ hist p a j = code (p.state x z j.val) := by
  funext i
  simp [stage,tape,hist]

theorem work_inj : Function.Injective (work p a) := by
  intro i j h
  simpa [work] using h

theorem hist_inj (j : Fin (m+1)) : Function.Injective (hist p a j) := by
  intro i k h
  simpa [hist] using h

theorem start :
    ∃ c : Circuit (width I + m + scratch p a), c.length ≤ 192*s+width B+width S ∧
      ∀ x z, run c (ket (view (layout p a) (blank p a x z))) =
        ket (view (layout p a) (stage p a x z 0)) := by
  let y := Fin.append (shared p a) (hist p a 0)
  have hy : Function.Injective y :=
    append_inj (by intro i j h; simpa [shared] using h) (hist_inj p a _) (by intro i j; simp [shared,hist])
  have hxy : Sep (src p a) y := by
    intro i j
    change src p a i ≠ Fin.append _ _ j
    cases j using Fin.addCases <;> simp [shared,src,hist]
  have hyz : Sep y (work p a) := by
    rw [sep_append]
    constructor <;> intro i j <;> simp [shared,hist,work]
  obtain ⟨c,hc,h⟩ := write (layout p a) p.init (src p a) y (work p a)
    (by omega) hy (work_inj p a) hxy (by intro i j; simp [src,work]) hyz
  refine ⟨c,by simpa only [width_product,add_assoc] using hc,?_⟩
  intro x z
  apply h (x,z) _ _ rfl _ (fun _ => rfl) _ _
  · intro j
    change blank p a x z (Fin.append _ _ j) = false
    cases j using Fin.addCases <;> simp [blank,shared,hist]
  · exact read_pair _ _ _ _ _ rfl (read_hist p a x z 0)
  · rintro ((i|i)|i|⟨j,i⟩|l|l|l) hn <;> try rfl
    · exact (hn (Fin.castAdd _ i) (Fin.append_left _ _ _)).elim
    · by_cases hj : j = 0
      · subst j
        exact (hn (Fin.natAdd _ i) (Fin.append_right _ _ _)).elim
      · have hp : ¬ j.val ≤ 0 := fun h => hj (Fin.ext (Nat.eq_zero_of_le_zero h))
        simp [stage,blank,tape,hp]

theorem advance (i : Fin m) :
    ∃ c : Circuit (width I + m + scratch p a), c.length ≤ 192*t+width S ∧
      ∀ x z, run c (ket (view (layout p a) (stage p a x z i.val))) =
        ket (view (layout p a) (stage p a x z (i.val+1))) := by
  let u := Fin.append (shared p a) (Fin.append (hist p a i.castSucc) (fun _ : Fin 1 => dst p a i))
  have huv : Sep u (hist p a i.succ) := by
    rw [sep_append,sep_append]
    refine ⟨?_,?_,?_⟩ <;> intro j k <;> simp [shared,hist,dst]
    exact fun he => (Nat.ne_of_lt (Nat.lt_succ_self i.val) (congrArg Fin.val he)).elim
  have huw : Sep u (work p a) := by
    rw [sep_append,sep_append]
    refine ⟨?_,?_,?_⟩ <;> intro j k <;> simp [shared,hist,dst,work]
  obtain ⟨c,hc,h⟩ := write (layout p a) (p.next i) u (hist p a i.succ) (work p a)
    (by omega) (hist_inj p a _) (work_inj p a) huv huw (by intro j k; simp [hist,work])
  refine ⟨c,hc,?_⟩
  intro x z
  apply h (x,z) _ _ _ _ (fun _ => rfl) (read_hist p a x z i.succ) _
  · exact read_pair _ _ _ _ _ rfl (read_pair _ _ _ _ _ (read_hist p a x z i.castSucc) rfl)
  · intro j
    simp [stage,tape,hist]
  · rintro ((l|l)|l|⟨j,k⟩|l|l|l) hn <;> try rfl
    have hj : j ≠ i.succ := fun he => hn k (by rw [he]; rfl)
    have hj' : j.val ≠ i.val+1 := fun e => hj (Fin.ext e)
    have he : j.val ≤ i.val+1 ↔ j.val ≤ i.val := by omega
    simp only [stage,tape,Fin.val_succ,he]

theorem evaluate (i : Fin m) :
    ∃ c : Circuit (width I + m + scratch p a), c.length ≤ 192*t+width (Prob L) ∧
      ∀ x z, run c (ket (view (layout p a) (stage p a x z i.val))) =
        ket (view (layout p a) (mark p a x z i)) := by
  let u := Fin.append (shared p a) (hist p a i.castSucc)
  have huv : Sep u (pr p a) := by
    rw [sep_append]
    constructor <;> intro j k <;> simp [shared,hist,pr]
  have huw : Sep u (work p a) := by
    rw [sep_append]
    constructor <;> intro j k <;> simp [shared,hist,work]
  obtain ⟨c,hc,h⟩ := write (layout p a) (p.current i) u (pr p a) (work p a)
    (by omega) (by intro j k hh; simpa [pr] using hh) (work_inj p a) huv huw
    (by intro j k; simp [pr,work])
  refine ⟨c,hc,?_⟩
  intro x z
  apply h (x,z) _ _ _ (fun _ => rfl) (fun _ => rfl) rfl _
  · exact read_pair _ _ _ _ _ rfl (read_hist p a x z i.castSucc)
  · rintro ((l|l)|l|⟨j,k⟩|l|l|l) hn <;> try rfl
    exact (hn l rfl).elim

end FourierSchur.COneMachine

end
end

-- Count Vacuum
section

/-! E.2. Supplying and removing a vacuum for the three shears. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountVacuum
open Model Control MPSControl GridFlagAux
open OccupationSigned
open ExactThree (ket zeroBits)

variable {n k a b : ℕ}

def tensor (v : Space n) (w : Space k) := loaded (fun _ => v) w

theorem at_pack (v : Space n) (w : Space k) (x : Bits n) (y : Bits k) :
    tensor v w (pack (flat n k) y x) = v x * w y := by
  rw [← split_pack,tensor,loaded_at,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem vacuum_norm (v : Space n) (w z : Space k) :
    ‖tensor v w - tensor v z‖ = ‖v‖ * ‖w-z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (split (flat n k)).norm_map,map_sub, PiLp.norm_sq_eq_of_L2,
    mul_pow,EuclideanSpace.norm_sq_eq (w-z), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.sub_apply,tensor,tensor,loaded_at,loaded_at,← sub_smul,norm_smul,mul_pow,
    PiLp.sub_apply,mul_comm]

theorem supply (v : Space n) (c : Circuit k) :
    run (CountErase.high n c) (clean n k v) = tensor v (run c (ket (zeroBits k))) := by
  have h : clean n k v = branch (zeroBits k) v := by
    apply (split (flat n k)).injective
    apply PiLp.ext
    intro i
    rw [branch_at]
    exact clean_block v i
  rw [h]
  apply (split (flat n k)).injective
  apply PiLp.ext
  intro i
  rw [CountErase.high_block,tensor,loaded_at]

theorem signed_norm (q u : ℕ) (hq : 0 < q) : ‖signedState q u‖ ≤ 1 := by
  obtain ⟨c,_,h⟩ := GridFlagSigned.shared q hq
  rw [← h,LinearIsometryEquiv.norm_map]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [MPSCoordinates.plane_norm_sq,one_pow]
  exact GridDeficit.plane_contraction _ _ _ (Grid.spacing_pos _)

theorem pad_block (v : Space n) (a b : ℕ) (y : Bits b) :
    split (promote (flat n (a+b)) (flat a b)) (clean n (a+b) v) y =
      if y = zeroBits b then clean n a v else 0 := by
  apply (split (flat n a)).injective
  apply PiLp.ext
  intro x
  rw [split_promote]
  have hz (n a : ℕ) (v : Space n) (x : Bits a) :
      split (flat n a) (clean n a v) x = if x = zeroBits a then v else 0 := clean_block v x
  have he : pack (flat a b) y x = zeroBits (a+b) ↔ y = zeroBits b ∧ x = zeroBits a := by
    rw [← show pack (flat a b) (zeroBits b) (zeroBits a) = zeroBits (a+b) from pack_zero _]
    exact pack_eq _ _ _ _ _
  rw [hz]
  simp only [he]
  by_cases h : y = zeroBits b <;> simp [h,hz]

theorem transfer (U : UnitaryOn (n+k)) (v : Space n) (w : Space k)
    (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) {δ ε : ℝ}
    (h : ‖U (tensor v w) - z • tensor v w‖ ≤ δ)
    (c : Circuit k) (hc : ‖run c (ket (zeroBits k)) - w‖ ≤ ε) :
    ‖U (run (CountErase.high n c) (clean n k v)) -
      z • run (CountErase.high n c) (clean n k v)‖ ≤ ε + δ + ε := by
  let y := tensor v (run c (ket (zeroBits k)))
  let x := tensor v w
  have he : ‖y - x‖ ≤ ε := by
    rw [show ‖y-x‖ = _ from vacuum_norm v (run c (ket (zeroBits k))) w]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans hc
  rw [supply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z • x) _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans (add_le_add ?_ h)) ?_)
  · rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact he
  · rw [← smul_sub,norm_smul,hz,one_mul,norm_sub_rev]
    exact he

end FourierSchur.CountVacuum

end
end

-- Grid Polynomial Words
section

/-! # Lemma G.3. The two comparison polynomials have coefficients in A_L

The endpoint jets already belong to the image of the graded word algebra.
The geometric inverse uses only finite sums and products in this subalgebra.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Pulse PowerSeries DuhamelPower
variable {ι : Type*} {L k N D H c : ℕ} {ν ρ K C₀ M z : ℝ}
variable {E : ℕ → Field ι} {S : Seed ι} {U : ℝ → Series ι}

def WordCoeffs (a : PowerSeries (Jet ι L)) : Prop :=
  ∀ j, coeff j a ∈ words ι L

theorem wordCoeffs_one : WordCoeffs (1 : PowerSeries (Jet ι L)) := by
  intro j
  rw [coeff_one]
  split
  · exact (words _ _).one_mem
  · exact (words _ _).zero_mem

variable {a b : PowerSeries (Jet ι L)}

theorem WordCoeffs.add (ha : WordCoeffs a) (hb : WordCoeffs b) : WordCoeffs (a+b) := by
  intro j
  rw [map_add]
  exact (words _ _).add_mem (ha j) (hb j)

theorem WordCoeffs.sub (ha : WordCoeffs a) (hb : WordCoeffs b) : WordCoeffs (a-b) := by
  intro j
  rw [map_sub]
  exact (FreeWords.words ι L).sub_mem (ha j) (hb j)

theorem WordCoeffs.mul (ha : WordCoeffs a) (hb : WordCoeffs b) : WordCoeffs (a*b) := by
  intro j
  rw [coeff_mul]
  exact (words _ _).sum_mem (fun p _ => (words _ _).mul_mem (ha p.1) (hb p.2))

theorem WordCoeffs.pow (ha : WordCoeffs a) (n : ℕ) : WordCoeffs (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact wordCoeffs_one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem WordCoeffs.geometric (ha : WordCoeffs a) : WordCoeffs (geometric L a) := by
  intro j
  rw [FreeWords.geometric,map_sum]
  exact (words _ _).sum_mem (fun i _ => (wordCoeffs_one.sub ha).pow i j)

/-- The two inverse polynomials, their pointwise bounds on the entire disk,
and the approximation to the actual ordered grid product at each node. -/
def WordConclusion (L k : ℕ) (ν z ρ K C₀ : ℝ) (S : Seed ι) (U : Series ι) : Prop :=
  ∃ (D : ℕ) (Q Q' : PowerSeries (Jet ι L)),
    Bounded D Q ∧ Bounded D Q' ∧ Q' * Q = 1 ∧ Q * Q' = 1 ∧
    FreeWords.eval D 0 Q = cut L U ∧
    (∀ w : ℂ, ‖w‖ ≤ ρ →
      FreeWords.eval D w Q' * FreeWords.eval D w Q = 1 ∧
      FreeWords.eval D w Q * FreeWords.eval D w Q' = 1 ∧
      jetMass ρ (FreeWords.eval D w Q) ≤ 3 ∧ jetMass ρ (FreeWords.eval D w Q') ≤ 3) ∧
    (∀ i < 2*L-1, jetMass ρ
      ((↑(gridUnit k z (table S L k ν z 1) (table S L k ν z 0) i) : Jet ι L) -
        FreeWords.eval D (sampled L z i) Q) ≤ 16 * localError L K C₀ z) ∧
    ∀ j, coeff j Q ∈ words ι L ∧ coeff j Q' ∈ words ι L

theorem Ready.words_conclusion {hρ : 0 < ρ}
    (h : Ready hρ N L k ν z K C₀ M E S U a b)
    (hp : ∀ j, coeff j a ∈ words ι L ∧ coeff j b ∈ words ι L) (hL : 4 ≤ L)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) (hzρ : z ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) (hsmall : localError L K C₀ z ≤ 1/4) :
    WordConclusion L k ν z ρ K C₀ S (U 1) := by
  obtain ⟨ha,hA⟩ := endpoint_majorant hM hρ.le hρ.le hs (by linarith) h.deg₁ h.size₁
  obtain ⟨hb,hB⟩ := endpoint_majorant hM hρ.le hρ.le hs (by linarith) h.deg₀ h.size₀
  let q := ratioUnit a b ha hb
  obtain ⟨hd,hi⟩ := bounded_ratio ha hb h.deg₁ h.deg₀
  refine ⟨N+L*N,↑q,↑q⁻¹,hd,?_,Units.inv_mul q,Units.mul_inv q,?_,?_,?_,?_⟩
  · rw [← inverse_constantUnit]
    exact hi
  · rw [eval_origin]
    exact cancel_negative _ hb h.origin
  · intro w hw
    rw [← inverse_constantUnit]
    exact endpoint_values hρ hρ hw ha hb h.deg₁ h.deg₀ hA hB
  · intro i hi
    have hz'' : ‖(z:ℂ)‖ ≤ ρ := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    exact endpoint_ratio_approx (by omega) hρ (sampled_norm (L:=L) hz'' i)
      hM hs h.deg₁ h.deg₀ h.size₁ h.size₀ _ _ hsmall
      (h.grid₁.approx hL hk hν hK hC hz hz' hi)
      (h.grid₀.approx hL hk hν hK hC hz hz' hi)
  · have ha' : WordCoeffs a := fun j => (hp j).1
    have hb' : WordCoeffs b := fun j => (hp j).2
    intro j
    refine ⟨ha'.mul hb'.geometric j,?_⟩
    unfold q ratioUnit
    rw [mul_inv_rev,inv_inv]
    exact hb'.mul ha'.geometric j

theorem Ready.words_threshold {hρ : 0 < ((L:ℝ)^D)⁻¹}
    (h : Ready hρ N L k ν ((L:ℝ)^H)⁻¹ K C₀ M E S U a b)
    (hp : ∀ j, coeff j a ∈ words ι L ∧ coeff j b ∈ words ι L)
    (hL : 4 ≤ L) (hD : D+5 ≤ H) (hc : c+13 ≤ H)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hm : 4*Real.exp (4*K)*C₀ ≤ (L:ℝ)^(c*L))
    (hM : 0 ≤ M) (hs : ((L:ℝ)^D)⁻¹*M ≤ 1/8) :
    WordConclusion L k ν ((L:ℝ)^H)⁻¹ ((L:ℝ)^D)⁻¹ K C₀ S (U 1) := by
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have h₂ : 0 < (L:ℝ) := by linarith
  have hz : 0 < ((L:ℝ)^H)⁻¹ := by positivity
  have hz' : ((L:ℝ)^H)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
  have hzρ : ((L:ℝ)^H)⁻¹ ≤ ((L:ℝ)^D)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ h₁ (by omega))
  obtain ⟨hsmall,_⟩ := rate hL hD hc hC hm
  exact h.words_conclusion hp hL hk hν hK hC hz hz' hzρ hM hs (by linarith only [hsmall])

end FourierSchur.GridSymbol

end
end

-- Grid Recursion
section

/-! # Construction of the grid expansion by positive word degree

The recursion terminates in L steps. Each newly constructed coefficient
uses only coefficients of strictly lower degree since the zero-degree
term of the forcing series vanishes.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords GridPrimitive Finset

variable {ι : Type} {A E : ℕ → Field ι} {L k n : ℕ} {B M ν r : ℝ}

theorem one_expansion (N : ℕ) (B r : ℝ) (hb : 0 ≤ B) :
    Expansion N B r 0 False 1 (1 : Field ι) := by
  have h : Profile (N-2*0) B False 1 (fun _ => 1) := by
    refine ⟨contDiff_const,fun h => h.elim,zero_le_one,?_⟩
    intro p hp t ht
    cases p with
    | zero => simp
    | succ p =>
      rw [iteratedDeriv_const,if_neg (by omega),norm_zero]
      positivity
  have hh : Expansion N B r 0 False (1*r^0) (atom (fun _ => 1) 0 0 (1 : Poly ι)) :=
    Expansion.one (mass_one.le) (by simp) h
  have he : atom (fun _ => 1) 0 0 (1 : Poly ι) = 1 := by
    funext t θ w
    simp [atom,phase]
  simpa only [he,pow_zero,one_mul] using hh

structure SeedBounds (L : ℕ) (B : ℝ) (A : ℕ → Field ι) : Prop where
  constant : A 0 = 0
  estimate : ∀ n, 0 < n → n ≤ L → Bound (4*L) B n True (B^n) (A n)

def source (A E : ℕ → Field ι) (n : ℕ) : Field ι :=
  ∑ p ∈ antidiagonal n, A p.1 * E p.2

theorem source_ext {E' : ℕ → Field ι} (hA : A 0 = 0) (h : ∀ i < n, E i = E' i) :
    source A E n = source A E' n := by
  apply sum_congr rfl
  intro p hp
  have hs := mem_antidiagonal.mp hp
  by_cases h0 : p.1 = 0
  · simp [h0,hA]
  rw [h _ (by omega : p.2 < n)]

theorem source_bound (h : Params L k ν B r) (ha : SeedBounds L B A)
    (hm : B ≤ M) (hn : n ≤ L) (h0 : E 0 = 1)
    (he : ∀ i, 0 < i → i < n → Expansion (4*L) B r i True (M^i) (E i)) :
    Expansion (4*L) B r n True (((L:ℝ)+1) * ((↑(4*L:ℕ)+1) * B * M^(n-1))) (source A E n) := by
  have hb : 0 ≤ B := zero_le_one.trans h.base
  have hr := h.radius.le
  have hm' := hb.trans hm
  let C := (↑(4*L:ℕ)+1) * B * M^(n-1)
  have hc : 0 ≤ C := by unfold C; positivity
  have hs : ∑ _p ∈ antidiagonal n, C ≤ ((L:ℝ)+1) * C := by
    rw [sum_const,Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    gcongr
  refine (Expansion.sum (antidiagonal n) (fun p => A p.1 * E p.2) (fun _ => C) ?_).weaken hs
  intro p hp
  have hp' := mem_antidiagonal.mp hp
  by_cases hp0 : p.1 = 0
  · rw [hp0,ha.constant,zero_mul]
    exact Expansion.zero.weaken hc
  have h₁ := Expansion.radius (ha.estimate p.1 (by omega) (by omega)) hr h.le_one
  have h₂ : Expansion (4*L) B r p.2 False (M^p.2) (E p.2) := by
    by_cases hp2 : p.2 = 0
    · rw [hp2,h0,pow_zero]
      exact one_expansion _ _ _ hb
    exact (he _ (by omega) (by omega)).mono le_rfl (fun _ => trivial) le_rfl
  refine (h₁.mul h₂ hb hr).mono hp'.le Or.inl ?_
  have hpow : B^p.1 ≤ B*M^(p.1-1) := by
    calc
      _ = B*B^(p.1-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
    (by positivity : (0:ℝ) ≤ ↑(4*L:ℕ)+1)) (pow_nonneg hm' p.2)).trans_eq ?_
  unfold C
  rw [mul_assoc, mul_assoc B, ← pow_add,show p.1-1+p.2=n-1 by omega,mul_assoc]

structure Constructed (N L k : ℕ) (ν B r M : ℝ) (A E : ℕ → Field ι) : Prop where
  initial : E 0 = 1
  estimate : ∀ i, 0 < i → i ≤ N → Expansion (4*L) B r i True (M^i) (E i)
  ode : ∀ i ≤ N, tangent ν (E i) (source A E i)
  shift : ∀ i ≤ N, Step k L ν r (M^i) (source A E i) (E i)

theorem construct (h : Params L k ν B r) (ha : SeedBounds L B A)
    (hm : B ≤ M) (hm' : 48*((L:ℝ)+1)*(↑(4*L:ℕ)+1)*B ≤ M) (hn : n ≤ L) :
    ∃ E, Constructed n L k ν B r M A E := by
  induction n with
  | zero =>
    have hs : source A (fun _ => 1) 0 = 0 := by simp [source,ha.constant]
    refine ⟨fun _ => 1,rfl,fun i hi hi' => by omega,?_,?_⟩
    · intro i hi
      rw [show i = 0 by omega,hs]
      intro V _ _ T t
      simp only [Pi.zero_apply,Pi.one_apply,map_zero]
      exact hasDerivAt_const _ _
    intro i hi
    rw [show i = 0 by omega,hs]
    intro t θ w hw hw' ht
    have hr := h.radius
    simp only [Pi.zero_apply,Pi.one_apply,sub_self,smul_zero,sub_zero,mass_zero,pow_zero]
    positivity
  | succ n ih =>
    obtain ⟨E,hE⟩ := ih (by omega)
    have hs := source_bound h ha hm hn hE.initial (fun i hi hi' => hE.estimate i hi (by omega))
    obtain ⟨H,he,hd,hstep⟩ := solve h hn hs
    let E' := Function.update E (n+1) H
    have hEq (i : ℕ) (hi : i ≤ n) : E' i = E i := Function.update_of_ne (by omega) _ _
    have he' : E' (n+1) = H := Function.update_self _ _ _
    have hs' (i : ℕ) (hi : i ≤ n+1) : source A E' i = source A E i :=
      source_ext ha.constant fun j hj => hEq j (by omega)

    have hcost : 48 * (((L:ℝ)+1) * ((↑(4*L:ℕ)+1) * B * M^(n+1-1))) ≤ M^(n+1) := by
      rw [Nat.add_sub_cancel,pow_succ']
      have hm₀ := zero_le_one.trans (h.base.trans hm)
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right hm' (pow_nonneg hm₀ n))
    have hs₀ := hs.nonneg h.radius.le
    refine ⟨E', (hEq 0 (Nat.zero_le _)).trans hE.initial,?_,?_,?_⟩
    · intro i hi hi'
      rcases hi'.eq_or_lt with rfl|hi''
      · rw [he']; exact he.weaken hcost
      rw [hEq i (by omega)]
      exact hE.estimate i hi (by omega)
    · intro i hi
      rw [hs' i hi]
      rcases hi.eq_or_lt with rfl | hi'
      · rw [he']; exact hd
      rw [hEq i (by omega)]
      exact hE.ode i (by omega)
    · intro i hi
      rw [hs' i hi]
      rcases hi.eq_or_lt with rfl | hi'
      · rw [he']; exact hstep.weaken ((mul_le_mul_of_nonneg_right (by norm_num) hs₀).trans hcost)
      rw [hEq i (by omega)]
      exact hE.shift i (by omega)

end FourierSchur.GridSymbol

end
end

-- Grid Symbol Local
section

/-! # Local estimates for the actual seed table of Algorithm G.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Pulse GridPrimitive Finset
variable {ι : Type} {L k : ℕ} {B ν ρ M z r : ℝ} {E A : ℕ → Field ι} {S : Seed ι}

theorem seed_mass (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8) (h₀ : A 0 = 0)
    (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    {t w : ℝ} (ht : t ≤ 1) (θ : ℝ) (hw : 0 < w) (hw' : w ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    let _ := jetNormedRing ι L hρ
    ‖1 + (x:ℂ) • total L A t θ w‖ ≤ 1 + 2*x := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  have h₁ : ‖(1 : Jet ι L)‖ = 1 := by
    rw [← map_one (cut L)]
    exact weight_one
  have h₂ : ‖total L A t θ w‖ ≤ 2 :=
    total_mass hρ hM hs h₀ hA ht θ (by rwa [Complex.norm_real,Real.norm_of_nonneg hw.le])
  refine (norm_add_le _ _).trans ?_
  rw [h₁,norm_smul,Complex.norm_real,Real.norm_of_nonneg hx,mul_comm (2:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hx)

theorem localized (hL : 4 ≤ L) (_hk : 0 < k) (hν : 0 ≤ ν)
    (hz : 0 < z) (hzr : z ≤ r) (_hr : r ≤ 1)
    (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8)
    (h₀ : E 0 = 1) (hA₀ : A 0 = 0)
    (hE : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    (hseed : ∀ (t θ w : ℝ), (↑(Pulse.run (pulseUnit L) (S t θ (a ν+w) w)) : Jet ι L) =
      1 + ((w^k*(a ν+w):ℝ):ℂ) • total L A t θ w)
    (hlocal : ∀ n ≤ L, ∀ t θ w : ℝ, 0 < w → w ≤ r → t+w^k*(a ν+w) ≤ 1 →
      mass (E n (t+w^k*(a ν+w)) (θ+w^k*b ν) w - E n t θ w -
        ((w^k*(a ν+w):ℝ):ℂ) • ((∑ p ∈ antidiagonal n, A p.1 * E p.2) t θ w)) ≤
        M^n * (w/r)^(2*L)) :
    Localized hρ L k ν z 2 (2*(r⁻¹)^(2*L)) E S := by
  let _ := jetNormedRing ι L hρ
  intro e he i hi
  have he₁ : e ≤ 1 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl|rfl <;> norm_num
  let w := scale L (i+1) z
  obtain ⟨hw₁,hw₂⟩ := scale_bounds (L := L) hz (Nat.succ_pos i) (by omega)
  have hL₀ : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hw : 0 < w := lt_of_lt_of_le (by positivity) hw₁
  have hw' : w ≤ r := hw₂.trans hzr
  let T := fun j : ℕ => e - (j:ℝ)*w^k*(a ν+w)
  let Q := fun j : ℕ => ν*e - (j:ℝ)*w^k*b ν
  have ha : 0 < a ν + w := by unfold a; positivity
  have hx : 0 ≤ w^k*(a ν+w) := by positivity
  have ht (j : ℕ) : T j ≤ 1 := (sub_le_self _ (by positivity)).trans he₁
  have hp (j : ℕ) : T (j+1) + w^k*(a ν+w) = T j := by unfold T; push_cast; ring
  have hq (j : ℕ) : Q (j+1) + w^k*b ν = Q j := by unfold Q; push_cast; ring
  have hout (j : ℕ) (hj : 2 ≤ (j:ℝ)*spacing k ν w) : T j ≤ -1 := by
    change 2 ≤ (j:ℝ)*(w^k*(a ν+w)) at hj
    unfold T
    rw [mul_assoc]
    linarith
  have htable (j : ℕ) : (↑(table S L k ν z e i j) : Jet ι L) =
      1 + ((w^k*(a ν+w):ℝ):ℂ) • total L A (T (j+1)) (Q (j+1)) w := by
    have heq : table S L k ν z e i j =
        Pulse.run (pulseUnit L) (S (max (-1) (T (j+1))) (Q (j+1)) (a ν+w) w) := by
      simp only [T,Q,Nat.cast_add,Nat.cast_one]
      rfl
    rw [heq,hseed]
    rcases le_total (-1) (T (j+1)) with hl|hl
    · rw [max_eq_right hl]
    rw [max_eq_left hl,total_before_A hA₀ hA le_rfl,total_before_A hA₀ hA hl]
  have htrace (j : ℕ) : trace L k ν z e E i j = total L E (T j) (Q j) w := rfl
  constructor
  · intro j _
    rw [htable]
    exact seed_mass hρ hM hs hA₀ hA (ht (j+1)) (Q (j+1)) hw hw' hx
  · intro j _
    rw [htable,htrace,htrace]
    have h := total_defect (ν := ν) (k := k) (E := E) (A := A)
      hρ hM hs (fun n hn => hlocal n hn (T (j+1)) (Q (j+1)) w hw hw'
        (by rw [hp]; exact ht j))
    rw [hp,hq] at h
    exact h
  · intro j hj
    rw [htrace]
    exact total_before_E h₀ hE (hout j hj) _ _
  · intro j _ hj
    have hlt : T (j+1) ≤ -1 := by linarith [hout j hj,hp j]
    rw [htable,total_before_A hA₀ hA hlt,smul_zero,add_zero]

end FourierSchur.GridSymbol

end
end

-- Grid Seed Bound
section

/-! # G.3. Derivative and Fourier cost of each marked monomial -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords
variable {ι : Type*} {N n : ℕ} {B C K G a : ℝ}

theorem bound_power (N : ℕ) (hB : 0 ≤ B) (j : ℕ) (P : Poly ι) (hP : mass P ≤ 1) :
    Bound N B 0 False 1 (fun _ _ w => w^j • P) := by
  have h : Bound N B 0 False 1 (fun _ _ w => (w^j * Complex.exp
      (((0:ℤ):ℂ)*Complex.I*(0:ℝ)) * (1:ℂ)) • P) := by
    have he : ∀ p ≤ N, ∀ t ≤ (1:ℝ),
        ‖iteratedDeriv p (fun _ : ℝ => (1:ℂ)) t‖ ≤ 1 * p.factorial * B^p := by
      intro p _ t _
      rw [iteratedDeriv_const]
      split
      · subst p; simp
      · rw [norm_zero]; positivity
    simpa using (Bound.single (n := 0) (flat := False) (fun _ => 1) 0 j P hP
      (by simp) contDiff_const (fun h => h.elim) zero_le_one he)
  simpa using h

theorem bound_letter (N : ℕ) (hB : 0 ≤ B) (i : ι) :
    Bound N B 0 False 1 (fun _ _ _ => letter i) := by
  simpa using bound_power N hB 0 (letter i) (mass_letter _).le

theorem bound_scale (ι : Type*) (N : ℕ) (hB : 0 ≤ B) (ha : |a| ≤ 1) :
    Bound N B 0 False 2 (fun _ _ w => ((a:ℂ)+w) • (1 : Poly ι)) := by
  have hs : Bound N B 0 False 1 (fun _ _ _ => (1 : Poly ι)) := by
    simpa using bound_power N hB 0 (1 : Poly ι) mass_one.le
  have hw := bound_power N hB 1 (1 : Poly ι) mass_one.le
  have h := (hs.smul (a:ℂ)).add hw
  have hc : ‖(a:ℂ)‖ * 1 + 1 ≤ 2 := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  have he : (a:ℂ) • (fun _ _ _ => (1:Poly ι) : GridSymbol.Field ι) +
      (fun _ _ w => w^1 • (1 : Poly ι) : GridSymbol.Field ι) =
      fun _ _ w => ((a:ℂ)+w) • (1:Poly ι) := by
    funext t θ w; simp [add_smul]
  rw [he] at h
  exact h.mono le_rfl id hc

def markedCost (N : ℕ) (G C : ℝ) := ((N:ℝ)+1)*(((N:ℝ)+1)*G*C)*1
def leafCost (N : ℕ) (G C : ℝ) := ((N:ℝ)+1)*2*markedCost N G C

theorem costs (N : ℕ) (hg : 1 ≤ G) (hc : 1 ≤ C) :
    1 ≤ markedCost N G C ∧ markedCost N G C ≤ leafCost N G C := by
  have h₁ : 1 ≤ (N:ℝ)+1 := by simp
  have ht : 1 ≤ markedCost N G C :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ hg) hc)) le_rfl
  exact ⟨ht,le_mul_of_one_le_left (zero_le_one.trans ht) (by linarith)⟩

variable (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)

def factor (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (t θ : ℝ) (i : ι) : ℂ := ↑(g t*c i t θ)

theorem bound_marked (hB : 0 ≤ B)
    (hg : Bound N B 0 True G (fun t _ _ => (g t:ℂ) • (1:Poly ι)))
    (hc : ∀ i, Bound N B 1 False C (fun t θ _ => (c i t θ:ℂ) • (1:Poly ι))) (i : ι) :
    Bound N B 1 True (markedCost N G C) (fun t θ _ => factor g c t θ i • letter i) := by
  have h := ((hg.mul (hc i) hB).mul (bound_letter N hB i) hB)
  have he : ((fun t _ _ => (g t:ℂ) • (1:Poly ι)) *
      (fun t θ _ => (c i t θ:ℂ) • (1:Poly ι)) *
      (fun _ _ _ => letter i) : GridSymbol.Field ι) =
      fun t θ _ => factor g c t θ i • letter i := by
    funext t θ w
    simp only [factor,Pi.mul_apply,Complex.ofReal_mul,one_mul,smul_mul_assoc,smul_smul]
  rw [he] at h
  exact h.mono le_rfl (by simp) le_rfl

end FourierSchur.GridSeed

end
end

-- Grid Quartic Form
section

/-! # G.1. Homogeneous Lie form of the quartic target -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSymbol
open GridSeed Pulse FreeWords
universe u
variable {ι R : Type*} [Ring R] [Algebra ℂ R] {L p : ℕ}

def treeEval (X : ι → R) : Pulse.Tree ι → R
  | .letter i => X i
  | .fork a b => bracket (treeEval X a) (treeEval X b)

def quarticEval (l : List (ℝ × Pulse.Tree ι)) (X : ι → R) : R :=
  (l.map fun t => (t.1:ℂ) • treeEval X t.2).sum

theorem tree_eval (t : Pulse.Tree ι) (X : ι → R) :
    (treeForm t).value X = treeEval X t := by
  induction t with
  | letter i => rfl
  | fork a b ha hb => simp only [treeForm,LieForm.value,ha,hb,treeEval]

theorem quartic_eval_letter (l : List (ℝ × Pulse.Tree ι)) :
    quarticEval l letter = quarticY l := by
  simp only [quarticEval,quarticY,← tree_eval,treeForm_value]

/-- The syntax for homogeneous Lie forms needs one generator even to represent zero.
Nonempty lists of trees supply such a generator automatically. -/
theorem quartic_form [Nonempty ι] (l : List (ℝ × Pulse.Tree ι))
    (ht : ∀ r ∈ l, leaves r.2 = 4) :
    ∃ P : LieForm ι 4, P.value letter = quarticY l ∧
      ∀ {R : Type u} [Ring R] [Algebra ℂ R] (X : ι → R), P.value X = quarticEval l X := by
  induction l with
  | nil =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    let t : LieForm ι 2 := .bracket (.letter i) (.letter i)
    refine ⟨.scaleBy 0 (.bracket t t),?_,?_⟩
    · simp [LieForm.value,quarticY]
    · intro R _ _ X
      simp [LieForm.value,quarticEval]
  | cons r l ih =>
    obtain ⟨v,hv,hx⟩ := ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))
    have hs : ∃ T : LieForm ι (leaves r.2), T.value letter = treeValue r.2 ∧
        ∀ {R : Type u} [Ring R] [Algebra ℂ R] (X : ι → R), T.value X = treeEval X r.2 :=
      ⟨treeForm _,treeForm_value _,fun X => tree_eval _ X⟩
    rw [ht r (List.mem_cons_self ..)] at hs
    obtain ⟨w,hw,he⟩ := hs
    refine ⟨.plus (.scaleBy r.1 w) v,?_,?_⟩
    · rw [LieForm.value,LieForm.value,hw,hv]
      simp [quarticY]
    · intro R _ _ X
      rw [LieForm.value,LieForm.value,he,hx]
      simp [quarticEval]

theorem tree_nonempty (t : Pulse.Tree ι) : Nonempty ι := by
  induction t with
  | letter i => exact ⟨i⟩
  | fork _ _ h _ => exact h

theorem quartic_form_or_nil (l : List (ℝ × Pulse.Tree ι)) (ht : ∀ r ∈ l, leaves r.2 = 4) :
    l = [] ∨ ∃ P : LieForm ι 4, P.value letter = quarticY l ∧
      ∀ {R : Type u} [Ring R] [Algebra ℂ R] (X : ι → R), P.value X = quarticEval l X := by
  cases l with
  | nil => exact .inl rfl
  | cons r l =>
    let _ := tree_nonempty r.2
    exact .inr (quartic_form (r::l) ht)

theorem bracket_mass (a b : Poly ι) : mass (bracket a b) ≤ 2*mass a*mass b := by
  rw [bracket,sub_eq_add_neg]
  refine (mass_add _ _).trans ?_
  rw [mass_neg]
  exact (add_le_add (mass_mul _ _) (mass_mul _ _)).trans (le_of_eq (by ring))

theorem tree_mass (t : Pulse.Tree ι) :
    mass (treeValue t) ≤ (2:ℝ)^(leaves t-1) := by
  induction t with
  | letter i => simp [treeValue,leaves]
  | fork a b ha hb =>
    rw [treeValue,leaves]
    refine (bracket_mass _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
      hb (mass_nonneg _) (by positivity)).trans ?_)
    rw [← pow_succ',← pow_add,show leaves a-1+1+(leaves b-1) = leaves a+leaves b-1 by
      have := leaves_pos a
      have := leaves_pos b
      omega]

theorem quartic_mass_le (l : List (ℝ × Pulse.Tree ι)) (ht : ∀ r ∈ l, leaves r.2 = 4)
    {M : ℝ} (hb : ∀ r ∈ l, |r.1| ≤ M) : mass (quarticY l) ≤ 8*l.length*M := by
  induction l with
  | nil => simp [quarticY]
  | cons r l ih =>
    have h := tree_mass r.2
    rw [ht r (List.mem_cons_self ..)] at h
    norm_num at h
    have hm := mul_le_mul (hb r (List.mem_cons_self ..)) h (mass_nonneg _)
      ((abs_nonneg _).trans (hb r (List.mem_cons_self ..)))
    have hh := ih (fun s hs => ht s (List.mem_cons_of_mem _ hs))
      (fun s hs => hb s (List.mem_cons_of_mem _ hs))
    change mass ((r.1:ℂ) • treeValue r.2 + quarticY l) ≤ _
    refine (mass_add _ _).trans ?_
    rw [mass_smul,Complex.norm_real,Real.norm_eq_abs,List.length_cons]
    push_cast
    linarith

theorem quartic_mass (hL : 4 ≤ L) (l : List (ℝ × Pulse.Tree ι))
    (ht : ∀ r ∈ l, leaves r.2 = 4) (hl : (l.length:ℝ) ≤ (L:ℝ)^p)
    (hb : ∀ r ∈ l, |r.1| ≤ (L:ℝ)^p) : mass (quarticY l) ≤ (L:ℝ)^(2*p+2) := by
  have h : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hh : 8 ≤ (L:ℝ)^2 := by nlinarith
  refine (quartic_mass_le l ht hb).trans ?_
  calc
    _ ≤ (L:ℝ)^2 * (L:ℝ)^p * (L:ℝ)^p := by gcongr
    _ = _ := by rw [← pow_add,← pow_add,show 2+p+p = 2*p+2 by omega]

end FourierSchur.GridSymbol

end
end

-- Grid Seed Quartic
section

/-! # G.3. Fourth-order signed commutator seeds

A mark on the leftmost leaf multiplies each bracket by the common
factor exactly once. At a zero factor the whole word cancels, including
all pulses from unmarked leaves.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridSeed

open Pulse FreeWords DuhamelSeries DuhamelPower DuhamelJet PowerSeries

variable {ι : Type*}

theorem quartic_cons (r : ℝ × Pulse.Tree ι) (l : List (ℝ × Pulse.Tree ι)) :
    quartic (r::l) = compile (paint r.2 true) r.1 1 ++ quartic l := rfl

theorem realize_paint (p : Pulse.Tree ι) (mark : Bool) (c x w : ℝ) :
    realize (compile (paint p mark) c 1) (fun _ => x) w =
      compile p ((if mark then x else 1)*c) w := by
  induction p generalizing c mark with
  | letter i =>
    simp only [compile,paint,realize,List.map_cons,List.map_nil,active,mul_one]
    rw [mul_comm c]
  | fork p q ih jh =>
    simp only [paint,compile,realize_append,realize_reverse,ih,jh, Bool.false_eq_true,
      if_false,one_mul]

theorem quartic_realize (l : List (ℝ × Pulse.Tree ι)) (g : ℝ → ℝ) (t θ x w : ℝ) :
    realize (quartic l) (fun _ => x*g t*1) w = bracketSeed g l t θ x w := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [quartic_cons,realize_append,ih,realize_paint,mul_one]
    rfl

theorem unit_zero (i : ι) : unit i 0 = 1 := by
  apply Units.ext
  change pulseSeries i 0 = 1
  ext n : 1
  cases n <;> simp [pulseSeries,DuhamelJet.factor]

theorem compile_erase (p : Pulse.Tree ι) (w : ℝ) : run unit (compile p 0 w) = 1 := by
  induction p with
  | letter i => simp [run,compile,unit_zero]
  | fork p q ih _ =>
    rw [run_compile unit unit_neg,ih]
    simp

theorem quartic_erase (l : List (ℝ × Pulse.Tree ι)) :
    series (realize (quartic l) (fun _ => 0) 1).reverse = 1 := by
  rw [← run_series]
  suffices run unit (realize (quartic l) (fun _ => 0) 1) = 1 by rw [this,Units.val_one]
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [quartic_cons,realize_append,run_append,ih,realize_paint,if_pos rfl,zero_mul,
      compile_erase,one_mul]

theorem compile_lead (p : Pulse.Tree ι) (c : ℝ) :
    Lead (↑(run unit (compile p c 1)) : Series ι) (leaves p) ((c:ℂ) • treeValue p) := by
  induction p generalizing c with
  | letter i =>
    simpa only [treeValue,leaves,compile,mul_one,run,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil] using unit_one i c
  | fork p q ih jh =>
    rw [run_compile unit unit_neg,Units.val_mul,Units.val_mul,Units.val_mul,leaves,treeValue]
    have h := Lead.comm (R:=FreeWords.Poly ι) (n:=leaves p) (m:=leaves q) (Pulse.run unit (compile p c 1)) (Pulse.run unit (compile q 1 1)) (ih c) (jh 1)
    simpa only [bracket,Complex.ofReal_one,one_smul,smul_sub,smul_mul_assoc,mul_smul_comm]
      using h

theorem paint_leaves (p : Pulse.Tree ι) (m : Bool) : leaves (paint p m) = leaves p := by
  induction p generalizing m with
  | letter i => rfl
  | fork p q ih jh => rw [paint,leaves,ih,jh,leaves]

theorem paint_value (p : Pulse.Tree ι) (m : Bool) (x : ℝ) :
    subst (fun _ => x) (treeValue (paint p m)) =
      ((if m then x else 1 : ℝ):ℂ) • treeValue p := by
  induction p generalizing m with
  | letter i => rw [paint,treeValue,subst_letter]; rfl
  | fork p q ih jh =>
    simp only [paint,treeValue,bracket,map_sub,map_mul,ih,jh,Bool.false_eq_true,if_false,
      Complex.ofReal_one,one_smul,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem quartic_lead (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4) :
    ∃ P, Lead (series (quartic l).reverse) 4 P ∧
      ∀ x : ℝ, subst (fun _ => x) P = (x:ℂ) • quarticY l := by
  rw [← run_series]
  induction l with
  | nil =>
    refine ⟨0,lead_one 4,fun x => ?_⟩
    simp [quarticY]
  | cons r l ih =>
    obtain ⟨P,hP,hx⟩ := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    have hr := compile_lead (paint r.2 true) r.1
    rw [paint_leaves,hl r (List.mem_cons_self ..)] at hr
    rw [quartic_cons,run_append,Units.val_mul]
    refine ⟨_,hr.mul hP,fun x => ?_⟩
    rw [map_add,map_smul,hx,paint_value,if_pos rfl,smul_comm (r.1:ℂ) (x:ℂ)]
    simp only [quarticY,List.map_cons,List.sum_cons,smul_add]

end FourierSchur.GridSeed

end
end

-- Grid Seed Amplitude
section

/-! # G.3. Polynomial seed amplitude after removing x w^k -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelPower PowerSeries

variable {ι : Type*} {k : ℕ}

def specialize (A : PowerSeries (GridSymbol.Field ι)) (t θ : ℝ) (w : ℂ) : Series ι :=
  PowerSeries.mk fun n => coeff n A t θ w

def profile (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (t θ : ℝ) (i : ι) : ℂ :=
  ((g t * c i t θ : ℝ) : ℂ)

def amplitude (k : ℕ) (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (v : Word (Tag ι)) :
    PowerSeries (GridSymbol.Field ι) :=
  PowerSeries.mk fun n => if n < k then 0 else
    fun t θ w => w^(n-k) • reduced (profile g c t θ) (a+w) (coeff n (series v.reverse))

variable (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (v : Word (Tag ι))
  {P : Poly (Tag ι)}

theorem amplitude_positive (hk : 0 < k) : coeff 0 (amplitude k a g c v) = 0 := by
  rw [amplitude,coeff_mk,if_pos hk]

theorem amplitude_flat (t θ : ℝ) (w : ℂ) (ht : g t = 0) :
    specialize (amplitude k a g c v) t θ w = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [specialize,amplitude,coeff_mk,map_zero]
  split
  · rfl
  · have he : profile g c t θ = fun _ => 0 := by funext i; simp [profile,ht]
    simp only [he,reduced_flat,smul_zero]

theorem erase_high (hk : 0 < k)
    (hv : series (realize v (fun _ => 0) 1).reverse = 1)
    {n : ℕ} (hn : k ≤ n) (x t θ : ℝ) :
    (x:ℂ) • reduced (profile g c t θ) x (coeff n (series v.reverse)) =
      subst (fun i => x*g t*c i t θ) (coeff n (series v.reverse)) := by
  unfold profile
  rw [reduced_spec (fun i => g t*c i t θ) x _,erased_coeff v hv,coeff_one,
    if_neg (by omega : n ≠ 0),sub_zero]
  simp only [mul_assoc]

theorem expansion (hk : 0 < k) (hp : Lead (series v.reverse) k P)
    (hv : series (realize v (fun _ => 0) 1).reverse = 1) (t θ w : ℝ) :
    series (realize v (fun i => (a+w)*g t*c i t θ) w).reverse =
      1 + (((a+w)*w^k : ℝ):ℂ) • specialize (amplitude k a g c v) t θ w := by
  apply PowerSeries.ext
  intro n
  rw [coeff_realize,map_add,coeff_smul,specialize,coeff_mk,amplitude,coeff_mk]
  split
  · rename_i hn
    have hh := hp.early hn
    rw [map_sub,sub_eq_zero] at hh
    rw [hh,coeff_one,coeff_one]
    by_cases h : n = 0 <;> simp [h]
  · rename_i hn
    have hkn : k ≤ n := by omega
    dsimp only
    rw [coeff_one,if_neg (by omega : n ≠ 0),zero_add,Complex.ofReal_mul,Complex.ofReal_pow,
      smul_smul,mul_assoc,← pow_add,Nat.add_sub_of_le hkn,mul_smul,smul_comm]
    rw [← Complex.ofReal_add,erase_high g c v hk hv hkn]

theorem expansion_cut (hk : 0 < k) (hp : Lead (series v.reverse) k P)
    (hv : series (realize v (fun _ => 0) 1).reverse = 1) (L : ℕ) (t θ w : ℝ) :
    (↑(run (pulseUnit L) (realize v (fun i => (a+w)*g t*c i t θ) w)) : Jet ι L) =
      1 + (((a+w)*w^k : ℝ):ℂ) • cut L (specialize (amplitude k a g c v) t θ w) := by
  rw [run_cut,expansion a g c v hk hp hv,map_add,map_one,map_smul]

theorem constant (hk : 0 < k) (hp : Lead (series v.reverse) k P) (ha : 0 < a)
    (hv : series (realize v (fun _ => 0) 1).reverse = 1) (t θ : ℝ) (y : Poly ι)
    (hy : subst (fun i => a*g t*c i t θ) P = (a:ℂ) • y) :
    specialize (amplitude k a g c v) t θ 0 = C y * X^k := by
  apply PowerSeries.ext
  intro n
  rw [specialize,coeff_mk,amplitude,coeff_mk,coeff_C_mul_X_pow]
  by_cases hn : n = k
  · subst n
    rw [if_neg (lt_irrefl k),if_pos rfl,Nat.sub_self,pow_zero,one_smul,add_zero]
    apply smul_right_injective (Poly ι) (show (a:ℂ) ≠ 0 by exact_mod_cast ha.ne')
    dsimp only
    rw [erase_high g c v hk hv le_rfl, hp.term hk, hy]
  · rw [if_neg hn]
    split
    · rfl
    · dsimp only
      rw [zero_pow (by omega : n-k ≠ 0),zero_smul]

end FourierSchur.GridSeed

end
end

-- Count Scalar
section

/-! Scalar specialization of the three modular shears. The second
coordinate is in the vacuum and the first has occupation u. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountScalar

open FiniteShears ShearCells ShearTranslation Shears ShearGatesNumbers CountCells
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate

abbrev I := Fin 1 × Fin 1
abbrev Level := Signals (Fin 1) → ℕ

def point (u : ℕ) : Level := Sum.elim (fun _ => u) (fun _ => 0)
def op (z : ℂ) : Mat 1 := z • (1 : Mat 1)
def support (u : ℕ) : Finset Level := {point u}

theorem op_apply (z : ℂ) (i j : Fin 1) : op z i j = z := by
  rw [Subsingleton.elim j i]
  simp [op]

theorem unitary {z : ℂ} (hz : ‖z‖ = 1) : op z ∈ unitaryGroup (Fin 1) ℂ := by
  have h : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,hz]
    norm_num
  change (op z)ᴴ * op z = 1 ∧ op z * (op z)ᴴ = 1
  constructor <;> ext i j <;> rw [Subsingleton.elim j i] <;>
    simp [Matrix.mul_apply,op_apply,h,mul_comm z]

theorem input_eq (u : ℕ) :
    input (support u) (fun _ => 1) =
      (fun p => array (fun _ => u) p.1 * array (fun _ => 0) p.2) := by
  funext p
  simp only [input,support,ShearGradient.wave,Finset.sum_singleton,one_mul,array,
    Fintype.prod_sum_type]
  rfl

theorem rotate {z : ℂ} (hz : ‖z‖ = 1) (u : ℕ) :
    ideal (op z) (support u) (fun _ => 1) =
      fun p => z^u * input (support u) (fun _ => 1) p := by
  funext p
  change input (support u) (fun _ => 1) (rows (op z)ᵀ p.1, -(rows ((op z).map star) p.2)) = _
  rw [input_eq]
  have ha : rows (op z)ᵀ p.1 (0,0) = z * p.1 (0,0) := by
    change ((op z)ᵀ *ᵥ (fun j => p.1 (0,j))) 0 = _
    simp [mulVec,dotProduct,op_apply]
  have hb : (-(rows ((op z).map star) p.2)) (0,0) = (-conj z) * p.2 (0,0) := by
    change -(((op z).map star *ᵥ (fun j => p.2 (0,j))) 0) = _
    simp [mulVec,dotProduct,op_apply]
  have hz' : ‖-conj z‖ = 1 := by simp [hz]
  simp only [array,Fintype.prod_prod_type, Fin.prod_univ_one]
  change occupation u (rows (op z)ᵀ p.1 (0,0)) *
    occupation 0 ((-(rows ((op z).map star) p.2)) (0,0)) = _
  rw [ha,hb,occupation_rotate u hz,occupation_rotate 0 hz',pow_zero,one_mul,mul_assoc]

variable {N : ℕ} [NeZero N]

def pair (u : ℕ) (k : Code N I × Code N I) :=
  one u (k.1 (0,0)) * one 0 (k.2 (0,0))

theorem pair_eq (u : ℕ) (k : Code N I × Code N I) :
    amplitude k (input (support u) (fun _ => 1)) = pair u k := by
  rw [input_eq, tensor_amplitude]
  simp only [many,Fintype.prod_prod_type, Fin.prod_univ_one]
  rfl

theorem target_eq {z : ℂ} (hz : ‖z‖ = 1) (u : ℕ) (k : Code N I × Code N I) :
    amplitude k (ideal (op z) (support u) (fun _ => 1)) = z^u * pair u k := by
  rw [rotate hz,← pair_eq,amplitude,amplitude,CellPermutation.sample,CellPermutation.sample,
    integral_const_mul,mul_left_comm]

theorem estimate (hn : 4 ≤ N) (he : Even N) {z : ℂ} (hz : ‖z‖ = 1)
    {A : Mat 1} (ha : ‖A - op z‖ ≤ Grid.spacing N ^ 2) (u l : ℕ) (hu : u ≤ l) :
    ∑ k : Code N I × Code N I,
      ‖pair u ((finitePermutation N A).symm k) - z^u * pair u k‖ ^ 2 ≤
        squaredBound 1 l (Grid.spacing N) := by
  have hx : ∑ _ ∈ support u, ‖(1:ℂ)‖^2 = 1 := by simp [support]
  have hl : ∀ k ∈ support u, ∑ i, k i ≤ l := by
    intro k hk
    have : k = point u := Finset.mem_singleton.mp hk
    subst k
    simpa [Signals,Fintype.sum_sum_type,point,Fintype.sum_unique] using hu
  simpa only [Fintype.card_fin,pair_eq,target_eq hz] using
    (supplied hn he (unitary hz) ha (support u) (fun _ => 1) hx l hl)

end FourierSchur.CountScalar

end
end

-- Shear Gates Cost
section

/-! # Boolean cost of a controlled shear

The integer matrix product, the doubled cell centers, and the rounding
offset are computed in a shared word width. The output slice is wiring.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ShearGatesCost

open BitCircuit IntegerGates ModularProduct ShearGatesWords ShearGatesDigits ShearGatesNumbers
variable {n q w p b s : ℕ}

theorem unit_mono (n s : ℕ) (h : q ≤ w) :
    unitCost n q 0 ≤ unitCost n w s := by
  unfold unitCost wordCost
  gcongr
  omega

theorem select_cost (h : b+1+q ≤ w) :
    HasCost (select (w:=w) q b) (2 + wordCost w) := by
  have ha := (arithmetic_gates w).add.comp ((HasCost.id (BitVec w)).pair
    (HasCost.const _ (BitVec.ofInt w (2^b))))
  exact ha.extract h

theorem slice_part {A : Type} [Encoding A] (h : b+1+q ≤ w)
    {f : A → Words n w} (hf : HasCost f 0) :
    HasCost (fun x i j => select q b (f x i j)) (unitCost n w s) := by
  have ht (i j : Fin n) : HasCost (fun x => select q b (f x i j)) (2 + wordCost w) := by
    exact ((select_cost h).comp ((hf.get i).get j)).mono (by omega)
  exact (MatrixCircuit.table _ ht).mono (by
    rw [Nat.add_comm 2]
    exact (cost_ge _ _ _).1)

theorem slice_cost (h : b+1+q ≤ w) :
    HasCost (slice (n:=n) (w:=w) q b) (2 * unitCost n w s) := by
  rw [two_mul]
  exact (slice_part h (HasCost.fst _ _)).pair (slice_part h (HasCost.snd _ _))

theorem transpose_cost (n w : ℕ) :
    HasCost (fun X : Words n w => fun i j => X j i) 0 := by
  let f := fun X : Words n w => fun i j => X j i
  have h (i j : Fin n) : HasCost (fun X => f X i j) 0 := ((HasCost.id _).get j).get i
  simpa only [Nat.mul_zero] using MatrixCircuit.table f h

theorem turned_cost (hp : 1 ≤ p) (t : Bool) :
    HasCost (fun X : Block n p => pack w (turned t (read X))) (unitCost n w s) := by
  have h := widen_cost (n:=n) (w:=w) hp
  have hr := (HasCost.fst (Words n w) (Words n w)).comp h
  have hi := (HasCost.snd (Words n w) (Words n w)).comp h
  cases t
  · have he (X : Block n p) :
        pack w (turned false (read X)) = (-(widen w X).1, (widen w X).2) := by
      apply Prod.ext
      · funext i j
        exact BitVec.ofInt_neg
      · rfl
    simp_rw [he]
    exact ((neg_cost (s:=s) hr).pair hi).mono (by omega)
  · exact (((transpose_cost n w).comp hr).pair
      ((transpose_cost n w).comp hi)).mono (Nat.zero_le _)

theorem odd_cost (hq : 1 ≤ q) :
    HasCost (fun X : Block n q => pack w (oddTable X)) (5 * unitCost n w s) := by
  have h := widen_cost (n:=n) (w:=w) hq
  have h₁ := plus_cost (s:=s) h h
  have h₂ := plus_cost (s:=s) h₁ (HasCost.const _ (pack w (offset n)))
  simp only [oddTable, pack_add]
  exact h₂.mono (by have := (cost_ge n w s).2.2; omega)

theorem shift_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (product (n:=n) (p:=w)) s) (t : Bool) :
    HasCost (fun z : Block n p × Block n q => shiftWords w b t z.1 z.2)
      (15 * unitCost n w s) := by
  have h₁ := (turned_cost (n:=n) (w:=w) (s:=s) hp t).comp (HasCost.fst _ (Block n q))
  have h₂ := (odd_cost (n:=n) (w:=w) (s:=s) hq).comp (HasCost.snd (Block n p) _)
  have h₃ := multiply_cost hm h₁ h₂
  exact ((slice_cost (s:=s) hw).comp h₃).mono (by omega)

abbrev Reg (n p q : ℕ) := Block n p × Block n q × Block n q

def pull (w b : ℕ) (t : Bool) (r : Reg n p q) : Reg n p q :=
  (r.1, r.2.2, r.2.1 + shiftWords w b t r.1 r.2.2)

def push (w b : ℕ) (t : Bool) (r : Reg n p q) : Reg n p q :=
  (r.1, r.2.2 - shiftWords w b t r.1 r.2.1, r.2.1)

theorem pull_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (product (n:=n) (p:=w)) s) (t : Bool) :
    HasCost (pull (n:=n) (q:=q) (p:=p) w b t) (19 * unitCost n w s) := by
  have hc := HasCost.fst (Block n p) (Block n q × Block n q)
  have hz := HasCost.snd (Block n p) (Block n q × Block n q)
  have h₁ := (HasCost.fst (Block n q) (Block n q)).comp hz
  have h₂ := (HasCost.snd (Block n q) (Block n q)).comp hz
  have hs := (shift_cost hp hq hw hm t).comp (hc.pair h₂)
  have ha := plus_cost (s:=0) h₁ hs
  have he := hc.pair (h₂.pair ha)
  exact he.mono (by have := unit_mono n s (show q ≤ w by omega); omega)

theorem push_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (product (n:=n) (p:=w)) s) (t : Bool) :
    HasCost (push (n:=n) (q:=q) (p:=p) w b t) (19 * unitCost n w s) := by
  have hc := HasCost.fst (Block n p) (Block n q × Block n q)
  have hz := HasCost.snd (Block n p) (Block n q × Block n q)
  have h₁ := (HasCost.fst (Block n q) (Block n q)).comp hz
  have h₂ := (HasCost.snd (Block n q) (Block n q)).comp hz
  have hs := (shift_cost hp hq hw hm t).comp (hc.pair h₁)
  have ha := plus_cost (s:=0) h₂ (negative_cost (s:=0) hs)
  have he := hc.pair (ha.pair h₁)
  unfold push
  simp only [sub_eq_add_neg]
  exact he.mono (by have := unit_mono n s (show q ≤ w by omega); omega)

def turn (w b : ℕ) (t : Bool) : Equiv.Perm (Reg n p q) where
  toFun := push w b t
  invFun := pull w b t
  left_inv r := by simp [push, pull]
  right_inv r := by simp [push, pull]

def execute (w b : ℕ) : Equiv.Perm (Reg n p q) :=
  ((turn w b false).trans (turn w b true)).trans (turn w b false)

theorem execute_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (product (n:=n) (p:=w)) s) :
    HasCost (execute (n:=n) (q:=q) (p:=p) w b) (57 * unitCost n w s) ∧
    HasCost (execute (n:=n) (q:=q) (p:=p) w b).symm (57 * unitCost n w s) := by
  constructor
  · have h := push_cost hp hq hw hm
    exact ((h false).comp ((h true).comp (h false))).mono (by omega)
  · have h := pull_cost hp hq hw hm
    exact ((h false).comp ((h true).comp (h false))).mono (by omega)

end FourierSchur.ShearGatesCost

end
end

-- Shear Gates Horner
section

/-! # Exact Horner evaluation of the rounded polynomial

The low words of each integer matrix operation suffice. All coefficients
are fixed at circuit design time. No division gate is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ShearGatesHorner

open BitCircuit ShearGatesDigits ShearGatesWords ShearGatesNumbers ShearGatesTaylor
open ModularProduct (Words product)

variable {n p w s : ℕ}

def constant (n : ℕ) (z : ℤ) : ZPair n := (z • (1 : Rank.ZMat n),0)

def timesI (X : ZPair n) : ZPair n := (-X.2,X.1)

def bitsNeeded (κ d m : ℕ) := fraction κ + d*m

def horner (κ d : ℕ) (X : ZPair n) : ℕ → ℕ → ZPair n
  | 0, _ => 0
  | m+1, j => constant n (coeff κ j * 2^(d*(m+1))) +
      zmul (timesI X) (horner κ d X m (j+1))

def precision (κ d : ℕ) := bitsNeeded κ d (depth κ)

def prepare (κ d w : ℕ) (x : Block n p) : Block n w :=
  pack w (horner κ d (read x) (depth κ) 0)

def control (κ d w : ℕ) (x : Block n p) : Mat n := decode (precision κ d) (prepare κ d w x)

theorem gauss_constant (z : ℤ) : gauss (constant n z) = (z:ℂ) • (1 : Mat n) := by
  ext i j
  by_cases h : i = j <;> simp [gauss, constant, complexInteger, Matrix.intCast_apply, h]

theorem gauss_timesI (d : ℕ) (X : ZPair n) :
    gauss (timesI X) = (2:ℂ)^d • (Complex.I • scaled d X) := by
  rw [scaled, smul_comm Complex.I ((2:ℂ)^d)⁻¹, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (two_ne_zero : (2:ℂ) ≠ 0)), one_smul]
  ext i j
  simp only [gauss, timesI, complexInteger, Matrix.of_apply, Matrix.neg_apply, Int.cast_neg,
    Matrix.smul_apply, smul_eq_mul]
  linear_combination -(X.2 i j:ℂ) * Complex.I_mul_I

theorem scalar (κ d m j : ℕ) :
    (↑(coeff κ j * 2^(d*(m+1))) : ℂ) =
      (2:ℂ)^bitsNeeded κ d (m+1) * factor κ j := by
  rw [factor, bitsNeeded, pow_add]
  push_cast
  field_simp

theorem horner_value (κ d : ℕ) (X : ZPair n) (m j : ℕ) :
    gauss (horner κ d X m j) =
      (2:ℂ)^bitsNeeded κ d m • series κ j m (Complex.I • scaled d X) := by
  induction m generalizing j with
  | zero =>
    ext i k
    simp [horner, series, gauss, complexInteger]
  | succ m ih =>
    rw [horner, gauss_add, gauss_constant, gauss_mul, ih, gauss_timesI d, step, smul_add,
      scalar, smul_mul_assoc, mul_smul_comm, smul_smul ((2:ℂ)^d) ((2:ℂ)^bitsNeeded κ d m),
      smul_smul ((2:ℂ)^bitsNeeded κ d (m+1)) (factor κ j)]
    rw [show (2:ℂ)^d * 2^bitsNeeded κ d m = 2^bitsNeeded κ d (m+1) by
      rw [← pow_add]; congr 1; unfold bitsNeeded; ring]

theorem scaled_horner (κ d : ℕ) (X : ZPair n) :
    scaled (precision κ d) (horner κ d X (depth κ) 0) =
      series κ 0 (depth κ) (Complex.I • scaled d X) := by
  rw [scaled, horner_value, precision, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (two_ne_zero : (2:ℂ) ≠ 0)), one_smul]

theorem timesI_cost (hp : 1 ≤ p) :
    HasCost (fun x : Block n p => pack w (timesI (read x))) (unitCost n w s) := by
  have h := widen_cost (n:=n) (w:=w) hp
  have hr := (HasCost.fst (Words n w) (Words n w)).comp h
  have hi := (HasCost.snd (Words n w) (Words n w)).comp h
  have he (x : Block n p) : pack w (timesI (read x)) = (-(widen w x).2,(widen w x).1) := by
    apply Prod.ext
    · funext i j
      exact BitVec.ofInt_neg
    · rfl
  simp_rw [he]
  exact ((neg_cost (s:=s) hi).pair hr).mono (by omega)

theorem horner_cost (hp : 1 ≤ p) (hm : HasCost (product (n:=n) (p:=w)) s)
    (κ d m j : ℕ) :
    HasCost (fun x : Block n p => pack w (horner κ d (read x) m j))
      ((1+11*m)*unitCost n w s) := by
  induction m generalizing j with
  | zero =>
    simp only [horner, mul_zero, add_zero, one_mul]
    exact (HasCost.const _ _).mono (cost_ge _ _ _).2.2
  | succ m ih =>
    have hx := multiply_cost hm (timesI_cost (s:=s) hp) (ih (j+1))
    have hc := HasCost.const (Block n p) (pack w (constant n (coeff κ j * 2^(d*(m+1)))))
    have ha := plus_cost (s:=s) hc hx
    simp only [horner, pack_add, ← bmul_pack]
    exact ha.mono (by nlinarith [(cost_ge n w s).2.2])

theorem prepare_cost (hp : 1 ≤ p) (hm : HasCost (product (n:=n) (p:=w)) s)
    (κ d : ℕ) : HasCost (prepare (n:=n) (p:=p) κ d w)
      ((1+11*depth κ)*unitCost n w s) := by
  exact horner_cost hp hm κ d (depth κ) 0

end FourierSchur.ShearGatesHorner

end
end

-- Design Angle
section

/-! # Lemma 7.3. The angle estimate on actual overlapping qubit intervals -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DesignInterval
open DesignGram (e norm_e row_sum)
open scoped Classical

theorem overlap {n t ℓ : ℕ} (h : 128*t^2 ≤ 2^ℓ) : DesignGap.Overlap (U t n) n ℓ := by
  intro i a j b hi ha hj hb hl u v hu hv hz
  have hD := h.trans (Nat.pow_le_pow_right (show 0 < 2 by decide) hl)
  have ht := le_trans (show t ≤ 128*t^2 by nlinarith) hD
  obtain ⟨E,hx,hy,hp⟩ := DesignTriple.triple hi ha hj hb ht
  have hd (q : ℕ) : 1 ≤ 2^q := Nat.one_le_pow _ _ (by decide)
  refine DesignOverlap.outside (e (2^(a-i)) t) (e (2^(j-a)) t) (e (2^(b-j)) t) E u v
    (norm_e (hd _)) (norm_e (hd _)) (norm_e (hd _))
    ?_ (hx u hu) (hy v hv) ?_
  · intro π
    convert row_sum (hd _) hD π using 1
    congr 3
    exact Subsingleton.elim _ _
  intro π r
  apply hz
  convert hp π r using 1
  apply PiLp.ext
  intro w
  by_cases h : (E w).2 = r <;>
    simp [isolate,DesignOverlap.tensor_apply,h]

end FourierSchur.DesignInterval

end
end

-- Twist Binary
section

/-!
# Lemma F.2. Binary twist identity on arbitrary mixed words

The truncated transport has two factorizations. A common choice of cutoffs
makes each of the four edge errors vanish. After cancellation of the endpoint
frames the remaining norm is constant, so the two products coincide.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistBinary

open Set Filter Topology
open FourierSchur.TwistData FourierSchur.TwistCommute
open FourierSchur.TwistRectangle FourierSchur.TwistScale

theorem binary (A : Type*) [CStarAlgebra A] : Binary A := by
  intro X Y Z F G U V W T hr hf hg hx hy hw ht
  cases subsingleton_or_nontrivial A with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have he (t : ℝ) (ht : 4 ≤ t) : ∃ P, Chart X Y Z (a t) (r t) (b t) P := by
      obtain ⟨hb,ha,har,_⟩ := bounds ht
      exact chart hr hb ha har
    choose! P hp using he
    have hP : ∀ᶠ t in atTop, Chart X Y Z (a t) (r t) (b t) (P t) :=
      (eventually_ge_atTop (4:ℝ)).mono hp
    have hlo := TwistEdges.longitudinal (U:=fun t => lower (P t) (b t))
      (balanced_left hr) ht (hP.mono fun _ hpt => hpt.bot)
    have hhi := TwistEdges.longitudinal (U:=fun t => upper (P t) (b t))
      (balanced_right hr) hw (hP.mono fun _ hpt => hpt.top)
    have hsmall := TwistEdges.small (U:=fun t => P t (a t)) hf (by
      filter_upwards [hP,eventually_ge_atTop (4:ℝ)] with t hpt htt
      exact hpt.cross _ (left_mem_Icc.mpr (bounds htt).2.2.1))
    have hlarge := TwistFar.far (U:=fun t => P t (r t)) hx hy hg (by
      filter_upwards [hP,eventually_ge_atTop (4:ℝ)] with t hpt htt
      exact hpt.cross _ (right_mem_Icc.mpr (bounds htt).2.2.1))
    have hpath :
        (fun t => cut X Y (P t (r t)) (r t) (b t) *
          side X (lower (P t) (b t)) (a t) (r t) (b t)) =ᶠ[atTop]
        (fun t => side Y (upper (P t) (b t)) (a t) (r t) (b t) *
          cut X Y (P t (a t)) (a t) (b t)) := by
      filter_upwards [hP,eventually_ge_atTop (4:ℝ)] with t hpt htt
      exact (paths hpt (bounds htt).2.2.1).symm
    have hmatch := (hhi.mul hsmall).symm.trans ((hlarge.mul hlo).congr hpath .rfl)
    have hδ := tendsto_zero_iff_norm_tendsto_zero.mp hmatch.small
    have hconst : Tendsto (fun _ : ℝ => ‖V * W * F - G * U * T‖) atTop (𝓝 0) :=
      hδ.congr (fun t => TwistCancel.distance X Y Z F G U V W T hr hf hg hx hy (a t) (r t))
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst))

open FourierSchur.HilbertConnection FourierSchur.MixedConnection FourierSchur.TwistSites

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B D : Finset S} {I J : Finset α} {h : ℝ}
  {F G H U V W T : Op (Space S α)}

/-- The regularized connections on the three blocks of mixed tensor sites. -/
theorem lemma_F_2
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hf : reassociate d A B D I h F)
    (hg : reassociate d A B D (left I J) h G) (hh : reassociate d A B D (right I J) h H)
    (hu : C d A B I J h U) (hv : C d B D I J h V)
    (hw : C d A (B ∪ D) I J h W) (ht : C d (A ∪ B) D I J h T) :
    V * W * F = (G * H) * U * T := by
  exact TwistSites.lemma_F_2 (binary _) hab had hbd hf hg hh hu hv hw ht

/-- All seven connections exist and obey the identity for every real parameter. -/
theorem lemma_F_2_exists [Nonempty α]
    (d : S → Bool) (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (I J : Finset α) (h : ℝ) :
    ∃ F G H U V W T : Op (Space S α),
      reassociate d A B D I h F ∧
      reassociate d A B D (left I J) h G ∧ reassociate d A B D (right I J) h H ∧
      C d A B I J h U ∧ C d B D I J h V ∧
      C d A (B ∪ D) I J h W ∧ C d (A ∪ B) D I J h T ∧
      V * W * F = (G * H) * U * T := by
  exact TwistSites.lemma_F_2_exists (binary _) d hab had hbd I J h

end FourierSchur.TwistBinary

end
end

-- Twist Fixed
section

/-! # Equation (F.5). Flatness at fixed outer endpoints
The transverse transports are defined by their separate regularized limits.
With a and r fixed, the two long-side errors vanish as the transverse cutoff
decreases to zero. This proves the intermediate identity independently of
the simultaneous choice of cutoffs used for the binary identity.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFixed

open Set Filter Topology FourierSchur.TwistData FourierSchur.TwistSignal
open FourierSchur.TwistFlow FourierSchur.TwistNear FourierSchur.TwistRectangle
open FourierSchur.TwistCommute

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A}
  {a r : ℝ} {E F : A} {U V : ℝ → A}

theorem Transverse.cut_limit (h : Transverse X Y a E) (ha : 0 < a)
    {W : ℝ → ℝ → A}
    (hw : ∀ᶠ b in 𝓝[>] (0:ℝ), Flow (Icc b (a-b)) (across X Y a) (W b)) :
    Tendsto (fun b => cut X Y (W b) a b) (𝓝[>] 0) (𝓝 E) := by
  obtain ⟨_,U,hU,hu⟩ := h
  apply hu.congr'
  filter_upwards [hw,Ioo_mem_nhdsGT (show (0:ℝ) < a/2 by positivity)] with b hb hbe
  exact (cut_eq hb hU hbe.1 (by linarith [hbe.2])).symm

theorem Transverse.unique (h : Transverse X Y a E) (g : Transverse X Y a F) (ha : 0 < a) :
    E = F := by
  obtain ⟨_,V,hV,hv⟩ := g
  refine tendsto_nhds_unique (h.cut_limit ha (W:=fun _ => V) ?_) hv
  filter_upwards [self_mem_nhdsWithin] with b hb
  apply hV.restrict
  exact fun t ht => ⟨lt_of_lt_of_le (show 0 < b from hb) ht.1,
    ht.2.trans_lt (sub_lt_self _ (show 0 < b from hb))⟩

variable [Nontrivial A]

/-- (F.5), valid for any fundamental solutions of the two longitudinal ODEs. -/
theorem equation_F_5 (hr : Relations X Y Z) (ha : 0 < a) (har : a ≤ r)
    (hu : Flow (Ioi 0) (combine X Z).coeff U)
    (hv : Flow (Ioi 0) (combine Y Z).coeff V)
    (he : Transverse X Y a E) (hf : Transverse X Y r F) :
    seg U a r * E = F * seg V a r := by
  have hc (b : ℝ) : ∃ W, 0 < b → 2*b < a → Chart X Y Z a r b W := by
    by_cases h : 0 < b ∧ 2*b < a
    · obtain ⟨W,hW⟩ := chart hr h.1 h.2 har
      exact ⟨W,fun _ _ => hW⟩
    · exact ⟨fun _ _ => 1,fun hb hb' => (h ⟨hb,hb'⟩).elim⟩
  choose W hw using hc
  have hc' : ∀ᶠ b in 𝓝[>] (0:ℝ), Chart X Y Z a r b (W b) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < a/2 by positivity)] with b hb
    exact hw b hb.1 (by linarith [hb.2])
  have ht := side_limit (balanced_right hr) ha har (W := fun b => upper (W b) b)
    (hc'.mono fun _ h => h.top) hu
  have hb := side_limit (balanced_left hr) ha har (W := fun b => lower (W b) b)
    (hc'.mono fun _ h => h.bot) hv
  have hl := he.cut_limit ha (W := fun b => W b a)
    (hc'.mono fun _ h => h.cross _ (left_mem_Icc.mpr har))
  have hn := hf.cut_limit (ha.trans_le har) (W := fun b => W b r)
    (hc'.mono fun _ h => h.cross _ (right_mem_Icc.mpr har))
  exact tendsto_nhds_unique ((ht.mul hl).congr' (hc'.mono fun _ h => paths h har)) (hn.mul hb)

/-- A single family E(x) for all x > 0 together with both longitudinal flows. -/
theorem equation_F_5_exists (hr : Relations X Y Z) :
    ∃ E U V : ℝ → A,
      (∀ x > (0:ℝ), Transverse X Y x (E x)) ∧
      U 1 = 1 ∧ Flow (Ioi 0) (combine X Z).coeff U ∧
      V 1 = 1 ∧ Flow (Ioi 0) (combine Y Z).coeff V ∧
      ∀ a r : ℝ, 0 < a → a ≤ r → seg U a r * E a = E r * seg V a r := by
  obtain ⟨U,hu,hU⟩ := long_exists (combine X Z)
  obtain ⟨V,hv,hV⟩ := long_exists (combine Y Z)
  have hx (x : ℝ) : ∃ F, 0 < x → Transverse X Y x F := by
    by_cases h : 0 < x
    · obtain ⟨F,hF⟩ := transverse_exists X Y h
      exact ⟨F,fun _ => hF⟩
    · exact ⟨1,fun h' => (h h').elim⟩
  choose E hE using hx
  exact ⟨E,U,V,hE,hu,hU,hv,hV,fun a r ha har =>
    equation_F_5 hr ha har hU hV (hE a ha) (hE r (ha.trans_le har))⟩

end FourierSchur.TwistFixed

end
end

-- Holomorphic Infinity
section

/-! # Lemma F.4. Holomorphic outgoing frame for the irregular endpoint -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicInfinity

open Set Filter Topology
open FourierSchur.ModeDecomposition
open FourierSchur.Transport (Ω)
open FourierSchur.HolomorphicResolvent FourierSchur.HolomorphicGauge
open FourierSchur.HolomorphicModes FourierSchur.HolomorphicSeries
open FourierSchur.HolomorphicBudget FourierSchur.HolomorphicStep
open FourierSchur.HolomorphicSpin (spin)

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι] {E : ι → A} {n : ι → ℤ}
variable {K : ℝ} {N B H : A}

def field (N H : A) (s : ℝ) (z : ℂ) : A := -spin N s (Z H z)

structure Partial (K : ℝ) (E : ι → A) (n : ι → ℤ) (B H : A) (p : ℕ)
    (S : ℂ → A) (R : ℝ → ℂ → A) : Prop where
  sd : DifferentiableOn ℂ S (Ω K)
  sb : ∀ z ∈ Ω K, ‖S z‖ ≤ majorant K p
  off : ∀ z ∈ Ω K, P E n (S z) = 0
  diff : ∀ s > 0, DifferentiableOn ℂ (R s) (Ω K)
  start : ∀ z ∈ Ω K, ‖R 1 z‖ ≤ majorant K p
  residual : ∀ s > 0, ∀ z ∈ Ω K,
    HasDerivAt (fun t => R t z) (-(weight p s • spin (number E n) s (S z)) -
      Z B z * R s z - R s z * field (number E n) H s z) s
  vanish : ∀ z ∈ Ω K, Tendsto (fun s => R s z) atTop (𝓝 1)

theorem spin_source (hB : number E n * B = B * number E n) (H : A) (s j : ℝ) (z : ℂ) (W : A) :
    spin (number E n) s (source B H j z W) =
      j • spin (number E n) s W - Z B z * spin (number E n) s W +
      spin (number E n) s W * spin (number E n) s (Z H z) := by
  rw [source,HolomorphicSpin.add,HolomorphicSpin.sub,HolomorphicSpin.smul,
    HolomorphicSpin.mul,HolomorphicSpin.mul,HolomorphicSpin.fixed (comm_Z hB z)]

theorem cancellation (a b c j : ℝ) (S T R X Y : A) (hc : b*c = a) :
    (-(a • S) - X*R - R*(-Y)) + (b • (c • S) + (b * -j) • T) =
    -(b • (j • T - X*T + T*Y)) - X*(R+b • T) - (R+b • T)*(-Y) := by
  rw [smul_smul,hc]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,mul_neg]
  module

theorem weighted_spin_limit (hN : IsSelfAdjoint N) (p : ℕ) (W : A) :
    Tendsto (fun s => weight (p+1) s • spin N s W) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (weight_limit p).mul (tendsto_const_nhds (x:=‖W‖))
  rw [zero_mul] at h
  apply h.congr
  intro s
  rw [norm_smul,Real.norm_of_nonneg (weight_pos _ _).le,HolomorphicSpin.norm hN]

theorem start_bound (hK : 2 ≤ K) (hN : IsSelfAdjoint N) {p : ℕ} {R W : A}
    (hs : ‖R‖ ≤ majorant K p) (hw : ‖W‖ ≤ cap K p 16) :
    ‖R + weight (p+1) 1 • spin N 1 W‖ ≤ majorant K (p+1) := by
  have he : ‖weight (p+1) 1 • spin N 1 W‖ ≤ cap K p 16 := by
    rw [norm_smul,Real.norm_of_nonneg (weight_pos _ _).le,HolomorphicSpin.norm hN]
    exact (mul_le_of_le_one_left (norm_nonneg W) (weight_le _ one_pos.le)).trans hw
  exact (cap_add hK le_rfl (by norm_num : (0:ℝ) ≤ 16) (base hs) he).trans
    (finish hK (by norm_num))

variable [Nontrivial A]

theorem init (hK : 2 ≤ K) (hE : Resolution E) (hp : P E n H = B)
    (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K) :
    Partial K E n B H 0 (fun z => Z H z - Z B z) (fun _ _ => 1) := by
  have hc := P_comm hE n H
  rw [hp] at hc
  refine ⟨((Zdiff H).sub (Zdiff B)).differentiableOn,fun z hz => ?_,fun z hz => ?_,
    fun _ _ => differentiableOn_const _,fun z hz => ?_,fun s hs z hz => ?_,
    fun _ _ => tendsto_const_nhds⟩
  · exact (norm_sub_le _ _).trans (by
      linarith [Zbound hK hb hz,Zbound hK hh hz,majorant_zero hK])
  · rw [map_sub,P_Z,hp,P_fixed hE (comm_Z hc z),sub_self]
  · rw [norm_one]
    linarith [majorant_zero hK]
  · refine (hasDerivAt_const s (1:A)).congr_deriv ?_
    rw [weight_zero,one_smul,HolomorphicSpin.sub,HolomorphicSpin.fixed (comm_Z hc z),
      one_mul,mul_one,field]
    abel

variable [FiniteDimensional ℂ A]

theorem construct (hK : 2 ≤ K) (hE : Resolution E) (hc : (Fintype.card ι:ℝ) ≤ Real.exp K)
    (hB : IsSelfAdjoint B) (hp : P E n H = B) (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K)
    (p : ℕ) (hi : p ≤ order K) : ∃ S R, Partial K E n B H p S R := by
  have hN : IsSelfAdjoint (number E n) := number_self hE n
  have hcomm := P_comm hE n H
  rw [hp] at hcomm
  induction p with
  | zero => exact ⟨_,_,init hK hE hp hb hh⟩
  | succ p ih =>
    obtain ⟨S,R,ih⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨W,hd,hw⟩ := successor hK hE hc hB hp hb hh hi ih.sd ih.sb ih.off
    refine ⟨fun z => source B H (p+1:ℕ) z (W z),
      fun s z => R s z + weight (p+1) s • spin (number E n) s (W z),
      source_diff hd B H _,fun z hz => (hw z hz).2.2.2,fun z hz => (hw z hz).2.1,
      fun s hs => (ih.diff s hs).add ((HolomorphicSpin.diff hd _ s).const_smul _),
      fun z hz => start_bound hK hN (ih.start z hz) (hw z hz).2.2.1,?_,?_⟩
    · intro s hs z hz
      refine ((ih.residual s hs z hz).add ((weight_deriv (p+1) s).fun_smul
        (HolomorphicSpin.derivative (number E n) (W z) s))).congr_deriv ?_
      have ht : weight (p+1) s * Real.exp s = weight p s := by
        rw [weight_succ,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
      rw [(hw z hz).1,spin_source hcomm]
      exact cancellation _ _ _ _ _ _ _ _ _ ht
    · intro z hz
      simpa only [add_zero] using (ih.vanish z hz).add (weighted_spin_limit hN p (W z))

theorem expansion (hK : 2 ≤ K) (hE : Resolution E) (hc : (Fintype.card ι:ℝ) ≤ Real.exp K)
    (hB : IsSelfAdjoint B) (hp : P E n H = B) (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K) :
    ∃ R, Expansion K (budget K) B (field (number E n) H) R := by
  obtain ⟨S,R,ih⟩ := construct hK hE hc hB hp hb hh (order K) le_rfl
  refine ⟨R,ih.diff,fun z hz => (ih.start z hz).trans ?_,?_,ih.vanish⟩
  · linarith [majorant_final hK,majorant_pos K (order K)]
  intro s hs z hz
  refine ⟨_,ih.residual s hs z hz,?_⟩
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (weight_pos _ _).le,
    HolomorphicSpin.norm (show IsSelfAdjoint (number E n) from number_self hE n)]
  apply le_trans _ (weight_final hK hs.le)
  exact mul_le_mul_of_nonneg_left (by linarith [ih.sb z hz,majorant_pos K (order K)])
    (weight_pos _ _).le

end FourierSchur.HolomorphicInfinity

end
end

-- Twist Tree Scalar
section

/-! # Appendix F. Uniqueness and the degenerate alphabet and site cases -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Set Filter Topology Connection ConnectionCommute
open HilbertConnection MixedConnection SiteConnection TwistSites

theorem split_unique {R : Type*} [CStarAlgebra R] {B P Q W V : R}
    (hW : Split B P Q W) (hV : Split B P Q V) : W = V := by
  obtain ⟨hb,hp,_,U,hu,hU,ht⟩ := hW
  obtain ⟨_,_,_,Z,hz,hZ,hs⟩ := hV
  have he (t : ℝ) (ht : 0 < t) : U t = Z t :=
    propagator_unique isOpen_Ioi isPreconnected_Ioi
      (fun s _ => twist_skew B P Q hb hp s) hU hZ
      (show (1:ℝ) ∈ Ioi 0 by norm_num) hu hz t ht
  refine tendsto_nhds_unique ht (hs.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 0 < t := ht
  rw [transport,transport,stripped,stripped,Infinity.framed,Infinity.framed,he _ h,he _ (inv_pos.mpr h)]

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B D : Finset S} {I J : Finset α} {h : ℝ}
  {U V W : Op (Space S α)}

theorem C_unique (hab : Disjoint A B) (hu : C d A B I J h U) (hv : C d A B I J h V) :
    U = V := by
  obtain ⟨X,hX⟩ := models_exist d hab I J h
  exact split_unique (hX.limit_iff.mpr hu) (hX.limit_iff.mpr hv)

theorem product_unique (hab : Disjoint A B) {t : Tree I}
    (hu : Product d A B h t U) (hv : Product d A B h t V) : U = V := by
  induction t generalizing U V with
  | leaf =>
    rw [Product] at hu hv
    exact hu.trans hv.symm
  | branch J l r hl hr =>
    rw [Product] at hu hv
    obtain ⟨R,L,W,hR,hL,hW,rfl⟩ := hu
    obtain ⟨R',L',W',hR',hL',hW',rfl⟩ := hv
    rw [hr hR hR',hl hL hL',C_unique hab hW hW']

theorem empty_C (he : A = ∅ ∨ B = ∅) (hu : C d A B I J h U) : U = 1 := by
  have hab : Disjoint A B := by rcases he with rfl|rfl <;> simp
  have hz (K : Finset α) : pole d A B K h = 0 := by
    rcases he with rfl|rfl <;> simp [pole,residue,coupling,omega,block]
  apply C_unique hab hu
  refine ⟨(unitary _).one_mem,fun _ => 1,rfl,?_,?_⟩
  · intro t _
    simpa [hz,turn] using (hasDerivAt_const t (1 : Op (Space S α)))
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
    let +nondep : NormedAlgebra ℚ (Op (Space S α)) := .restrictScalars ℚ ℂ _
    simp [children,hz,transport,stripped,Infinity.framed,Infinity.frame]

theorem empty_product (he : A = ∅ ∨ B = ∅) {t : Tree I}
    (hu : Product d A B h t U) : U = 1 := by
  induction t generalizing U with
  | leaf => rwa [Product] at hu
  | branch J l r hl hr =>
    rw [Product] at hu
    obtain ⟨R,L,W,hR,hL,hW,rfl⟩ := hu
    rw [hr hR,hl hL,empty_C he hW,one_mul,one_mul]

theorem leaf_phi (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hi : I.card ≤ 1) (hu : reassociate d A B D I h U) : U = 1 := by
  apply ConnectionScalar.trivial_phi _ hu
  rcases Nat.eq_zero_or_pos I.card with h0|hpos
  · rw [Finset.card_eq_zero.mp h0]
    simp [pole,residue,coupling,omega]
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
  simp only [pole,residue,coupling,omega,Finset.sum_singleton]
  refine Commute.smul_left (Commute.smul_left (Commute.smul_right
    (Commute.smul_right ?_ _) _) _) _
  exact ((block_commute d hab i i i i).mul_right (block_commute d had i i i i)).mul_left
    ((Commute.refl _).mul_right (block_commute d hbd i i i i))

end FourierSchur.TwistTree

end
end

-- Two Groups Commute
section

/-!
# Locality of the exact bisection operators

Projection onto a Fourier mode just selects terms from the coupling.
In particular the mask J may overlap the external alphabet. Only the
support I of the coupling matters.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites SiteConnection ModeDecomposition
open Connection ConnectionCommute TwistData Finset

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B A' B' D' : Finset S} {I J I' J' : Finset α} {h h' : ℝ}
  {U V : Op (Space S α)}

theorem C_invariant (hab : Disjoint A B) (hu : C d A B I J h U)
    (hc : ∀ i ∈ I, ∀ j ∈ I, Commute (block d A i j * block d B j i) V) :
    Commute U V := by
  obtain ⟨E,n,hE,hn⟩ := resolution_of_integer_spectrum _
    (count_self (block_star d B) J) (integer_spectrum d B J)
  have ha := adjacent_residue h (omega_adjacent (block_law d B) (block_commute d hab) I J hE hn)
  have hk := pole_skew d hab I h
  let X : Signal (Op (Space S α)) := ⟨mode E n (pole d A B I h) 0,mode E n (pole d A B I h) 1,
    mode E n (pole d A B I h) (-1),mode_zero_star hE n _ hk,mode_one_star hE n _ hk⟩
  have hx : Models d A B I J h X := by
    refine ⟨mode_sum hE ha,?_,?_⟩
    · change mode E n (pole d A B I h) 0 = _
      unfold pole coupling
      rw [mode_residue,omega_children (block_law d B) (block_commute d hab) I J hE hn]
      simp only [children,left,right,pole,coupling,residue,smul_add]
    · intro t
      have ht := (decomposition hE ha t).symm
      rw [hn] at ht
      exact ht
  have hm (k : ℤ) : Commute (mode E n (pole d A B I h) k) V := by
    rw [pole,mode_residue,residue]
    simp only [coupling,omega,mode_terms]
    refine Commute.smul_left (Commute.smul_left (Commute.sum_left _ _ _ fun i hi =>
      Commute.sum_left _ _ _ fun j hj => ?_) _) _
    have ht := term_bracket (block_law d B) (block_commute d hab) J i j
    rw [← hn] at ht
    rw [mode_project hE n ht k]
    split
    · exact hc i hi j hj
    · exact Commute.zero_left _
  exact Split.invariant (B:=X.b) (P:=X.p) (Q:=X.q) (hx.limit_iff.mpr hu) (hm 0) (hm 1) (hm (-1))

theorem separate (d : S → Bool)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B'))
    {i j u v : α} (hi : i ∈ I) (hj : j ∈ I) (hu : u ∈ I') (hv : v ∈ I') :
    Commute (block d A i j * block d B j i) (block d A' u v * block d B' v u) := by
  rcases hd with hl | hs
  · exact ((letters d hl A A' hi hj hu hv).mul_right
      (letters d hl A B' hi hj hv hu)).mul_left
        ((letters d hl B A' hj hi hu hv).mul_right (letters d hl B B' hj hi hv hu))
  · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at hs
    exact ((block_commute d hs.1.1 i j u v).mul_right
      (block_commute d hs.1.2 i j v u)).mul_left
        ((block_commute d hs.2.1 j i u v).mul_right (block_commute d hs.2.2 j i v u))

theorem cc (hab : Disjoint A B) (hab' : Disjoint A' B')
    (hu : C d A B I J h U) (hv : C d A' B' I' J' h' V)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B')) : Commute U V := by
  refine C_invariant hab hu fun i hi j hj => Commute.symm ?_
  exact C_invariant hab' hv fun u hu v hv => (separate d hd hi hj hu hv).symm

theorem cp (hab : Disjoint A B) (hu : C d A B I J h U)
    (hv : reassociate d A' B' D' I' h' V)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B' ∪ D')) : Commute U V := by
  have hh (E F : Finset S) (hs : E ∪ F ⊆ A' ∪ B' ∪ D') : Commute (pole d E F I' h') U := by
    refine Commute.symm (C_invariant hab hu fun i hi j hj => ?_)
    unfold pole residue coupling omega
    refine Commute.smul_right (Commute.smul_right (Commute.sum_right _ _ _ fun u hu =>
      Commute.sum_right _ _ _ fun v hv => ?_) _) _
    exact separate d (hd.imp_right fun h => h.mono_right hs) hi hj hu hv
  exact (Phi.invariant hv (hh A' B' subset_union_left)
    (hh B' D' (union_subset (subset_union_right.trans subset_union_left) subset_union_right))).symm

end FourierSchur.TwistTree

end
end

-- Two Groups Ket
section

/-!
# Two visible letters on an actual mixed-register basis vector
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsKet
open Finset MixedConnection TwoGroupsFrameSites Function

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {a b : S}

def ket (a b : S) (w : S → α) (i j : α) : Space S α :=
  EuclideanSpace.single (update (update w a i) b j) 1

theorem basic (a : S) (w : S → α) (u v i : α) :
    letter a u v (EuclideanSpace.single (update w a i) 1) =
      if v = i then EuclideanSpace.single (update w a u) 1 else 0 := by
  apply PiLp.ext
  intro x
  rw [letter_apply]
  by_cases hx : x a = u
  · subst u
    have he : update x a v = update w a i ↔ v = i ∧ x = update w a (x a) := by
      constructor
      · intro h
        have hv := congrFun h a
        have hy := congrArg (fun y => update y a (x a)) h
        simp only [update_self] at hv
        simp only [update_idem,update_eq_self] at hy
        exact ⟨hv,hy⟩
      · rintro ⟨rfl,h⟩
        exact (congrArg (fun y => update y a v) h).trans (update_idem _ _ _)
    by_cases hv : v = i
    · subst v; simp [he]
    · simp [he,hv]
  · have he : x ≠ update w a u := fun h => hx (by rw [h,update_self])
    by_cases hv : v = i <;> simp [hx,he,hv]

theorem one_site (o : S → Bool) (a : S) (w : S → α) (u v i : α) :
    block o {a} u v (EuclideanSpace.single (update w a i) 1) =
      act (o a) u v (fun z => EuclideanSpace.single (update w a z) 1) i := by
  cases ha : o a <;> simp [block,oriented,ha,Collective.dual,basic,act]
  split <;> simp

theorem frame (o : S → Bool) (hab : a ≠ b) (w : S → α) :
    Frame o {a} {b} (o a) (o b) (ket a b w) := by
  constructor
  · intro u v i j
    simp only [ket,update_comm hab]
    exact one_site o a (update w b j) u v i
  · intro u v i j
    exact one_site o b (update w a i) u v j

omit [Fintype S] [Fintype α] [DecidableEq α] in
theorem update_pair (hab : a ≠ b) (w : S → α) : update (update w a (w b)) b (w a) =
    w ∘ Equiv.swap a b := by
  funext x
  by_cases ha : x = a
  · subst x
    simp [hab]
  by_cases hb : x = b
  · subst x
    simp
  simp [ha,hb,Equiv.swap_apply_def]

theorem swap (hab : a ≠ b) (w : S → α) :
    ket a b w (w b) (w a) = EuclideanSpace.single (w ∘ Equiv.swap a b) 1 := by
  rw [ket,update_pair hab]

theorem self (a b : S) (w : S → α) :
    ket a b w (w a) (w b) = EuclideanSpace.single w 1 := by simp [ket]

end FourierSchur.TwoGroupsKet

end
end

-- Two Groups Exchange
section

/-!
# The two sibling lines in the same-kind case of Lemma 6.3

For sites in the dual word the ordered pair is reversed. This swaps
the assignments of the two frequencies while preserving the ratio.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsExchange
open Finset TwistSites HilbertConnection MixedConnection
open FourierSchur.Connection TwoGroupsFrameSites TwoGroups TwoGroupsFactor
open TwoGroupsAsymptotic TwoGroupsAbel Complex

theorem coefficient_constant {ι : Type*} [Fintype ι] (d : ι → ℤ) (u : ℝ)
    (he : ∀ j l, d j = d l) (j : ι) :
    coefficient d u j = 1 := by
  have hm : mult d j = Fintype.card ι := by
    unfold mult
    rw [filter_true_of_mem (fun l _ => he l j),card_univ]
  have hb : balance d j = 0 :=
    sum_eq_zero (fun l _ => by rw [he j l,sub_self,Int.cast_zero])
  rw [coefficient,hm,hb,ofReal_zero,mul_zero,Complex.exp_zero,div_self (gamma_ne _),mul_one]

def factor (h : ℝ) := gamma (2 * -h) / gamma (-h) * Complex.exp ((Real.pi:ℂ)*h/2)

theorem factor_ne (h : ℝ) : factor h ≠ 0 :=
  mul_ne_zero (div_ne_zero (gamma_ne _) (gamma_ne _)) (Complex.exp_ne_zero _)

theorem two_levels {d : Bool → ℤ} (he : d false = d true + 1) (h : ℝ) :
    coefficient d (-h) true = factor h ∧
    coefficient d (-h) false = factor h * Real.exp (-Real.pi*h) := by
  have hm (j : Bool) : mult d j = 1 := by
    have hs : univ.filter (fun l => d l = d j) = {j} := by
      ext l
      cases l <;> cases j <;> simp [he]
    rw [mult,hs,card_singleton]
  simp only [coefficient,hm,Fintype.card_bool,Nat.cast_ofNat,Nat.cast_one,one_mul,
    balance,Fintype.sum_bool,sub_self,Int.cast_zero,add_zero,zero_add,factor]
  constructor
  · rw [he]
    push_cast
    congr 2
    ring
  · rw [he,Complex.ofReal_exp,mul_assoc,← Complex.exp_add]
    push_cast
    congr 2
    ring

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {A D : Finset S} {a b : Bool} {X : α → α → Space S α}
  {K J : Finset α} {h : ℝ} {W : Op (Space S α)}

theorem fixed {Y : Space S α} {e : ℤ} {v : ℝ} (had : Disjoint A D)
    (hc : C o A D K J h W)
    (he : numberOp o D J Y = -(e:ℂ) • Y)
    (hh : pole o A D K h Y = (I*v) • Y) : W Y = Y := by
  have hd : Adjacent (fun _ : Unit => e) := fun _ _ => Or.inl (sub_self _)
  have hr := TwoGroupsTurn.split (X:=fun _ : Unit => Y) (u:=0) (v:=v)
    had hc hd (fun _ => he) (fun _ => by simp [hh])
  simpa [coefficient_constant (fun _ : Unit => e) 0 (fun _ _ => rfl)] using hr

theorem off (hx : Frame o A D b b X) (had : Disjoint A D) (hc : C o A D K J h W)
    {i j : α} (hn : ¬(i ∈ K ∧ j ∈ K)) : W (X i j) = X i j := by
  apply fixed (v:=0) had hc (hx.number J i j)
  simp [pole,residue,hx.exchange,hn]

theorem equal (hx : Frame o A D b b X) (had : Disjoint A D) (hc : C o A D K J h W)
    (i : α) : W (X i i) = X i i := by
  by_cases hi : i ∈ K
  · apply fixed (v:=-h) had hc (hx.number J i i)
    rw [pole,residue,_root_.smul_apply,_root_.smul_apply,hx.exchange,
      if_pos ⟨hi,hi⟩,← Complex.coe_smul,smul_smul,ofReal_neg,mul_neg,neg_mul]
  · exact off hx had hc (fun hh => hi hh.1)

def pair (b : Bool) (J : Finset α) (i j : α) : Bool → ℤ :=
  fun c => if c then freq b J j else freq b J i

theorem pair_action (hx : Frame o A D b b X) (had : Disjoint A D) (hc : C o A D K J h W)
    {i j : α} (hi : i ∈ K) (hj : j ∈ K) :
    W (X i j + X j i) =
      coefficient (pair b J i j) (-h) true • X i j + coefficient (pair b J i j) (-h) false • X j i := by
  let Y : Bool → Space S α := fun c => if c then X i j else X j i
  have hd : Adjacent (pair b J i j) := by
    intro c e
    cases b <;> cases c <;> cases e <;> simp [pair,freq] <;> split_ifs <;> norm_num
  have he (c : Bool) : numberOp o D J (Y c) = -(pair b J i j c:ℂ) • Y c := by
    cases c
    · exact hx.number J j i
    · exact hx.number J i j
  have hh (c : Bool) : pole o A D K h (Y c) = (I*h) • Y c + (I * ((-h:ℝ):ℂ)) • (∑ k, Y k) := by
    cases c <;> simp only [pole,residue,_root_.smul_apply,Y, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte,hx.exchange,hi,hj,and_self] <;> simp only [← Complex.coe_smul,smul_smul,ofReal_neg,
      mul_neg,neg_mul,neg_smul,smul_add] <;> abel
  simpa only [Y,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte] using
    TwoGroupsTurn.split (u:=-h) (v:=h) had hc hd he hh

end FourierSchur.TwoGroupsExchange

end
end

-- C Two Det
section

/-! C.2. Exact signed recovery of n! times the adjugate and the determinant.
The common multiplier cancels before division. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.CTwoDet
open Matrix Finset Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ℕ}

theorem adj_col {R : Type} [CommRing R] (M : Matrix ι ι R) (i j : ι) :
    M.adjugate i j = (M.updateCol i (Pi.single j 1)).det := by
  change M.adjugateᵀ j i = _
  rw [adjugate_transpose,adjugate_apply,updateRow_transpose,det_transpose]

theorem last_aux (M : Matrix ι ι ℤ) :
    aux M (Fintype.card ι-1) = M.adjugate := by
  ext i j
  rw [aux,map_apply,adj_col,adj_col,det_apply,det_apply,finsetSum_coeff]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def,Units.smul_def,coeff_smul]
  congr 1
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ _ (mem_univ i),
    updateCol_self,updateCol_self]
  by_cases h : σ i = j
  · rw [h,Pi.single_eq_same,Pi.single_eq_same,mul_one,mul_one]
    let f := fun k => (pencil M).updateCol i (Pi.single j 1) (σ k) k
    have he (k : ι) (hk : k ∈ univ.erase i) : f k = pencil M (σ k) k :=
      updateCol_ne (mem_erase.mp hk).1
    have hf := coeff_prod_of_natDegree_le (s:=univ.erase i) f 1
      (fun k hk => by rw [he k hk]; exact pencil_degree _ _ _)
    rw [card_erase_of_mem (mem_univ i),card_univ,mul_one] at hf
    refine hf.trans (prod_congr rfl fun k hk => ?_)
    rw [he k hk,updateCol_ne (mem_erase.mp hk).1,pencil_entry,coeff_add,coeff_C,
      if_neg (by decide),zero_add]
    exact (coeff_X_mul _ 0).trans coeff_C_zero
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,mul_zero,mul_zero,coeff_zero]

theorem numerator_eq (M : Matrix ι ι ℤ) :
    numerator M = ((Fintype.card ι).factorial : ℤ) • M.adjugate := by
  by_cases h : Fintype.card ι = 0
  · have := Fintype.card_eq_zero_iff.mp h
    ext i
    exact isEmptyElim i
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
  have hf := Nat.factorial_succ (Fintype.card ι-1)
  rw [hn] at hf
  rw [numerator,recur_eq,last_aux,smul_smul,hf,Nat.cast_mul]

theorem exact_values (M : Words ι w) :
    decode (compute M).1 = ((Fintype.card ι).factorial:ℤ) • (decode M).adjugate ∧
    (compute M).2.toInt = ((Fintype.card ι).factorial:ℤ) * (decode M).det :=
  ⟨(recover M).1.trans (numerator_eq _), (recover M).2.trans (denominator_eq _)⟩

theorem correct (M : Words ι w) :
    decode (compute M).1 * decode M = (compute M).2.toInt • (1 : Matrix ι ι ℤ) ∧
      ((decode M).det ≠ 0 → (compute M).2.toInt ≠ 0) := by
  constructor
  · rw [(recover M).1,(recover M).2,identity]
  · intro h
    rw [(exact_values M).2]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) h

end FourierSchur.CTwoDet

end
end

-- C Two Base
section

/-! # Data movement and diagonal corrections in Algorithm C.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoBase
open CTwoSystem
open CTwoRound (M Kernel decode)
variable {m L w : ℕ} {ι : Type}

abbrev Data (m : ℕ) (ι : Type) (w : ℕ) :=
  Fin m → M ι w × M ι w × M ι w × M ι w × M ι w

def diag (T : Data m ι w) (i : Fin m) (q : Option Bool) : M ι w :=
  match q with
  | none => (T i).1
  | some false => (T i).2.1
  | some true => (T i).2.2.1

def side (T : Data m ι w) (d : Bool) (i : Fin m) : M ι w :=
  if d then (T i).2.2.2.2 else (T i).2.2.2.1

def band (T : Data m ι w) : Band m ι where
  diag i q := decode (diag T i q)
  lo i := decode (side T false i)
  hi i := decode (side T true i)

def pos (d : Bool) (i : Fin m) : Fin m := if d then i.rev else i

theorem invol (d : Bool) (i : Fin m) : pos d (pos d i) = i := by
  cases d <;> simp [pos]

theorem pos_inj (d : Bool) : Function.Injective (pos (m:=m) d) :=
  Function.LeftInverse.injective (invol d)

theorem rev_rel (d : Bool) (i j : Fin m) :
    (pos (!d) i).val + 1 = (pos (!d) j).val ↔ (pos d j).val + 1 = (pos d i).val := by
  cases d <;> simp [pos, Fin.val_rev] <;> omega

def prev (d : Bool) (i : Fin m) (h : 0 < (pos d i).val) : Fin m :=
  pos d ⟨(pos d i).val-1, by omega⟩

theorem prev_eq (d : Bool) (i : Fin m) (h : 0 < (pos d i).val) :
    (pos d (prev d i h)).val + 1 = (pos d i).val := by
  rw [prev,invol]
  exact Nat.sub_add_cancel h

def initial (d : Bool) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => pos d j ≤ pos d i)

theorem initial_iff (d : Bool) (i j : Fin m) : j ∈ initial d i ↔ pos d j ≤ pos d i := by
  simp [initial]

theorem initial_interval (d : Bool) (i : Fin m) : CFourRoute.Interval (initial d i) := by
  intro u hu v hv j hj hj'
  rw [initial_iff] at hu hv ⊢
  cases d
  · exact hj'.trans hv
  · exact (Fin.rev_le_rev.mpr hj).trans hu

def zero (ι : Type) (w : ℕ) : M ι w := fun _ _ => 0

theorem zero_decode (ι : Type) (w : ℕ) : decode (zero ι w) = 0 := by
  ext i j
  simp [decode,zero,ElementaryFixed.val]

def select (d : Bool) (p : Fin m → Bool) (i : Fin m) : Option Bool :=
  if d then none else some (p i)

variable [Fintype ι] [DecidableEq ι]
variable (K : Kernel ι w) (T : Data m ι w) (p : Fin m → Bool)

def run (d : Bool) : ℕ → M ι w
  | 0 => zero ι w
  | k+1 =>
    if h : k+1 < m then
      let j := pos d ⟨k,by omega⟩
      let i := pos d ⟨k+1,h⟩
      K.product (diag T j (select d p j),run d k,side T d i,side T (!d) j)
    else zero ι w

def corr (d : Bool) (i : Fin m) : M ι w := run K T p d (pos d i).val

theorem corr_zero (d : Bool) (i : Fin m) (h : (pos d i).val = 0) :
    corr K T p d i = zero ι w := by
  rw [corr,h,run]

theorem corr_step (d : Bool) (i j : Fin m) (h : (pos d j).val+1 = (pos d i).val) :
    corr K T p d i =
      K.product (diag T j (select d p j),corr K T p d j,side T d i,side T (!d) j) := by
  have hm : (pos d j).val+1 < m := h.trans_lt (pos d i).isLt
  have he : (⟨(pos d j).val+1,hm⟩ : Fin m) = pos d i := Fin.ext h
  rw [corr,corr,← h,run,dif_pos hm]
  simp only [he,Fin.eta,invol]

def guess (L : ℕ) (a b : ι) (i : Fin m) : COneFlow.Prob L :=
  K.finish L a b (diag T i none,corr K T p false i,corr K T p true i)

end FourierSchur.CTwoBase

end
end

-- C Two Round Matrix
section

/-! # C.2. Scaling signed matrix words and reading the exact two-sided product -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CTwoRoundMatrix
open BitCircuit CTwoRound
open CTwoDet (Words)
open ElementaryBits (abs_word exact_cast)
variable {I : Type} {w s : ℕ}

def realWords (X : Words I s) : Matrix I I ℝ :=
  Matrix.of (fun i j => ((X i j).toInt:ℝ))

def pair (D F : M I w) : Words I (wide w) := fun i j =>
  BitVec.ofInt _ ((D i j).toInt - (F i j).toInt)

def triple (D F G : M I w) : Words I (wide w) := fun i j =>
  BitVec.ofInt _ ((D i j).toInt - (F i j).toInt - (G i j).toInt)

theorem pair_word (x y : W w) :
    BitVec.ofInt (wide w) (x.toInt-y.toInt) = x.signExtend (wide w)-y.signExtend (wide w) := by
  simp only [sub_eq_add_neg,BitVec.signExtend,BitVec.ofInt_add,BitVec.ofInt_neg]

theorem triple_word (x y z : W w) :
    BitVec.ofInt (wide w) (x.toInt-y.toInt-z.toInt) =
      x.signExtend (wide w)-y.signExtend (wide w)-z.signExtend (wide w) := by
  simp only [sub_eq_add_neg,BitVec.signExtend,BitVec.ofInt_add,BitVec.ofInt_neg]

theorem pair_exact (x y : W w) :
    (BitVec.ofInt (wide w) (x.toInt-y.toInt)).toInt = x.toInt-y.toInt := by
  apply exact_cast (by unfold wide; omega)
  rw [show wide w-1 = (2*w+4)+3 by unfold wide; omega,pow_add]
  linarith [abs_sub x.toInt y.toInt,abs_word x,abs_word y,
    show 0 < (2:ℤ)^(2*w+4) by positivity]

theorem triple_exact (x y z : W w) :
    (BitVec.ofInt (wide w) (x.toInt-y.toInt-z.toInt)).toInt = x.toInt-y.toInt-z.toInt := by
  apply exact_cast (by unfold wide; omega)
  rw [show wide w-1 = (2*w+4)+3 by unfold wide; omega,pow_add]
  linarith [abs_sub x.toInt y.toInt,abs_sub (x.toInt-y.toInt) z.toInt,
    abs_word x,abs_word y,abs_word z,show 0 < (2:ℤ)^(2*w+4) by positivity]

theorem pair_real (D F : M I w) :
    realWords (pair D F) = (2:ℝ)^w • (decode D - decode F) := by
  ext i j
  simp only [realWords,Matrix.of_apply,pair,pair_exact,Matrix.smul_apply,Matrix.sub_apply,
    decode,ElementaryFixed.val,smul_eq_mul,Int.cast_sub]
  field_simp

theorem triple_real (D F G : M I w) :
    realWords (triple D F G) = (2:ℝ)^w • (decode D - decode F - decode G) := by
  ext i j
  simp only [realWords,Matrix.of_apply,triple,triple_exact,Matrix.smul_apply,Matrix.sub_apply,
    decode,ElementaryFixed.val,smul_eq_mul,Int.cast_sub]
  field_simp

variable [Fintype I]

theorem table {X : Type} [Encoding X] {f : X → Words I s} {k : ℕ}
    (h : ∀ i j, HasCost (fun x => f x i j) k) :
    HasCost f (Fintype.card I*(Fintype.card I*k)) := by
  exact HasCost.tabulate (f := fun i x => f x i) (fun i =>
    HasCost.tabulate (f := fun j x => f x i j) (h i))

abbrev Data (I : Type) (w : ℕ) := M I w × M I w × M I w × M I w
abbrev Last (I : Type) (w : ℕ) := M I w × M I w × M I w

theorem pair_cost (I : Type) [Fintype I] (w : ℕ) :
    HasCost (fun z : Data I w => pair z.1 z.2.1)
      (Fintype.card I*(Fintype.card I*(2*subCost (wide w)))) := by
  apply table
  intro i j
  have hD := HasCost.fst (M I w) (Last I w)
  have hF := (HasCost.fst (M I w) (M I w × M I w)).comp (HasCost.snd (M I w) (Last I w))
  have hd := ((hD.get i).get j).signExtend (w:=wide w) (by omega)
  have hf := ((hF.get i).get j).signExtend (w:=wide w) (by omega)
  simp only [pair,pair_word]
  exact ((ElementaryBits.subtract _).comp (hd.pair hf)).mono (by unfold subCost; omega)

theorem triple_cost (I : Type) [Fintype I] (w : ℕ) :
    HasCost (fun z : Last I w => triple z.1 z.2.1 z.2.2)
      (Fintype.card I*(Fintype.card I*(2*subCost (wide w)))) := by
  apply table
  intro i j
  have hD := HasCost.fst (M I w) (M I w × M I w)
  have hZ := HasCost.snd (M I w) (M I w × M I w)
  have hF := (HasCost.fst _ _).comp hZ
  have hG := (HasCost.snd _ _).comp hZ
  have hd := ((hD.get i).get j).signExtend (w:=wide w) (by omega)
  have hf := ((hF.get i).get j).signExtend (w:=wide w) (by omega)
  have hg := ((hG.get i).get j).signExtend (w:=wide w) (by omega)
  have h := (ElementaryBits.subtract _).comp (hd.pair hf)
  simp only [triple,triple_word]
  exact ((ElementaryBits.subtract _).comp (h.pair hg)).mono (by unfold subCost; omega)

variable [DecidableEq I]

theorem real_inverse {d : BitVec s} {X : Words I (wide w)} {Y : Words I s}
    {T : Matrix I I ℝ} (he : realWords X = (2:ℝ)^w • T)
    (h : IsUnit T.det)
    (hc : CTwoDet.decode Y * CTwoDet.decode X = d.toInt • (1 : Matrix I I ℤ) ∧
      ((CTwoDet.decode X).det ≠ 0 → d.toInt ≠ 0)) :
    d.toInt ≠ 0 ∧ T⁻¹ = ((2:ℝ)^w / d.toInt) • realWords Y := by
  have hd : d.toInt ≠ 0 := by
    apply hc.2
    intro hz
    have hz' : (realWords X).det = 0 := by
      change ((CTwoDet.decode X).map (fun x => (x:ℝ))).det = 0
      rw [← Int.cast_det,hz,Int.cast_zero]
    rw [he,Matrix.det_smul] at hz'
    exact (mul_ne_zero (by positivity) h.ne_zero) hz'
  have hp : realWords Y * realWords X = (d.toInt:ℝ) • (1 : Matrix I I ℝ) := by
    ext i j
    have hh := congrArg (fun M : Matrix I I ℤ => ((M i j:ℤ):ℝ)) hc.1
    simpa [realWords,CTwoDet.decode,Matrix.mul_apply,Matrix.one_apply] using hh
  refine ⟨hd, Matrix.inv_eq_left_inv ?_⟩
  rw [he,Matrix.mul_smul] at hp
  have hne : (d.toInt:ℝ) ≠ 0 := by exact_mod_cast hd
  rw [Matrix.smul_mul,div_eq_mul_inv,mul_comm,mul_smul,hp,inv_smul_smul₀ hne]

end FourierSchur.CTwoRoundMatrix

end
end

-- C Two Round Scalar
section

/-! # C.2. Signed and clipped dyadic rounding by integer division -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CTwoRoundScalar
open BitCircuit ElementaryRatio ElementaryBits CTwoRound
variable {n v p : ℕ}

def signed (p : ℕ) (z : Bool × BitVec n) : W p :=
  if z.1 then 0 - z.2.setWidth (2*p+4) else z.2.setWidth (2*p+4)

def signedInt (z : Bool × BitVec n) : ℤ :=
  if z.1 then -(z.2.toNat:ℤ) else (z.2.toNat:ℤ)

theorem signed_cost (n p : ℕ) :
    HasCost (signed (n:=n) p) (signCost p) := by
  let u := 2*p+4
  have h := (zero_extend n u).comp (HasCost.snd Bool (BitVec n))
  have h₁ := (subtract u).comp ((HasCost.const _ 0).pair h)
  have hs := (RoutingCircuit.select (BitVec u)).comp ((HasCost.fst Bool (BitVec n)).pair (h₁.pair h))
  refine hs.mono ?_
  have h₂ : (u+1)^2 ≤ (u+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : u+1 ≤ (u+1)^2 := by nlinarith
  simp only [width_bitvec,signCost,u] at *
  rw [show 2*p+5 = 2*p+4+1 by omega]
  omega

theorem signed_int (p : ℕ) (z : Bool × BitVec n) :
    signed p z = BitVec.ofInt _ (signedInt z) := by
  have h : z.2.setWidth (2*p+4) = BitVec.ofNat (2*p+4) z.2.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  unfold signed signedInt
  split
  · rw [BitVec.ofInt_neg,BitVec.ofInt_natCast,h,zero_sub]
  · rw [BitVec.ofInt_natCast,h]

theorem val_signed (p : ℕ) (z : Bool × BitVec n) (hz : |signedVal p z| ≤ 4*2^p) :
    ElementaryFixed.val (signed p z) = signedVal p z := by
  have he : signedVal p z = ((signedInt z:ℤ):ℝ)/2^p := by
    unfold signedVal signedInt
    split <;> simp
  rw [he] at hz ⊢
  rw [signed_int,ElementaryFixed.val_int hz]

theorem ratio_error (p : ℕ) (z : Pair v) (hy : z.2.toInt ≠ 0) :
    |signedVal p (division p z) - ((z.1.toInt:ℝ)/z.2.toInt)| ≤ ((2:ℝ)^p)⁻¹ := by
  simpa using div_accuracy 0 p z hy

theorem signed_error (p : ℕ) (z : Pair v) (hy : z.2.toInt ≠ 0)
    (hb : |(z.1.toInt:ℝ)/z.2.toInt| ≤ 2^p) :
    |ElementaryFixed.val (signed p (division p z)) - ((z.1.toInt:ℝ)/z.2.toInt)| ≤
      ((2:ℝ)^p)⁻¹ := by
  have he := ratio_error p z hy
  have h₁ : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  have hh := abs_sub_abs_le_abs_sub (signedVal p (division p z)) ((z.1.toInt:ℝ)/z.2.toInt)
  rw [val_signed]
  · exact he
  · linarith [inv_le_one_of_one_le₀ h₁]

def clip (v p : ℕ) (z : Bool × BitVec (v+p+1)) : BitVec (p+1) :=
  if z.1 then 0 else
    if 2^p < z.2.toNat then BitVec.ofNat _ (2^p) else z.2.setWidth _

theorem pow_fits (v p : ℕ) : 2^p < 2^(v+p+1) :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem clip_cost (v p : ℕ) : HasCost (clip v p) (clipCost v p) := by
  let u := v+p+1
  have hz := HasCost.snd Bool (BitVec u)
  have hu := (RoutingCircuit.unsigned u).comp (hz.pair (HasCost.const _ (BitVec.ofNat u (2^p))))
  have he := (RoutingCircuit.select (BitVec (p+1))).comp
    (hu.pair ((HasCost.const _ (BitVec.ofNat (p+1) (2^p))).pair
      ((zero_extend u (p+1)).comp hz)))
  have hf := (RoutingCircuit.select (BitVec (p+1))).comp
    ((HasCost.fst Bool (BitVec u)).pair ((HasCost.const _ 0).pair he))
  have hlt : (BitVec.ofNat u (2^p)).toNat = 2^p := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (pow_fits v p)]
  simp only [BitVec.ult_eq_decide,hlt,decide_eq_true_eq] at hf
  refine hf.mono ?_
  have hh : u+1 ≤ (u+1)^3 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (show 0 < u+1 by omega) (by decide : 1 ≤ 3))
  simp only [width_bitvec,clipCost,u] at *
  rw [show v+p+2 = v+p+1+1 by omega]
  omega

theorem clip_nat (v p : ℕ) (z : Bool × BitVec (v+p+1)) :
    (clip v p z).toNat = if z.1 then 0 else min (2^p) z.2.toNat := by
  have h : 2^p < 2^(p+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold clip
  split
  · simp
  · split
    · rename_i hl
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,min_eq_left hl.le]
    · rename_i hl
      rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (lt_of_le_of_lt (le_of_not_gt hl) h),
        min_eq_right (le_of_not_gt hl)]

theorem clip_le (v p : ℕ) (z : Bool × BitVec (v+p+1)) :
    (clip v p z).toNat ≤ 2^p := by
  rw [clip_nat]
  split
  · exact Nat.zero_le _
  · exact min_le_left _ _

theorem clip_real (v p : ℕ) (z : Bool × BitVec (v+p+1)) :
    ((clip v p z).toNat:ℝ)/2^p = min 1 (max 0 (signedVal p z)) := by
  rw [clip_nat,signedVal]
  split
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))]
    norm_num
  · rw [max_eq_right (by positivity : (0:ℝ) ≤ (z.2.toNat:ℝ)/2^p)]
    push_cast
    rw [← min_div_div_right (by positivity : (0:ℝ) ≤ 2^p),div_self (by positivity)]

theorem clip_error (p : ℕ) (z : Pair v) (hy : z.2.toInt ≠ 0) :
    |((clip v p (division p z)).toNat:ℝ)/2^p -
      min 1 (max 0 ((z.1.toInt:ℝ)/z.2.toInt))| ≤ ((2:ℝ)^p)⁻¹ := by
  rw [clip_real]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (by simp) (ratio_error p z hy))

end FourierSchur.CTwoRoundScalar

end
end

-- Elementary Guard
section

/-! # Lemma A.2. Extension of compact exponential evaluation using linear guard precision

This is the scaling and squaring stage. It works for complex arguments and
therefore handles both real exponentials and the pair cosine and sine.
Every square includes the actual fixed-point rounding error. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryGuard
open FourierSchur.BitCircuit FourierSchur.ElementaryFixed

def bits (p R : ℕ) := p + 4*R + 3

def loss (b k : ℕ) : ℝ := 8*((2:ℝ)^b)⁻¹ * 2^(2*k)

variable {b : ℕ}

def square : ℕ → C b → C b
  | 0, x => x
  | k+1, x => let y := square k x; cmul y y

theorem square_cost (b k : ℕ) :
    HasCost (square (b:=b) k) (k * cost b) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact HasCost.id _
  | succ k ih =>
    have hh := (cmul_cost b).comp ((HasCost.id (C b)).pair (HasCost.id (C b)))
    exact (hh.comp ih).mono (by rw [Nat.succ_mul]; omega)

theorem local_error (x : C b) {z : ℂ} {A d : ℝ}
    (hA : 1 ≤ A) (hz : ‖z‖ ≤ A)
    (hd : 4*((2:ℝ)^b)⁻¹ ≤ d) (hb : 4*d*(A*A) ≤ 1)
    (hx : ‖cv x - z‖ ≤ d*A) :
    ‖cv (cmul x x) - z*z‖ ≤ 4*d*(A*A) := by
  have ha : 0 ≤ A := zero_le_one.trans hA
  have hd₀ : 0 ≤ d := le_trans (by positivity) hd
  have ha' : 1 ≤ A*A := one_le_mul_of_one_le_of_one_le hA hA
  have hsmall : d*A ≤ 1 := by
    have hu := le_mul_of_one_le_right (show 0 ≤ d*A by positivity) hA
    linarith only [hu,hb,show 0 ≤ d*A by positivity]
  have hu : ‖cv x‖ ≤ 2*A := by
    linarith [norm_le_norm_sub_add (cv x) z]
  have hm : ‖cv x‖ * ‖cv x‖ ≤ 2^b := by
    refine (mul_le_mul hu hu (norm_nonneg _) (by positivity)).trans ?_
    rw [show 2*A*(2*A)=4*(A*A) by ring]
    have hh : 4*((2:ℝ)^b)⁻¹*(A*A) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hd (by positivity)).trans
        (by linarith [show 0 ≤ d*(A*A) by positivity])
    rw [mul_right_comm, ← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hh
    exact hh
  have he : ‖cv x * cv x - z*z‖ ≤ d*A*(3*A) := by
    rw [← sq, ← sq, sq_sub_sq, norm_mul, mul_comm]
    exact mul_le_mul hx ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cv x * cv x) _).trans
    ((add_le_add (cv_cmul hm) he).trans ?_)
  linarith only [hd, le_mul_of_one_le_right hd₀ ha']

theorem iterates (k : ℕ) (x : C b) (z : ℂ)
    (hb : loss b k * Real.exp ‖z‖ ≤ 1)
    (hx : ‖cv x - Complex.exp (z / 2^k)‖ ≤ 8*((2:ℝ)^b)⁻¹) :
    ‖cv (square k x) - Complex.exp z‖ ≤ loss b k * Real.exp ‖z‖ := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero,div_one] at hx
    simp only [square,loss,Nat.mul_zero,pow_zero,mul_one]
    exact hx.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (norm_nonneg _)))
  | succ k ih =>
    let A := Real.exp ‖z/2‖
    have hA : 1 ≤ A := Real.one_le_exp (norm_nonneg _)
    have hA' : Real.exp ‖z‖ = A*A := by
      unfold A
      rw [← Real.exp_add, norm_div, Complex.norm_ofNat]
      congr 1
      ring
    have hd : 4*((2:ℝ)^b)⁻¹ ≤ loss b k :=
      (mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ 8 by norm_num) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have hd' : loss b (k+1) = 4*loss b k := by
      unfold loss
      rw [Nat.mul_add, pow_add]
      ring
    rw [hd',hA'] at hb ⊢
    have hb' : loss b k * A ≤ 1 := by
      have hu := le_mul_of_one_le_right (show 0 ≤ loss b k * A by unfold loss A; positivity) hA
      linarith only [hu,hb,show 0 ≤ loss b k*A by unfold loss A; positivity]
    have hh : ‖Complex.exp (z/2)‖ ≤ A := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (Complex.re_le_norm _)
    have he := ih (z/2) hb' (by
      rw [show z/2/2^k = z/2^(k+1) by rw [pow_succ]; field_simp]
      exact hx)
    have hs : Complex.exp z = Complex.exp (z/2)*Complex.exp (z/2) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [square,hs]
    exact local_error _ hA hh hd hb he

theorem scaled_norm {R : ℕ} {z : ℂ} (hz : ‖z‖ ≤ R) : ‖z/2^R‖ ≤ 1 := by
  rw [norm_div,norm_pow,Complex.norm_ofNat,div_le_one (by positivity)]
  exact hz.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=R)).le)

theorem extend (p R : ℕ) (x : C (bits p R)) (z : ℂ) (hz : ‖z‖ ≤ R)
    (hx : ‖cv x - Complex.exp (z/2^R)‖ ≤ 8*((2:ℝ)^(bits p R))⁻¹) :
    ‖cv (square R x) - Complex.exp z‖ ≤ ((2:ℝ)^p)⁻¹ := by
  have he : loss (bits p R) R * Real.exp ‖z‖ ≤ ((2:ℝ)^p)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hz).trans
      (GridGaussian.exp_power_two R)) (show 0 ≤ loss (bits p R) R by unfold loss; positivity)).trans_eq ?_
    unfold loss bits
    rw [show 4*R = 2*R+2*R by omega, pow_add, pow_add, pow_add]
    field_simp
    ring
  exact (iterates R x z (he.trans (inv_le_one_of_one_le₀
    (one_le_pow₀ (by norm_num)))) hx).trans he

open FourierSchur.ElementaryFunctions (input boundedCost)
open FourierSchur.ElementarySeries (expTerms)
open FourierSchur.Elementary (Compiled compile)

def compactCost (w d q m : ℕ) := boundedCost w d (q+1) 1 (expTerms (q+1) 1) m

theorem compact_input {w d R : ℕ} {x : BitVec w} (hx : |input d x| ≤ R) :
    input (d+R) x = input d x / 2^R ∧ |input (d+R) x| ≤ (↑(1:ℕ):ℝ) := by
  have he : input (d+R) x = input d x / 2^R := by
    unfold input
    rw [pow_add]
    field_simp
  refine ⟨he, ?_⟩
  rw [Nat.cast_one,he,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^R),div_le_one (by positivity)]
  exact hx.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=R)).le)

theorem scaled_exp (w d p R : ℕ) (hw : 1 ≤ w) :
    ∃ f : BitVec w → C (bits p R), Compiled f
      (compactCost w (d+R) (p+4*R) 2 + 2 + R*cost (bits p R)) ∧
      ∀ x, |input d x| ≤ R → ‖cv (f x) - Complex.exp (input d x)‖ ≤ ((2:ℝ)^p)⁻¹ := by
  obtain ⟨g,hg,he,_⟩ := Elementary.exponential w (d+R) (p+4*R) 1 hw
  have hc := hg.1.pair (HasCost.const _ (0 : W (bits p R)))
  refine ⟨_,compile ((square_cost (bits p R) R).comp hc),fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := compact_input hx
  refine extend p R _ (input d x) (by simpa using hx) ?_
  have hs : (input d x:ℂ) / 2^R = (input (d+R) x:ℂ) := by rw [h₁]; push_cast <;> rfl
  rw [hs]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_re, Complex.exp_ofReal_im]
  have h₀ : val (p:=bits p R) 0 = 0 := by simp [val]
  change |val (g x) - Real.exp (input (d+R) x)| + |val (p:=bits p R) 0 - 0| ≤ _
  rw [h₀, sub_zero, abs_zero, add_zero]
  exact (he x h₂).trans_eq (by unfold bits; rw [pow_add (2:ℝ) (p+4*R) 3]; field_simp <;> ring)

theorem scaled_trig (w d p R : ℕ) (hw : 1 ≤ w) :
    ∃ f : BitVec w → C (bits p R), Compiled f
      (compactCost w (d+R) (p+4*R+2) 0 + compactCost w (d+R) (p+4*R+2) 0 +
        R*cost (bits p R)) ∧
      ∀ x, |input d x| ≤ R →
        ‖cv (f x) - Complex.exp (input d x * Complex.I)‖ ≤ ((2:ℝ)^p)⁻¹ := by
  obtain ⟨g,hg,he,_⟩ := Elementary.cosine w (d+R) (p+4*R+2) 1 hw
  obtain ⟨t,ht,hi,_⟩ := Elementary.sine w (d+R) (p+4*R+2) 1 hw
  refine ⟨_,compile ((square_cost (bits p R) R).comp (hg.1.pair ht.1)),fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := compact_input hx
  refine extend p R _ (input d x * Complex.I) (by simpa using hx) ?_
  have hs : (input d x:ℂ) * Complex.I / 2^R = (input (d+R) x:ℂ)*Complex.I := by
    rw [h₁]
    push_cast
    ring
  rw [hs]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  change |val (g x) - Real.cos (input (d+R) x)| + |val (t x) - Real.sin (input (d+R) x)| ≤ _
  refine (add_le_add (he x h₂) (hi x h₂)).trans ?_
  change _ ≤ 8*((2:ℝ)^(p+4*R+2+1))⁻¹
  rw [pow_succ (2:ℝ) (p+4*R+2)]
  field_simp
  <;> norm_num

theorem fix_invalid {w d R s p : ℕ} (hw : 1 ≤ w) (target : BitVec w → ℂ)
    (h : ∃ f : BitVec w → C b, Compiled f s ∧
      ∀ x, |input d x| ≤ R → ‖cv (f x) - target x‖ ≤ ((2:ℝ)^p)⁻¹) :
    ∃ g : BitVec w → C b,
      Compiled g (ElementaryFunctions.maskCost w d R + 2 + w*3 + s) ∧
      (∀ x, |input d x| ≤ R → ‖cv (g x) - target x‖ ≤ ((2:ℝ)^p)⁻¹) ∧
      (∀ x y, ¬ |input d x| ≤ R → ¬ |input d y| ≤ R → g x = g y) := by
  obtain ⟨f,hf,he⟩ := h
  let c := fun x : BitVec w => if decide (|input d x| ≤ R) then x else 0
  have hc : HasCost c (ElementaryFunctions.maskCost w d R + 2 + w*3) :=
    (RoutingCircuit.select (BitVec w)).comp ((ElementaryFunctions.mask_cost w d R hw).pair
      ((HasCost.id _).pair (HasCost.const _ 0)))
  refine ⟨_,compile (hf.1.comp hc),fun x hx => ?_,fun x y hx hy => ?_⟩
  · simpa [c,hx] using he x hx
  · simp [c,hx,hy]

end FourierSchur.ElementaryGuard

end
end

-- Elementary Size
section

/-! # A.2. Polynomial size of the compiled circuit families -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.ElementarySize
open Polynomial
open FourierSchur.ElementaryPolynomial FourierSchur.ElementarySeries
open FourierSchur.ElementaryRatio FourierSchur.ElementaryFunctions

def IsPolynomial (f : ℕ → ℕ) : Prop := ∃ P : ℕ[X], ∀ n, P.eval n = f n

theorem const (v : ℕ) : IsPolynomial (fun _ => v) :=
  ⟨C v,fun _ => eval_C⟩

theorem index : IsPolynomial (fun n => n) :=
  ⟨X,fun _ => eval_X⟩

variable {f g w d p n q R : ℕ → ℕ}

theorem IsPolynomial.add (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun x => f x + g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P+Q,fun x => by rw [eval_add,hP,hQ]⟩

theorem IsPolynomial.mul (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun x => f x * g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P*Q,fun x => by rw [eval_mul,hP,hQ]⟩

theorem IsPolynomial.pow (hf : IsPolynomial f) (k : ℕ) :
    IsPolynomial (fun x => f x ^ k) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P^k,fun x => by rw [eval_pow,hP]⟩

theorem precision_size (hw : IsPolynomial w) (hn : IsPolynomial n)
    (hp : IsPolynomial p) (hq : IsPolynomial q) :
    IsPolynomial (fun i => precision (w i) (n i) (p i) (q i)) :=
  ((((hw.mul hn).add hn).add hp).add hq).add (const 2)

theorem gates_size (hw : IsPolynomial w) (hn : IsPolynomial n)
    (hp : IsPolynomial p) (hq : IsPolynomial q) :
    IsPolynomial (fun i => gates (w i) (n i) (p i) (q i)) := by
  have hT := (const 16).mul ((((const 2).mul (precision_size hw hn hp hq)).add (const 4) |>.add
    (const 1)).pow 3)
  exact (const 2).add (hn.mul ((((const 2).add ((const 2).add (hn.mul hT))).add hT).add hT))

theorem bounded_size (hw : IsPolynomial w) (hd : IsPolynomial d)
    (hp : IsPolynomial p) (hr : IsPolynomial R) (hn : IsPolynomial n) (hq : IsPolynomial q) :
    IsPolynomial (fun i => boundedCost (w i) (d i) (p i) (R i) (n i) (q i)) := by
  have hc := (((hw.add hd).add hr).add (const 4))
  have hm := ((const 2).mul ((const 2).add (((const 4).mul hc).add (const 7)))).add (const 1)
  have hv := ((const 2).mul (precision_size hw hn hp hq)).add (const 4)
  exact (hm.add ((gates_size hw hn hp hq).add (const 2))).add (hv.mul (const 3))

theorem exp_trig_size (hw : IsPolynomial w) (hd : IsPolynomial d)
    (hp : IsPolynomial p) (hr : IsPolynomial R) :
    IsPolynomial (fun i => boundedCost (w i) (d i) (p i+1) (R i)
      (expTerms (p i+1) (R i)) (2*R i)) ∧
    IsPolynomial (fun i => boundedCost (w i) (d i) (p i+1) (R i)
      (expTerms (p i+1) (R i)) 0) := by
  have hp' := hp.add (const 1)
  have hn := (((const 4).mul hr).add hp').add (const 2)
  exact ⟨bounded_size hw hd hp' hr hn ((const 2).mul hr),bounded_size hw hd hp' hr hn (const 0)⟩

theorem arctan_size (hw : IsPolynomial w) (hd : IsPolynomial d)
    (hp : IsPolynomial p) (hr : IsPolynomial R) :
    IsPolynomial (fun i => boundedCost (w i) (d i) (p i+1) (R i)
      (arcLength (p i+1) (R i)*2+2) 1) := by
  have hp' := hp.add (const 1)
  have h := ((const 1).add (hr.pow 2)).mul ((hp'.add (const 1)).add hr)
  exact bounded_size hw hd hp' hr ((h.mul (const 2)).add (const 2)) (const 1)

theorem log_size (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p) :
    IsPolynomial (fun i => 2+w i * logNode (w i) (d i) (p i+1)) := by
  have hp' := hp.add (const 1)
  have hn := hp'.add (const 2)
  have hq := hw.add hd
  have h₁ := (const 2).add (((const 4).mul (hw.add (const 2))).add (const 7))
  have h₂ := gates_size hw hn hp' hq
  have h₃ := (((const 2).mul (precision_size hw hn hp' hq)).add (const 4)).mul (const 3)
  exact (const 2).add (hw.mul ((h₁.add h₂).add h₃))

theorem root_size (hw : IsPolynomial w) (hn : IsPolynomial n) :
    IsPolynomial (fun i => ElementarySearch.charge (n i) (cmpCost (w i) (n i))) := by
  have hv := (hw.add ((const 2).mul hn)).add (const 3)
  have hmul := (const 16).mul ((hv.add (const 1)).pow 3)
  have hs := (((hv.mul (const 2)).add ((const 2).mul hmul)).add
    (((const 4).mul hv).add (const 7))).add (const 3)
  have hstep := (const 2).mul ((const 2).add ((const 8).mul ((hn.add (const 1)).pow 2)))
  exact (const 2).add (hn.mul ((hstep.add hs).add ((const 3).mul hn)))

theorem sqrt_size (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p) :
    IsPolynomial (fun i => sqrtCharge (w i) (d i) (p i)) := by
  have hv := ((hw.add hd).add ((const 2).mul hp)).add (const 3)
  have hmul := (const 16).mul ((hv.add (const 1)).pow 3)
  exact (((const 2).add hmul).add (const 2)).add (root_size hv ((hw.add hp).add (const 1)))

theorem divide_size (hw : IsPolynomial w) (hp : IsPolynomial p) :
    IsPolynomial (fun i => divCharge (w i) (p i)) := by
  have hv := (((const 2).mul hw).add ((const 2).mul hp)).add (const 4)
  have hmul := (const 16).mul ((hv.add (const 1)).pow 3)
  have h₁ := (((const 4).mul hmul).add (const 2)).add (const 2)
  have h₂ := ((const 4).mul hv).add (const 7)
  exact (h₁.add h₂).add (root_size hv ((hw.add hp).add (const 1)))

theorem reversible_size (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun i => 16*f i) ∧ IsPolynomial (fun i => 192*f i+g i) :=
  ⟨(const 16).mul hf, ((const 192).mul hf).add hg⟩

theorem arithmetic_size (hw : IsPolynomial w) :
    IsPolynomial (fun i => 8*(w i+4)^2) ∧
    IsPolynomial (fun i => 2+16*(w i+4)^3+8*(w i+4)^2) ∧
    IsPolynomial (fun i => 16*(2*w i+3)^3) := by
  have ha := (const 8).mul ((hw.add (const 4)).pow 2)
  exact ⟨ha, ((const 2).add ((const 16).mul ((hw.add (const 4)).pow 3))).add ha,
    (const 16).mul ((((const 2).mul hw).add (const 3)).pow 3)⟩

end FourierSchur.ElementarySize

end
end

-- Grid Flag
section

/-! E.1. Compile the Boolean evaluation and prepare the complex signal.
The control remains in its original high wires on the entire Hilbert space.
The desired amplitude is read on the block in which every scratch bit is zero. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.GridFlag
open Model Control BitCircuit NandCompiler GridFlagAux ElementaryFixed

variable {N n a m q u : ℕ}

def data (n a r : ℕ) : Layout (n+(a+r)) (n+a) r :=
  promote (flat n (a+r)) (flat a r)

theorem data_pack (r : ℕ) (x : Bits n) (i : Bits a) :
    pack (data n a r) (zeros r) (join x i) = join x (join i (zeros r)) :=
  pack_promote (flat n (a+r)) (flat a r) (zeros r) i x

theorem sandwich (c : Circuit (N+a)) (h : Bits a → UnitaryOn N)
    (hc : run c = multiplex (flat N a) h) (C D : Circuit N) :
    let e := flat N a
    let w := fun i => (h i).trans (run C)
    let v := c ++ place e C
    run (v ++ place e D ++ dagger v) =
      multiplex e (fun i => (w i).trans ((run D).trans (w i).symm)) := by
  intro e w v
  have hv (x : Space (N+a)) (i : Bits a) :
      split e (run v x) i = w i (split e x i) := by
    unfold v
    rw [run_append, place_run,hc]
    exact congrArg (run C) (multiplex_block e h x i)
  have hd (x : Space (N+a)) (i : Bits a) :
      split e (run (dagger v) x) i = (w i).symm (split e x i) := by
    rw [run_dagger]
    apply (w i).injective
    rw [← hv,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  apply LinearIsometryEquiv.ext
  intro x
  apply (split e).injective
  apply PiLp.ext
  intro i
  rw [run_append,hd,run_append,place_run,hv,multiplex_block]
  rfl

theorem signal (n a m u q : ℕ) (g : Bits (n+a) → Bits m) (P : Circuit (n+a+m+u))
    (hp : ∀ x, run P (ket (join (join x (zeros m)) (zeros u))) =
      ket (join (join x (g x)) (zeros u))) (D : Circuit (m+q)) :
    let t := a + scratch m u q
    ∃ (A : Circuit (n+t+a)) (U : Bits a → UnitaryOn (n+t)),
      A.length ≤ 2*a + 2*P.length + D.length ∧ run A = multiplex (flat (n+t) a) U ∧
      ∀ (x : Bits n) (i : Bits a),
        split (flat n t) (U i (ket (join x (zeros t)))) (zeros t) =
          (run D (ket (join (g (join x i)) (zeros q))) (join (g (join x i)) (zeros q))) • ket x := by
  intro t
  let r := scratch m u q
  let e := data n a r
  let E := place (evaluator (m:=m) (u:=u) (q:=q) e) P
  let F := place (flag (m:=m) (u:=u) (q:=q) e) D
  let l := flat (n+t) a
  obtain ⟨c,hc,h⟩ := copy (addr n a r)
  let v := c ++ place l E
  let W := fun i => (copyOp (addr n a r) i).trans (run E)
  refine ⟨v ++ place l F ++ dagger v,fun i => (W i).trans ((run F).trans (W i).symm),
    ?_,sandwich c _ h E F,?_⟩
  · rw [List.length_append,dagger_cost,List.length_append,place_length]
    unfold v F E
    simp only [List.length_append, place_length]
    omega
  · intro x i
    have hw (x : Bits n) : W i (ket (join x (zeros t))) =
        ket (record (u:=u) (q:=q) e (join x i) (g (join x i))) := by
      change run E (copyOp (addr n a r) i (ket (join x (zeros (a+r))))) = _
      rw [copy_input, ← data_pack]
      exact compute_entry e P (join x i) _ (hp _)
    apply PiLp.ext
    intro y
    change (W i).symm (run F (W i (ket (join x (zeros t))))) (join y (zeros t)) = _
    rw [ket_conjugate (W i) (run F) _ _ _ _ (hw x) (hw y)]
    unfold F
    rw [flag_entry]
    have hi : join y i = join x i ↔ y = x := by simp [join]
    by_cases hy : y = x
    · subst y; simp [ket]
    · simp [hi,hy,ket]

def cost (_n a d K : ℕ) : ℕ := 2*a + 500*K + 1000020*(d+1)^3

theorem compile {X I : Type} [Encoding X] [Encoding I] {d K : ℕ}
    (f : X × I → C d) (hf : HasCost f K)
    (q : ℕ) (hq : q ≤ 1000000*(d+1)^3)
    (D : Circuit (width (C d)+q)) (hD : D.length ≤ 1000000*(d+1)^3)
    (hs : ∀ z : C d, ‖cv z‖ ≤ 1 →
      run D (ket (join (code z) (zeros q))) (join (code z) (zeros q)) = cv z / 2) :
    ∃ t, 0 < t ∧ t ≤ cost (width X) (width I) d K ∧
      ∃ (A : Circuit (width X+t+width I)) (U : Bits (width I) → UnitaryOn (width X+t)),
        A.length ≤ cost (width X) (width I) d K ∧
        run A = multiplex (flat (width X+t) (width I)) U ∧
        ∀ x i, ‖cv (f (x,i))‖ ≤ 1 →
          split (flat (width X) t)
            (U (code i) (ExactThree.ket (pack (flat (width X) t) (ExactThree.zeroBits t) (code x))))
            (ExactThree.zeroBits t) = (cv (f (x,i))/2) • ExactThree.ket (code x) := by
  obtain ⟨k,hk,B,hB⟩ := hf
  obtain ⟨u,hu,p,hp⟩ := FanInTwo.lower B
  obtain ⟨P,hP,h⟩ := Bennett.xor_on_registers p
  have hh (x : Bits (width (X × I))) :
      run P (ket (join (join x (zeros (width (C d)))) (zeros u))) =
      ket (join (join x (p.eval x)) (zeros u)) := by
    simpa only [zeros, Bool.false_xor] using h x (zeros _)
  obtain ⟨A,U,hc,he,hf⟩ := signal (width X) (width I) (width (C d)) u q p.eval P hh D
  have hw : width (C d) = 2*d+4+(2*d+4) := rfl
  have hpow : d+1 ≤ (d+1)^3 := Nat.le_self_pow (by decide) _
  refine ⟨width I + scratch (width (C d)) u q, by unfold scratch; omega, ?_, A,U,?_,he,?_⟩
  · unfold cost scratch
    omega
  · unfold cost
    omega
  · intro x i hx
    have hg : p.eval (join (code x) (code i)) = code (f (x,i)) := by
      have hjoin : join (code x) (code i) = code (x,i) := (code_pair x i).symm
      rw [hjoin,hp]
      exact hB _
    have h0 := hf (code x) (code i)
    rw [hg] at h0
    rw [hs _ hx] at h0
    exact h0

theorem prepare {X I : Type} [Encoding X] [Encoding I] {d K : ℕ}
    (f : X × I → C d) (hf : HasCost f K) :
    ∃ t, 0 < t ∧ t ≤ cost (width X) (width I) d K ∧
      ∃ (A : Circuit (width X+t+width I)) (U : Bits (width I) → UnitaryOn (width X+t)),
        A.length ≤ cost (width X) (width I) d K ∧
        run A = multiplex (flat (width X+t) (width I)) U ∧
        ∀ x i, ‖cv (f (x,i))‖ ≤ 1 →
          split (flat (width X) t)
            (U (code i) (ExactThree.ket (pack (flat (width X) t) (ExactThree.zeroBits t) (code x))))
            (ExactThree.zeroBits t) = (cv (f (x,i))/2) • ExactThree.ket (code x) := by
  obtain ⟨q,hq,D,hD,hs⟩ := DyadicFlag.prepare d
  exact compile f hf q hq D hD fun z hz => (hs z hz (code z) (zeros q)).2 rfl rfl

end FourierSchur.GridFlag

end
end

-- Sign Post Phase
section

/-! # Lemma 5.4. Computing a Boolean phase and cleaning its workspace

Use each input bit directly, independently of the implicit ordering
chosen by the Boolean encoding of a function space.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPostPhase
open Model NandCompiler BitCircuit

variable {m s u : ℕ} {X : Type}

def readWire (m : ℕ) : Wires (width (Bits m)) m :=
  fun i => ((loc (Fin m) (width Bool)).symm i).1

theorem read_bits (x : Bits m) : x ∘ readWire m = code x := by
  funext i
  rfl

theorem program (a : X → Bits m) (b : X → Bool) (h : RoutingCircuit.From a b s) :
    ∃ t, t ≤ 16*s ∧ ∃ p : Program m 1 t, ∀ x, p.eval (a x) 0 = b x := by
  obtain ⟨f,⟨v,hv,d,hd⟩,hf⟩ := h
  obtain ⟨t,ht,p,hp⟩ := FanInTwo.lower d
  refine ⟨t,ht.trans (Nat.mul_le_mul_left _ hv),FanInTwo.rewire (readWire m) p,?_⟩
  intro x
  rw [FanInTwo.rewire_eval, read_bits, hp, hd, hf]
  rfl

theorem phase_with_room (a : X → Bits m) (b : X → Bool) (h : RoutingCircuit.From a b s)
    (hu : 16*s + 1 ≤ u) :
    ∃ c : Circuit (m+u), c.length ≤ 384*s + 3 ∧ ∀ x,
      run c (clean m u (ket (a x))) = (if b x then (-1:ℂ) else 1) • clean m u (ket (a x)) := by
  obtain ⟨t,ht,p,hp⟩ := program a b h
  let z : Wires 1 (m+u) := fun _ => right m u ⟨0,by omega⟩
  let w : Wires t (m+u) := fun i => right m u ⟨i.val+1,by omega⟩
  have hz : Function.Injective z := fun i j _ => Subsingleton.elim _ _
  have hw : Function.Injective w := by
    intro i j h
    have e : i.val + 1 = j.val + 1 := congrArg Fin.val (right_inj m u h)
    exact Fin.ext (by omega)
  have hzw : Apart z w := by
    intro i j h
    have e : 0 = j.val + 1 := congrArg Fin.val (right_inj m u h)
    omega
  obtain ⟨c,hc,ec⟩ := Bennett.compile_at p (left m u) z w hz hw
    (fun i _ => separate _ _ i _) (fun i _ => separate _ _ i _) hzw
  let g := DyadicFlag.signGate (z 0) true (-1) (by simp)
  refine ⟨c ++ [g] ++ dagger c,?_,?_⟩
  · rw [List.length_append,List.length_append,dagger_cost,List.length_singleton]
    omega
  intro x
  let v := join (a x) (zeros u)
  have hv : ZeroOn w v := fun i => join_right _ _ _
  have ha : v ∘ left m u = a x := funext fun i => join_left _ _ i
  have hf : v (z 0) = false := join_right _ _ _
  obtain ⟨y,hy,ey,_⟩ := ec v hv
  have hb := ey 0
  rw [hf,ha,hp,Bool.false_xor] at hb
  have hg : run [g] (ket y) = (if b x then (-1:ℂ) else 1) • ket y := by
    change g.act (ket y) = _
    unfold g
    rw [DyadicFlag.sign_on,hb]
  rw [clean_ket, run_append, run_append, hy, hg, map_smul,
    ← hy, run_dagger, LinearIsometryEquiv.symm_apply_apply]

theorem phase (a : X → Bits m) (b : X → Bool) (h : RoutingCircuit.From a b s) :
    ∃ u : ℕ, u ≤ 16*s + 1 ∧ ∃ c : Circuit (m+u), c.length ≤ 384*s + 3 ∧ ∀ x,
      run c (clean m u (ket (a x))) = (if b x then (-1:ℂ) else 1) • clean m u (ket (a x)) :=
  ⟨_,le_rfl,phase_with_room a b h le_rfl⟩

end FourierSchur.SignPostPhase

end
end

-- Capacity Routing
section

/-! A.5. Retrieving carriers across scales and clearing the original
payload register. Only fixed addresses are used in the disassembly. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.CapacityOrder FourierSchur.CapacityCircuit
open FourierSchur.StableRouting FourierSchur.RoutingRecord FourierSchur.PrefixCircuit
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
namespace FourierSchur.CapacityRouting

variable {m b : ℕ}

theorem unique_scale (n k : ℕ) (h : Primitives.inBin (2^k) n = true) :
    Nat.clog 2 n = k := by
  simp only [Primitives.inBin,decide_eq_true_eq] at h
  apply le_antisymm ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h.2)
  by_contra! he
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) he
  rw [pow_succ] at ht
  have ht' := Nat.le_pow_clog (by decide : 1 < 2) n
  omega

theorem scale_bound (hm : 0 < m) (k : Fin (scales m)) : 2^k.val ≤ 2*m := by
  have hk : k.val ≤ Nat.clog 2 m := Nat.le_of_lt_succ k.isLt
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans ?_
  by_cases h : m = 1
  · simp [h]
  rw [← Primitives.width_pow]
  exact (Primitives.width_clog_lt m (by omega)).le

def readToken (z : Token m b) : Bool × Word b :=
  (!(ofLex z).1, (ofLex (ofLex (ofLex z).2).2).2)

def channel (x : Layout m b) (i : Fin m) (k : ℕ) :=
  readToken (stream (2^k) x i.val)

theorem read_cost (m b : ℕ) : HasCost (fun z : Token m b => readToken z) 1 := by
  have a := asPair Bool (Index m ×ₗ (Index m ×ₗ Word b))
  have f := (HasCost.fst _ _).comp a
  have d := (asPair _ _).comp ((HasCost.snd _ _).comp a)
  have e := (asPair _ _).comp ((HasCost.snd _ _).comp d)
  exact (BitArithmetic.gate (fun v _ => !v) f f).pair ((HasCost.snd _ _).comp e)

theorem channel_cost (i : Fin m) (b : ℕ) :
    From (prior (m := m) (b := b)) (fun x => take (scales m) (channel x i)) (scales m*1) := by
  apply From.tab
  intro k
  have hi : i.val < N m := (show i.val < 2*m by omega).trans_le (capacity_le m)
  have h := From.self (prior (m := m) (b := b))
  exact ((h.snd.get k).get ⟨i.val,hi⟩).map (read_cost m b)

theorem recent_hit {A : Type} (x : ℕ → Bool × A) (z a : A) (n : ℕ)
    (h : ∀ k, (x k).1 = true → (x k).2 = a)
    (ha : a = z ∨ ∃ k, k < n ∧ (x k).1 = true) :
    recent z x n = a := by
  induction n with
  | zero =>
    rcases ha with e|⟨k,hk,_⟩
    · exact e.symm
    · omega
  | succ n ih =>
    change update (x n,recent z x n) = a
    by_cases hn : (x n).1 = true
    · simp only [update,hn,if_true,h n hn]
    simp only [update,if_neg hn]
    apply ih
    rcases ha with e|⟨k,hk,he⟩
    · exact Or.inl e
    · have hne : k ≠ n := fun e => hn (e ▸ he)
      exact Or.inr ⟨k,by omega,he⟩

theorem recover (x : Layout m b) (i : Fin m) :
    recent 0 (channel x i) (scales m) = (packed x i).2 := by
  apply recent_hit
  · intro k h
    simp only [channel,stream,dif_pos i.isLt,readToken,token,ofLex_toLex,
      Bool.not_not] at h ⊢
    simp [h]
  · by_cases hi : i ∈ Set.range x.addr
    · obtain ⟨⟨j,p⟩,e⟩ := hi
      subst i
      have hp := p.isLt
      have hn := length_le x j
      obtain ⟨he,hk⟩ := Primitives.assigned_bin (x.len j) m (by omega) hn
      have hp' : p.val < 2^Nat.clog 2 (x.len j) :=
        hp.trans_le (Nat.le_pow_clog (by decide) _)
      refine Or.inr ⟨Nat.clog 2 (x.len j),Nat.lt_succ_of_le hk,?_⟩
      simp only [channel,stream,dif_pos (x.addr ⟨j,p⟩).isLt,readToken,
        token,ofLex_toLex,Bool.not_not]
      change active _ false (packed x (x.addr ⟨j,p⟩)) = true
      rw [packed_entry]
      simp [active,entry,idx_val _ (show x.len j ≤ 2*m by omega),
        idx_val _ (show p.val ≤ 2*m by omega),he,hp']
    · exact Or.inl (by rw [packed_blank _ _ hi]; rfl)

def collectCost (m b : ℕ) := scales m*1+(2+scales m*(b*3))

theorem get_payload (i : Fin m) (b : ℕ) :
    From (prior (m := m) (b := b)) (fun x => (packed x i).2) (collectCost m b) := by
  have hc := accumulate (scales m) update (0 : Word b) (PrefixCircuit.update_cost _)
  rw [word_width] at hc
  have h := (channel_cost i b).trans (hc.restrict (fun x => channel x i))
  have g := h.get ⟨scales m,by omega⟩
  have e : (fun x : Layout m b => (packed x i).2) =
      fun x => recent 0 (channel x i) (scales m) := funext (fun x => (recover x i).symm)
  rw [e]
  exact g

theorem restore (m b : ℕ) :
    From (routing (m := m) (b := b)) packed (scales m * reverseCost m b + m*collectCost m b) := by
  refine (unsort_cost m b).trans ?_
  apply From.tab
  intro i
  have h := (From.self (prior (m := m) (b := b))).fst.get i
  exact (h.pair (get_payload i b)).weaken (by omega)

theorem assigned (x : Layout m b) (j : Fin m) (hj : 0 < x.len j) :
    ∃ k : Fin (scales m), eligible x (2^k.val) j = true ∧
      (∀ l : Fin (scales m), eligible x (2^l.val) j = true → l = k) ∧
      rank x (2^k.val) j < 2*m / 2^k.val ∧
      ∀ p, p < 2^k.val →
        output (2^k.val) x (rank x (2^k.val) j * 2^k.val + p) = slot x j p := by
  obtain ⟨he,hk⟩ := Primitives.assigned_bin (x.len j) m hj (length_le x j)
  let k : Fin (scales m) := ⟨Nat.clog 2 (x.len j),Nat.lt_succ_of_le hk⟩
  have hu := scale_bound (hj.trans_le (length_le x j)) k
  have h : eligible x (2^k.val) j = true := he
  exact ⟨k,h,fun l hl => Fin.ext (unique_scale _ _ hl).symm,
    (routed x j h (pow_pos (by decide) _) hu).1,fun p hp => (routed x j h hp hu).2⟩

theorem rank_strict (x : Layout m b) {u : ℕ} {i j : Fin m}
    (hi : eligible x u i = true) (hij : i < j) :
    rank x u i < rank x u j := by
  apply Finset.sum_lt_sum
  · intro l _
    by_cases h : eligible x u l = true ∧ l < i
    · rw [if_pos h,if_pos (And.intro h.1 (h.2.trans hij))]
    · rw [if_neg h]
      exact Nat.zero_le _
  · exact ⟨i,Finset.mem_univ i,by simp [hi,hij]⟩

theorem vacant (x : Layout m b) (u r : ℕ)
    (hr : slots x u * u ≤ r) (hr' : r < N m) :
    (ofLex (output u x r)).1 = true := by
  let f : Token m b → ℕ := fun t => if (ofLex t).1 then 0 else 1
  have he : (∑ i ∈ Finset.range (N m), f (stream u x i)) = slots x u * u := by
    rw [stream_sum x u f (by intro y hy; simp [f,hy]),slots,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : eligible x u i = true <;> simp [h,f,slot]
  let y := output u x r
  have h := (Primitives.sorter_prefix (Nat.clog 2 (2*m)) (stream u x) y r hr').mp le_rfl
  by_contra hn
  have h₁ : Primitives.lowCount (N m) (stream u x) y ≤
      ∑ i ∈ Finset.range (N m),f (stream u x i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : stream u x i ≤ y
    · have hk : ¬(ofLex (stream u x i)).1 = true := by
        intro hs
        have hy : (ofLex y).1 = false := Bool.eq_false_of_not_eq_true hn
        exact (not_lt.mpr h) (Prod.Lex.lt_iff.mpr (Or.inl (by rw [hy,hs]; exact Bool.false_lt_true)))
      simp [f,h,hk]
    · rw [if_neg h]
      exact Nat.zero_le _
  exact (Nat.not_lt_of_le ((h₁.trans_eq he).trans hr)) h

end FourierSchur.CapacityRouting

end
end

-- Refine End Cost
section

/-! # Algorithm 4.2, common budget of the two branches -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RefineEnd
open RefineCode BitCircuit Polynomial
open GateBounds (bits)
variable {n d L : ℕ}

def fee (n d h : ℕ) :=
  384 * RefineSort.cost n d h (h+2*bits n) + 384 +
    48 * (width (Data n d)+width (Tab n)+width (Keys n h))

def tariff : Polynomial ℕ :=
  C 384 * ((C 6 * X + C 2) * C 100000000 * (C 5 * X + 1)^5) + C 384 +
    C 48 * (C 8 * X + 1)

theorem fee_le (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    fee n d (4*L) ≤ n*(Nat.clog 2 d)*tariff.eval L := by
  let D := Nat.clog 2 d
  have hD : 1 ≤ D := Nat.clog_pos (by decide) hd
  have hv : Nat.clog 2 n ≤ L := Nat.clog_le_of_le_pow (by omega)
  have hDL := Nat.le_mul_of_pos_left L hD
  have hu : RefineSort.cost n d (4*L) (4*L+2*bits n) ≤
      n*D*((6*L+2)*100000000*(5*L+1)^5) := by
    unfold RefineSort.cost bits
    calc
      _ ≤ n*(D*(6*L+2))*100000000*(5*L+1)^5 := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
          change D + _ + 1 ≤ _
          linarith))) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  have hw : width (Data n d)+width (Tab n)+width (Keys n (4*L)) ≤ n*D*(8*L+1) := by
    simp only [width_function,width_product,Fintype.card_fin]
    change n*(Nat.clog 2 n+Nat.clog 2 n+D)+n*(Nat.clog 2 n+Nat.clog 2 n)+
      n*Nat.clog 2 (2^(4*L)) ≤ _
    rw [Nat.clog_pow 2 (4*L) (by decide),← mul_add,← mul_add,mul_assoc]
    apply Nat.mul_le_mul_left
    linarith
  have hnD : 1 ≤ n*D := Nat.mul_pos (by omega) hD
  unfold fee tariff
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_one,eval_pow]
  change _ ≤ n*D*_
  linarith only [hu,hw,hnD]

end FourierSchur.RefineEnd

end
end

-- Refine Sort
section

/-! # Algorithm 4.2, route by strip, prefix and column -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RefineSort
open RefineCode BitCircuit RoutingCircuit
open RoutingRecord (asLex lex_compare)
open GateBounds (bits)
variable {n d h : ℕ} {X P : Type} [Encoding P]

abbrev Rank (n d h : ℕ) := Fin d ×ₗ (Fin (2^h) ×ₗ Fin n)

theorem rank_compare (n d h : ℕ) : Compare (Rank n d h) (fee n d h) := by
  have u := lex_compare (fin_compare d) (lex_compare (fin_compare (2^h)) (fin_compare n))
  rw [Nat.clog_pow 2 h (by decide)] at u
  exact u

theorem width_rank (n d h : ℕ) : width (Rank n d h) = bits d+(h+bits n) := by
  change bits d+(Nat.clog 2 (2^h)+bits n) = _
  rw [Nat.clog_pow 2 h (by decide)]

def input (A : X → Sites n d) (q : X → Keys n h) (p : X → Fin n → P) :=
  fun x => ((A x).letter,(A x).col,q x,p x)

theorem layout (A : X → Sites n d) (q : X → Keys n h) (p : X → Fin n → P) :
    From (input A q p) (fun x => (p x,priority (A x) (q x))) 0 := by
  have u := From.self (input A q p)
  refine u.snd.snd.snd.pair (From.wires ?_)
  intro i
  exact ((u.fst.get i).pair (((u.snd.snd.fst.get i).pair
    (u.snd.fst.get i)).map (asLex _ _))).map (asLex _ _)

theorem reverse_if (rev : Bool) (A : X → Sites n d) (q : X → Keys n h)
    (p : X → Fin n → P) :
    From (input A q p) (fun x => p x ∘
      (if rev then (order (A x) (q x)).symm else order (A x) (q x)))
      (cost n d h (width P)) := by
  by_cases hex : Nonempty X ∧ 2 ≤ n
  case neg =>
    have he : (fun x => p x ∘
        (if rev then (order (A x) (q x)).symm else order (A x) (q x))) = p := by
      funext x i
      have hn : n < 2 := Nat.lt_of_not_ge (fun h => hex ⟨⟨x⟩,h⟩)
      exact congrArg (p x) (Fin.ext (by omega))
    rw [he]
    exact (From.self (input A q p)).snd.snd.snd.weaken (Nat.zero_le _)
  obtain ⟨⟨x⟩,hn⟩ := hex
  have hn₀ : 0 < n := by omega
  let i : Fin n := ⟨0,hn₀⟩
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero d := ⟨by have := ((A x).letter i).isLt; omega⟩
  let _ : Inhabited P := ⟨p x i⟩
  have h₀ := layout A q p
  have hc := rank_compare n d h
  let a := fun x => priority (A x) (q x)
  have hb := double_bill hn d h (width P)
  cases rev with
  | false =>
    have r := pass hn₀ hc a p
    rw [width_rank] at r
    refine (h₀.trans r).weaken ?_
    rw [zero_add]
    exact le_trans (Nat.le_add_right _ _) hb
  | true =>
    have r := undo hn₀ hc a p
    rw [width_rank] at r
    refine (h₀.trans r).weaken ?_
    rw [zero_add]
    exact hb

theorem sort (A : X → Sites n d) (q : X → Keys n h) (p : X → Fin n → P) :
    From (fun x => ((A x).letter,(A x).col,q x,p x))
      (fun x => p x ∘ order (A x) (q x)) (cost n d h (width P)) :=
  reverse_if false A q p

theorem unsort (A : X → Sites n d) (q : X → Keys n h) (p : X → Fin n → P) :
    From (fun x => ((A x).letter,(A x).col,q x,p x))
      (fun x => p x ∘ (order (A x) (q x)).symm) (cost n d h (width P)) :=
  reverse_if true A q p

end FourierSchur.RefineSort

end
end
