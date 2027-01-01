import FourierSchur.HarmonicAnalysis.HaarActionPin
import FourierSchur.HarmonicAnalysis.HaarGramBound
import FourierSchur.HarmonicAnalysis.Oscillator

-- Haar Trajectory Test
section

/-! Appendix H.3. Crude tests on the *evolved* vector, retaining the whole
seed register. A field consumes a slot in the quadrature string. A data
entry commutes past the entire string and is bounded on the common graph
domain. In particular no norm of an unbounded field on the full Hilbert
space is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse Finset
open scoped InnerProductSpace Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r n N h d : ℕ} {B T M : ℝ}

def Good (B : ℝ) (N : ℕ) (M : ℝ) (x : Multi (Fin n) (W k l g r)) : Prop :=
  ∀ j ≤ N, ∀ a : Fin j → Coordinate g r,
    ‖diag (Fin n) (chain k l a) x‖ ≤ B^j * M

variable {x : Multi (Fin n) (W k l g r)}

theorem Good.norm (hx : Good B N M x) : ‖x‖ ≤ M := by
  have ha := hx 0 (Nat.zero_le _) Fin.elim0
  rw [chain_zero,pow_zero,one_mul] at ha
  exact ha

theorem Good.restrict (hx : Good B N M x) (hd : d ≤ N) :
    Good B d M x :=
  fun j hj => hx j (hj.trans hd)

theorem Good.mono (hx : Good B N M x) {M' : ℝ} (hb : 0 ≤ B) (hm : M ≤ M') :
    Good B N M' x :=
  fun j hj a => (hx j hj a).trans (mul_le_mul_of_nonneg_left hm (pow_nonneg hb _))

theorem Good.zero (hb : 0 ≤ B) (hm : 0 ≤ M) :
    Good (k:=k) (l:=l) (g:=g) (r:=r) (n:=n) B N M 0 := by
  intro j _ a
  rw [map_zero,norm_zero]
  positivity

theorem Good.scale (hx : Good B N M x) (c : ℂ) :
    Good B N (‖c‖*M) (c • x) := by
  intro j hj a
  rw [map_smul,norm_smul_inner (H:=Multi (Fin n) (W k l g r)),mul_left_comm (B^j) ‖c‖ M]
  exact mul_le_mul_of_nonneg_left (hx j hj a) (norm_nonneg _)

theorem Good.smul (hx : Good B N M x) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Good B N M (c • x) := by
  intro j hj a
  rw [map_smul,norm_smul_inner (H:=Multi (Fin n) (W k l g r))]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hx j hj a)

theorem Good.sum {I : Type*} [Fintype I] (f : I → Multi (Fin n) (W k l g r))
    (hf : ∀ i, Good B N M (f i)) :
    Good B N (Fintype.card I * M) (∑ i, f i) := by
  intro j hj a
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => hf i j hj a)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]

theorem Good.mean {I : Type*} [Fintype I] [Nonempty I]
    (f : I → Multi (Fin n) (W k l g r)) (hf : ∀ i, Good B N M (f i)) :
    Good B N M ((Fintype.card I : ℂ)⁻¹ • ∑ i, f i) := by
  have h := (Good.sum f hf).scale (Fintype.card I : ℂ)⁻¹
  rw [norm_inv,Complex.norm_natCast,inv_mul_cancel_left₀
    (show (Fintype.card I : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)] at h
  exact h

theorem good_run [NeZero g] [NeZero r]
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (hB : 2*N + h*(N*(3*((g*r:ℕ):ℝ))*T) ≤ B) :
    Good (k:=k) (l:=l) (g:=g) (r:=r) (n:=D.n) B N 1
      (WithLp.toLp 2 fun z => prior k l p t h
        ((family k l g r).incl (OpenProduct.physical dual D ψ z))) := by
  have hb : 0 ≤ B := le_trans (by positivity) hB
  intro j hj a
  rw [mul_one]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2 _ (diag _ _ _)]
  calc
    _ ≤ ∑ z, (B^j * ‖OpenProduct.physical dual D ψ z‖)^2 := by
      refine sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [diag_apply,PiLp.toLp_apply,prior_apply,OpenProduct.physical,initial_norm]
      exact (crude_signed p t hk hl ha hT ht _ hj a).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hB _) (norm_nonneg _))
    _ = _ := by simp only [mul_pow,← mul_sum,physical_energy D dual ψ hψ,mul_one]

/-- Right multiplication by a quadrature appends one coordinate, without
any commutation or appeal to boundedness. -/
theorem chain_append (k l : ℕ) (a : Fin d → Coordinate g r) (b : Coordinate g r) :
    ∃ c : Fin (d+1) → Coordinate g r, chain k l a * physicalX k l b = chain k l c := by
  induction d with
  | zero =>
    refine ⟨fun _ => b,?_⟩
    rw [chain_zero,one_mul,chain_cons,chain_zero,mul_one]
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih (a ∘ Fin.succ)
    refine ⟨Fin.cons (a 0) c,?_⟩
    have he : (Fin.cons (a 0) c : Fin (d+2) → Coordinate g r) ∘ Fin.succ = c := by
      funext i
      simp
    rw [chain_cons, mul_assoc, hc,chain_cons k l (Fin.cons (a 0) c),Fin.cons_zero,he]

theorem Good.coordinate (hx : Good B (N+1) M x) (b : Coordinate g r) :
    Good B N (B*M) (diag (Fin n) (physicalX k l b) x) := by
  intro j hj a
  obtain ⟨c,hc⟩ := chain_append k l a b
  have he : diag (Fin n) (chain k l a) (diag (Fin n) (physicalX k l b) x) =
      diag (Fin n) (chain k l c) x := by
    rw [← hc] <;> rfl
  rw [he,← mul_assoc (B^j) B M,← pow_succ B j]
  exact hx _ (Nat.succ_le_succ hj) c

theorem field_entry_cases (k l g r : ℕ) (q b u : Bool) (i j : Alphabet g r) :
    (family k l g r).lift (xPacket k l g r q b u i j) = 0 ∨
    ∃ a : Coordinate g r, (family k l g r).lift (xPacket k l g r q b u i j) =
      physicalX k l a := by
  by_cases h : blockOK false b (i.1,j.1) ∧ i.2.1 = j.2.1
  · right
    refine ⟨(q,b,HaarQuadrature.mode u b j.2.1 i.2.2 j.2.2),?_⟩
    apply congrArg (family k l g r).lift
    apply Subtype.ext
    change fieldForm k l g r q b u i j = _
    rw [fieldForm,Matrix.of_apply,if_pos h,coord_val]
    rfl
  · left
    rw [← map_zero (family k l g r).lift]
    apply congrArg (family k l g r).lift
    apply Subtype.ext
    change fieldForm k l g r q b u i j = 0
    rw [fieldForm,Matrix.of_apply,if_neg h]

theorem Good.field (hx : Good B (N+1) M x) (hb : 0 ≤ B)
    (q b u : Bool) (i j : Alphabet g r) :
    Good B N (B*M) (diag (Fin n) ((family k l g r).lift (xPacket k l g r q b u i j)) x) := by
  rcases field_entry_cases k l g r q b u i j with he|⟨a,he⟩
  · rw [he]
    have hm := (norm_nonneg _).trans hx.norm
    have hz : diag (Fin n) (0 : Module.End ℂ (W k l g r)) x = 0 := by
      apply PiLp.ext
      intro z
      rfl
    intro d _ a
    rw [hz,map_zero,norm_zero]
    positivity
  · rw [he]
    exact hx.coordinate a

theorem data_chain_commute (k l : ℕ) (dual w : Bool) (i j : Alphabet g r)
    (a : Fin d → Coordinate g r) :
    Commute ((family k l g r).lift (dPacket k l g r dual w i j)) (chain k l a) := by
  rw [chain_lift]
  apply Commute.map
  apply Subtype.ext
  change dataForm k l g r dual w i j * (chainPoly k l a).val =
    (chainPoly k l a).val * dataForm k l g r dual w i j
  rw [chain_val,dataForm,Matrix.of_apply,← (product_map _ _).1,map_one,mul_one]
  exact independent_map _ _

theorem data_entry_bound [NeZero g] [NeZero r] (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (dual w : Bool) (i j : Alphabet g r) (v : W k l g r) :
    ‖(family k l g r).lift (dPacket k l g r dual w i j) v‖ ≤ 3*((g*r:ℕ):ℝ) * ‖v‖ := by
  apply graph_bound
  intro y
  change ‖dataForm k l g r dual w i j y‖ ≤ _
  rw [data_entry,← (product_map _ _).1,map_one,mul_one]
  apply (map_bound _ _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ r)
  have hn : (HaarPair.length k l w:ℝ) ≤ ((g*r:ℕ):ℝ)*r := by
    cases w
    · exact_mod_cast hk
    · exact_mod_cast hl
  have hh := (HaarPair.sectors k l (2*(g*r)) (g*r) w).full hr hn (w && dual)
  have he := block_entry (by positivity) hh.2.1 (letterIndex i) (letterIndex j)
  simpa only [Complex.ofReal_natCast,Haar.wordMatrix,Matrix.transpose_apply,Matrix.of_apply] using
    reduce_scale (H:=States k l g r) he hr

theorem Good.data [NeZero g] [NeZero r] (hx : Good B (N+1) M x)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hb : 3*((g*r:ℕ):ℝ) ≤ B)
    (dual w : Bool) (i j : Alphabet g r) :
    Good B N (B*M) (diag (Fin n) ((family k l g r).lift (dPacket k l g r dual w i j)) x) := by
  let A := (family k l g r).lift (dPacket k l g r dual w i j)
  have hB : 0 ≤ B := le_trans (by positivity) hb
  have ha : HaarFlow.Bounded (E:=W k l g r) B A := by
    intro v
    exact (data_entry_bound hk hl dual w i j v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  intro d hd a
  have he : diag (Fin n) (chain k l a) (diag (Fin n) A x) =
      diag (Fin n) A (diag (Fin n) (chain k l a) x) := by
    apply PiLp.ext
    intro z
    exact DFunLike.congr_fun (data_chain_commute k l dual w i j a).eq.symm (x z)
  rw [he]
  apply (replicate_bound (Fin n) A hB ha _).trans
  rw [mul_left_comm (B^d) B M]
  exact mul_le_mul_of_nonneg_left (hx d (by omega) a) hB

theorem data_pair (k l : ℕ) (dual w : Bool) (i j : Alphabet g r) (x y : W k l g r) :
    ⟪(family k l g r).lift (dPacket k l g r dual w i j) x,y⟫_ℂ =
    ⟪x,(family k l g r).lift (dPacket k l g r dual w j i) y⟫_ℂ := by
  apply Family.lift_adj
  exact fun a b => (AdjointPair.data (k:=k) (l:=l) dual w j i a b).symm

theorem field_pair (k l : ℕ) (q b u : Bool) (i j : Alphabet g r) (x y : W k l g r) :
    ⟪(family k l g r).lift (xPacket k l g r q b u i j) x,y⟫_ℂ =
    ⟪x,(family k l g r).lift (xPacket k l g r q (!b) u j i) y⟫_ℂ := by
  apply Family.lift_adj
  exact fun a c => (AdjointPair.field (k:=k) (l:=l) q b u j i a c).symm

theorem data_diag_inner (k l : ℕ) (dual w : Bool) (i j : Alphabet g r)
    (x y : Multi (Fin n) (W k l g r)) :
    ⟪diag (Fin n) ((family k l g r).lift (dPacket k l g r dual w i j)) x,y⟫_ℂ =
    ⟪x,diag (Fin n) ((family k l g r).lift (dPacket k l g r dual w j i)) y⟫_ℂ := by
  simp only [PiLp.inner_apply,diag_apply,data_pair]

theorem field_diag_inner (k l : ℕ) (q b u : Bool) (i j : Alphabet g r)
    (x y : Multi (Fin n) (W k l g r)) :
    ⟪diag (Fin n) ((family k l g r).lift (xPacket k l g r q b u i j)) x,y⟫_ℂ =
    ⟪x,diag (Fin n) ((family k l g r).lift (xPacket k l g r q (!b) u j i)) y⟫_ℂ := by
  simp only [PiLp.inner_apply,diag_apply,field_pair]

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Actual Trace
section

/-! Appendix H.3. The trace of the pulled-back action on the open identity
column is the inverse physical prefix applied to the trace on the evolved
state. The equality precedes taking the norm, seed by seed. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse Finset

variable {k l g r : ℕ} (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)

theorem trace_conjugate {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (incl : Register k l g r →ₗᵢ[ℂ] U) (P : U ≃ₗᵢ[ℂ] U)
    (A : HaarAction.Mat g r U) (z : Fin D.n) :
    HaarAction.trace g r D.n U (seedLift g r D.n U (applyAll g r P (act A))
      (HaarAction.L incl dual D ψ 1)) z =
    P.symm (A.trace (P (incl (OpenProduct.physical dual D ψ z)))) := by
  rw [HaarAction.trace_apply,Matrix.trace,LinearMap.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  change P.symm (∑ j, A i j (P (incl ((1 : Form k l g r) j i
      (OpenProduct.physical dual D ψ z))))) =
    P.symm (A i i (P (incl (OpenProduct.physical dual D ψ z))))
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [Matrix.one_apply_eq,Module.End.one_apply]
  · intro j _ hj
    have hzero : incl 0 = 0 := incl.toLinearMap.map_zero
    rw [Matrix.one_apply_ne hj,LinearMap.zero_apply,hzero,map_zero,map_zero]

theorem trace_conjugate_norm {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (incl : Register k l g r →ₗᵢ[ℂ] U) (P : U ≃ₗᵢ[ℂ] U)
    (A : HaarAction.Mat g r U) :
    ‖HaarAction.trace g r D.n U (seedLift g r D.n U (applyAll g r P (act A))
      (HaarAction.L incl dual D ψ 1))‖ =
    ‖diag (Fin D.n) A.trace (WithLp.toLp 2 fun z => P (incl (OpenProduct.physical dual D ψ z)))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2 _ (HaarAction.trace _ _ _ _ _),
    PiLp.norm_sq_eq_of_L2 _ (diag _ _ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [trace_conjugate,LinearIsometryEquiv.norm_map]
  rfl

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

theorem actual_trace (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ)
    (A : Lifted k l g r) (z : Fin D.n) :
    HaarAction.trace g r D.n (W k l g r)
      (seedLift g r D.n (W k l g r) (applyAll g r (prior k l p t h) (act A))
        (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ 1)) z =
    (prior k l p t h).symm (A.trace
      (Pulse.run p t ((family k l g r).incl (OpenProduct.physical dual D ψ z)) h)) := by
  rw [← prior_apply]
  exact trace_conjugate (k:=k) (l:=l) (g:=g) (r:=r) (U:=W k l g r)
    dual D ψ (family k l g r).incl (prior k l p t h) A z

theorem actual_trace_norm (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ)
    (A : Lifted k l g r) :
    ‖HaarAction.trace g r D.n (W k l g r)
      (seedLift g r D.n (W k l g r) (applyAll g r (prior k l p t h) (act A))
        (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ 1))‖ =
    ‖diag (Fin D.n) A.trace (WithLp.toLp 2 fun z =>
      Pulse.run p t ((family k l g r).incl (OpenProduct.physical dual D ψ z)) h)‖ := by
  have e := trace_conjugate_norm (k:=k) (l:=l) (g:=g) (r:=r) (U:=W k l g r)
    dual D ψ (family k l g r).incl (prior k l p t h) A
  simp only [prior_apply] at e
  exact e

end FourierSchur.HaarDynamics

end
end

-- Haar Final Control
section

/-! # H.3. Column estimates on the common physical domain

Take the supremum over a single leading numerical contraction. Consecutive
numerical factors combine, independently of how often a product was
pinched. At each genuine letter only two alphabet indices are summed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow Finset
open scoped Classical InnerProductSpace
variable {k l g r n J j : ℕ} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {B C M : ℝ}

theorem numerical_entry (D : Numerical g r) (i j : Alphabet g r) :
    ‖D.matrix i j‖ ≤ 1 := by
  let x : Alphabet g r → ℂ := fun a => if j = a then 1 else 0
  have hx : HaarTrace.energy x = 1 := by
    unfold HaarTrace.energy
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [x]
    · intro a _ ha
      simp [x,Ne.symm ha]
  have he : D.run x i = D.matrix i j := by simp [Numerical.run,x]
  apply le_of_sq_le_sq _ zero_le_one
  rw [← he,one_pow]
  exact (single_le_sum (f:=fun a => ‖D.run x a‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans ((D.run_bound x).trans_eq hx)

abbrev scalarOp (n : ℕ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (A : Numerical g r) := HaarAction.act n (HaarAction.num U A)

theorem scalar_append (n : ℕ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (A D : Numerical g r) :
    scalarOp n U (A.append D) = scalarOp n U A * scalarOp n U D := by
  unfold scalarOp
  rw [← map_mul]
  apply congrArg (HaarAction.act n)
  apply Matrix.ext
  intro i j
  simp only [HaarAction.num,Matrix.of_apply,Numerical.append_matrix,Matrix.mul_apply,
    sum_smul,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul]
  exact sum_congr rfl fun a _ => by rw [mul_comm (A.matrix i a)]

theorem scalar_unit (g r n : ℕ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    scalarOp n U (Numerical.unit g r) = 1 := by
  have he : HaarAction.num U (Numerical.unit g r) = 1 := by
    apply Matrix.ext
    intro i j
    by_cases he : i = j <;>
      simp [HaarAction.num,Numerical.unit_matrix,Matrix.one_apply,he]
  rw [scalarOp,he,map_one]

def Across (P : U ≃ₗᵢ[ℂ] U) (Q : ℕ → ℝ → Multi (Fin n) U → Prop)
    (j : ℕ) (M : ℝ) (x : HaarAction.Space g r n U) :=
  ∀ (D : Numerical g r) i a, Q j M (slice P i a (scalarOp n U D x))

variable {P : U ≃ₗᵢ[ℂ] U} {Q : ℕ → ℝ → Multi (Fin n) U → Prop}
  {x : HaarAction.Space g r n U}

theorem Across.entry (hx : Across P Q j M x) (i a : Alphabet g r) :
    Q j M (slice P i a x) := by
  have h := hx (Numerical.unit g r) i a
  rwa [scalar_unit,Module.End.one_apply] at h

theorem Across.scalar (hx : Across P Q j M x) (A : Numerical g r) :
    Across P Q j M (scalarOp n U A x) := by
  intro D i a
  rw [← Module.End.mul_apply,← scalar_append]
  exact hx _ _ _

structure Stable (Q : ℕ → ℝ → Multi (Fin n) U → Prop) : Prop where
  mono : ∀ {j M M' x}, Q j M x → M ≤ M' → Q j M' x
  scale : ∀ {j M x} {z : ℂ}, Q j M x → ‖z‖ ≤ 1 → Q j M (z • x)
  sum : ∀ {j M} {I : Type} [Fintype I] (f : I → Multi (Fin n) U),
    (∀ i, Q j M (f i)) → Q j (Fintype.card I * M) (∑ i, f i)
  mean : ∀ {j M} {I : Type} [Fintype I] [Nonempty I] (f : I → Multi (Fin n) U),
    (∀ i, Q j M (f i)) → Q j M ((Fintype.card I : ℂ)⁻¹ • ∑ i, f i)

theorem Stable.average (hs : Stable Q) (f : Signs g → HaarAction.Space g r n U)
    (hf : ∀ i, Across P Q j M (f i)) :
    Across P Q j M ((Fintype.card (Signs g):ℂ)⁻¹ • ∑ i, f i) := by
  intro D a b
  rw [map_smul,map_sum,map_smul,map_sum]
  exact hs.mean _ (fun i => hf i D a b)

theorem Stable.action (hs : Stable Q) (A : HaarAction.Mat g r U)
    (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C)
    (hA : ∀ i a {y}, Q (j+1) M y → Q j (B*M) (diag (Fin n) (A i a) y))
    (hm : 0 ≤ M) (hx : Across P Q (j+1) M x) :
    Across P Q j (C*M) (seedLift g r n U (applyAll g r P (act A)) x) := by
  intro D i a
  rw [scalarOp,slice_num]
  refine hs.mono (hs.sum (M:=(Fintype.card (Alphabet g r):ℝ)*(B*M)) _
    fun b => hs.scale ?_ (numerical_entry D i b)) ?_
  · rw [slice_pulled]
    exact hs.sum _ fun c => hA b c (hx.entry c a)
  · rw [← mul_assoc,← sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hm

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

abbrev TestVec (k l g r n : ℕ) := Multi (Fin n) (W k l g r)

def DualGood (B : ℝ) (J j : ℕ) (M : ℝ) (x : TestVec k l g r n) : Prop :=
  ∀ (Y : ℝ) (y : TestVec k l g r n), Good B (J-j) Y y → ‖⟪y,x⟫_ℂ‖ ≤ Y * M

theorem stable_good (hb : 0 ≤ B) :
    Stable (Good (k:=k) (l:=l) (g:=g) (r:=r) (n:=n) B) := {
  mono hx hm := hx.mono hb hm
  scale hx hz := hx.smul hz
  sum := fun f hf => Good.sum f hf
  mean := fun f hf => Good.mean f hf
  }

theorem stable_dual (B : ℝ) (J : ℕ) :
    Stable (DualGood (k:=k) (l:=l) (g:=g) (r:=r) (n:=n) B J) := {
  mono hx hm Y y hy := (hx Y y hy).trans
    (mul_le_mul_of_nonneg_left hm ((norm_nonneg _).trans hy.norm))
  scale hx hz Y y hy := by
    rw [inner_smul_right (𝕜:=ℂ) (E:=TestVec k l g r n),norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hx Y y hy)
  sum := by
    intro j M I _ f hf Y y hy
    rw [inner_sum]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun i _ => hf i Y y hy)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
  mean := by
    intro j M I _ _ f hf Y y hy
    rw [inner_smul_right (𝕜:=ℂ) (E:=TestVec k l g r n),inner_sum,norm_mul,norm_inv,Complex.norm_natCast,
      inv_mul_le_iff₀ (show 0 < (Fintype.card I:ℝ) by exact_mod_cast Fintype.card_pos)]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun i _ => hf i Y y hy)).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
  }

theorem DualGood.pull {x : TestVec k l g r n} (hx : DualGood B J (j+1) M x)
    (hj : j < J) (A A' : Module.End ℂ (W k l g r))
    (hA : ∀ y z : TestVec k l g r n, ⟪diag (Fin n) A' y,z⟫_ℂ = ⟪y,diag (Fin n) A z⟫_ℂ)
    (hp : ∀ {Y} {y : TestVec k l g r n}, Good B (J-(j+1)+1) Y y →
      Good B (J-(j+1)) (B*Y) (diag (Fin n) A' y)) :
    DualGood B J j (B*M) (diag (Fin n) A x) := by
  intro Y y hy
  rw [← hA,mul_left_comm Y B,← mul_assoc B Y M]
  exact hx (B*Y) _ (hp (hy.restrict (by omega)))

variable [NeZero g] [NeZero r]
variable (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ)

theorem stable_control
    (Q : ℕ → ℝ → TestVec k l g r D.n → Prop) (hs : Stable Q)
    (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C)
    (hd : ∀ {j M x}, j < J → Q (j+1) M x → ∀ w i a,
      Q j (B*M) (diag (Fin D.n) ((family k l g r).lift (dPacket k l g r dual w i a)) x))
    (hf : ∀ {j M x}, j < J → Q (j+1) M x → ∀ q b u i a,
      Q j (B*M) (diag (Fin D.n) ((family k l g r).lift (xPacket k l g r q b u i a)) x)) :
    Control (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) J C
      (Across (g:=g) (r:=r) (prior k l p t h) Q) := {
  scalar hx A := hx.scalar A
  mean f hf' := hs.average f hf'
  data hj hm hx w := hs.action (up (family k l g r) (dPacket k l g r dual w))
    hc (fun i a _ hy => hd hj hy w i a) hm hx
  field hj hm hx q b u := hs.action (up (family k l g r) (xPacket k l g r q b u))
    hc (fun i a _ hy => hf hj hy q b u i a) hm hx
  }

theorem strong_control (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (hb : 3*((g*r:ℕ):ℝ) ≤ B) (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C) :
    Control (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) J C
      (Across (g:=g) (r:=r) (prior k l p t h) (Good (k:=k) (l:=l) (g:=g) (r:=r) B)) := by
  have hb₀ : 0 ≤ B := le_trans (by positivity) hb
  exact stable_control (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h _
    (stable_good hb₀) hc (fun _ hx w i a => hx.data hk hl hb dual w i a)
    (fun _ hx q b u i a => hx.field hb₀ q b u i a)

theorem dual_control (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (hb : 3*((g*r:ℕ):ℝ) ≤ B) (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C) :
    Testing (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) J C
      (Across (g:=g) (r:=r) (prior k l p t h) (DualGood (k:=k) (l:=l) (g:=g) (r:=r) B J)) := by
  have hb₀ : 0 ≤ B := le_trans (by positivity) hb
  refine ⟨stable_control (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h _
    (stable_dual B J) hc ?_ ?_,?_,?_,?_⟩
  · intro j M x hj hx w i a
    exact hx.pull hj _ _ (data_diag_inner k l dual w a i)
      (fun hy => hy.data hk hl hb dual w a i)
  · intro j M x hj hx q b u i a
    have he := field_diag_inner (g:=g) (r:=r) (n:=D.n) k l q (!b) u a i
    rw [Bool.not_not] at he
    exact hx.pull hj _ _ he (fun hy => hy.field hb₀ q (!b) u a i)
  · intro j M x hM A i a Y y hy
    apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul hy.norm ((slice_bound _ _ _ _).trans
      ((HaarAction.num_bound D.n A x).trans hM)) (norm_nonneg _) ((norm_nonneg _).trans hy.norm)
  · intro j M M' x y hx hy A i a Y z hz
    rw [map_add,map_add,inner_add_right,mul_add Y M M']
    exact (norm_add_le _ _).trans (add_le_add (hx A i a Y z hz) (hy A i a Y z hz))
  · intro j M M' x hx hm A i a
    exact (stable_dual (k:=k) (l:=l) (g:=g) (r:=r) (n:=D.n) B J).mono (hx A i a) hm

end FourierSchur.HaarDynamics

end
end

-- Haar Final Weak
section

/-! # H.3. The weak error for an actual trace

The exact trace supplies the bra. The right-hand factors are replaced in
the ket with its original seed and column indices intact. The powers in
the two estimates use the same degree and the very same physical prefix.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow HaarFinalParam Finset
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r n d m h u L c : ℕ} {B C R v δ T a : ℝ}

theorem trace_pair (P : W k l g r ≃ₗᵢ[ℂ] W k l g r)
    {x y : HaarAction.Space g r n (W k l g r)} {M M' : ℝ}
    (hx : Across P (Good (k:=k) (l:=l) (g:=g) (r:=r) B) d M x)
    (hy : Across P (DualGood (k:=k) (l:=l) (g:=g) (r:=r) B d) 0 M' y) :
    ‖⟪HaarAction.trace g r n (W k l g r) x,HaarAction.trace g r n (W k l g r) y⟫_ℂ‖ ≤
      (2*((g*r:ℕ):ℝ))^2 * M * M' := by
  have hinner {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
      (V : U ≃ₗᵢ[ℂ] U) (a b : Multi (Fin n) U) :
      ⟪repeatU (Fin n) V a,repeatU (Fin n) V b⟫_ℂ = ⟪a,b⟫_ℂ := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    exact sum_congr rfl fun i _ => V.inner_map_map (a i) (b i)
  rw [← hinner (U:=W k l g r) P,slice_trace,slice_trace]
  have h₁ := Good.sum (fun i => slice P i i x) fun i => hx.entry i i
  have h₂ := (stable_dual (k:=k) (l:=l) (g:=g) (r:=r) (n:=n) B d).sum
    (j:=0) (M:=M') (fun i => slice P i i y) (fun i => hy.entry i i)
  refine (h₂ _ _ h₁).trans_eq ?_
  rw [alphabet_card]
  ring

/-- The weak estimate is tested on the exact trace itself. It does not
refer to any mixed sequence of independently conjugated factors. -/
def weak_pair (L c : ℕ) (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ) : Prop :=
  ∀ Y : Formula dual k l g r, Y.degree ≤ 2*L → Y.exposed ≤ 1 →
  ∀ P : Poly dual k l g r,
    Matched (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      dual (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) (cut L c) (radius L c^2) (2*radius L c^2)
      (factor g (crude g r)^h * err (cut L c) g r (radius L c)) Y.degree Y.exposed
      (pulled (g:=g) (r:=r) (U:=W k l g r) D.n (prior k l p t h) Y.lift) P →
    let J := evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ
    let tr := HaarAction.trace g r D.n (W k l g r)
    let X := pulled (g:=g) (r:=r) (U:=W k l g r) D.n (prior k l p t h) Y.lift
    ‖⟪tr (X (J 1)),tr (X (J 1)) - tr (J (P.value (cut L c)))⟫_ℂ‖ ≤ 1

variable [NeZero g] [NeZero r]
theorem initial_across (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (hT : 0 ≤ T)
    (ht : ∀ i < h, |t i| ≤ T)
    (hB : 2*d + h*(d*(3*((g*r:ℕ):ℝ))*T) ≤ B) :
    Across (g:=g) (r:=r) (n:=D.n) (U:=W k l g r) (prior k l p t h)
      (Good (k:=k) (l:=l) (g:=g) (r:=r) B) d 1
      (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ 1) := by
  intro A i j
  rw [scalarOp,evaluateOn,slice_start]
  exact (good_run (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t hk hl hψ
    (fun i hi => (hp i hi).phase) hT ht hB).smul (numerical_entry A i j)

theorem weak_trace (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (hT : 0 ≤ T)
    (ht : ∀ i < h, |t i| ≤ T)
    (hb : 3*((g*r:ℕ):ℝ) ≤ B)
    (hB : 2*((2*d:ℕ):ℝ) + h*(((2*d:ℕ):ℝ)*(3*((g*r:ℕ):ℝ))*T) ≤ B)
    (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C) (hC : 1 ≤ C)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hgv : g*v ≤ C)
    {X : Module.End ℂ (HaarAction.Space g r D.n (W k l g r))}
    {S : Poly dual k l g r}
    (hm : Matched (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      dual (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) m R v δ d u X S) :
    let J := evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ
    let tr := HaarAction.trace g r D.n (W k l g r)
    ‖⟪tr (X (J 1)),tr (X (J 1)) - tr (J (S.value m))⟫_ℂ‖ ≤
      (2*((g*r:ℕ):ℝ))^2 * (C^d)^2 * d * δ := by
  have hmean : SignAverage (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ) :=
    HaarAction.pinch_mean (k:=k) (l:=l) (g:=g) (r:=r) (W:=W k l g r)
      (family k l g r).incl dual D ψ
  have hi := initial_across (k:=k) (l:=l) (g:=g) (r:=r) (d:=2*d) dual D ψ p t
    hk hl hψ hp hT ht hB
  rw [two_mul d] at hi
  have hs := strong_control (k:=k) (l:=l) (g:=g) (r:=r) (J:=d+d) dual D ψ p t h hk hl hb hc
  have hw := dual_control (k:=k) (l:=l) (g:=g) (r:=r) (J:=d) dual D ψ p t h hk hl hb hc
  have hx := hm.propagate hmean hs (zero_le_one.trans hC) (n:=d) le_rfl zero_le_one hi
  have hy := hm.difference hmean hw hC hR hv hd hgv
  intro J tr
  rw [← map_sub]
  refine (trace_pair (k:=k) (l:=l) (g:=g) (r:=r) (prior k l p t h) hx hy).trans_eq ?_
  ring

theorem actual_weak (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c)
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c) :
    weak_pair L c dual D ψ p t h := by
  intro Y hd _ S hm
  have hT := (duration_range hL c).1.le
  obtain ⟨hC,hgv,hc⟩ := loss_bounds g r h Y.degree (ρ:=radius L c) hT
  have hf : 0 ≤ factor g (crude g r) := by unfold factor crude; positivity
  have hδ := mul_nonneg (pow_nonneg hf h)
    (err_nonneg (cut L c) g r (one_le_radius hL c))
  exact (weak_trace (k:=k) (l:=l) (g:=g) (r:=r) (d:=Y.degree) dual D ψ p t hk hk' hψ hp hT ht
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    hc hC (sq_nonneg _) (by positivity) hδ hgv hm).trans
    (weak_bound hL ha hl hs hh (by omega))

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Moment
section

/-! # H.3. From weak error bounds per trace to both physical moments

The state retains the seed. In the bracket, the innermost Hamiltonian
is specified separately so that the empty list gives length one.
-/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow HaarFinalParam
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r L c h d u : ℕ} {a : ℝ} {dual : Bool}
    {D : Haar.Design (g*r)} {ψ : States k l g r} {p : ℕ → Pulse g r} {t : ℕ → ℝ}

/-- Physical seed amplitudes, with a common signed pulse sequence. -/
def pulseState (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ) : Multi (Fin D.n) (W k l g r) :=
  WithLp.toLp 2 fun z =>
    Pulse.run p t ((family k l g r).incl (OpenProduct.physical dual D ψ z)) h

def onSeed {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {n : ℕ} (x : Multi (Fin n) U) : Module.End ℂ U →ₗ[ℂ] Multi (Fin n) U where
  toFun B := diag (Fin n) B x
  map_add' B C := by ext i; rfl
  map_smul' z B := by ext i; rfl

theorem seed_sum_bound {U I : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Fintype I] {n : ℕ} {A B : ℝ} (x : Multi (Fin n) U) (T : Module.End ℂ U)
    (P : I → Module.End ℂ U) (z : I → ℂ)
    (he : T = ∑ i, z i • P i) (hz : (∑ i, ‖z i‖) ≤ A)
    (hb : 0 ≤ B) (hp : ∀ i, ‖diag (Fin n) (P i) x‖ ≤ B) :
    ‖diag (Fin n) T x‖ ≤ A * B := by
  change ‖onSeed x T‖ ≤ _
  rw [he,map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hz hb)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (hp i) (norm_nonneg _)

variable [NeZero g] [NeZero r]

/-- A bound for any of the expansions in H.3, with its measured
absolute coefficient sum and the number of exposed data factors. -/
theorem sum_physical {A : ℝ} {B : HaarExpand.WEnd k l g r}
    (hL : 240 ≤ L) (hh : h ≤ cap L c)
    (hR : FullRegime (cut L c) D) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hw : weak_pair L c dual D ψ p t h) (hd : d ≤ 2*L) (hu : u ≤ 1)
    (hexp : HaarExpand.OnDomain (k:=k) (l:=l) (g:=g) (r:=r) dual d u A B) :
    ‖diag (Fin D.n) B (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤
      A * (2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^d * (g:ℝ)^u) + 1) := by
  have hi := seed_initial (k:=k) (l:=l) (g:=g) (r:=r) (U:=W k l g r)
    dual D ψ (family k l g r).incl hR hk hl hψ (one_le_radius hL c) (radius_bound hL c)
  have hstage := actual_approximation (k:=k) (l:=l) (g:=g) (r:=r)
    dual D ψ p t hR hk hl hψ (one_le_radius hL c) (radius_bound hL c) hp
    (duration_range hL c).1.le ht (small_time hL hh)
  have hv : 1 ≤ 2*radius L c^2 := by
    linarith [show 1 ≤ radius L c^2 from one_le_pow₀ (one_le_radius hL c)]
  obtain ⟨I,hI,Ys,z,heq,hz,hall⟩ := hexp
  refine seed_sum_bound (U:=W k l g r) (n:=D.n) (I:=I)
    (B:=2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^d * (g:ℝ)^u) + 1)
    (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h) B
    (fun i => (Ys i).lift.trace) z heq hz
    (add_nonneg (mul_nonneg (by positivity) (mul_nonneg
      (pow_nonneg (zero_le_one.trans hv) d) (by positivity))) zero_le_one) ?_
  intro i
  let Y := Ys i
  obtain ⟨hy,hy'⟩ := hall i
  obtain ⟨P,hP⟩ := matched_physical (k:=k) (l:=l) (g:=g) (r:=r) D ψ p t h hstage Y
  have he := hw Y (hy.trans hd) (hy'.trans hu) P hP
  have hb := hP.norm_of_weak_le (U:=Multi (Fin D.n) (W k l g r))
    (T:=HaarAction.trace g r D.n (W k l g r)) (e:=1)
    hi hv zero_le_one hy hy' (by rw [one_pow]; exact he)
  exact (actual_trace_norm (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h Y.lift).symm.trans_le hb

theorem bracket_moment (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c)
    (hR : FullRegime (cut L c) D) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hw : weak_pair L c dual D ψ p t h)
    (ps : List (Pulse g r)) (q : Pulse g r) (hq : HaarExpand.Allowed dual q)
    (hps : ∀ q' ∈ ps, HaarExpand.Allowed dual q') (hj : ps.length+1 ≤ L+1) :
    ‖diag (Fin D.n) (HaarExpand.bracketList k l ps q)
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤
      Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^(ps.length+1) := by
  exact (sum_physical (k:=k) (l:=l) (g:=g) (r:=r) (d:=ps.length+2) (u:=1)
    hL hh hR hk hl hψ hp ht hw (by omega) le_rfl
    (HaarExpand.list_expansion k l ps q hq hps)).trans
    (bracket_sum hL ha hs (by omega) hj)

theorem even_moment (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c)
    (hR : FullRegime (cut L c) D) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hw : weak_pair L c dual D ψ p t h) (q : Pulse g r) (hq : HaarExpand.Allowed dual q) :
    let x := pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l q)
    let T := (family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l q)
    let M := Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L
    ‖diag (Fin D.n) (Z^(2*L)).trace x‖ ≤ M ∧
    ‖diag (Fin D.n) (T^(2*L)).trace x‖ ≤ M := by
  obtain ⟨hz,ht'⟩ := even_sum hL ha hs
  constructor
  · exact (sum_physical (k:=k) (l:=l) (g:=g) (r:=r) (d:=2*L) (u:=0)
      hL hh hR hk hl hψ hp ht hw le_rfl (by decide)
      (HaarExpand.z_expansion hq k l (2*L))).trans hz
  · exact (sum_physical (k:=k) (l:=l) (g:=g) (r:=r) (d:=2*L) (u:=0)
      hL hh hR hk hl hψ hp ht hw le_rfl (by decide)
      (HaarExpand.t_expansion hq k l (2*L))).trans ht'

end FourierSchur.HaarDynamics

end
end
