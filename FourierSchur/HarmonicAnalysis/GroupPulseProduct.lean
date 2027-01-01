import FourierSchur.HarmonicAnalysis.HaarFinalTraceGroup
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.HarmonicAnalysis.HermiteState

-- Group Pulse Product
section

/-! # Finite products of the physical group evolutions

Differentiate the product on the common invariant domain, retaining
the domain topology in the difference quotients. Uniqueness for the
skew generator identifies this product with the actual pulse (7.4).
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

section Product
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {A B : Module.End ℂ E} {T : I → Module.End ℂ E}

theorem forward_deriv (G : Flow A) {f : ℝ → E} (h : ∀ t, HasDerivAt f (B (f t)) t)
    (hc : ∀ t, Commute B (op G t)) (t : ℝ) :
    HasDerivAt (fun s => G.U s (f s)) ((A+B) (G.U t (f t))) t := by
  have hv : HasDerivAt (fun s => f (-s)) (-(B (f t))) (-t) := by
    simpa only [Function.comp_def,neg_smul,one_smul,neg_neg] using!
      (h (-(-t))).scomp (-t) (hasDerivAt_id' (-t)).neg
  have ht : HasDerivAt (fun s => G.U s (f s))
      (-(G.U t (-(B (f t)) - A (f t)))) t := by
    simpa only [Function.comp_def,neg_smul,one_smul,neg_neg] using!
      (HaarDynamics.moving G hv).scomp t (hasDerivAt_id' t).neg
  have he : B (G.U t (f t)) = G.U t (B (f t)) := DFunLike.congr_fun (hc t).eq _
  rw [LinearMap.add_apply,G.commute,he]
  simpa only [map_sub,map_neg,neg_sub,sub_neg_eq_add] using ht

theorem flows_commute (G : Flow A) (H : Flow B) (s t : ℝ)
    (hc : Commute A (op H t)) : Commute (op G s) (op H t) := by
  apply LinearMap.ext
  intro x
  have he : (fun u => G.U u (H.U t x)) = fun u => H.U t (G.U u x) := by
    apply solution_unique (A:=A) (HaarDynamics.skew G)
    · intro u
      rw [G.commute]
      exact G.deriv _ _
    · intro u
      have h : A (H.U t (G.U u x)) = H.U t (A (G.U u x)) := DFunLike.congr_fun hc.eq _
      rw [h,G.commute]
      exact ((H.U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        u (G.deriv x u)
    · rw [G.zero,G.zero]
  exact congrFun he s

def groupProduct (R : I → E ≃ₗᵢ[ℂ] E) : List I → E ≃ₗᵢ[ℂ] E
  | [] => LinearIsometryEquiv.refl ℂ E
  | i :: is => (groupProduct R is).trans (R i)

omit [IsScalarTower ℝ ℂ E] in
theorem groupProduct_zero (G : ∀ i, Flow (T i)) (is : List I) (x : E) :
    groupProduct (fun i => (G i).U 0) is x = x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (G i).U 0 (groupProduct _ is x) = x
    rw [(G i).zero,ih]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem list_sum_commute (A : Module.End ℂ E) (h : ∀ i, Commute (T i) A) (is : List I) :
    Commute (is.map T).sum A := by
  induction is with
  | nil => exact Commute.zero_left _
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons]
    exact (h i).add_left ih

theorem groupProduct_deriv (G : ∀ i, Flow (T i))
    (hc : ∀ i j t, Commute (T i) (op (G j) t)) (is : List I) (x : E) (t : ℝ) :
    HasDerivAt (fun s => groupProduct (fun i => (G i).U s) is x)
      ((is.map T).sum (groupProduct (fun i => (G i).U t) is x)) t := by
  induction is generalizing t with
  | nil => exact hasDerivAt_const t x
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons]
    exact forward_deriv (G i) ih (fun s => list_sum_commute _ (fun j => hc j i s) _) t

theorem groupProduct_eq [Fintype I] (G : ∀ i, Flow (T i))
    (hc : ∀ i j t, Commute (T i) (op (G j) t)) (H : Flow A) (h : ∑ i, T i = A)
    (x : E) (t : ℝ) :
    groupProduct (fun i => (G i).U t) univ.toList x = H.U t x := by
  have he : (fun s => groupProduct (fun i => (G i).U s) univ.toList x) = fun s => H.U s x := by
    apply solution_unique (A:=A) (HaarDynamics.skew H)
    · intro s
      have hd := groupProduct_deriv G hc univ.toList x s
      rwa [Finset.sum_map_toList,h] at hd
    · intro s
      rw [H.commute]
      exact H.deriv _ _
    · rw [groupProduct_zero G,H.zero]
  exact congrFun he t

end Product

theorem blockFlow_commute (k l : ℕ) (p : Pulse g r) (a d : Fin g) (s t : ℝ) :
    Commute (op (blockFlow k l p a) s) (op (blockFlow k l p d) t) :=
  flows_commute _ _ s t (generator_blockFlow k l p a d t)

theorem physical_factorization (p : Pulse g r) (t : ℝ) (x : W k l g r) :
    groupProduct (fun a => (blockFlow k l p a).U t) univ.toList x = (p.groupH k l).U t x :=
  groupProduct_eq (blockFlow k l p) (generator_blockFlow k l p) (p.groupH k l)
    (blockGenerator_sum k l p) x t

end FourierSchur.HaarTail

end
end

-- Pulse Coordinate Compressed
section

/-! # Algorithm 7.2. The full group generator in the 2r-letter coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCoordinate
open HaarLoops HaarPulse Pulse HaarTail FockDomain HaarTrace Finset
open scoped Classical TensorProduct Matrix.Norms.L2Operator
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g r k l : ℕ}

theorem read_data (q : Bool) (u : Point g r) (A : Op H) (v : Domain H g r) :
    read q u (dataMap H g r A v) = A (read q u v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,hv,hw,map_add,map_add]
  | tmul x b =>
    obtain ⟨w,rfl⟩ := (ontoDomain _).surjective b
    change read q u (TensorProduct.map A.toLinearMap LinearMap.id
      (x ⊗ₜ[ℂ] ontoDomain _ w)) = _
    rw [TensorProduct.map_tmul,LinearMap.id_apply,read_tmul,read_tmul,map_smul]
    rfl

theorem outside_group (a : Fin g) (i : Alphabet g r)
    (h : i ∉ Set.range (letter r a)) : i.2.1 ≠ a := by
  intro he
  apply h
  refine ⟨finProdFinEquiv (i.1,i.2.2),?_⟩
  simp only [letter,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,← he]

theorem group_sum {R : Type} [AddCommMonoid R] (a : Fin g) (f : Alphabet g r → R)
    (hf : ∀ i, i.2.1 ≠ a → f i = 0) :
    ∑ i, f i = ∑ i : Fin (2*r), f (letter r a i) :=
  (Fintype.sum_of_injective _ (letter r a).injective _ f
    (fun i hi => hf i (outside_group a i hi)) (fun _ => rfl)).symm

def slot (r : ℕ) (a : Fin g) (i : Fin (2*r)) := letterIndex (letter r a i)

theorem compressed (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    blockH k l p a = ∑ i : Fin (2*r), ∑ j : Fin (2*r),
      dataMap _ g r (p.inBasis k l (slot r a i) (slot r a j)) *
        p.Z k l (slot r a i) (slot r a j) := by
  rw [blockH_projected,Collective.J,← (HaarExpand.alphabet g r).sum_comp]
  simp_rw [← (HaarExpand.alphabet g r).sum_comp (g:=fun j => _ * _)]
  simp only [Equiv.symm_apply_apply,groupProjection,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [group_sum a _ (by
    intro i hi
    simp [hi])]
  apply sum_congr rfl
  intro i _
  rw [group_sum a _ (by
    intro j hj
    simp [hj])]
  apply sum_congr rfl
  intro j _
  simp only [show ∀ i : Fin (2*r), (letter r a i).2.1 = a from fun _ => rfl,if_true,
    one_mul,mul_one]
  rfl

def blockAction (k l : ℕ) (p : Pulse g r) (a : Fin g) (u : Point g r) :
    Op (States k l g r) :=
  (-Complex.I) • ∑ i : Fin (2*r), ∑ j : Fin (2*r),
    block p a u i j • p.inBasis k l (slot r a i) (slot r a j)

theorem continuous_action (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Continuous (blockAction k l p a) := by
  unfold blockAction
  refine Continuous.const_smul (g:=fun u : Point g r => ∑ i, ∑ j,
    block p a u i j • p.inBasis k l (slot r a i) (slot r a j)) ?_ (-Complex.I)
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((block_continuous p a).matrix_elem i j).smul continuous_const

theorem read_blockOp (p : Pulse g r) (a : Fin g) (u : Point g r) (v : D k l g r) :
    read p.momentum u ((blockOp k l p a).val v) =
      blockAction k l p a u (read p.momentum u v) := by
  change read p.momentum u ((-Complex.I) • blockH k l p a v) = _
  rw [compressed,map_smul]
  simp only [LinearMap.sum_apply,Module.End.mul_apply,map_sum,read_data,blockAction,
    smul_apply,_root_.sum_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [slot,slot,read_Z,map_smul]
  rfl

end FourierSchur.PulseCoordinate

end
end

-- Group Pulse Guard
section

/-! # Algorithm 7.2. Skip precisely the groups with more than b² letters

Each factor is controlled by its own group flag. For every joint
pattern of length flags, the resulting pulse equals the product with
time zero on flagged groups and the original time on all other groups.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

theorem blockFlag_apply (k l : ℕ) (p : Pulse g r) (b : ℕ) (a d : Fin g) (t : ℝ)
    (x : W k l g r) :
    tooLong k l p b a ((blockFlow k l p d).U t x) =
      (blockFlow k l p d).U t (tooLong k l p b a x) :=
  DFunLike.congr_fun (flag_blockFlow k l p b a d t).eq x

def guardedBlock (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) :
    W k l g r ≃ₗᵢ[ℂ] W k l g r where
  toLinearMap := guarded (tooLong k l p b a) ((blockFlow k l p a).U t)
  invFun := guarded (tooLong k l p b a) ((blockFlow k l p a).U (-t))
  left_inv := (tooLong_flag k l p b a).guarded_inverse (blockFlag_apply k l p b a a t)
    _ (cancel (blockFlow k l p a) t)
  right_inv := (tooLong_flag k l p b a).guarded_inverse (blockFlag_apply k l p b a a (-t))
    _ (fun x => by rw [← Flow.add,add_neg_cancel,Flow.zero])
  norm_map' := (tooLong_flag k l p b a).guarded_norm (blockFlag_apply k l p b a a t)

theorem guardedBlock_apply (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (x : W k l g r) :
    guardedBlock k l p b t a x =
      (blockFlow k l p a).U t (x - tooLong k l p b a x) + tooLong k l p b a x := rfl

theorem guardedBlock_branches (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (x : W k l g r) :
    (tooLong k l p b a x = 0 → guardedBlock k l p b t a x = (blockFlow k l p a).U t x) ∧
    (tooLong k l p b a x = x → guardedBlock k l p b t a x = x) := by
  constructor <;> intro h <;> simp [guardedBlock_apply,h]

theorem guardedBlock_flag (p : Pulse g r) (b : ℕ) (t : ℝ) (a d : Fin g) (x : W k l g r) :
    tooLong k l p b a (guardedBlock k l p b t d x) =
      guardedBlock k l p b t d (tooLong k l p b a x) := by
  have h : tooLong k l p b a (tooLong k l p b d x) =
      tooLong k l p b d (tooLong k l p b a x) := DFunLike.congr_fun (tooLong_commute k l p b a d).eq x
  rw [guardedBlock_apply,map_add,blockFlag_apply,map_sub,h,guardedBlock_apply]

theorem guardedBlock_commute (p : Pulse g r) (b : ℕ) (s t : ℝ) (a d : Fin g)
    (x : W k l g r) :
    guardedBlock k l p b s a (guardedBlock k l p b t d x) =
      guardedBlock k l p b t d (guardedBlock k l p b s a x) := by
  have h (y : W k l g r) : (blockFlow k l p a).U s (guardedBlock k l p b t d y) =
      guardedBlock k l p b t d ((blockFlow k l p a).U s y) := by
    have hc (z : W k l g r) :
        (blockFlow k l p a).U s ((blockFlow k l p d).U t z) =
          (blockFlow k l p d).U t ((blockFlow k l p a).U s z) :=
      DFunLike.congr_fun (blockFlow_commute k l p a d s t).eq z
    rw [guardedBlock_apply,map_add,hc,map_sub,guardedBlock_apply,blockFlag_apply]
  rw [guardedBlock_apply,guardedBlock_flag,← map_sub,h,← map_add,← guardedBlock_apply]

def groupedPulse (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) :
    W k l g r ≃ₗᵢ[ℂ] W k l g r :=
  groupProduct (guardedBlock k l p b t) univ.toList

theorem groupProduct_flag (p : Pulse g r) (b : ℕ) (t : ℝ) (is : List (Fin g)) (a : Fin g)
    (x : W k l g r) :
    tooLong k l p b a (groupProduct (guardedBlock k l p b t) is x) =
      groupProduct (guardedBlock k l p b t) is (tooLong k l p b a x) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [groupProduct,LinearIsometryEquiv.trans_apply,guardedBlock_flag,ih]

theorem groupedPulse_flag (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (x : W k l g r) :
    tooLong k l p b a (groupedPulse k l p b t x) =
      groupedPulse k l p b t (tooLong k l p b a x) :=
  groupProduct_flag p b t _ a x

theorem groupedPulse_pattern (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r)
    (bad : Fin g → Prop) [DecidablePred bad] (hx : ∀ a, tooLong k l p b a x = if bad a then x else 0) :
    groupedPulse k l p b t x =
      groupProduct (fun a => (blockFlow k l p a).U (if bad a then 0 else t)) univ.toList x := by
  unfold groupedPulse
  induction (univ.toList : List (Fin g)) with
  | nil => rfl
  | cons i is ih =>
    simp only [groupProduct,LinearIsometryEquiv.trans_apply]
    rw [guardedBlock_apply,groupProduct_flag,hx]
    by_cases hi : bad i <;> simp [hi,ih,Flow.zero]

theorem groupedPulse_counts (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r)
    (z : Fin g → ℝ) (n : Fin g → ℕ) (hz : ∀ a, |z a| = (n a:ℝ))
    (hx : ∀ a, groupNumber k l p a x = (z a:ℂ) • x) :
    groupedPulse k l p b t x =
      groupProduct (fun a => (blockFlow k l p a).U (if b^2 < n a then 0 else t)) univ.toList x := by
  refine groupedPulse_pattern p b t x (fun a => b^2 < n a) ?_
  intro a
  have h : tooLong k l p b a x = if (b:ℝ)^2 < |z a| then x else 0 :=
    (sectors k l p a).high_on_eigen (group_self k l p a) (hx a)
  simpa only [hz,← Nat.cast_pow,Nat.cast_lt] using h

theorem kill_kept {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {bad : I → Module.End ℂ U} (hp : ∀ i, Flag (bad i)) (hc : ∀ i j, Commute (bad i) (bad j))
    (is : List I) {i : I} (hi : i ∈ is) (x : U) : bad i (keep bad is x) = 0 := by
  induction is generalizing x with
  | nil => simp at hi
  | cons j is ih =>
    rw [keep,Module.End.mul_apply]
    rcases List.mem_cons.mp hi with h | h
    · subst j
      rw [← Module.End.mul_apply,(keep_commute (hc i) is).eq,Module.End.mul_apply,
        LinearMap.sub_apply,Module.End.one_apply,map_sub,(hp i).idem,sub_self,map_zero]
    · exact ih h _

theorem groupedPulse_good (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r)
    (hx : overflow k l p b x = 0) :
    groupedPulse k l p b t x = (p.groupH k l).U t x := by
  have hz : x = lengthGood k l p b x := sub_eq_zero.mp hx
  have hf (a : Fin g) : tooLong k l p b a x = if False then x else 0 := by
    rw [if_neg not_false,hz]
    exact kill_kept (tooLong_flag k l p b) (tooLong_commute k l p b) _
      (Finset.mem_toList.mpr (mem_univ a)) x
  rw [groupedPulse_pattern p b t x (fun _ => False) hf]
  simpa only [if_neg not_false] using physical_factorization p t x

end FourierSchur.HaarTail

end
end

-- Group Pulse Route
section

/-! # Algorithm 7.2. Routing and the literal length flags

A strict spectral length cut on the full invariant domain is the
lift of the ordinary data flag. After the prescribed basis change,
this flag simply tests the number of positions in the chosen group.
This holds for superpositions, without an eigenvector hypothesis.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

section Spectral
variable {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]

theorem Sectors.read_high {N : Module.End ℂ E} (S : Sectors N) (f : E →ₗ[ℂ] ℂ)
    (d : ℝ) (hf : ∀ x, f (N x) = (d:ℂ) * f x) (B : ℝ) (x : E) :
    f (S.high B x) = if B < |d| then f x else 0 := by
  have hz (z : ℝ) (h : z ≠ d) : f (S.slice z x) = 0 := by
    have he := hf (S.slice z x)
    rw [S.eigen,map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp (show ((z:ℂ)-d)*f (S.slice z x) = 0 by
      rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))
  rw [Sectors.high,LinearMap.sum_apply,map_sum]
  split
  · next hd =>
    conv_rhs => rw [← S.expand x,map_sum]
    exact sum_subset (filter_subset _ _) fun z h₁ h₂ => hz z (fun he =>
      h₂ (mem_filter.mpr ⟨h₁,he.symm ▸ hd⟩))
  · next hd =>
    exact sum_eq_zero fun z h => hz z (fun he => hd (he ▸ (mem_filter.mp h).2))

variable [FiniteDimensional ℂ E]

theorem lift_spectral_flag (F : HaarTrace.Op E →ₐ[ℂ] Module.End ℂ U) (A : HaarTrace.Op E)
    (S : Sectors (restrictMap E A)) (T : Sectors (F A))
    (hp : ∀ x y, ⟪F A x,y⟫_ℂ = ⟪x,F A y⟫_ℂ) (B : ℝ) :
    T.high B = F (LinearMap.toContinuousLinearMap (S.high B)) := by
  let P (z : ℝ) : HaarTrace.Op E := LinearMap.toContinuousLinearMap (S.slice z)
  have he (z : ℝ) : A * P z = (z:ℂ) • P z := by
    apply ContinuousLinearMap.ext
    intro x
    exact S.eigen z x
  have ht : ∑ z ∈ S.levels, P z = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [_root_.sum_apply]
    exact S.expand x
  have htop : ∑ z ∈ S.levels, F (P z) = 1 := by rw [← map_sum,ht,map_one]
  have hproj : LinearMap.toContinuousLinearMap (S.high B) =
      ∑ z ∈ S.levels.filter (fun z => B < |z|), P z := by
    apply ContinuousLinearMap.ext
    intro x
    rw [_root_.sum_apply]
    exact LinearMap.sum_apply _ _ _
  apply LinearMap.ext
  intro x
  have hxe (z : ℝ) : F A (F (P z) x) = (z:ℂ) • F (P z) x := by
    rw [← Module.End.mul_apply,← map_mul,he,map_smul,LinearMap.smul_apply]
  conv_lhs => rw [← (show (1 : Module.End ℂ U) x = x from rfl),← htop,LinearMap.sum_apply,map_sum]
  rw [hproj,map_sum,LinearMap.sum_apply,sum_filter]
  exact sum_congr rfl fun z _ => T.high_on_eigen hp (hxe z)

end Spectral

def routeSectors (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Sectors (restrictMap (States k l g r) (groupData k l p a)) :=
  decompose (restrictMap _) (groupData k l p a) (groupData_self k l p a)

def routeFlag (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) : HaarTrace.Op (States k l g r) :=
  LinearMap.toContinuousLinearMap ((routeSectors k l p a).high ((b:ℝ)^2))

theorem routeFlag_lift (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) :
    tooLong k l p b a = liftData (States k l g r) g r (routeFlag k l p b a) := by
  have h (T : Sectors (groupNumber k l p a)) :
      T.high ((b:ℝ)^2) = liftData (States k l g r) g r (routeFlag k l p b a) := by
    revert T
    rw [← group_lift]
    intro T
    exact lift_spectral_flag (liftData (States k l g r) g r) (groupData k l p a)
      (routeSectors k l p a) T (liftData_pair g r _ (groupData_self k l p a)) ((b:ℝ)^2)
  exact h (sectors k l p a)

def routeRead (p : Pulse g r) (x : PairWords k l g r) : States k l g r →ₗ[ℂ] ℂ where
  toFun v := (routeBasis k l p v).val x
  map_add' u v := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

theorem routeFlag_read (p : Pulse g r) (b : ℕ) (a : Fin g) (v : States k l g r)
    (x : PairWords k l g r) :
    (routeBasis k l p (routeFlag k l p b a v)).val x =
      if b^2 < routeCount p a x then (routeBasis k l p v).val x else 0 := by
  have h := (routeSectors k l p a).read_high (routeRead p x) (signedCount p a x)
    (fun u => routed_count p a u x) ((b:ℝ)^2) v
  simp only [abs_signedCount,← Nat.cast_pow,Nat.cast_lt] at h
  rw [Nat.cast_pow] at h
  exact h

end FourierSchur.HaarTail

end
end

-- Pulse Coordinate Evolution
section

/-! # Algorithm 7.2. Joint coordinate readout of a physical group and its flag
These are exact identities on the invariant domain, for either quadrature
and both word orientations. They do not discard overflow amplitudes.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 340000
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {g r k l : ℕ}

theorem blockFlow_ae (p : Pulse g r) (a : Fin g) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T ((blockFlow k l p a).U t v) u =
      orbit (blockAction k l p a u) t (T v u) := by
  let T := measureBasis (H:=States k l g r) (g:=g) (r:=r) p.momentum
  have h (w : D k l g r) : ∀ᵐ u ∂volume,
      T ((blockOp k l p a).val w) u = blockAction k l p a u (T w u) := by
    change ∀ᵐ u ∂volume, waves p.momentum ((blockOp k l p a).val w) u =
      blockAction k l p a u (waves p.momentum w u)
    filter_upwards [waves_ae p.momentum ((blockOp k l p a).val w),waves_ae p.momentum w]
      with u h₁ h₂
    rw [h₁,h₂,read_blockOp]
  exact represented_flow (H:=States k l g r) (X:=Point g r) (μ:=volume)
    (family k l g r) (blockOp k l p a) (blockFlow k l p a)
    T (continuous_action k l p a) h t v

theorem data_ae {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : Bool) (A : HaarTrace.Op H) (v : (filtration H g r).V) :
    let T := seen (B:=Waves H g r) (filtration H g r) (measureBasis (g:=g) (r:=r) q)
    ∀ᵐ u ∂volume, T (liftData H g r A v) u = A (T v u) := by
  let B : BoundedField (Point g r) H volume :=
    ⟨fun _ => A,aestronglyMeasurable_const,‖A‖,norm_nonneg _,fun _ => le_rfl⟩
  let T := measureBasis (H:=H) (g:=g) (r:=r) q
  let F := filtration H g r
  have h (w : Domain H g r) :
      ContinuousLinearMap.id ℂ (Waves H g r) (T (dataMap H g r A w)) = B.mult (T w) := by
    change waves q (dataMap H g r A w) = B.mult (waves q w)
    apply Lp.ext
    filter_upwards [waves_ae q (dataMap H g r A w),waves_ae q w,B.mult_ae (waves q w)]
      with u h₁ h₂ h₃
    rw [h₁,h₃,h₂,read_data]
  have he : seen F T (liftData H g r A v) = B.mult (seen F T v) :=
    graph_intertwine F T (data_ready g r A).op (ContinuousLinearMap.id ℂ _) B.mult h v
  dsimp only
  rw [he]
  exact B.mult_ae _

theorem length_ae (p : Pulse g r) (a : Fin g) (b : ℕ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T (tooLong k l p b a v) u = routeFlag k l p b a (T v u) := by
  rw [routeFlag_lift]
  exact data_ae (H:=States k l g r) (g:=g) (r:=r) p.momentum (routeFlag k l p b a) v

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Block
section

/-! The actual block generator in (7.4) is real-linear and skew-adjoint
at every point, with arbitrary pulse phase and data orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.SchwartzBounds
open HaarLoops hiding block
open HaarPulse Pulse PulseCoordinate HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r : ℕ} (k l : ℕ) (p : Pulse g r) (a : Fin g)

theorem scalar_add (u v : Point g r) (m : Mode g r) :
    scalar p (u+v) m = scalar p u m + scalar p v m := by
  simp only [scalar,axisEntry,Pi.add_apply,Complex.ofReal_add]
  ring

theorem scalar_real (s : ℝ) (u : Point g r) (m : Mode g r) :
    scalar p (s • u) m = s • scalar p u m := by
  simp only [scalar,axisEntry,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]
  ring

theorem block_add (u v : Point g r) (i j : Fin (2*r)) :
    block p a (u+v) i j = block p a u i j + block p a v i j := by
  simp only [block,Matrix.submatrix_apply,coord,Matrix.of_apply,scalar_add,star_add,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  split_ifs <;> abel

theorem block_real (s : ℝ) (u : Point g r) (i j : Fin (2*r)) :
    block p a (s • u) i j = s • block p a u i j := by
  simp only [block,Matrix.submatrix_apply,coord,Matrix.of_apply,scalar_real,star_smul,
    star_trivial,smul_sum,smul_add]
  apply sum_congr rfl
  intro m _
  split_ifs <;> simp

def generator : Point g r →L[ℝ] Op (States k l g r) where
  toFun := blockAction k l p a
  map_add' u v := by
    simp only [blockAction,block_add,add_smul,sum_add_distrib,smul_add]
  map_smul' s u := by
    simp only [blockAction,block_real,RingHom.id_apply,smul_assoc,smul_sum]
    simp only [smul_comm (-Complex.I) s]
  cont := continuous_action k l p a

theorem sum_skew {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (T : Fin n → Fin n → Op H) (hT : ∀ i j, star (T i j) = T j i) :
    star ((-Complex.I) • ∑ i, ∑ j, A i j • T i j) =
      -((-Complex.I) • ∑ i, ∑ j, A i j • T i j) := by
  have h (i j : Fin n) : star (A i j) = A j i :=
    congrFun (congrFun hA.eq j) i
  rw [star_smul,star_neg,Complex.star_def,Complex.conj_I,neg_neg,neg_smul,neg_neg]
  simp only [star_sum,star_smul,h,hT]
  rw [sum_comm]

theorem generator_star (u : Point g r) :
    star (blockAction k l p a u) = -blockAction k l p a u := by
  exact sum_skew (block p a u) (block_self p a u)
    (fun i j => p.inBasis k l (slot r a i) (slot r a j))
    (fun i j => p.inBasis_star k l _ _)

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Multiplier
section

/-! Exact compatibility of (7.4) with the continuous automorphism on
Schwartz functions in the selected quadrature coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory PulseCoordinate
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

abbrev Test (k l g r : ℕ) := SchwartzMap (Point g r) (States k l g r)

def Represents (q : Bool) (v : W k l g r) (f : Test k l g r) : Prop :=
  ∀ᵐ u ∂volume, basisMap k l g r q v u = f u

def localPulse (k l : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) :
    Test k l g r ≃L[ℂ] Test k l g r :=
  automorphism (generator k l p a) (generator_star k l p a) t

theorem localPulse_at (p : Pulse g r) (a : Fin g) (t : ℝ)
    (f : Test k l g r) (u : Point g r) :
    localPulse k l p a t f u = orbit (blockAction k l p a u) t (f u) := rfl

theorem localPulse_read (p : Pulse g r) (a : Fin g) (t : ℝ)
    {v : W k l g r} {f : Test k l g r} (hf : Represents p.momentum v f) :
    Represents p.momentum ((blockFlow k l p a).U t v) (localPulse k l p a t f) := by
  unfold Represents at hf ⊢
  filter_upwards [blockFlow_ae p a t v,hf] with u hu he
  rw [hu,he,localPulse_at]

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Product
section

/-! Composing the coordinate automorphisms in physical group order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory PulseCoordinate
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

def localProduct (k l : ℕ) (p : Pulse g r) (t : ℝ) :
    List (Fin g) → Test k l g r ≃L[ℂ] Test k l g r
  | [] => ContinuousLinearEquiv.refl ℂ _
  | a :: as => (localProduct k l p t as).trans (localPulse k l p a t)

theorem localProduct_read (p : Pulse g r) (t : ℝ) (as : List (Fin g))
    {v : W k l g r} {f : Test k l g r} (hf : Represents p.momentum v f) :
    Represents p.momentum (groupProduct (fun a => (blockFlow k l p a).U t) as v)
      (localProduct k l p t as f) := by
  induction as with
  | nil => exact hf
  | cons a as ih => exact localPulse_read p a t ih

def inBasis (k l : ℕ) (p : Pulse g r) (t : ℝ) :
    Test k l g r ≃L[ℂ] Test k l g r :=
  localProduct k l p t Finset.univ.toList

theorem inBasis_read (p : Pulse g r) (t : ℝ)
    {v : W k l g r} {f : Test k l g r} (hf : Represents p.momentum v f) :
    Represents p.momentum ((p.groupH k l).U t v) (inBasis k l p t f) := by
  rw [← physical_factorization]
  exact localProduct_read p t _ hf

theorem orbit_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (h : star A = -A) (t : ℝ) (x : H) :
    ‖orbit A t x‖ = ‖x‖ := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  refine ContinuousLinearMap.norm_map_of_mem_unitary (u:=NormedSpace.exp (t • A)) ?_ x
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change star (t • A) = -(t • A)
  rw [star_smul,star_trivial,h,smul_neg]

theorem localProduct_norm (p : Pulse g r) (t : ℝ) (as : List (Fin g))
    (f : Test k l g r) (u : Point g r) :
    ‖localProduct k l p t as f u‖ = ‖f u‖ := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change ‖localPulse k l p a t (localProduct k l p t as f) u‖ = _
    rw [localPulse_at,orbit_norm (generator_star k l p a u),ih]

theorem inBasis_norm (p : Pulse g r) (t : ℝ) (f : Test k l g r) :
    ‖(inBasis k l p t f).toLp 2‖ = ‖f.toLp 2‖ := by
  rw [SchwartzMap.norm_toLp' (by simp) (by simp),SchwartzMap.norm_toLp' (by simp) (by simp)]
  simp only [inBasis,localProduct_norm]

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Pulse
section

/-! Section 7.1 after (7.4). Every physical pulse, in a single common
position representation, acts by a continuous automorphism of the entire
Schwartz space. Momentum pulses use angular Fourier conjugation. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory PulseCoordinate
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

def chooseBasis (k l g r : ℕ) (q : Bool) :=
  switch (Axis g r) (States k l g r) q

def pulse (k l : ℕ) (p : Pulse g r) (t : ℝ) :=
  transport (A:=Axis g r) (V:=States k l g r) p.momentum (inBasis k l p t)

def domain (k l g r : ℕ) : Set (W k l g r) :=
  {v | ∃ f : Test k l g r, Represents false v f}

theorem all_seminorms (p : Pulse g r) (t : ℝ) (f : Test k l g r) (i j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Point g r,
      ‖u‖^i * ‖iteratedFDeriv ℝ j (pulse k l p t f) u‖ ≤ C :=
  (pulse k l p t f).decay i j

theorem domain_dense (k l g r : ℕ) : Dense (domain k l g r) := by
  intro v
  refine closure_mono ?_ ((family k l g r).dense v)
  rintro _ ⟨x,rfl⟩
  exact core_read x

theorem Represents.toLp {q : Bool} {v : W k l g r} {f : Test k l g r}
    (hf : Represents q v f) : basisMap k l g r q v = f.toLp 2 := by
  apply Lp.ext
  filter_upwards [show ∀ᵐ u ∂volume, basisMap k l g r q v u = f u from hf,
    f.coeFn_toLp 2] with u hu he
  exact hu.trans he.symm

def hilbertPulse (k l : ℕ) (p : Pulse g r) (t : ℝ) :=
  unitaryTransport (A:=Axis g r) (V:=States k l g r) p.momentum
    (inBasis k l p t) (inBasis_norm p t)

/-- For each actual pulse every Schwartz representative is propagated by a
continuous Schwartz automorphism, and the entire Schwartz range in L² is invariant. -/
theorem full_schwartz (k l : ℕ) (p : Pulse g r) (t : ℝ) :
    Realization (A:=Axis g r) (V:=States k l g r) p.momentum (inBasis k l p t)
      (pulse k l p t) (hilbertPulse k l p t) := by
  unfold pulse hilbertPulse
  exact transport_realization (A:=Axis g r) (V:=States k l g r) p.momentum
    (inBasis k l p t) (inBasis_norm p t)

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Physical
section

/-! The Schwartz operator and its L² extension intertwine the actual
Fock evolution, in a common position representation for both pulse types. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory PulseCoordinate
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

theorem chooseBasis_iff (q : Bool) (v : W k l g r) (f : Test k l g r) :
    Represents false v f ↔ Represents q v (chooseBasis k l g r q f) := by
  cases q
  · exact Iff.rfl
  · rw [chooseBasis,switch,if_pos rfl]
    exact basis_transform (k:=k) (l:=l) (g:=g) (r:=r) v f

theorem pulse_read (p : Pulse g r) (t : ℝ)
    {v : W k l g r} {f : Test k l g r} (hf : Represents false v f) :
    Represents false ((p.groupH k l).U t v) (pulse k l p t f) := by
  apply (chooseBasis_iff p.momentum _ _).mpr
  unfold chooseBasis
  rw [(full_schwartz k l p t).conjugates f]
  exact inBasis_read p t ((chooseBasis_iff p.momentum _ _).mp hf)

/-- Invariance in both time directions, for either choice of quadrature. -/
theorem preserves_schwartz (p : Pulse g r) (t : ℝ) (v : W k l g r) :
    (p.groupH k l).U t v ∈ domain k l g r ↔ v ∈ domain k l g r := by
  constructor
  · rintro ⟨f,hf⟩
    have h := pulse_read p (-t) hf
    rw [← Flow.add,neg_add_cancel,Flow.zero] at h
    exact ⟨_,h⟩
  · rintro ⟨f,hf⟩
    exact ⟨_,pulse_read p t hf⟩

/-- In particular each signed pulse prefix in H.3 preserves the same domain. -/
theorem run_preserves_schwartz (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ)
    (v : W k l g r) :
    Pulse.run p t v n ∈ domain k l g r ↔ v ∈ domain k l g r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Pulse.run_succ,preserves_schwartz,ih]

/-- All derivative orders and weights for actual evolved finite-occupation inputs. -/
theorem run_core_schwartz (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ) (x : D k l g r) :
    ∃ f : Test k l g r,
      Represents false (Pulse.run p t ((family k l g r).incl x) n) f ∧
      ∀ i j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ u : Point g r,
        ‖u‖^i * ‖iteratedFDeriv ℝ j f u‖ ≤ C := by
  obtain ⟨f,hf⟩ := (run_preserves_schwartz p t n ((family k l g r).incl x)).mpr (core_read x)
  exact ⟨f,hf,f.decay⟩

theorem hilbertPulse_read (p : Pulse g r) (t : ℝ) (v : W k l g r) :
    basisMap k l g r false ((p.groupH k l).U t v) =
      hilbertPulse k l p t (basisMap k l g r false v) := by
  let T := basisMap k l g r false
  let U := (p.groupH k l).U t
  let V := hilbertPulse k l p t
  refine (domain_dense k l g r).induction (P:=fun w => T (U w) = V (T w)) ?_
    (isClosed_eq (T.continuous.comp U.continuous) (V.continuous.comp T.continuous)) v
  intro w hw
  obtain ⟨f,hf⟩ := hw
  change Represents false w f at hf
  exact (pulse_read p t hf).toLp.trans (((full_schwartz k l p t).exact_action f).symm.trans
    (congrArg V hf.toLp.symm))

end FourierSchur.SchwartzBounds

end
end
