import FourierSchur.PulseCircuits.PhysicalGuard
import FourierSchur.PulseCircuits.VisitPayment
import FourierSchur.PulseCircuits.Run
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.PulseCircuits.MaskWidth

-- Pulse Slot Restrict Rounding
section

/-! Rounding the retained input directly on the original width-restricted words. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

theorem rounding (hj : j ≤ D) (hd : 1 ≤ D) (hL : 240 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (A : ℝ) (dual : Bool)
    {t : ℝ} (ht : |t| ≤ 1) (v : Raw p w K j D) :
    ‖act dual (digitalTime L A C t) v - act dual t v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by
  let x := act dual (digitalTime L A C t) v - act dual t v
  have hi (i : Sectors p w K) : ‖x i‖ ≤ ‖v i‖ * Real.exp (-(A+1)*L) :=
    original_time_error hj hd hL dual hD A ht (v i)
  have ha := (DigitalPulse.Edge.compare_reference
    (D:=fun i => ‖x i‖) (v:=fun i => ‖v i‖)
    (Real.exp_pos _).le (hasSum_fintype _).summable (fun i => ⟨norm_nonneg _,hi i⟩)).2
  simp only [tsum_fintype] at ha
  have hn (u : Raw p w K j D) : √(∑ i, ‖u i‖^2) = ‖u‖ :=
    (congrArg Real.sqrt (PiLp.norm_sq_eq_of_L2 _ u).symm).trans (Real.sqrt_sq (norm_nonneg _))
  rwa [hn x,hn v] at ha

theorem adjust (hj : j ≤ D) (hd : 1 ≤ D) (hL : 240 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (A : ℝ) (dual : Bool)
    (f : Raw p w K j D →ₗᵢ[ℂ] Space n) (e : n ≤ M)
    (u : Bits (timePrecision L A C+2)) (v : Raw p w K j D) (t : ℝ)
    (ht : v ≠ 0 → |t| ≤ 1 ∧ Retained.bits (timePrecision L A C) t = u)
    (z : Space M)
    (hz : ‖z - ReachPad e (f (act dual (value (timePrecision L A C) u) v))‖ ≤
      ‖v‖ * Real.exp (-(A+1)*L)) :
    ‖z - ReachPad e (f (act dual t v))‖ ≤ ‖v‖ * Real.exp (-A*L) := by
  by_cases hv : v = 0
  · simp only [hv,act_null,norm_zero,zero_mul] at hz ⊢
    exact hz
  obtain ⟨h₁,h₂⟩ := ht hv
  have hy := rounding hj hd hL hD A dual h₁ v
  rw [← h₂,Retained.bits_exact _ h₁] at hz
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ReachPad e (f (act dual (digitalTime L A C t) v))) _).trans ?_
  rw [← map_sub,LinearIsometry.norm_map,← map_sub,LinearIsometry.norm_map]
  refine (add_le_add hz hy).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Retained.rounding_charge hL A) (norm_nonneg _)

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Clock
section

/-! Compose the actual digits before quantifying over the reference, mask,
time and input. The same error bound holds for the inverse gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

def retained (Z : Circuit s) (d q B L : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (A C : ℝ) : Prop :=
  let b := timePrecision L A C
  let f := rawMap h hw hc
  ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    budget Z (d+1) U ((b+2)*q) ((b+2)*(22*B)) ∧
    budget (dagger Z) (d+1) (dagger U) ((b+2)*q) ((b+2)*(22*B)) ∧
    ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → Raw p w K j D),
      (∀ i u, v i u ≠ 0 → |x i u| ≤ 1 ∧ Retained.bits b (x i u) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let w' := fun i u => act dual (x i u) (v i u)
      let e' := Nat.add_le_add_left e (b+2)
      let ef := fun i => ‖defect U e' (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger U) e' (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem join {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hj : j ≤ D) (hd : 1 ≤ D) (hL : 240 ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hr : Retained.coefficient A C ≤ L)
    (hb : ∀ i : Fin (timePrecision L A C+2),
      single Z d q B h hw hc dual (Retained.weight _ i) (Real.exp (-(A+1+1)*L))) :
    retained.{ι} Z d q B L h hw hc dual A C := by
  unfold retained
  intro b f
  obtain ⟨M,e,U,hU,hu⟩ := Visit.printed_digits (R:=Z) (a:=d) (q:=q)
    (B:=B) (δ:=Real.exp (-(A+1+1)*L)) b f
    (act dual) (act_zero dual) (act_add dual) (act_norm dual)
    (Real.exp_pos _).le (fun i => relative (hb i))
  obtain ⟨c,hu₀,tc⟩ := hU
  refine ⟨M,e,U,⟨c,hu₀,tc⟩,⟨c,hu₀,Visit.tiles_dagger tc⟩,?_⟩
  intro I x v hx hn w' e' ef er
  have he : er = ef := by
    funext i
    exact congrArg (fun t : ℝ => t^2)
      (DigitalPulse.Edge.reverse_defect e' U (input f (v i)) (input f (w' i)))
  rw [he,and_self]
  apply coherent_reference f e U v w' (Real.exp_pos _).le hn
  intro i u ψ hψ
  exact adjust hj hd hL hD A dual f e u (v i u) (x i u) (hx i u) _
    ((hu u (v i u) ψ hψ).trans
      (mul_le_mul_of_nonneg_left (Retained.bits_charge hL hr) (norm_nonneg _)))

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Rows
section

/-! Invoke the contraction sequence precisely at rows read from the clock
tape. Use the same printed records for different masks and word lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

def invoked (Z : Circuit s) (d q B p w K L D : ℕ) (A C : ℝ)
    (dual : Bool) : Prop :=
  ∀ i : Fin (timePrecision L A C+2), ∀ y,
    Used L (A+1+1) (growth C) dual
      (Retained.weight _ i * ((2^p*2^w:ℕ):ℝ)/D) y →
    cleanBlock.{0} Z d q K p w B dual y (Real.exp (-(A+1+1+1+1)*L))

theorem assemble (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hf : invoked Z d q B p w K L D A C dual) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    let e := earlier L (A+1+1) (growth C) dual
    retained.{ι} Z d (e*q) (cost K p w L B (A+1+1) (growth C)) L
      (hj'.trans hw) hw hc dual A C := by
  intro hw hc e
  have hL := (interaction_ready ht).1
  have hc₁ : Retained.coefficient A C ≤ L :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).2).2).1
  have he : (2*bill (A+1+1) (growth C))^2 ≤ L :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).2).1).2
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right ..
  have hs := (chosen_regime hL ha (growth_bound hD) hg hr).2.1
  refine join hj' (hj.trans hj') hL hD hc₁ ?_
  exact fun i => actual _ hj hw hc hL (hj.trans hj') (size_eq hg hr) hs
    (Retained.weight_bound _ i) he dual (hf i)

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Dense
section

/-! Use the real digital pulse samples at every requested outer time. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

theorem dense_rows (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hs : solved Z (2^w) L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    invoked Z 1 (copied L (2^p) (growth C) (innerGoal A))
      (blockOrdinary K p w L D (growth C) (A+1+1)) p w K L D A C dual := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right ..
  have hp : 0 < innerGoal A := by unfold innerGoal; linarith
  intro i y hy
  obtain ⟨hu,u,_,_,hsample⟩ := hb.row (size_eq hg hr) i y hy
  rw [← size_eq hg hr] at hu
  have hx := dense_from_tensor.{0} hg hr ha hp (interaction_ready ht) (growth_bound hD) hd hs
    (coefficient_lower (growth C)) dual false y hu (bank i.val u) hsample
  exact Variable.finite_block.{0} (A:=A+1+1+1+1) hg hr (interaction_ready ht).1 ha (by linarith)
    (growth_bound hD) dual y hx

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Sparse
section

/-! The sparse implementation uses tK row visits, even with inactive words. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

theorem sparse_rows (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hz : solved Z 1 L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    invoked Z 2 (Visit.Sparse.slots K L (growth C) (innerGoal A))
      (Flex.digitCost K p L D (growth C) (A+1+1)) p 0 K L D A C dual := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right ..
  have hp : 0 < innerGoal A := by unfold innerGoal; linarith
  intro i y hy
  obtain ⟨hu,u,_,_,hsample⟩ := hb.row (size_eq hg hr) i y hy
  rw [← size_eq hg hr] at hu
  have hx := Flex.sparse_from_tensor.{0} hs hK hg hr ha hp (interaction_ready ht)
    (growth_bound hD) (coefficient_lower (growth C)) hd hz dual y hu (bank i.val u) hsample
  have hy' := Flex.finite_block.{0} hg hr (interaction_ready ht).1 dual y hx
  obtain ⟨M,e,V,hV,hv⟩ := hy'
  refine ⟨M,e,V,hV,?_⟩
  intro k l f g I x hk hl h₀ h₁
  obtain ⟨hsum,herr⟩ := hv f g x hk hl h₀ h₁
  refine ⟨hsum,herr.trans (Real.exp_le_exp.mpr ?_)⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold innerGoal
  linarith

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Tariff
section

/-! A single ordinary-gate polynomial, valid on either side of K=s. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

def overhead (n : ℕ) (P : Polynomial ℕ) :=
  let X := (Polynomial.X : Polynomial ℕ)
  X^2*(22*(X^n*(2*(22*((X^2+1)*(4*(X^2+1)^4)))+
    (2*(5000*(X^2+2))+22*P))))

def poly (A C : ℝ) :=
  let a := growth C
  overhead (bill (A+1+1) a) (chargePolynomial a (A+1+1+1+1) + Flex.costPoly a (A+1+1))

theorem aggregate (P : Polynomial ℕ) (n : ℕ) (b r f c : ℕ)
    (hb : b ≤ L^2) (hr : r ≤ 22*K*((L^2+1)*(4*(L^2+1)^4)))
    (hf : f ≤ K*(5000*(L^2+2))) (hc : c ≤ 22*(K*P.eval L)) :
    b*(22*(L^n*(2*r+(2*f+c)))) ≤ K*(overhead n P).eval L := by
  refine (Nat.mul_le_mul hb (Nat.mul_le_mul_left 22 (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul_left 2 hr)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 hf) hc))))).trans_eq ?_
  simp only [overhead,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  generalize L^2+1 = u
  ring

theorem rate (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hb : B ≤ 22*(K*(chargePolynomial (growth C) (A+1+1+1+1) +
      Flex.costPoly (growth C) (A+1+1)).eval L)) :
    (timePrecision L A C+2)*(22*cost K p w L B (A+1+1) (growth C)) ≤ K*(poly A C).eval L := by
  have H := interaction_ready ht
  have hL := H.1
  have h₀ : 0 < innerGoal A := by unfold innerGoal; linarith
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right ..
  have hv := (size_parameters ha h₀ H (growth_bound hD) (growth_bound hK)).1
  have hp := (exponents hg hr).2.2.trans_le hv
  have hc : Retained.coefficient A C ≤ L :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).2).2).1
  have hm := (Retained.digits_linear (by omega : 1 ≤ L) A C).trans
    ((Nat.mul_le_mul_right _ hc).trans_eq (sq L).symm)
  refine aggregate _ _ _ _ _ _ hm ?_ (label_bound hp) hb
  unfold fee
  have hx := Nat.add_le_add_right hp 1
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hx
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)))

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Rates
section

/-! Specialize the common rate in both size regimes. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

theorem dense_rate (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hs : 2^bits L countPower D ≤ K) :
    let a := growth C
    let b := blockOrdinary K p w L D a (A+1+1)
    (timePrecision L A C+2)*(22*cost K p w L b (A+1+1) a) ≤ K*(poly A C).eval L := by
  intro a b
  refine rate hg hr hA hD hK ht ?_
  have ht' := (max_le_iff.mp (max_le_iff.mp ht).1).2
  have hi := whole_free hg hr (le_max_right ..) (by linarith : 0 < A+1+1+1+1)
    ht' hs (growth_bound hD) (growth_bound hK)
  rw [Polynomial.eval_add]
  exact hi.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

theorem sparse_rate (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hs : K < 2^p) (hk : 0 < K) :
    let a := growth C
    let b := Flex.digitCost K p L D a (A+1+1)
    (timePrecision L A C+2)*(22*cost K p 0 L b (A+1+1) a) ≤ K*(poly A C).eval L := by
  intro a b
  refine rate (w:=0) hg hr hA hD hK ht ?_
  have hc : RationalPair.library.constant ≤ L :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).2).2).2
  have hi := Flex.per_digit hs hk hg hr (le_max_right ..) (by linarith : 0 < A+1+1)
    (interaction_ready ht) hc (growth_bound hD) (growth_bound hK)
  rw [Polynomial.eval_add]
  exact hi.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Count
section

/-! Translate the physical chronological visits to the section 6 library,
including the reverse of the list. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (transcript controls parts)

def paid (Z : Circuit s) (L : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (A C : ℝ) : Prop :=
  let b := timePrecision L A C
  let f := rawMap h hw hc
  let price := K*(poly A C).eval L
  let lib := parts Z (interactionBlock K L D) (Visit.controls K L D)
  let vs := transcript K L D A C dual
  ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    (∃ u ≤ price, Billed lib U u vs ∧ Billed lib (dagger U) u vs) ∧
    U.length ≤ price + vs.length * (22^(Visit.controls K L D)*Z.length) ∧
    (dagger U).length = U.length ∧
    ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → Raw p w K j D),
      (∀ i u, v i u ≠ 0 → |x i u| ≤ 1 ∧ Retained.bits b (x i u) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let w' := fun i u => act dual (x i u) (v i u)
      let e' := Nat.add_le_add_left e (b+2)
      let ef := fun i => ‖defect U e' (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger U) e' (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem pay {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hz : retained.{ι} Z d q B L h hw hc dual A C)
    (hu : d+1 = Visit.controls K L D)
    (hq : (timePrecision L A C+2)*q = (Visit.calls K L D A C dual).length)
    (hb : (timePrecision L A C+2)*(22*B) ≤ K*(poly A C).eval L) :
    paid.{ι} Z L h hw hc dual A C := by
  obtain ⟨M,e,U,⟨u,hv,tc⟩,_,he⟩ := hz
  rw [hu,hq] at tc
  refine ⟨M,e,U,⟨u,hv.trans hb,Visit.both_paid _ tc⟩,?_,dagger_cost _,he⟩
  rw [transcript,List.length_replicate]
  exact (Visit.total_price tc).trans (Nat.add_le_add_right (hv.trans hb) _)

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Installed
section

/-! Both group sizes use the same form of direct-sum interaction and
the charges are on the entire chronological list of tensor visits. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (transcript controls parts)

theorem install (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hk : 0 < K) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hz : solved Z (interactionGroup K L D) L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    paid.{ι} Z L (hj'.trans hw) hw hc dual A C := by
  unfold interactionGroup at hz
  rcases le_or_gt (2^bits L countPower D) K with hs|hs
  · rw [← hr] at hz
    have hf := dense_rows hg hr hA (hj.trans hj') hD ht hz hb
    refine pay (assemble.{ι} hg hr hj hj' hD ht hf) ?_ ?_ (dense_rate hg hr hA hD hK ht hs)
    · rw [Visit.controls,if_pos hs]
    · rw [Visit.calls,Visit.size,Visit.width,if_pos hs,← hg]
      rfl
  · have hr' : 1 = Moments.groupSize K (bits L countPower D) :=
      (Moments.sparse_group_size hs.le).symm
    have hw : w = 0 := Nat.pow_right_injective (by decide : 1 < 2) (hr.trans hr'.symm)
    subst w
    rw [← hr'] at hz
    have he : K < 2^p := hs.trans_eq (by rw [← size_eq hg hr,pow_zero,mul_one])
    have hf := sparse_rows he hk hg hr' hA (hj.trans hj') hD ht hz hb
    refine pay (assemble.{ι} hg hr hj hj' hD ht hf) ?_ ?_ (sparse_rate hg hr' hA hD hK ht he hk)
    · rw [Visit.controls,if_neg hs.not_ge]
    · rw [Visit.calls,Visit.size,Visit.width,if_neg hs.not_ge]
      rfl

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Interaction
section

/-! Retained original-alphabet evolution on the direct sum of every mask,
active word and unused letter, with both gate lists and (7.1). The
chronological sample printer is uniform in the binary size request. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (transcript controls parts)

open Visit.Printer
open PulseAddress.Bank
open WithBank (aim aim_le)
variable {σ : ℝ}

theorem interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
    let a := growth C
    let B := Tape.inner (A+1)
    let T := aim A a
    A ≤ T ∧
    ∃ Q : All.clocks B a, Outputs T C dual Q ∧
    ∃ F G : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           let b := interactionBlock K L D
           let z := directFourier b L a (innerGoal T) F s
           let V := Visit.Printer.print T C dual Q x
           ∀ ht : allSizes T C ≤ L, ∀ hx : 0 < K, 1 ≤ D →
             ∀ hD : (D:ℝ) ≤ Real.exp (C*L), (K:ℝ) ≤ Real.exp (C*L) →
             ∃ o, ∃ U : Circuit o, (U.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved U (interactionGroup K L D) L a (innerGoal T) ∧
             ∃ t : TapeValues T C dual x,
               All.Copies T C (T+1+1) dual Q x t ∧ PerVisit T C dual Q x hx t ∧
               Supplies L D T C a dual (All.readTape t) ∧
               V.length + (dagger V).length ≤ K*(clockBudget T C B).eval L ∧
               Ledger K L D T C dual ∧ fitsInvoice K L D T C dual ∧
               ∀ (p w j : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
                 (hr : 2^w = Moments.groupSize K (bits L countPower D)),
                 1 ≤ j → ∀ hj : j ≤ D,
                 let hw := width_le hg hr
                 let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj
                 paid.{ι} U L (hj.trans hw) hw hc dual T C := by
  intro a B T
  obtain ⟨ht,Q,hq,F,G,s,E,hF,hG,H⟩ := counted_interaction.{0} hσ hA C dual
  refine ⟨ht,Q,hq,F,G,s,E,hF,hG,?_⟩
  intro x L D K b z V hl hx hd hD hK
  obtain ⟨o,U,hU,hsol,t,hc,hv,hs,hp,hr,hw⟩ := H x hl hx hd hD hK
  have hm := receipt (interaction_ready hl).1 (hw 0 0 1 (Nat.zero_le _) (Nat.zero_le _) le_rfl hd)
  refine ⟨o,U,hU,hsol,t,hc,hv,hs,hp,hr,hm,?_⟩
  exact fun _ _ _ hg hr hj hj' =>
    install.{ι} hg hr hj hj' hx (hA.trans_le ht) hD hK hl hsol hs

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Error
section

/-! Time digit errors are summed in chronological order with no
rescaling of inactive branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open PulseCompact (defect)
variable {E : Type} [Norm E]

theorem bit_error (f : E → Space n) (hf : ∀ v, ‖f v‖ = ‖v‖) (z : E) (hz : f z = ket (zeros n)) (hz' : ‖z‖ = 1)
    (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v) (hrest : ∀ t, T t z = z)
    (w : ℝ) (U : Circuit (n+a))
    (hu : ∀ v, ‖defect U (Nat.le_add_right n a) (f v) (f (T w v))‖ ≤ ‖v‖*δ)
    (v : E) (flag : Bool) :
    ‖branch n a U flag (Model.clean n (n+a) (f v)) -
      Model.clean n (n+a) (f (T (if flag then w else 0) v))‖ ≤ ‖v‖*δ := by
  simp only [defect,ReachPad_add] at hu
  cases flag
  · have hv := hu z
    rw [hrest,hz,hz',one_mul] at hv
    rw [if_neg (by decide : ¬false = true),h₀,off,hf]
    exact mul_le_mul_of_nonneg_left hv ((norm_nonneg (f v)).trans_eq (hf v))
  · rw [if_pos rfl,on]
    exact hu v

theorem series_error (f : E → Space n) (hf : ∀ v, ‖f v‖ = ‖v‖) (z : E) (hz : f z = ket (zeros n)) (hz' : ‖z‖ = 1)
    (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v) (hrest : ∀ t, T t z = z)
    (hadd : ∀ s t v, T (s+t) v = T s (T t v)) (hn : ∀ s v, ‖T s v‖ = ‖v‖)
    (w : Fin p → ℝ) (U : Fin p → Circuit (n+a))
    (hu : ∀ i v, ‖defect (U i) (Nat.le_add_right n a) (f v) (f (T (w i) v))‖ ≤ ‖v‖*δ)
    (v : E) (t : Bits p) (is : List (Fin p)) :
    ‖serial n a U t is (Model.clean n (n+a) (f v)) -
      Model.clean n (n+a) (f (T (angle w t is) v))‖ ≤ ‖v‖*(is.length*δ) := by
  induction is generalizing v with
  | nil => simp [serial,angle,h₀]
  | cons i is ih =>
    let x := if t i then w i else 0
    have ha : angle w t (i::is) = angle w t is + x := by
      simp only [angle,x,List.map_cons,List.sum_cons,add_comm]
    have h₁ := bit_error f hf z hz hz' T h₀ hrest (w i) (U i) (hu i) v (t i)
    have h₂ := ih (T x v)
    rw [hn] at h₂
    rw [ha,hadd,serial,LinearIsometryEquiv.trans_apply]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (serial n a U t is (Model.clean n (n+a) (f (T x v)))) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [List.length_cons,Nat.cast_succ]
    ring

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Query Digit
section

/-! Align a two’s-complement query with a more precise pulse table. Read the sign wire twice, each time with the same final negative unit pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}

def liftDigit (h : b ≤ P) : Fin (b+1+2) → Fin (P+2) :=
  Fin.append (fun i : Fin (b+1) => Fin.castAdd 1 (⟨P-b+i.val,by omega⟩ : Fin (P+1)))
    (fun _ : Fin 2 => Fin.natAdd (P+1) (0 : Fin 1))

theorem digit_weight (h : b ≤ P) (i : Fin (b+1+2)) :
    weight P (liftDigit h i) = weights b i := by
  cases i using Fin.addCases (m:=b+1) (n:=2) with
  | left j =>
    rw [liftDigit,Fin.append_left,weight,Fin.append_left,weights,Fin.append_left]
    change (2:ℝ)^(P-b+j.val)/2^P = _
    have hP : (2:ℝ)^P = (2:ℝ)^(P-b)*2^b := by rw [← pow_add,Nat.sub_add_cancel h]
    rw [pow_add,hP]
    field_simp
  | right j => simp [liftDigit,weight,weights]

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Digit Printer
section

/-! All pieces of an addressed time digit come from the input word,
with arbitrary gate-entry precision passed unchanged to the subprogram. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_eq)
open OriginalAlphabet.GridPrinter (fadd)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range)
open OriginalAlphabet
variable {N P W : ℕ → ℕ} {F : ∀ x, Circuit (N x + W x)}

theorem play_uniform (hn : Fast N) (hp : Fast P) (hw : Fast W) {I : ∀ z, Fin (P z)}
    (hi : Fast (fun z => (I z).val)) (h : ∀ z, 0 < N z)
    (hF : Uniform parameters _ F) :
    Uniform parameters (fun z => P z+(N z+(N z+W z)))
      (fun z => play (h z) (W z) (I z) (F z)) := by
  have hg := tap_uniform hn hp hw hi h
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hg
    (SmallUniform.carry_uniform (SmallUniform.carry_uniform hF hn) hp))
    (TMAdjoint.uniform_dagger hg)

def digit (h : 0 < p) (i : ℕ) : Fin p := ⟨i%p,Nat.mod_lt _ h⟩

theorem digits (h : 0 < p) : (List.range p).map (digit h) = List.finRange p := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  have hi' : i < p := by simpa using hj
  apply Fin.ext
  simp [digit,Nat.mod_eq_of_lt hi']

def line (h : 0 < n) (hp : 0 < p) (a : ℕ) (U : ℕ → Circuit (n+a)) (i : ℕ) :=
  play h a (digit hp i) (U i)

theorem line_eq (h : 0 < n) (hp : 0 < p) (U : ℕ → Circuit (n+a)) :
    (List.range p).flatMap (line h hp a U) =
      stage h a (fun i : Fin p => U i) (List.finRange p) := by
  rw [stage,← digits hp,List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  have h₁ : (digit hp i).val = i := Nat.mod_eq_of_lt (List.mem_range.mp hi)
  change play _ _ (digit hp i) (U i) = play _ _ _ (U (digit hp i).val)
  rw [h₁]

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Table
section

/-! Accuracy at the emitted precision, on each retained signed word,
without a physical control on the embedded tensor calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open PulseCompact (defect)
variable {E : Type} [Norm E]

open OriginalAlphabet.Retained (value weight)

theorem table_error (f : E → Space n) (hf : ∀ v, ‖f v‖ = ‖v‖) (z : E) (hz : f z = ket (zeros n)) (hz' : ‖z‖ = 1)
    (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v) (hrest : ∀ t, T t z = z)
    (hadd : ∀ s t v, T (s+t) v = T s (T t v)) (hn : ∀ s v, ‖T s v‖ = ‖v‖)
    (hp : 0 < n) (U : Fin (p+2) → Circuit (n+a))
    (hu : ∀ i v, ‖defect (U i) (Nat.le_add_right n a) (f v) (f (T (weight p i) v))‖ ≤ ‖v‖*δ)
    (v : E) (t : Bits (p+2)) (ψ : Space (p+2+(n+(n+a))))
    (hψ : split (front (p+2) (n+(n+a))) ψ t = ReachPad (Nat.le_add_right n (n+a)) (f v)) :
    ‖split (front (p+2) (n+(n+a))) (run (stage hp a U (List.finRange (p+2))) ψ) t -
      ReachPad (Nat.le_add_right n (n+a)) (f (T (value p t) v))‖ ≤ ‖v‖*((p+2:ℕ)*δ) := by
  have hh := series_error f hf z hz hz' T h₀ hrest hadd hn (weight p) U hu v t (List.finRange (p+2))
  have he : angle (weight p) t (List.finRange (p+2)) = value p t := (Fin.sum_univ_def _).symm
  rw [he,List.length_finRange] at hh
  rw [stage_at,hψ,ReachPad_add]
  exact hh

theorem table_bill (hn : 0 < n) {U : Fin p → Circuit (n+a)}
    (hb : ∀ i, budget Z d (U i) q B) :
    let V := stage hn a U (List.finRange p)
    budget Z d V (p*q) (p*(14*n+B)) ∧
    budget (dagger Z) d (dagger V) (p*q) (p*(14*n+B)) ∧
    V.length = p*(14*n)+∑ i, (U i).length := by
  have h := stage_budget hn hb (List.finRange p)
  rw [List.length_finRange] at h
  refine ⟨h,?_,?_⟩
  · obtain ⟨c,hc,ht⟩ := h
    exact ⟨c,hc,Visit.tiles_dagger ht⟩
  rw [stage_length,List.length_finRange,Fin.sum_univ_def]

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Query Run
section

/-! Run the signed selection on the original clock. The addresses need not be disjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}

def scan (hn : 0 < n) (a : ℕ) (U : Fin (b+1+2) → Circuit (n+a))
    (is : List (Fin (b+1+2))) :=
  is.flatMap fun i => play hn a (addresses b i) (U i)

theorem scan_at (hn : 0 < n) (a : ℕ) (U : Fin (b+1+2) → Circuit (n+a))
    (is : List (Fin (b+1+2))) (v : Space (2*b+4+(n+(n+a)))) (t : Bits (2*b+4)) :
    split (front (2*b+4) (n+(n+a))) (run (scan (b:=b) hn a U is) v) t =
      serial n a U (t ∘ addresses b) is (split (front (2*b+4) (n+(n+a))) v t) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    change split _ (run (play hn a (addresses b i) (U i) ++ scan (b:=b) hn a U is) v) t = _
    rw [run_append,ih,played,serial]
    rfl

theorem scan_budget (hn : 0 < n) {U : Fin (b+1+2) → Circuit (n+a)}
    (hb : ∀ i, budget Z d (U i) q B) (is : List (Fin (b+1+2))) :
    budget Z d (scan (b:=b) hn a U is) (is.length*q) (is.length*(14*n+B)) := by
  induction is with
  | nil => simpa [scan] using Visit.ordinary Z d ([] : Circuit (2*b+4+(n+(n+a))))
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul is.length q,Nat.succ_mul is.length (14*n+B),Nat.add_comm (is.length*q),
      Nat.add_comm (is.length*_)]
    exact (play_budget hn (addresses b i) (hb i)).join ih

theorem scan_length (hn : 0 < n) (U : Fin (b+1+2) → Circuit (n+a)) (is : List (Fin (b+1+2))) :
    (scan (b:=b) hn a U is).length = is.length*(14*n)+(is.map (fun i => (U i).length)).sum := by
  induction is with
  | nil => simp [scan]
  | cons i is ih =>
    change (play hn a (addresses b i) (U i) ++ scan (b:=b) hn a U is).length = _
    rw [List.length_append,play_price,ih,List.length_cons,List.map_cons,List.sum_cons]
    ring

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Family
section

/-! The entire controlled time table and its inverse are printed at
the final output cost, including when the inner circuit has length zero. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_eq)
open OriginalAlphabet.GridPrinter (fadd)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range)
open OriginalAlphabet
variable {N P W : ℕ → ℕ} {F : ∀ x, Circuit (N x + W x)}

variable {V : ∀ i, ℕ → Circuit (N i+W i)}

def table (hn : ∀ i, 0 < N i) (_hp : ∀ i, 0 < P i) (V : ∀ i, ℕ → Circuit (N i+W i))
    (i : ℕ) :=
  stage (hn i) (W i) (fun j : Fin (P i) => V i j.val) (List.finRange (P i))

theorem table_uniform (hN : Fast N) (hP : Fast P) (hW : Fast W)
    (hn : ∀ i, 0 < N i) (hp : ∀ i, 0 < P i)
    (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters (fun i => P i+(N i+(N i+W i))) (table hn hp V) := by
  let r := fun z : ℕ => z.unpair.1
  let g := fun i => line (hn i) (hp i) (W i) (V i)
  have he : SmallUniform.rows g P = table hn hp V := by
    funext i
    exact line_eq (hn i) (hp i) (V i)
  have hf : Fast r := TMPair.unpair.fst
  have hi : Fast (fun z : ℕ => (digit (hp (r z)) z.unpair.2).val) :=
    PulseAddress.fmod TMPair.unpair.snd (hP.comp hf)
  have hg : Uniform parameters _ (indexed g) :=
    play_uniform (N:=fun z => N (r z)) (P:=fun z => P (r z)) (W:=fun z => W (r z))
      (F:=fun z => V (r z) z.unpair.2) (I:=fun z => digit (hp (r z)) z.unpair.2)
      (hN.comp hf) (hP.comp hf) (hW.comp hf) hi (fun z => hn (r z)) hV
  rw [← he]
  refine uniform_range g (fadd hP (fadd hN (fadd hN hW))) hP ?_ hg
  intro i
  rw [he,table,stage_length,List.length_finRange]
  exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (hn i))).trans (Nat.le_add_right ..)

theorem table_inverse (hN : Fast N) (hP : Fast P) (hW : Fast W)
    (hn : ∀ i, 0 < N i) (hp : ∀ i, 0 < P i)
    (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters (fun i => P i+(N i+(N i+W i))) (fun i => dagger (table hn hp V i)) :=
  TMAdjoint.uniform_dagger (table_uniform hN hP hW hn hp hV)

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Data
section

/-! All retained-time digits use one ordered data register. The
reindexing is a mathematical change of representation of the inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

def dataWidth (K p w : ℕ) := dataSize K K (digits p w)

theorem positive (hk : 0 < K) (p w : ℕ) : 0 < dataWidth K p w :=
  Nat.mul_pos (Nat.add_pos_left hk _) (Nat.succ_pos _)

def packet (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    Restrict.Raw p w K j D →ₗᵢ[ℂ] Space (dataWidth K p w) :=
  (transport (wires K p w).symm).toLinearIsometry.comp (rawMap h hw hc)

theorem packet_zero (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    packet h hw hc (Blank.vacuum p w K j D) = ket (zeros _) := Blank.all_zero h hw hc

def valid (Z : Circuit s) (d q B : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (δ : ℝ)
    (U : Fin (b+2) → Circuit (dataWidth K p w+u)) : Prop :=
  ∀ i, budget Z d (U i) q B ∧ ∀ v, ‖defect (U i) (Nat.le_add_right _ u) (packet h hw hc v)
    (packet h hw hc (act dual (weight b i) v))‖ ≤ ‖v‖*δ

theorem simultaneous {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hs : ∀ i : Fin (b+2), Restrict.single Z d q B h hw hc dual (weight b i) δ) :
    ∃ u, ∃ U : Fin (b+2) → Circuit (dataWidth K p w+u), valid Z d q B h hw hc dual δ U := by
  obtain ⟨M,e,V,hV⟩ := Visit.common_width (R:=Z) (a:=d) (q:=q) (B:=B) (δ:=δ)
    (weight b) (rawMap h hw hc) (act dual) (fun i => Restrict.relative (hs i))
  let a := M-width (Pair p w K)
  let r := (wires K p w).symm
  let W := padWires r a (Nat.add_sub_of_le e) rfl
  refine ⟨a,fun i => relabel W (V i),fun i => ⟨(hV i).1.rename W,fun v => ?_⟩⟩
  exact (defect_norm r a (Nat.add_sub_of_le e) rfl e (Nat.le_add_right _ _) (V i)
    (rawMap h hw hc v) (rawMap h hw hc (act dual (weight b i) v))).trans_le ((hV i).2 v)

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Accuracy
section

/-! Specialize the two-branch estimate to the empty raw pair and the
operator on occupied masks, retaining the signed time word. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

open Retained (front)
theorem accuracy {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hk : 0 < K) {U : Fin (b+2) → Circuit (dataWidth K p w+u)}
    (hu : valid (u:=u) (b:=b) Z d q B h hw hc dual δ U) :
    let n := dataWidth K p w
    let f := packet h hw hc
    let V := Select.stage (positive hk p w) u U (List.finRange (b+2))
    let e := Nat.le_add_right n (n+u)
    ∀ (r : Bits (b+2)) v (ψ : Space (b+2+(n+(n+u)))),
      Model.split (front (b+2) (n+(n+u))) ψ r = ReachPad e (f v) →
      ‖Model.split (front (b+2) (n+(n+u))) (run V ψ) r -
        ReachPad e (f (act dual (value b r) v))‖ ≤ ‖v‖ * ((b+2:ℕ)*δ) := by
  intro n f V e r v ψ hψ
  exact Select.table_error (p:=b) (δ:=δ) (a:=u) (E:=Restrict.Raw p w K j D) f f.norm_map (Blank.vacuum p w K j D)
    (packet_zero h hw hc) (Blank.unit h hw hc) (act dual) (act_zero dual)
    (Blank.fixed p w K j D dual) (act_add dual) (act_norm dual)
    (positive hk p w) U (fun i => (hu i).2) v r ψ hψ

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Cost
section

/-! The two data swaps fit the previous ordinary gate polynomial.
The counted tensor invocations lose one level of control. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

theorem width_fee (K p w : ℕ) : dataWidth K p w ≤ Restrict.fee K p w := by
  unfold dataWidth dataSize digits Restrict.fee
  let n := p+w+1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hm : 1 ≤ 4*n^4 := Nat.mul_pos (by decide) (pow_pos hn _)
  calc
    _ ≤ (K+K)*(n+n) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hn n)
    _ = 4*K*n := by ring
    _ ≤ 22*K*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K (by decide))
    _ ≤ 22*K*n*(4*n^4) := Nat.le_mul_of_pos_right _ hm
    _ = _ := Nat.mul_assoc _ _ _

theorem width_cost (K p w B : ℕ) (hL : 1 ≤ L) (A a : ℝ) :
    dataWidth K p w ≤ Restrict.cost K p w L B A a := by
  unfold Restrict.cost
  refine (width_fee K p w).trans ((Nat.le_trans ?_ (Nat.le_add_right _ _)).trans
    (Nat.le_mul_of_pos_left _ (pow_pos hL _)))
  omega

theorem tariff (hL : 1 ≤ L) (p w : ℕ) {K B b g : ℕ} {A a : ℝ}
    (hh : b*(22*Restrict.cost K p w L B A a) ≤ g) :
    b*(14*dataWidth K p w+Restrict.cost K p w L B A a) ≤ g := by
  have hw := width_cost K p w B hL A a
  exact (Nat.mul_le_mul_left b (by omega)).trans hh

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Driver
section

/-! A single printed sequence reads the signed clock. Its gate accounting retains the original tensor calls even on the inactive branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)

def drive (hb : b ≤ P) (hn : 0 < n) (a : ℕ) (U : Fin (P+2) → Circuit (n+a)) :=
  scan (b:=b) hn a (U ∘ liftDigit hb) (List.finRange (b+1+2))

theorem drive_cost (hb : b ≤ P) (hn : 0 < n) {U : Fin (P+2) → Circuit (n+a)}
    (hU : ∀ i, budget Z d (U i) q B) :
    budget Z d (drive hb hn a U) ((b+3)*q) ((b+3)*(14*n+B)) ∧
    budget (dagger Z) d (dagger (drive hb hn a U)) ((b+3)*q) ((b+3)*(14*n+B)) ∧
    (drive hb hn a U).length = (b+3)*(14*n)+∑ i, (U (liftDigit hb i)).length := by
  have hh := scan_budget (b:=b) (a:=a) hn (U:=U ∘ liftDigit hb) (fun i => hU (liftDigit hb i))
    (List.finRange (b+1+2))
  rw [List.length_finRange] at hh
  refine ⟨hh,?_,?_⟩
  · obtain ⟨c,hc,ht⟩ := hh
    exact ⟨c,hc,Visit.tiles_dagger ht⟩
  rw [drive,scan_length,List.length_finRange,Fin.sum_univ_def]
  rfl

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Retain
section

/-! The original alphabet, retained time and arbitrary reference
systems on the explicit switched circuit. Both orientations are charged. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι

def circuit (hk : 0 < K) (U : Fin (b+2) → Circuit (dataWidth K p w+u)) :=
  Select.stage (positive hk p w) u U (List.finRange (b+2))

def correct (Z : Circuit s) (d q B L : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (A C : ℝ)
    (V : Circuit (timePrecision L A C+2+(dataWidth K p w+(dataWidth K p w+u)))) : Prop :=
  let n := dataWidth K p w
  let b := timePrecision L A C
  let f := packet h hw hc
  budget Z d V ((b+2)*q) ((b+2)*(14*n+B)) ∧
  budget (dagger Z) d (dagger V) ((b+2)*q) ((b+2)*(14*n+B)) ∧
  ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → Restrict.Raw p w K j D),
    (∀ i r, v i r ≠ 0 → |x i r| ≤ 1 ∧ Retained.bits b (x i r) = r) →
    HasSum (fun i => ∑ r, ‖v i r‖^2) 1 →
    let w' := fun i r => act dual (x i r) (v i r)
    let e' := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (b+2)
    let ef := fun i => ‖defect V e' (input f (v i)) (input f (w' i))‖^2
    let er := fun i => ‖defect (dagger V) e' (input f (w' i)) (input f (v i))‖^2
    (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
    (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem retain {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hk : 0 < K) (hj : j ≤ D) (hd : 1 ≤ D) (hL : 240 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hr : Retained.coefficient A C ≤ L)
    {U : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u)}
    (hu : valid (u:=u) (b:=timePrecision L A C) Z d q B h hw hc dual (Real.exp (-(A+1+1)*L)) U) :
    correct.{ι} (u:=u) Z d q B L h hw hc dual A C (circuit (p:=p) (w:=w) (u:=u) (b:=timePrecision L A C) hk U) := by
  let V := Select.stage (positive hk p w) u U (List.finRange (timePrecision L A C+2))
  have hu₁ := accuracy (b:=timePrecision L A C) (u:=u) hk hu
  unfold correct circuit
  intro n b f
  have hb := Select.table_bill (Z:=Z) (d:=d) (q:=q) (B:=B) (a:=u) (positive hk p w) (U:=U) (fun i => (hu i).1)
  refine ⟨hb.1,hb.2.1,?_⟩
  intro I x v hx hn w' e' ef er
  have he : er = ef := by
    funext i
    exact congrArg (fun t : ℝ => t^2)
      (DigitalPulse.Edge.reverse_defect e' V (input f (v i)) (input f (w' i)))
  rw [he,and_self]
  let e := Nat.le_add_right n (n+u)
  apply coherent_reference f e V v w' (Real.exp_pos _).le hn
  intro i r ψ hψ
  have h₁ := hu₁ r (v i r) ψ hψ
  exact Restrict.adjust hj hd hL hD A dual f e r (v i r) (x i r) (hx i r) _
    (h₁.trans (mul_le_mul_of_nonneg_left (Retained.bits_charge hL hr) (norm_nonneg _)))

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Front
section

/-! Separate an arbitrary retained control register from a padded system without changing the physical order of the wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)

open OriginalAlphabet.Retained (input split_input)
variable {m : ℕ}

theorem front_pad (e : n ≤ m) (x : Space (k+n)) (t : Bits k) :
    split (front k m) (ReachPad (Nat.add_le_add_left e k) x) t =
      ReachPad e (split (front k n) x t) := by
  have hx : input id (fun t => split (front k n) x t) = x := by
    apply (split (front k n)).injective
    apply PiLp.ext
    intro i
    simpa only [ReachPad_self,id_eq] using
      split_input id (fun t => split (front k n) x t) (le_refl _) i
  have hu := split_input id (fun t => split (front k n) x t) e t
  rw [hx] at hu
  exact hu

theorem front_bound (e : n ≤ m) (V : Circuit (k+m)) (x y : Space (k+n))
    (hδ : 0 ≤ δ)
    (h : ∀ (r : Bits k) ψ,
      split (front k m) ψ r = ReachPad e (split (front k n) x r) →
      ‖split (front k m) (run V ψ) r - ReachPad e (split (front k n) y r)‖ ≤
        ‖split (front k n) x r‖*δ) :
    ‖defect V (Nat.add_le_add_left e k) x y‖ ≤ ‖x‖*δ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (split (front k m)).norm_map,defect,map_sub,PiLp.norm_sq_eq_of_L2,mul_pow,
    ← (split (front k n)).norm_map x,PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  rw [PiLp.sub_apply,front_pad,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h t _ (front_pad e x t)) _

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Accuracy
section

/-! Estimate each signed control slice in the presence of a workspace. No assumption on the other slices is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)

theorem drive_error {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {U : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (hu : valid (u:=u) (b:=P) Z d q B h hw hc dual δ U) :
    let n := dataWidth K p w
    let f := packet h hw hc
    let V := drive hb (positive hk p w) u U
    let e := Nat.le_add_right n (n+u)
    ∀ (r : Bits (2*b+4)) v (ψ : Space (2*b+4+(n+(n+u)))),
      Model.split (front (2*b+4) (n+(n+u))) ψ r = ReachPad e (f v) →
      ‖Model.split (front (2*b+4) (n+(n+u))) (run V ψ) r -
        ReachPad e (f (act dual (decode b r) v))‖ ≤ ‖v‖ * ((b+3:ℕ)*δ) := by
  intro n f V e r v ψ hψ
  have hu' (i : Fin (b+1+2)) (x : Restrict.Raw p w K j D) :
      ‖defect (U (liftDigit hb i)) (Nat.le_add_right n u) (f x)
        (f (act dual (weights b i) x))‖ ≤ ‖x‖*δ := by
    rw [← digit_weight hb]
    exact (hu _).2 x
  have hh := Select.series_error (δ:=δ) (a:=u) (E:=Restrict.Raw p w K j D) f f.norm_map
    (Blank.vacuum p w K j D) (packet_zero h hw hc) (Blank.unit h hw hc)
    (act dual) (act_zero dual) (Blank.fixed p w K j D dual) (act_add dual) (act_norm dual)
    (weights b) (U ∘ liftDigit hb) hu' v (r ∘ addresses b) (List.finRange (b+1+2))
  have he : angle (weights b) (r ∘ addresses b) (List.finRange (b+1+2)) = decode b r :=
    (Fin.sum_univ_def _).symm
  rw [he,List.length_finRange] at hh
  dsimp only [V,drive,e]
  rw [scan_at,hψ,ReachPad_add]
  exact hh

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Addresses
section

/-! Compute the physical addresses of signed controls and the corresponding pulse-table rows on binary inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

theorem lift_val {P : ℕ} (h : b ≤ P) (i : Fin (b+1+2)) :
    (liftDigit h i).val = if i.val < b+1 then P-b+i.val else P+1 := by
  cases i using Fin.addCases (m:=b+1) (n:=2) with
  | left i => simp [liftDigit,i.isLt]
  | right i => simp [liftDigit] <;> omega

theorem wire_val (b : ℕ) (i : Fin (b+1+2)) :
    (addresses b i).val = if i.val < b+1 then i.val else 2*b+3 := by
  cases i using Fin.addCases (m:=b+1) (n:=2) with
  | left i => simp [addresses,i.isLt]
  | right i => simp [addresses] <;> omega

theorem fast_lift (hR : Fast R) (hH : Fast H) (hb : ∀ z, R z ≤ H z)
    (i : ∀ z, Fin (R z+1+2)) (hi : Fast (fun z => (i z).val)) :
    Fast (fun z => (liftDigit (hb z) (i z)).val) := by
  simp only [lift_val]
  exact A2TM.choose (nat_lt.comp (hi.pair (fadd hR (fast_const 1))))
    (fadd (RawShuffle.difference hH hR) hi) (fadd hH (fast_const 1))

theorem fast_wire (hR : Fast R) (i : ∀ z, Fin (R z+1+2)) (hi : Fast (fun z => (i z).val)) :
    Fast (fun z => (addresses (R z) (i z)).val) := by
  simp only [wire_val]
  exact A2TM.choose (nat_lt.comp (hi.pair (fadd hR (fast_const 1)))) hi
    (fadd (fmul (fast_const 2) hR) (fast_const 3))

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Assemble
section

/-! Use the actual rows of the original interaction to obtain one
explicit time selector and a simultaneous physical error estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι
open HaarFinalParam (power)
open Visit (solved copied earlier)
open PulseAddress (Supplies TapeData Used)
open Restrict (invoked cost fit)
variable {bank : TapeData}

theorem assemble (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hk : 0 < K) (hj : 1 ≤ j) (hj' : j ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hf : invoked Z d q B p w K L D A C dual) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    let e := earlier L (A+1+1) (growth C) dual
    ∃ u, ∃ U : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u),
    correct.{ι} (u:=u) Z d (e*q) (cost K p w L B (A+1+1) (growth C)) L
      (hj'.trans hw) hw hc dual A C (circuit (p:=p) (w:=w) (u:=u) (b:=timePrecision L A C) hk U) := by
  intro hw hc e
  have hL := (interaction_ready ht).1
  have hc₁ : Retained.coefficient A C ≤ L :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).2).2).1
  have he : (2*bill (A+1+1) (growth C))^2 ≤ L :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).2).1).2
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right ..
  have hs := (chosen_regime hL ha (growth_bound hD) hg hr).2.1
  have hi := fun i => Restrict.actual (hj'.trans hw) hj hw hc hL (hj.trans hj')
    (OriginalAlphabet.size_eq hg hr) hs (Retained.weight_bound _ i) he dual (hf i)
  obtain ⟨u,U,hu⟩ := simultaneous (b:=timePrecision L A C) hi
  exact ⟨u,U,retain.{ι} (u:=u) hk hj' (hj.trans hj') hL hD hc₁ hu⟩

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Polarity
section

/-! Complement the retained orientation qubit to alternate the active branch of a pair of unconditional calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open NandCompiler (zeros)
open SmallUniform (bitNot not_run uniform_not)
open Toffoli (flipAt flip_same flip_other flip_twice)
open Control (pack pack_left pack_right split_pack)
open GridFlagAux (pack_zero)
variable {m : ℕ}

def toggle (n : ℕ) : Circuit (1+n) :=
  [bitNot (front 1 n (.inr 0))]

theorem toggle_pack (t : Bits 1) (x : Bits n) :
    run (toggle n) (ket (pack (front 1 n) t x)) =
      ket (pack (front 1 n) (flipAt 0 t) x) := by
  rw [toggle,not_run]
  apply congrArg ket
  funext i
  obtain ⟨i,rfl⟩ := (front 1 n).surjective i
  cases i with
  | inl i =>
    rw [flip_other (fun hh => Sum.inl_ne_inr ((front 1 n).injective hh)),
      pack_left,pack_left]
  | inr i =>
    rw [Subsingleton.elim i 0,flip_same,pack_right,pack_right,flip_same]

theorem toggle_at (t : Bits 1) (ψ : Space (1+n)) :
    split (front 1 n) (run (toggle n) ψ) t =
      split (front 1 n) ψ (flipAt 0 t) := by
  apply PiLp.ext
  intro x
  have hi (v : Bits (1+n)) (φ : Space (1+n)) : inner ℂ (ket v) φ = φ v := ExactThree.ket_inner v φ
  have hh := (run (toggle n)).inner_map_map (ket (pack (front 1 n) (flipAt 0 t) x)) ψ
  rw [toggle_pack,flip_twice,hi,hi] at hh
  rw [split_pack,split_pack]
  exact hh

theorem toggle_uniform {N : ℕ → ℕ} (hN : EffectiveLibraryBits.Fast N) :
    Generation.Uniform SmallEraseTM.parameters (fun z => 1+N z) (fun z => toggle (N z)) := by
  apply uniform_not (i:=fun z => front 1 (N z) (.inr 0))
    (OriginalAlphabet.GridPrinter.fadd (EffectiveLibraryBits.fast_const 1) hN)
  exact EffectiveLibraryBits.fast_const 0

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Reindex
section

/-! A total binary reindexing supplies the requested row to the machine for single pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

def aligned (hb : ∀ z, R z ≤ H z) (V : ∀ i, ℕ → Circuit (N i+W i)) (z i : ℕ) :=
  V z (liftDigit (hb z) (Select.digit (by omega : 0 < R z+1+2) i)).val

theorem aligned_uniform (hR : Fast R) (hH : Fast H) (hb : ∀ z, R z ≤ H z)
    (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters _ (indexed (aligned hb V)) := by
  let r := fun z : ℕ => z.unpair.1
  let i := fun z : ℕ => Select.digit (by omega : 0 < R (r z)+1+2) z.unpair.2
  let f := fun z : ℕ => Nat.pair (r z) (liftDigit (hb (r z)) (i z)).val
  have hr : Fast r := TMPair.unpair.fst
  have hi : Fast (fun z => (i z).val) :=
    PulseAddress.fmod TMPair.unpair.snd (fadd (fadd (hR.comp hr) (fast_const 1)) (fast_const 2))
  have hf : Fast f :=
    pair_nat hr (fast_lift (hR.comp hr) (hH.comp hr) (fun z => hb (r z)) i hi)
  refine GridPrinter.Request.change_width (uniform_reindex hV hf) ?_ ?_
  · intro z
    simp only [f,Nat.unpair_pair,r]
  intro z
  have hd {u v : ℕ × ℕ} (he : u = v) : HEq (V u.1 u.2) (V v.1 v.2) := by
    subst v
    rfl
  exact hd (u:=(f z).unpair) (v:=(r z,(liftDigit (hb (r z)) (i z)).val)) (Nat.unpair_pair _ _)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Invoice
section

/-! In the realized binary time circuit the ordinary charge covers both
data swaps, while the number and sizes of embedded calls are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι
open HaarFinalParam (power)
open Visit (solved copied earlier)
open PulseAddress (Supplies TapeData Used)
open Restrict (invoked cost fit)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (controls parts)
open Restrict (poly sparse_rows dense_rows sparse_rate dense_rate receipt fitsInvoice)

def paid (Z : Circuit s) (L : ℕ) (hk : 0 < K)
    (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (dual : Bool) (A C : ℝ) : Prop :=
  let b := timePrecision L A C
  let n := dataWidth K p w
  let f := packet h hw hc
  let price := K*(poly A C).eval L
  let d := Visit.controls K L D - 1
  let lib := parts Z (interactionBlock K L D) d
  let vs := Visit.transcript K L D A C dual
  ∃ u, ∃ U : Fin (b+2) → Circuit (n+u),
    let V := circuit (p:=p) (w:=w) (u:=u) (b:=timePrecision L A C) hk U
    (∃ c ≤ price, Billed lib V c vs ∧ Billed lib (dagger V) c vs) ∧
    V.length ≤ price + vs.length * (22^d*Z.length) ∧
    (dagger V).length = V.length ∧
    ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → Restrict.Raw p w K j D),
      (∀ i r, v i r ≠ 0 → |x i r| ≤ 1 ∧ Retained.bits b (x i r) = r) →
      HasSum (fun i => ∑ r, ‖v i r‖^2) 1 →
      let w' := fun i r => act dual (x i r) (v i r)
      let e' := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (b+2)
      let ef := fun i => ‖defect V e' (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger V) e' (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem pay {hk : 0 < K} {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hL : 1 ≤ L)
    (hz : ∃ u, ∃ U : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u),
      correct.{ι} (u:=u) Z d q (cost K p w L B (A+1+1) (growth C)) L h hw hc dual A C
        (circuit (p:=p) (w:=w) (u:=u) (b:=timePrecision L A C) hk U))
    (hu : d+1 = Visit.controls K L D)
    (hq : (timePrecision L A C+2)*q = (Visit.calls K L D A C dual).length)
    (hb : (timePrecision L A C+2)*(22*cost K p w L B (A+1+1) (growth C)) ≤ K*(poly A C).eval L) :
    paid.{ι} Z L hk h hw hc dual A C := by
  obtain ⟨u,U,⟨r,hv,tc⟩,_,he⟩ := hz
  have hu' : d = Visit.controls K L D-1 := by omega
  have hp := hv.trans (tariff hL p w hb)
  rw [hu',hq] at tc
  refine ⟨u,U,⟨r,hp,Visit.both_paid _ tc⟩,?_,dagger_cost _,he⟩
  rw [Visit.transcript,List.length_replicate]
  exact (Visit.total_price tc).trans (Nat.add_le_add_right hp _)

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Fork
section

/-! Both drivers run at their original tensor control depth. Only the selected one receives the clock and the data. The other one receives a blank register. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open NandCompiler (zeros)
open SmallUniform (bitNot not_run uniform_not)
open Toffoli (flipAt flip_same flip_other flip_twice)
open Control (pack pack_left pack_right split_pack)
open GridFlagAux (pack_zero)
variable {m : ℕ}
open Select (on off branch)
open PulseGrid (extendCircuit extend_defect extend_length)

def fork (hn : 0 < n) (a : ℕ) (V : Bool → Circuit (n+a)) :=
  play hn a (0 : Fin 1) (V true) ++ toggle (n+(n+a)) ++
  play hn a (0 : Fin 1) (V false) ++ toggle (n+(n+a))

def both (n a : ℕ) (V : Bool → Circuit (n+a)) (b : Bool) : UnitaryOn (n+(n+a)) :=
  (Select.branch n a (V true) b).trans (Select.branch n a (V false) (!b))

theorem fork_at (hn : 0 < n) (V : Bool → Circuit (n+a))
    (ψ : Space (1+(n+(n+a)))) (t : Bits 1) :
    split (front 1 (n+(n+a))) (run (fork hn a V) ψ) t =
      both n a V (t 0) (split (front 1 (n+(n+a))) ψ t) := by
  rw [fork,run_append,run_append,run_append,toggle_at,played,toggle_at,flip_twice,played,flip_same]
  rfl

theorem fork_cost (hn : 0 < n) {V : Bool → Circuit (n+a)}
    {f : Bool → ℕ} (hv : ∀ b, budget Z d (V b) (f b) B) :
    budget Z d (fork hn a V) (f true+f false) (2*(14*n+B+1)) ∧
    (fork hn a V).length = 2*(14*n+1)+(V true).length+(V false).length := by
  have ht := Visit.ordinary Z d (toggle (n+(n+a)))
  have he : (toggle (n+(n+a))).length = 1 := rfl
  have hh := (((play_budget hn (0 : Fin 1) (hv true)).join ht).join
    (play_budget hn (0 : Fin 1) (hv false))).join ht
  rw [he,Nat.add_zero,Nat.add_zero] at hh
  refine ⟨hh.mono (by omega),?_⟩
  rw [fork,List.length_append,List.length_append,List.length_append,play_price,play_price,he]
  omega

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Printer
section

/-! Print the exact signed-control sequence for every clock width and precision, without a new control on a tensor-power subroutine. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

def emit (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (V : ∀ i, ℕ → Circuit (N i+W i)) (z : ℕ) :=
  drive (hb z) (hn z) (W z) (fun i => V z i.val)

def command (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (V : ∀ i, ℕ → Circuit (N i+W i)) (z i : ℕ) :=
  play (hn z) (W z) (addresses (R z) (Select.digit (by omega) i)) (aligned hb V z i)

theorem rows_eq (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (V : ∀ i, ℕ → Circuit (N i+W i)) :
    SmallUniform.rows (command hb hn V) (fun z => R z+1+2) = emit hb hn V := by
  funext z
  dsimp only [SmallUniform.rows,emit,drive,scan]
  rw [← Select.digits (by omega : 0 < R z+1+2),List.flatMap_map]
  rfl

theorem emit_uniform (hN : Fast N) (hR : Fast R) (hH : Fast H) (hW : Fast W)
    (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z) (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters (fun z => 2*R z+4+(N z+(N z+W z))) (emit hb hn V) := by
  let r := fun z : ℕ => z.unpair.1
  let i := fun z : ℕ => Select.digit (by omega : 0 < R (r z)+1+2) z.unpair.2
  have hr : Fast r := TMPair.unpair.fst
  have hP := fadd (fmul (fast_const 2) hR) (fast_const 4)
  have hQ := fadd (fadd hR (fast_const 1)) (fast_const 2)
  have hi : Fast (fun z => (i z).val) := PulseAddress.fmod TMPair.unpair.snd (hQ.comp hr)
  have hg : Uniform parameters _ (indexed (command hb hn V)) :=
    play_uniform (N:=fun z => N (r z)) (P:=fun z => 2*R (r z)+4) (W:=fun z => W (r z))
      (F:=indexed (aligned hb V)) (I:=fun z => addresses _ (i z))
      (hN.comp hr) (hP.comp hr) (hW.comp hr) (fast_wire (hR.comp hr) i hi) (fun z => hn (r z))
      (aligned_uniform hR hH hb hV)
  rw [← rows_eq]
  refine uniform_range _ (fadd hP (fadd hN (fadd hN hW))) hQ ?_ hg
  intro z
  rw [rows_eq,emit,drive,scan_length,List.length_finRange]
  exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (hn z))).trans (Nat.le_add_right ..)

theorem undo_uniform (hN : Fast N) (hR : Fast R) (hH : Fast H) (hW : Fast W)
    (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z) (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters (fun z => 2*R z+4+(N z+(N z+W z))) (fun z => dagger (emit hb hn V z)) :=
  TMAdjoint.uniform_dagger (emit_uniform hN hR hH hW hb hn hV)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Both
section

/-! Both regimes use a single, explicit retained-time program. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι
open HaarFinalParam (power)
open Visit (solved copied earlier)
open PulseAddress (Supplies TapeData Used)
open Restrict (invoked cost fit)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (controls parts)
open Restrict (poly sparse_rows dense_rows sparse_rate dense_rate receipt fitsInvoice)

theorem install (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hk : 0 < K) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hz : solved Z (interactionGroup K L D) L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    paid.{ι} Z L hk (hj'.trans hw) hw hc dual A C := by
  unfold interactionGroup at hz
  rcases le_or_gt (2^bits L countPower D) K with hs|hs
  · rw [← hr] at hz
    have hf := Restrict.dense_rows hg hr hA (hj.trans hj') hD ht hz hb
    refine pay ((by decide : 1 ≤ 240).trans (interaction_ready ht).1) (assemble.{ι} hg hr hk hj hj' hD ht hf) ?_ ?_ (dense_rate hg hr hA hD hK ht hs)
    · rw [Visit.controls,if_pos hs]
    · rw [Visit.calls,Visit.size,Visit.width,if_pos hs,← hg]
      rfl
  · have hr' : 1 = Moments.groupSize K (bits L countPower D) :=
      (Moments.sparse_group_size hs.le).symm
    have hw : w = 0 := Nat.pow_right_injective (by decide : 1 < 2) (hr.trans hr'.symm)
    subst w
    rw [← hr'] at hz
    have he : K < 2^p := hs.trans_eq (by rw [← OriginalAlphabet.size_eq hg hr,pow_zero,mul_one])
    have hf := Restrict.sparse_rows he hk hg hr' hA (hj.trans hj') hD ht hz hb
    refine pay ((by decide : 1 ≤ 240).trans (interaction_ready ht).1) (assemble.{ι} hg hr hk hj hj' hD ht hf) ?_ ?_ (sparse_rate hg hr' hA hD hK ht he hk)
    · rw [Visit.controls,if_neg hs.not_ge]
    · rw [Visit.calls,Visit.size,Visit.width,if_neg hs.not_ge]
      rfl

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Both
section

/-! The active and idle errors add in norm. An idle call following the active one is estimated on the ideal output. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open NandCompiler (zeros)
open SmallUniform (bitNot not_run uniform_not)
open Toffoli (flipAt flip_same flip_other flip_twice)
open Control (pack pack_left pack_right split_pack)
open GridFlagAux (pack_zero)
variable {m : ℕ}
open Select (on off branch)
open PulseGrid (extendCircuit extend_defect extend_length)

theorem both_error (V : Bool → Circuit (n+a)) (x y : Space n) (b : Bool)
    (hy : ‖y‖ = ‖x‖)
    (hc : ∀ i, ‖defect (V i) (Nat.le_add_right n a) (ket (zeros n)) (ket (zeros n))‖ ≤ δ)
    (ha : ‖defect (V b) (Nat.le_add_right n a) x y‖ ≤ ‖x‖*δ) :
    ‖both n a V b (Model.clean n (n+a) x) - Model.clean n (n+a) y‖ ≤ ‖x‖*(δ+δ) := by
  simp only [defect,ReachPad_add] at hc ha
  rw [both,LinearIsometryEquiv.trans_apply,mul_add]
  cases b
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      (Select.branch n a (V false) true (Model.clean n (n+a) x)) _).trans ?_
    simp only [Bool.not_false, Bool.not_true]
    rw [← map_sub,LinearIsometryEquiv.norm_map,Select.off,Select.on]
    exact add_le_add (mul_le_mul_of_nonneg_left (hc true) (norm_nonneg x)) ha
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      (Select.branch n a (V false) false (Model.clean n (n+a) y)) _).trans ?_
    simp only [Bool.not_false, Bool.not_true]
    rw [← map_sub,LinearIsometryEquiv.norm_map,Select.on,Select.off,hy]
    exact add_le_add ha (mul_le_mul_of_nonneg_left (hc false) (norm_nonneg x))

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Interaction
section

/-! A complete physical instance for the retained original alphabet
with only the time switches implemented as controlled transpositions.
The separate typed generator for these switches is Select.table_uniform. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι
open HaarFinalParam (power)
open Visit (solved copied earlier)
open PulseAddress (Supplies TapeData Used)
open Restrict (invoked cost fit)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (controls parts)
open Restrict (poly sparse_rows dense_rows sparse_rate dense_rate receipt fitsInvoice)

open Visit.Printer
open WithBank (aim aim_le)
variable {σ : ℝ}

theorem interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
    let a := growth C
    let B := Tape.inner (A+1)
    let T := aim A a
    A ≤ T ∧
    ∃ Q : All.clocks B a, Outputs T C dual Q ∧
    ∃ F G : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           let b := interactionBlock K L D
           let z := directFourier b L a (innerGoal T) F s
           let V := Visit.Printer.print T C dual Q x
           ∀ ht : allSizes T C ≤ L, ∀ hx : 0 < K, 1 ≤ D →
             ∀ hD : (D:ℝ) ≤ Real.exp (C*L), (K:ℝ) ≤ Real.exp (C*L) →
             ∃ o, ∃ U : Circuit o, (U.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved U (interactionGroup K L D) L a (innerGoal T) ∧
             ∃ t : TapeValues T C dual x,
               All.Copies T C (T+1+1) dual Q x t ∧ PerVisit T C dual Q x hx t ∧
               Supplies L D T C a dual (All.readTape t) ∧
               V.length + (dagger V).length ≤ K*(clockBudget T C B).eval L ∧
               Ledger K L D T C dual ∧ fitsInvoice K L D T C dual ∧
               ∀ (p w j : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
                 (hr : 2^w = Moments.groupSize K (bits L countPower D)),
                 1 ≤ j → ∀ hj : j ≤ D,
                 let hw := width_le hg hr
                 let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj
                 paid.{ι} U L hx (hj.trans hw) hw hc dual T C := by
  intro a B T
  obtain ⟨ht,Q,hq,F,G,s,E,hF,hG,H⟩ := counted_interaction.{0} hσ hA C dual
  refine ⟨ht,Q,hq,F,G,s,E,hF,hG,?_⟩
  intro x L D K b z V hl hx hd hD hK
  obtain ⟨o,U,hU,hsol,t,hc,hv,hs,hp,hr,hw⟩ := H x hl hx hd hD hK
  have hm := receipt (interaction_ready hl).1 (hw 0 0 1 (Nat.zero_le _) (Nat.zero_le _) le_rfl hd)
  refine ⟨o,U,hU,hsol,t,hc,hv,hs,hp,hr,hm,?_⟩
  exact fun _ _ _ hg hr hj hj' =>
    install.{ι} hg hr hj hj' hx (hA.trans_le ht) hD hK hl hsol hs

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Pair
section

/-! A coherent superposition of the two orientations costs two drivers and two flips. No extra layer of tensor controls is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open NandCompiler (zeros)
open SmallUniform (bitNot not_run uniform_not)
open Toffoli (flipAt flip_same flip_other flip_twice)
open Control (pack pack_left pack_right split_pack)
open GridFlagAux (pack_zero)
variable {m : ℕ}
open Select (on off branch)
open PulseGrid (extendCircuit extend_defect extend_length)

theorem fork_error (hn : 0 < n) (V : Bool → Circuit (n+a)) (x y : Space (1+n))
    (hδ : 0 ≤ δ)
    (hc : ∀ i, ‖defect (V i) (Nat.le_add_right n a) (ket (zeros n)) (ket (zeros n))‖ ≤ δ)
    (ha : ∀ r, let v := split (front 1 n) x r
               let w := split (front 1 n) y r
               ‖w‖ = ‖v‖ ∧ ‖defect (V (r 0)) (Nat.le_add_right n a) v w‖ ≤ ‖v‖*δ) :
    ‖defect (fork hn a V) (Nat.add_le_add_left (Nat.le_add_right n (n+a)) 1) x y‖ ≤
      ‖x‖*(δ+δ) := by
  apply front_bound (Nat.le_add_right n (n+a)) _ x y (by positivity)
  intro r ψ hψ
  rw [fork_at,hψ,ReachPad_add]
  exact both_error V _ _ (r 0) (ha r).1 hc (ha r).2

variable {M : Bool → ℕ}

def arms (n : ℕ) (M : Bool → ℕ) (V : ∀ i, Circuit (M i)) (i : Bool) :=
  extendCircuit (by cases i <;> omega : M i ≤ n+(M true+M false)) (V i)

def duplex (hn : 0 < n) (M : Bool → ℕ) (V : ∀ i, Circuit (M i)) :=
  fork hn (M true+M false) (arms n M V)

theorem duplex_cost (hn : 0 < n) {V : ∀ i, Circuit (M i)}
    {f : Bool → ℕ} (hv : ∀ b, budget Z d (V b) (f b) B) :
    budget Z d (duplex hn M V) (f true+f false) (2*(14*n+B+1)) ∧
    (duplex hn M V).length = 2*(14*n+1)+(V true).length+(V false).length := by
  have hh := fork_cost (a:=M true+M false) (V:=arms n M V) (f:=f) hn
    (fun b => Visit.extend (hv b) _)
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [arms,arms,extend_length,extend_length]

theorem duplex_error (hn : 0 < n) (V : ∀ i, Circuit (M i)) (x y : Space (1+n))
    (hδ : 0 ≤ δ) (hw : ∀ i, n ≤ M i)
    (hc : ∀ i, ‖defect (V i) (hw i) (ket (zeros n)) (ket (zeros n))‖ ≤ δ)
    (ha : ∀ r, let v := split (front 1 n) x r
               let w := split (front 1 n) y r
               ‖w‖ = ‖v‖ ∧ ‖defect (V (r 0)) (hw (r 0)) v w‖ ≤ ‖v‖*δ) :
    ‖defect (duplex hn M V) (Nat.add_le_add_left (Nat.le_add_right n (n+(M true+M false))) 1)
      x y‖ ≤ ‖x‖*(δ+δ) := by
  apply fork_error hn (arms n M V) x y hδ
  · intro i
    exact (extend_defect (hw i) _ (V i) _ _).trans_le (hc i)
  intro r
  exact ⟨(ha r).1,(extend_defect (hw _) _ (V _) _ _).trans_le (ha r).2⟩

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Spot
section

/-! Locate any fixed pair of active words, in order, inside the common retained-time domain. Neither occupied length is supplied to the gate printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

def atSector (i : Sectors p w K) (v : Block j D i) : Restrict.Raw p w K j D :=
  PiLp.single 2 i v

theorem here (i : Sectors p w K) (v : Block j D i) : atSector i v i = v :=
  PiLp.single_eq_same _ _ _

theorem away {i r : Sectors p w K} (he : r ≠ i) (v : Block j D i) :
    atSector i v r = 0 := PiLp.single_eq_of_ne _ he _

theorem at_action (i : Sectors p w K) (v : Block j D i) (dual : Bool) (t : ℝ) :
    act dual t (atSector i v) = atSector i (evolution _ _ j D dual t v) := by
  apply PiLp.ext
  intro r
  change evolution _ _ j D dual t (atSector i v r) = _
  by_cases h : r = i
  · subst r
    rw [here,here]
  rw [away h,away h,map_zero]

def spot : {k l : ℕ} → Frame p w K k → Frame p w K l →
    State k l j D → Restrict.Raw p w K j D
  | _,_,.sites s z,.sites t r,v => atSector (⟨s,z⟩,⟨t,r⟩) v

theorem spot_action (c : Frame p w K k) (f : Frame p w K l)
    (v : State k l j D) (dual : Bool) (t : ℝ) :
    act dual t (spot c f v) = spot c f (evolution k l j D dual t v) := by
  cases c with
  | sites s z =>
    cases f with
    | sites t' r => exact at_action (p:=p) (w:=w) (K:=K) (j:=j) (D:=D) (⟨s,z⟩,⟨t',r⟩) v dual t

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Pair TM
section

/-! Generate the two drivers in order on a common physical width. Printing the two swaps and toggles is charged to the actual output length. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

variable {S : Bool → ℕ → ℕ} {J : ∀ i z, Circuit (S i z)}

theorem fork_uniform (hN : Fast N) (hW : Fast W) (hn : ∀ z, 0 < N z)
    {U : ∀ z, Bool → Circuit (N z+W z)}
    (hu : ∀ i, Uniform parameters _ (fun z => U z i)) :
    Uniform parameters _ (fun z => fork (hn z) (W z) (U z)) := by
  have ht := toggle_uniform (fadd hN (fadd hN hW))
  have hp (i : Bool) := play_uniform hN (fast_const 1) hW (I:=fun _ => (0 : Fin 1))
    (fast_const 0) hn (hu i)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (hp true) ht) (hp false)) ht

theorem duplex_uniform (hN : Fast N) (hS : ∀ i, Fast (S i)) (hn : ∀ z, 0 < N z)
    (hJ : ∀ i, Uniform parameters _ (J i)) :
    Uniform parameters _ (fun z => duplex (hn z) (fun i => S i z) (fun i => J i z)) := by
  have hf := fadd (hS true) (hS false)
  refine fork_uniform (U:=fun z => arms (N z) (fun i => S i z) (fun i => J i z)) hN hf hn ?_
  intro i
  exact Physical.extend_uniform (fadd hN hf) _ (hJ i)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Frame
section

/-! The physical packet for a single summand is the ordinary letter inclusion on live sites and the original spare data everywhere else. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

theorem read_sector (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (i : Sectors p w K) (v : Block j D i) :
    Restrict.rawMap h hw hc (atSector i v) = wordPart i (pad _ _ (inside h) hw v) := by
  change Restrict.data h hw hc (atSector i v) = _
  unfold Restrict.data encodeWords collect
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · change wordPart i (pad _ _ (inside h) hw (atSector i v i)) = _
    rw [here]
  intro t _ ht
  change wordPart t (pad _ _ (inside h) hw (atSector i v t)) = _
  rw [away ht,map_zero,map_zero]

theorem read_frame (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (c : Frame p w K k) (f : Frame p w K l) (v : State k l j D) :
    packet h hw hc (spot c f v) =
      transport (wires K p w).symm (registerPair c f (pad k l (inside h) hw v)) := by
  change transport (wires K p w).symm (Restrict.rawMap h hw hc _) = _
  cases c with
  | sites s z =>
    cases f with
    | sites t r =>
      rw [spot,read_sector]
      rfl

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Expansion
section

/-! Expansion on the original alphabet only. No larger-alphabet term outside the image contributes. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

theorem packet_sum (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (c : Frame p w K k) (f : Frame p w K l) (v : State k l j D) :
    packet h hw hc (spot c f v) =
      ∑ z : Word k j × Word l j, v.val z •
        ket (words (paired c f (pairWords k l (inside h) z))) := by
  rw [read_frame,registerPair,map_sum]
  symm
  refine Fintype.sum_of_injective _ (pairWords k l (inside h)).injective _ _ ?_ ?_
  · intro u hu
    change transport _ (padJoint k l (inside h) v.val u • _) = _
    rw [OriginalAlphabet.padJoint_out _ _ _ hu,zero_smul,map_zero]
    rfl
  rintro ⟨a,b⟩
  rw [map_smul,transport_ket,Equiv.symm_symm,order]
  exact congrArg (fun z : ℂ => z • ket (words (paired c f (pairWords k l (inside h) (a,b)))))
    (OriginalAlphabet.padJoint_read (inside h) v.val a b).symm

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Sites
section

/-! Identify the frame for an ordered inclusion of the occupied positions into a larger physical word. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open OriginalAlphabet (word)
variable {s : Bits K} {t : Finset (Fin n)}

theorem choose_sites (h : j ≤ 2^p*2^w) (e : (occupied s).card = k)
    (z : Outside (occupied s) j) :
    ∃ c : Frame p w K k, ∀ (x : Word k j) (u : Word K j),
      (∀ i : Fin k, u ((occupied s).orderIsoOfFin e i).val = x i) →
      (∀ i : ↥((occupied s)ᶜ : Finset (Fin K)), u i.val = z i) →
      c.fill (OriginalAlphabet.word k (inside h) x) = (s,OriginalAlphabet.word K (inside h) u) := by
  subst k
  let r : Spare p w s := fun i => inside h (z i)
  refine ⟨.sites s r,?_⟩
  intro x u hx hu
  have he : wordEquiv (occupied s) (OriginalAlphabet.word K (inside h) u) = (r,OriginalAlphabet.word _ (inside h) x) := by
    apply Prod.ext
    · exact funext fun i => congrArg (inside h) (hu i)
    · exact funext fun i => congrArg (inside h) (hx i)
  exact Prod.ext rfl ((congrArg (wordEquiv (occupied s)).symm he.symm).trans
    ((wordEquiv (occupied s)).symm_apply_apply _))

theorem image_order (e : Fin K ↪o Fin n) (et : t = (occupied s).image e)
    (he : (occupied s).card = t.card) (i : Fin t.card) :
    e ((occupied s).orderIsoOfFin he i).val = (t.orderIsoOfFin rfl i).val := by
  have h : (fun j => e ((occupied s).orderIsoOfFin he j).val) = t.orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique rfl ?_ (e.strictMono.comp ((occupied s).orderEmbOfFin he).strictMono)
    intro j
    apply (show (occupied s).image e ⊆ t from et.ge)
    exact Finset.mem_image.mpr ⟨_,((occupied s).orderIsoOfFin he j).property,rfl⟩
  exact congrFun h i

theorem image_frame (h : j ≤ 2^p*2^w) (e : Fin K ↪o Fin n) (et : t = (occupied s).image e)
    (z : Outside (occupied s) j) :
    ∃ c : Frame p w K t.card, ∀ u : Word n j,
      (∀ i : ↥((occupied s)ᶜ : Finset (Fin K)), u (e i.val) = z i) →
      c.fill (OriginalAlphabet.word _ (inside h) (wordEquiv t u).2) = (s,OriginalAlphabet.word K (inside h) (u ∘ e)) := by
  have he : (occupied s).card = t.card := by rw [et,Finset.card_image_of_injective _ e.injective]
  obtain ⟨c,hc⟩ := choose_sites h he z
  exact ⟨c,fun u hu => hc _ (u ∘ e) (fun i => congrArg u (image_order e et he i)) hu⟩

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Outside
section

/-! Restrict the same spectator assignment to the two halves of the query input. The only assumptions concern register order and disjointness. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

theorem untouched (e : Fin K ↪o Fin n) (et : t = (occupied s).image e)
    (er : ∀ i, e i ∉ u) (i : ↥((occupied s)ᶜ : Finset (Fin K))) :
    e i.val ∈ (t ∪ u)ᶜ := by
  apply Finset.mem_compl.mpr
  intro h
  rcases Finset.mem_union.mp h with h|h
  · rw [et] at h
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
    exact Finset.mem_compl.mp i.property (e.injective he ▸ ha)
  exact er _ h

theorem half_frame (h : j ≤ 2^p*2^w) (e : Fin K ↪o Fin n) (et : t = (occupied s).image e)
    (er : ∀ i, e i ∉ u) (hr : r = t ∪ u) (z : Outside r j) :
    ∃ f : Frame p w K t.card, ∀ v : Word n j, (wordEquiv r v).1 = z →
      f.fill (OriginalAlphabet.word _ (inside h) (wordEquiv t v).2) =
        (s,OriginalAlphabet.word K (inside h) (v ∘ e)) := by
  subst r
  let w' : Outside (occupied s) j := fun i => z ⟨_,untouched e et er i⟩
  obtain ⟨f,hf⟩ := image_frame h e et w'
  exact ⟨f,fun v hv => hf v (fun i => congrFun hv ⟨_,untouched e et er i⟩)⟩

theorem missing_left (c : Controls b K) (i : Fin K) :
    Fin.castAdd K i ∉ QueryPhysical.right c := by
  intro h
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
  have hv : K + a.val = i.val := congrArg Fin.val ha
  omega

theorem missing_right (c : Controls b K) (i : Fin K) :
    Fin.natAdd K i ∉ QueryPhysical.left c := by
  intro h
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
  have hv : a.val = K + i.val := congrArg Fin.val ha
  omega

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Halves
section

/-! The two frames are bookkeeping only. Every physical input uses the same sitewise inclusion, regardless of the inactive letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

open QueryPhysical (left right masks)
open FourierSchur.PulseSlot.Masked (merge_extract slice_evolution supported slice_norm)

def includeWord (h : j ≤ 2^p*2^w) (c : Controls b K) (v : Word (K+K) j) : Pair p w K :=
  ((c.2.2.1,OriginalAlphabet.word K (inside h) (v ∘ Fin.castAdd K)),
   (c.2.2.2,OriginalAlphabet.word K (inside h) (v ∘ Fin.natAdd K)))

abbrev inactive (c : Controls b K) (j : ℕ) := Rest (left c) (right c) j

def combineSites (c : Controls b K) (z : inactive c j)
    (x : Word (left c).card j × Word (right c).card j) : Word (K+K) j :=
  FourierSchur.PulseSlot.Masked.merge (left c) (right c) z x.1 x.2

theorem frames (h : j ≤ 2^p*2^w) (c : Controls b K) (z : inactive c j) :
    ∃ a : Frame p w K (left c).card, ∃ f : Frame p w K (right c).card,
      ∀ x : Word (left c).card j × Word (right c).card j,
        paired a f (pairWords _ _ (inside h) x) = includeWord h c (combineSites c z x) := by
  obtain ⟨a,ha⟩ := half_frame (s:=c.2.2.1) (t:=left c) (u:=right c) h (Fin.castAddOrderEmb K)
    rfl (missing_left c) rfl z
  obtain ⟨f,hf⟩ := half_frame (s:=c.2.2.2) (t:=right c) (u:=left c) h (Fin.natAddOrderEmb K)
    rfl (missing_right c) (Finset.union_comm _ _) z
  refine ⟨a,f,?_⟩
  rintro ⟨x,y⟩
  have he := extract_merge (masks c).1 z x y
  have hr := congrArg Prod.fst he
  have h₁ := congrArg Prod.fst (congrArg Prod.snd he)
  have h₂ := congrArg Prod.snd (congrArg Prod.snd he)
  unfold FourierSchur.PulseSlot.Masked.extract at hr h₁ h₂
  have hleft := ha (FourierSchur.PulseSlot.Masked.merge (left c) (right c) z x y) hr
  have hright := hf (FourierSchur.PulseSlot.Masked.merge (left c) (right c) z x y) hr
  dsimp only at h₁ h₂
  rw [h₁] at hleft
  rw [h₂] at hright
  exact Prod.ext hleft hright

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Data
section

/-! The physical inclusion of the full input word is isometric even with arbitrary superposition of the unoccupied letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

open QueryPhysical (left right masks)
open FourierSchur.PulseSlot.Masked (merge_extract slice_evolution supported slice_norm)

open QueryPhysical (Sections Supported)
abbrev localData (p w K : ℕ) := OriginalAlphabet.dataSize K K (digits p w)

def onData (h : j ≤ 2^p*2^w) (c : Controls b K) (v : QueryPhysical.Words K j) :
    Space (localData p w K) :=
  ∑ z : Word (K+K) j, v z • ket (words (includeWord h c z))

theorem include_inj (h : j ≤ 2^p*2^w) (c : Controls b K) :
    Function.Injective (fun v => words (includeWord h c v)) := by
  intro x y he
  have hh : includeWord h c x = includeWord h c y := by
    apply BitCircuit.Encoding.inj
    apply (wires K p w).surjective.injective_comp_right
    exact (order _).trans (he.trans (order _).symm)
  have hl := congrArg Prod.snd (congrArg Prod.fst hh)
  have hr := congrArg Prod.snd (congrArg Prod.snd hh)
  funext i
  cases i using Fin.addCases with
  | left i => exact (inside h).injective (congrFun hl i)
  | right i => exact (inside h).injective (congrFun hr i)

theorem onData_norm (h : j ≤ 2^p*2^w) (c : Controls b K) (v : QueryPhysical.Words K j) :
    ‖onData h c v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [onData,ShuffleLift.norm_basis _ (include_inj h c),EuclideanSpace.norm_sq_eq]

abbrev grid (c : Controls b K) (j : ℕ) :=
  Word (left c).card j × Word (right c).card j

def atRest (h : j ≤ 2^p*2^w) (c : Controls b K) (z : inactive c j)
    (v : HaarPair.Joint (left c).card (right c).card j) : Space (localData p w K) :=
  ∑ x : grid c j, v x • ket (words (includeWord h c (combineSites c z x)))

theorem expand_data (h : j ≤ 2^p*2^w) (c : Controls b K) (v : QueryPhysical.Words K j) :
    onData h c v = ∑ z : inactive c j, atRest h c z (slice (left c) (right c) z v) := by
  unfold onData atRest
  rw [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (FourierSchur.PulseSlot.Masked.partition (masks c).1 j).symm _ _
    (fun _ => rfl)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Active
section

/-! Intertwine the Hecke query Hamiltonian and both orientations of the actual pulse in the common input domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

open QueryPhysical (left right masks)
open FourierSchur.PulseSlot.Masked (merge_extract slice_evolution supported slice_norm)

open QueryPhysical (Sections Supported)
def moved (c : Controls b K) (D : ℕ) (t : ℝ) (v : QueryPhysical.Words K j) :=
  QueryPrecision.evolution (QueryPrecision.interaction j (left c) (right c) c.2.1) D t v

theorem slice_packet (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Sections b K j) (hv : Supported D v) (c : Controls b K) (z : inactive c j) :
    ∃ u : Restrict.Raw p w K j D,
      packet h hw hc u = atRest h c z (slice (left c) (right c) z (v c)) ∧
      ∀ t : ℝ, packet h hw hc (act c.2.1 t u) =
        atRest h c z (slice (left c) (right c) z (moved c D t (v c))) := by
  obtain ⟨a,f,hf⟩ := frames h c z
  let w₀ : State (left c).card (right c).card j D :=
    ⟨slice (left c) (right c) z (v c),supported v hv c z⟩
  have he (u : State (left c).card (right c).card j D) :
      packet h hw hc (spot a f u) = atRest h c z u.val := by
    rw [packet_sum,atRest]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf]
  refine ⟨spot a f w₀,he w₀,fun t => ?_⟩
  rw [spot_action,he,moved,slice_evolution (masks c).1]
  exact congrArg (atRest h c z) (OriginalAlphabet.full_evolution c.2.1 D t w₀).symm

theorem act_sum {I : Type} [Fintype I] (u : I → Restrict.Raw p w K j D)
    (dual : Bool) (t : ℝ) :
    act dual t (∑ z, u z) = ∑ z, act dual t (u z) := by
  apply PiLp.ext
  intro i
  change evolution _ _ j D dual t ((∑ z, u z) i) = _
  simp only [WithLp.ofLp_sum,Finset.sum_apply,map_sum]
  rfl

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Intertwine
section

/-! All spectator assignments are summed before the pulse. The chosen vector works for every real time and the outgoing word has exactly the original query layout. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

open QueryPhysical (left right masks)
open FourierSchur.PulseSlot.Masked (merge_extract slice_evolution supported slice_norm)

open QueryPhysical (Sections Supported)

theorem supported_packet (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Sections b K j) (hv : Supported D v) (c : Controls b K) :
    ∃ u : Restrict.Raw p w K j D,
      ‖u‖ = ‖v c‖ ∧ packet h hw hc u = onData h c (v c) ∧
      ∀ t : ℝ, packet h hw hc (act c.2.1 t u) = onData h c (moved c D t (v c)) := by
  choose f hf hft using slice_packet h hw hc v hv c
  have hi : packet h hw hc (∑ z, f z) = onData h c (v c) := by
    rw [expand_data,map_sum]
    exact Finset.sum_congr rfl fun z _ => hf z
  refine ⟨∑ z, f z,?_,hi,fun t => ?_⟩
  · rw [← (packet h hw hc).norm_map,hi]
    exact onData_norm h c _
  rw [expand_data,act_sum,map_sum]
  exact Finset.sum_congr rfl fun z _ => hft z t

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Slice
section

/-! The signed driver acts on each supported query with its original clock. Zero-amplitude branches impose no time promise. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)

theorem time_eq (v : Sections b K j) (hv : Supported D v) (c : Controls b K) :
    moved c D (decode b (code c.1)) (v c) = pulse D digital v c := by
  by_cases he : v c = 0
  · simp [moved,pulse,he]
  rw [Signed.decode_fixed _ (hv c he).1]
  rfl

theorem drive_slice {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {U : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (v : Sections b K j) (hv : Supported D v) (c : Controls b K)
    (hu : valid (u:=u) (b:=P) Z d q B h hw hc c.2.1 δ U) :
    let n := dataWidth K p w
    let V := drive hb (positive hk p w) u U
    let e := Nat.le_add_right n (n+u)
    let L := front (2*b+4) (n+(n+u))
    ∀ ψ, Model.split L ψ (code c.1) = ReachPad e (onData h c (v c)) →
      ‖Model.split L (run V ψ) (code c.1) -
        ReachPad e (onData h c (pulse D digital v c))‖ ≤ ‖v c‖ * ((b+3:ℕ)*δ) := by
  intro n V e L ψ hψ
  obtain ⟨x,hx,hi,ht⟩ := supported_packet h hw hc v hv c
  rw [← hi] at hψ
  have hh := drive_error (u:=u) hb hk hu (code c.1) x ψ hψ
  rw [hx,ht,time_eq v hv c] at hh
  exact hh

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Clock
section

/-! The clock may be in superposition, including entanglement with all data and with the positions outside the active sets. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)

abbrev Masks (K : ℕ) := Bits K × Bits K

def address (dual : Bool) (m : Masks K) (t : Bits (2*b+4)) : Controls b K :=
  (bitvec _ t,dual,m)

def Represents (h : j ≤ 2^p*2^w) (dual : Bool) (m : Masks K) (v : Sections b K j)
    (x : Space (2*b+4+dataWidth K p w)) : Prop :=
  ∀ t, let c := address (b:=b) dual m t
       split (front (2*b+4) (dataWidth K p w)) x t = onData h c (v c)

theorem clock_error {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {U : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (v : Sections b K j) (hv : Supported D v) (m : Masks K) (hδ : 0 ≤ δ)
    (hu : valid (u:=u) (b:=P) Z d q B h hw hc dual δ U) :
    let n := dataWidth K p w
    let V := drive hb (positive hk p w) u U
    let e := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (2*b+4)
    ∀ x y, Represents h dual m v x → Represents h dual m (pulse D digital v) y →
      ‖defect V e x y‖ ≤ ‖x‖ * ((b+3:ℕ)*δ) := by
  intro n V e x y hx hy
  apply front_bound (Nat.le_add_right n (n+u)) V x y (by positivity)
  intro t ψ hψ
  let c := address (b:=b) dual m t
  have he : code c.1 = t := code_bitvec t
  have hx' : split (front (2*b+4) n) x t = onData h c (v c) := hx t
  have hy' : split (front (2*b+4) n) y t = onData h c (pulse D digital v c) := hy t
  rw [hx',hy']
  erw [onData_norm h c (v c)]
  have hh := drive_slice (u:=u) hb hk v hv c hu ψ
  rw [he] at hh
  rw [hx'] at hψ
  exact hh hψ

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Cold
section

/-! An idle driver sees the vacuum data and the zero time. Its full workspace error is bounded by exactly the same tolerance. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)

theorem blank_at (n k : ℕ) (r : Bits k) :
    split (front k n) (ket (zeros (k+n))) r = if r = zeros k then ket (zeros n) else 0 := by
  rw [← pack_zero (front k n),split_ket]

theorem idle {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {U : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (hδ : 0 ≤ δ) (hu : valid (u:=u) (b:=P) Z d q B h hw hc dual δ U) :
    let n := dataWidth K p w
    let V := drive hb (positive hk p w) u U
    let e := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (2*b+4)
    let x := ket (zeros (2*b+4+n))
    ‖defect V e x x‖ ≤ ((b+3:ℕ)*δ) := by
  intro n V e x
  suffices ‖defect V e x x‖ ≤ ‖x‖*((b+3:ℕ)*δ) by
    have hx : ‖x‖ = 1 := ExactThree.ket_norm _
    rwa [hx,one_mul] at this
  apply front_bound (Nat.le_add_right n (n+u)) V x x (by positivity)
  intro t ψ hψ
  obtain ⟨v,hv,ht⟩ : ∃ v : Restrict.Raw p w K j D,
      packet h hw hc v = split (front (2*b+4) n) x t ∧ ∀ r, act dual r v = v := by
    dsimp only [x]
    rw [blank_at]
    split
    · exact ⟨Blank.vacuum p w K j D,packet_zero h hw hc,Blank.fixed p w K j D dual⟩
    · refine ⟨0,map_zero _,fun r => ?_⟩
      apply norm_eq_zero.mp
      rw [act_norm,norm_zero]
  rw [← hv] at hψ
  have hh := drive_error (u:=u) hb hk hu t v ψ hψ
  rw [ht,hv] at hh
  rw [← hv,LinearIsometry.norm_map,hv]
  exact hh

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Norm
section

/-! Both orientations preserve the norm on every full time-word block, including the zero branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)

theorem pulse_norm (v : Sections b K j) (c : Controls b K) :
    ‖pulse D digital v c‖ = ‖v c‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (QueryPrecision.evolution_unitary (QueryPrecision.interaction_self j
      (QueryPhysical.masks c).1 c.2.1) D (digital c)) (v c)

theorem clock_norm {h : j ≤ 2^p*2^w} {m : Masks K} {v : Sections b K j}
    {x y : Space (2*b+4+dataWidth K p w)} (hx : Represents h dual m v x)
    (hy : Represents h dual m (pulse D digital v) y) :
    ‖y‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let L := front (2*b+4) (dataWidth K p w)
  rw [← (split L).norm_map y,← (split L).norm_map x,
    PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [L]
  rw [hx t,hy t]
  erw [onData_norm h _ _,onData_norm h _ _,pulse_norm]

def Loaded (h : j ≤ 2^p*2^w) (m : Masks K) (v : Sections b K j)
    (x : Space (1+(2*b+4+dataWidth K p w))) : Prop :=
  ∀ i, Represents h (i 0) m v (split (front 1 (2*b+4+dataWidth K p w)) x i)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Sum
section

/-! Superpose all occupancies coherently on the very same signed time slice. Pull the norm through the physical isometry before estimating any errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}

def grouped (h : j ≤ 2^p*2^w) (v : Sections b K j) (dual : Bool) (t : Bits (2*b+4)) :
    Space (dataWidth K p w) :=
  ∑ m : Masks K, onData h (address (b:=b) dual m t) (v (address (b:=b) dual m t))

theorem packet_grouped (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Sections b K j) (hv : Supported D v) (dual : Bool) (t : Bits (2*b+4)) :
    ∃ x : Restrict.Raw p w K j D,
      packet h hw hc x = grouped h v dual t ∧
      packet h hw hc (act dual (decode b t) x) = grouped h (pulse D digital v) dual t := by
  let c := fun m : Masks K => address (b:=b) dual m t
  choose f _hn hi ht using fun m => supported_packet h hw hc v hv (c m)
  refine ⟨∑ m, f m,?_,?_⟩
  · rw [map_sum,grouped]
    exact Finset.sum_congr rfl fun m _ => hi m
  rw [act_sum,map_sum,grouped]
  apply Finset.sum_congr rfl
  intro m _
  have he : code (c m).1 = t := code_bitvec t
  have hm := ht m (decode b t)
  have hg := time_eq v hv (c m)
  rw [he] at hg
  rw [hg] at hm
  exact hm

def Records (h : j ≤ 2^p*2^w) (v : Sections b K j) (dual : Bool)
    (x : Space (2*b+4+dataWidth K p w)) : Prop :=
  ∀ t, split (front (2*b+4) (dataWidth K p w)) x t = grouped h v dual t

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Joint
section

/-! One clock driver simultaneously handles all masks. The bound has no dependence on their number. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}

theorem joint_error {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {V : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (v : Sections b K j) (hv : Supported D v) (hδ : 0 ≤ δ)
    (hu : valid (u:=u) (b:=P) Z d q B h hw hc dual δ V)
    {x y : Space (2*b+4+dataWidth K p w)}
    (hx : Records h v dual x) (hy : Records h (pulse D digital v) dual y) :
    let n := dataWidth K p w
    let e := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (2*b+4)
    ‖y‖ = ‖x‖ ∧ ‖defect (drive hb (positive hk p w) u V) e x y‖ ≤ ‖x‖ * ((b+3:ℕ)*δ) := by
  intro n e
  have he (t : Bits (2*b+4)) :
      ∃ z : Restrict.Raw p w K j D,
        packet h hw hc z = split (front (2*b+4) n) x t ∧
        packet h hw hc (act dual (decode b t) z) = split (front (2*b+4) n) y t := by
    rw [hx t,hy t]
    exact packet_grouped h hw hc v hv dual t
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let L := front (2*b+4) n
    rw [← (split L).norm_map y,← (split L).norm_map x,
      PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro t _
    obtain ⟨z,hi,hf⟩ := he t
    dsimp only [L]
    rw [← hi,← hf,LinearIsometry.norm_map,LinearIsometry.norm_map,act_norm]
  apply front_bound (Nat.le_add_right n (n+u)) _ x y (by positivity)
  intro t ψ hψ
  obtain ⟨z,hi,hf⟩ := he t
  rw [← hi] at hψ
  rw [← hi,← hf,LinearIsometry.norm_map]
  exact drive_error (u:=u) hb hk hu t z ψ hψ

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Total
section

/-! A signed time superposition and both interaction orientations use one concrete gate list, with different workspaces and numbers of tensor calls allowed on each side. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}

def spanSize (b n a : ℕ) := 2*b+4+(n+(n+a))
def live (b n : ℕ) := 2*b+4+n
theorem live_pos (b n : ℕ) : 0 < live b n := by unfold live; omega
def room (b n : ℕ) (U : Bool → ℕ) := spanSize b n (U true)+spanSize b n (U false)
def extra (b n : ℕ) (U : Bool → ℕ) := live b n+room b n U

def combine (hb : b ≤ P) (hn : 0 < n) (U : Bool → ℕ)
    (V : ∀ i, Fin (P+2) → Circuit (n+U i)) :=
  duplex (live_pos b n) (fun i => spanSize b n (U i)) (fun i => drive hb hn (U i) (V i))

def fee (b n B : ℕ) := 2*(14*live b n+(b+3)*(14*n+B)+1)

def encounters (b : ℕ) (f : Bool → ℕ) := (b+3)*f true+(b+3)*f false

variable {f : Bool → ℕ}

theorem combined_fee (hb : b ≤ P) (hn : 0 < n) {V : ∀ i, Fin (P+2) → Circuit (n+U i)}
    (hv : ∀ i j, budget Z d (V i j) (f i) B) :
    budget Z d (combine hb hn U V) (encounters b f) (fee b n B) :=
  (duplex_cost (live_pos b n) (M:=fun i => spanSize b n (U i))
    (f:=fun i => (b+3)*f i) (B:=(b+3)*(14*n+B))
    (V:=fun i => drive hb hn (U i) (V i))
    (fun i => (drive_cost (a:=U i) hb hn (U:=V i) (hv i)).1)).1

def Manifest (h : j ≤ 2^p*2^w) (v : Sections b K j)
    (x : Space (1+live b (dataWidth K p w))) : Prop :=
  ∀ i, Records h v (i 0) (split (front 1 (live b (dataWidth K p w))) x i)

def tol (b : ℕ) (δ : ℝ) := (b+3:ℕ)*δ+(b+3:ℕ)*δ

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Rows
section

/-! Install all dyadic actions on the common width before any clock or orientation is selected. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
open Restrict (invoked cost fit poly dense_rate sparse_rate)
variable {L : ℕ} {A C : ℝ} {bank : TapeData}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

theorem implement (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hf : invoked Z d q B p w K L D A C dual) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    let e := earlier L (A+1+1) (growth C) dual
    ∃ u, ∃ U : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u),
    valid (b:=timePrecision L A C) (u:=u) Z d (e*q) (cost K p w L B (A+1+1) (growth C))
      (hj'.trans hw) hw hc dual (Real.exp (-(A+1+1)*L)) U := by
  intro hw hc e
  have hL := (interaction_ready ht).1
  have he : (2*bill (A+1+1) (growth C))^2 ≤ L :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).2).1).2
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right ..
  have hs := (HaarDynamics.chosen_regime hL ha (growth_bound hD) hg hr).2.1
  have hi := fun i => Restrict.actual (hj'.trans hw) hj hw hc hL (hj.trans hj')
    (OriginalAlphabet.size_eq hg hr) hs (Retained.weight_bound _ i) he dual (hf i)
  exact simultaneous (b:=timePrecision L A C) hi

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Complete
section

/-! The norm estimate for the physical list includes both inactive and active work registers and every choice of masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

theorem complete_error {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K)
    {V : ∀ i, Fin (P+2) → Circuit (dataWidth K p w+U i)}
    (hδ : 0 ≤ δ) (hu : ∀ i, valid (u:=U i) (b:=P) Z d (f i) B h hw hc i δ (V i))
    {v : Sections b K j} (hv : Supported D v)
    {x y : Space (1+live b (dataWidth K p w))} (hx : Manifest h v x)
    (hy : Manifest h (pulse D digital v) y) :
    let n := dataWidth K p w
    let e := Nat.add_le_add_left (Nat.le_add_right (live b n) (extra b n U)) 1
    ‖defect (combine hb (positive hk p w) U V) e x y‖ ≤ ‖x‖*tol b δ := by
  intro n e
  let hw' := fun i => Nat.add_le_add_left (Nat.le_add_right n (n+U i)) (2*b+4)
  exact duplex_error (live_pos b n) (M:=fun i => spanSize b n (U i))
    (fun i => drive hb (positive hk p w) (U i) (V i)) x y (δ:=(b+3:ℕ)*δ)
    (by positivity) hw' (fun i => idle (u:=U i) hb hk hδ (hu i))
    (fun r => joint_error (u:=U (r 0)) hb hk v hv hδ (hu (r 0)) (hx r) (hy r))

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Read
section

/-! Read a control word and orientation directly from computational-basis kets. Selection is linear in the full, possibly entangled, state. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}
open Control (pack)
open ElementaryFixed (W)

variable {m : ℕ}

def read (m n : ℕ) (r : Bits m) : Space (m+n) →ₗ[ℂ] Space n :=
  (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Bits m => Space n) r).toLinearMap.comp (split (front m n)).toLinearEquiv.toLinearMap

theorem read_ket (r t : Bits m) (x : Bits n) :
    read m n r (ket (pack (front m n) t x)) = if r = t then ket x else 0 :=
  split_ket (front m n) t r x

theorem bit_eq (r : Bits 1) (d : Bool) : r = code d ↔ r 0 = d := by
  constructor
  · rintro rfl
    rfl
  intro he
  funext i
  rw [Subsingleton.elim i 0]
  exact he

theorem clock_eq (r : Bits (2*b+4)) (d : W b) : r = code d ↔ bitvec _ r = d := by
  constructor
  · rintro rfl
    exact bitvec_code _
  intro he
  rw [← he,code_bitvec]

def layout (h : j ≤ 2^p*2^w) (c : Controls b K) (z : Word (K+K) j) :=
  pack (front 1 (live b (dataWidth K p w))) (code c.2.1)
    (pack (front (2*b+4) (dataWidth K p w)) (code c.1) (words (includeWord h c z)))

def encoded (h : j ≤ 2^p*2^w) (v : Sections b K j) :
    Space (1+live b (dataWidth K p w)) :=
  ∑ z : Controls b K × Word (K+K) j, v z.1 z.2 • ket (layout h z.1 z.2)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Full TM
section

/-! In a single instance both signs are combined. Use one binary input for both tables and all clock bits, and produce a forward or adjoint list with exactly those addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

variable {S : Bool → ℕ → ℕ}
variable {T : ∀ i z, ℕ → Circuit (N z+S i z)}

def combined (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (T : ∀ i z, ℕ → Circuit (N z+S i z)) (z : ℕ) :=
  combine (hb z) (hn z) (fun i => S i z) (fun i j => T i z j.val)

theorem combined_uniform (hN : Fast N) (hR : Fast R) (hH : Fast H) (hS : ∀ i, Fast (S i))
    (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (ht : ∀ i, Uniform parameters _ (indexed (T i))) :
    Uniform parameters _ (combined hb hn T) ∧
    Uniform parameters _ (fun z => dagger (combined hb hn T z)) := by
  have hb' := fadd (fmul (fast_const 2) hR) (fast_const 4)
  have hsize (i : Bool) : Fast (fun z => spanSize (R z) (N z) (S i z)) :=
    fadd hb' (fadd hN (fadd hN (hS i)))
  have hx : Uniform parameters _ (combined hb hn T) :=
    duplex_uniform (N:=fun z => live (R z) (N z))
      (S:=fun i z => spanSize (R z) (N z) (S i z))
      (J:=fun i => emit hb hn (T i))
      (fadd hb' hN) hsize (fun z => live_pos _ _)
      (fun i => emit_uniform hN hR hH (hS i) hb hn (ht i))
  exact ⟨hx, TMAdjoint.uniform_dagger hx⟩

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Issued
section

/-! Record the row tariff and number of tensor calls at each signed bit. The tariff is independent of the orientation, so the same account can be used for both. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
open Restrict (invoked cost fit poly dense_rate sparse_rate)
variable {L : ℕ} {A C : ℝ} {bank : TapeData}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

def count (K L D : ℕ) (A C : ℝ) (dual : Bool) :=
  (Visit.calls K L D A C dual).length / (timePrecision L A C+2)
def bound (K L : ℕ) (A C : ℝ) :=
  K*(poly A C).eval L / (timePrecision L A C+2)

def Issued (Z : Circuit s) (L : ℕ)
    (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) (dual : Bool) (A C : ℝ) : Prop :=
  let P := timePrecision L A C
  let n := dataWidth K p w
  let d := Visit.controls K L D-1
  let q := count K L D A C dual
  let B := bound K L A C
  (P+2)*q = (Visit.calls K L D A C dual).length ∧ n ≤ B ∧
  ∃ u, ∃ V : Fin (P+2) → Circuit (n+u),
    valid (b:=P) (u:=u) Z d q B h hw hc dual (Real.exp (-(A+1+1)*L)) V

theorem issue {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hL : 1 ≤ L)
    (hz : ∃ u, ∃ V : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u),
      valid (u:=u) (b:=timePrecision L A C) Z d q (cost K p w L B (A+1+1) (growth C))
        h hw hc dual (Real.exp (-(A+1+1)*L)) V)
    (hu : d+1 = Visit.controls K L D)
    (hq : (timePrecision L A C+2)*q = (Visit.calls K L D A C dual).length)
    (hb : (timePrecision L A C+2)*(22*cost K p w L B (A+1+1) (growth C)) ≤ K*(poly A C).eval L) :
    Issued Z L h hw hc dual A C := by
  obtain ⟨u,V,hV⟩ := hz
  have hc₁ : count K L D A C dual = q := by
    rw [count,← hq,Nat.mul_div_cancel_left _ (by omega)]
  have he : cost K p w L B (A+1+1) (growth C) ≤ bound K L A C := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < timePrecision L A C+2)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega)).trans hb
  have hu' : Visit.controls K L D-1 = d := by omega
  unfold Issued
  dsimp only
  rw [hc₁,hu']
  refine ⟨hq,(width_cost _ _ _ _ hL _ _).trans he,u,V,?_⟩
  exact fun i => ⟨(hV i).1.mono he,(hV i).2⟩

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Basis
section

/-! Identify the ordered register on basis amplitudes, including the two masks, the signed clock, and the orientation bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}
open Control (pack)
open ElementaryFixed (W)

theorem encoded_at (h : j ≤ 2^p*2^w) (v : Sections b K j) (r : Bits 1)
    (t : Bits (2*b+4)) :
    read (2*b+4) (dataWidth K p w) t
      (read 1 (live b (dataWidth K p w)) r (encoded h v)) =
      grouped h v (r 0) t := by
  simp only [encoded,Fintype.sum_prod_type,map_sum,map_smul,layout,read_ket,
    bit_eq,smul_ite,smul_zero]
  rw [grouped]
  simp only [onData,address]
  simp
  unfold live dataWidth
  simp only [map_sum,map_smul,read_ket,clock_eq,smul_ite,smul_zero]
  simp
  unfold Masks
  rw [Fintype.sum_prod_type]

theorem encoded_manifest (h : j ≤ 2^p*2^w) (v : Sections b K j) : Manifest h v (encoded h v) :=
  fun r t => encoded_at h v r t

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Dispatch
section

/-! Select the dense or sparse implementation at the original alphabet size. The receipt prices every entry before picking its time word. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
open Restrict (invoked cost fit poly dense_rate sparse_rate)
variable {L : ℕ} {A C : ℝ} {bank : TapeData}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

theorem dispatch (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hk : 0 < K) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hz : solved Z (interactionGroup K L D) L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    Issued Z L (hj'.trans hw) hw hc dual A C := by
  unfold interactionGroup at hz
  rcases le_or_gt (2^bits L countPower D) K with hs|hs
  · rw [← hr] at hz
    have hf := Restrict.dense_rows hg hr hA (hj.trans hj') hD ht hz hb
    refine issue ((by decide : 1 ≤ 240).trans (interaction_ready ht).1) (implement hg hr hj hj' hD ht hf) ?_ ?_ (dense_rate hg hr hA hD hK ht hs)
    · rw [Visit.controls,if_pos hs]
    · rw [Visit.calls,Visit.size,Visit.width,if_pos hs,← hg]
      rfl
  · have hr' : 1 = Moments.groupSize K (bits L countPower D) :=
      (Moments.sparse_group_size hs.le).symm
    have hw : w = 0 := Nat.pow_right_injective (by decide : 1 < 2) (hr.trans hr'.symm)
    subst w
    rw [← hr'] at hz
    have he : K < 2^p := hs.trans_eq (by rw [← OriginalAlphabet.size_eq hg hr,pow_zero,mul_one])
    have hf := Restrict.sparse_rows he hk hg hr' hA (hj.trans hj') hD ht hz hb
    refine issue ((by decide : 1 ≤ 240).trans (interaction_ready ht).1) (implement hg hr hj hj' hD ht hf) ?_ ?_ (sparse_rate hg hr' hA hD hK ht he hk)
    · rw [Visit.controls,if_neg hs.not_ge]
    · rw [Visit.calls,Visit.size,Visit.width,if_neg hs.not_ge]
      rfl

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Action
section

/-! An estimate on the entire physical encoding and the identical adjoint gate list. Every orientation contributes its full actual number of subroutine calls. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}
open Control (pack)
open ElementaryFixed (W)

theorem inverse {m : ℕ} (e : n ≤ m) (F : Circuit m) (x y : Space n) (r : ℝ)
    (hh : ‖defect F e x y‖ ≤ ‖x‖ * r) :
    ‖defect F e x y‖ ≤ ‖x‖ * r ∧ ‖defect (dagger F) e y x‖ ≤ ‖x‖ * r :=
  ⟨hh,(DigitalPulse.Edge.reverse_defect e F x y).trans_le hh⟩

theorem signed_program {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K)
    {V : ∀ i, Fin (P+2) → Circuit (dataWidth K p w+U i)}
    (hδ : 0 ≤ δ) (hu : ∀ i, valid (u:=U i) (b:=P) Z d (f i) B h hw hc i δ (V i)) :
    let n := dataWidth K p w
    let e := Nat.add_le_add_left (Nat.le_add_right (live b n) (live b n+(spanSize b n (U true)+spanSize b n (U false)))) 1
    let F := combine hb (positive hk p w) U V
    budget Z d F (encounters b f) (fee b n B) ∧
    ∀ (v : Sections b K j), Supported D v →
      let x := encoded h v
      let y := encoded h (pulse D digital v)
      ‖defect F e x y‖ ≤ ‖x‖*tol b δ ∧ ‖defect (dagger F) e y x‖ ≤ ‖x‖*tol b δ := by
  dsimp only
  refine ⟨combined_fee (U:=U) (V:=V) hb (positive hk p w) (fun i j => (hu i j).1),?_⟩
  intro v hv
  apply Query.inverse
  exact complete_error (h:=h) (hw:=hw) (hc:=hc) (Z:=Z) (d:=d) (B:=B)
    (δ:=δ) (v:=v) (x:=encoded h v) (y:=encoded h (pulse D digital v)) (U:=U) (V:=V) (f:=f) hb hk hδ hu hv (encoded_manifest h v)
    (encoded_manifest h (pulse D digital v))

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Isometry
section

/-! Recover every mask bit, inactive site, sign and clock from the ordered bits. This gives an isometry on the whole query domain independently of all width promises. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}
open Control (pack)
open ElementaryFixed (W)

theorem layout_injective (h : j ≤ 2^p*2^w) :
    Function.Injective (fun z : Controls b K × Word (K+K) j => layout h z.1 z.2) := by
  rintro ⟨c,x⟩ ⟨d,y⟩ he
  change layout h c x = layout h d y at he
  unfold layout at he
  obtain ⟨h₁,h₂⟩ := (GridFlagAux.pack_eq _ _ _ _ _).mp he
  obtain ⟨h₃,h₄⟩ := (GridFlagAux.pack_eq _ _ _ _ _).mp h₂
  have heq : includeWord h c x = includeWord h d y := by
    apply BitCircuit.Encoding.inj
    apply (wires K p w).surjective.injective_comp_right
    exact (order _).trans (h₄.trans (order _).symm)
  have hc : c = d := by
    refine Prod.ext (BitCircuit.Encoding.inj h₃) (Prod.ext (BitCircuit.Encoding.inj h₁) ?_)
    exact congrArg (fun a : Pair p w K => (a.1.1,a.2.1)) heq
  subst d
  exact Prod.ext rfl (include_inj h c h₄)

theorem encoded_norm (h : j ≤ 2^p*2^w) (v : Sections b K j) :
    ‖encoded h v‖ = ‖QueryPhysical.state v‖ := by
  unfold encoded QueryPhysical.state
  let a := fun z : Controls b K × Word (K+K) j => v z.1 z.2
  exact (ShuffleLift.norm_basis _ (layout_injective h) a).trans
    (ShuffleLift.norm_basis _ BitCircuit.Encoding.inj a).symm

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Tariff
section

/-! Selecting the original signed clock and both orientations fits one linear gate allowance. Sum the errors on the clock digits before applying the orientation bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
open Restrict (invoked cost fit poly dense_rate sparse_rate)
variable {L : ℕ} {A C : ℝ} {bank : TapeData}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

theorem tolerated (hb : b < timePrecision L A C) (ht : allSizes A C ≤ L) :
    tol b (Real.exp (-(A+1+1)*L)) ≤ Real.exp (-A*L) := by
  have hL := (interaction_ready ht).1
  have hc : Retained.coefficient A C ≤ L :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).2).2).1
  have he := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (show b+3 ≤ timePrecision L A C+2 by omega))
    (Real.exp_pos _).le).trans (Retained.bits_charge hL hc)
  exact (add_le_add he he).trans (Retained.rounding_charge hL A)

theorem price_le (hp : b < P) (hn : 0 < n) (hn' : n ≤ B) (hB : (P+2)*B ≤ k) :
    fee b n B ≤ 120*k := by
  have h₁ : b+3 ≤ (P+2)*B :=
    (show b+3 ≤ P+2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have h₂ : B ≤ (P+2)*B := Nat.le_mul_of_pos_left _ (by omega)
  have h₃ : (b+3)*(14*n+B) ≤ (P+2)*(15*B) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [show (P+2)*(15*B) = 15*((P+2)*B) from by ring] at h₃
  unfold fee live
  omega

theorem ordinary (hb : b < timePrecision L A C) (hn : 0 < n) (hw : n ≤ bound K L A C) :
    fee b n (bound K L A C) ≤ 120*(K*(poly A C).eval L) :=
  price_le hb hn hw (Nat.mul_div_le _ _)

theorem call_bound (hb : b < timePrecision L A C) (dual : Bool) :
    (b+3)*count K L D A C dual ≤ (Visit.calls K L D A C dual).length := by
  have hs : b+3 ≤ timePrecision L A C+2 := by omega
  exact (Nat.mul_le_mul_right _ hs).trans (Nat.mul_div_le _ _)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end
