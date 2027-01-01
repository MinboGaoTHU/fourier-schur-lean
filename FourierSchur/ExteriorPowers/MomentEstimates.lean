import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Interactions.TwistSites
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.RepresentationTheory.YoungClassification
import Mathlib.Analysis.CStarAlgebra.Matrix
import FourierSchur.Fourier.BinaryTransform
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import FourierSchur.Synthesis.EffectiveLibrary
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import FourierSchur.Interactions.TwoGroupLaplacian
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.RepresentationTheory.SchurEncoding
import Mathlib.Data.BitVec
import FourierSchur.QueryCircuits.QueryKeyBase

-- Exterior Power Moment Estimate
section

/-! The expansion is constructed without access to any position, group or
array labels. Each term is charged by the transposition distance of its
endpoint permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer HaarOrder Finset
open scoped Classical
variable {V G : Type} [DecidableEq V] [DecidableEq G] {N r : ℕ}

theorem occ_X (I : Finset (Fin N)) (x : V → Fin N) (i j : V) (s : Bool) :
    occ I (changeX x i j s) = changeX (occ I x) i j s := by
  funext k
  cases s <;> by_cases h : k = j <;> simp [changeX,occ,h]

theorem occ_Y (I : Finset (Fin N)) (x : V → Fin N) (i j : V) (s : Bool) :
    occ I (changeY x i j s) = changeY (occ I x) i j s := by
  funext k
  cases s <;> by_cases h : k = j <;> simp [changeY,occ,h]

variable [Fintype V] {A : Type} [Ring A] [Algebra ℂ A] {I : Finset (Fin N)}

theorem coefficient_bound (hr : 0 < r) (a b : V → Bool) (i j : V) (s : Bool)
    (p : Equiv.Perm V) (c : ℂ) (hc : ‖c‖ * (r:ℝ) ^ distance p ≤ 1) :
    ‖coefficient r a b i j s * c‖ * (r:ℝ) ^ distance (join i j s p) ≤ 1 := by
  by_cases h : j = i
  · subst j
    have hj : join i i s p = p := by
      unfold join
      rw [show Equiv.swap i i = (1 : Equiv.Perm V) from Equiv.swap_self i]
      simp
    rw [hj,coefficient,if_pos rfl]
    split
    · rw [one_mul]; exact hc
    · simp
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hd := pow_le_pow_right₀ hr' (join_distance p i j s)
  have hm : (r:ℝ)⁻¹ * ‖c‖ * (r:ℝ) ^ distance (join i j s p) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (r:ℝ)⁻¹ * ‖c‖)).trans
    rw [pow_succ,show (r:ℝ)⁻¹ * ‖c‖ * ((r:ℝ) ^ distance p * r) =
      ((r:ℝ)⁻¹ * r) * (‖c‖ * (r:ℝ) ^ distance p) by ring,inv_mul_cancel₀ hpos.ne',one_mul]
    exact hc
  unfold coefficient
  rw [if_neg h]
  split_ifs <;> simp [hm]

omit [Fintype V] in
theorem step_expand (R : Model G A r I) (g : V → G) (x y : V → Fin N) {L : List V}
    {i j : V} (hi : i ∉ L) (hj : j ∈ i::L) (s : Bool) {n : ℕ}
    (p : Fin n → Equiv.Perm V) (c : Fin n → (V → Bool) → (V → Bool) → ℂ)
    (hp : ∀ z, p z i = i)
    (hm : ∀ u v : V → Fin N, moment R g u v L = ∑ z,
      if Matches L (p z) g u v then c z (occ I u) (occ I v) else 0) :
    step R g x y i j L s = ∑ z, if Matches (i::L) (join i j s (p z)) g x y
      then coefficient r (occ I x) (occ I y) i j s *
        c z (changeX (occ I x) i j s) (changeY (occ I y) i j s) else 0 := by
  rw [step,hm,occ_X,occ_Y,mul_sum]
  by_cases h : accept g x y i j s
  · rw [if_pos h]
    apply sum_congr rfl
    intro z _
    simp only [match_join g x y hi (hp z) hj s,h,true_and,mul_ite,mul_zero]
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro z _
    simp only [match_join g x y hi (hp z) hj s,h,false_and,if_false]

theorem expansion (hr : 0 < r) {L : List V} (hl : L.Nodup) :
    ∃ n, n = 2^L.length * L.length.factorial ∧ ∃ p : Fin n → Equiv.Perm V,
      ∃ c : Fin n → (V → Bool) → (V → Bool) → ℂ,
        (∀ z k, k ∉ L → p z k = k) ∧
        (∀ z a b, ‖c z a b‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
        ∀ (I : Finset (Fin N)) (R : Model G A r I) (g : V → G) (x y : V → Fin N),
          moment R g x y L = ∑ z,
            if Matches L (p z) g x y then c z (occ I x) (occ I y) else 0 := by
  induction L with
  | nil =>
    refine ⟨1,by simp,fun _ => 1,fun _ _ _ => 1,fun _ _ _ => rfl,?_,?_⟩
    · intro z a b; simp [distance_one]
    · intro I R g x y; simp [moment,word,R.unit,Matches]
  | cons i L ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    obtain ⟨n,hn,p,c,hp,hc,hw⟩ := ih ht
    let S := (i::L).toFinset
    let T := ↥S × Bool × Fin n
    let e := Fintype.equivFin T
    let P : T → Equiv.Perm V := fun t => join i t.1.val t.2.1 (p t.2.2)
    let C : T → (V → Bool) → (V → Bool) → ℂ := fun t a b =>
      coefficient r a b i t.1.val t.2.1 *
        c t.2.2 (changeX a i t.1.val t.2.1) (changeY b i t.1.val t.2.1)
    refine ⟨Fintype.card T,?_,fun z => P (e.symm z),fun z => C (e.symm z),?_,?_,?_⟩
    · have hs : S.card = (i::L).length := List.toFinset_card_of_nodup hl
      rw [Fintype.card_prod,Fintype.card_coe,hs,Fintype.card_prod,Fintype.card_bool,
        Fintype.card_fin,hn,List.length_cons,Nat.factorial_succ,pow_succ]
      ring
    · intro z k hk
      let t := e.symm z
      exact join_away (i:=i) (j:=t.1.val) t.2.1 (fun h => hk (List.mem_cons.mpr (.inl h)))
        (fun h => hk (h.symm ▸ List.mem_toFinset.mp t.1.property))
        (hp t.2.2 k fun h => hk (List.mem_cons.mpr (.inr h)))
    · intro z a b
      let t := e.symm z
      exact coefficient_bound hr a b i t.1.val t.2.1 _ _ (hc t.2.2 _ _)
    · intro I R g x y
      rw [e.symm.sum_comp (fun t => if Matches (i::L) (P t) g x y then
        C t (occ I x) (occ I y) else 0),Fintype.sum_prod_type,recurrence R g x y i hi ht,
        ← sum_coe_sort S (fun j => ∑ s, step R g x y i j L s)]
      apply sum_congr rfl
      intro j _
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun s _ => step_expand R g x y hi (List.mem_toFinset.mp j.property)
        s p c (fun z => hp z i hi) (hw I R g)

/-- The permutation family is chosen before any letters or array/group
indices. The order is the original order of the v matrix entries. -/
theorem ordered_expansion (hr : 0 < r) (v : ℕ) :
    ∃ n, n ≤ (2*v)^v ∧ ∃ p : Fin n → Equiv.Perm (Fin v),
      ∃ c : Fin n → (Fin v → Bool) → (Fin v → Bool) → ℂ,
        (∀ z a b, ‖c z a b‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
        ∀ (J : Finset (Fin N)) (R : Model G A r J) (g : Fin v → G) (x y : Fin v → Fin N),
          R.ev (List.ofFn fun i => R.op (g i) (x i) (y i)).prod =
            ∑ z, if ∀ i, g i = g (p z i) ∧ x i = y (p z i)
              then c z (occ J x) (occ J y) else 0 := by
  obtain ⟨n,hn,p,c,_,hc,h⟩ := expansion (G:=G) (A:=A) (N:=N) hr (List.nodup_finRange v)
  refine ⟨n,?_,p,c,hc,?_⟩
  · rw [hn,List.length_finRange,mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.factorial_le_pow v)
  · intro J R g x y
    simpa only [List.ofFn_eq_map,moment,word,Matches,List.mem_finRange,true_implies]
      using h J R g x y

/-- Exact I.1 moment expansion on the tensor product of signed occupation
registers. The only data used by c are the occupied/empty set bits. -/
theorem occupation_estimate (G : Type) [DecidableEq G] (hr : 0 < r) (v : ℕ) :
    ∃ n, n ≤ (2*v)^v ∧ ∃ p : Fin n → Equiv.Perm (Fin v),
      ∃ c : Fin n → (Fin v → Bool) → (Fin v → Bool) → ℂ,
        (∀ z a b, ‖c z a b‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
        ∀ (J : Finset (Fin N)) (g : Fin v → G) (x y : Fin v → Fin N),
          (List.ofFn fun i => entry r (g i) (x i) (y i)).prod (ket _ J) (fun _ => J) =
            ∑ z, if ∀ i, g i = g (p z i) ∧ x i = y (p z i)
              then c z (occ J x) (occ J y) else 0 := by
  obtain ⟨n,hn,p,c,hc,h⟩ := ordered_expansion (G:=G) (A:=End (Reg G N r)) (N:=N) hr v
  exact ⟨n,hn,p,c,hc,fun J => h J (occupation G hr J)⟩

end FourierSchur.ExteriorPowerMoment

end
end

-- Query Segments Product
section

/-! # Reduction of a commuting rectangle level to one three-frequency transport -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsProduct
open Set Filter Topology Connection ConnectionCommute TwistSites TwistData TwistSignal
open Infinity

variable {R : Type*} [CStarAlgebra R] {X Y : Signal R} {U V : ℝ → R} {F G Z : R}

structure Solves (X : Signal R) (U : ℝ → R) : Prop where
  base : U 1 = 1
  deriv : ∀ t > 0, HasDerivAt U (X.coeff t * U t) t

def Separate (X Y : Signal R) : Prop := ∀ s t, Commute (X.wave s) (Y.wave t)

theorem Solves.unit (hu : Solves X U) (t : ℝ) (ht : 0 < t) : U t ∈ unitary R :=
  propagator_unitary isOpen_Ioi isPreconnected_Ioi (fun x _ => coeff_skew X x)
    hu.deriv (by norm_num : (1:ℝ) ∈ Ioi 0) hu.base t ht

theorem Solves.invariant (hu : Solves X U) (hc : ∀ s, Commute (X.wave s) Z)
    (t : ℝ) (ht : 0 < t) : Commute (U t) Z :=
  flow isOpen_Ioi isPreconnected_Ioi (fun x _ => coeff_skew X x)
    hu.deriv (by norm_num : (1:ℝ) ∈ Ioi 0) hu.base
    (fun s _ => (hc s).smul_left s⁻¹) t ht

theorem Solves.left (hu : Solves X U) (hc : ∀ s, Commute (X.wave s) Z)
    (t : ℝ) (ht : 0 < t) : Commute (stripped X.value U t) Z :=
  strip_invariant (by rw [← wave_zero]; exact hc 0) t (hu.invariant hc t ht)

theorem Solves.right (hu : Solves X U) (hc : ∀ s, Commute (X.wave s) Z)
    (t : ℝ) (ht : 0 < t) : Commute (framed X.b U t) Z :=
  (((TwistCommute.halve (hc 0) (hc (0+Real.pi)) (TwistCommute.average X 0)).smul_left
    (Real.log t)).exp_left).mul_left (hu.invariant hc _ (inv_pos.mpr ht))

theorem Separate.symm (h : Separate X Y) : Separate Y X := fun s t => (h t s).symm

theorem Separate.constant (h : Separate X Y) (t : ℝ) : Commute (X.wave t) Y.b :=
  (TwistCommute.halve (h t 0).symm (h t (0+Real.pi)).symm (TwistCommute.average Y 0)).symm

theorem Solves.mul (hu : Solves X U) (hv : Solves Y V) (hc : Separate X Y) :
    Solves (combine X Y) (fun t => U t * V t) := by
  refine ⟨by rw [hu.base,hv.base,one_mul],fun t ht => ?_⟩
  have he : Commute (U t) (Y.coeff t) :=
    (hu.invariant (fun s => hc s t) t ht).smul_right t⁻¹
  refine ((hu.deriv t ht).mul (hv.deriv t ht)).congr_deriv ?_
  simp only [coeff_add,add_mul,mul_assoc,he.left_comm]

theorem Solves.transport_mul (hu : Solves X U) (hv : Solves Y V) (hc : Separate X Y)
    (t : ℝ) (ht : 0 < t) :
    transport (stripped X.value U) (framed X.b U) t *
      transport (stripped Y.value V) (framed Y.b V) t =
      transport (stripped (combine X Y).value (fun s => U s * V s))
        (framed (combine X Y).b (fun s => U s * V s)) t := by
  have hv0 (s : ℝ) : Commute (X.wave s) Y.value := by rw [← wave_zero]; exact hc s 0
  have hv1 : Commute X.value Y.value := by rw [← wave_zero]; exact hv0 0
  have hc0 : Commute X.b Y.b :=
    TwistCommute.halve (hc.constant 0) (hc.constant (0+Real.pi)) (TwistCommute.average X 0)
  have he : framed (combine X Y).b (fun s => U s * V s) t = framed X.b U t * framed Y.b V t := by
    change frame (X.b + Y.b) t * _ = frame X.b t * _ * (frame Y.b t * _)
    have ha : Commute (U t⁻¹) (frame Y.b t) :=
      ((hu.invariant hc.constant _ (inv_pos.mpr ht)).smul_right (Real.log t)).exp_right
    rw [TwistFrame.frame_add hc0,mul_assoc,mul_assoc,ha.left_comm]
  rw [transport,transport,transport,value_add,he,strip_mul hv1 t (hu.invariant hv0 t ht)]
  have haux (s : ℝ) : Commute (Y.wave s) (stripped X.value U t) :=
    (hu.left (fun a => hc a s) t ht).symm
  exact product_reorder (hv.left haux t ht).symm (hv.right haux t ht).symm
    (stripped_unitary _ _ (value_skew X) (hu.unit t ht))
    (stripped_unitary _ _ (value_skew Y) (hv.unit t ht))

theorem product (hx : X.limit F) (hy : Y.limit G) (hc : Separate X Y) :
    (combine X Y).limit (F*G) := by
  obtain ⟨_,_,hf,U,hu,hd,hl⟩ := hx
  obtain ⟨_,_,hg,V,hv,he,hm⟩ := hy
  have h : Solves X U := ⟨hu,hd⟩
  have k : Solves Y V := ⟨hv,he⟩
  have hk := h.mul k hc
  refine ⟨(combine X Y).hb,(combine X Y).hp,(unitary R).mul_mem hf hg,_,hk.base,hk.deriv,?_⟩
  apply (hl.mul hm).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.transport_mul k hc t ht

end FourierSchur.QuerySegmentsProduct

end
end

-- Twist Cancel
section

/-! # Lemma F.2. Exact cancellation of the endpoint frames
The norm of the discrepancy between the two regularized paths is unchanged
when their common outer frames are removed. No asymptotic estimate enters
this algebraic step.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistCancel

open FourierSchur.ConnectionCommute FourierSchur.Infinity FourierSchur.TwistData
open FourierSchur.TwistCommute FourierSchur.TwistFrame FourierSchur.TwistSignal

variable {A : Type*} [CStarAlgebra A] {X Y Z F : A}

theorem skew_add (hx : star X = -X) (hy : star Y = -Y) : star (X+Y) = -(X+Y) := by
  rw [star_add,hx,hy]
  abel

theorem trim_left (hx : Commute X (Y+Z)) (hy : Commute Y (X+Z))
    (hf : Phi X Y F) (t : ℝ) :
    trim X Y F t * frame (Y+Z) t = frame (X+Z) t * F := by
  have he : Commute F (frame (X+Y+Z) t) :=
    ((total hx hy hf).smul_right (Real.log t)).exp_right
  rw [trim,mul_assoc _ (frame X t),← frame_add hx,← add_assoc X,mul_assoc,he.eq,
    add_comm X Y,add_assoc Y,frame_add hy,← mul_assoc,← mul_assoc,
    (Unitary.mem_iff.mp (frame_unitary Y hf.2.1 t)).1,one_mul]

theorem trim_right (hx : Commute X (Y+Z)) (hy : Commute Y (X+Z)) (hz : star Z = -Z)
    (hf : Phi X Y F) (t : ℝ) :
    star (frame (X+Z) t) * trim X Y F t = F * star (frame (Y+Z) t) := by
  have hxz := Unitary.mem_iff.mp (frame_unitary _ (skew_add hf.1 hz) t)
  have hyz := Unitary.mem_iff.mp (frame_unitary _ (skew_add hf.2.1 hz) t)
  calc
    _ = star (frame (X+Z) t) * (trim X Y F t * frame (Y+Z) t) * star (frame (Y+Z) t) := by
      rw [mul_assoc,mul_assoc,hyz.2,mul_one]
    _ = _ := by rw [trim_left hx hy hf,← mul_assoc,hxz.1,one_mul]

theorem first {L W : A} (hx : Commute X (Y+Z)) (hy : Commute Y (X+Z)) (hz : star Z = -Z)
    (hf : Phi X Y F) (t : ℝ) :
    (L * W * star (frame (X+Z) t)) * trim X Y F t =
      L * (W * F) * star (frame (Y+Z) t) := by
  rw [mul_assoc,trim_right hx hy hz hf]
  simp only [mul_assoc]

theorem second {U V T S : A} (hx : Commute X (Y+Z)) (hy : Commute Y (X+Z))
    (hf : Phi X Y F) (hu : Commute U (Y+Z)) (hv : Commute V (X+Z))
    (hv' : V ∈ unitary A) (t : ℝ) :
    (star V * trim X Y F t * U) * (frame (Y+Z) t * T * S) =
      frame (X+Z) t * (star V * (F * U * T)) * S := by
  have hu₁ : Commute U (frame (Y+Z) t) := (hu.smul_right (Real.log t)).exp_right
  have hv₁ : Commute (star V) (frame (X+Z) t) :=
    ((commute_inverse hv hv').smul_right (Real.log t)).exp_right
  simp only [mul_assoc]
  rw [hu₁.left_comm,← mul_assoc (trim X Y F t),trim_left hx hy hf,mul_assoc (frame (X+Z) t),
    hv₁.left_comm]

theorem remove {L P Q V S : A} (hl : L ∈ unitary A) (hs : S ∈ unitary A)
    (hv : V ∈ unitary A) :
    ‖L * P * S - L * (star V * Q) * S‖ = ‖V * P - Q‖ := by
  rw [← sub_mul,← mul_sub,CStarRing.norm_mul_mem_unitary _ hs,
    CStarRing.norm_mem_unitary_mul _ hl,← CStarRing.norm_mem_unitary_mul _ hv,
    mul_sub,← mul_assoc,(Unitary.mem_iff.mp hv).2,one_mul]

/-- The discrepancy after substituting the four asymptotic edges equals
the discrepancy in the binary identity at every pair of scales. -/
theorem distance (X Y Z : Signal A) (F G U V W T : A) (hr : Relations X Y Z)
    (hf : Phi X.value Y.value F) (hg : Phi X.b Y.b G)
    (hx : X.limit U) (hy : Y.limit V) (a R : ℝ) :
    ‖(frame (X.b+Z.b) R * W * star (frame (X.value+Z.value) a)) * trim X.value Y.value F a -
      (star V * trim X.b Y.b G R * U) *
        (frame (Y.b+Z.b) R * T * star (frame (Y.value+Z.value) a))‖ = ‖V * W * F - G * U * T‖ := by
  have hl := balanced_left hr
  have hr' := balanced_right hr
  have hv : V ∈ unitary A := hy.2.2.1
  rw [first hl.sum hr'.sum (value_skew Z) hf,second hl.zero hr'.zero hg
      (hl.invariant hx) (hr'.invariant hy) hv,
    remove (frame_unitary _ (skew_add X.hb Z.hb) R)
      (Unitary.star_mem (frame_unitary _ (skew_add (value_skew Y) (value_skew Z)) a)) hv,
    mul_assoc V]

end FourierSchur.TwistCancel

end
end

-- Twist Rectangle
section

/-! # Lemma F.2. Truncated flat rectangles in the rotated gauge -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistRectangle

open Set Filter Topology
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistCommute
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear
open FourierSchur.Infinity

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A}
variable {a b r : ℝ} {U : ℝ → ℝ → A}

def across (X Y : Signal A) (x y : ℝ) : A := X.coeff y - Y.coeff (x-y)

def along (X Z : Signal A) (b x : ℝ) : A := X.coeff (x-b) + Z.coeff x

def lower (U : ℝ → ℝ → A) (b x : ℝ) : A := U x b

def upper (U : ℝ → ℝ → A) (b x : ℝ) : A := U x (x-b)

def side (X : Signal A) (W : ℝ → A) (a r b : ℝ) : A :=
  trim X.value X.value (seg W a r) b

def cut (X Y : Signal A) (V : ℝ → A) (x b : ℝ) : A :=
  trim X.value Y.value (seg V b (x-b)) b

structure Chart (X Y Z : Signal A) (a r b : ℝ) (U : ℝ → ℝ → A) : Prop where
  cross : ∀ x ∈ Icc a r, Flow (Icc b (x-b)) (across X Y x) (U x)
  bot : Flow (Icc a r) (along Y Z b) (lower U b)
  top : Flow (Icc a r) (along X Z b) (upper U b)

theorem chart [Nontrivial A] (hr : Relations X Y Z)
    (hb : 0 < b) (ha : 2*b < a) (har : a ≤ r) :
    ∃ U, Chart X Y Z a r b U := by
  obtain ⟨U,h⟩ := TwistFlatChart.chart X.coeff Y.coeff Z.coeff
    (smooth X) (smooth Y) (smooth Z)
    (fun t _ => ⟨coeff_skew X t,coeff_skew Y t,coeff_skew Z t⟩)
    (fun x y hy hx => flat hr hy hx) hb ha har
  have hle (x : ℝ) (hx : x ∈ Icc a r) : b ≤ x-b := by linarith [hx.1]
  refine ⟨U,fun x hx => ⟨fun y hy => ((h x hx).1 y hy).1,
    fun y hy => ((h x hx).1 y hy).2,?_⟩,
    ⟨fun x hx => ((h x hx).1 _ (left_mem_Icc.mpr (hle x hx))).1,?_,?_⟩,
    ⟨fun x hx => ((h x hx).1 _ (right_mem_Icc.mpr (hle x hx))).1,
      fun x hx => (h x hx).2.2,?_⟩⟩
  · intro y _
    rw [across,star_sub,coeff_skew,coeff_skew]; abel
  · intro x hx
    rw [along,add_comm]
    exact (h x hx).2.1
  · intro x _
    rw [along,star_add,coeff_skew,coeff_skew]; abel
  · intro x _
    rw [along,star_add,coeff_skew,coeff_skew]; abel

theorem compose {P Q R S W : A} (hq : Q ∈ unitary A) (hr : R ∈ unitary A) :
    (S * (W * star R) * Q) * (star Q * (R * star P)) = S * W * star P := by
  rw [mul_assoc _ Q,← mul_assoc Q,(Unitary.mem_iff.mp hq).2,one_mul,
    mul_assoc S,mul_assoc W,← mul_assoc (star R),(Unitary.mem_iff.mp hr).1,one_mul,mul_assoc]

theorem shifted {f g x y l m : A}
    (hf : f ∈ unitary A) (hg : g ∈ unitary A) (hx : x ∈ unitary A) (hy : y ∈ unitary A) :
    (star g * (m * star y) * g) * (star g * (y * star l) * f) =
      (star g * (m * star x) * f) * (star f * (x * star l) * f) := by
  rw [← mul_assoc _ _ f,← mul_assoc (star g * (m * star x) * f) _ f,
    compose hg hy,compose hf hx]

theorem paths (hu : Chart X Y Z a r b U) (har : a ≤ r) :
    side Y (upper U b) a r b * cut X Y (U a) a b =
      cut X Y (U r) r b * side X (lower U b) a r b := by
  unfold side cut trim seg
  exact shifted (frame_unitary _ (value_skew X) b) (frame_unitary _ (value_skew Y) b)
    (hu.bot.unit _ (right_mem_Icc.mpr har)) (hu.top.unit _ (left_mem_Icc.mpr har))

end FourierSchur.TwistRectangle

end
end

-- Twist Middle
section

/-! # F.2. Uniform comparison with the constant-mode middle evolution -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistMiddle
open Set TwistFlow TwistData TwistSignal TwistNear

variable {A : Type*} [CStarAlgebra A]
variable {R T x D : ℝ}

theorem interior (hT : 0 < T) (hx : x ∈ Icc T (R-T)) :
    0 < x ∧ 0 < R-x := ⟨hT.trans_le hx.1,by linarith [hx.2]⟩

theorem integral_bound (hT : 0 < T) (hR : 2*T ≤ R) (hD : 0 ≤ D) (f f' : ℝ → A)
    (hf : ∀ x ∈ Icc T (R-T), HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Icc T (R-T), ‖f' x‖ ≤ D * weight R x) :
    ‖f (R-T) - f T‖ ≤ 2*D*T⁻¹ := by
  let g := fun x => f x - f T
  let B := fun x => D * ((R-x)⁻¹ - x⁻¹ + T⁻¹)
  have hg (x : ℝ) (hx : x ∈ Icc T (R-T)) : HasDerivAt g (f' x) x := (hf x hx).sub_const _
  have hb (x : ℝ) (hx : x ∈ Icc T (R-T)) : HasDerivAt B (D * weight R x) x := by
    obtain ⟨hx',hr⟩ := interior hT hx
    have d := (hasDerivAt_inv hr.ne').scomp (h := fun t => R-t) x ((hasDerivAt_id' x).const_sub R)
    refine (((d.sub (hasDerivAt_inv hx'.ne')).add_const T⁻¹).const_mul D).congr_deriv ?_
    rw [neg_one_smul,neg_neg,sub_neg_eq_add,weight,add_comm ((R-x)^2)⁻¹]
  have hrt : 0 < R-T := by linarith
  have h₀ : ‖g T‖ ≤ B T := by
    rw [show g T = f T - f T from rfl,sub_self,norm_zero]
    unfold B
    rw [sub_add_cancel]
    positivity
  have hg' : ContinuousOn g (Icc T (R-T)) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hb' : ContinuousOn B (Icc T (R-T)) :=
    fun x hx => (hb x hx).continuousAt.continuousWithinAt
  have he := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hg'
    (f' := f') (B' := fun x => D * weight R x)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).hasDerivWithinAt) h₀ hb'
    (fun x hx => (hb x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => h x (Ico_subset_Icc_self hx))
  refine (he (right_mem_Icc.mpr (show T ≤ R-T by linarith))).trans ?_
  unfold B
  rw [sub_sub_cancel]
  nlinarith only [mul_nonneg hD (inv_pos.mpr hrt).le]

theorem variation (X Y : Signal A) (hT : 0 < T) (hR : 2*T ≤ R) {U V : ℝ → A}
    (hu : Flow (Icc T (R-T)) (full X Y R) U)
    (hv : Flow (Icc T (R-T)) (base X Y R) V) :
    ‖modified (shift X Y R) U V (R-T) - modified (shift X Y R) U V T‖ ≤
      2*rate (cost X+cost Y)*T⁻¹ := by
  let D := fun x => star (V x) * (rem X Y R x + base X Y R x * shift X Y R x -
    shift X Y R x * full X Y R x) * U x
  have h : 0 ≤ rate (cost X+cost Y) := by
    have hx := nonneg X
    have hy := nonneg Y
    unfold rate
    positivity
  apply integral_bound hT hR h _ D
  · intro x hx
    obtain ⟨hx',hr⟩ := interior hT hx
    exact derivative (D := rem X Y R) hu hv hx (shift_deriv X Y hx' hr)
  · intro x hx
    obtain ⟨hx',hr⟩ := interior hT hx
    unfold D
    rw [Infinity.sandwich_norm (Unitary.star_mem (hv.unit x hx)) (hu.unit x hx)]
    exact derivative_bound X Y hx' hr

theorem boundary (X Y : Signal A) (hT : 0 < T) {U V : ℝ → A}
    (hu : Flow (Icc T (R-T)) (full X Y R) U)
    (hv : Flow (Icc T (R-T)) (base X Y R) V) (hx : x ∈ Icc T (R-T)) :
    ‖star (V x) * U x - modified (shift X Y R) U V x‖ ≤
      2*(cost X+cost Y)*T⁻¹ := by
  obtain ⟨hx',hr⟩ := interior hT hx
  rw [correction hu hv hx]
  refine (bounds X Y hx' hr).2.2.1.trans ?_
  have hl : scale R x ≤ T⁻¹ + T⁻¹ :=
    add_le_add (by simpa only [one_div] using one_div_le_one_div_of_le hT hx.1)
      (by simpa only [one_div] using one_div_le_one_div_of_le hT (show T ≤ R-x by linarith [hx.2]))
  exact (mul_le_mul_of_nonneg_right hl (add_nonneg (nonneg X) (nonneg Y))).trans_eq (by ring)

theorem compare (X Y : Signal A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R T : ℝ, 0 < T → 2*T ≤ R → ∀ U V : ℝ → A,
      Flow (Icc T (R-T)) (fun y => X.coeff y - Y.coeff (R-y)) U →
      Flow (Icc T (R-T)) (fun y => y⁻¹ • X.b - (R-y)⁻¹ • Y.b) V →
      ‖seg U T (R-T) - seg V T (R-T)‖ ≤ C*T⁻¹ := by
  have hx := nonneg X
  have hy := nonneg Y
  refine ⟨4*(cost X+cost Y)+2*rate (cost X+cost Y),by unfold rate; positivity,?_⟩
  intro R T hT hR U V hu hv
  have ht : T ≤ R-T := by linarith
  have ha := left_mem_Icc.mpr ht
  have hb := right_mem_Icc.mpr ht
  rw [seg_dist (hu.unit T ha) (hv.unit (R-T) hb)]
  let g := modified (shift X Y R) U V
  have h₁ := boundary X Y hT hu hv ha
  have h₂ := boundary X Y hT hu hv hb
  have h₃ := variation X Y hT hR hu hv
  rw [norm_sub_rev] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g (R-T)) _).trans
    ((add_le_add h₂ ((norm_sub_le_norm_sub_add_norm_sub _ (g T) _).trans
      (add_le_add h₃ h₁))).trans_eq ?_)
  ring

end FourierSchur.TwistMiddle

end
end

-- Holomorphic Path
section

/-! # Passing from a bounded holomorphic operator family to the phase-log path -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicPath
open Set Matrix HolomorphicLimit
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K M : ℝ}

theorem analytic (F : ℂ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
    (hf : Bounded K M F) (hu : ∀ a ∈ Icc (-1:ℝ) 0, F a ∈ unitary _)
    (h0 : F 0 = 1) :
    PhaseLogLine.AnalyticPath K (2*M)
      (fun z => (Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)).symm (F z)) := by
  let e := Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)
  have h (z : ℂ) (x : ι → ℂ) :
      F z (WithLp.toLp 2 x) = WithLp.toLp 2 ((e.symm (F z)) *ᵥ x) := by
    rw [← Matrix.toEuclideanCLM_toLp]
    change _ = e (e.symm _) _
    rw [e.apply_symm_apply]
  constructor
  · intro i j
    let u : ι → ℂ := Pi.single j 1
    have he : (fun z => e.symm (F z) i j) =
        (fun z => (F z (WithLp.toLp 2 u)) i) := by
      funext z
      rw [h]
      simp [u]
    rw [he]
    exact (PiLp.proj 2 (𝕜:=ℂ) (fun _ : ι => ℂ) i).differentiable.comp_differentiableOn
      (hf.diff.clm_apply (differentiableOn_const _))
  · intro z hz u hu
    let x : EuclideanSpace ℂ ι := WithLp.toLp 2 u
    have hx : ‖x‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [PiLp.norm_sq_eq_of_L2,one_pow]
      exact hu
    have hn : ‖F z x‖ ≤ Real.exp M :=
      ((F z).le_opNorm x).trans (by rw [hx,mul_one]; exact hf.bound z hz)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    unfold x at hsq
    rw [h,PiLp.norm_sq_eq_of_L2,sq,← Real.exp_add,← two_mul] at hsq
    exact hsq
  · intro a ha
    change star (e.symm (F a)) * e.symm (F a) = 1
    set_option synthInstance.maxHeartbeats 160000 in
    rw [← map_star,← map_mul,(Unitary.mem_iff.mp (hu a ha)).1,map_one]
  · rw [h0,map_one]

end FourierSchur.HolomorphicPath

end
end

-- C One Mask Law
section

/-! # C.1. Tensor law with arbitrary disabled blocks
An inactive block has the point mass at the zero word. The conditional
is required only at a prefix of strictly positive probability.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.COneMaskLaw
open Finset Model
open NandCompiler (zeros)
open COneLaw (Lists)

variable {m n N : ℕ} (s : Lists m n) (keep : Fin s.count → Bool)

/-- The exact, possibly singular, target factor on one block. -/
def first (b : Fin s.count) (v : Bits (s.len b)) : ℝ :=
  if keep b then Refinement.prob (s.nodes b) 1 v else if v = zeros _ then 1 else 0

/-- The corresponding softened factor on this block. -/
def second (N : ℕ) (b : Fin s.count) (v : Bits (s.len b)) : ℝ :=
  if keep b then Interpolation.law (s.nodes b) (Interpolation.shiftScale N) v
  else if v = zeros _ then 1 else 0

def P (z : Bits m) : ℝ := ∏ b, first s keep b (s.read z b)
def Q (N : ℕ) (z : Bits m) : ℝ := ∏ b, second s keep N b (s.read z b)

theorem normalized (f : ∀ b, Bits (s.len b) → ℝ) (hf : ∀ b, ∑ v, f b v = 1) :
    ∑ z, (∏ b, f b (s.read z b)) = 1 := by
  rw [show (∑ z, ∏ b, f b (s.read z b)) = ∏ b, ∑ v, f b v from by
    rw [Fintype.prod_sum]
    exact Equiv.sum_comp s.read (fun y => ∏ b, f b (y b))]
  exact prod_eq_one fun b _ => hf b

theorem P_sum : ∑ z, P s keep z = 1 := by
  apply normalized s (first s keep)
  intro b
  by_cases h : keep b = true
  · simp only [first,h,if_true]
    exact Refinement.prob_sum _ (s.separated b).strictMono.injective _
  · simp [first,h]

theorem Q_sum (N : ℕ) : ∑ z, Q s keep N z = 1 := by
  apply normalized s (second s keep N)
  intro b
  by_cases h : keep b = true
  · simp only [second,h,if_true,COneLaw.law_eq]
    exact Refinement.prob_sum _ (s.separated b).strictMono.injective _
  · simp [second,h]

theorem first_nonneg (b : Fin s.count) (v : Bits (s.len b)) : 0 ≤ first s keep b v := by
  unfold first
  split
  · exact Refinement.prob_nonneg (s.separated b) zero_le_one le_rfl v
  · split <;> simp

theorem P_nonneg (z : Bits m) : 0 ≤ P s keep z := by
  exact prod_nonneg fun b _ => first_nonneg s keep b _

theorem second_nonneg (h : 0 < N) (b : Fin s.count) (v : Bits (s.len b)) :
    0 ≤ second s keep N b v := by
  unfold second
  split
  · rw [COneLaw.law_eq,show 2*Interpolation.shiftScale N = 1-1/(N:ℝ)^12 by
      unfold Interpolation.shiftScale; ring]
    exact Refinement.prob_nonneg (s.separated b) (sub_nonneg.mpr (COneLaw.epsilon_le h))
      (sub_le_self _ (by positivity)) v
  · split <;> simp

theorem Q_nonneg (h : 0<N) (z : Bits m) : 0 ≤ Q s keep N z := by
  exact prod_nonneg fun b _ => second_nonneg s keep h b _

theorem domination (h : 0<N) (z : Bits m) :
    (1-1/(N:ℝ)^12)^n.choose 2 * P s keep z ≤ Q s keep N z := by
  have h0 := sub_nonneg.mpr (COneLaw.epsilon_le h)
  have h1 : 1-1/(N:ℝ)^12 ≤ 1 := sub_le_self _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (COneLaw.pairs_le s))
    (P_nonneg s keep z)).trans ?_
  rw [P,Q,← prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  refine prod_le_prod
    (fun b _ => mul_nonneg (pow_nonneg h0 _) (first_nonneg s keep b _)) ?_
  intro b _
  by_cases hb : keep b = true
  · rw [first,if_pos hb,second,if_pos hb,COneLaw.law_eq,
      show 2*Interpolation.shiftScale N = 1-1/(N:ℝ)^12 by unfold Interpolation.shiftScale; ring]
    exact Refinement.rounding_domination (s.separated b) (by positivity) (COneLaw.epsilon_le h) _
  · have he : second s keep N b = first s keep b := by funext y; simp [first,second,hb]
    rw [he]
    exact mul_le_of_le_one_left (first_nonneg s keep _ _) (pow_le_one₀ h0 h1)

theorem overlap (h : 0<N) :
    (1-1/(N:ℝ)^12)^n.choose 2 ≤ ∑ z, Real.sqrt (P s keep z) * Real.sqrt (Q s keep N z) := by
  have h0 := sub_nonneg.mpr (COneLaw.epsilon_le h)
  have h1 : 1-1/(N:ℝ)^12 ≤ 1 := sub_le_self _ (by positivity)
  have hh := sum_le_sum (s:=univ) (fun z _ => Refinement.sqrt_overlap (P_nonneg s keep z)
    (pow_nonneg h0 _) (pow_le_one₀ h0 h1) (domination s keep h z))
  rw [← mul_sum,P_sum,mul_one] at hh
  exact hh

theorem distance (h : 0<N) :
    ∑ z, (Real.sqrt (P s keep z)-Real.sqrt (Q s keep N z))^2 ≤ ((n:ℝ)/(N:ℝ)^6)^2 := by
  have hh := overlap s keep h
  have hb : 1 - (n.choose 2 : ℝ) * (1/(N:ℝ)^12) ≤ (1-1/(N:ℝ)^12)^n.choose 2 := by
    rw [sub_eq_add_neg,← mul_neg,sub_eq_add_neg]
    exact one_add_mul_le_pow (a := -(1/(N:ℝ)^12)) (by linarith [COneLaw.epsilon_le h]) (n.choose 2)
  have hp : (n.choose 2 : ℝ) * 2 ≤ (n:ℝ)^2 := by
    rw [← COneLaw.pairs_eq]
    exact_mod_cast Refinement.pairs_le n
  calc
    _ = ∑ z, (P s keep z + Q s keep N z - 2*(Real.sqrt (P s keep z)*Real.sqrt (Q s keep N z))) := by
      apply sum_congr rfl
      intro z _
      rw [sub_sq,Real.sq_sqrt (P_nonneg s keep z),Real.sq_sqrt (Q_nonneg s keep h z)]
      ring
    _ ≤ _ := by
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,P_sum,Q_sum]
      rw [show ((n:ℝ)/(N:ℝ)^6)^2 = (n:ℝ)^2 * (1/(N:ℝ)^12) by ring]
      linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ 1/(N:ℝ)^12 by positivity)]

open Interpolation (compatible estimate mass estimate_eq)
open COneLaw (free compatible_iff read_insert free_insert free_oi free_other read_other)

def weight (N : ℕ) (z : Bits m) (U : Finset (Fin m)) (b : Fin s.count) : ℝ :=
  ∑ r ∈ compatible (s.read z b) (free s U b), second s keep N b r

theorem factor (N : ℕ) (z : Bits m) (U : Finset (Fin m)) :
    (∑ y ∈ compatible z U, Q s keep N y) =
      ∏ b, weight s keep N z U b := by
  classical
  let f := fun (b : Fin s.count) (r : Bits (s.len b)) =>
    if r ∈ compatible (s.read z b) (free s U b) then second s keep N b r else 0
  have hf (b : Fin s.count) : weight s keep N z U b = ∑ r, f b r := by
    unfold weight f
    rw [← sum_filter]
    simp
  simp_rw [hf]
  rw [Fintype.prod_sum,← Equiv.sum_comp s.read]
  have hs : (∑ y ∈ compatible z U, Q s keep N y) =
      ∑ y, if y ∈ compatible z U then Q s keep N y else 0 := by
    rw [← sum_filter]
    simp
  rw [hs]
  apply sum_congr rfl
  intro y _
  simp only [f,Fintype.prod_ite_zero,compatible_iff s y z U,Q]
  split_ifs <;> rfl

theorem cancel {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (i : ι)
    (h : ∀ j, j ≠ i → f j = g j) (hp : 0 < ∏ j, g j) :
    (∏ j, f j) / (∏ j, g j) = f i / g i := by
  have he : ∏ j ∈ univ.erase i, f j = ∏ j ∈ univ.erase i, g j :=
    prod_congr rfl (fun j hj => h j (mem_erase.mp hj).1)
  rw [← mul_prod_erase univ g (mem_univ i)] at hp ⊢
  rw [← mul_prod_erase univ f (mem_univ i),he]
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul hp.ne')

theorem inactive (N : ℕ) (i : Fin m) (hi : keep (s.block i) ≠ true) (y : Bits m)
    (hy : y i ≠ false) : Q s keep N y = 0 := by
  obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
  rw [s.block_ix] at hi
  have h : s.read y b ≠ zeros _ := fun e => hy (congrFun e j)
  exact prod_eq_zero (mem_univ b) (by rw [second,if_neg hi,if_neg h])

theorem conditional (hN : 32*n ≤ N) (z : Bits m) (i : Fin m)
    (h : 0 < (∑ y : Bits m with ∀ j < i, y j = z j, Q s keep N y)) :
    COneTree.chance (Q s keep N) z i =
      if keep (s.block i) then COneLaw.cond s N z i else 1 := by
  split
  · rename_i hkeep
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [s.block_ix] at hkeep
    rw [COneTree.chance,← COneLaw.prefix_zero,← COneLaw.prefix_free,factor,factor]
    rw [← COneLaw.prefix_free,factor] at h
    rw [cancel _ _ b _ h,COneLaw.conditional s hN]
    · have hw (v : Bits m) (U : Finset (Fin m)) : weight s keep N v U b =
          mass (s.nodes b) (Interpolation.shiftScale N) (s.read v b) (free s U b) := by
        simp only [weight,second,hkeep,if_true,Interpolation.mass]
      rw [hw,hw,read_insert,free_insert,free_oi,
        estimate_eq (s.geometry hN b) _ (i:=j) (U:=Ioi j) (by simp)]
    · intro c hc
      rw [weight,weight,free_other s _ b j hc,read_other s z b j hc]
  · rename_i hkeep
    rw [COneTree.chance]
    apply (div_eq_one_iff_eq h.ne').mpr
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : y i = false
    · simp [hy]
    · simp [hy,inactive s keep N i hkeep y hy]

end FourierSchur.COneMaskLaw

end
end

-- C Build Cell
section

/-! # C.4. One-hot cell and lower dyadic endpoint from dynamic inputs
The promise on the coordinates is used for the correctness theorem only.
The Boolean circuits act on every pair of words of the indicated width.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildCell

open FourierSchur.Interpolation FourierSchur.BitCircuit
open FourierSchur.CFourSlots (Code)

def mark (L k : ℕ) (p : Input L) : Code L → Bool
  | none => false
  | some (e,a) => decide (e.val = k) &&
    decide (p.1.toNat / 2^e.val = p.2.toNat / 2^e.val + (a.val+1))

def hot (L : ℕ) (p : Input L) : Code L → Bool :=
  mark L (level L p.1.toNat p.2.toNat) p

def lower (L k : ℕ) (p : Input L) : BitVec (L+2) := (p.2 >>> k) <<< k

def base (L : ℕ) (p : Input L) : BitVec (L+2) :=
  lower L (level L p.1.toNat p.2.toNat) p

theorem hot_eq {L : ℕ} (p : Input L) (hj : p.2.toNat < p.1.toNat)
    (hi : p.1.toNat ≤ 2^L) (s : Code L) :
    hot L p s = decide (s = CFourSlots.code L p.1.toNat p.2.toNat hj hi) := by
  rcases s with _ | ⟨e,a⟩
  · simp [hot,mark,CFourSlots.code]
  · apply Bool.eq_iff_iff.mpr
    simp only [hot,mark,Bool.and_eq_true,decide_eq_true_eq,CFourSlots.code,
      Option.some.injEq,Prod.mk.injEq,Fin.ext_iff]
    refine and_congr_right fun he => ?_
    rw [he]
    have h := slot_bound hj hi
    dsimp only at h
    omega

theorem base_value {L : ℕ} (p : Input L) :
    (base L p).toNat = CFourKernel.left L p.1.toNat p.2.toNat := by
  rw [base,lower,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt ((Nat.div_mul_le_self _ _).trans_lt p.2.isLt)]
  rfl

theorem base_eq {L : ℕ} (p : Input L) (_hj : p.2.toNat < p.1.toNat)
    (_hi : p.1.toNat ≤ 2^L) :
    (base L p).toNat = CFourKernel.left L p.1.toNat p.2.toNat := base_value p

theorem equality_cost (L k c : ℕ) (hc : c ≤ 3) :
    HasCost (fun p : Input L => decide (p.1.toNat / 2^k = p.2.toNat / 2^k + c))
      (testCost L + testCost L + 1) := by
  have hi := HasCost.fst (BitVec (L+2)) (BitVec (L+2))
  have hj := HasCost.snd (BitVec (L+2)) (BitVec (L+2))
  have h := BitArithmetic.gate (fun x y => !x && !y)
    (less L k (by decide : 0 ≤ 3) hc hi hj) (less L k hc (by decide : 0 ≤ 3) hj hi)
  have he : (fun p : Input L => decide (p.1.toNat / 2^k = p.2.toNat / 2^k + c)) =
      (fun p => !decide (p.1.toNat / 2^k + 0 < p.2.toNat / 2^k + c) &&
        !decide (p.2.toNat / 2^k + c < p.1.toNat / 2^k + 0)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [he]
  exact h

def markCost (L : ℕ) : ℕ := 2 + (testCost L + testCost L + 1) + 1

theorem mark_cost (L k : ℕ) (s : Code L) :
    HasCost (fun p : Input L => mark L k p s) (markCost L) := by
  rcases s with _ | ⟨e,a⟩
  · exact (HasCost.const (Input L) false).mono (by unfold markCost; omega)
  · exact BitArithmetic.gate (· && ·) (HasCost.const (Input L) (decide (e.val = k)))
      (equality_cost L e.val (a.val+1) (by omega))

theorem upshift (n k : ℕ) : HasCost (fun x : BitVec n => x <<< k) (n*2) := by
  apply HasCost.ofBits
  intro i
  exact (BitArithmetic.shift_bit n k i).comp
    ((HasCost.id (BitVec n)).pair (HasCost.id (BitVec n)))

def lowerCost (L : ℕ) : ℕ := (L+2)*2+(L+2)*2

theorem lower_cost (L k : ℕ) : HasCost (lower L k) (lowerCost L) := by
  have h := (upshift (L+2) k).comp (shift (L+2) k)
  unfold lower lowerCost
  simpa only [zero_add] using h.comp (HasCost.snd (BitVec (L+2)) (BitVec (L+2)))

open Polynomial

def budget : Polynomial ℕ :=
  let o : Polynomial ℕ := ((X+2)*2+(X+4)*2)+2+8*((X+4)+1)^2
  let t := o + o + (4*(X+4)+5)
  let m := 2 + (t + t + 1) + 1
  let b : Polynomial ℕ := (X+2)*2+(X+2)*2
  ((X+1)*3+1)*(m + X*(t + m + 3)) + (b + X*(t + b + (X+2)*3))

def hotCost (L : ℕ) := ((L+1)*3+1)*(markCost L + L*(testCost L + markCost L + 3))
def baseCost (L : ℕ) := lowerCost L + L*(testCost L + lowerCost L + (L+2)*3)

theorem budget_eval (L : ℕ) : budget.eval L = hotCost L + baseCost L := by
  simp [budget,hotCost,baseCost,markCost,testCost,lowerCost,offsetCost]

theorem hot_raw (L : ℕ) : HasCost (hot L) (hotCost L) := by
  have hs (s : Code L) := scan L L (fun k p => mark L k p s) (fun k => mark_cost L k s)
  have ht := HasCost.tabulate (f := fun s p => hot L p s) hs
  have hc : Fintype.card (Code L) = (L+1)*3+1 := by simp [Code]
  rw [hc] at ht
  exact ht

theorem base_raw (L : ℕ) : HasCost (base L) (baseCost L) :=
  scan L L (lower L) (lower_cost L)

theorem hot_cost (L : ℕ) : HasCost (hot L) (budget.eval L) :=
  (hot_raw L).mono (by rw [budget_eval]; exact Nat.le_add_right _ _)

theorem base_cost (L : ℕ) : HasCost (base L) (budget.eval L) :=
  (base_raw L).mono (by rw [budget_eval]; exact Nat.le_add_left _ _)

theorem both_cost (L : ℕ) : HasCost (fun p => (hot L p,base L p)) (budget.eval L) := by
  rw [budget_eval]
  exact (hot_raw L).pair (base_raw L)

end FourierSchur.CBuildCell

end
end

-- C Two Det Identity
section

/-! C.2. A factorial-scaled Faddeev–LeVerrier recurrence.
Extract successive coefficients from adj(I + tM) and det(I + tM).
The construction needs only addition and multiplication over ℤ. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.CTwoDet
open Matrix Polynomial Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem jacobi (A : Matrix ι ι ℤ[X]) :
    derivative A.det = (A.adjugate * A.map derivative).trace := by
  have he (i : ι) : (A.adjugate * A.map derivative) i i =
      (A.updateCol i (fun j => derivative (A j i))).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  rw [Matrix.trace]
  simp only [diag_apply,he,det_apply,Units.smul_def,derivative_sum,derivative_smul,
    derivative_prod_finset,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← prod_erase_mul _ _ (mem_univ i),updateCol_self]
  congr 1
  exact prod_congr rfl fun j hj => (updateCol_ne (mem_erase.mp hj).1).symm

theorem leading (A : Matrix ι ι ℤ[X]) (h : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.coeff (Fintype.card ι) = (A.map (fun f => f.coeff 1)).det := by
  simp only [det_apply,finsetSum_coeff,Units.smul_def,coeff_smul,map_apply]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  simpa only [card_univ,mul_one] using
    coeff_prod_of_natDegree_le (s:=univ) (fun j => A (σ j) j) 1 (fun j _ => h _ _)

def pencil (M : Matrix ι ι ℤ) : Matrix ι ι ℤ[X] := 1 + (X:ℤ[X]) • M.map C

def aux (M : Matrix ι ι ℤ) (k : ℕ) : Matrix ι ι ℤ :=
  (pencil M).adjugate.map (fun f => f.coeff k)

omit [Fintype ι] in
theorem pencil_entry (M : Matrix ι ι ℤ) (i j : ι) :
    pencil M i j = C ((1 : Matrix ι ι ℤ) i j) + X * C (M i j) := by
  simp [pencil,Matrix.one_apply,apply_ite C]

omit [Fintype ι] in
theorem pencil_degree (M : Matrix ι ι ℤ) (i j : ι) :
    (pencil M i j).natDegree ≤ 1 := by
  rw [pencil_entry]
  refine natDegree_add_le _ _ |>.trans (max_le (by simp) ?_)
  exact (natDegree_mul_le).trans (by simp)

theorem top_det (M : Matrix ι ι ℤ) :
    (pencil M).det.coeff (Fintype.card ι) = M.det := by
  rw [leading _ (pencil_degree M)]
  congr 1
  ext i j
  rw [map_apply,pencil_entry,coeff_add,coeff_C,if_neg (by decide),zero_add]
  exact (coeff_X_mul _ 0).trans coeff_C_zero

theorem top_aux (M : Matrix ι ι ℤ) : aux M (Fintype.card ι) = 0 := by
  ext i j
  rw [aux,map_apply,adjugate_apply,Matrix.zero_apply,leading]
  · apply det_eq_zero_of_row_eq_zero j
    intro k
    by_cases h : k = i <;> simp [coeff_one,h]
  · intro k l
    by_cases h : k = j
    · subst k
      by_cases e : l = i <;> simp [e]
    · rw [updateRow_ne h]
      exact pencil_degree _ _ _

theorem aux_zero (M : Matrix ι ι ℤ) : aux M 0 = 1 := by
  have hz : (evalRingHom (0:ℤ)).mapMatrix (pencil M) = 1 := by
    ext i j
    simp [RingHom.mapMatrix_apply,pencil_entry]
  have he := (evalRingHom (0:ℤ)).map_adjugate (pencil M)
  rw [hz,adjugate_one] at he
  simpa only [aux,coeff_zero_eq_eval_zero,RingHom.mapMatrix_apply] using! he

theorem entry_prod (M : Matrix ι ι ℤ) (k : ℕ) (i j : ι) :
    (((pencil M).adjugate * M.map C) i j).coeff k = (aux M k * M) i j := by
  simp only [Matrix.mul_apply,finsetSum_coeff,map_apply,coeff_mul_C,aux]

theorem aux_trace (M : Matrix ι ι ℤ) (k : ℕ) :
    (aux M k * M).trace = (pencil M).det.coeff (k+1) * ((k:ℤ)+1) := by
  have hp : (pencil M).map derivative = M.map C := by
    ext i j
    simp [pencil_entry]
  rw [← coeff_derivative,jacobi,hp]
  simp only [Matrix.trace,diag_apply,finsetSum_coeff,entry_prod]

theorem aux_succ (M : Matrix ι ι ℤ) (k : ℕ) :
    aux M (k+1) + aux M k * M =
      (pencil M).det.coeff (k+1) • (1 : Matrix ι ι ℤ) := by
  have he : (pencil M).adjugate + (X:ℤ[X]) • ((pencil M).adjugate * M.map C) =
      (pencil M).det • (1 : Matrix ι ι ℤ[X]) := by
    have hj := adjugate_mul (pencil M)
    conv at hj => lhs; rhs; unfold pencil
    rw [mul_add,mul_one,Matrix.mul_smul] at hj
    exact hj
  ext i j
  have ha := congrArg (fun P : Matrix ι ι ℤ[X] => (P i j).coeff (k+1)) he
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,coeff_add,coeff_X_mul,
    entry_prod] at ha
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine ha.trans ?_
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem recur_eq (M : Matrix ι ι ℤ) (k : ℕ) :
    recur M k = (k.factorial : ℤ) • aux M k := by
  induction k with
  | zero => simp [recur,aux_zero]
  | succ k ih =>
    have e : aux M (k+1) =
        (pencil M).det.coeff (k+1) • (1 : Matrix ι ι ℤ) - aux M k * M :=
      eq_sub_of_add_eq (aux_succ M k)
    rw [recur,ih,Matrix.smul_mul,trace_smul,aux_trace,e,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,smul_sub,smul_smul,smul_smul,smul_eq_mul]
    rw [show (k.factorial:ℤ) * ((pencil M).det.coeff (k+1) * (k+1)) =
      ((k:ℤ)+1)*k.factorial*(pencil M).det.coeff (k+1) by ring]

theorem denominator_eq (M : Matrix ι ι ℤ) :
    denominator M = ((Fintype.card ι).factorial:ℤ) * M.det := by
  unfold denominator
  split
  · rename_i h
    have := Fintype.card_eq_zero_iff.mp h
    simp [Matrix.det_isEmpty]
  · rename_i h
    have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
    rw [recur_eq,Matrix.smul_mul,trace_smul,aux_trace,hn,top_det,smul_eq_mul]
    have hf := Nat.factorial_succ (Fintype.card ι - 1)
    rw [hn] at hf
    rw [hf,Nat.cast_mul,← Nat.cast_add_one,hn]
    ring

theorem identity (M : Matrix ι ι ℤ) :
    numerator M * M = denominator M • (1 : Matrix ι ι ℤ) := by
  by_cases h : Fintype.card ι = 0
  · have := Fintype.card_eq_zero_iff.mp h
    ext i
    exact isEmptyElim i
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
  have he : recur M (Fintype.card ι - 1 + 1) = 0 := by
    rw [hn,recur_eq,top_aux,smul_zero]
  rw [recur,sub_eq_zero] at he
  rw [numerator,Matrix.smul_mul,denominator,if_neg h,he,← Nat.cast_add_one,hn]

end FourierSchur.CTwoDet

end
end

-- C Two Pack Fixed
section

/-! # C.2. Exact conversion between signed fixed-point grids

First sign-extend the integer word. Then increase the number of fractional
places by a fixed left shift. The additional integer places ensure even
the most negative representable source word fits the destination.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.CTwoPackFixed
open BitCircuit ElementaryFixed
variable {p q : ℕ}

def promote (q : ℕ) (x : W p) : W q :=
  x.signExtend (2*q+4) <<< (q-p)

theorem promote_cost (p q : ℕ) : HasCost (promote (p:=p) q) ((2*q+4)*2) := by
  have hshift (w k : ℕ) : HasCost (fun x : BitVec w => x <<< k) (w*2) := by
    apply HasCost.ofBits
    intro i
    exact (BitArithmetic.shift_bit w k i).comp
      ((HasCost.id (BitVec w)).pair (HasCost.id (BitVec w)))
  have he := (HasCost.id (W p)).signExtend (w:=2*q+4) (by omega)
  have hs := (hshift (2*q+4) (q-p)).comp he
  rw [Nat.zero_add] at hs
  exact hs

theorem pow_int (w k : ℕ) : BitVec.twoPow w k = BitVec.ofInt w ((2:ℤ)^k) := by
  have he : (((2:ℕ)^k : ℕ):ℤ) = (2:ℤ)^k := by simp
  rw [← he,BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow,BitVec.toNat_ofNat]

theorem promote_int (h : p ≤ q) (x : W p) :
    (promote q x).toInt = x.toInt * (2:ℤ)^(q-p) := by
  rw [promote,BitVec.shiftLeft_eq_mul_twoPow,BitVec.signExtend,pow_int,← BitVec.ofInt_mul]
  rcases h.eq_or_lt with rfl|hlt
  · rw [Nat.sub_self,pow_zero,mul_one,BitVec.ofInt_toInt]
  apply ElementaryBits.exact_cast (by omega)
  rw [abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^(q-p))]
  have hx : |x.toInt| ≤ (2:ℤ)^(2*p+4-1) :=
    abs_le.mpr ⟨BitVec.le_toInt x,BitVec.toInt_lt.le⟩
  refine (mul_le_mul_of_nonneg_right hx (by positivity : (0:ℤ) ≤ 2^(q-p))).trans_lt ?_
  rw [← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem val_promote (h : p ≤ q) (x : W p) : val (promote q x) = val x := by
  have hp : (2:ℝ)^q = 2^p * 2^(q-p) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [val,val,promote_int h,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,hp]
  field_simp

end FourierSchur.CTwoPackFixed

end
end

-- Elementary Polynomial
section

/-! # A.2. Compiling real polynomials to Boolean circuits

The coefficients are quantized independently. Arithmetic in the evaluation
DAG is modular and the no-wrap proof is required only for the final value. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryPolynomial
open Finset Polynomial FourierSchur.BitCircuit FourierSchur.ElementaryBits
open FourierSchur.ElementaryFixed FourierSchur.IntegerGates

def precision (w n p q : ℕ) : ℕ := w*n + n + p + q + 2

def gates (w n p q : ℕ) : ℕ :=
  let T := wordCost (2*precision w n p q+4)
  2 + n*(2 + (2+n*T) + T + T)

def integerPoly (b n : ℕ) (P : ℝ[X]) (x : ℤ) : ℤ :=
  ∑ i ∈ range n, ⌊P.coeff i * 2^b⌋ * x^i

def evaluate (w n p q : ℕ) (P : ℝ[X]) (x : BitVec w) : W (precision w n p q) :=
  BitVec.ofInt _ (integerPoly (precision w n p q) n P x.toInt)

theorem power_cost (w v i : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => (x.signExtend v)^i) (2+i*wordCost v) := by
  induction i with
  | zero => simpa using HasCost.const (BitVec w) (1:BitVec v)
  | succ i ih =>
    simp only [pow_succ]
    exact ((arithmetic_gates v).mul.comp (ih.pair ((HasCost.id _).signExtend hw))).mono
      (by rw [Nat.succ_mul]; omega)

theorem eval_cost (w n p q : ℕ) (hw : 1 ≤ w) (P : ℝ[X]) :
    HasCost (evaluate w n p q P) (gates w n p q) := by
  let b := precision w n p q
  let v := 2*b+4
  let T := wordCost v
  let a := fun i : ℕ => ⌊P.coeff i * 2^b⌋
  have hc (i : ℕ) : HasCost (fun x : BitVec w => (a i:BitVec v) * x.signExtend v ^ (min i n))
      (2+(2+n*T)+T) := by
    refine ((arithmetic_gates v).mul.comp ((HasCost.const _ _).pair
      (power_cost _ _ _ hw))).mono ?_
    have he := Nat.mul_le_mul_right T (min_le_right i n)
    unfold T at *
    omega
  have hh := MatrixCircuit.sum_cost (arithmetic_gates v)
    (fun i (x : BitVec w) => (a i:BitVec v) * x.signExtend v ^ (min i n)) hc (range n)
  have he : evaluate w n p q P =
      (fun x : BitVec w => ∑ i ∈ range n, (a i:BitVec v) * x.signExtend v ^ (min i n)) := by
    funext x
    change ((∑ i ∈ range n, a i * x.toInt^i : ℤ):BitVec v) = _
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [min_eq_left (mem_range.mp hi).le, Int.cast_mul, Int.cast_pow]
    rfl
  rw [he]
  rw [card_range] at hh
  exact hh

theorem quantization (b : ℕ) (x : ℝ) :
    |(⌊x*2^b⌋:ℝ)/2^b - x| ≤ ((2:ℝ)^b)⁻¹ := by
  have hl : (⌊x*2^b⌋:ℝ)/2^b ≤ x := (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub, sub_le_iff_le_add,
    ← one_div, ← add_div, le_div_iff₀ (by positivity)]
  linarith [Int.lt_floor_add_one (x*2^b)]

theorem budget (w n p q : ℕ) :
    (n:ℝ) * (((2:ℝ)^(precision w n p q))⁻¹ * 2^(w*n)) ≤ ((2:ℝ)^(p+1))⁻¹ := by
  have h₁ : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have h₂ : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  unfold precision
  rw [pow_add, pow_add, pow_add, pow_add, pow_succ (2:ℝ) p]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2:ℝ)^n by positivity)]

theorem poly_error {w n : ℕ} (p q : ℕ) {P : ℝ[X]} (hP : P.natDegree < n) (x : BitVec w) :
    let b := precision w n p q
    |(integerPoly b n P x.toInt:ℝ)/2^b - P.eval (x.toInt:ℝ)| ≤ ((2:ℝ)^(p+1))⁻¹ := by
  intro b
  rw [integerPoly, Int.cast_sum, sum_div, eval_eq_sum_range' hP, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ range n, ((2:ℝ)^b)⁻¹ * 2^(w*n)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    rw [Int.cast_mul, Int.cast_pow, mul_div_right_comm, ← sub_mul, abs_mul, abs_pow]
    have h₁ : |(x.toInt:ℝ)|^i ≤ 2^(w*n) := by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_word_real x) i).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (mem_range.mp hi).le)
    exact mul_le_mul (quantization _ _) h₁ (by positivity) (by positivity)
  · simpa only [sum_const, card_range, nsmul_eq_mul] using budget w n p q

theorem eval_error {w n : ℕ} (p q : ℕ) {P : ℝ[X]} (hP : P.natDegree < n) (x : BitVec w)
    {y : ℝ} (hy : |y| ≤ 2^q) (he : |P.eval (x.toInt:ℝ)-y| ≤ ((2:ℝ)^(p+1))⁻¹) :
    |val (evaluate w n p q P x) - y| ≤ ((2:ℝ)^p)⁻¹ := by
  let b := precision w n p q
  let z := (integerPoly b n P x.toInt:ℝ)/2^b
  have h₁ : |z-y| ≤ ((2:ℝ)^p)⁻¹ := by
    refine (abs_sub_le _ (P.eval (x.toInt:ℝ)) _).trans ((add_le_add (poly_error p q hP x) he).trans_eq ?_)
    rw [pow_succ]
    field_simp
    ring
  have h₂ : |z| ≤ 4 * 2^b := by
    have hq : (2:ℝ)^q ≤ 2^b := pow_le_pow_right₀ (by norm_num) (by unfold b precision; omega)
    have hb : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
    linarith [abs_sub_abs_le_abs_sub z y, inv_le_one_of_one_le₀ (one_le_pow₀
      (show (1:ℝ) ≤ 2 by norm_num) (n:=p))]
  rw [evaluate, val_int h₂]
  exact h₁

end FourierSchur.ElementaryPolynomial

end
end

-- Elementary Power
section

/-! # Appendix E.1. Fixed-point powering by a binary exponent -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryPower
open FourierSchur.BitCircuit FourierSchur.ElementaryFixed

variable {p n : ℕ}

def one (p : ℕ) : C p := (quant p 1, quant p 0)

def step (x y : C p) (b : Bool) : C p :=
  if b then cmul (cmul y y) x else cmul y y

def ladder : ℕ → C p → BitVec n → C p
  | 0, _, _ => one p
  | k+1, x, u => step x (ladder k x (u >>> 1)) (u.getLsbD 0)

def cpow (x : C p) (u : BitVec n) : C p := ladder n x u

def powerCost (p n : ℕ) : ℕ := 2 + n*(3*cost p + 20*(p+n+4))

theorem cv_one (p : ℕ) : cv (one p) = 1 := by
  have hp : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  have he : ⌊(2:ℝ)^p⌋ = (2:ℤ)^p := by
    exact_mod_cast (Int.floor_intCast ((2:ℤ)^p) (R := ℝ))
  apply Complex.ext
  · rw [cv_re, one, quant, one_mul, he, val_int] <;> push_cast <;> field_simp <;> norm_num
    linarith
  · change val (quant p 0) = (0:ℝ)
    rw [quant, zero_mul, Int.floor_zero, val_int] <;> simp

theorem cmul_error {x y : C p} {a b : ℂ} {d e : ℝ} (hp : 4 ≤ p)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : d ≤ 1) (he : e ≤ 1)
    (hx : ‖cv x-a‖ ≤ d) (hy : ‖cv y-b‖ ≤ e) :
    ‖cv (cmul x y) - a*b‖ ≤ 4*((2:ℝ)^p)⁻¹ + (2*d + e) := by
  have h₁ : ‖cv x‖ ≤ 2 := by linarith [norm_le_norm_sub_add (cv x) a]
  have h₂ : ‖cv y‖ ≤ 2 := by linarith [norm_le_norm_sub_add (cv y) b]
  have h₃ : ‖cv x‖ * ‖cv y‖ ≤ 2^p := by
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans ?_
    exact (show (2:ℝ)*2 ≤ 2^4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hp)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cv x*cv y) _).trans
    (add_le_add (cv_cmul h₃) ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a*cv y) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul h₂ hx (norm_nonneg _) (by norm_num)
  · rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hy

theorem power_bit (u : BitVec n) (z : ℂ) :
    z^u.toNat = if u.getLsbD 0 then (z^(u >>> 1).toNat * z^(u >>> 1).toNat)*z
      else z^(u >>> 1).toNat * z^(u >>> 1).toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one, ← pow_add]
  change z^u.toNat = if u.toNat.testBit 0 then _ else _
  rw [Nat.testBit_zero]
  split
  · rw [← pow_succ]
    simp only [decide_eq_true_eq] at *
    congr 1
    omega
  · simp only [decide_eq_true_eq] at *
    congr 1
    omega

theorem ladder_error (x : C p) (u : BitVec n) {z : ℂ} {δ : ℝ} (hp : 4 ≤ p)
    (hz : ‖z‖ ≤ 1) (hx : ‖cv x-z‖ ≤ δ)
    (k : ℕ) (hu : u.toNat < 2^k) (hsmall : (δ+4*((2:ℝ)^p)⁻¹)*2^(4*k) ≤ 1) :
    ‖cv (ladder k x u) - z^u.toNat‖ ≤ (δ+4*((2:ℝ)^p)⁻¹)*2^(4*k) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hx
  induction k generalizing u with
  | zero =>
    have h₀ : u.toNat = 0 := by rw [pow_zero] at hu; omega
    rw [ladder, cv_one, h₀, pow_zero, sub_self, norm_zero]
    positivity
  | succ k ih =>
    let d := (δ+4*((2:ℝ)^p)⁻¹)*2^(4*k)
    have hd : 0 ≤ d := by unfold d; positivity
    have h₁ : δ+4*((2:ℝ)^p)⁻¹ ≤ d :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have h₂ : (δ+4*((2:ℝ)^p)⁻¹)*2^(4*(k+1)) = 16*d := by
      rw [Nat.mul_add, pow_add]
      unfold d
      ring
    rw [h₂] at hsmall ⊢
    let v : BitVec n := u >>> 1
    have hv : v.toNat < 2^k := by
      rw [pow_succ] at hu
      unfold v
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
      omega
    have hw : ‖z^v.toNat‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have h₃ := ih v hv (show d ≤ 1 by linarith)
    let y := ladder k x v
    have h₄ : ‖cv (cmul y y) - z^v.toNat * z^v.toNat‖ ≤ 4*d :=
      (cmul_error hp hw hw (show d ≤ 1 by linarith) (show d ≤ 1 by linarith) h₃ h₃).trans
        (by linarith)
    rw [ladder, step, power_bit]
    split
    · have hz' : ‖z^v.toNat * z^v.toNat‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hw
      have ht : 0 < ((2:ℝ)^p)⁻¹ := by positivity
      exact (cmul_error hp hz' hz (show 4*d ≤ 1 by linarith) (show δ ≤ 1 by linarith) h₄ hx).trans (by linarith)
    · exact h₄.trans (by linarith)

theorem cpow_error (x : C p) (u : BitVec n) {z : ℂ} {δ : ℝ} (hp : 4 ≤ p)
    (hz : ‖z‖ ≤ 1) (hx : ‖cv x-z‖ ≤ δ) (hsmall : (δ+4*((2:ℝ)^p)⁻¹)*2^(4*n) ≤ 1) :
    ‖cv (cpow x u) - z^u.toNat‖ ≤ (δ+4*((2:ℝ)^p)⁻¹)*2^(4*n) :=
  ladder_error x u hp hz hx n u.isLt hsmall

theorem step_cost (p : ℕ) :
    HasCost (fun z : (C p × Bool) × C p => step z.1.1 z.2 z.1.2)
      (3*cost p + (2*p+4+ (2*p+4))*3) := by
  have h₁ := HasCost.fst (C p × Bool) (C p)
  have hx := (HasCost.fst (C p) Bool).comp h₁
  have hb := (HasCost.snd (C p) Bool).comp h₁
  have hy := HasCost.snd (C p × Bool) (C p)
  have hs := (cmul_cost p).comp (hy.pair hy)
  have hu := (cmul_cost p).comp (hs.pair hx)
  refine ((RoutingCircuit.select (C p)).comp (hb.pair (hu.pair hs))).mono ?_
  simp only [C, W, width_product, width_bitvec]
  omega

theorem shift_cost (n : ℕ) : HasCost (fun x : BitVec n => x >>> 1) (n*2) := by
  apply HasCost.ofBits
  intro i
  rw [show (fun x : BitVec n => (x >>> 1).getLsbD i.val) =
    (fun x => x.getLsbD (1+i.val)) from funext fun x => BitVec.getLsbD_ushiftRight _ _ _]
  by_cases h : 1+i.val < n
  · exact ((HasCost.id (BitVec n)).bit ⟨_,h⟩).mono (by omega)
  · simp only [BitVec.getLsbD_of_ge _ _ (le_of_not_gt h)]
    exact HasCost.const _ false

theorem low_cost (n : ℕ) : HasCost (fun x : BitVec n => x.getLsbD 0) 2 := by
  cases n with
  | zero =>
    simp only [BitVec.getLsbD_zero_length]
    exact HasCost.const _ false
  | succ n => exact ((HasCost.id _).bit ⟨0,by omega⟩).mono (by omega)

theorem ladder_cost (p n k : ℕ) :
    HasCost (fun z : C p × BitVec n => ladder k z.1 z.2)
      (2+k*(3*cost p + 20*(p+n+4))) := by
  induction k with
  | zero => simpa only [ladder,Nat.zero_mul,Nat.add_zero] using HasCost.const (C p × BitVec n) (one p)
  | succ k ih =>
    have hx := HasCost.fst (C p) (BitVec n)
    have hu := HasCost.snd (C p) (BitVec n)
    have hy := ih.comp (hx.pair ((shift_cost n).comp hu))
    have hb := (low_cost n).comp hu
    refine ((step_cost p).comp ((hx.pair hb).pair hy)).mono ?_
    rw [Nat.succ_mul k]
    omega

theorem cpow_cost (p n : ℕ) :
    HasCost (fun z : C p × BitVec n => cpow z.1 z.2) (powerCost p n) :=
  ladder_cost p n n

end FourierSchur.ElementaryPower

end
end

-- Elementary Search
section

/-! # A.2. Binary search with a shared comparator circuit

Bits are decided from most significant to least significant. The running
partial result and the original input are retained through the loop. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ElementarySearch
open FourierSchur.BitCircuit

variable {A : Type} {n : ℕ}

def trial (k : ℕ) (y : BitVec n) := y + BitVec.ofNat n (2^k)

def update (f : A × BitVec n → Bool) (k : ℕ) (z : A × BitVec n) : A × BitVec n :=
  (z.1, if f (z.1,trial k z.2) then trial k z.2 else z.2)

def loop (f : A × BitVec n → Bool) : ℕ → A × BitVec n → BitVec n
  | 0, z => z.2
  | k+1, z => loop f k (update f k z)

def search (f : A × BitVec n → Bool) (x : A) := loop f n (x,0)

def charge (n s : ℕ) := 2 + n*(2*(2+8*(n+1)^2)+s+3*n)

theorem trial_val {k : ℕ} {y : BitVec n} (h : y.toNat + 2^k < 2^n) :
    (trial k y).toNat = y.toNat + 2^k := by
  rw [trial, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show 2^k < 2^n by omega), Nat.mod_eq_of_lt h]

theorem loop_exact (f : A × BitVec n → Bool) (x : A) (m : ℕ)
    (hf : ∀ t, f (x,t) = true ↔ t.toNat ≤ m)
    (k : ℕ) (y : BitVec n)
    (hl : y.toNat ≤ m) (hu : m < y.toNat + 2^k) (ht : y.toNat + 2^k ≤ 2^n) :
    (loop f k (x,y)).toNat = m := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at hu
    rw [loop]
    change y.toNat = m
    omega
  | succ k ih =>
    rw [pow_succ] at hu ht
    have he := trial_val (y:=y) (k:=k) (by omega)
    rw [loop, update]
    dsimp only
    split
    · rename_i hh
      exact ih (trial k y) ((hf _).mp hh) (by omega) (by omega)
    · rename_i hh
      have : ¬ (trial k y).toNat ≤ m := fun h => hh ((hf _).mpr h)
      exact ih y hl (by omega) (by omega)

theorem search_exact (f : A × BitVec n → Bool) (x : A) {m : ℕ}
    (hm : m < 2^n) (hf : ∀ t, f (x,t) = true ↔ t.toNat ≤ m) :
    (search f x).toNat = m := by
  apply loop_exact f x m hf <;> simp [hm]

theorem search_real (f : A × BitVec n → Bool) (x : A) {r : ℝ}
    (hr : 0 ≤ r) (hu : r < 2^n)
    (hf : ∀ t, f (x,t) = true ↔ (t.toNat:ℝ) ≤ r) :
    (search f x).toNat = ⌊r⌋₊ := by
  apply search_exact
  · exact (Nat.floor_lt hr).mpr (by simpa using hu)
  · intro t
    rw [hf, Nat.le_floor_iff hr]

variable [Encoding A]

theorem update_cost (f : A × BitVec n → Bool) {s : ℕ} (hf : HasCost f s) (k : ℕ) :
    HasCost (update f k) (2*(2+8*(n+1)^2)+s+3*n) := by
  have hx := HasCost.fst A (BitVec n)
  have hy := HasCost.snd A (BitVec n)
  have ht := (BitArithmetic.add n).comp (hy.pair (HasCost.const _ (BitVec.ofNat n (2^k))))
  have hb := hf.comp (hx.pair ht)
  have hr := (RoutingCircuit.select (BitVec n)).comp (hb.pair (ht.pair hy))
  exact (hx.pair hr).mono (by rw [width_bitvec]; omega)

theorem loop_cost (f : A × BitVec n → Bool) {s : ℕ} (hf : HasCost f s) (k : ℕ) :
    HasCost (loop f k) (k*(2*(2+8*(n+1)^2)+s+3*n)) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact HasCost.snd A (BitVec n)
  | succ k ih =>
    exact (ih.comp (update_cost f hf k)).mono (by rw [Nat.succ_mul k]; omega)

theorem search_cost (f : A × BitVec n → Bool) {s : ℕ} (hf : HasCost f s) :
    HasCost (search f) (charge n s) := by
  exact (loop_cost _ hf n).comp ((HasCost.id _).pair (HasCost.const A (0:BitVec n)))

end FourierSchur.ElementarySearch

end
end

-- Query Precision
section

/-! # Lemma 6.1 and Proposition 7.1. Precision of the retained pulse time

The norm is the operator norm in each finite-dimensional application.
The floor encoding never leaves the closed promise interval, including
at negative times and both endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.QueryPrecision
open ModeDecomposition ElementaryFixed
variable {A : Type*} [CStarAlgebra A]

def evolution (H : A) (D x : ℝ) : A := rotation H (-x / D)

theorem rotation_lipschitz {H : A} (hH : IsSelfAdjoint H) (x y : ℝ) :
    ‖rotation H x - rotation H y‖ ≤ |x-y| * ‖H‖ := by
  have hd (t : ℝ) (_ : t ∈ Set.univ) : DifferentiableAt ℝ (rotation H) t :=
    (rotation_deriv H t).differentiableAt
  have hb (t : ℝ) (_ : t ∈ Set.univ) : ‖deriv (rotation H) t‖ ≤ ‖H‖ := by
    rw [(rotation_deriv H t).deriv,CStarRing.norm_mem_unitary_mul _ (rotation_unitary H hH t),
      norm_smul,Complex.norm_I,one_mul]
  simpa only [Real.norm_eq_abs,mul_comm] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le hd hb
      (Set.mem_univ y) (Set.mem_univ x)

theorem evolution_unitary {H : A} (hH : IsSelfAdjoint H) (D x : ℝ) :
    evolution H D x ∈ unitary A := rotation_unitary H hH _

theorem evolution_lipschitz {H : A} (hH : IsSelfAdjoint H) {D : ℝ} (hD : 0 < D) (x y : ℝ) :
    ‖evolution H D x - evolution H D y‖ ≤ |x-y| * ‖H‖ / D := by
  apply (rotation_lipschitz hH (-x/D) (-y/D)).trans_eq
  rw [← sub_div,abs_div,abs_of_pos hD,show -x - -y = -(x-y) by ring,abs_neg,div_mul_eq_mul_div]

def time (p : ℕ) (x : ℝ) : ℝ := val (quant p x)

theorem time_error (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |time p x - x| ≤ ((2:ℝ)^p)⁻¹ :=
  val_quant p (hx.trans (one_le_pow₀ (by norm_num)))

theorem time_bound (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |time p x| ≤ 1 := by
  have h₁ : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  have hp : 0 < (2:ℝ)^p := by positivity
  have hlo : -((2:ℤ)^p) ≤ ⌊x*2^p⌋ := by
    rw [Int.le_floor]
    push_cast
    nlinarith [(abs_le.mp hx).1]
  have hhi := (Int.floor_le (x*2^p)).trans
    (mul_le_of_le_one_left hp.le (abs_le.mp hx).2)
  have hb : |(⌊x*2^p⌋:ℝ)/2^p| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,abs_le]
    exact ⟨by exact_mod_cast hlo,hhi⟩
  rw [time,quant,val_int (hb.trans (by linarith))]
  exact hb

theorem digital_error {H : A} (hH : IsSelfAdjoint H) {D : ℝ} (hD : 0 < D)
    (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ‖evolution H D (time p x) - evolution H D x‖ ≤ ((2:ℝ)^p)⁻¹ * ‖H‖ / D :=
  (evolution_lipschitz hH hD _ _).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (time_error p hx)
      (norm_nonneg H)) hD.le)

def bits (B : ℝ) (L : ℕ) : ℕ := 2 * ⌈B⌉₊ * L

theorem precision (B : ℝ) (L : ℕ) :
    ((2:ℝ)^(bits B L))⁻¹ ≤ Real.exp (-B*L) := by
  rw [neg_mul,Real.exp_neg,bits,mul_assoc]
  apply inv_anti₀ (Real.exp_pos _)
  let m := ⌈B⌉₊ * L
  have hm : B * L ≤ (m:ℝ) := by
    unfold m
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil B) (by positivity)
  refine (Real.exp_le_exp.mpr hm).trans ?_
  rw [pow_mul,show Real.exp m = Real.exp 1 ^ m by rw [← Real.exp_nat_mul,mul_one]]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _

theorem exp_precision {H : A} (hH : IsSelfAdjoint H) {D : ℝ} (hD : 1 ≤ D)
    (B C : ℝ) (L : ℕ) (hN : ‖H‖ ≤ Real.exp (C*L)) {x : ℝ} (hx : |x| ≤ 1) :
    ‖evolution H D (time (bits (B+C) L) x) - evolution H D x‖ ≤ Real.exp (-B*L) := by
  refine (digital_error hH (by linarith : 0 < D) _ hx).trans ?_
  refine (div_le_self (by positivity) hD).trans ?_
  refine (mul_le_mul (precision (B+C) L) hN (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end FourierSchur.QueryPrecision

end
end

-- SK Evaluate Word
section

/-! # A.6. Fixed-width implementation of the Gaussian integer evaluator

Products and sums use the ring of residues modulo 2^w. The only signed
read is the last shift, where the numerator including the rounding bias
is proved to fit in the word.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluateWord
open Model Model.Generation SKEvaluateCore SKEvaluate

variable {n m w : ℕ}

abbrev Coeff (w : ℕ) := BitVec w × BitVec w
abbrev Mat (n w : ℕ) := Bits n → Bits n → Coeff w

def bits (w : ℕ) (A : Numerators n) : Mat n w := fun i j => ((A i j).1,(A i j).2)

def signed (A : Mat n w) : Numerators n := fun i j => ((A i j).1.toInt,(A i j).2.toInt)

def step (x : Mat n w × Mat n w) : Mat n w := fun i j =>
  (∑ k, ((x.1 i k).1 * (x.2 k j).1 - (x.1 i k).2 * (x.2 k j).2),
   ∑ k, ((x.1 i k).1 * (x.2 k j).2 + (x.1 i k).2 * (x.2 k j).1))

theorem step_bits (A B : Numerators n) (w : ℕ) :
    step (bits w A,bits w B) = bits w (multiply A B) := by
  funext i j
  simp only [step,bits,multiply,Prod.fst_sum,Prod.snd_sum,mul,
    Int.cast_sum,Int.cast_add,Int.cast_sub,Int.cast_mul]

def product (n w q : ℕ) : ∀ m, (Fin m → Mat n w) → Mat n w
  | 0, _ => bits w (fun i j => if i = j then (2^q,0) else 0)
  | m+1, x => step (product n w q m (fun i => x i.succ),x 0)

def input (num : Source n) (C : Circuit n) (w q : ℕ) : Fin C.length → Mat n w :=
  fun i => bits w (place (C.get i).wires (num (C.get i) q))

theorem product_eq (num : Source n) (C : Circuit n) (w q : ℕ) :
    product n w q C.length (input num C w q) = bits w (raw num q C) := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    change step (product n w q C.length (input num C w q),
      bits w (place g.wires (num g q))) = _
    rw [ih,step_bits,raw,cache_eq]

def size (p m : ℕ) := precision p m * (m+1) + 4

def bias (p m : ℕ) := (precision p m + 6)*m + 1

def roundedWord (s : ℕ) (x : BitVec w) : BitVec w :=
  (x + BitVec.ofInt w (2^s)).sshiftRight (s+1)

def finish (s : ℕ) (A : Mat n w) : Mat n w := fun i j =>
  (roundedWord s (A i j).1, roundedWord s (A i j).2)

def machine (n p m : ℕ) (X : Fin m → Mat n (size p m)) : Mat n (size p m) :=
  finish (bias p m) (product n (size p m) (precision p m) m X)

theorem bias_le (p m : ℕ) : bias p m ≤ precision p m * (m+1) := by
  rw [scale,shift,bias]
  omega

theorem signed_round (p m : ℕ) (x : ℤ)
    (hx : |(x:ℝ)| ≤ 2*(2:ℝ)^(precision p m*(m+1))) :
    (roundedWord (bias p m) (BitVec.ofInt (size p m) x)).toInt = nearest (bias p m) x := by
  rw [roundedWord, BitVec.toInt_sshiftRight, ← BitVec.ofInt_add,
    ElementaryBits.exact_real (by unfold size; omega), nearest]
  rw [Int.cast_add,Int.cast_pow,Int.cast_ofNat]
  have hb : (2:ℝ)^(bias p m) ≤ 2^(precision p m*(m+1)) :=
    pow_le_pow_right₀ (by norm_num) (bias_le p m)
  rw [show size p m - 1 = precision p m*(m+1)+3 by unfold size; omega, pow_add]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_of_pos (by positivity : 0 < (2:ℝ)^(bias p m))]
  linarith [show 0 < (2:ℝ)^(precision p m*(m+1)) by positivity]

theorem numerator_le (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (precision p C.length)) (precision p C.length))
    (i j : Bits n) :
    ‖value (raw num (precision p C.length) C i j)‖ ≤
      2*(2:ℝ)^(precision p C.length*(C.length+1)) := by
  let q := precision p C.length
  have hh := raw_error hn num C q h i j
  have hb : (2:ℝ)^((q+6)*C.length) ≤ 2^(q*(C.length+1)) :=
    pow_le_pow_right₀ (by norm_num) (le_trans (Nat.le_succ _) (bias_le p C.length))
  rw [two_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (hh.trans hb) ?_)
  rw [norm_mul, SKEvaluateCore.norm_pow]
  exact mul_le_of_le_one_left (by positivity) (entry_le _ _ _)

theorem machine_eq (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (precision p C.length)) (precision p C.length)) :
    signed (machine n p C.length (input num C (size p C.length) (precision p C.length))) =
      eval num C p := by
  rw [machine, product_eq]
  funext i j
  have hb := numerator_le hn num C p h i j
  simp only [eval, cache_eq, signed, finish, rounded, bits]
  exact Prod.ext (signed_round p C.length _ ((Complex.abs_re_le_norm _).trans hb))
    (signed_round p C.length _ ((Complex.abs_im_le_norm _).trans hb))

theorem machine_accurate (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (precision p C.length)) (precision p C.length)) :
    Accurate (run C)
      (signed (machine n p C.length (input num C (size p C.length) (precision p C.length)))) p := by
  rw [machine_eq hn num C p h]
  exact accurate hn num C p h

end FourierSchur.SKEvaluateWord

end
end

-- TM Eval Size
section

/-! # A.6. Integer sizes throughout a circuit evaluation

A suffix need not have the length used to choose the working precision.
We give one bound valid for every suffix and every working precision.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMEval
open Model Model.Generation SKEvaluateCore

variable {n : ℕ}

def width (q m : ℕ) := (q+6)*(m+1)+2

theorem raw_bound (hn : n ≤ 3) (num : Source n) (C : Circuit n) (q m : ℕ)
    (hm : C.length ≤ m) (h : ∀ g ∈ C, Accurate g.U (num g q) q) (i j : Bits n) :
    ‖value (raw num q C i j)‖ < (2:ℝ)^width q m := by
  let t := (q+6)*(m+1)
  have ht : ‖value (raw num q C i j) - entry n (run C) i j * (2:ℂ)^(q*(C.length+1))‖ ≤
      (2:ℝ)^t :=
    (raw_error hn num C q h i j).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
  have hu : ‖entry n (run C) i j * (2:ℂ)^(q*(C.length+1))‖ ≤ (2:ℝ)^t := by
    rw [norm_mul,SKEvaluateCore.norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (entry_le _ _ _)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) (by omega)))
  refine (norm_le_norm_sub_add _ _).trans_lt ((add_le_add ht hu).trans_lt ?_)
  change (2:ℝ)^t + 2^t < 2^(t+2)
  rw [pow_add]
  linarith [show (0:ℝ) < 2^t by positivity]

theorem raw_size (hn : n ≤ 3) (num : Source n) (C : Circuit n) (q m : ℕ)
    (hm : C.length ≤ m) (h : ∀ g ∈ C, Accurate g.U (num g q) q) (i j : Bits n) :
    (raw num q C i j).1.natAbs < 2^width q m ∧
    (raw num q C i j).2.natAbs < 2^width q m := by
  have hp := raw_bound hn num C q m hm h i j
  have hr := (Complex.abs_re_le_norm _).trans_lt hp
  have hi := (Complex.abs_im_le_norm _).trans_lt hp
  rw [value_re] at hr
  rw [value_im] at hi
  constructor <;> rw [← Nat.cast_lt (α := ℝ), Nat.cast_natAbs, Int.cast_abs,
    Nat.cast_pow, Nat.cast_ofNat]
  · exact hr
  · exact hi

end FourierSchur.TMEval

end
end

-- Refine Denominator Mass
section

/-! # Algorithm 4.2. Noncollision mass for the consecutive reference state -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefineDenominator
open Finset Tableaux RefineCode
open RefineKeys (good)
variable {n d h : ℕ}

theorem preserves (l : Label n d) (K : Keys n h) (i : Fin n) :
    letters l.2 (order (consecutive l) K i) = letters l.2 i := by
  have hm : Monotone (letters l.2 ∘ order (consecutive l) K) := by
    intro i j hij
    exact (Prod.Lex.toLex_le_toLex'.mp ((priority_mono (consecutive l) K).monotone hij)).1
  have ht : Monotone (letters l.2 ∘ Equiv.refl (Fin n)) := Tuple.monotone_sort _
  exact congrFun (Tuple.unique_monotone hm ht) i

theorem sorted_good (l : Label n d) (K : Keys n h) (hk : Function.Injective K) :
    good l (K ∘ order (consecutive l) K) := by
  intro i j hij e
  have he : (consecutive l).letter (order (consecutive l) K i) =
      (consecutive l).letter (order (consecutive l) K j) :=
    (preserves l K i).trans (e.trans (preserves l K j).symm)
  have hne := hk.ne ((order (consecutive l) K).injective.ne hij.ne)
  have ho := priority_mono (consecutive l) K hij
  simp only [Function.comp_apply,priority,Prod.Lex.toLex_lt_toLex] at ho
  exact (ho.resolve_left he.not_lt).2.resolve_right (fun h => hne h.1)

theorem key_count (l : Label n d) (h : ℕ) :
    (univ.filter (fun K : Keys n h => Function.Injective K)).card ≤
      Fintype.card (group l) * (univ.filter (good l : Keys n h → Prop)).card := by
  let f : {K : Keys n h // Function.Injective K} → group l × {K : Keys n h // good l K} :=
    fun K => (⟨order (consecutive l) K.val,preserves l K.val⟩,
      ⟨K.val ∘ order (consecutive l) K.val,sorted_good l K.val K.property⟩)
  let g : group l × {K : Keys n h // good l K} → Keys n h :=
    fun p => p.2.val ∘ p.1.val.symm
  have hg (K : {K : Keys n h // Function.Injective K}) : g (f K) = K.val := by
    funext i
    simp [f,g]
  have hi : Function.Injective f := by
    intro K J he
    exact Subtype.ext ((hg K).symm.trans ((congrArg g he).trans (hg J)))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_subtype,Fintype.card_subtype (good l : Keys n h → Prop)] at hc
  exact hc

theorem key_mass (l : Label n d) (h : ℕ) :
    (∑ K : Keys n h with Function.Injective K, Refinement.uniform K) ≤
      ∑ K : Keys n h with good l K, StripLaw.denominator l.2 * Refinement.uniform K := by
  rw [← card]
  unfold Refinement.uniform
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,mul_comm _ (Fintype.card (group l):ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast key_count l h

theorem mass (l : Label n d) (h : ℕ) :
    1 - (n:ℝ)^2/(2*(2:ℝ)^h) ≤
      ∑ K : Keys n h with good l K, StripLaw.denominator l.2 * Refinement.uniform K := by
  let _ : Nonempty (Fin (2^h)) := ⟨⟨0,by positivity⟩⟩
  have hp (K : Keys n h) : 0 ≤ Refinement.uniform K := by unfold Refinement.uniform; positivity
  have hc := Refinement.collision_mass (fun K : Keys n h => K) Refinement.uniform hp _
    (by positivity : 0 ≤ (1:ℝ) / Fintype.card (Fin (2^h)))
    (fun i j h => (Refinement.uniform_collision (K := Fin (2^_)) h.ne).le)
  rw [← sum_filter,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hc
  have he := sum_filter_add_sum_filter_not (s:=univ)
    (fun K : Keys n h => Function.Injective K) Refinement.uniform
  rw [Refinement.uniform_mass] at he
  refine le_trans ?_ (key_mass l h)
  rw [show (n:ℝ)^2/(2*(2:ℝ)^h) = (n:ℝ)^2*(1/(2:ℝ)^h)/2 by ring]
  linarith

end FourierSchur.RefineDenominator

end
end

-- Refine Keys Step
section

/-! # Algorithm 4.2. Extending all prefixes by a binary layer

A strict comparison is permanent after its first different bit. Prefixes
that remain tied have pair factor one, including at the last layer. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineKeys
open RefineCode Model Finset
variable {n d h : ℕ}

theorem pos_sub_ne (A : Sites n d) {i j : Fin n} (hne : i ≠ j)
    (he : A.letter i = A.letter j) : (A.pos j:ℝ) - A.pos i ≠ 0 := by
  apply sub_ne_zero.mpr
  have h : A.pos j ≠ A.pos i := by
    rcases lt_trichotomy (A.col i) (A.col j) with e|e|e
    · exact (A.strict i j he e).ne'
    · exact (hne (A.unique i j he e)).elim
    · exact (A.strict j i he.symm e).ne
  exact_mod_cast h

theorem append_strict (K : Keys n h) (z : Bits n) {i j : Fin n} (h : K i < K j) :
    append K z i < append K z j := by
  rw [Fin.lt_def,append_val,append_val]
  cases z i <;> cases z j <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem split_pair (A : Sites n d) (K : Keys n h) (z : Bits n) {i j : Fin n}
    (he : A.letter i = A.letter j) (hk : K i = K j) (hi : z i = false) (hj : z j = true) :
    pair A (append K z) i j = factor A K z i j := by
  have ha : append K z i < append K z j := by
    rw [Fin.lt_def,append_val,append_val,hk,hi,hj]
    simp
  have hd := pos_sub_ne A (i:=i) (j:=j) (fun e => by simp [e,hj] at hi) he
  rw [pair,if_pos he,if_pos ha,factor,if_pos (And.intro he hk),hi,hj]
  simp only [Bool.false_eq_true,if_false,if_true,add_zero]
  field_simp
  ring

theorem tied_pair (A : Sites n d) (K : Keys n h) (z : Bits n) {i j : Fin n}
    (hne : i ≠ j) (he : A.letter i = A.letter j) (hk : K i = K j) (hz : z i = z j) :
    pair A (append K z) i j = factor A K z i j := by
  have ha : append K z i = append K z j := by
    apply Fin.ext
    rw [append_val,append_val,hk,hz]
  rw [pair,if_pos he,factor,if_pos (And.intro he hk),ha,hz]
  simp only [lt_self_iff_false,if_false,add_sub_add_right_eq_sub,div_self (pos_sub_ne A hne he)]

theorem pair_append (A : Sites n d) (K : Keys n h) (z : Bits n) {i j : Fin n}
    (hne : i ≠ j) :
    pair A (append K z) i j = pair A K i j * factor A K z i j := by
  by_cases he : A.letter i = A.letter j
  · rcases lt_trichotomy (K i) (K j) with hk|hk|hk
    · have ha := append_strict K z hk
      simp [pair,factor,he,hk,hk.ne,ha]
    · have hu : pair A K i j = 1 := by simp [pair,he,hk]
      rw [hu,one_mul]
      by_cases hz : z i = z j
      · exact tied_pair A K z hne he hk hz
      cases hi : z i <;> cases hj : z j
      · exact (hz (hi.trans hj.symm)).elim
      · exact split_pair A K z he hk hi hj
      · rw [pair_swap,RefineLists.factor_symm]
        exact split_pair A K z he.symm hk.symm hj hi
      · exact (hz (hi.trans hj.symm)).elim
    · have ha := append_strict K z hk
      simp [pair,factor,he,hk,hk.not_gt,hk.ne',ha,ha.not_gt]
  · simp [pair,factor,he]

theorem uniform_append (K : Keys n h) (z : Bits n) :
    Refinement.uniform (append K z) = Refinement.uniform K * ((2:ℝ)^n)⁻¹ := by
  simp only [Refinement.uniform,Fintype.card_fin,pow_succ 2 h,Nat.cast_mul,Nat.cast_ofNat,
    mul_pow,one_div,mul_inv]

theorem weight_append (A : Sites n d) (K : Keys n h) (z : Bits n) :
    weight A (append K z) = weight A K * layer A K z := by
  rw [weight,weight,layer,uniform_append,mul_mul_mul_comm (Refinement.uniform K)
    (∏ i, ∏ j ∈ Ioi i, pair A K i j)]
  congr 1
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun _ hj => pair_append _ _ _ (mem_Ioi.mp hj).ne

theorem weight_zero (A : Sites n d) (K : Keys n 0) : weight A K = 1 := by
  have e (i j : Fin n) : K i = K j := @Subsingleton.elim (Fin 1) inferInstance (K i) (K j)
  have h (i j : Fin n) : pair A K i j = 1 := by simp [pair,e i j]
  simp [weight,h,Refinement.uniform]

theorem weight_sum (A : Sites n d) (h : ℕ) : ∑ K : Keys n h, weight A K = 1 := by
  induction h with
  | zero => simp [weight_zero,Keys]
  | succ h ih =>
    rw [← Equiv.sum_comp (extend n h),Fintype.sum_prod_type]
    change (∑ K : Keys n h, ∑ z : Bits n, weight A (append K z)) = _
    simp_rw [weight_append,← Finset.mul_sum,RefineLists.layer_sum,mul_one]
    exact ih

theorem weight_nonneg (A : Sites n d) (K : Keys n h) : 0 ≤ weight A K := by
  induction h with
  | zero => rw [weight_zero]; exact zero_le_one
  | succ h ih =>
    obtain ⟨⟨U,z⟩,rfl⟩ := (extend n h).surjective K
    change 0 ≤ weight A (append U z)
    rw [weight_append]
    exact mul_nonneg (ih U) (RefineLists.layer_nonneg A U z)

end FourierSchur.RefineKeys

end
end

-- Refine Sorted Count
section

/-! # Algorithm 4.2. Joint child counts in a binary split

For any statistic depending only on the number of ones in every
occupied prefix group, a binary layer has the same expectation as
independent unbiased bits. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RefineSorted
open Model Finset COneLaw
variable {n : ℕ}

def count (z : Bits n) : Fin (n+1) :=
  ⟨Refinement.ones z, by
    have he : Refinement.ones z ≤ ∑ _ : Fin n, 1 := by
      refine sum_le_sum fun i _ => ?_
      split <;> omega
    simpa using Nat.lt_succ_of_le he⟩

def profile (L : Lists n n) (z : Bits n) : ∀ b, Fin (L.len b+1) :=
  fun b => count (L.read z b)

def shifted (L : Lists n n) (t : ℝ) (z : Bits n) : ℝ :=
  ∏ b, Refinement.prob (L.nodes b) t (L.read z b)

theorem joint_binomial (L : Lists n n) (t : ℝ) (q : ∀ b, Fin (L.len b+1)) :
    (∑ z : Bits n with profile L z = q, shifted L t z) =
      ∏ b, (((L.len b).choose (q b).val:ℕ):ℝ) / 2^(L.len b) := by
  let f := fun b (z : Bits (L.len b)) =>
    if count z = q b then Refinement.prob (L.nodes b) t z else 0
  have he (b : Fin L.count) : (∑ z, f b z) =
      (((L.len b).choose (q b).val:ℕ):ℝ) / 2^(L.len b) := by
    have hc (z : Bits (L.len b)) : count z = q b ↔ Refinement.ones z = (q b).val :=
      Fin.ext_iff
    simp only [f,hc,← sum_filter]
    exact Refinement.binomial_count _ (L.separated b).strictMono.injective t _
  simp_rw [← he]
  rw [Fintype.prod_sum,← Equiv.sum_comp L.read, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : profile L z = q
  · rw [if_pos h]
    refine prod_congr rfl fun b _ => ?_
    have hb : count (L.read z b) = q b := congrFun h b
    exact (if_pos hb).symm
  · rw [if_neg h]
    obtain ⟨b,hb⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ b) (if_neg hb)).symm

theorem fair (L : Lists n n) (z : Bits n) : shifted L 0 z = ((2:ℝ)^n)⁻¹ := by
  have h (b : Fin L.count) : Refinement.prob (L.nodes b) 0 (L.read z b) =
      ((2:ℝ)^(L.len b))⁻¹ := by
    have e : Refinement.moved (L.nodes b) 0 (L.read z b) = L.nodes b := by
      funext i
      simp [Refinement.moved]
    have hd := (Refinement.det_pos (L.separated b)).ne'
    rw [Refinement.prob,e,div_mul_eq_div_div_swap,div_self hd,one_div]
  unfold shifted
  simp_rw [h]
  rw [prod_inv_distrib,prod_pow_eq_pow_sum,L.total]

theorem same_profiles (L : Lists n n) (F : Bits n → ℝ)
    (hF : ∀ z y, profile L z = profile L y → F z = F y) :
    (∑ z, P L z * F z) = ∑ z, ((2:ℝ)^n)⁻¹ * F z := by
  rw [← sum_fiberwise univ (profile L) (fun z => P L z * F z),
    ← sum_fiberwise univ (profile L) (fun z => ((2:ℝ)^n)⁻¹ * F z)]
  refine sum_congr rfl fun q _ => ?_
  let S := univ.filter (fun z => profile L z = q)
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hmass : (∑ z ∈ S, P L z) = ∑ z ∈ S, ((2:ℝ)^n)⁻¹ := by
      have e := (joint_binomial L 1 q).trans (joint_binomial L 0 q).symm
      simp_rw [fair] at e
      exact e
    have hf (z : Bits n) (hz : z ∈ S) : F z = F x :=
      hF z x ((mem_filter.mp hz).2.trans (mem_filter.mp hx).2.symm)
    refine (sum_congr rfl (fun z hz => congrArg (P L z * ·) (hf z hz))).trans ?_
    rw [← sum_mul, hmass, sum_mul]
    exact sum_congr rfl fun z hz => congrArg (((2:ℝ)^n)⁻¹ * ·) (hf z hz).symm
  · have hz := not_nonempty_iff_eq_empty.mp h
    change (∑ z ∈ S, P L z * F z) = ∑ z ∈ S, ((2:ℝ)^n)⁻¹ * F z
    rw [hz,sum_empty,sum_empty]

end FourierSchur.RefineSorted

end
end

-- Refine Match
section

/-! # Algorithm 4.2. Exact amplitudes on the collision-free records -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys

variable {n d h : ℕ}

def sorted (l : Label n d) (K : Keys n h) : Data n d × Keys n h × Tab n :=
  (data l,K ∘ order (sites l) K,Prod.fst ∘ data l ∘ order (sites l) K)

theorem sorted_injective (l : Label n d) (h : ℕ) :
    Function.Injective (sorted l (h := h)) := by
  intro K J e
  obtain ⟨eK,et⟩ := Prod.mk.inj (Prod.mk.inj e).2
  have ho : order (sites l) K = order (sites l) J := by
    apply Equiv.ext
    intro i
    apply (SchurCode.rowMajor l.1).injective
    exact Subtype.ext (congrFun et i)
  rw [ho] at eK
  funext i
  obtain ⟨j,rfl⟩ := (order (sites l) J).surjective i
  exact congrFun eK j

theorem unsort_keys (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : good l K) : unsort l T K ∘ order (sites l) (unsort l T K) = K := by
  rw [sorted_order l T ht K hk]
  exact funext (route_key l T K)

theorem unsort_tab (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : good l K) : Prod.fst ∘ data l ∘ order (sites l) (unsort l T K) = tab T := by
  rw [sorted_order l T ht K hk,route_tab]

theorem sorted_unsort (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : good l K) : sorted l (unsort l T K) = (data l,K,tab T) := by
  rw [sorted,unsort_keys l T ht K hk,unsort_tab l T ht K hk]

theorem consecutive_order (l : Label n d) (K : Keys n h) (hk : good l K) :
    order (consecutive l) K = Equiv.refl _ := by
  have hm : Monotone (letters l.2) := Tuple.monotone_sort _
  exact order_of_sorted _ _ _ hm hk

theorem unsort_weight (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : good l K) :
    weight (sites l) (unsort l T K) = (Canonical.vectors l.1 l.2).coeff T ^ 2 *
      (StripLaw.denominator l.2 * Refinement.uniform K) := by
  rw [sorted_weight _ _ _ (sorted_route l T ht K hk),route_mass l T ht,mass_coefficient l T ht]
  change Refinement.uniform K * _ = _
  ring

theorem consecutive_weight (l : Label n d) (K : Keys n h) (hk : good l K) :
    weight (consecutive l) K = StripLaw.denominator l.2 * Refinement.uniform K := by
  rw [sorted_weight (consecutive l) K (Equiv.refl _) hk]
  simp only [consecutive,Equiv.refl_apply,Int.cast_natCast]
  rw [RefineDenominator.prod,mul_comm]

theorem unsort_amplitude (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T)
    (K : Keys n h) (hk : good l K) :
    Real.sqrt (weight (sites l) (unsort l T K)) =
      (Canonical.vectors l.1 l.2).coeff T * Real.sqrt (weight (consecutive l) K) := by
  rw [unsort_weight l T ht K hk,consecutive_weight l K hk,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ((Canonical.vectors l.1 l.2).positive T ht).le]

end FourierSchur.RefineMatch

end
end

-- Fisher Parallel
section

/-!
# Lemma 4.3. Parallel placement on a coded array

All wires are actual positions in Model.Circuit. The product formula
is for transition amplitudes, including their phases.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.BitCircuit
open FourierSchur.PhysicalRouting FourierSchur.Control
namespace FourierSchur.FisherParallel
open scoped Classical

structure Raw (n : ℕ) where
  val : Bits n

instance (n : ℕ) : Encoding (Raw n) where
  width := n
  code x := x.val
  inj := by rintro ⟨x⟩ ⟨y⟩ h; exact congrArg Raw.mk h

variable {I : Type} [Fintype I] {n a u b : ℕ}

abbrev total (I : Type) [Fintype I] (n a u : ℕ) := a+width (I → Raw n)+u

def line (a u : ℕ) (i : I) (j : Fin n) : Fin (total I n a u) :=
  left _ u (right a (width (I → Raw n)) (loc I n (i,j)))

def padded (a u : ℕ) (x : I → Raw n) : Bits (total I n a u) :=
  join (join (zeros a) (code x)) (zeros u)

theorem line_inj (a u : ℕ) (i : I) : Function.Injective (line (n := n) a u i) := by
  intro j k e
  exact congrArg Prod.snd ((loc I n).injective
    ((right_inj _ _) ((left_inj _ _) e)))

theorem read_line (a u : ℕ) (x : I → Raw n) (i : I) (j : Fin n) :
    padded a u x (line a u i j) = (x i).val j := by
  rw [padded,line,join_left,join_right]
  exact code_loc x i j

theorem padded_inj (a u : ℕ) : Function.Injective (padded (I := I) (n := n) a u) := by
  intro x y h
  funext i
  apply Encoding.inj
  funext j
  exact (read_line a u x i j).symm.trans
    ((congrFun h (line a u i j)).trans (read_line a u y i j))

theorem overwrite_outside {N : ℕ} (e : Layout N n b) (x : Bits N) (z : Bits n) (k : Fin N)
    (h : ∀ j, e (.inl j) ≠ k) : overwrite e x z k = x k := by
  obtain ⟨r,rfl⟩ := e.surjective k
  cases r with
  | inl j => exact (h j rfl).elim
  | inr j => exact overwrite_inactive _ _ _ _

theorem overwrite_line (x : I → Raw n) (i : I) (z : Bits n)
    (e : Layout (total I n a u) n b) (he : ∀ j, e (.inl j) = line a u i j) :
    overwrite e (padded a u x) z = padded a u (Function.update x i ⟨z⟩) := by
  apply bits_ext
  · intro k
    obtain ⟨r,rfl⟩ := (finSumFinEquiv : Fin a ⊕ Fin (width (I → Raw n)) ≃ Fin _).surjective k
    cases r with
    | inl k =>
      rw [overwrite_outside, padded,padded,join_left,join_left]
      · exact (join_left _ _ _).trans (join_left _ _ _).symm
      · intro j
        rw [he]
        exact (left_inj _ _).ne ((separate _ _ _ _).symm)
    | inr k =>
      obtain ⟨⟨l,j⟩,rfl⟩ := (loc I n).surjective k
      change overwrite e _ _ (line a u l j) = padded a u _ (line a u l j)
      rw [read_line]
      by_cases hl : l = i
      · subst l
        rw [← he,overwrite_active,Function.update_self]
      · rw [overwrite_outside,read_line,Function.update_of_ne hl]
        intro k
        rw [he]
        exact (left_inj _ _).ne ((right_inj _ _).ne ((loc I n).injective.ne
          (fun h => hl (congrArg Prod.fst h.symm))))
  · intro k
    rw [overwrite_outside,padded,padded,join_right,join_right]
    intro j
    rw [he]
    exact separate _ _ _ _

def factor (c : Circuit n) (s : Finset I) (x y : I → Raw n) (i : I) : ℂ :=
  if i ∈ s then run c (ket (x i).val) (y i).val else if x i = y i then 1 else 0

theorem empty (a u : ℕ) (c : Circuit n) (x y : I → Raw n) :
    ket (padded a u x) (padded a u y) = ∏ i, factor c ∅ x y i := by
  by_cases h : x = y
  · subst y
    simp [ket,factor]
  · have hn := (padded_inj (n := n) a u).ne h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor,hi])]
    simp [ket,hn.symm]

theorem parallel_partial (a u : ℕ) (c : Circuit n) (s : Finset I) :
    ∃ C : Circuit (total I n a u), C.length = s.card*c.length ∧
      ∀ x y : I → Raw n, run C (ket (padded a u x)) (padded a u y) =
        ∏ i, factor c s x y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,empty a u c⟩
  | @insert i s hi ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨b,e,he⟩ := layout_exists (⟨line a u i,line_inj a u i⟩ : Fin n ↪ Fin (total I n a u))
    change ∀ j, e (.inl j) = line a u i j at he
    refine ⟨C ++ place e c,?_,?_⟩
    · rw [List.length_append,hC,place_length,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    intro x y
    let v := ∏ j ∈ Finset.univ.erase i, factor c s x y j
    have hr : split e (run C (ket (padded a u x))) (splitBits e (padded a u y)).1 =
        v • ket (x i).val := by
      apply PiLp.ext
      intro r
      rw [split_apply]
      change run C _ (overwrite e (padded a u y) r) = _
      rw [overwrite_line y i r e he,h,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have e' : (∏ j ∈ Finset.univ.erase i, factor c s x (Function.update y i ⟨r⟩) j) = v := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [factor,Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [e',PiLp.smul_apply,smul_eq_mul,mul_comm]
      have hv : x i = (⟨r⟩ : Raw n) ↔ (x i).val = r := by
        exact ⟨fun h => congrArg Raw.val h,fun h => Encoding.inj h⟩
      simp [factor,hi,ket,hv,eq_comm]
    have hb : (splitBits e (padded a u y)).2 = (y i).val := by
      funext j
      rw [splitBits_active,he,read_line]
    rw [run_append,run_place,extend_apply,hr,hb,map_smul,PiLp.smul_apply,smul_eq_mul,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_comm]
    have e' : (∏ j ∈ Finset.univ.erase i, factor c (insert i s) x y j) = v := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [factor,(Finset.mem_erase.mp hj).1]
    rw [e']
    simp [factor]

theorem parallel (I : Type) [Fintype I] (a u : ℕ) (c : Circuit n) :
    ∃ C : Circuit (total I n a u), C.length = Fintype.card I*c.length ∧
      ∀ x y : I → Raw n, run C (ket (padded a u x)) (padded a u y) =
        ∏ i, run c (ket (x i).val) (y i).val := by
  simpa only [Finset.card_univ,factor,Finset.mem_univ,if_true] using
    parallel_partial a u c (Finset.univ : Finset I)

end FourierSchur.FisherParallel

end
end

-- Label Conversion Packing
section

/-!
# Lemma 4.5. Binary packing of the Schur-label registers

The input is exactly the bit string in `SchurCode.output`. We keep the
standard tableau block unchanged and address cells in row-major order.
Static repacking costs no fan-in-two gates.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit Tableaux

variable {n d m b : ℕ} {A : Type} [Encoding A]

structure Packed (n : ℕ) (A : Type) where
  data : Fin n → A

instance : Encoding (Packed n A) where
  width := n * width A
  code x := SchurCode.pack (fun i => code (x.data i))
  inj := by
    rintro ⟨x⟩ ⟨y⟩ h
    have h' := SchurCode.pack_injective h
    congr 1
    exact funext fun i => Encoding.inj (congrFun h' i)

@[simp]
theorem packed_width : width (Packed n A) = n * width A := rfl

theorem pack_cost_zero (n : ℕ) (A : Type) [Encoding A] :
    HasCost (fun x : Fin n → A => Packed.mk x) 0 := by
  apply HasCost.rewire (fun i => loc (Fin n) (width A) (finProdFinEquiv.symm i))
  intro x
  funext i
  exact code_loc x _ _

theorem unpack_cost_zero (n : ℕ) (A : Type) [Encoding A] :
    HasCost (fun x : Packed n A => x.data) 0 := by
  apply HasCost.rewire (fun i => finProdFinEquiv ((loc (Fin n) (width A)).symm i))
  intro x
  funext i
  obtain ⟨⟨r,k⟩,rfl⟩ := (loc (Fin n) (width A)).surjective i
  rw [Function.comp_apply, Equiv.symm_apply_apply, code_loc]
  exact SchurCode.pack_bit _ _ _

theorem code_pair {B : Type} [Encoding B] (a : A) (b : B) :
    code (a,b) = SchurCode.join (code a) (code b) := by
  funext i
  change Fin.append (code a) (code b) i = _
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left, SchurCode.join_left]
  | right i => rw [Fin.append_right, SchurCode.join_right]

theorem code_fin (i : Fin n) : code i = SchurCode.binary i := by
  funext j
  change (toBits i).getLsbD j.val = i.val.testBit j.val
  rw [← BitVec.testBit_toNat,toBits_val]

theorem code_position (p : Fin n × Fin n) : code p = SchurCode.address p := by
  rcases p with ⟨r,c⟩
  rw [code_pair,code_fin,code_fin]
  rfl

abbrev Tableau (n d : ℕ) := Σ s : Shape n, SSYT s d

abbrev Record (n d : ℕ) := (Fin n × Fin n) × Fin d

def raw (t : Tableau n d) (i : Fin n) : Record n d :=
  let c := SchurCode.rowMajor t.1 i
  (c.val,t.2.val c)

def cellInput (t : Tableau n d) : Packed n (Record n d) := ⟨raw t⟩

def tableau (l : SchurLabel n d) : Tableau n d := ⟨l.1,l.2.1⟩

def standard (l : SchurLabel n d) : Packed n (Fin n × Fin n) :=
  ⟨SchurCode.position l⟩

def fullInput (l : SchurLabel n d) := (cellInput (tableau l),standard l)

theorem raw_code (l : SchurLabel n d) (i : Fin n) :
    code (raw (tableau l) i) = SchurCode.record l i := by
  rw [raw, code_pair, code_position, code_fin]
  rfl

/-- Agreement with every bit of the original physical Schur output. -/
theorem full_input_bits (l : SchurLabel n d) :
    code (fullInput l) = SchurCode.output l := by
  rw [fullInput, code_pair]
  change SchurCode.join (SchurCode.pack (fun i => code (raw (tableau l) i)))
    (SchurCode.pack (fun i => code (SchurCode.position l i))) = _
  simp only [raw_code,code_position]
  rfl

/-- The cells preceding a fixed cell in its own row are in bijection
with the columns strictly smaller than its column. -/
theorem row_earlier (s : Shape n) (i : Fin n) :
    (Finset.univ.filter (fun j => j < i ∧
      row (SchurCode.rowMajor s j) = row (SchurCode.rowMajor s i))).card =
      (col (SchurCode.rowMajor s i)).val := by
  let f := SchurCode.rowMajor s
  have ho : StrictMono (fun j => toLex (f j).val) := SchurCode.rowMajor_order s
  rw [← Fin.card_Iio]
  refine Finset.card_bij (fun j _ => col (f j)) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hij, hrow⟩ := (Finset.mem_filter.mp hj).2
    have h := (Prod.Lex.lt_iff.mp (ho hij))
    exact Finset.mem_Iio.mpr (h.elim (fun hlt => (hlt.ne hrow).elim) And.right)
  · intro j hj k hk he
    have hj' := (Finset.mem_filter.mp hj).2.2
    have hk' := (Finset.mem_filter.mp hk).2.2
    exact f.injective (Subtype.ext (Prod.ext (hj'.trans hk'.symm) he))
  · intro c hc
    have hlt : c < col (f i) := Finset.mem_Iio.mp hc
    have hm : (row (f i),c) ∈ s.val := s.property.2
      (show (row (f i),c) ≤ (f i).val from ⟨le_rfl,hlt.le⟩) (f i).property
    let a : Cell s := ⟨_,hm⟩
    obtain ⟨j,hj⟩ := f.surjective a
    have hr : row (f j) = row (f i) := by rw [hj]
    have he : col (f j) = c := by rw [hj]
    have hj' : j < i := ho.lt_iff_lt.mp (Prod.Lex.lt_iff.mpr
      (Or.inr ⟨hr,he.trans_lt hlt⟩))
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj',hr⟩,he⟩

end FourierSchur.LabelConversion

end
end

-- Prefix Circuit
section

/-! A.5. Prefix calculations by sharing the register for each intermediate
value. This is a gate-count construction and makes no depth claim. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting
namespace FourierSchur.PrefixCircuit

variable {A B C X : Type} [Encoding A] [Encoding B] [Encoding C]
  {n s t w : ℕ} {a : X → A}

/-- A bounded loop with a retained trace. Its next step may depend both on
the input and on the previous value. -/
theorem scan (f : X → ℕ → B) (h₀ : From a (fun x => f x 0) s)
    (h : ∀ i, i < n → From (fun x => (a x,f x i)) (fun x => f x (i+1)) t) :
    From a (fun x => take (n+1) (f x)) (s+n*t) := by
  induction n with
  | zero =>
    refine (h₀.trans (t := 0) ?_).weaken (by omega)
    apply From.wires
    intro i
    have hi : i.val = 0 := by omega
    simp only [take,hi]
    exact From.self _
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    let q := fun x => (take (n+1) (f x),a x)
    have hq := From.self q
    have next := (hq.snd.pair (hq.fst.get ⟨n,by omega⟩)).trans (h n (by omega))
    refine ((hh.pair (From.self a)).trans ((hq.fst.pair next).trans (t := 0) ?_)).weaken
      (by rw [Nat.succ_mul]; omega)
    apply From.wires
    intro i
    by_cases hi : i.val < n+1
    · exact (From.self _).fst.get (⟨i.val,hi⟩ : Fin (n+1))
    · simp only [take,show i.val = n+1 by omega]
      exact (From.self _).snd

/-- Produce an output by wiring up its bits, without requiring an inverse
decoder on invalid code words. -/
theorem assemble (f : A → B) (h : From (fun a : A => a) (fun a => code (f a)) s) :
    HasCost f s := by
  obtain ⟨g,⟨t,ht,p,hp⟩,e⟩ := h
  let addr : NandCompiler.Wires (width B) (width (Fin (width B) → Bool)) :=
    fun i => loc (Fin (width B)) (width Bool) (i,⟨0,by exact Nat.zero_lt_one⟩)
  obtain ⟨r,hr⟩ := cascade p (FanInTwo.CircuitDAG.outputs addr)
  refine ⟨0+t,by omega,r,fun x => ?_⟩
  rw [hr,FanInTwo.CircuitDAG.eval,hp,e]
  funext i
  exact code_loc (code (f x)) i ⟨0,by exact Nat.zero_lt_one⟩

theorem gate {f g : X → Bool} (op : Bool → Bool → Bool)
    (hf : From a f s) (hg : From a g t) :
    From a (fun x => op (f x) (g x)) (s+t+1) :=
  (hf.pair hg).map (HasCost.binary op)

/-- A ripple-carry adder with four binary gates per carry and two per sum bit. -/
theorem ripple (w : ℕ) :
    HasCost (fun x : BitVec w × BitVec w => x.1 + x.2) (6*w+2) := by
  let input := fun x : BitVec w × BitVec w => x
  let c := fun x : BitVec w × BitVec w => fun i => BitVec.carry i x.1 x.2 false
  have h₀ : From input (fun x => c x 0) 2 :=
    ⟨_,HasCost.const _ false,fun x => by simp [c,BitVec.carry_zero]⟩
  have hc : From input (fun x => take (w+1) (c x)) (2+w*4) := by
    refine scan c h₀ ?_
    intro i hi
    have h := From.self (fun x => (input x,c x i))
    have l := h.fst.fst.bit (⟨i,hi⟩ : Fin w)
    have r := h.fst.snd.bit (⟨i,hi⟩ : Fin w)
    have g := gate (· || ·) (gate (· && ·) l r) (gate (· && ·) (gate (· ^^ ·) l r) h.snd)
    simp only [c,BitVec.carry_succ,BitArithmetic.majority]
    exact g
  apply assemble
  refine (((From.self input).pair hc).trans (t := w*2) ?_).weaken (by omega)
  apply From.tab
  intro i
  have h := From.self (fun x => (input x,take (w+1) (c x)))
  have hi : i.val < w := i.isLt
  have l := h.fst.fst.bit i
  have r := h.fst.snd.bit i
  change From _ (fun x : BitVec w × BitVec w => (x.1+x.2).getLsbD i.val) _
  simp only [BitVec.getLsbD_add hi]
  exact gate (· ^^ ·) l (gate (· ^^ ·) r (h.snd.get ⟨i.val,by omega⟩))

abbrev Entry (w : ℕ) := Bool × BitVec w

def segStep (z : Entry w × BitVec w) : BitVec w :=
  if z.1.1 then z.1.2 else z.2 + z.1.2

theorem segStep_cost (w : ℕ) : HasCost (fun z : Entry w × BitVec w => segStep z) (9*w+2) := by
  have x := HasCost.fst (Entry w) (BitVec w)
  have s := HasCost.snd (Entry w) (BitVec w)
  have y := (HasCost.snd _ _).comp x
  exact ((select _).comp (((HasCost.fst _ _).comp x).pair
    (y.pair ((ripple w).comp (s.pair y))))).mono (by rw [width_bitvec]; omega)

def accumulated (op : A × B → B) (init : B) (x : ℕ → A) : ℕ → B
  | 0 => init
  | i+1 => op (x i, accumulated op init x i)

theorem accumulate (n : ℕ) (op : A × B → B) (init : B) (h : HasCost op s) :
    From (take n) (fun x => take (n+1) (accumulated op init x)) (2+n*s) := by
  refine scan (accumulated op init) ⟨_,HasCost.const _ init,fun _ => rfl⟩ ?_
  intro i hi
  have h₁ := From.self (fun x => (take n x,accumulated op init x i))
  exact (((h₁.fst.get ⟨i,hi⟩).pair h₁.snd).map h).weaken (by omega)

theorem reversibleScan (n : ℕ) (op : A × B → B) (init : B) (h : HasCost op s) :
    Reversible (take n)
      (fun x => (take n x,take (n+1) (accumulated op init x)))
      (192*(2+n*s)+2*n*width A+(n+1)*width B) := by
  have h₁ := accumulate n op init h
  refine realize ((From.self (take n)).pair h₁) (From.self _).fst _ ?_
  simp only [width_product,width_function,Fintype.card_fin]
  exact le_of_eq (by ring)

def segmented (x : ℕ → Entry w) := accumulated segStep 0 x

theorem segmented_circuit (n w : ℕ) :
    Reversible (take n)
      (fun x : ℕ → Entry w => (take n x,take (n+1) (segmented x)))
      (192*(2+n*(9*w+2))+2*n*(1+w)+(n+1)*w) :=
  reversibleScan n _ 0 (segStep_cost w)

def update (z : (Bool × B) × B) := if z.1.1 then z.1.2 else z.2

def recent (init : B) (x : ℕ → Bool × B) := accumulated update init x

theorem update_cost (B : Type) [Encoding B] :
    HasCost (fun z : (Bool × B) × B => update z) (width B*3) := by
  have first := HasCost.fst (Bool × B) B
  exact ((select _).comp (((HasCost.fst Bool B).comp first).pair
    (((HasCost.snd Bool B).comp first).pair (HasCost.snd _ _)))).mono (by omega)

theorem join_circuit (n : ℕ) (init : B) :
    Reversible (take n)
      (fun x : ℕ → Bool × B => (take n x,take (n+1) (recent init x)))
      (192*(2+n*(width B*3))+2*n*(1+width B)+(n+1)*width B) :=
  reversibleScan n _ init (update_cost B)

omit [Encoding B] in
theorem recent_value (init : B) (x : ℕ → Bool × B) {i j : ℕ} (hij : i ≤ j)
    (hi : (x i).1 = true) (h : ∀ k, i < k → k ≤ j → (x k).1 = false) :
    recent init x (j+1) = (x i).2 := by
  induction j, hij using Nat.le_induction with
  | base => simp [recent,accumulated,update,hi]
  | succ k hk ih =>
    have h₀ := h (k+1) (by omega) le_rfl
    have h₁ := ih (fun l hl hl' => h l hl (by omega))
    simpa only [recent,accumulated,update,h₀,Bool.false_eq_true,if_false] using h₁

theorem segmented_sum (x : ℕ → Entry w) {i j : ℕ} (hij : i ≤ j)
    (hi : (x i).1 = true) (h : ∀ k, i < k → k ≤ j → (x k).1 = false) :
    segmented x (j+1) = ∑ k ∈ Finset.Icc i j, (x k).2 := by
  induction j, hij using Nat.le_induction with
  | base => simp [segmented,accumulated,segStep,hi]
  | succ k hk ih =>
    have h₀ := h (k+1) (by omega) le_rfl
    have h₁ := ih (fun l hl hl' => h l hl (by omega))
    have he : Finset.Icc i (k+1) = insert (k+1) (Finset.Icc i k) := by
      ext l
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [he,Finset.sum_insert (by simp),add_comm (x (k+1)).2,← h₁]
    simp [segmented,accumulated,segStep,h₀]

end FourierSchur.PrefixCircuit

end
end

-- Reach From Wire
section

/-! A wire permutation on a chosen subset is realized by at most one
physical two-qubit SWAP per selected wire. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Reach
open Model NandCompiler

variable {n m : ℕ}

def flipTwo : Equiv.Perm (Bits 2) :=
  Equiv.arrowCongr (Equiv.swap 0 1) (Equiv.refl Bool)

theorem transpose_wire (i j : Fin n) :
    ∃ c : Circuit n, c.length ≤ 1 ∧ ∀ x : Bits n,
      run c (ket x) = ket (x ∘ Equiv.swap i j) := by
  by_cases h : i = j
  · subst j
    exact ⟨[],by simp,fun x => by rw [Equiv.swap_self]; rfl⟩
  obtain ⟨a,e,hi,hj⟩ := Toffoli.layout_pair i j h
  refine ⟨[⟨2,Or.inr rfl,a,e,Toffoli.perm flipTwo⟩],by simp,?_⟩
  intro x
  apply Toffoli.extend_perm e flipTwo x (x ∘ Equiv.swap i j)
  have h₁ : (splitBits e (x ∘ Equiv.swap i j)).1 = (splitBits e x).1 := by
    funext u
    have hn : e (.inr u) ≠ i := by rw [← hi]; exact fun h => by cases e.injective h
    have hm : e (.inr u) ≠ j := by rw [← hj]; exact fun h => by cases e.injective h
    rw [splitBits_inactive,splitBits_inactive,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hn hm]
  have h₂ : (splitBits e (x ∘ Equiv.swap i j)).2 = flipTwo (splitBits e x).2 := by
    funext u
    fin_cases u
    · change x (Equiv.swap i j (e (.inl 0))) = x (e (.inl 1))
      rw [hi,hj,Equiv.swap_apply_left]
    · change x (Equiv.swap i j (e (.inl 1))) = x (e (.inl 0))
      rw [hi,hj,Equiv.swap_apply_right]
  exact Sigma.ext h₁ (heq_of_eq h₂)

theorem wire_subset (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (h : ∀ i, i ∉ S → p i = i) :
    ∃ c : Circuit n, c.length ≤ S.card ∧ ∀ x : Bits n,
      run c (ket x) = ket (x ∘ p) := by
  induction S using Finset.induction_on generalizing p with
  | empty =>
    refine ⟨[],le_rfl,fun x => ?_⟩
    change ket x = _
    exact congrArg ket (funext fun i => congrArg x (h i (by simp)).symm)
  | @insert i S hi ih =>
    let e := Equiv.swap (p i) i
    have he : ∀ j, j ∉ S → p.trans e j = j := by
      intro j hj
      by_cases hn : j = i
      · subst j
        exact Equiv.swap_apply_left _ _
      have hp := h j (by simp [hn,hj])
      have hu : j ≠ p i := fun eq => hn (p.injective (hp.trans eq))
      rw [Equiv.trans_apply,hp]
      exact Equiv.swap_apply_of_ne_of_ne hu hn
    obtain ⟨d,hd,ed⟩ := ih (p.trans e) he
    obtain ⟨c,hc,ec⟩ := transpose_wire (p i) i
    refine ⟨c ++ d,by rw [List.length_append,Finset.card_insert_of_notMem hi]; omega,?_⟩
    intro x
    rw [run_append,ec,ed]
    apply congrArg ket
    funext j
    simp [e]

theorem wire_permutation (p : Equiv.Perm (Fin n)) :
    ∃ c : Circuit n, c.length ≤ n ∧ ∀ x : Bits n,
      run c (ket x) = ket (x ∘ p) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using wire_subset Finset.univ p (by simp)

end FourierSchur.Reach

end
end

-- Fisher
section

/-!
# Lemma 4.3. Products of sparse Fisher–Yates factors

Addresses are global. In increasing order of the source i, swap i with
the chosen destination t i. A factor on k consecutive sources has at
most 2k supporting addresses, including repetitions.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.Fisher

variable {w : ℕ}

def widthFlag (x : Word w) : Model.Bits w := fun j => decide (2^j.val ≤ x.val)

def gap (i x : Word w) : Word w := ⟨i.val - x.val, by omega⟩

def addr (w i : ℕ) : Word w := Fin.ofNat _ i

theorem addr_val {i : ℕ} (hi : i < 2^w) : (addr w i).val = i := by
  exact Nat.mod_eq_of_lt hi

theorem addr_id (x : Word w) : addr w x.val = x := by
  exact Fin.ext (addr_val x.isLt)

def Valid (t : Word w → Word w) : Prop := ∀ i, t i ≤ i

variable (t : Word w → Word w) (l d : ℕ)

def digit (t : Word w → Word w) (l d : ℕ) (i : Fin (2^d)) := t (addr w (l+i.val))

def block (t : Word w → Word w) (l : ℕ) : ℕ → Equiv.Perm (Word w)
  | 0 => 1
  | k+1 => Equiv.swap (addr w (l+k)) (t (addr w (l+k))) * block t l k

def images (t : Word w → Word w) (l d : ℕ) (i : Fin (2^d)) :=
  block t l (2^d) (addr w (l+i.val))

def keys (t : Word w → Word w) (l d : ℕ) : Fin (2^d+2^d) → Word w :=
  Fin.append (fun i : Fin (2^d) => addr w (l+i.val)) (digit t l d)

def table (t : Word w → Word w) (l d : ℕ) (i : Fin (2^d+2^d)) : Word w × Word w :=
  (keys t l d i, block t l (2^d) (keys t l d i))

def step (t : Word w → Word w) (l d : ℕ) (x : Word w) : Word w :=
  if l ≤ x.val ∧ x.val < l+2^d then block t l (2^d) x else x

theorem block_add (a b : ℕ) :
    block t l (a+b) = block t (l+a) b * block t l a := by
  induction b with
  | zero => simp [block]
  | succ b ih =>
    rw [← Nat.add_assoc,block,ih,block,Nat.add_assoc l a b,mul_assoc]

theorem block_merge (x : Word w) :
    block t l (2^(d+1)) x =
      block t (l+2^d) (2^d) (block t l (2^d) x) := by
  rw [pow_succ,mul_two,block_add]
  rfl

theorem block_leaf (x : Word w) :
    block t l (2^0) x = Equiv.swap (addr w l) (t (addr w l)) x := by
  simp [block]

theorem images_leaf : images t l 0 = digit t l 0 := by
  funext i
  simp [images,digit,block]

theorem block_fixed (k : ℕ) (x : Word w)
    (h : ∀ i : ℕ, i < k → addr w (l+i) ≠ x ∧ t (addr w (l+i)) ≠ x) :
    block t l k x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := h k (by omega)
    rw [block,Equiv.Perm.mul_apply,ih (fun i hi => h i (by omega))]
    exact Equiv.swap_apply_of_ne_of_ne h₁.symm h₂.symm

theorem table_miss (x : Word w) (h : ∀ i, (table t l d i).1 ≠ x) :
    block t l (2^d) x = x := by
  apply block_fixed
  intro i hi
  have h₁ := h (Fin.castAdd (2^d) (⟨i,hi⟩ : Fin (2^d)))
  have h₂ := h (Fin.natAdd (2^d) (⟨i,hi⟩ : Fin (2^d)))
  simpa only [table,keys,Fin.append_left,Fin.append_right,digit] using And.intro h₁ h₂

theorem block_above (ht : Valid t) (k : ℕ) (x : Word w) (hx : l+k ≤ x.val) :
    block t l k x = x := by
  apply block_fixed
  intro i hi
  have he : addr w (l+i) < x := by
    rw [Fin.lt_def,addr_val (by omega)]
    omega
  exact ⟨he.ne,(lt_of_le_of_lt (ht _) he).ne⟩

theorem block_below (ht : Valid t) (k : ℕ) (x : Word w) (hx : x.val < l+k) :
    (block t l k x).val < l+k := by
  by_contra! h
  have e := (block t l k).injective (block_above t l ht k _ h)
  exact hx.not_ge (e ▸ h)

theorem step_miss (k : ℕ) (x : Word w) (h : ∀ i : Fin (2^d), addr w (l+i.val) ≠ x) :
    (step t l d)^[k] x = x := by
  apply Function.iterate_fixed
  apply if_neg
  intro hx
  apply h ⟨x.val-l,by omega⟩
  simpa only [Nat.add_sub_of_le hx.1] using addr_id x

theorem step_hit (hl : l+2^d ≤ 2^w) (i : Fin (2^d)) :
    step t l d (addr w (l+i.val)) = images t l d i := by
  unfold step
  exact if_pos (by rw [addr_val (by omega)]; omega)

theorem right_image (ht : Valid t) (hl : l+2^(d+1) ≤ 2^w) (i : Fin (2^d)) :
    images t (l+2^d) d i =
      images t l (d+1) ⟨2^d+i.val,by rw [pow_succ,mul_two]; omega⟩ := by
  rw [pow_succ,mul_two] at hl
  change block t (l+2^d) (2^d) (addr w ((l+2^d)+i.val)) =
    block t l (2^(d+1)) (addr w (l+(2^d+i.val)))
  rw [block_merge,Nat.add_assoc,block_above t l ht (2^d) _ (by
    rw [addr_val (by omega)]
    omega)]

end FourierSchur.Fisher

end
end

-- Query Key Circuit
section

/-! # Lemma 6.1. Dynamic half-open alphabet cell extraction by bisection -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace FourierSchur.QueryKey
open BitCircuit RoutingCircuit
variable {d w : ℕ}

abbrev Reg (w : ℕ) := BitVec w × BitVec w × BitVec w
def bits (d : ℕ) := Nat.clog 2 d + 2

def reg (w x lo hi : ℕ) : Reg w :=
  (BitVec.ofNat w x,BitVec.ofNat w lo,BitVec.ofNat w hi)

def step (w : ℕ) (s : Reg w) : Reg w :=
  let mid := (s.2.1 + s.2.2) >>> 1
  if s.1.ult mid then (s.1,s.2.1,mid) else (s.1,mid,s.2.2)

def run (w : ℕ) : ℕ → Reg w → Reg w
  | 0 => id
  | k+1 => fun s => run w k (step w s)

theorem capacity (d : ℕ) : d+d < 2^bits d := by
  rw [bits,pow_add]
  have hx : d ≤ 2^Nat.clog 2 d := Nat.le_pow_clog (by decide) _
  have hy : 0 < (2:ℕ)^Nat.clog 2 d := by positivity
  omega

theorem step_eq {x lo hi : ℕ} (hl : lo ≤ x) (hr : x < hi) (hd : hi ≤ d) :
    step (bits d) (reg (bits d) x lo hi) =
      if x < (lo+hi)/2 then reg (bits d) x lo ((lo+hi)/2)
      else reg (bits d) x ((lo+hi)/2) hi := by
  have h := capacity d
  have hm : (BitVec.ofNat (bits d) lo + BitVec.ofNat (bits d) hi) >>> 1 =
      BitVec.ofNat (bits d) ((lo+hi)/2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat,pow_one]
    rw [Nat.mod_eq_of_lt (show lo < 2^bits d by omega),
        Nat.mod_eq_of_lt (show hi < 2^bits d by omega),
        Nat.mod_eq_of_lt (show lo+hi < 2^bits d by omega),
        Nat.mod_eq_of_lt (show (lo+hi)/2 < 2^bits d by omega)]
  simp only [step,reg,hm,BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x < 2^bits d by omega),
    Nat.mod_eq_of_lt (show (lo+hi)/2 < 2^bits d by omega)]

theorem run_eq (k : ℕ) {x lo hi : ℕ} (hl : lo ≤ x) (hr : x < hi) (hd : hi ≤ d) :
    run (bits d) k (reg (bits d) x lo hi) =
      reg (bits d) x (locate x k lo hi).1 (locate x k lo hi).2 := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    simp only [run,step_eq hl hr hd,locate]
    split
    · exact ih hl (by omega) (by omega)
    · exact ih (by omega) hr hd

theorem half_cost (w : ℕ) : HasCost (fun x : BitVec w => x >>> 1) (w*2) := by
  apply HasCost.ofBits
  intro i
  simp only [BitVec.getLsbD_ushiftRight]
  by_cases h : 1+i.val < w
  · exact ((HasCost.id (BitVec w)).bit ⟨_,h⟩).mono (by omega)
  · simp only [BitVec.getLsbD_of_ge _ _ (le_of_not_gt h)]
    exact HasCost.const _ false

def stageFee (w : ℕ) : ℕ := 24*(w+1)^2 + 19*w + 5

theorem step_cost (w : ℕ) : HasCost (step w) (stageFee w) := by
  have x := HasCost.fst (BitVec w) (BitVec w × BitVec w)
  have r := HasCost.snd (BitVec w) (BitVec w × BitVec w)
  have lo := (HasCost.fst (BitVec w) (BitVec w)).comp r
  have hi := (HasCost.snd (BitVec w) (BitVec w)).comp r
  have mid := (half_cost w).comp ((BitArithmetic.add w).comp r)
  have test := (unsigned w).comp (mid.pair x)
  have h := (RoutingCircuit.select (Reg w)).comp
    (test.pair ((x.pair (lo.pair mid)).pair (x.pair (mid.pair hi))))
  have hw : width (Reg w) = w+(w+w) := rfl
  exact h.mono (by rw [hw,stageFee]; omega)

theorem run_cost (w k : ℕ) : HasCost (run w k) (k*stageFee w) := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact HasCost.id _
  | succ k ih =>
    rw [Nat.succ_mul,add_comm (k*stageFee w)]
    exact ih.comp (step_cost w)

def registers (k : ℕ) (j : Fin d) : Reg (bits d) :=
  reg (bits d) j.val (window k j).1 (window k j).2

def tableFee (d k : ℕ) : ℕ := bits d * 2 + 2 + k * stageFee (bits d)

theorem read_cost (d : ℕ) : HasCost (fun j : Fin d => BitVec.ofNat (bits d) j.val)
    (bits d * 2) := by
  have h : HasCost (fun i : Fin d => toBits i) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  have he : (fun j : Fin d => BitVec.ofNat (bits d) j.val) =
      (fun j => (toBits j).setWidth (bits d)) := by
    funext j
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by unfold bits; omega),toBits_val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := capacity d; omega)]
  rw [he]
  exact ((ElementaryBits.zero_extend _ _).comp h).mono (by omega)

theorem registers_cost (d k : ℕ) : HasCost (fun j : Fin d => registers k j) (tableFee d k) := by
  have hc := HasCost.const (Fin d) (BitVec.ofNat (bits d) 0,BitVec.ofNat (bits d) d)
  have h := (run_cost (bits d) k).comp ((read_cost d).pair hc)
  have he : (fun j : Fin d => registers k j) =
      (fun j => run (bits d) k (reg (bits d) j.val 0 d)) :=
    funext fun j => (run_eq k (Nat.zero_le _) j.isLt le_rfl).symm
  rw [he]
  exact h

end FourierSchur.QueryKey

end

-- Stable Routing
section

/-! A.5. Reversible stable sorting of variable-size arrays of key/payload
records. Original positions ensure stability. The comparison trace is the
only additional data besides the padded, tagged array. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Primitives FourierSchur.RoutingRecord FourierSchur.PhysicalRouting
open FourierSchur.BitCircuit (Encoding)
namespace FourierSchur.StableRouting

variable {A : Type} [LinearOrder A] {a b m : ℕ}

theorem rank_lt (x : ℕ → A) (i : Fin m) (v : A) (h : v < x i.val) :
    lowCount m x v < lowCount m x (x i.val) := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hv : x j ≤ v
    · rw [if_pos hv,if_pos (hv.trans h.le)]
    · rw [if_neg hv]
      exact Nat.zero_le _
  · exact ⟨i.val,Finset.mem_range.mpr i.isLt,by simp [not_le.mpr h]⟩

theorem has_position (x : ℕ → A) (i : Fin m) (hm : 1 < m) :
    ∃ j : Fin m, (sorter (Nat.clog 2 m)).run (pad m x) j.val = ↑(x i.val) := by
  let v := x i.val
  let r := lowCount m x v
  have hr₀ : 1 ≤ r := by
    have h := Finset.single_le_sum (f := fun j => if x j ≤ v then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr i.isLt)
    simpa only [v,le_refl,if_true] using! h
  have hr : r ≤ m := lowCount_le _ _ _
  let j : Fin m := ⟨r-1,by omega⟩
  refine ⟨j,?_⟩
  have h := fun c : A => (sorting_network (α := A) m hm).2 x c j.val j.isLt
  have hv := (h v).mpr (show j.val < r by dsimp [j]; omega)
  refine eq_of_le_of_not_lt hv ?_
  intro hlt
  generalize hy : (sorter (Nat.clog 2 m)).run (pad m x) j.val = y at hlt
  induction y with
  | top => exact (not_top_lt hlt)
  | coe c =>
    have hcv : c < v := WithTop.coe_lt_coe.mp hlt
    have h₁ : lowCount m x c < r := rank_lt x i c hcv
    have h₂ := (h c).mp hy.le
    dsimp [j] at h₂
    omega

theorem permutation (x : ℕ → A) (hm : 1 < m)
    (hx : Function.Injective (fun i : Fin m => x i.val)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m,
      (sorter (Nat.clog 2 m)).run (pad m x) i.val = ↑(x (σ i).val) := by
  choose f hf using fun i : Fin m => has_position x i hm
  have hinj : Function.Injective f := by
    intro i j h
    apply hx
    apply WithTop.coe_injective
    rw [← hf i, ← hf j, h]
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨e.symm,fun i => ?_⟩
  have h : f (e.symm i) = i := e.apply_symm_apply i
  simpa only [h] using hf (e.symm i)

abbrev count (m : ℕ) := width (Nat.clog 2 m)
abbrev network (m : ℕ) := sorter (Nat.clog 2 m)

def result (x : Data a b m) :=
  (RoutingNetwork.take (count m) ((network m).run (padded x)), (network m).trace (padded x))

/-- The permutation simultaneously transports keys and payloads. Ties are
resolved in original index order. -/
theorem stable (x : Data a b m) (hm : 1 < m) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i : Fin m, (result x).1 ⟨i.val, i.isLt.trans_le (width_clog m)⟩ =
        ↑(tag x (σ i).val)) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j) := by
  have ht : Function.Injective (fun i : Fin m => tag x i.val) := by
    intro i j h
    simp only [tag,dif_pos i.isLt,dif_pos j.isLt] at h
    exact Fin.ext (congrArg (fun v : Cell a b m => (ofLex (ofLex v).2).1.val) h)
  obtain ⟨σ,hσ⟩ := permutation (tag x) hm ht
  have horder (i j : Fin m) (hij : i ≤ j) :
      (x (σ i)).1 < (x (σ j)).1 ∨ (x (σ i)).1 = (x (σ j)).1 ∧ σ i ≤ σ j := by
    have h := sorter_ordered (Nat.clog 2 m) (pad m (tag x)) i.val j.val hij
      (j.isLt.trans_le (width_clog m))
    rw [hσ i,hσ j,WithTop.coe_le_coe] at h
    simp only [tag,dif_pos (σ i).isLt,dif_pos (σ j).isLt,Prod.Lex.toLex_le_toLex] at h
    rcases h with h|⟨e,l|⟨l,_⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨e,le_of_lt (show σ i < σ j from l)⟩
    · exact Or.inr ⟨e,le_of_eq (Fin.ext (congrArg (@Fin.val (m+1)) l))⟩
  refine ⟨σ,hσ,?_,?_⟩
  · intro i j hij
    exact (horder i j hij).elim le_of_lt (fun h => h.1.le)
  · intro i j hij heq
    exact (horder i j hij).elim (fun h => (h.ne heq).elim) And.right

def kept (x : Data 1 b m) := ∑ i : Fin m, if (x i).1 = 0 then 1 else 0

/-- A single-bit key, zero for live records, implements stable compaction.
The unselected records still occupy the suffix and can be uncomputed. -/
theorem compact (x : Data 1 b m) (hm : 1 < m) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i : Fin m, (result x).1 ⟨i.val, i.isLt.trans_le (width_clog m)⟩ =
        ↑(tag x (σ i).val)) ∧
      (∀ i, i.val < kept x ↔ (x (σ i)).1 = 0) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j) := by
  obtain ⟨σ,hσ,_,hs⟩ := stable x hm
  let c : Cell 1 b m := toLex (0,toLex (⟨m,by omega⟩,default))
  have cut (i : Fin m) : tag x i.val ≤ c ↔ (x i).1 = 0 := by
    simp only [tag,dif_pos i.isLt,c,Prod.Lex.toLex_le_toLex]
    have h : (⟨i.val, by omega⟩ : Fin (m+1)) < ⟨m, by omega⟩ := i.isLt
    simp [h]
  have hc : lowCount m (tag x) c = kept x := by
    unfold lowCount kept
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => by simp only [cut i])
  refine ⟨σ,hσ,?_,hs⟩
  intro i
  have h := (sorting_network (α := Cell 1 b m) m hm).2 (tag x) c i.val i.isLt
  change (result x).1 ⟨i.val,i.isLt.trans_le (width_clog m)⟩ ≤ ↑c ↔ _ at h
  rw [hσ i, WithTop.coe_le_coe,cut,hc] at h
  exact h.symm

def budget (a b m : ℕ) := 102000*m*(a+b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^2

theorem gate_bound (n q m r c a b K R : ℕ) (hn : n ≤ 2*K) (hq : q ≤ 2*K)
    (hm : m ≤ K) (hr : r ≤ 2*R) (hc : c ≤ 41*R) (ha : a+b ≤ R) (hR : 1 ≤ R) :
    192 * (n*4 + q*(5*(c+r*3)) + q*(4*(r*3))) + m*(a+b) + (n*r+q) ≤
      102000*K*R := by
  have h₀ : K ≤ K*R := Nat.le_mul_of_pos_right _ hR
  have h₁ := Nat.mul_le_mul hq hr
  have h₂ := Nat.mul_le_mul hq hc
  have h₃ := Nat.mul_le_mul hn hr
  have h₄ := Nat.mul_le_mul hm ha
  nlinarith only [h₀,h₁,h₂,h₃,h₄,hn,hq,Nat.zero_le (K*R)]

/-- The gate and workspace bound is per direction. It includes tagging,
    padding, uncomputing the original input, and all intermediate cleanup. -/
theorem physical (a b m : ℕ) (hm : 1 < m) :
    Reversible (fun x : Data a b m => x) result (budget a b m) := by
  obtain ⟨hf,hg⟩ := RoutingNetwork.both (network m) (cell_compare a b m)
  have hf' := (pad_cost a b m (count m)).trans (hf.restrict (fun x : Data a b m => padded x))
  have hg' := (hg.restrict (fun x : Data a b m => padded x)).trans
    (unpad_cost a b m _ (width_clog m))
  refine realize hf' hg' _ ?_
  rw [input_width]
  simp only [BitCircuit.width_product,BitCircuit.width_function,Fintype.card_fin,
    cell_width,Nat.add_zero]
  let L := Nat.clog 2 (2*m)
  let K := m*L^2
  let R := a+b+L
  have hL : 1 ≤ L := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hR : 1 ≤ R := by unfold R; omega
  have hK : m ≤ K := Nat.le_mul_of_pos_right _ (by exact pow_pos hL _)
  have hn := (width_clog_lt m hm).le.trans (Nat.mul_le_mul_left 2 hK)
  have hq : (network m).cost ≤ 2*K := by
    refine (sorting_network (α := ℕ) m hm).1.trans ?_
    unfold K
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (by omega)) _)
  have hl : Nat.clog 2 (m+1) ≤ L := Nat.clog_mono_right 2 (by omega)
  have he : budget a b m = 102000*K*R := by
    unfold budget K R L
    ring
  rw [he]
  change _ + (_ + (network m).cost * 1) ≤ _
  rw [Nat.mul_one (network m).cost]
  exact gate_bound (count m) (network m).cost m (1+(a+(Nat.clog 2 (m+1)+b)))
    (2*1+(2*(4*a+5)+(2*(4*Nat.clog 2 (m+1)+5)+(4*b+5)+2)+2)+2)
    a b K R hn hq hK (by unfold R; omega) (by unfold R; omega) (by unfold R; omega) hR

end FourierSchur.StableRouting

end
end
