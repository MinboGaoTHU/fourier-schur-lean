import FourierSchur.Interactions.CommutatorIdentity
import Mathlib.Data.BitVec
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.Foundations.Encodings
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Interactions.TwistSites
import FourierSchur.Interactions.TwoGroupCoupling
import FourierSchur.CircuitPrimitives.ElementarySeries
import Mathlib.Analysis.Real.Sqrt
import FourierSchur.Synthesis.DenseLibrary
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

-- Shear Gates Digits
section

/-! # Binary grid indices and exact dyadic rounding

An extracted bit slice of a signed word gives the low bits of Euclidean
division. Adding half the denominator before extraction implements the
nearest-integer rule, including the sign convention at ties.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearGatesDigits

variable {q w j : ℕ}

def toMod (q : ℕ) : BitVec q ≃+* ZMod (2^q) :=
  BitVec.equivFin.trans (ZMod.finEquiv _)

theorem toMod_cast (q : ℕ) (z : ℤ) : toMod q (BitVec.ofInt q z) = (z : ZMod (2^q)) := by
  exact map_intCast (toMod q) z

theorem mod_val (x : BitVec q) : (toMod q x).val = x.toNat := by
  have ht : (x.toNat : BitVec q) = x := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat q x.toNat).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  conv_lhs => rw [← ht, map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]

theorem signed_word (hq : 1 ≤ q) (x : BitVec q) : Grid.signed (toMod q x) = x.toInt := by
  rw [Grid.signed, mod_val, BitVec.toInt_eq_toNat_cond]
  have he : 2^q = 2^(q-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hq]
  rw [he]
  split <;> split <;> omega

theorem slice_int (h : j + q ≤ w) (z : ℤ) :
    BitVec.extractLsb' j q (BitVec.ofInt w z) = BitVec.ofInt q (z / 2^j) := by
  let r := z % (2:ℤ)^w
  have hn : 0 ≤ r := Int.emod_nonneg z (by positivity)
  have ht : ((BitVec.ofInt w z).toNat : ℤ) = r := by
    rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (by positivity)]
    simp [r]
  have ha : z / 2^j = r / 2^j + 2^q * (2^(w-(j+q)) * (z / 2^w)) := by
    rw [← Int.add_mul_ediv_left _ _ (by positivity : (2:ℤ)^j ≠ 0),
      ← mul_assoc ((2:ℤ)^q), ← mul_assoc ((2:ℤ)^j), ← pow_add, ← pow_add, ← Nat.add_assoc, Nat.add_sub_of_le h]
    exact congrArg (fun u : ℤ => u / 2^j) (Int.emod_add_mul_ediv z (2^w)).symm
  have hz : BitVec.ofInt q ((2:ℤ)^q) = 0 := by
    rw [show (2:ℤ)^q = ((2^q:ℕ):ℤ) by simp, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  rw [ha, BitVec.ofInt_add, BitVec.ofInt_mul, hz, zero_mul, add_zero,
    BitVec.extractLsb', Nat.shiftRight_eq_div_pow, ← BitVec.ofInt_natCast, Int.natCast_ediv, ht]
  simp

theorem round_div (z : ℤ) (b : ℕ) :
    round ((z : ℝ) / 2^(b+1)) = (z + 2^b) / 2^(b+1) := by
  rw [round_eq]
  have h := Int.floor_div_natCast (((z + (2:ℤ)^b : ℤ):ℝ)) (2^(b+1))
  rw [Int.floor_intCast] at h
  push_cast at h
  rw [← h]
  congr 1
  rw [pow_succ]
  field_simp

def select (q b : ℕ) (v : BitVec w) : BitVec q :=
  BitVec.extractLsb' (b+1) q (v + BitVec.ofInt w (2^b))

theorem select_int {b : ℕ} (h : b+1+q ≤ w) (z : ℤ) :
    select q b (BitVec.ofInt w z) = BitVec.ofInt q (round ((z : ℝ) / 2^(b+1))) := by
  rw [select, ← BitVec.ofInt_add, slice_int h, round_div]

def complexInteger (u v : ℤ) := (u:ℂ) + (v:ℂ) * Complex.I

theorem complexInteger_mul (x y z t : ℤ) :
    complexInteger x y * complexInteger z t =
      complexInteger (x*z-y*t) (x*t+y*z) := by
  apply Complex.ext <;> simp [complexInteger]

theorem complexInteger_add (x y z t : ℤ) :
    complexInteger x y + complexInteger z t = complexInteger (x+z) (y+t) := by
  simp only [complexInteger, Int.cast_add]
  ring

theorem center_code (hq : 1 ≤ q) (x y : BitVec q) :
    ShearDisplacement.position (toMod q x, toMod q y) =
      complexInteger (2*x.toInt+1) (2*y.toInt+1) * (Grid.spacing (2^q) : ℂ) / 2 := by
  apply Complex.ext <;> simp [ShearDisplacement.position, Grid.center,
    signed_word hq, complexInteger] <;> ring

theorem digit_scaling (h : ℝ) (hh : 0 < h) (z t : ℤ) (b : ℕ) :
    FiniteShears.digits h (complexInteger z t * (h:ℂ) / 2^(b+1)) =
      (round ((z:ℝ) / 2^(b+1)), round ((t:ℝ) / 2^(b+1))) := by
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he : complexInteger z t * (h:ℂ) / 2^(b+1) / h =
      complexInteger z t / ((2^(b+1) : ℝ):ℂ) := by
    push_cast
    field_simp
  rw [FiniteShears.digits, he, Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp [complexInteger]

end FourierSchur.ShearGatesDigits

end
end

-- Design Interval
section

/-! # Lemma 7.3. Fixed subspaces of actual contiguous wire intervals -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model DesignWalk
variable {t n i j a b k : ℕ}

/-- Vectors invariant under a unitary on the wires of a layout. -/
def sector (t : ℕ) (e : Layout n k a) : Submodule ℂ (Vec t n) :=
  fixed (((rep t (2^n)).comp (asMatrix n).toMonoidHom).comp (DesignLocal.extendHom e))

theorem mem_sector (e : Layout n k a) (x : Vec t n) :
    x ∈ sector t e ↔ ∀ V : UnitaryOn k, rep t (2^n) (asMatrix n (extend e V)) x = x := Iff.rfl

theorem sector_eq (e : Layout n k a) :
    sector t e = slices (block t e) (fixed (rep t (2^k))) := by
  ext x
  rw [mem_sector,mem_slices]
  constructor
  · intro h r W
    obtain ⟨V,rfl⟩ := (asMatrix k).surjective W
    exact (slice_rep e V x r).symm.trans (congrArg (slice (block t e) r) (h V))
  intro h V
  apply slice_injective (block t e)
  funext r
  exact (slice_rep e V x r).trans (h r (asMatrix k V))

/-- The invariant space for the sites in the half-open interval [i,j). -/
def U (t n i j : ℕ) : Submodule ℂ (Vec t n) :=
  if h : i ≤ j ∧ j ≤ n then sector t (layout i j n h.1 h.2) else ⊤

theorem U_eq (hi : i ≤ j) (hj : j ≤ n) :
    U t n i j = sector t (layout i j n hi hj) := dif_pos ⟨hi,hj⟩

theorem U_layout (hi : i ≤ j) (hj : j ≤ n) (e : Layout n (j-i) a)
    (he : ∀ p, (e (.inl p)).val = i+p.val) : U t n i j = sector t e := by
  rw [U_eq hi hj]
  ext x
  rw [mem_sector,mem_sector]
  have hh (V : UnitaryOn (j-i)) : extend (layout i j n hi hj) V = extend e V :=
    extend_eq_of_active (fun p => Fin.ext ((layout_val i j n hi hj p).trans (he p).symm)) V
  simp only [hh]

theorem mem_layout (hi : i ≤ j) (hj : j ≤ n) (e : Layout n (j-i) a)
    (he : ∀ p, (e (.inl p)).val = i+p.val) (x : Vec t n) :
    x ∈ U t n i j ↔ ∀ r, slice (block t e) r x ∈ fixed (rep t (2^(j-i))) := by
  rw [U_layout hi hj e he,sector_eq,mem_slices]

theorem mem_U (hi : i ≤ j) (hj : j ≤ n) (x : Vec t n) :
    x ∈ U t n i j ↔
    ∀ r, slice (block t (layout i j n hi hj)) r x ∈ fixed (rep t (2^(j-i))) :=
  mem_layout hi hj _ (layout_val i j n hi hj) x

theorem whole (t n : ℕ) :
    U t n 0 n = fixed (rep t (2^n)) := by
  rw [U_layout (Nat.zero_le n) le_rfl (Equiv.sumEmpty (Fin n) (Fin 0))
    (fun p => (Nat.zero_add p.val).symm)]
  ext x
  rw [mem_sector]
  constructor
  · intro h W
    obtain ⟨V,rfl⟩ := (asMatrix n).surjective W
    simpa only [extend_full] using h V
  intro h V
  exact h _

theorem antitone (t : ℕ) (hi : i ≤ a) (ha : a ≤ j) (hj : j ≤ b) (hb : b ≤ n) :
    U t n i b ≤ U t n a j := by
  have hib := hi.trans (ha.trans hj)
  have hjn := hj.trans hb
  rw [U_eq hib hb,U_eq ha hjn]
  intro x hx
  rw [mem_sector] at hx ⊢
  intro V
  obtain ⟨W,hw⟩ := extend_subinterval _ _ (layout_val i b n hib hb)
    (layout_val a j n ha hjn) hi (by omega) V
  rw [← hw]
  exact hx W

end FourierSchur.DesignInterval

end
end

-- Design Interval Energy
section

/-! # Lemma 7.3. Restricting the global walk energy to an interval -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model DesignWalk Finset

variable {I : Type*} {t n k a i : ℕ}
  (S : I → UnitaryOn 2)

/-- Every alphabet element may act at every adjacent pair. -/
def gates (n : ℕ) (p : Fin (n-1) × I) : Haar.Group (2^n) :=
  asMatrix n (DesignLocal.letter S n p)

def offset (i k n : ℕ) (hi : i+k ≤ n) :
    (Fin (k-1) × I) ↪ (Fin (n-1) × I) where
  toFun p := (⟨i+p.1.val,by omega⟩,p.2)
  inj' := by
    intro p q h
    exact Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg (fun r => r.1.val) h)))
      (congrArg (fun r : Fin (n-1) × I => r.2) h)

theorem slice_gate (e : Layout n k a) (he : ∀ p, (e (.inl p)).val = i+p.val)
    (hi : i+k ≤ n) (p : Fin (k-1) × I) (x : Vec t n) (r : Ix t a) :
    slice (block t e) r (rep t (2^n) (gates S n (offset i k n hi p)) x) =
      rep t (2^k) (gates S k p) (slice (block t e) r x) := by
  have h := slice_rep e (DesignLocal.place k p.1 (S p.2)) x r
  rw [extend_edge e he p.1 (offset i k n hi p).1 rfl] at h
  exact h

variable [Fintype I]

/-- The center y is arbitrary, including the mean of a larger walk. -/
def local_energy (t n : ℕ) (x y : Vec t n) : ℝ :=
  ∑ p, ‖rep t (2^n) (gates S n p) x - y‖^2

theorem energy_nonneg (x y : Vec t n) : 0 ≤ local_energy S t n x y :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem sum_energy (e : Layout n k a) (he : ∀ p, (e (.inl p)).val = i+p.val)
    (hi : i+k ≤ n) (x y : Vec t n) :
    (∑ r, local_energy S t k (slice (block t e) r x) (slice (block t e) r y)) ≤
    local_energy S t n x y := by
  let f : (Fin (k-1) × I) ↪ (Fin (n-1) × I) := offset i k n hi
  let g (p : Fin (n-1) × I) := ‖rep t (2^n) (gates S n p) x - y‖^2
  refine le_trans (b := ∑ p ∈ univ.map f, g p) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  apply le_of_eq
  unfold local_energy
  rw [sum_comm,sum_map]
  apply sum_congr rfl
  intro p _
  unfold g f
  rw [norm_sq (block t e)]
  simp only [map_sub,slice_gate S e he hi]

end FourierSchur.DesignInterval

end
end

-- Design Triple States
section

/-! # Lemma 7.3. Joining and splitting permutation states in physical word coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignTriple
open Model DesignInterval DesignWalk
open DesignGram (e)
open scoped Classical

variable {t n k l m p : ℕ}

theorem split_e (f : Layout n k l) (π : Equiv.Perm (Fin t)) (w : Ix t n) :
    e (2^n) t π w =
      e (2^k) t π (block t f w).1 * e (2^l) t π (block t f w).2 :=
  DesignGram.e_split (bitBlock f) π w

theorem fixed_coeff (f : Layout n k l) (ht : t ≤ 2^n) {x : Vec t n}
    (hx : x ∈ fixed (rep t (2^n))) :
    ∃ c : Equiv.Perm (Fin t) → ℂ, ∀ A B,
      x ((block t f).symm (A,B)) = ∑ π, c π * (e (2^k) t π A * e (2^l) t π B) := by
  obtain ⟨c,hc⟩ := DesignFixed.decompose ht hx
  refine ⟨c,fun A B => ?_⟩
  rw [hc,WithLp.ofLp_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [PiLp.smul_apply,smul_eq_mul,split_e f,Equiv.apply_symm_apply]

theorem triple_e (hp : k + l = p) (ha : p + m = n)
    (π : Equiv.Perm (Fin t)) (w : Ix t n) :
    e (2^n) t π w =
      e (2^k) t π (from_left t hp ha w).1 *
      e (2^l) t π (from_left t hp ha w).2.1 *
      e (2^m) t π (from_left t hp ha w).2.2 := by
  rw [split_e (front ha),split_e (front hp)]
  rfl

variable {N R : ℕ}

def coordinates (t : ℕ) (f : Layout N n R) (hp : k + l = p) (ha : p + m = n) :
    Ix t N ≃ (Ix t k × Ix t l × Ix t m) × Ix t R :=
  (block t f).trans (Equiv.prodCongr (from_left t hp ha) (Equiv.refl _))

theorem supported (f : Layout N n R) (hp : k + l = p) (ha : p + m = n)
    (π : Equiv.Perm (Fin t)) (r z : Ix t R) :
    slice (block t f) z (WithLp.toLp 2 (fun w =>
        if (coordinates t f hp ha w).2 = r then
          e (2^k) t π (coordinates t f hp ha w).1.1 *
          e (2^l) t π (coordinates t f hp ha w).1.2.1 *
          e (2^m) t π (coordinates t f hp ha w).1.2.2 else 0)) ∈
      fixed (rep t (2^n)) := by
  suffices h : slice (block t f) z (WithLp.toLp 2 (fun w =>
        if (coordinates t f hp ha w).2 = r then
          e (2^k) t π (coordinates t f hp ha w).1.1 *
          e (2^l) t π (coordinates t f hp ha w).1.2.1 *
          e (2^m) t π (coordinates t f hp ha w).1.2.2 else 0)) =
      if z = r then e (2^n) t π else 0 by
    rw [h]
    split
    · exact DesignFixed.mem_fixed π
    · exact Submodule.zero_mem _
  apply PiLp.ext
  intro w
  rw [slice_apply]
  change (if (block t f ((block t f).symm (w,z))).2 = r then
      e (2^k) t π (from_left t hp ha (block t f ((block t f).symm (w,z))).1).1 *
      e (2^l) t π (from_left t hp ha (block t f ((block t f).symm (w,z))).1).2.1 *
      e (2^m) t π (from_left t hp ha (block t f ((block t f).symm (w,z))).1).2.2 else 0) = _
  rw [Equiv.apply_symm_apply]
  by_cases hz : z = r
  · simpa only [if_pos hz] using (triple_e hp ha π w).symm
  · simp [hz]

end FourierSchur.DesignTriple

end
end

-- Twist Edges
section

/-!
# Lemma F.2. Three edge comparisons

The distance b from the singular edges is chosen to go to zero faster
than the outer cutoffs change. Consequently the longitudinal errors and
the small transverse error vanish simultaneously.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistEdges

open Set Filter Topology
open FourierSchur.ConnectionCommute FourierSchur.Infinity
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistCommute
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear
open FourierSchur.TwistRectangle FourierSchur.TwistTransverse FourierSchur.TwistScale

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A} {F : A}
  {U : ℝ → ℝ → A}

theorem a_pos {t : ℝ} (ht : 4 ≤ t) : 0 < a t := by
  obtain ⟨hb,ha,_⟩ := bounds ht
  linarith

theorem small (hf : Phi X.value Y.value F)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (a t-b t)) (across X Y (a t)) (U t)) :
    Near (fun t => cut X Y (U t) (a t) (b t))
      (fun t => trim X.value Y.value F (a t)) := by
  have hp : ∀ᶠ t in atTop, 0 < b t ∧ 2*b t < a t :=
    (eventually_ge_atTop (4:ℝ)).mono fun _ ht => ⟨(bounds ht).1,(bounds ht).2.1⟩
  obtain ⟨V,hv,h⟩ := transverse hf hp ba_small
  refine Near.trans (Near.bound ?_ h.left (cost X+cost Y) ?_) h
  · filter_upwards [hu,hp] with t hU ht
    have hle : b t ≤ a t - b t := by linarith [ht.1,ht.2]
    exact trim_unit (value_skew X) (value_skew Y)
      (hU.seg (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)) _
  filter_upwards [hu,hv,hp] with t hU hV ht
  have hle : b t ≤ a t - b t := by linarith [ht.1,ht.2]
  rw [cut,trim_dist (value_skew X) (value_skew Y)]
  refine le_trans (hU.compare hV hle (C:=cost X+cost Y) ?_) ?_
  · intro y hy
    rw [across,model,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add
      (TwistSignal.remainder_bound X (ht.1.trans_le hy.1))
      (TwistSignal.remainder_bound Y (by linarith [hy.2,ht.1])))
  · exact mul_le_mul_of_nonneg_left (show a t-b t-b t ≤ a t by linarith [ht.1])
      (add_nonneg (nonneg X) (nonneg Y))

theorem longitudinal (hr : Balanced X Y Z) (hf : (combine Y Z).limit F)
    (hu : ∀ᶠ t in atTop, Flow (Icc (a t) (r t)) (along Y Z (b t)) (U t)) :
    Near (fun t => side X (U t) (a t) (r t) (b t))
      (fun t => frame (Y.b+Z.b) (r t) * F * star (frame (Y.value+Z.value) (a t))) := by
  obtain ⟨V,hv,h⟩ := TwistSplit.split hf a_small r_large
  simp only [value_add] at h
  refine Near.trans (Near.bound ?_ h.left (4*cost Y) ?_) h
  · filter_upwards [hu,eventually_ge_atTop (4:ℝ)] with t hU ht
    have hle := (bounds ht).2.2.1
    exact trim_unit (value_skew X) (value_skew X)
      (hU.seg (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)) _
  filter_upwards [hu,eventually_ge_atTop (4:ℝ)] with t hU ht
  have hle := (bounds ht).2.2.1
  have hX := frame_unitary _ (value_skew X) (b t)
  have hV := hv.restrict (show Icc (a t) (r t) ⊆ Ioi 0 from
    fun _ hx => (a_pos ht).trans_le hx.1)
  rw [side,trim,← conjugate_seg]
  refine le_trans ((hU.conjugate hX).compare hV hle ?_) (long Y ht)
  intro x hx
  have hc : Commute ((combine Y Z).coeff x) (frame X.value (b t)) :=
    ((hr.coeff x).smul_right _).exp_right
  rw [conjugate_distance hX hc,along,coeff_add,add_sub_add_right_eq_sub]
  exact shift Y ht hx

theorem short (hf : X.limit F)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    Near (fun t => seg (U t) (b t) t)
      (fun t => frame X.b t * F * star (frame X.value (b t))) := by
  obtain ⟨V,hv,h⟩ := TwistSplit.split (r:=fun t => t) hf b_small tendsto_id
  refine Near.trans (Near.bound ?_ h.left (2*cost Y) ?_) h
  · filter_upwards [hu,eventually_ge_atTop (4:ℝ)] with t hU ht
    obtain ⟨hb,_,_,hbt,hr⟩ := bounds ht
    exact hU.seg ⟨le_rfl,by linarith⟩ ⟨hbt,by linarith⟩
  filter_upwards [hu,eventually_ge_atTop (4:ℝ)] with t hU ht
  obtain ⟨hb,_,_,hbt,hr⟩ := bounds ht
  have h₁ := hU.restrict (show Icc (b t) t ⊆ Icc (b t) (r t-b t) from
    fun _ hx => ⟨hx.1,by linarith [hx.2]⟩)
  have h₂ := hv.restrict (show Icc (b t) t ⊆ Ioi 0 from fun _ hx => hb.trans_le hx.1)
  refine le_trans (h₁.compare h₂ hbt ?_) (TwistScale.short Y ht)
  intro x hx
  rw [across,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact (coeff_bound Y (by linarith [hx.2] : 0 < r t-x)).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith [hx.2])) (nonneg Y))

end FourierSchur.TwistEdges

end
end

-- Holomorphic Radial Base
section

/-! # Lemma F.4, logarithmic changes of variable for the regular evolution -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.HolomorphicRadialBase
open Set Connection ModeDecomposition HolomorphicGauge HolomorphicBoundary HolomorphicLimit

variable {A : Type*} [CStarAlgebra A] {K : ℝ} {H J N : A}

theorem Zone (H : A) : Z H 1 = Complex.I • H := by rw [Z,mul_one]

theorem Zlinear (H : A) (z : ℂ) : Z H z = z • Z H 1 := by
  rw [Zone,Z,smul_smul,mul_comm]

theorem Zres (H : A) (h : ℝ) : residue h H = - Z H h := by
  rw [residue,Z,← Complex.coe_smul,smul_smul,neg_mul,neg_smul]

theorem Zskew (hH : IsSelfAdjoint H) (h : ℝ) : star (Z H h) = -Z H h := by
  have h' := residue_skew h hH
  rwa [Zres,star_neg,neg_inj] at h'

theorem radial [Nontrivial A] (hK : 2 ≤ K) (G : ℝ → ℂ → A)
    (hC : ContinuousOn (fun s => G s 1) (Ici 0))
    (hb : ∀ s ≥ 0, ‖G s 1‖ ≤ 3*K)
    (hl : ∀ s z, G s z = z • G s 1)
    (hg : ∀ s > 0, ∀ h : ℝ, star (G s h) = -G s h) :
    ∃ U : ℝ → ℂ → A, Radial K G U ∧
      ∀ (h : ℝ) (V : ℝ → A), V 0 = 1 →
        (∀ s ≥ 0, HasDerivAt V (G s h * V s) s) → ∀ s > 0, U s h = V s := by
  obtain ⟨U,h0,hd,hc,hu,hn⟩ := HolomorphicFlow.flow _ hC (by linarith : 0 ≤ 3*K) hb
  have hu' (s : ℝ) (hs : 0 < s) (z : ℂ) :
      HasDerivAt (fun r => U r z) (G s z * U s z) s := by
    rw [hl]
    exact hu s hs z
  have huR (h : ℝ) (s : ℝ) (hs : 0 < s) : U s h ∈ unitary A :=
    HolomorphicBoundary.unit (G:=fun r => G r h) (fun r hr => hg r hr h)
      (fun r hr => hu' r hr h) (hc h) (h0 h) s hs.le
  refine ⟨U,⟨fun s hs => (hd s hs.le).differentiableOn,fun s hs z _ => hu' s hs z,?_,
    fun s hs h _ => huR h s hs⟩,?_⟩
  · intro s hs z hz
    refine (hn s hs.le z).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ hs.le
    have h := mul_le_mul_of_nonneg_right (omega_norm hK hz) (by linarith : 0 ≤ 3*K)
    linarith
  · intro h V hv₀ hv s hs
    exact HolomorphicBoundary.unique (G:=fun r => G r h)
      (fun r hr => hg r hr h) (fun r hr => hu' r hr h) (fun r hr => hv r hr.le)
      (hc h) (fun r hr => (hv r hr).continuousAt.continuousWithinAt)
      (h0 h) hv₀ s hs.le

def time (s : ℝ) : ℝ := Real.exp (-s) / 2

def ratio (s : ℝ) : ℝ := Real.exp (-s) / (1 - (1/2:ℝ)*Real.exp (-s))

def left (H J : A) (s : ℝ) (z : ℂ) : A :=
  -Z (-H) z + ratio s • ((-1/2:ℝ) • Z J z)

theorem time_mem {s : ℝ} (hs : 0 ≤ s) : time s ∈ Ioo (0:ℝ) 1 := by
  have hm := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  unfold time
  exact ⟨by positivity, by linarith⟩

theorem ratio_pos {s : ℝ} (hs : 0 ≤ s) : 0 < 1 - (1/2:ℝ)*Real.exp (-s) := by
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)]

theorem ratio_continuous : ContinuousOn ratio (Ici 0) := by
  unfold ratio
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  exact fun _ hs => (ratio_pos hs).ne'

theorem ratio_bound {s : ℝ} (hs : 0 ≤ s) : ‖ratio s‖ ≤ 2 := by
  unfold ratio
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (Real.exp_pos _) (ratio_pos hs)),
    div_le_iff₀ (ratio_pos hs)]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)]

theorem left_form (H J : A) (s : ℝ) (z : ℂ) :
    left H J s z = Z H z + (ratio s * (-1/2:ℝ)) • Z J z := by
  rw [left,smul_smul]
  simp only [Z,smul_neg,neg_neg]

theorem left_continuous (H J : A) : ContinuousOn (fun s => left H J s 1) (Ici 0) := by
  exact continuousOn_const.add (ratio_continuous.smul continuousOn_const)

theorem left_bound (hH : ‖H‖ ≤ K) (hJ : ‖J‖ ≤ K)
    (s : ℝ) (hs : 0 ≤ s) : ‖left H J s 1‖ ≤ 3*K := by
  rw [left_form]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_mul,Znorm,Znorm,norm_one,one_mul,one_mul]
  have h := mul_le_mul_of_nonneg_right (ratio_bound hs) (norm_nonneg (-1/2:ℝ))
  have hh : ‖ratio s‖ * ‖(-1/2:ℝ)‖ ≤ 1 := h.trans (by norm_num)
  have hk := (norm_nonneg J).trans hJ
  exact (add_le_add hH ((mul_le_of_le_one_left (norm_nonneg _) hh).trans hJ)).trans
    (show K + K ≤ 3*K by linarith)

theorem left_linear (H J : A) (s : ℝ) (z : ℂ) : left H J s z = z • left H J s 1 := by
  rw [left_form,left_form,Zlinear H z,Zlinear J z,smul_add,
    smul_comm z (ratio s * (-1/2:ℝ))]

theorem left_skew (hH : IsSelfAdjoint H) (hJ : IsSelfAdjoint J) (s h : ℝ) :
    star (left H J s h) = -left H J s h := by
  rw [left_form,star_add,star_smul,Zskew hH,Zskew hJ,smul_neg,neg_add]
  simp only [star_trivial]

theorem time_deriv (s : ℝ) : HasDerivAt time (-time s) s := by
  refine ((((hasDerivAt_id' s).neg).exp).div_const 2).congr_deriv ?_
  simp [time,neg_div]

theorem left_pull (H J : A) (s h : ℝ) (hs : 0 ≤ s) :
    (-time s) • (Connection.phi (residue h H) (residue h J) (time s)) =
      left H J s h := by
  have h₁ : (-time s) * (time s)⁻¹ = -1 := by
    rw [neg_mul,mul_inv_cancel₀ (time_mem hs).1.ne']
  have h₂ : -((-time s) * (time s-1)⁻¹) = ratio s * (-1/2) := by
    unfold time ratio
    rw [show Real.exp (-s) / 2 - 1 = -(1 - (1/2:ℝ)*Real.exp (-s)) by ring,inv_neg]
    ring
  rw [Connection.phi,Zres,Zres,smul_add,smul_smul,smul_smul,h₁,neg_one_smul,neg_neg,
    smul_neg,← neg_smul,h₂,left_form]

/-! Both logarithmic charts for the half-line connection. -/
def turn (H N : A) (x : ℝ) (z : ℂ) : A :=
  rotation N x * Z H z * rotation N (-x)

def inside (H N : A) (s : ℝ) (z : ℂ) : A := turn H N (Real.exp (-s)) z

def outside (H N : A) (s : ℝ) (z : ℂ) : A := -turn H N (Real.exp s) z

def gauged (H N : A) (s : ℝ) (z : ℂ) : A :=
  -Z (-H) z + (Real.exp (-s) / (1 - (0:ℝ)*Real.exp (-s))) • (Complex.I • N)

theorem turn_cont (H N : A) : Continuous (fun x => turn H N x 1) :=
  ((rotation_continuous N).mul continuous_const).mul
    ((rotation_continuous N).comp continuous_id.neg)

theorem turn_bound (hN : IsSelfAdjoint N) (hnH : ‖H‖ ≤ K) (x : ℝ) :
    ‖turn H N x 1‖ ≤ 3*K := by
  rw [turn,turn_norm hN,Znorm,norm_one,one_mul]
  linarith [norm_nonneg H]

theorem turn_linear (H N : A) (x : ℝ) (z : ℂ) :
    turn H N x z = z • turn H N x 1 := by
  rw [turn,turn,Zlinear H z,mul_smul_comm,smul_mul_assoc]

theorem turn_real (hH : IsSelfAdjoint H) (hN : IsSelfAdjoint N) (x h : ℝ) :
    star (turn H N x h) = -turn H N x h :=
  turn_skew hN _ (Zskew hH h) _

theorem inside_exists [Nontrivial A] (hK : 2 ≤ K) (hH : IsSelfAdjoint H)
    (hN : IsSelfAdjoint N) (hnH : ‖H‖ ≤ K) :
    ∃ U : ℝ → ℂ → A, Radial K (inside H N) U ∧
      ∀ (h : ℝ) (V : ℝ → A), V 0 = 1 →
        (∀ s ≥ 0, HasDerivAt V (inside H N s h * V s) s) → ∀ s > 0, U s h = V s := by
  exact radial hK (inside H N) ((turn_cont H N).comp (Real.continuous_exp.comp continuous_id.neg)).continuousOn
    (fun _ _ => turn_bound hN hnH _) (fun _ z => turn_linear H N _ z)
    (fun _ _ h => turn_real hH hN _ h)

theorem outside_exists [Nontrivial A] (hK : 2 ≤ K) (hH : IsSelfAdjoint H)
    (hN : IsSelfAdjoint N) (hnH : ‖H‖ ≤ K) :
    ∃ U : ℝ → ℂ → A, Radial K (outside H N) U ∧
      ∀ (h : ℝ) (V : ℝ → A), V 0 = 1 →
        (∀ s ≥ 0, HasDerivAt V (outside H N s h * V s) s) → ∀ s > 0, U s h = V s := by
  refine radial hK (outside H N) ((turn_cont H N).comp Real.continuous_exp).neg.continuousOn ?_ ?_ ?_
  · intro s _
    rw [outside,norm_neg]
    exact turn_bound hN hnH _
  · intro s z
    rw [outside,outside,turn_linear H N _ z,smul_neg]
  · intro s _ h
    rw [outside,star_neg,turn_real hH hN]

theorem derivative_neg_exp (s : ℝ) :
    HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := by
  simpa only [mul_neg_one] using ((hasDerivAt_id' s).fun_neg).exp

theorem pull_inside {h : ℝ} {V : ℝ → A}
    (hd : ∀ t > (0:ℝ), HasDerivAt V
      (t⁻¹ • (rotation N t * residue h H * rotation N (-t) * V t)) t)
    (s : ℝ) : HasDerivAt (fun r => V (Real.exp (-r)))
      (inside H N s h * V (Real.exp (-s))) s := by
  refine ((hd _ (Real.exp_pos (-s))).scomp (h:=fun r => Real.exp (-r)) s
    (derivative_neg_exp s)).congr_deriv ?_
  rw [smul_smul,neg_mul,mul_inv_cancel₀ (Real.exp_pos _).ne',neg_one_smul,
    Zres,mul_neg,neg_mul,neg_mul,neg_neg]
  rfl

theorem pull_outside {h : ℝ} {V : ℝ → A}
    (hd : ∀ t > (0:ℝ), HasDerivAt V
      (t⁻¹ • (rotation N t * residue h H * rotation N (-t) * V t)) t)
    (s : ℝ) : HasDerivAt (fun r => V (Real.exp r))
      (outside H N s h * V (Real.exp s)) s := by
  refine ((hd _ (Real.exp_pos s)).scomp s (Real.hasDerivAt_exp s)).congr_deriv ?_
  rw [smul_smul,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul,
    Zres,mul_neg,neg_mul,outside,turn]

def frame (N : A) (s : ℝ) : A := rotation N (-Real.exp (-s))

theorem frame_deriv (N : A) (s : ℝ) :
    HasDerivAt (frame N) (Real.exp (-s) • ((Complex.I • N) * frame N s)) s := by
  refine ((rotation_left N _).scomp (h:=fun r => -Real.exp (-r)) s
    (derivative_neg_exp s).fun_neg).congr_deriv ?_
  rw [neg_neg]
  rfl

theorem frame_cancel (hN : IsSelfAdjoint N) (H : A) (s : ℝ) (z : ℂ) :
    frame N s * inside H N s z = Z H z * frame N s := by
  rw [inside,turn,frame,← mul_assoc,← mul_assoc,rotation_inv hN,one_mul]

theorem frame_ode (hN : IsSelfAdjoint N) (H : A) {V : ℝ → A} (s : ℝ) (z : ℂ)
    (hV : HasDerivAt V (inside H N s z * V s) s) :
    HasDerivAt (fun t => frame N t * V t)
      (gauged H N s z * (frame N s * V s)) s := by
  refine ((frame_deriv N s).mul hV).congr_deriv ?_
  have he : -Z (-H) z = Z H z := by rw [Z,Z,smul_neg,neg_neg]
  rw [gauged,he,zero_mul,sub_zero,div_one,add_mul,
    ← mul_assoc (frame N s),frame_cancel hN,add_comm]
  simp only [smul_mul_assoc,mul_assoc]

theorem frame_radial {V : ℝ → ℂ → A} (hN : IsSelfAdjoint N)
    (hV : Radial K (inside H N) V) :
    Radial K (gauged H N) (fun s z => frame N s * V s z) := by
  constructor
  · intro s hs
    exact (hV.diff s hs).const_mul (frame N s)
  · intro s hs z hz
    exact frame_ode hN H s z (hV.ode s hs z hz)
  · intro s hs z hz
    rw [frame,CStarRing.norm_mem_unitary_mul _ (rotation_unitary N hN (-Real.exp (-s)))]
    exact hV.bound s hs z hz
  · intro s hs h hh
    exact (unitary A).mul_mem (rotation_unitary N hN _) (hV.unit s hs h hh)

end FourierSchur.HolomorphicRadialBase

end
end

-- Holomorphic Budget
section

/-! # Lemma F.4. Bounding a step in the expansion at infinity -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicBudget

open FourierSchur.HolomorphicSeries FourierSchur.HolomorphicGauge
open FourierSchur.HolomorphicResolvent FourierSchur.Transport

def cap (K : ℝ) (p : ℕ) (a : ℝ) := Real.exp (a*K) * majorant K p

variable {K a b t : ℝ} {p : ℕ}

theorem base (h : t ≤ majorant K p) : t ≤ cap K p 0 := by simpa [cap] using h

theorem step {u : ℝ} (h : u ≤ Real.exp (a*K) * t) (ht : t ≤ cap K p b) :
    u ≤ cap K p (a+b) := by
  rw [cap,add_mul,Real.exp_add,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)

theorem mono (hK : 2 ≤ K) (hab : a ≤ b) : cap K p a ≤ cap K p b := by
  rw [cap,cap]
  have := majorant_pos K p
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (by linarith))) this.le

theorem finish (hK : 2 ≤ K) (ha : a ≤ 50) : cap K p a ≤ majorant K (p+1) := by
  rw [majorant_succ]
  exact mono hK ha

theorem two (hK : 2 ≤ K) : 2 ≤ Real.exp K := by linarith [Real.add_one_le_exp K]

theorem twenty_one (hK : 2 ≤ K) : 21*K ≤ Real.exp (6*K) := by
  rw [show 6*K = 3*K + 3*K by ring,Real.exp_add]
  have h : 0 ≤ 3*K+1 := by linarith
  have ht := Real.add_one_le_exp (3*K)
  nlinarith [mul_self_le_mul_self h ht]

theorem combine (hK : 2 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cap K p a + cap K p b ≤ cap K p (1+(a+b)) := by
  have h : 0 < cap K p (a+b) := mul_pos (Real.exp_pos _) (majorant_pos _ _)
  have hl : cap K p a + cap K p b ≤ 2 * cap K p (a+b) := by
    rw [two_mul]
    exact add_le_add (mono hK (by linarith)) (mono hK (by linarith))
  refine step (hl.trans ?_) le_rfl
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (two hK) h.le

variable {A : Type*} [CStarAlgebra A] {B H X Y : A}

theorem cap_add (hK : 2 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ‖X‖ ≤ cap K p a) (hy : ‖Y‖ ≤ cap K p b) :
    ‖X+Y‖ ≤ cap K p (1+(a+b)) :=
  (norm_add_le _ _).trans ((add_le_add hx hy).trans (combine hK ha hb))

theorem cap_sub (hK : 2 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ‖X‖ ≤ cap K p a) (hy : ‖Y‖ ≤ cap K p b) :
    ‖X-Y‖ ≤ cap K p (1+(a+b)) :=
  (norm_sub_le _ _).trans ((add_le_add hx hy).trans (combine hK ha hb))

def source (B H : A) (j : ℝ) (z : ℂ) (X : A) := j • X - Z B z * X + X * Z H z

theorem source_bound (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K)
    {z : ℂ} (hz : z ∈ Ω K) (hp : p+1 ≤ order K) (X : A) :
    ‖source B H (p+1:ℕ) z X‖ ≤ Real.exp (6*K)*‖X‖ := by
  have h : ((p+1:ℕ):ℝ) ≤ 17*K :=
    (show ((p+1:ℕ):ℝ) ≤ (order K : ℝ) by exact_mod_cast hp).trans (order_upper hK)
  apply (norm_add_le _ _).trans
  refine (add_le_add ((norm_sub_le _ _).trans
    (add_le_add le_rfl ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (Zbound hK hb hz) (norm_nonneg X)))))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (Zbound hK hh hz) (norm_nonneg X)))).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (show ((p+1:ℕ):ℝ)+4*K ≤ Real.exp (6*K) by
    linarith [twenty_one hK]) (norm_nonneg X)]

theorem cap_solve [FiniteDimensional ℂ A] (hK : 2 ≤ K) (hB : IsSelfAdjoint B) (hb : ‖B‖ ≤ K)
    {z : ℂ} (hz : z ∈ Ω K) (hx : ‖X‖ ≤ cap K p a) :
    ‖solve B (p+1:ℕ) z X‖ ≤ cap K p (1+a) := by
  apply step _ hx
  rw [one_mul]
  exact (solve_le hK hB hb p hz X).trans
    (mul_le_mul_of_nonneg_right (two hK) (norm_nonneg X))

end FourierSchur.HolomorphicBudget

end
end

-- Holomorphic Finite
section

/-!
# Lemma F.4. The finite regular singular endpoint

A finite recursion in q = exp(−s) suffices even for the finite pole.
The left frame is corrected by the coefficients of the inverse Frobenius
series.  The exact defect at each step remains a single rational term.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicFinite

open Set Filter Topology
open FourierSchur.Transport (Ω)
open FourierSchur.HolomorphicGauge FourierSchur.HolomorphicLimit
open FourierSchur.HolomorphicSeries FourierSchur.HolomorphicResolvent

def factor (r s : ℝ) : ℝ := Real.exp (-s) / (1-r*Real.exp (-s))

variable {K r s : ℝ} {A : Type*} [CStarAlgebra A] {B : A} {Y : ℂ → A}

theorem denom (hr : r ∈ Icc (0:ℝ) (1/2)) (hs : 0 < s) :
    1/2 ≤ 1 - r*Real.exp (-s) := by
  nlinarith [hr.1,hr.2,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)]

theorem factor_bound (hr : r ∈ Icc (0:ℝ) (1/2)) (hs : 0 < s) :
    |factor r s| ≤ 2 := by
  have h : 0 < 1-r*Real.exp (-s) := by linarith [denom hr hs]
  rw [factor,abs_of_pos (div_pos (Real.exp_pos _) h),div_le_iff₀ h]
  linarith [denom hr hs,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)]

theorem factor_identity (hr : r ∈ Icc (0:ℝ) (1/2)) (hs : 0 < s) (p : ℕ) :
    weight p s * factor r s = weight (p+1) s + weight (p+1) s * factor r s * r := by
  have h : 0 < 1-r*Real.exp (-s) := by linarith [denom hr hs]
  have hv : factor r s * (1-r*Real.exp (-s)) = Real.exp (-s) :=
    div_mul_cancel₀ _ h.ne'
  rw [weight_succ]
  linear_combination weight p s * hv

theorem pencil_neg (B : A) (j : ℝ) (z : ℂ) (X : A) :
    pencil (-B) j z X = j • X - Z B z * X + X * Z B z := by
  rw [pencil_apply,ad_apply,Complex.coe_smul,Z,smul_mul_assoc,mul_smul_comm,
    neg_mul,mul_neg,smul_sub,smul_neg,smul_neg]
  abel

theorem cancellation (a b c j r : ℝ) (S T R X Y : A) (hc : a = b+b*c*r)
    (he : j • T - X*T + T*X = S) :
    (a • S - X*R - R*(-X+c • Y)) + (b * -j) • T =
    (b*c) • (r • S + T*Y) - X*(R+b • T) - (R+b • T)*(-X+c • Y) := by
  rw [hc,← he]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,mul_neg]
  module

def field (B : A) (r : ℝ) (Y : ℂ → A) (s : ℝ) (z : ℂ) : A :=
  -Z B z + factor r s • Y z

structure Partial (K : ℝ) (B : A) (r : ℝ) (Y : ℂ → A) (p : ℕ)
    (S : ℂ → A) (R : ℝ → ℂ → A) : Prop where
  sd : DifferentiableOn ℂ S (Ω K)
  sb : ∀ z ∈ Ω K, ‖S z‖ ≤ majorant K p
  diff : ∀ s > 0, DifferentiableOn ℂ (R s) (Ω K)
  start : ∀ z ∈ Ω K, ‖R 1 z‖ ≤ majorant K p
  residual : ∀ s > 0, ∀ z ∈ Ω K,
    HasDerivAt (fun t => R t z) ((weight p s * factor r s) • S z -
      Z B z * R s z - R s z * field B r Y s z) s
  vanish : ∀ z ∈ Ω K, Tendsto (fun s => R s z) atTop (𝓝 1)

theorem init [Nontrivial A] (hK : 2 ≤ K) (B : A) (r : ℝ) (hd : DifferentiableOn ℂ Y (Ω K))
    (hb : ∀ z ∈ Ω K, ‖Y z‖ ≤ 2*K) :
    Partial K B r Y 0 Y (fun _ _ => 1) := by
  refine ⟨hd,fun z hz => (hb z hz).trans (by linarith [majorant_zero hK]),
    fun _ _ => differentiableOn_const _,fun z hz => ?_,fun s hs z hz => ?_,
    fun _ _ => tendsto_const_nhds⟩
  · rw [norm_one]
    linarith [majorant_zero hK]
  · refine (hasDerivAt_const s (1:A)).congr_deriv ?_
    rw [weight_zero,one_mul,mul_one,one_mul,field]
    abel

theorem source_bound {p : ℕ} (hK : 2 ≤ K) (hr : r ∈ Icc (0:ℝ) (1/2)) {S T Y : A}
    (hs : ‖S‖ ≤ majorant K p) (ht : ‖T‖ ≤ 2*majorant K p) (hy : ‖Y‖ ≤ 2*K) :
    ‖r • S + T*Y‖ ≤ majorant K (p+1) := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg hr.1,majorant_succ]
  have hm := majorant_pos K p
  refine (add_le_add (mul_le_mul (show r ≤ 1 by linarith [hr.2]) hs (norm_nonneg _) one_pos.le)
    ((norm_mul_le _ _).trans (mul_le_mul ht hy (norm_nonneg _) (by positivity)))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (50*K)) hm.le,
    mul_nonneg (by linarith : 0 ≤ K) hm.le]

theorem start_bound {p : ℕ} (hK : 2 ≤ K) {R T : A}
    (hs : ‖R‖ ≤ majorant K p) (ht : ‖T‖ ≤ 2*majorant K p) :
    ‖R + weight (p+1) 1 • T‖ ≤ majorant K (p+1) := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (weight_pos _ _).le,majorant_succ]
  refine (add_le_add hs (mul_le_mul (weight_le _ one_pos.le) ht (norm_nonneg _) one_pos.le)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right
    (show 3 ≤ Real.exp (50*K) by linarith [Real.add_one_le_exp (50*K)]) (majorant_pos K p).le]

variable [Nontrivial A] [FiniteDimensional ℂ A]

theorem construct (hK : 2 ≤ K) (hr : r ∈ Icc (0:ℝ) (1/2))
    (hB : IsSelfAdjoint B) (hn : ‖B‖ ≤ K) (hd : DifferentiableOn ℂ Y (Ω K))
    (hb : ∀ z ∈ Ω K, ‖Y z‖ ≤ 2*K) (p : ℕ) :
    ∃ S R, Partial K B r Y p S R := by
  induction p with
  | zero => exact ⟨_,_,init hK B r hd hb⟩
  | succ p ih =>
    obtain ⟨S,R,ih⟩ := ih
    let T := fun z => solve (-B) (p+1:ℕ) z (S z)
    have hnn : ‖-B‖ ≤ K := by rwa [norm_neg]
    have hk : 0 < K := by linarith
    have htd : DifferentiableOn ℂ T (Ω K) :=
      (solve_diff hk hB.neg hnn (pencil_succ p)).clm_apply ih.sd
    have htb (z : ℂ) (hz : z ∈ Ω K) : ‖T z‖ ≤ 2*majorant K p :=
      (solve_le hK hB.neg hnn p hz (S z)).trans
        (mul_le_mul_of_nonneg_left (ih.sb z hz) (by norm_num))
    refine ⟨fun z => r • S z + T z * Y z,fun s z => R s z + weight (p+1) s • T z,
      (ih.sd.const_smul r).add (htd.mul hd),
      fun z hz => source_bound hK hr (ih.sb z hz) (htb z hz) (hb z hz),
      fun s hs => (ih.diff s hs).add (htd.const_smul _),
      fun z hz => start_bound hK (ih.start z hz) (htb z hz),?_,?_⟩
    · intro s hs z hz
      have he := solves hk hB.neg hnn (pencil_succ p) hz (S z)
      rw [pencil_neg] at he
      refine ((ih.residual s hs z hz).add ((weight_deriv (p+1) s).smul_const (T z))).congr_deriv ?_
      exact cancellation _ _ _ _ r _ (T z) (R s z) (Z B z) (Y z) (factor_identity hr hs p) he
    · intro z hz
      simpa only [zero_smul,add_zero] using (ih.vanish z hz).add
        ((weight_limit p).smul (tendsto_const_nhds (x:=T z)))

theorem expansion (hK : 2 ≤ K) (hr : r ∈ Icc (0:ℝ) (1/2))
    (hB : IsSelfAdjoint B) (hn : ‖B‖ ≤ K) (hd : DifferentiableOn ℂ Y (Ω K))
    (hb : ∀ z ∈ Ω K, ‖Y z‖ ≤ 2*K) :
    ∃ R, Expansion K (budget K) B (field B r Y) R := by
  obtain ⟨S,R,ih⟩ := construct hK hr hB hn hd hb (order K)
  refine ⟨R,ih.diff,fun z hz => (ih.start z hz).trans ?_,?_,ih.vanish⟩
  · linarith [majorant_final hK, majorant_pos K (order K)]
  intro s hs z hz
  refine ⟨_,ih.residual s hs z hz,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos _ _),mul_assoc]
  apply le_trans _ (weight_final hK hs.le)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (factor_bound hr hs) (ih.sb z hz) (norm_nonneg _) (by norm_num)) (weight_pos _ _).le

end FourierSchur.HolomorphicFinite

end
end

-- C Two Det Bound
section

/-! C.2. Bounds sufficient for signed recovery after a modular circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.CTwoDet
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {w r k : ℕ}

def block (r w : ℕ) := w+2*r+5

def limit (r w k : ℕ) : ℤ := 2^(k*block r w)

def prodLimit (r w k : ℕ) : ℤ := r * (limit r w k * 2^w)

theorem limit_pos (r w k : ℕ) : 0 < limit r w k := by unfold limit; positivity

theorem limit_step (r w k : ℕ) :
    2 * (r:ℤ) * prodLimit r w k ≤ limit r w (k+1) := by
  have hr : (r:ℤ) ≤ (2:ℤ)^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  have hx := limit_pos r w k
  unfold prodLimit
  calc
    _ ≤ 2 * (2:ℤ)^r * (2^r * (limit r w k * 2^w)) := by gcongr
    _ = 2^(k*block r w + (w+2*r+1)) := by
      unfold limit
      rw [pow_add, pow_add, pow_add, two_mul r, pow_add (2:ℤ) r r, pow_one]
      ring
    _ ≤ limit r w (k+1) := by
      unfold limit
      apply pow_le_pow_right₀ (by norm_num)
      rw [Nat.succ_mul k (block r w)]
      unfold block
      omega

theorem limit_exact (h : k ≤ r+1) : limit r w k < (2:ℤ)^(digits r w - 1) := by
  unfold limit digits block
  apply pow_lt_pow_right₀ (by decide)
  have := Nat.mul_le_mul_right (w+2*r+5) h
  omega

theorem limit_scaled (r w k : ℕ) :
    (r:ℤ)*limit r w k ≤ limit r w (k+1) := by
  have hr : (r:ℤ) ≤ (2:ℤ)^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  refine (mul_le_mul_of_nonneg_right hr (limit_pos _ _ _).le).trans ?_
  unfold limit
  rw [← pow_add,Nat.succ_mul]
  apply pow_le_pow_right₀ (by decide)
  unfold block
  omega

omit [DecidableEq ι] in
theorem trace_size {X : Matrix ι ι ℤ} {D : ℤ} (h : ∀ i j, |X i j| ≤ D) :
    |X.trace| ≤ (Fintype.card ι:ℤ) * D := by
  rw [Matrix.trace]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => D)
    (fun i _ => h i i)).trans ?_)
  simp

omit [DecidableEq ι] in
theorem prod_size (M : Words ι w) {X : Matrix ι ι ℤ}
    (h : ∀ i j, |X i j| ≤ limit (Fintype.card ι) w k) (i j : ι) :
    |(X * decode M) i j| ≤ prodLimit (Fintype.card ι) w k := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => limit (Fintype.card ι) w k * 2^w) ?_).trans ?_
  · intro l _
    rw [abs_mul]
    exact mul_le_mul (h i l) (ElementaryBits.abs_word (M l j)) (abs_nonneg _) (limit_pos _ _ _).le
  simp [prodLimit]

theorem recur_size (M : Words ι w) (hk : k ≤ Fintype.card ι) (i j : ι) :
    |recur (decode M) k i j| ≤ limit (Fintype.card ι) w k := by
  induction k generalizing i j with
  | zero => by_cases h : i = j <;> simp [recur,limit,Matrix.one_apply,h]
  | succ k ih =>
    let r := Fintype.card ι
    have h := prod_size M (ih (by omega))
    have ht := trace_size h
    have ho : |(1 : Matrix ι ι ℤ) i j| ≤ 1 := by
      by_cases he : i = j <;> simp [Matrix.one_apply,he]
    rw [recur,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (k:ℤ)+1 by positivity)]
    refine (add_le_add
      ((mul_le_of_le_one_right (abs_nonneg _) ho).trans ht)
      (mul_le_mul (show (k:ℤ)+1 ≤ (r:ℤ) by exact_mod_cast hk)
        (h i j) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_
    rw [← two_mul,← mul_assoc]
    exact limit_step _ _ _

theorem numerator_size (M : Words ι w) (i j : ι) :
    |numerator (decode M) i j| < (2:ℤ)^(digits (Fintype.card ι) w-1) := by
  rw [numerator,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left
    (recur_size M (Nat.sub_le _ 1) i j) (Nat.cast_nonneg _)).trans (limit_scaled _ _ _)) ?_
  exact limit_exact (by omega)

theorem denominator_size (M : Words ι w) :
    |denominator (decode M)| < (2:ℤ)^(digits (Fintype.card ι) w-1) := by
  unfold denominator
  split
  · rw [abs_one]
    exact one_lt_pow₀ (by decide) (by unfold digits; omega)
  · have h := trace_size (prod_size M (recur_size M (Nat.sub_le _ 1)))
    have h' := h.trans (show _ ≤ 2 * (Fintype.card ι:ℤ) *
      prodLimit (Fintype.card ι) w (Fintype.card ι - 1) by
        rw [mul_assoc]
        exact le_trans (le_refl _) (le_mul_of_one_le_left ((abs_nonneg _).trans h) (by norm_num)))
    exact lt_of_le_of_lt (h'.trans (limit_step _ _ _)) (limit_exact (by omega))

theorem recover (M : Words ι w) :
    decode (compute M).1 = numerator (decode M) ∧
    (compute M).2.toInt = denominator (decode M) := by
  constructor
  · ext i j
    exact ElementaryBits.exact_cast (by unfold digits; omega) (numerator_size M i j)
  · exact ElementaryBits.exact_cast (by unfold digits; omega) (denominator_size M)

end FourierSchur.CTwoDet

end
end

-- Elementary Arithmetic
section

/-! # A.2. Exact dyadic arithmetic and shortening an output register -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ElementaryArithmetic
open FourierSchur.BitCircuit FourierSchur.ElementaryBits FourierSchur.ElementaryFixed
open FourierSchur.Model FourierSchur.FanInTwo FourierSchur.NandCompiler

variable {w : ℕ}

def decode (d : ℕ) (x : BitVec w) : ℝ := (x.toInt:ℝ)/2^d

def plus (z : BitVec w × BitVec w) : BitVec (w+3) :=
  z.1.signExtend (w+3) + z.2.signExtend (w+3)

def minus (z : BitVec w × BitVec w) : BitVec (w+3) :=
  z.1.signExtend (w+3) - z.2.signExtend (w+3)

def times (z : BitVec w × BitVec w) : BitVec (2*w+2) :=
  z.1.signExtend (2*w+2) * z.2.signExtend (2*w+2)

theorem plus_cost (hw : 1 ≤ w) :
    HasCost (plus (w:=w)) (8*(w+4)^2) := by
  exact ((BitArithmetic.add (w+3)).comp (((HasCost.fst _ _).signExtend hw).pair
    ((HasCost.snd _ _).signExtend hw))).mono (by apply le_of_eq; ring)

theorem minus_cost (hw : 1 ≤ w) :
    HasCost (minus (w:=w)) (2+16*(w+4)^3+8*(w+4)^2) := by
  exact ((subtract (w+3)).comp (((HasCost.fst _ _).signExtend hw).pair
    ((HasCost.snd _ _).signExtend hw))).mono (by apply le_of_eq; ring)

theorem times_cost (hw : 1 ≤ w) :
    HasCost (times (w:=w)) (16*(2*w+3)^3) := by
  exact ((BitArithmetic.mul (2*w+2)).comp (((HasCost.fst _ _).signExtend hw).pair
    ((HasCost.snd _ _).signExtend hw))).mono (by apply le_of_eq; ring)

theorem plus_exact (d : ℕ) (x y : BitVec w) :
    decode d (plus (x,y)) = decode d x + decode d y := by
  have h₁ : |x.toInt+y.toInt| < 2^(w+3-1) := by
    rw [show w+3-1 = w+2 by omega, pow_add]
    linarith [abs_add_le x.toInt y.toInt, abs_word x, abs_word y,
      show 0 < (2:ℤ)^w by positivity]
  simp only [decode, plus, BitVec.signExtend, ← BitVec.ofInt_add,
    exact_cast (by omega) h₁, Int.cast_add, add_div]

theorem minus_exact (d : ℕ) (x y : BitVec w) :
    decode d (minus (x,y)) = decode d x - decode d y := by
  have h₁ : |x.toInt + -y.toInt| < 2^(w+3-1) := by
    rw [show w+3-1 = w+2 by omega, pow_add, ← sub_eq_add_neg]
    linarith [abs_sub x.toInt y.toInt, abs_word x, abs_word y,
      show 0 < (2:ℤ)^w by positivity]
  simp only [decode, minus, BitVec.signExtend, ← BitVec.ofInt_neg,
    ← BitVec.ofInt_add, exact_cast (by omega) h₁, Int.cast_add, Int.cast_neg, add_div, neg_div,
    sub_eq_add_neg]

theorem times_exact (d e : ℕ) (x y : BitVec w) :
    decode (d+e) (times (x,y)) = decode d x * decode e y := by
  simp only [decode, times, signed_mul, Int.cast_mul, pow_add, div_mul_div_comm]

def shorten (b r : ℕ) (x : W b) : W r :=
  BitVec.ofInt _ ⌊(x.toInt:ℝ)/2^(b-r)⌋

theorem shorten_cost (b r : ℕ) : HasCost (shorten b r) 0 :=
  shave_cost _ _ _ (by omega)

theorem shorten_error {b p q : ℕ} (h : p+q+1 ≤ b) {x : W b} {y : ℝ}
    (hy : |y| ≤ 2^q) (he : |val x - y| ≤ ((2:ℝ)^(p+1))⁻¹) :
    |val (shorten b (p+q+1) x)-y| ≤ ((2:ℝ)^p)⁻¹ := by
  let r := p+q+1
  have hb : (2:ℝ)^b = 2^(b-r)*2^r := by
    rw [← pow_add, Nat.sub_add_cancel (show r ≤ b from h)]
  have hc : shorten b r x = quant r (val x) := by
    rw [shorten, quant, val, hb]
    congr 2
    field_simp
  have hz : (2:ℝ)^q ≤ 2^r := pow_le_pow_right₀ (by norm_num) (by unfold r; omega)
  have hi : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  have hn : 1 ≤ (2:ℝ)^(p+1) := one_le_pow₀ (by norm_num)
  have hx : |val x| ≤ 2*2^r := by
    linarith [abs_sub_abs_le_abs_sub (val x) y, inv_le_one_of_one_le₀ hn]
  have hd : ((2:ℝ)^r)⁻¹ ≤ ((2:ℝ)^(p+1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold r; omega))
  rw [hc]
  refine (abs_sub_le _ (val x) _).trans ((add_le_add ((val_quant' r hx).trans hd) he).trans_eq ?_)
  rw [pow_succ]
  field_simp
  ring

end FourierSchur.ElementaryArithmetic

end
end

-- Elementary Functions
section

/-! # A.2. Boolean circuits for exp, sin, cos, atan and positive logarithm

Input words are signed with d fractional bits. The domain radius R is a
parameter in the polynomial cost. The error is 2^(-p) in absolute value.
The output on inputs outside the designated domain is the zero word. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryFunctions
open Polynomial FourierSchur.BitCircuit FourierSchur.ElementaryBits
open FourierSchur.ElementaryFixed (W val)
open FourierSchur.ElementaryPolynomial FourierSchur.ElementarySeries

variable {w : ℕ}

def input (d : ℕ) (x : BitVec w) : ℝ := (x.toInt:ℝ)/2^d

def rescale (d : ℕ) (P : ℝ[X]) : ℝ[X] := P.comp (C ((2:ℝ)^d)⁻¹ * X)

theorem rescale_degree (d : ℕ) (P : ℝ[X]) :
    (rescale d P).natDegree ≤ P.natDegree := by
  refine natDegree_comp_le.trans ?_
  have h₁ : (C ((2:ℝ)^d)⁻¹ * X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left P.natDegree h₁).trans_eq (Nat.mul_one _)

theorem rescale_value (d : ℕ) (P : ℝ[X]) (x : BitVec w) :
    (rescale d P).eval (x.toInt:ℝ) = P.eval (input d x) := by
  rw [rescale, eval_comp, eval_mul, eval_C, eval_X, ← div_eq_inv_mul]
  rfl

def compareWidth (w d R : ℕ) := w+d+R+4

def maskCost (w d R : ℕ) := 2*(2+(4*compareWidth w d R+7))+1

theorem mask_cost (w d R : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => decide (|input d x| ≤ R)) (maskCost w d R) := by
  let v := compareWidth w d R
  let L : ℤ := R * 2^d
  have hv : 1 ≤ v := by unfold v compareWidth; omega
  have hx := (HasCost.id (BitVec w)).signExtend (w:=v) hw
  have hc := ElementaryBits.compare v hv
  have hl := hc.comp (hx.pair (HasCost.const _ (BitVec.ofInt v (-L))))
  have hr := hc.comp ((HasCost.const _ (BitVec.ofInt v L)).pair hx)
  have hL : |L| < 2^(v-1) := by
    unfold L
    rw [abs_of_nonneg (by positivity)]
    have hb : (R:ℤ) ≤ 2^R := by exact_mod_cast (Nat.lt_two_pow_self (n:=R)).le
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v compareWidth; omega)
  have he : (fun x : BitVec w => decide (|input d x| ≤ R)) =
      fun x => !(decide ((x.signExtend v).toInt < (BitVec.ofInt v (-L)).toInt) ||
        decide ((BitVec.ofInt v L).toInt < (x.signExtend v).toInt)) := by
    funext x
    rw [BitVec.toInt_signExtend_of_le (by unfold v compareWidth; omega), exact_cast hv hL,
      exact_cast hv (show |-L| < _ by rw [abs_neg]; exact hL)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, input, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^d)]
    rw [div_le_iff₀ (by positivity), abs_le]
    unfold L
    norm_cast
    simp
  rw [he]
  exact (BitArithmetic.gate (fun x y => !(x || y)) hl hr).mono
    (by simp only [maskCost, v]; omega)

def boundedCost (w d p R n q : ℕ) :=
  maskCost w d R + (gates w n p q+2) + (2*precision w n p q+4)*3

def Bounded (w d p R n q : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : BitVec w → W (precision w n p q),
    HasCost c (boundedCost w d p R n q) ∧
    (∀ x, |input d x| ≤ R → |val (c x)-f (input d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
    (∀ x, ¬ |input d x| ≤ R → c x = 0)

theorem bounded_of_poly (w d p R n q : ℕ) (hw : 1 ≤ w)
    (f : ℝ → ℝ) (P : ℝ[X]) (hP : P.natDegree < n)
    (hb : ∀ x : ℝ, |x| ≤ R → |f x| ≤ 2^q)
    (he : ∀ x : ℝ, |x| ≤ R → |P.eval x - f x| ≤ ((2:ℝ)^(p+1))⁻¹) :
    Bounded w d p R n q f := by
  let c := evaluate w n p q (rescale d P)
  have hc := eval_cost w n p q hw (rescale d P)
  refine ⟨fun x => if decide (|input d x| ≤ R) then c x else 0, ?_, ?_, ?_⟩
  · exact (RoutingCircuit.select _).comp ((mask_cost w d R hw).pair (hc.pair (HasCost.const _ 0)))
  · intro x hx
    simp only [if_pos (decide_eq_true hx)]
    exact eval_error p q ((rescale_degree _ _).trans_lt hP) x (hb _ hx)
      (by rw [rescale_value]; exact he _ hx)
  · intro x hx
    simp [hx]

theorem exponential (w d p R : ℕ) (hw : 1 ≤ w) :
    Bounded w d p R (expTerms p R) (2*R) Real.exp := by
  apply bounded_of_poly _ _ _ _ _ _ hw Real.exp (expPoly _ 1 Complex.reLm)
    (degree_exp (by unfold expTerms; omega) _ _)
  · intro x hx
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)).trans (GridGaussian.exp_power_two R)
  · intro x hx
    have ht := projection_error p R 1 Complex.reLm Complex.abs_re_le_norm
      (x:=x) (by simpa using hx)
    simpa [Complex.reLm, ← Complex.ofReal_exp] using ht

theorem sine (w d p R : ℕ) (hw : 1 ≤ w) :
    Bounded w d p R (expTerms p R) 0 Real.sin := by
  apply bounded_of_poly _ _ _ _ _ _ hw Real.sin (expPoly _ Complex.I Complex.imLm)
    (degree_exp (by unfold expTerms; omega) _ _)
  · intro x _
    simpa using Real.abs_sin_le_one x
  · intro x hx
    have ht := projection_error p R Complex.I Complex.imLm Complex.abs_im_le_norm
      (x:=x) (by simpa [norm_mul] using hx)
    rw [mul_comm Complex.I, Complex.exp_mul_I] at ht
    simpa [Complex.imLm, ← Complex.ofReal_sin, ← Complex.ofReal_cos] using ht

theorem cosine (w d p R : ℕ) (hw : 1 ≤ w) :
    Bounded w d p R (expTerms p R) 0 Real.cos := by
  apply bounded_of_poly _ _ _ _ _ _ hw Real.cos (expPoly _ Complex.I Complex.reLm)
    (degree_exp (by unfold expTerms; omega) _ _)
  · intro x _
    simpa using Real.abs_cos_le_one x
  · intro x hx
    have ht := projection_error p R Complex.I Complex.reLm Complex.abs_re_le_norm
      (x:=x) (by simpa [norm_mul] using hx)
    rw [mul_comm Complex.I, Complex.exp_mul_I] at ht
    simpa [Complex.reLm, ← Complex.ofReal_sin, ← Complex.ofReal_cos] using ht

theorem arctangent (w d p R : ℕ) (hw : 1 ≤ w) :
    Bounded w d p R (arcLength p R * 2+2) 1 Real.arctan := by
  refine bounded_of_poly _ _ _ _ _ _ hw Real.arctan (arcPoly p R) (degree_arc p R) ?_
    (fun x hx => arc_error p R hx)
  intro x _
  have hm := Real.arctan_mem_Ioo x
  rw [abs_le, pow_one]
  constructor <;> linarith [hm.1,hm.2,Real.pi_le_four]

def logTable (w d p : ℕ) : ℕ → BitVec w → W (precision w (p+2) p (w+d))
  | 0, _ => 0
  | k+1, x => if x.toInt < 2^k then logTable w d p k x else
      evaluate w (p+2) p (w+d) (rescale d (logPoly (p+1) (2^(k+1)/2^d))) x

def logNode (w d p : ℕ) :=
  2+(4*(w+2)+7) + gates w (p+2) p (w+d) + (2*precision w (p+2) p (w+d)+4)*3

theorem threshold_cost {k w : ℕ} (hk : k < w) :
    HasCost (fun x : BitVec w => decide (x.toInt < 2^k)) (2+(4*(w+2)+7)) := by
  have hx := (HasCost.id (BitVec w)).signExtend (w:=w+2) (by omega)
  have hc := (ElementaryBits.compare (w+2) (by omega)).comp
    (hx.pair (HasCost.const _ (BitVec.ofInt (w+2) (2^k))))
  have ht : |(2:ℤ)^k| < 2^(w+2-1) := by
    rw [abs_of_pos (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  simp only [BitVec.toInt_signExtend_of_le (by omega : w ≤ w+2), exact_cast (by omega) ht] at hc
  exact hc

theorem log_cost (w d p k : ℕ) (hw : 1 ≤ w) (hk : k ≤ w) :
    HasCost (logTable w d p k) (2+k*logNode w d p) := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    exact HasCost.const _ _
  | succ k ih =>
    have h₀ := threshold_cost (k:=k) (w:=w) (by omega)
    have h₁ := eval_cost w (p+2) p (w+d) hw
      (rescale d (logPoly (p+1) (2^(k+1)/2^d)))
    have hc := (RoutingCircuit.select _).comp (h₀.pair ((ih (by omega)).pair h₁))
    simp only [decide_eq_true_eq] at hc
    rw [show logTable w d p (k+1) = (fun x => if x.toInt < 2^k then logTable w d p k x
      else evaluate w (p+2) p (w+d) (rescale d (logPoly (p+1) (2^(k+1)/2^d))) x) from rfl]
    exact hc.mono (by rw [Nat.succ_mul k]; simp only [W, width_bitvec, logNode]; omega)

theorem log_zero {k : ℕ} (d p : ℕ) (x : BitVec w) (hx : x.toInt ≤ 0) :
    logTable w d p k x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [logTable, if_pos (hx.trans_lt (by positivity))]
    exact ih

theorem log_magnitude (d : ℕ) (x : BitVec w) (hx : 0 < x.toInt) :
    |Real.log (input d x)| ≤ 2^(w+d) := by
  have hx' : (1:ℝ) ≤ x.toInt := by exact_mod_cast (show (1:ℤ) ≤ x.toInt by omega)
  have h₁ : 0 < input d x := div_pos (by linarith) (by positivity)
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    refine (Real.log_le_self (inv_nonneg.mpr h₁.le)).trans ?_
    rw [input, inv_div]
    exact (div_le_self (by positivity) hx').trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · refine (Real.log_le_self h₁.le).trans ?_
    have ht := (le_abs_self _).trans (abs_word_real x)
    exact (div_le_self (by linarith : (0:ℝ) ≤ x.toInt)
      (one_le_pow₀ (by norm_num))).trans (ht.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem log_accuracy (d p k : ℕ) (x : BitVec w)
    (hx : 0 < x.toInt) (hu : x.toInt < 2^k) :
    |val (logTable w d p k x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹ := by
  induction k with
  | zero => rw [pow_zero] at hu; omega
  | succ k ih =>
    rw [logTable]
    split
    · exact ih ‹_›
    · rename_i hh
      let L := (2:ℝ)^(k+1) / 2^d
      have hl : (2:ℝ)^k ≤ x.toInt := by exact_mod_cast le_of_not_gt hh
      have hr : (x.toInt:ℝ) < 2^(k+1) := by exact_mod_cast hu
      have hI : input d x ∈ Set.Icc (L/2) L := by
        unfold L input
        refine ⟨?_, div_le_div_of_nonneg_right hr.le (by positivity)⟩
        rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ (by norm_num)]
        exact div_le_div_of_nonneg_right hl (by positivity)
      refine eval_error p (w+d)
        ((rescale_degree _ _).trans_lt (degree_log _ _)) x (log_magnitude d x hx) ?_
      rw [rescale_value]
      exact log_error p (by positivity) hI

theorem logarithm (w d p : ℕ) (hw : 1 ≤ w) :
    ∃ c : BitVec w → W (precision w (p+2) p (w+d)),
      HasCost c (2+w*logNode w d p) ∧
      (∀ x, 0 < input d x → |val (c x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
      (∀ x, input d x ≤ 0 → c x = 0) := by
  refine ⟨_, log_cost w d p w hw le_rfl, ?_, ?_⟩
  · intro x hx
    rw [input, lt_div_iff₀ (by positivity), zero_mul] at hx
    have hu : x.toInt < (2:ℤ)^w :=
      BitVec.toInt_lt.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))
    exact log_accuracy d p w x (by exact_mod_cast hx) hu
  · intro x hx
    rw [input, div_le_iff₀ (by positivity), zero_mul] at hx
    exact log_zero d p x (by exact_mod_cast hx)

end FourierSchur.ElementaryFunctions

end
end

-- Elementary Ratio
section

/-! # A.2. Reciprocals, division and square root by integer comparisons -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryRatio
open FourierSchur.BitCircuit FourierSchur.ElementaryBits FourierSchur.ElementarySearch

variable {w n : ℕ}

abbrev Pair (w : ℕ) := BitVec w × BitVec w

def wide (w n : ℕ) := w+2*n+3

def candidate (w n : ℕ) (z : Pair w × BitVec n) : Bool :=
  decide ((z.2.toNat:ℤ)^2 * z.1.2.toInt ≤ z.1.1.toInt)

def root (n : ℕ) (z : Pair w) := search (candidate w n) z

def cmpCost (w n : ℕ) : ℕ :=
  let v := wide w n
  v*2 + 2*(16*(v+1)^3) + (4*v+7) + 3

theorem candidate_cost (w n : ℕ) (hw : 1 ≤ w) :
    HasCost (candidate w n) (cmpCost w n) := by
  let v := wide w n
  have hv : 1 ≤ v := by unfold v wide; omega
  have hz := HasCost.fst (Pair w) (BitVec n)
  have ht := (zero_extend n v).comp (HasCost.snd (Pair w) (BitVec n))
  have ha := ((HasCost.fst (BitVec w) (BitVec w)).comp hz).signExtend (w:=v) hw
  have hb := ((HasCost.snd (BitVec w) (BitVec w)).comp hz).signExtend (w:=v) hw
  have ha' := (BitArithmetic.mul v).comp
    ((HasCost.id (BitVec v)).pair (HasCost.id (BitVec v)))
  have hs := ha'.comp ht
  have hc := (ElementaryBits.compare v hv).comp (ha.pair ((BitArithmetic.mul v).comp (hs.pair hb)))
  have hd := BitArithmetic.gate (fun b _ => !b) hc (HasCost.const _ false)
  have eq : candidate w n = (fun z : Pair w × BitVec n =>
      !decide ((z.1.1.signExtend v).toInt <
        (z.2.setWidth v * z.2.setWidth v * z.1.2.signExtend v).toInt)) := by
    funext z
    have he : z.2.setWidth v = BitVec.ofInt v z.2.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    have h₁ : (z.2.toNat:ℤ) ≤ 2^n := by exact_mod_cast z.2.isLt.le
    have h₂ : |(z.2.toNat:ℤ)^2 * z.1.2.toInt| < 2^(v-1) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2) (abs_word _)
        (abs_nonneg _) (by positivity)).trans_lt ?_
      rw [← pow_mul, ← pow_add]
      exact pow_lt_pow_right₀ (by norm_num) (by unfold v wide; omega)
    rw [he, BitVec.toInt_signExtend_of_le (by unfold v wide; omega), BitVec.signExtend,
      ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← sq, exact_cast hv h₂]
    apply Bool.eq_iff_iff.mpr
    simp [candidate]
  rw [eq]
  exact hd.mono (by simp only [cmpCost, v]; omega)

theorem root_cost (w n : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : Pair w => root n z) (charge n (cmpCost w n)) :=
  search_cost _ (candidate_cost w n hw)

theorem root_exact (z : Pair w) (hy : 0 < z.2.toInt) {r : ℝ}
    (hr : 0 ≤ r) (hu : r < 2^n) (he : r^2 * z.2.toInt = z.1.toInt) :
    (root n z).toNat = ⌊r⌋₊ := by
  apply search_real (candidate w n) z hr hu
  intro t
  have hp : (0:ℝ) < z.2.toInt := by exact_mod_cast hy
  simp only [candidate, decide_eq_true_eq]
  rw [← sq_le_sq₀ (by positivity : 0 ≤ (t.toNat:ℝ)) hr,
    ← mul_le_mul_iff_of_pos_right hp, he]
  norm_cast

theorem fixed_error {p : ℕ} {y : BitVec n} {r : ℝ}
    (hr : 0 ≤ r) (he : y.toNat = ⌊r*2^p⌋₊) :
    |(y.toNat:ℝ)/2^p - r| ≤ ((2:ℝ)^p)⁻¹ := by
  rw [he]
  have h₁ := Nat.floor_le (show 0 ≤ r*2^p by positivity)
  have h₂ := Nat.lt_floor_add_one (r*2^p)
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (by positivity)).mpr h₁)),
    neg_sub, sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ (by positivity)]
  linarith

def radWidth (w d p : ℕ) := w+d+2*p+3

def radInputs (d p : ℕ) (x : BitVec w) : Pair (radWidth w d p) :=
  (BitVec.ofInt _ (x.toInt * 2^(2*p)), BitVec.ofInt _ (2^d))

def sqrtWord (d p : ℕ) (x : BitVec w) := root (w+p+1) (radInputs d p x)

def sqrtCharge (w d p : ℕ) :=
  let v := radWidth w d p
  2 + 16*(v+1)^3 + 2 + charge (w+p+1) (cmpCost v (w+p+1))

theorem sqrt_cost (w d p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => sqrtWord d p x) (sqrtCharge w d p) := by
  let v := radWidth w d p
  have hx := (HasCost.id (BitVec w)).signExtend (w:=v) hw
  have hy := (BitArithmetic.mul v).comp (hx.pair (HasCost.const _ (BitVec.ofInt v (2^(2*p)))))
  have he := (root_cost v (w+p+1) (by unfold v radWidth; omega)).comp
    (hy.pair (HasCost.const _ (BitVec.ofInt v (2^d))))
  simp only [sqrtWord, radInputs, BitVec.ofInt_mul]
  exact he

theorem sqrt_accuracy (d p : ℕ) (x : BitVec w) (hx : 0 ≤ x.toInt) :
    |((sqrtWord d p x).toNat:ℝ)/2^p - Real.sqrt ((x.toInt:ℝ)/2^d)| ≤ ((2:ℝ)^p)⁻¹ := by
  let v := radWidth w d p
  have hv : 0 < v := by unfold v radWidth; omega
  have hx' : (0:ℝ) ≤ x.toInt := by exact_mod_cast hx
  have h₁ : (radInputs d p x).1.toInt = x.toInt * 2^(2*p) := by
    apply exact_cast hv
    rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(2*p))]
    refine (mul_le_mul_of_nonneg_right (abs_word x) (by positivity)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v radWidth; omega)
  have h₂ : (radInputs d p x).2.toInt = (2:ℤ)^d := by
    apply exact_cast hv
    rw [abs_of_pos (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v radWidth; omega)
  apply fixed_error (by positivity)
  apply root_exact (radInputs d p x) (by rw [h₂]; positivity) (by positivity)
  · have h₃ : (x.toInt:ℝ)/2^d ≤ 2^w :=
      (div_le_self hx' (one_le_pow₀ (by norm_num))).trans ((le_abs_self _).trans (abs_word_real x))
    have h₄ : Real.sqrt ((x.toInt:ℝ)/2^d) ≤ 2^w := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,h₃.trans (by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=w)])⟩
    rw [pow_succ, pow_add]
    exact (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_lt (by
      linarith [show 0 < (2:ℝ)^w*2^p by positivity])
  · rw [h₁,h₂,mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rw [Nat.mul_comm 2 p, pow_mul]
    field_simp

def divWidth (w p : ℕ) := 2*w+2*p+4

def divInputs (p : ℕ) (z : Pair w) : Pair (divWidth w p) :=
  (BitVec.ofInt _ (z.1.toInt^2 * 2^(2*p)), BitVec.ofInt _ (z.2.toInt^2))

def division (p : ℕ) (z : Pair w) : Bool × BitVec (w+p+1) :=
  (decide (z.1.toInt * z.2.toInt < 0), root (w+p+1) (divInputs p z))

def signedVal (p : ℕ) (z : Bool × BitVec n) : ℝ :=
  if z.1 then -(z.2.toNat:ℝ)/2^p else (z.2.toNat:ℝ)/2^p

def divCharge (w p : ℕ) :=
  let v := divWidth w p
  4*(16*(v+1)^3) + 2+2 + (4*v+7) + charge (w+p+1) (cmpCost v (w+p+1))

theorem sign_compare (w : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : Pair w => decide (z.1.toInt*z.2.toInt < 0))
      (16*(2*w+3)^3 + 2 + (4*(2*w+2)+7)) := by
  have hx := (HasCost.fst (BitVec w) (BitVec w)).signExtend (w:=2*w+2) hw
  have hy := (HasCost.snd (BitVec w) (BitVec w)).signExtend (w:=2*w+2) hw
  have hz := (BitArithmetic.mul _).comp (hx.pair hy)
  have ht := (ElementaryBits.compare (2*w+2) (by omega)).comp (hz.pair (HasCost.const _ 0))
  have h₀ : (0:BitVec (2*w+2)).toInt = 0 := by simp
  simp only [signed_mul, Nat.zero_add, h₀] at ht
  exact ht.mono (by apply le_of_eq; ring)

theorem div_cost (w p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : Pair w => division p z) (divCharge w p) := by
  let v := divWidth w p
  have hx := (HasCost.fst (BitVec w) (BitVec w)).signExtend (w:=v) hw
  have hy := (HasCost.snd (BitVec w) (BitVec w)).signExtend (w:=v) hw
  have ha := (BitArithmetic.mul v).comp (((BitArithmetic.mul v).comp (hx.pair hx)).pair
    (HasCost.const _ (BitVec.ofInt v (2^(2*p)))))
  have hb := (BitArithmetic.mul v).comp (hy.pair hy)
  have he := (root_cost v (w+p+1) (by unfold v divWidth; omega)).comp (ha.pair hb)
  have hq := sign_compare w hw
  simp only [division, divInputs, sq, BitVec.ofInt_mul]
  refine (hq.pair he).mono ?_
  have h₁ : (2*w+3)^3 ≤ (v+1)^3 :=
    Nat.pow_le_pow_left (by unfold v divWidth; omega) _
  simp only [divCharge, v, divWidth] at *
  omega

theorem quotient_magnitude (p : ℕ) (z : Pair w) (hy : z.2.toInt ≠ 0) :
    |((division p z).2.toNat:ℝ)/2^p - abs ((z.1.toInt:ℝ)/z.2.toInt)| ≤ ((2:ℝ)^p)⁻¹ := by
  let v := divWidth w p
  have hv : 0 < v := by unfold v divWidth; omega
  have h₁ : (divInputs p z).1.toInt = z.1.toInt^2 * 2^(2*p) := by
    apply exact_cast hv
    rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(2*p)), abs_pow]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_word z.1) 2) (by positivity)).trans_lt ?_
    rw [← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v divWidth; omega)
  have h₂ : (divInputs p z).2.toInt = z.2.toInt^2 := by
    apply exact_cast hv
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_word z.2) 2).trans_lt ?_
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v divWidth; omega)
  apply fixed_error (by positivity)
  apply root_exact (divInputs p z) (by rw [h₂]; positivity) (by positivity)
  · have hb : 1 ≤ |(z.2.toInt:ℝ)| := by
      have hh : 0 < |z.2.toInt| := abs_pos.mpr hy
      exact_mod_cast (show 1 ≤ |z.2.toInt| by omega)
    have h₃ : |(z.1.toInt:ℝ)/z.2.toInt| ≤ 2^w := by
      rw [abs_div]
      exact (div_le_self (abs_nonneg _) hb).trans (abs_word_real z.1)
    rw [pow_succ, pow_add]
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_lt (by
      linarith [show 0 < (2:ℝ)^w*2^p by positivity])
  · rw [h₁,h₂,mul_pow,sq_abs,div_pow]
    push_cast
    rw [Nat.mul_comm 2 p, pow_mul]
    have hne : (z.2.toInt:ℝ) ≠ 0 := by exact_mod_cast hy
    field_simp

theorem div_accuracy (d p : ℕ) (z : Pair w) (hy : z.2.toInt ≠ 0) :
    |signedVal p (division p z) -
      ((z.1.toInt:ℝ)/2^d) / ((z.2.toInt:ℝ)/2^d)| ≤ ((2:ℝ)^p)⁻¹ := by
  have he := quotient_magnitude p z hy
  have hu : ((z.1.toInt:ℝ)/2^d) / ((z.2.toInt:ℝ)/2^d) = (z.1.toInt:ℝ)/z.2.toInt := by
    rw [div_div_div_cancel_right₀ (by positivity)]
  rw [hu, signedVal]
  have hq : ((z.1.toInt:ℝ)/z.2.toInt) = (z.1.toInt:ℝ)*z.2.toInt / (z.2.toInt:ℝ)^2 := by
    have hn : (z.2.toInt:ℝ) ≠ 0 := by exact_mod_cast hy
    field_simp
  split
  · rename_i h
    have ht : (z.1.toInt:ℝ)*z.2.toInt < 0 := by
      exact_mod_cast (of_decide_eq_true h : z.1.toInt*z.2.toInt < 0)
    have hs : (z.1.toInt:ℝ)/z.2.toInt ≤ 0 := by
      rw [hq]
      exact div_nonpos_of_nonpos_of_nonneg ht.le (sq_nonneg _)
    rw [abs_of_nonpos hs] at he
    rw [neg_div, ← abs_neg, neg_sub, sub_neg_eq_add]
    simpa [sub_neg_eq_add, add_comm] using he
  · rename_i h
    have ht : 0 ≤ (z.1.toInt:ℝ)*z.2.toInt := by
      have hh : ¬z.1.toInt*z.2.toInt < 0 := fun h' => h (decide_eq_true h')
      exact_mod_cast (le_of_not_gt hh)
    have hs : 0 ≤ (z.1.toInt:ℝ)/z.2.toInt := by
      rw [hq]
      exact div_nonneg ht (sq_nonneg _)
    rw [abs_of_nonneg hs] at he
    exact he

theorem sqrt_invalid (d p : ℕ) (x : BitVec w) (hx : x.toInt < 0) :
    (sqrtWord d p x).toNat = 0 := by
  let v := radWidth w d p
  have hv : 0 < v := by unfold v radWidth; omega
  have h₁ : (radInputs d p x).1.toInt = x.toInt * 2^(2*p) := by
    apply exact_cast hv
    rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(2*p))]
    refine (mul_le_mul_of_nonneg_right (abs_word x) (by positivity)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v radWidth; omega)
  have h₂ : (radInputs d p x).2.toInt = (2:ℤ)^d := by
    apply exact_cast hv
    rw [abs_of_pos (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v radWidth; omega)
  let f := candidate v (w+p+1)
  have he (t : BitVec (w+p+1)) : f (radInputs d p x,t) = false := by
    have hn : x.toInt * 2^(2*p) < (t.toNat:ℤ)^2 * 2^d :=
      (mul_neg_of_neg_of_pos hx (by positivity)).trans_le (by positivity)
    simp only [f, candidate, h₁, h₂, decide_eq_false_iff_not, not_le]
    exact hn
  have h₃ (k : ℕ) : loop f k (radInputs d p x,0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [loop, update, he, Bool.false_eq_true, if_false] using ih
  rw [show sqrtWord d p x = 0 from h₃ _]
  rfl

theorem div_invalid (p : ℕ) (z : Pair w) (hy : z.2.toInt = 0) :
    division p z = (false, BitVec.ofNat (w+p+1) (2^(w+p+1)-1)) := by
  let v := divWidth w p
  have hv : 0 < v := by unfold v divWidth; omega
  have h₁ : (divInputs p z).1.toInt = z.1.toInt^2 * 2^(2*p) := by
    apply exact_cast hv
    rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(2*p)), abs_pow]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_word z.1) 2) (by positivity)).trans_lt ?_
    rw [← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v divWidth; omega)
  have h₂ : (divInputs p z).2.toInt = 0 := by
    unfold divInputs
    simp [hy]
  have ht : 2^(w+p+1)-1 < 2^(w+p+1) := Nat.sub_lt (by positivity) (by decide)
  apply Prod.ext
  · simp [division,hy]
  · apply BitVec.eq_of_toNat_eq
    change (root (w+p+1) (divInputs p z)).toNat = (BitVec.ofNat (w+p+1) _).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
    apply search_exact _ _ ht
    intro t
    simp only [candidate, decide_eq_true_eq, h₁, h₂, mul_zero]
    exact iff_of_true (by positivity) (by have := t.isLt; omega)

end FourierSchur.ElementaryRatio

end
end

-- Query Precision Control
section

/-! # Coherent pulse precision with retained control and clean ancillas

The label may include the quantized time, the other data of the call,
and an arbitrary finite reference. The physical control is an additional
wire shared by the entire compiled circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryPrecision
open Model Control Finset
variable {ι : Type} [Fintype ι] {V : ι → Type}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
  {n a : ℕ}

def parallel (H : ∀ i, V i →L[ℂ] V i) (hH : ∀ i, IsSelfAdjoint (H i))
    (D x : ι → ℝ) : PiLp 2 V ≃ₗᵢ[ℂ] PiLp 2 V :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    Unitary.linearIsometryEquiv ⟨evolution (H i) (D i) (x i),evolution_unitary (hH i) _ _⟩

theorem parallel_apply (H : ∀ i, V i →L[ℂ] V i) (hH : ∀ i, IsSelfAdjoint (H i))
    (D x : ι → ℝ) (ψ : PiLp 2 V) (i : ι) :
    parallel H hH D x ψ i = evolution (H i) (D i) (x i) (ψ i) := rfl

theorem parallel_error (H : ∀ i, V i →L[ℂ] V i) (hH : ∀ i, IsSelfAdjoint (H i))
    (D x y : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (he : ∀ i, ‖evolution (H i) (D i) (y i) - evolution (H i) (D i) (x i)‖ ≤ η)
    (ψ : PiLp 2 V) :
    ‖parallel H hH D y ψ - parallel H hH D x ψ‖ ≤ η * ‖ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [PiLp.sub_apply,parallel_apply,parallel_apply,← _root_.sub_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (he i) (norm_nonneg _))) _

theorem compiled (H : ∀ i, V i →L[ℂ] V i) (hH : ∀ i, IsSelfAdjoint (H i))
    (D x : ι → ℝ) (hD : ∀ i, 1 ≤ D i) (hx : ∀ i, |x i| ≤ 1)
    (B C : ℝ) (L : ℕ) (hN : ∀ i, ‖H i‖ ≤ Real.exp (C*L))
    (c : Circuit (n+a)) (E : PiLp 2 V →ₗᵢ[ℂ] Space n) (P : PiLp 2 V → Prop)
    {δ : ℝ} (hc : ∀ ψ, P ψ → ‖run c (clean n a (E ψ)) -
      clean n a (E (parallel H hH D (time (bits (B+C) L) ∘ x) ψ))‖ ≤ δ * ‖ψ‖)
    (ψ : PiLp 2 V) (hψ : P ψ) :
    ‖run c (clean n a (E ψ)) - clean n a (E (parallel H hH D x ψ))‖ ≤
      (δ + Real.exp (-B*L)) * ‖ψ‖ := by
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hc ψ hψ) ?_)
  rw [← map_sub,LinearIsometry.norm_map,← map_sub,LinearIsometry.norm_map]
  exact parallel_error H hH D x _ (Real.exp_pos _).le
    (fun i => exp_precision (hH i) (hD i) B C L (hN i) (hx i)) ψ

section Physical
variable {G : Type} [NormedAddCommGroup G] {w : ℕ}

def controlledInput (E : G → Space w) (ψ : PiLp 2 (fun _ : Bits 1 => G)) : Space (w+1) :=
  (split (flat w 1)).symm (WithLp.toLp 2 fun b => E (ψ b))

def branch (flag : Bool) (U : G → G) (ψ : PiLp 2 (fun _ : Bits 1 => G)) :
    PiLp 2 (fun _ : Bits 1 => G) :=
  WithLp.toLp 2 fun b => if b 0 = flag then U (ψ b) else ψ b

theorem controlled (c : Circuit w) (E : G → Space w) (U : G → G) (P : G → Prop)
    {δ : ℝ} (hδ : 0 ≤ δ) (hc : ∀ ψ, P ψ → ‖run c (E ψ) - E (U ψ)‖ ≤ δ * ‖ψ‖)
    (flag : Bool) :
    ∃ d : Circuit (w+1), d.length ≤ 22*c.length ∧
      ∀ ψ : PiLp 2 (fun _ : Bits 1 => G), (∀ b, b 0 = flag → P (ψ b)) →
        ‖run d (controlledInput E ψ) - controlledInput E (branch flag U ψ)‖ ≤ δ * ‖ψ‖ := by
  obtain ⟨d,hd,hr⟩ := controlled_circuit c flag
  refine ⟨d,hd,fun ψ hψ => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (split (flat w 1)).norm_map,map_sub,PiLp.norm_sq_eq_of_L2,mul_pow,
    PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [PiLp.sub_apply,hr,controlledInput,controlledInput,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,← mul_pow]
  change ‖(if b 0 = flag then run c (E (ψ b)) else E (ψ b)) -
    E (if b 0 = flag then U (ψ b) else ψ b)‖^2 ≤ _
  by_cases hb : b 0 = flag
  · rw [if_pos hb,if_pos hb]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc (ψ b) (hψ b hb)) _
  · rw [if_neg hb,if_neg hb,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

end Physical
end FourierSchur.QueryPrecision

end
end

-- SK Evaluate Cost
section

/-! # A.6. Bit complexity of evaluating a word

The matrices obtained by placing each input gate are the input wires.
The recursion shares each intermediate matrix once. No promise on the
numerical inputs is needed for the circuit size bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SKEvaluateCost
open Model Model.Generation SKEvaluateCore SKEvaluateWord BitCircuit
open IntegerGates (wordCost arithmetic_gates)

variable {A : Type} [Encoding A] {n m w s : ℕ}

theorem table (hn : n ≤ 3) (f : A → Mat n w)
    (h : ∀ i j, HasCost (fun x => f x i j) s) : HasCost f (64*s) := by
  have hi (i : Bits n) : HasCost (fun x => f x i) (Fintype.card (Bits n) * s) :=
    HasCost.tabulate (f := fun j x => f x i j) (h i)
  refine (HasCost.tabulate (f := fun i x => f x i) hi).mono ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (small hn) (small hn))

theorem subtract_cost (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1-z.2) (2 + 2*wordCost w) := by
  refine (ElementaryBits.subtract w).mono ?_
  have ht : 8*(w+1)^2 ≤ wordCost w := by
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  unfold wordCost at *
  omega

theorem term_cost (w : ℕ) {f g h k : A → BitVec w} (hf : HasCost f 0) (hg : HasCost g 0)
    (hh : HasCost h 0) (hk : HasCost k 0) :
    HasCost (fun a => f a * g a - h a * k a) (2 + 4*wordCost w) ∧
    HasCost (fun a => f a * k a + h a * g a) (2 + 4*wordCost w) := by
  have a := arithmetic_gates w
  exact ⟨((subtract_cost w).comp ((a.mul.comp (hf.pair hg)).pair
    (a.mul.comp (hh.pair hk)))).mono (by omega),
    (a.add.comp ((a.mul.comp (hf.pair hk)).pair (a.mul.comp (hh.pair hg)))).mono (by omega)⟩

theorem step_cost (hn : n ≤ 3) (w : ℕ) :
    HasCost (step (n:=n) (w:=w)) (8192*wordCost w) := by
  have hK := (arithmetic_gates w).pos
  refine (table (s:=128*wordCost w) hn step ?_).mono (by omega)
  intro i j
  let Z := Mat n w × Mat n w
  let f (x : Bits n) (A : Z) := (A.1 i x).1 * (A.2 x j).1 - (A.1 i x).2 * (A.2 x j).2
  let g (x : Bits n) (A : Z) := (A.1 i x).1 * (A.2 x j).2 + (A.1 i x).2 * (A.2 x j).1
  have he (x : Bits n) : HasCost (f x) (2+4*wordCost w) ∧ HasCost (g x) (2+4*wordCost w) := by
    have a := ((HasCost.fst (Mat n w) (Mat n w)).get i).get x
    have b := ((HasCost.snd (Mat n w) (Mat n w)).get x).get j
    exact term_cost w ((HasCost.fst _ _).comp a) ((HasCost.fst _ _).comp b)
      ((HasCost.snd _ _).comp a) ((HasCost.snd _ _).comp b)
  have h₁ := MatrixCircuit.sum_cost (arithmetic_gates w) f (fun x => (he x).1) Finset.univ
  have h₂ := MatrixCircuit.sum_cost (arithmetic_gates w) g (fun x => (he x).2) Finset.univ
  refine (h₁.pair h₂).mono ?_
  rw [Finset.card_univ]
  have hc := Nat.mul_le_mul_right (2+4*wordCost w+wordCost w) (small hn)
  omega

theorem product_cost (hn : n ≤ 3) (w q m : ℕ) :
    HasCost (product n w q m) (2 + m*(8192*wordCost w)) := by
  induction m with
  | zero =>
    simp only [product, Nat.zero_mul, Nat.add_zero]
    exact HasCost.const _ _
  | succ m ih =>
    have ht : HasCost (fun A : Fin (m+1) → Mat n w => fun i : Fin m => A i.succ) 0 := by
      simpa only [Nat.mul_zero] using (HasCost.tabulate
        (f:= fun (i : Fin m) (A : Fin (m+1) → Mat n w) => A i.succ)
        (s:=0) (fun i => (HasCost.id _).get _))
    have hf := (HasCost.id (Fin (m+1) → Mat n w)).get 0
    have he : product n w q (m+1) = fun X =>
        step (product n w q m (fun i => X i.succ),X 0) := by
      funext X
      rw [product]
    rw [he]
    exact ((step_cost hn w).comp ((ih.comp ht).pair hf)).mono (by apply le_of_eq; ring)

theorem rounded_cost (s : ℕ) (hw : 1 ≤ w) :
    HasCost (roundedWord (w:=w) s) (2 + wordCost w) := by
  exact (ElementaryBits.shift_cost w (s+1) hw).comp
    ((arithmetic_gates w).add.comp ((HasCost.id _).pair
      (HasCost.const _ (BitVec.ofInt w (2^s)))))

theorem finish_cost (hn : n ≤ 3) (s : ℕ) (hw : 1 ≤ w) :
    HasCost (finish (n:=n) (w:=w) s) (384*wordCost w) := by
  have hK := (arithmetic_gates w).pos
  refine (table (s:=6*wordCost w) hn _ ?_).mono (by omega)
  intro i j
  have hx := ((HasCost.id (Mat n w)).get i).get j
  have hf := rounded_cost s hw
  exact ((hf.comp ((HasCost.fst _ _).comp hx)).pair
    (hf.comp ((HasCost.snd _ _).comp hx))).mono (by omega)

/-- A polynomial bound on the number of fan-in-two Boolean gates, for
the same evaluator at every set of input coefficients. -/
theorem machine_cost (hn : n ≤ 3) (p m : ℕ) :
    HasCost (machine n p m) (131072*(m+1)*(size p m+1)^3) := by
  have hw : 1 ≤ size p m := by unfold size; omega
  refine ((finish_cost hn (bias p m) hw).comp
    (product_cost hn _ (SKEvaluate.precision p m) m)).mono ?_
  have hp := (arithmetic_gates (size p m)).pos
  unfold wordCost at *
  nlinarith

end FourierSchur.SKEvaluateCost

end
end

-- SK Evaluate Input
section

/-! # A.6. Local data for the numerical evaluator

A gate contributes a padded four-by-four table of local coefficients
and a Boolean address table which depends only on the chosen wires.
For at most three wires both tables have constant dimensions. The
address table allows the same DAG to evaluate different placements.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluateInput
open Model Model.Generation SKEvaluateCore SKEvaluateWord

variable {n k a w : ℕ}

abbrev Site := Bits 2 × Bits 2
abbrev Address (n : ℕ) := Bits n → Bits n → Site → Bool
abbrev Record (n w : ℕ) := Address n × Mat 2 w

def pad (b : Bits k) : Bits 2 := fun i => if h : i.val < k then b ⟨i.val,h⟩ else false

def takeBits (hk : k ≤ 2) (b : Bits 2) : Bits k := fun i => b (Fin.castLE hk i)

theorem take_pad (hk : k ≤ 2) (b : Bits k) : takeBits hk (pad b) = b := by
  funext i
  simp [takeBits, pad]

def slot (e : Layout n k a) (i j : Bits n) : Site :=
  (pad (splitBits e i).2,pad (splitBits e j).2)

def address (e : Layout n k a) : Address n :=
  fun i j b => decide ((splitBits e i).1 = (splitBits e j).1 ∧ slot e i j = b)

/-- The inactive ordering is absent from a gate description. -/
theorem address_eq {a' : ℕ} {e : Layout n k a} {f : Layout n k a'}
    (h : ∀ i, e (.inl i) = f (.inl i)) : address e = address f := by
  have ha (i : Bits n) : (splitBits e i).2 = (splitBits f i).2 := by
    funext u
    rw [splitBits_active,splitBits_active,h]
  have hi {l : ℕ} (g : Layout n k l) (i j : Bits n) :
      (splitBits g i).1 = (splitBits g j).1 ↔ overwrite g i (splitBits g j).2 = j := by
    rw [overwrite, Equiv.symm_apply_eq]
    generalize splitBits g j = z
    rcases z with ⟨x,y⟩
    simp [Sigma.mk.injEq]
  funext i j b
  simp only [address, hi, slot, ha, overwrite_eq h]

def localTable (hk : k ≤ 2) (A : Numerators k) (w : ℕ) : Mat 2 w :=
  fun i j => bits w A (takeBits hk i) (takeBits hk j)

def load (X : Record n w) : Mat n w :=
  fun i j => ∑ b : Site, if X.1 i j b then X.2 b.1 b.2 else 0

theorem load_eq (e : Layout n k a) (hk : k ≤ 2) (A : Numerators k) (w : ℕ) :
    load (address e,localTable hk A w) = bits w (place e A) := by
  funext i j
  by_cases he : (splitBits e i).1 = (splitBits e j).1
  · simp [load,address,he,localTable,place,slot,take_pad,bits]
  · simp [load,address,he,place,bits]
    rfl

def fields (g : Gate n) (A : Numerators g.active) (w : ℕ) : Record n w :=
  (address g.wires, localTable (by have := g.arity; omega) A w)

def records (num : Source n) (C : Circuit n) (w q : ℕ) : Fin C.length → Record n w :=
  fun i => fields (C.get i) (num (C.get i) q) w

theorem load_records (num : Source n) (C : Circuit n) (w q : ℕ) :
    (fun i => load (records num C w q i)) = input num C w q := by
  funext i
  exact load_eq _ _ _ _

end FourierSchur.SKEvaluateInput

end
end

-- Refine Sorted
section

/-! # Algorithm 4.2. Sorting commutes in law with one more bit

The sorted vector after appending a bit is determined by the previous
sorted labels and the joint counts of the newly created children. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RefineSorted
open Finset Model COneLaw RefineCode RefineKeys
open RefineLists (group lists)
variable {n d h : ℕ} {α : Type} [LinearOrder α]

def tally (f : Fin n → α) (a : α) := ∑ i, if f i ≤ a then (1:ℤ) else 0

theorem tally_lt {f g : Fin n → α} (hf : Monotone f) (hg : Monotone g)
    {i : Fin n} (hi : f i < g i) : tally g (f i) < tally f (f i) := by
  refine sum_lt_sum ?_ ⟨i,mem_univ _,?_⟩
  · intro j _
    by_cases hj : g j ≤ f i
    · have he : j < i := lt_of_not_ge (fun h => (hi.trans_le (hg h)).not_ge hj)
      rw [if_pos hj, if_pos (hf he.le)]
    · rw [if_neg hj]
      split <;> norm_num
  · rw [if_neg hi.not_ge, if_pos le_rfl]
    exact zero_lt_one

def ascend (f : Fin n → α) := f ∘ Tuple.sort f

theorem ascend_eq (f g : Fin n → α) (h : ∀ a, tally f a = tally g a) :
    ascend f = ascend g := by
  have he (a : α) : tally (ascend f) a = tally (ascend g) a := by
    unfold tally ascend
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sort f) (fun i => if f i ≤ a then (1:ℤ) else 0),
      Equiv.sum_comp (Tuple.sort g) (fun i => if g i ≤ a then (1:ℤ) else 0)]
    exact h a
  have hf : Monotone (ascend f) := Tuple.monotone_sort _
  have hg : Monotone (ascend g) := Tuple.monotone_sort _
  funext i
  rcases lt_trichotomy (ascend f i) (ascend g i) with h|h|h
  · exact ((tally_lt hf hg h).ne (he _).symm).elim
  · exact h
  · exact ((tally_lt hg hf h).ne (he _)).elim

theorem bit_sum (z : Bits n) (f : Bool → ℤ) :
    ∑ i, f (z i) = (n:ℤ) * f false + (count z).val * (f true - f false) := by
  have he (i : Fin n) : f (z i) =
      f false + ((if z i then 1 else 0 : ℕ):ℤ) * (f true-f false) := by
    cases z i <;> simp
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,
    ← Nat.cast_sum]
  rfl

abbrev State (d h : ℕ) := Fin d ×ₗ Fin (2^h)

def digit (v : State d h) (b : Bool) : State d (h+1) :=
  toLex ((ofLex v).1,⟨2*(ofLex v).2.val + b.toNat,by
    rw [pow_succ]
    have := (ofLex v).2.isLt
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega⟩)

def attach (g : Fin n → State d h) (z : Bits n) : Fin n → State d (h+1) :=
  fun i => digit (g i) (z i)

theorem profile_tally (L : Lists n n) (g : Fin n → State d h)
    (hg : ∀ i j, L.block i = L.block j → g i = g j) (z y : Bits n)
    (hz : profile L z = profile L y) (a : State d (h+1)) :
    tally (attach g z) a = tally (attach g y) a := by
  unfold tally
  rw [← Equiv.sum_comp L.ix, ← Equiv.sum_comp L.ix (fun i => if attach g y i ≤ a then
    (1:ℤ) else 0),Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  let i₀ := L.ix ⟨b,⟨0,L.positive b⟩⟩
  let f := fun b' => if digit (g i₀) b' ≤ a then (1:ℤ) else 0
  have he (v : Bits n) : (∑ i : Fin (L.len b), if attach g v (L.ix ⟨b,i⟩) ≤ a then
      (1:ℤ) else 0) = ∑ i, f (L.read v b i) := by
    refine sum_congr rfl fun i _ => ?_
    have h := hg (L.ix ⟨b,i⟩) i₀ ((L.block_ix b i).trans (L.block_ix _ _).symm)
    rw [attach,h]
    rfl
  rw [he,he,bit_sum,bit_sum]
  have hc : count (L.read z b) = count (L.read y b) := congrFun hz b
  rw [hc]

theorem sorted_append (A : Sites n d) (K : Keys n h) (z : Bits n) :
    group A (append K z) = ascend (attach (group A K) (z ∘ order A K)) := by
  let f := fun i => toLex (A.letter i,append K z i)
  let σ := Tuple.sort (attach (group A K) (z ∘ order A K))
  have hs : Monotone (f ∘ (σ.trans (order A K))) :=
    Tuple.monotone_sort (attach (group A K) (z ∘ order A K))
  exact Tuple.unique_monotone (f:=f) (σ:=order A (append K z))
    (RefineLists.group_mono A (append K z)) hs

def update (F : (Fin n → State d (h+1)) → ℝ) (g : Fin n → State d h) :=
  ∑ z : Bits n, ((2:ℝ)^n)⁻¹ * F (ascend (attach g z))

theorem expectation (A : Sites n d) (K : Keys n h) (F : (Fin n → State d (h+1)) → ℝ) :
    (∑ z : Bits n, layer A K z * F (group A (append K z))) = update F (group A K) := by
  let e : Bits n ≃ Bits n := Equiv.arrowCongr (order A K).symm (Equiv.refl Bool)
  let V := fun z => F (ascend (attach (group A K) z))
  have hg (i j : Fin n) (h : (lists A K).block i = (lists A K).block j) :
      group A K i = group A K j :=
    (RefineLists.group_eq A K _ _).mpr ((RefineLists.block A K _ _).mp h)
  simp_rw [← RefineLists.layer_formula, sorted_append]
  refine (Equiv.sum_comp e (fun z => P (lists A K) z * V z)).trans ?_
  exact same_profiles (lists A K) V (fun z y hz => congrArg F
    (ascend_eq _ _ (profile_tally (lists A K) (group A K) hg z y hz)))

theorem fair_expectation (A : Sites n d) (K : Keys n h)
    (F : (Fin n → State d (h+1)) → ℝ) :
    (∑ z : Bits n, ((2:ℝ)^n)⁻¹ * F (group A (append K z))) = update F (group A K) := by
  let e : Bits n ≃ Bits n := Equiv.arrowCongr (order A K).symm (Equiv.refl Bool)
  simp_rw [sorted_append]
  exact Equiv.sum_comp e (fun z => ((2:ℝ)^n)⁻¹ * F (ascend (attach (group A K) z)))

end FourierSchur.RefineSorted

end

/-! # Algorithm 4.2. Exact sorted key law, including collisions

No injectivity hypothesis is needed. In the consecutive reference state
all nonzero coordinates are already sorted, so its law equals the distribution
of sorted independent keys in the actual tableau. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RefineSorted
open Finset Model RefineCode RefineKeys Tableaux
open RefineLists (group)
variable {n d h : ℕ}

theorem expectation_all (A : Sites n d) (F : (Fin n → State d h) → ℝ) :
    (∑ K : Keys n h, weight A K * F (group A K)) =
      ∑ K : Keys n h, Refinement.uniform K * F (group A K) := by
  induction h with
  | zero => simp [weight_zero,Refinement.uniform]
  | succ h ih =>
    rw [← Equiv.sum_comp (extend n h) (fun K => weight A K * F (group A K)),
      ← Equiv.sum_comp (extend n h) (fun K => Refinement.uniform K * F (group A K)),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    change (∑ K : Keys n h, ∑ z : Bits n, weight A (append K z) * F (group A (append K z))) =
      ∑ K : Keys n h, ∑ z : Bits n,
        Refinement.uniform (append K z) * F (group A (append K z))
    simp_rw [weight_append,uniform_append,mul_assoc]
    refine Eq.trans ?_ ((ih (update F)).trans ?_)
    · refine sum_congr rfl fun K _ => ?_
      rw [← Finset.mul_sum, expectation]
    · refine sum_congr rfl fun K _ => ?_
      rw [← Finset.mul_sum, fair_expectation]

def keys (A : Sites n d) (K : Keys n h) : Keys n h := K ∘ order A K

theorem distribution (A : Sites n d) (Y : Keys n h) :
    (∑ K : Keys n h with keys A K = Y, weight A K) =
      ∑ K : Keys n h with keys A K = Y, Refinement.uniform K := by
  let F := fun v : Fin n → State d h => if (fun i => (ofLex (v i)).2) = Y then (1:ℝ) else 0
  have he (K : Keys n h) : F (group A K) = if keys A K = Y then 1 else 0 := rfl
  simpa only [he,mul_ite,mul_one,mul_zero,sum_filter] using expectation_all A F

theorem adjacent {α : Type} [LinearOrder α] (f : Fin n → α)
    (hf : ∀ i j, i.val+1 = j.val → f i ≤ f j) : Monotone f := by
  cases n with
  | zero => exact fun {i} => Fin.elim0 i
  | succ n => exact Fin.monotone_iff_le_succ.mpr (fun i => hf i.castSucc i.succ rfl)

def tagged (A : Sites n d) (K : Keys n h) (i : Fin n) := toLex (A.letter i,K i)

theorem already_sorted (l : Label n d) (K : Keys n h) (hK : weight (consecutive l) K ≠ 0) :
    keys (consecutive l) K = K := by
  let A := consecutive l
  have hm : Monotone A.letter := Tuple.monotone_sort (l.2.val ∘ (Tableaux.enumerate l.1).symm)
  have ht : Monotone (tagged A K) := by
    refine adjacent _ fun i j hij => ?_
    have hi : i < j := Fin.lt_def.mpr (by omega)
    apply Prod.Lex.toLex_le_toLex'.mpr
    refine ⟨hm hi.le, fun e => ?_⟩
    by_contra! h
    change A.letter i = A.letter j at e
    change K j < K i at h
    have hv : (A.pos i:ℝ) - A.pos j = -1 := by
      change ((i.val:ℤ):ℝ) - ((j.val:ℤ):ℝ) = _
      push_cast
      rw [← hij]
      push_cast
      ring
    apply hK
    rw [weight]
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i)
      (prod_eq_zero (mem_Ioi.mpr hi) ?_))
    change pair A K i j = 0
    simp [pair,e,h,h.not_gt,hv]
  have he : group A K = tagged A K :=
    Tuple.unique_monotone (f:=tagged A K) (σ:=order A K) (τ:=Equiv.refl _)
      (RefineLists.group_mono A K) ht
  funext i
  exact congrArg (fun x => (ofLex x).2) (congrFun he i)

theorem permute (A B : Sites n d) (σ : Equiv.Perm (Fin n))
    (he : A.letter ∘ σ = B.letter) (K : Keys n h) :
    keys B (K ∘ σ) = keys A K := by
  have hc : tagged B (K ∘ σ) = tagged A K ∘ σ := by
    funext i
    change toLex (B.letter i,K (σ i)) = toLex (A.letter (σ i),K (σ i))
    rw [← he]
    rfl
  have hm : Monotone (tagged A K ∘ (order B (K ∘ σ)).trans σ) := by
    change Monotone ((tagged A K ∘ σ) ∘ order B (K ∘ σ))
    rw [← hc]
    exact RefineLists.group_mono B _
  have he' := Tuple.unique_monotone hm (show Monotone (tagged A K ∘ order A K) from
    RefineLists.group_mono A K)
  funext i
  exact congrArg (fun x => (ofLex x).2) (congrFun he' i)

theorem uniform_permute (A B : Sites n d) (σ : Equiv.Perm (Fin n))
    (he : A.letter ∘ σ = B.letter) (Y : Keys n h) :
    (∑ K : Keys n h with keys B K = Y, Refinement.uniform K) =
    ∑ K : Keys n h with keys A K = Y, Refinement.uniform K := by
  let e : Keys n h ≃ Keys n h := Equiv.arrowCongr σ.symm (Equiv.refl _)
  rw [sum_filter,sum_filter,← Equiv.sum_comp e]
  refine sum_congr rfl fun K _ => ?_
  change (if keys B (K ∘ σ) = Y then Refinement.uniform K else 0) = _
  rw [permute A B σ he]

theorem reference (l : Label n d) (Y : Keys n h) :
    (∑ K : Keys n h with keys (sites l) K = Y, weight (sites l) K) =
      weight (RefineCode.consecutive l) Y := by
  let σ := (Tuple.sort (l.2.val ∘ (Tableaux.enumerate l.1).symm)).trans
    ((Tableaux.enumerate l.1).symm.trans (SchurCode.rowMajor l.1).symm)
  have he : (sites l).letter ∘ σ = (RefineCode.consecutive l).letter := by
    funext i
    change l.2.val (SchurCode.rowMajor l.1 (σ i)) = letters l.2 i
    simp only [σ,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  rw [distribution,← uniform_permute _ _ σ he,← distribution,sum_filter]
  refine (sum_congr rfl (g:=fun K => if K = Y then weight (RefineCode.consecutive l) K else 0)
    (fun K _ => ?_)).trans (sum_ite_eq' _ _ _ |>.trans (if_pos (mem_univ Y)))
  by_cases hz : weight (RefineCode.consecutive l) K = 0
  · simp [hz]
  · rw [already_sorted l K hz]

end FourierSchur.RefineSorted

end
end

-- Refine Match Distance
section

/-! # Theorem 4.2. Distance before inverse reference-state preparation

The retained cell order makes the physical record map injective even
when keys collide. On strictly sorted keys the amplitudes agree exactly.
Only normalization and positivity are needed on the remaining records. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys Model BitCircuit NandCompiler
variable {n d h : ℕ}

theorem unsort_injective (l : Label n d) {T U : SYT l.1} (ht : Refines l.2 T)
    (hu : Refines l.2 U) {K J : Keys n h} (hk : good l K) (hj : good l J)
    (e : unsort l T K = unsort l U J) : T = U ∧ K = J := by
  have hp := congrArg (sorted l) e
  rw [sorted_unsort l T ht K hk,sorted_unsort l U hu J hj] at hp
  obtain ⟨ek,et⟩ := Prod.mk.inj (Prod.mk.inj hp).2
  exact ⟨tab_injective _ et,ek⟩

theorem vec_prod {α β : Type} [Fintype α] [Fintype β] {w : ℕ}
    (x : α × β → Bits w) (a : α → ℝ) (b : β → ℝ) :
    vec x (fun p => a p.1 * b p.2) =
      ∑ i, (a i : ℂ) • ∑ j, (b j : ℂ) • ket (x (i,j)) := by
  rw [vec,Fintype.sum_prod_type]
  simp only [Finset.smul_sum,Complex.ofReal_mul,smul_smul]

theorem reference_mass (l : Label n d) (h : ℕ) (P : Keys n h → Prop) :
    (∑ p : SYT l.1 × Keys n h with P p.2,
      ((Canonical.vectors l.1 l.2).coeff p.1 * Real.sqrt (weight (consecutive l) p.2)) ^ 2) =
      ∑ K : Keys n h with P K, weight (consecutive l) K := by
  rw [sum_filter,Fintype.sum_prod_type]
  simp_rw [mul_pow,Real.sq_sqrt (weight_nonneg _ _),← sum_filter,← mul_sum]
  rw [← sum_mul,(Canonical.vectors l.1 l.2).norm_sq,one_mul]

theorem reference_lower (l : Label n d) (L : ℕ) :
    1 - ((n:ℝ) / ((2:ℝ)^L)^2)^2/2 ≤
      ∑ p : SYT l.1 × Keys n (4*L) with good l p.2,
        ((Canonical.vectors l.1 l.2).coeff p.1 * Real.sqrt (weight (consecutive l) p.2)) ^ 2 := by
  rw [reference_mass,show ((n:ℝ)/((2:ℝ)^L)^2)^2/2 = (n:ℝ)^2/(2*(2:ℝ)^(4*L)) by
    rw [mul_comm 4 L,pow_mul]
    ring]
  apply (RefineDenominator.mass l (4*L)).trans_eq
  exact sum_congr rfl fun K hK => (consecutive_weight l K (mem_filter.mp hK).2).symm

theorem distance (l : Label n d) (L : ℕ) :
    ‖(∑ K : Keys n (4*L), (Real.sqrt (weight (sites l) K):ℂ) • ket (code (sorted l K))) -
      (∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) •
        ∑ K : Keys n (4*L), (Real.sqrt (weight (consecutive l) K):ℂ) •
          ket (code (data l,K,tab T)))‖ ≤ (n:ℝ)/((2:ℝ)^L)^2 := by
  let x := fun K : Keys n (4*L) => code (sorted l K)
  let y := fun p : SYT l.1 × Keys n (4*L) => code (data l,p.2,tab p.1)
  let a := fun K : Keys n (4*L) => Real.sqrt (weight (sites l) K)
  let b := fun K : Keys n (4*L) => Real.sqrt (weight (consecutive l) K)
  let c := (Canonical.vectors l.1 l.2).coeff
  suffices hi : ‖vec x a - vec y (fun p => c p.1 * b p.2)‖ ≤ (n:ℝ)/((2:ℝ)^L)^2 by
    rw [vec_prod] at hi
    exact hi
  refine matched_distance x a y (fun p => c p.1 * b p.2)
    (Encoding.inj.comp (sorted_injective l _)) ?_ (fun _ => Real.sqrt_nonneg _) ?_ ?_ ?_
    (fun p => good l p.2) ?_ _ (by positivity) (reference_lower l L)
  · rintro ⟨T,K⟩ ⟨U,J⟩ e
    obtain ⟨ek,et⟩ := Prod.mk.inj (Prod.mk.inj (Encoding.inj e)).2
    exact Prod.ext (tab_injective _ et) ek
  · rintro ⟨T,K⟩
    refine mul_nonneg ?_ (Real.sqrt_nonneg _)
    by_cases ht : Refines l.2 T
    · exact ((Canonical.vectors l.1 l.2).positive T ht).le
    · exact ((Canonical.vectors l.1 l.2).support T ht).ge
  · simp only [a,Real.sq_sqrt (weight_nonneg _ _),weight_sum]
  · simpa only [filter_true,weight_sum] using
      reference_mass l (4*L) (fun _ => True)
  · rintro ⟨T,K⟩ hk hn
    have ht : Refines l.2 T := by
      by_contra ht
      exact hn (by simp only [c,(Canonical.vectors l.1 l.2).support T ht,zero_mul])
    refine ⟨unsort l T K,?_,unsort_amplitude l T ht K hk⟩
    exact congrArg code (sorted_unsort l T ht K hk)

end FourierSchur.RefineMatch

end
end

-- Schur Trim Code
section

/-! # Lemma 3.1. Variable length output labels in fixed registers -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurTrim
open Tableaux BitCircuit
open LabelConversion (Packed Record raw tableau fullInput)
variable {n d k : ℕ}

abbrev Label (n d : ℕ) := Σ k : Fin (n+1), SchurLabel k.val d
abbrev Layout (n d : ℕ) :=
  Fin (n+1) × Packed n (Record n d) × Packed n (Fin n × Fin n)

def keep (h : k ≤ n) (p : Fin k × Fin k) := (Fin.castLE h p.1, Fin.castLE h p.2)

theorem keep_inj (h : k ≤ n) : Function.Injective (keep h) := by
  intro p q h'
  obtain ⟨a,b⟩ := Prod.mk.inj h'
  exact Prod.ext (Fin.castLE_injective h a) (Fin.castLE_injective h b)

theorem fits (x : Label n d) : x.1.val ≤ n := Nat.le_of_lt_succ x.1.isLt

variable [NeZero n] [NeZero d]

def records (x : Label n d) (i : Fin n) : Record n d :=
  if h : i.val < x.1.val then
    let r := raw (tableau x.2) ⟨i.val,h⟩
    (keep (fits x) r.1, r.2)
  else ((0,0),0)

def positions (x : Label n d) (i : Fin n) : Fin n × Fin n :=
  if h : i.val < x.1.val then keep (fits x) (SchurCode.position x.2 ⟨i.val,h⟩)
  else (0,0)

def out (x : Label n d) : Layout n d := (x.1,⟨records x⟩,⟨positions x⟩)

theorem out_injective : Function.Injective (out (n:=n) (d:=d)) := by
  rintro ⟨k,x⟩ ⟨j,y⟩ e
  have ek : k = j := congrArg Prod.fst e
  subst j
  have er (i : Fin k.val) : raw (tableau x) i = raw (tableau y) i := by
    have h := congrArg (fun z : Layout n d =>
      z.2.1.data (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)) e
    simp only [out,records,Fin.val_castLE,dif_pos i.isLt,Fin.eta] at h
    exact Prod.ext (keep_inj _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have ep (i : Fin k.val) : SchurCode.position x i = SchurCode.position y i := by
    have h := congrArg (fun z : Layout n d =>
      z.2.2.data (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)) e
    simp only [out,positions,Fin.val_castLE,dif_pos i.isLt,Fin.eta] at h
    exact keep_inj _ h
  have hxy : fullInput x = fullInput y :=
    Prod.ext (congrArg Packed.mk (funext er)) (congrArg Packed.mk (funext ep))
  have h : x = y := SchurCode.output_injective (by
    rw [← LabelConversion.full_input_bits,← LabelConversion.full_input_bits,hxy])
  rw [h]

def encoded (n d : ℕ) [NeZero n] [NeZero d] : Label n d ↪ Model.Bits (BitCircuit.width (Layout n d)) :=
  ⟨fun x => code (out x), fun _ _ h => out_injective (Encoding.inj h)⟩

end FourierSchur.SchurTrim

end
end

-- Small Valid Base
section

/-! # Lemma A.7. Coordinate labels and the predecessor conditions for Young paths -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallValid
open Tableaux

abbrev Path (k : ℕ) := LabelConversion.Packed k (Fin k × Fin k)
abbrev Label (k : ℕ) := Path k × Path k
abbrev Point (m : ℕ) := Fin m × Fin m
abbrev Array (k m : ℕ) := Fin k → Point m

variable {k m : ℕ} {s : Shape k}

def path (T : SYT s) : Path k := ⟨fun i => (T.val.symm i).val⟩

def label (x : FourierLabel k) : Label k := (path x.2.1,path x.2.2)

theorem path_mem (T : SYT s) (i : Fin k) : (path T).data i ∈ s.val :=
  (T.val.symm i).property

theorem path_image (T : SYT s) : Finset.univ.image (path T).data = s.val := by
  ext p
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact path_mem T i
  intro h
  exact Finset.mem_image.mpr ⟨T.val ⟨p,h⟩,Finset.mem_univ _,by simp [path]⟩

theorem path_injective : Function.Injective (path (s:=s)) := by
  intro T U h
  apply Subtype.ext
  have e : T.val.symm = U.val.symm := Equiv.ext fun i =>
    Subtype.ext (congrArg (fun p : Path k => p.data i) h)
  exact congrArg Equiv.symm e

theorem label_injective : Function.Injective (label (k:=k)) := by
  rintro ⟨s,T,U⟩ ⟨r,P,Q⟩ h
  change (path T,path U) = (path P,path Q) at h
  have hp : path T = path P := congrArg Prod.fst h
  have hs : s = r := Subtype.ext ((path_image T).symm.trans
    ((congrArg (fun p : Path k => Finset.univ.image p.data) hp).trans (path_image P)))
  subst r
  have hq : path U = path Q := congrArg Prod.snd h
  rw [path_injective hp,path_injective hq]

def Prev (b : Bool) (p q : Point m) : Prop :=
  if b then p.1 = q.1 ∧ p.2.val+1 = q.2.val
  else p.1.val+1 = q.1.val ∧ p.2 = q.2

def edge (b : Bool) (p : Point m) : ℕ := if b then p.2.val else p.1.val

def Valid (x : Array k m) : Prop :=
  Function.Injective x ∧ ∀ i b, edge b (x i) = 0 ∨ ∃ j < i, Prev b (x j) (x i)

def PairValid (x y : Array k m) : Prop :=
  Valid x ∧ Valid y ∧ ∀ i, ∃ j, y j = x i

end FourierSchur.SmallValid

end
end

-- Dyadic Sign
section

/-! A signed fixed-point coefficient is the exact mean of binary phases.
One additional fair bit chooses the real or imaginary component. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.DyadicSign
open BitCircuit ElementaryFixed

variable {p : ℕ}

scoped instance finiteBits (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

theorem card (w : ℕ) : Fintype.card (BitVec w) = 2^w := by
  simpa using Fintype.card_congr (BitVec.equivFin (m:=w)).toEquiv

abbrev R (p : ℕ) := BitVec (p+1) × Bool

def choose (z : C p) (b : Bool) := if b then z.2 else z.1

def pass (x : W p) (j : BitVec (p+1)) : Bool :=
  decide ((j.setWidth (2*p+4)).toInt < (x+BitVec.ofInt _ (2^p)).toInt)

def predicate (v : C p × R p) := pass (choose v.1 v.2.2) v.2.1

def phase (z : C p) (r : R p) : ℂ :=
  (if r.2 then Complex.I else 1) * (if predicate (z,r) then 1 else -1)

theorem cost (p : ℕ) : HasCost (predicate (p := p)) (100*(p+1)) := by
  have z := HasCost.fst (C p) (R p)
  have r := HasCost.snd (C p) (R p)
  have b := (HasCost.snd _ _).comp r
  have t := (HasCost.fst _ _).comp r
  have u := (HasCost.snd _ _).comp z
  have v := (HasCost.fst _ _).comp z
  have y := (RoutingCircuit.select (W p)).comp (b.pair (u.pair v))
  have l := (ElementaryBits.zero_extend (p+1) (2*p+4)).comp t
  have s := (PrefixCircuit.ripple (2*p+4)).comp (y.pair (HasCost.const _
    (BitVec.ofInt (2*p+4) (2^p))))
  exact ((ElementaryBits.compare _ (by omega)).comp (l.pair s)).mono
    (by rw [width_bitvec]; omega)

theorem test (x : W p) (hx : |val x| ≤ 1) (j : BitVec (p+1)) :
    pass x j = true ↔ (j.toNat : ℤ) < x.toInt + 2^p := by
  have hl : (j.setWidth (2*p+4)).toInt = (j.toNat : ℤ) := by
    rw [← BitVec.setWidth'_eq (by omega : p+1 ≤ 2*p+4)]
    exact BitVec.toInt_setWidth'_of_lt (by omega)
  have hr : (x+BitVec.ofInt _ (2^p)).toInt = x.toInt + 2^p := by
    have e : x+BitVec.ofInt _ (2^p) = BitVec.ofInt _ (x.toInt+2^p) := by
      rw [BitVec.ofInt_add,BitVec.ofInt_toInt]
    rw [e]
    apply ElementaryBits.exact_real (by omega)
    rw [Int.cast_add,Int.cast_pow,Int.cast_ofNat,scale]
    have hx' : |(x.toInt:ℝ)| ≤ 2^p := by
      simpa [val,abs_div,div_le_iff₀ (by positivity : 0 < (2:ℝ)^p)] using hx
    have h : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
    nlinarith [(abs_le.mp hx').1,(abs_le.mp hx').2, abs_add_le (x.toInt:ℝ) (2^p),
      abs_of_nonneg (show 0 ≤ (2:ℝ)^p by positivity)]
  simp only [pass,hl,hr,decide_eq_true_eq]

theorem range_sign (n t : ℕ) (h : t ≤ n) :
    (∑ j ∈ Finset.range n, if j < t then (1:ℂ) else -1) = 2*t-n := by
  conv_lhs => rw [← Nat.add_sub_of_le h,Finset.sum_range_add]
  rw [Finset.sum_congr (s₂ := Finset.range t) (f := fun j => if j < t then (1:ℂ) else -1) rfl (g := fun _ => (1:ℂ))
    (fun i hi => if_pos (Finset.mem_range.mp hi))]
  simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_sub h]
  ring

theorem mean (x : W p) (hx : |val x| ≤ 1) :
    (∑ j : BitVec (p+1), if pass x j then (1:ℂ) else -1) = 2 * (x.toInt:ℂ) := by
  have h : |x.toInt| ≤ (2:ℤ)^p := by
    have he : |(x.toInt:ℝ)| ≤ (2:ℝ)^p := by
      simpa [val,abs_div,div_le_iff₀ (by positivity : 0 < (2:ℝ)^p)] using hx
    exact_mod_cast he
  let t := (x.toInt + (2:ℤ)^p).toNat
  have ht : (t:ℤ) = x.toInt + (2:ℤ)^p := Int.toNat_of_nonneg (by
    linarith [(abs_le.mp h).1])
  have hn : t ≤ 2^(p+1) := by
    have e : (t:ℤ) ≤ 2^(p+1) := by rw [pow_succ,ht]; linarith [(abs_le.mp h).2]
    exact_mod_cast e
  have hp (j : BitVec (p+1)) : pass x j = true ↔ j.toNat < t := by
    rw [test x hx,← ht]
    exact Int.ofNat_lt
  simp only [hp]
  have e := Equiv.sum_comp (BitVec.equivFin (m := p+1)).toEquiv
    (fun i : Fin (2^(p+1)) => if i.val < t then (1:ℂ) else -1)
  refine e.trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < t then (1:ℂ) else -1),range_sign _ _ hn]
  have hc : (t:ℂ) = (x.toInt:ℂ)+(2:ℂ)^p := by exact_mod_cast ht
  push_cast
  rw [hc,pow_succ]
  ring

theorem average (z : C p) (hz : ‖cv z‖ ≤ 1) :
    (∑ r : R p, phase z r) / (2:ℂ)^(p+2) = cv z / 2 := by
  have h₁ : |val z.1| ≤ 1 := (Complex.abs_re_le_norm (cv z)).trans hz
  have h₂ : |val z.2| ≤ 1 := (Complex.abs_im_le_norm (cv z)).trans hz
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,phase,predicate,choose,if_true,Bool.false_eq_true,if_false,one_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,mean _ h₁,mean _ h₂]
  have e : cv z = (val z.1 : ℂ) + (val z.2 : ℂ)*Complex.I := (Complex.re_add_im (cv z)).symm
  rw [e,val,val]
  push_cast
  rw [pow_add]
  field_simp
  ring

end FourierSchur.DyadicSign

end
end

-- Exact Prefix
section

/-!
# A.5. Exact ordinary and segmented prefix sums

Each flag starts a new segment at the flagged word. The output at index
zero is zero, and output index j+1 includes input j. Widening each input
by ceil(log₂(2n)) bits suffices even when there are no segment boundaries.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting FourierSchur.PrefixCircuit
namespace FourierSchur.ExactPrefix

variable {a n w : ℕ}

def digits (n a : ℕ) := a + Nat.clog 2 (2*n)

def readAt (x : Fin n → Entry a) (i : ℕ) : Entry a :=
  if hi : i < n then x ⟨i,hi⟩ else (false,0)

theorem readAt_val (x : Fin n → Entry a) (i : Fin n) : readAt x i.val = x i := by
  simp [readAt,i.isLt]

def value (x : Fin n → Entry a) : ℕ → ℕ
  | 0 => 0
  | i+1 => if (readAt x i).1 then (readAt x i).2.toNat
    else value x i + (readAt x i).2.toNat

theorem value_bound (x : Fin n → Entry a) (i : ℕ) :
    value x i + i ≤ i * 2^a := by
  induction i with
  | zero => simp [value]
  | succ i ih =>
    have h : (readAt x i).2.toNat < 2^a := (readAt x i).2.isLt
    rw [value,Nat.succ_mul]
    split <;> omega

theorem no_overflow (x : Fin n → Entry a) {i : ℕ} (hi : i ≤ n) :
    value x i < 2^digits n a := by
  cases i with
  | zero => rw [value]; exact pow_pos (by decide) _
  | succ i =>
    have h := value_bound x (i+1)
    have hl : i+1 ≤ 2^Nat.clog 2 (2*n) :=
      (show i+1 ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
    rw [digits,pow_add,mul_comm]
    exact lt_of_lt_of_le (by omega : value x (i+1) < (i+1) * 2^a)
      (Nat.mul_le_mul_right _ hl)

def widen (w : ℕ) (x : Entry a) : Entry w := (x.1,x.2.setWidth w)

def expanded (x : Fin n → Entry a) (i : ℕ) := widen (digits n a) (readAt x i)

def segments (x : Fin n → Entry a) : Fin (n+1) → BitVec (digits n a) :=
  take (n+1) (segmented (expanded x))

theorem exact_value (x : Fin n → Entry a) {i : ℕ} (hi : i ≤ n) :
    (segmented (expanded x) i).toNat = value x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := no_overflow x hi
    have he : (expanded x i).2.toNat = (readAt x i).2.toNat :=
      BitVec.toNat_setWidth_of_le (Nat.le_add_right _ _)
    change (segStep (expanded x i,segmented (expanded x) i)).toNat = _
    unfold segStep
    rw [value] at h ⊢
    change (if (readAt x i).1 then (expanded x i).2 else
      segmented (expanded x) i + (expanded x i).2).toNat = _
    split
    · exact he
    · rw [BitVec.toNat_add,he,ih (by omega),Nat.mod_eq_of_lt]
      simpa [‹(readAt x i).1 ≠ true›] using h

theorem segments_value (x : Fin n → Entry a) (j : Fin (n+1)) :
    (segments x j).toNat = value x j.val := by
  exact exact_value x (Nat.le_of_lt_succ j.isLt)

theorem segment_sum (x : Fin n → Entry a) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
    (hi : i = 0 ∨ (readAt x i).1 = true)
    (h : ∀ k, i < k → k ≤ j → (readAt x k).1 = false) :
    (segments x ⟨j+1,by omega⟩).toNat = ∑ k ∈ Finset.Icc i j, (readAt x k).2.toNat := by
  rw [segments_value]
  change value x (j+1) = _
  induction j, hij using Nat.le_induction with
  | base =>
    rw [value,Finset.Icc_self,Finset.sum_singleton]
    rcases hi with rfl|hi
    · simp [value]
    · simp [hi]
  | succ k hk ih =>
    have h₀ := h (k+1) (by omega) le_rfl
    have h₁ := ih (by omega) (fun l hl hl' => h l hl (by omega))
    have he : Finset.Icc i (k+1) = insert (k+1) (Finset.Icc i k) := by
      ext l
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [he,Finset.sum_insert (by simp),← h₁,value,if_neg (by simp [h₀]),add_comm]

/-- The relevant segment exists for every index, including before the first flag. -/
theorem segments_at (x : Fin n → Entry a) (j : Fin n) :
    ∃ i ≤ j.val, (i = 0 ∨ (readAt x i).1 = true) ∧
      (∀ k, i < k → k ≤ j.val → (readAt x k).1 = false) ∧
      (segments x j.succ).toNat = ∑ k ∈ Finset.Icc i j.val, (readAt x k).2.toNat := by
  have h : ∀ t : ℕ, ∃ i ≤ t, (i = 0 ∨ (readAt x i).1 = true) ∧
      (∀ k, i < k → k ≤ t → (readAt x k).1 = false) := by
    intro t
    induction t with
    | zero => exact ⟨0,le_rfl,Or.inl rfl,fun _ hk hk' => by omega⟩
    | succ t ih =>
      obtain ⟨i,hi,he,hu⟩ := ih
      cases ht : (readAt x (t+1)).1 with
      | false =>
        refine ⟨i,by omega,he,?_⟩
        intro k hk hk'
        by_cases he' : k = t+1
        · exact he' ▸ ht
        · exact hu k hk (by omega)
      | true => exact ⟨t+1,le_rfl,Or.inr ht,fun _ hk hk' => by omega⟩
  obtain ⟨i,hi,he,hu⟩ := h j.val
  exact ⟨i,hi,he,hu,segment_sum x hi j.isLt he hu⟩

def unmarked (x : Fin n → BitVec a) : Fin n → Entry a := fun i => (false,x i)

def ordinary (x : Fin n → BitVec a) := segments (unmarked x)

theorem ordinary_sum (x : Fin n → BitVec a) (j : Fin (n+1)) :
    (ordinary x j).toNat =
      ∑ k ∈ Finset.range j.val, if h : k < n then (x ⟨k,h⟩).toNat else 0 := by
  unfold ordinary
  rw [segments_value]
  generalize j.val = m
  induction m with
  | zero => simp [value]
  | succ m ih =>
    rw [value,Finset.sum_range_succ,ih]
    by_cases hm : m < n <;> simp [readAt,hm,unmarked]

theorem ordinary_difference (x : Fin n → BitVec a) (i : Fin n) :
    (ordinary x i.succ).toNat - (ordinary x i.castSucc).toNat = (x i).toNat := by
  rw [ordinary_sum,ordinary_sum,Fin.val_succ,Fin.val_castSucc,Finset.sum_range_succ,
    Nat.add_sub_cancel_left,dif_pos i.isLt]

theorem ripple_physical (w : ℕ) :
    Reversible (fun z : BitVec w × BitVec w => z) (fun z => (z,z.1 + z.2))
      (1157*w+384) := by
  have h : From (fun z : BitVec w × BitVec w => z) (fun z => z.1 + z.2) (6*w+2) :=
    ⟨_,ripple w,fun _ => rfl⟩
  refine realize ((From.self _).pair h) (From.self _).fst _ ?_
  simp only [width_product,width_bitvec]
  omega

theorem widen_cost (a w : ℕ) :
    HasCost (fun x : Entry a => widen w x) (w*2) := by
  have h : HasCost (fun x : Entry a => x.2.setWidth w) (w*2) := by
    apply HasCost.ofBits
    intro i
    simp only [BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and]
    by_cases hi : i.val < a
    · exact ((HasCost.snd Bool (BitVec a)).bit ⟨i.val,hi⟩).mono (by decide)
    · simp only [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hi)]
      exact HasCost.const _ false
  exact ((HasCost.fst Bool (BitVec a)).pair h).mono (by omega)

theorem expanded_cost (n a : ℕ) :
    HasCost (fun x : Fin n → Entry a => take n (expanded x)) (n*(digits n a*2)) := by
  have h := HasCost.tabulate (fun i : Fin n =>
    (widen_cost a (digits n a)).comp ((HasCost.id (Fin n → Entry a)).get i))
  have e : (fun x : Fin n → Entry a => take n (expanded x)) =
      fun x i => widen (digits n a) (x i) := by
    funext x i
    exact congrArg (widen (digits n a)) (readAt_val x i)
  rw [e]
  simpa only [Fintype.card_fin,Nat.zero_add] using h

theorem segments_cost (n a : ℕ) :
    HasCost (fun x : Fin n → Entry a => segments x)
      (2 + n*(11*digits n a+2)) := by
  obtain ⟨f,hf,e⟩ := accumulate n _ 0 (segStep_cost (digits n a))
  have h := hf.comp (expanded_cost n a)
  have he : (fun x : Fin n → Entry a => f (take n (expanded x))) = segments :=
    funext (fun x => e (expanded x))
  rw [he] at h
  exact h.mono (le_of_eq (by ring))

theorem ordinary_cost (n a : ℕ) :
    HasCost (fun x : Fin n → BitVec a => ordinary x)
      (2 + n*(11*digits n a+4)) := by
  have h : HasCost (fun x : Fin n → BitVec a => unmarked x) (n*2) := by
    have h' := HasCost.tabulate (fun i : Fin n =>
      (HasCost.const (Fin n → BitVec a) false).pair ((HasCost.id (Fin n → BitVec a)).get i))
    rw [Fintype.card_fin] at h'
    exact h'
  exact ((segments_cost n a).comp h).mono (le_of_eq (by ring))

theorem physical {A : Type} [Encoding A] (hn : 0 < n) (ha : width A ≤ 1+a)
    {f : (Fin n → A) → Fin (n+1) → BitVec (digits n a)}
    (h : HasCost f (2 + n*(11*digits n a+4))) :
    Reversible (fun x => x) (fun x => (x,f x)) (4000*n*digits n a) := by
  have hf : From (fun x => x) f (2 + n*(11*digits n a+4)) := ⟨f,h,fun _ => rfl⟩
  refine realize ((From.self _).pair hf) (From.self _).fst _ ?_
  simp only [width_product,width_function,Fintype.card_fin,width_bitvec]
  have h₁ : 1 ≤ Nat.clog 2 (2*n) := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have h₂ : width A ≤ digits n a := by unfold digits; omega
  have h₃ : 1 ≤ digits n a := by unfold digits; omega
  nlinarith [Nat.mul_le_mul_left n h₂,Nat.mul_le_mul_left n h₃,
    Nat.mul_le_mul_right (digits n a) (show 1 ≤ n from hn)]

theorem segments_physical (a : ℕ) (hn : 0 < n) :
    Reversible (fun x : Fin n → Entry a => x) (fun x => (x,segments x))
      (4000*n*(a+Nat.clog 2 (2*n))) := by
  exact physical hn le_rfl ((segments_cost n a).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))

theorem ordinary_physical (a : ℕ) (hn : 0 < n) :
    Reversible (fun x : Fin n → BitVec a => x) (fun x => (x,ordinary x))
      (4000*n*(a+Nat.clog 2 (2*n))) := by
  exact physical hn (Nat.le_add_left _ _) (ordinary_cost n a)

end FourierSchur.ExactPrefix

end
end

-- Reach From Block
section

/-! Exchange unequal-width registers while preserving every ancillary wire. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Reach
open Model NandCompiler

variable {n m u N : ℕ}

def leading (N : ℕ) (x : Bits n) : Bits N :=
  fun i => if hi : i.val < n then x ⟨i,hi⟩ else false

theorem leading_ext (x : Bits n) (y : Bits N)
    (h : ∀ i j, (i : Fin N).val = (j : Fin n).val → y i = x j)
    (hz : ∀ i, n ≤ i.val → y i = false) :
    y = leading N x := by
  funext i
  unfold leading
  split
  · exact h i _ rfl
  · exact hz i (by omega)

theorem leading_join (x : Bits n) (m : ℕ) : join x (zeros m) = leading (n+m) x := by
  apply bits_ext
  · intro i
    rw [join_left]
    exact (dif_pos i.isLt : leading (n+m) x (left n m i) = x i).symm
  · intro j
    rw [join_right]
    exact (dif_neg (Nat.not_lt.mpr (Nat.le_add_right n j.val)) :
      leading (n+m) x (right n m j) = false).symm

theorem leading_more (x : Bits n) (h : n ≤ N) (u : ℕ) :
    join (leading N x) (zeros u) = leading (N+u) x := by
  apply bits_ext
  · intro i
    rw [join_left]
    rfl
  · intro j
    rw [join_right]
    exact (dif_neg (Nat.not_lt.mpr (h.trans (Nat.le_add_right N j.val))) :
      leading (N+u) x (right N u j) = false).symm

def rotate (n m : ℕ) : Equiv.Perm (Fin (n+m)) :=
  (finCongr (Nat.add_comm n m)).trans
    (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))

theorem rotate_join (x : Bits n) (y : Bits m) :
    join x y ∘ rotate n m = leading (n+m) (join y x) := by
  apply leading_ext
  · intro i j hij
    have hi : finCongr (Nat.add_comm n m) i = j := Fin.ext hij
    simp only [Function.comp_apply,rotate,Equiv.trans_apply,hi]
    obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).surjective j
    rw [Equiv.symm_apply_apply]
    cases k with
    | inl k => exact (join_right x y k).trans (join_left y x k).symm
    | inr k => exact (join_left x y k).trans (join_right y x k).symm
  · intro i hi
    omega

theorem rotate_zeros (n : ℕ) (y : Bits m) :
    join (zeros n) y ∘ rotate n m = leading (n+m) y := by
  rw [rotate_join,leading_join]
  funext i
  rw [leading,dif_pos (show i.val < m + n by omega)]
  rfl

def frontPerm (p : Equiv.Perm (Fin n)) (u : ℕ) : Equiv.Perm (Fin (n+u)) :=
  finSumFinEquiv.symm.trans ((p.sumCongr (Equiv.refl _)).trans finSumFinEquiv)

theorem front_left (p : Equiv.Perm (Fin n)) (i : Fin n) :
    frontPerm p u (left n u i) = left n u (p i) := by
  simp [frontPerm,left]

theorem front_right (p : Equiv.Perm (Fin n)) (i : Fin u) :
    frontPerm p u (right n u i) = right n u i := by
  simp [frontPerm,right]

theorem front_permutation (p : Equiv.Perm (Fin n)) (u : ℕ) :
    ∃ c : Circuit (n+u), c.length ≤ n ∧ ∀ (x : Bits n) (y : Bits u),
      run c (ket (join x y)) = ket (join (x ∘ p) y) := by
  let S := Finset.univ.image (left n u)
  have h : ∀ i, i ∉ S → frontPerm p u i = i := by
    intro i hi
    obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin u ≃ Fin (n+u)).surjective i
    cases k with
    | inl j => exact False.elim (hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    | inr j => exact front_right p j
  obtain ⟨c,hc,ec⟩ := wire_subset S _ h
  refine ⟨c,hc.trans (Finset.card_image_le.trans (by simp)),?_⟩
  intro x y
  rw [ec]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [Function.comp_apply,front_left,join_left,join_left]
    rfl
  · intro i
    rw [Function.comp_apply,front_right,join_right,join_right]

end FourierSchur.Reach

end
end

-- Fisher Order
section

/-!
# Lemma 4.3. Exact enumeration with retained list boundaries

A boundary map gives the first index of the list containing each wire.
Singleton lists, in particular padding positions, are fixed. Empty
lists have no addresses. An insertion digit at i ranges exactly from
the start of its list to i, independently of all other digits.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.Fisher

variable {w : ℕ} (s : Word w → Word w)

def Boundaries : Prop :=
  (∀ i, s i ≤ i) ∧ ∀ i j, s i ≤ j → j ≤ i → s j = s i

abbrev Choices := {t : Word w → Word w // ∀ i, s i ≤ t i ∧ t i ≤ i}

abbrev Orders := {p : Equiv.Perm (Word w) // ∀ i, s (p i) = s i}

theorem choice_valid (t : Choices s) : Valid t.val := by
  exact fun i => (t.property i).2

theorem swap_preserves {i j : Word w} (h : s j = s i) (x : Word w) :
    s (Equiv.swap i j x) = s x := by
  by_cases hi : x = i
  · rw [hi,Equiv.swap_apply_left,h]
  by_cases hj : x = j
  · rw [hj,Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem preserves (hs : Boundaries s) (t : Choices s) (k : ℕ) (i : Word w) :
    s (block t.val 0 k i) = s i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [block,Equiv.Perm.mul_apply,swap_preserves s
      (hs.2 _ _ (t.property _).1 (t.property _).2),ih]

theorem block_congr (t u : Word w → Word w) (k : ℕ)
    (h : ∀ i, i.val < k → t i = u i) :
    block t 0 k = block u 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [block,block,ih (fun i hi => h i (by omega)),Nat.zero_add,h _ (by
      change k % 2^w < k+1
      exact Nat.lt_succ_of_le (Nat.mod_le _ _))]

theorem block_inj (t u : Word w → Word w) (ht : Valid t) (hu : Valid u) (k : ℕ)
    (hk : k ≤ 2^w) (h : block t 0 k = block u 0 k) :
    ∀ i, i.val < k → t i = u i := by
  induction k with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ k ih =>
    have ha := addr_val (w:=w) (i:=k) hk
    rw [block,block,Nat.zero_add] at h
    have e := DFunLike.congr_fun h (addr w k)
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      block_above t 0 ht k _ (by omega),block_above u 0 hu k _ (by omega),
      Equiv.swap_apply_left,Equiv.swap_apply_left] at e
    rw [e] at h
    have h' := ih (by omega) (mul_left_cancel h)
    intro i hi
    by_cases he : i.val = k
    · rw [show i = addr w k from Fin.ext (he.trans ha.symm),e]
    exact h' i (by omega)

/-- Peel off the largest source, leaving a permutation fixing that source. -/
theorem factor (hs : Boundaries s) (k : ℕ) (hk : k ≤ 2^w)
    (p : Equiv.Perm (Word w)) (hp : ∀ i, s (p i) = s i) (hf : ∀ i, k ≤ i.val → p i = i) :
    ∃ t : Choices s, block t.val 0 k = p := by
  induction k generalizing p with
  | zero =>
    refine ⟨⟨id,fun i => ⟨hs.1 i,le_rfl⟩⟩,?_⟩
    exact Equiv.ext (fun i => (hf i (Nat.zero_le _)).symm)
  | succ k ih =>
    let a := addr w k
    have ha : a.val = k := addr_val hk
    have hpa : p a ≤ a := by
      by_contra! h
      have hkpa : k < (p a).val := ha ▸ (show a.val < (p a).val from h)
      have he := p.injective (hf (p a) hkpa)
      exact h.ne he.symm
    let q := Equiv.swap a (p a) * p
    have hq : ∀ i, s (q i) = s i :=
      fun i => (swap_preserves s (hp a) (p i)).trans (hp i)
    have hqf : ∀ i, k ≤ i.val → q i = i := by
      intro i hi
      by_cases he : i = a
      · subst i
        exact Equiv.swap_apply_right _ _
      change Equiv.swap a (p a) (p i) = i
      have hlt : a < i := lt_of_le_of_ne (Fin.le_def.mpr (ha.le.trans hi)) (Ne.symm he)
      have hklt : k < i.val := ha ▸ (show a.val < i.val from hlt)
      rw [hf i hklt,Equiv.swap_apply_of_ne_of_ne he (hpa.trans_lt hlt).ne']
    obtain ⟨t,ht⟩ := ih (by omega) q hq hqf
    let u := Function.update t.val a (p a)
    have hu : ∀ i, s i ≤ u i ∧ u i ≤ i := by
      intro i
      by_cases he : i = a
      · subst i
        rw [show u a = p a from Function.update_self ..]
        exact ⟨(hp a) ▸ hs.1 (p a),hpa⟩
      · rw [show u i = t.val i from Function.update_of_ne he ..]
        exact t.property i
    have e : block u 0 k = block t.val 0 k :=
      block_congr u t.val k (fun i hi => Function.update_of_ne (show i ≠ a from (Fin.lt_def.mpr (hi.trans_eq ha.symm)).ne) ..)
    refine ⟨⟨u,hu⟩,?_⟩
    change block u 0 (k+1) = p
    rw [block,Nat.zero_add,e,ht]
    change Equiv.swap a (u a) * (Equiv.swap a (p a) * p) = p
    rw [show u a = p a from Function.update_self ..,← mul_assoc,Equiv.swap_mul_self,one_mul]

def toOrder (hs : Boundaries s) (t : Choices s) : Orders s :=
  ⟨block t.val 0 (2^w),preserves s hs t _⟩

theorem order_bijective (hs : Boundaries s) : Function.Bijective (toOrder s hs) := by
  constructor
  · intro t u e
    apply Subtype.ext
    exact funext (fun i => block_inj t.val u.val (choice_valid s t) (choice_valid s u)
      (2^w) le_rfl (congrArg Subtype.val e) i i.isLt)
  · intro p
    obtain ⟨t,ht⟩ := factor s hs (2^w) le_rfl p.val p.property
      (fun i hi => (i.isLt.not_ge hi).elim)
    exact ⟨t,Subtype.ext ht⟩

def orderEquiv (hs : Boundaries s) : Choices s ≃ Orders s :=
  Equiv.ofBijective _ (order_bijective s hs)

theorem orderEquiv_apply (hs : Boundaries s) (t : Choices s) :
    (orderEquiv s hs t).val = block t.val 0 (2^w) := by
  rfl

end FourierSchur.Fisher

end
end
