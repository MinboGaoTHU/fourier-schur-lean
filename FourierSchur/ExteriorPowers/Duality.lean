import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.CircuitPrimitives.SmallUniformBoost
import FourierSchur.Gaussian.RowCircuit
set_option Elab.async true

-- Exterior Power Wire Dual
section

/-! Matrix-unit intertwining for the same signed complement kernel used in
the physical Hodge circuit. No change of basis on the alternating input. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec RectHodge Finset
variable {k n d r : ℕ} {m : Word k r} {u : Word n r} {a : Word k d} {b : Word n d}

theorem transpose (i j : Fin d) (f g : Word n d → ℂ) :
    ∑ x, f x * total i j g x = ∑ x, total j i f x * g x := by
  simp only [total,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_ite,mul_zero,ite_mul,zero_mul,← sum_filter]
  refine sum_bij' (fun x _ => Function.update x p j)
    (fun y _ => Function.update y p i) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intros; simp
  · intro x hx
    rw [Function.update_idem,← (mem_filter.mp hx).2,Function.update_eq_self]
  · intro y hy
    rw [Function.update_idem,← (mem_filter.mp hy).2,Function.update_eq_self]
  · intro x hx
    rw [Function.update_idem,← (mem_filter.mp hx).2,Function.update_eq_self]

theorem left (x : Word k d) (y : Word n d) (p : Fin k) (j : Fin d) :
    Function.update (Fin.append x y) (Fin.castAdd n p) j =
      Fin.append (Function.update x p j) y := by
  funext t
  obtain ⟨t|t,rfl⟩ := finSumFinEquiv.surjective t
  · change Function.update (Fin.append x y) (Fin.castAdd n p) j (Fin.castAdd n t) =
      Fin.append (Function.update x p j) y (Fin.castAdd n t)
    simp [Function.update_apply,Fin.ext_iff]
  · change Function.update (Fin.append x y) (Fin.castAdd n p) j (Fin.natAdd k t) =
      Fin.append (Function.update x p j) y (Fin.natAdd k t)
    have h : Fin.natAdd k t ≠ Fin.castAdd n p := by
      intro he
      have : k + t.val = p.val := congrArg Fin.val he
      omega
    rw [Function.update_of_ne h,Fin.append_right,Fin.append_right]

theorem right (x : Word k d) (y : Word n d) (p : Fin n) (j : Fin d) :
    Function.update (Fin.append x y) (Fin.natAdd k p) j =
      Fin.append x (Function.update y p j) := by
  funext t
  obtain ⟨t|t,rfl⟩ := finSumFinEquiv.surjective t
  · change Function.update (Fin.append x y) (Fin.natAdd k p) j (Fin.castAdd n t) =
      Fin.append x (Function.update y p j) (Fin.castAdd n t)
    have h : Fin.castAdd n t ≠ Fin.natAdd k p := by
      intro he
      have : t.val = k + p.val := congrArg Fin.val he
      omega
    rw [Function.update_of_ne h,Fin.append_left,Fin.append_left]
  · change Function.update (Fin.append x y) (Fin.natAdd k p) j (Fin.natAdd k t) =
      Fin.append x (Function.update y p j) (Fin.natAdd k t)
    simp [Function.update_apply,Fin.ext_iff]

theorem kernel_total (hf : fills m u a b) (i j : Fin d) (x : Word k d) (y : Word n d) :
    total i j (fun z => kernel m u a b z y) x + total i j (kernel m u a b x) y =
      if i = j then (r : ℂ) * kernel m u a b x y else 0 := by
  have h := top _ hf (signed_covariant hf) i j (Fin.append x y)
  rw [total,Fin.sum_univ_add] at h
  simp only [Fin.append_left,Fin.append_right,left,right] at h
  exact h

theorem intertwine (hf : fills m u a b) (i j : Fin d) (f : Word n d → ℂ) (x : Word k d) :
    total i j (hodge m u a b f) x + hodge m u a b (total j i f) x =
      if i = j then (r : ℂ) * hodge m u a b f x else 0 := by
  have h₁ : total i j (hodge m u a b f) x =
      (∑ y, f y * total i j (fun z => kernel m u a b z y) x) / (factor m u:ℂ) := by
    simp only [total,hodge,mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_div]
    apply sum_congr rfl
    intro p _
    by_cases hp : x p = i <;> simp [hp]
  rw [h₁,hodge,← transpose,← add_div,← sum_add_distrib]
  simp only [← mul_add,kernel_total hf]
  by_cases h : i = j
  · simp only [if_pos h,hodge,← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun y _ => mul_left_comm _ _ _
  · simp [h]

end FourierSchur.ExteriorPowerWire

end
end

-- Exterior Power Wire Joint
section

/-! Conjugating the physical two-word Hamiltonian using the Hodge kernel.
The identities act on the whole joint Hilbert space, including entangled
inputs and vectors outside the alternating sector. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec RectHodge Finset WordCasimir HaarPair Collective
variable {k n d r l : ℕ} {m : Word k r} {u : Word n r} {a : Word k d} {b : Word n d}

theorem read_E (i j : Fin d) (v : V n d) :
    vec n d (E n i j v) = total i j (vec n d v) := by
  funext y
  simp only [E,units,LinearMap.sum_apply,map_sum,Finset.sum_apply,
    SiteRestriction.site_coeff,total]

def change (l : ℕ) (m : Word k r) (u : Word n r) (a : Word k d) (b : Word n d) :
    Joint l n d →ₗ[ℂ] Joint l k d where
  toFun v := WithLp.toLp 2 fun p => hodge m u a b (fun y => v (p.1,y)) p.2
  map_add' v w := by
    ext ⟨x,y⟩
    simp [hodge,add_mul,sum_add_distrib,add_div]
  map_smul' c v := by
    ext ⟨x,y⟩
    simp [hodge,mul_assoc]
    rw [← Finset.mul_sum, mul_div_assoc]

theorem first_change (v : Joint l n d) (y : Word k d) :
    first y (change l m u a b v) =
      ∑ z, (kernel m u a b y z / (factor m u:ℂ)) • first z v := by
  apply (vec l d).injective
  funext x
  rw [read_first]
  change hodge m u a b (fun z => v (x,z)) y = _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read_first,
    hodge,sum_div]
  exact sum_congr rfl fun z _ => by ring

theorem left_change (i j : Fin d) (v : Joint l n d) :
    HaarPair.left i j (change l m u a b v) = change l m u a b (HaarPair.left i j v) := by
  ext ⟨x,y⟩
  have h : first y (HaarPair.left i j (change l m u a b v)) =
      first y (change l m u a b (HaarPair.left i j v)) := by
    rw [first_left,first_change,first_change]
    simp only [map_sum,map_smul,first_left]
  apply_fun vec l d at h
  rw [read_first,read_first] at h
  exact congrFun h x

theorem right_coeff (i j : Fin d) (v : Joint l n d) (x : Word l d) (z : Word n d) :
    HaarPair.right i j v (x,z) = total i j (fun y => v (x,y)) z := by
  change vec n d (E n i j (second x v)) z = _
  rw [read_E,read_second]

theorem right_change (hf : fills m u a b) (i j : Fin d) (v : Joint l n d) :
    HaarPair.right i j (change l m u a b v) + change l m u a b (HaarPair.right j i v) =
      if i = j then (r:ℂ) • change l m u a b v else 0 := by
  ext ⟨x,y⟩
  rw [PiLp.add_apply,right_coeff]
  change total i j (hodge m u a b (fun z => v (x,z))) y +
    hodge m u a b (fun z => HaarPair.right j i v (x,z)) y = _
  simp only [right_coeff,intertwine hf]
  split <;> rfl

theorem trace_left (v : Joint l n d) :
    ∑ i : Fin d, HaarPair.left i i v = (l:ℂ) • v := by
  ext ⟨x,y⟩
  have h : first y (∑ i : Fin d, HaarPair.left i i v) = first y ((l:ℂ) • v) := by
    rw [map_sum,map_smul]
    simp only [first_left,E,← LinearMap.sum_apply,units_trace,card_univ,Fintype.card_fin]
    simp [Nat.cast_smul_eq_nsmul]
  apply_fun vec l d at h
  rw [read_first,read_first] at h
  exact congrFun h x

def H (l n d : ℕ) (neg : Bool) : Joint l n d →L[ℂ] Joint l n d :=
  LinearMap.toContinuousLinearMap (if neg then contractSum HaarPair.left HaarPair.right
   else swapSum HaarPair.left HaarPair.right : Module.End ℂ (Joint l n d))

theorem group (hf : fills m u a b) (v : Joint l n d) :
    H l k d false (change l m u a b v) + change l m u a b (H l n d true v) =
      (r:ℂ) • (l:ℂ) • change l m u a b v := by
  change (swapSum HaarPair.left HaarPair.right : Module.End ℂ (Joint l k d))
    (change l m u a b v) + change l m u a b
      ((contractSum HaarPair.left HaarPair.right : Module.End ℂ (Joint l n d)) v) = _
  simp only [swapSum,contractSum,LinearMap.sum_apply,Module.End.mul_apply,map_sum,
    ← sum_add_distrib,← left_change]
  rw [← trace_left,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hx (j : Fin d) :
      HaarPair.left j i (HaarPair.right i j (change l m u a b v)) +
      HaarPair.left j i (change l m u a b (HaarPair.right j i v)) =
      if i = j then (r:ℂ) • HaarPair.left j i (change l m u a b v) else 0 := by
    rw [← map_add,right_change hf]
    split <;> simp
  simp only [hx,sum_ite_eq,mem_univ,if_true]

end FourierSchur.ExteriorPowerWire
end

/-! The central term in the conjugated generator is exactly the retained
data length. Extract it before reversing any length computation. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec RectHodge HaarPair NormedSpace QueryPrecision
variable {k n d r l : ℕ} {m : Word k r} {u : Word n r} {a : Word k d} {b : Word n d}

theorem scalar_exp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (z : ℂ) (B : E →L[ℂ] E) (x : E) :
    exp (z • (1 : E →L[ℂ] E) + B) x = Complex.exp z • exp B x := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  have h := map_exp (algebraMap ℂ (E →L[ℂ] E)) (continuous_algebraMap _ _) z
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at h
  rw [exp_add_of_commute ((Commute.one_left B).smul_left z),← h,mul_apply_eq_comp,
    _root_.smul_apply,Complex.exp_eq_exp_ℂ]
  rfl

theorem phase (hr : 0 < r) (hf : fills m u a b) (t : ℝ) (v : Joint l n d) :
    change l m u a b (evolution (-(H l n d true)) r t v) =
      Complex.exp (Complex.I * t * l) • evolution (H l k d false) r t (change l m u a b v) := by
  let z : ℂ := ↑(-t / (r:ℝ)) * Complex.I
  let w := Complex.I * t * l
  have he : z * (r:ℂ) * l = -w := by
    have hn : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    simp only [z,w,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_natCast]
    field_simp
  let P := (change l m u a b).toContinuousLinearMap
  have hi (x : Joint l n d) :
      (w • (1 : Joint l k d →L[ℂ] Joint l k d) + z • H l k d false) (P x) =
      P ((z • -H l n d true) x) := by
    have hx := congrArg (z • ·) (group hf x)
    rw [smul_add,smul_smul,smul_smul,he,neg_smul] at hx
    rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,_root_.smul_apply,
      _root_.neg_apply,map_smul,map_neg,smul_neg]
    change w • change l m u a b x + z • H l k d false (change l m u a b x) =
      -(z • change l m u a b (H l n d true x))
    rw [← add_eq_zero_iff_eq_neg,add_assoc]
    exact add_eq_zero_iff_eq_neg.mpr (by rw [hx,neg_neg])
  have h := OriginalAlphabet.exp_intertwine P _ _ hi v
  rw [scalar_exp] at h
  exact h.symm

theorem corrected (hr : 0 < r) (t : ℝ) (v : Joint l (r*r) (r+r)) :
    let P := change l (copies r) (copies r) (low r) (high r)
    P (evolution (-(H l (r*r) (r+r) true)) r t v) =
      Complex.exp (Complex.I * t * l) • evolution (H l (r*r) (r+r) false) r t (P v) :=
  phase hr (fill r) t v

end FourierSchur.ExteriorPowerWire

end
end

-- Exterior Power Wire Coherent
section

/-! Both directions of the signed complement with the full data word as
spectator. The state space and linear map coincide with the swap identity. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open Tableaux HaarPair
variable {l r t : ℕ} {δ : ℝ}

abbrev Group (l r : ℕ) := {v : Joint l (r*r) (r+r) //
  (∀ x, RectSpec.alt (copies r) (fun z => v (x,z))) ∧ ‖v‖ = 1}

def physical (e : Word l (r+r) → Model.Bits t) (v : Joint l (r*r) (r+r)) :=
  joinState e (fun x => encode r (fun z => v (x,z)))

theorem complement_on_data (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10)
    (e : Word l (r+r) → Model.Bits t) (he : Function.Injective e) :
    let P := change l (copies r) (copies r) (low r) (high r)
    Close (fun v : Group l r => physical e v.val)
      (fun v => physical e (P v.val))
      (HodgeCircuit.cost (capacity r) (r+r) r δ) δ := by
  intro P
  have hu (v : Group l r) : ∑ x, ∑ z, ‖v.val (x,z)‖^2 = 1 := by
    rw [← Fintype.sum_prod_type' (fun x z => ‖v.val (x,z)‖^2)]
    have h := congrArg (fun t : ℝ => t^2) v.property.2
    simpa only [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      one_pow] using h
  exact entangled hr hδ ht e he (fun v : Group l r => fun x z => v.val (x,z))
    (fun v x => v.property.1 x) hu

theorem undo_on_data (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10)
    (e : Word l (r+r) → Model.Bits t) (he : Function.Injective e) :
    let P := change l (copies r) (copies r) (low r) (high r)
    Close (fun v : Group l r => physical e (P v.val))
      (fun v => physical e v.val)
      (HodgeCircuit.cost (capacity r) (r+r) r δ) δ :=
  (complement_on_data hr hδ ht e he).symm

end FourierSchur.ExteriorPowerWire

end
end

-- Exterior Power Wire Phase
section

/-! Compatibility with the original unrestricted and promised swap calls.
The same alternating sector survives every real-time pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec RectHodge HaarPair WordCasimir Collective QueryPrecision
open OriginalAlphabet (fullHamiltonian fullEntries interaction)
variable {l n d r D : ℕ} {m : Word n r} {v : Joint l n d}

def sector (l d : ℕ) (m : Word n r) : Submodule ℂ (Joint l n d) where
  carrier := {v | ∀ x, alt m (fun y => v (x,y))}
  zero_mem' := by intro x g hg y; simp
  add_mem' := by
    intro a b ha hb x g hg y; dsimp only
    rw [PiLp.add_apply,PiLp.add_apply,mul_add]
    exact congrArg₂ (· + ·) (ha x g hg y) (hb x g hg y)
  smul_mem' := by
    intro c a ha x g hg y; dsimp only
    rw [PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm (sign g)]
    exact congrArg (c * ·) (ha x g hg y)

theorem sector_left (hv : v ∈ sector l d m) (i j : Fin d) :
    HaarPair.left i j v ∈ sector l d m := by
  have h (x : Word l d) (y : Word n d) : HaarPair.left i j v (x,y) =
      ∑ z, entry i j x z * v (z,y) := by
    change vec l d (E l i j (first y v)) x = _
    rw [via_entry,read_first]
  intro x g hg y
  dsimp only
  rw [h,h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_left_comm (sign g)]
  exact congrArg (entry i j x z * ·) (hv z g hg y)

theorem sector_right (hv : v ∈ sector l d m) (i j : Fin d) :
    HaarPair.right i j v ∈ sector l d m := by
  intro x
  simp only [right_coeff]
  exact alt_total (hv x) i j

theorem sector_H (hv : v ∈ sector l d m) (neg : Bool) :
    H l n d neg v ∈ sector l d m := by
  cases neg
  · change (swapSum HaarPair.left HaarPair.right : Module.End ℂ (Joint l n d)) v ∈ _
    simp only [swapSum,LinearMap.sum_apply,Module.End.mul_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      sector_left (sector_right hv i j) j i
  · change (contractSum HaarPair.left HaarPair.right : Module.End ℂ (Joint l n d)) v ∈ _
    simp only [contractSum,LinearMap.sum_apply,Module.End.mul_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      sector_left (sector_right hv j i) j i

theorem sector_exp (hv : v ∈ sector l d m) (neg : Bool) (t u : ℝ) :
    evolution (H l n d neg) u t v ∈ sector l d m := by
  let S := sector l d m
  let P := S.subtypeL
  let z : ℂ := ((-t/u:ℝ):ℂ) * Complex.I
  let B : S →L[ℂ] S := ((H l n d neg).toLinearMap.restrict (p := S) (fun _ h => sector_H h neg)).toContinuousLinearMap
  have he (w : S) : (z • H l n d neg) (P w) = P ((z • B) w) := by
    rw [_root_.smul_apply,_root_.smul_apply,map_smul]; rfl
  have h := OriginalAlphabet.exp_intertwine P _ _ he (⟨v,hv⟩ : S)
  change NormedSpace.exp (z • H l n d neg) (P (⟨v,hv⟩ : S)) ∈ S
  rw [h]
  exact (fun x : S => show P x ∈ S from x.property) _

theorem width_sector (hv : v ∈ sector l d m) (hr : r ≤ D)
    (leftWidth : ∀ y, SiteWidth.Width D (first y v)) : v ∈ space l n d D :=
  ⟨leftWidth,fun x => BlockWidth.width_mono (width (hv x)) hr⟩

theorem full_eq (l n d : ℕ) (neg : Bool) : H l n d neg = fullHamiltonian l n d neg := by
  apply ContinuousLinearMap.ext
  intro v
  cases neg <;> simp only [H,fullHamiltonian,Bool.false_eq_true,if_false,if_true,swapSum,
    contractSum,LinearMap.coe_toContinuousLinearMap',LinearMap.sum_apply,Module.End.mul_apply,
    _root_.sum_apply,mul_apply_eq_comp,fullEntries]

theorem changed_pair (hv : v ∈ sector l d m) (h : v ∈ space l n d D)
    {a b : Word n d} (hf : fills m m a b) (hr : r ≤ D) :
    change l m m a b v ∈ sector l d m ∧ change l m m a b v ∈ space l n d D := by
  have hs : change l m m a b v ∈ sector l d m := fun x => alternating hf (hv x)
  refine ⟨hs,width_sector hs hr ?_⟩
  intro y
  rw [first_change]
  exact Submodule.sum_mem (TransportWords.filtration l d D 0) fun z _ =>
    Submodule.smul_mem _ _ (h.1 z)

theorem actual_call (hr : 0 < r) (hrD : r ≤ D) (t : ℝ)
    (w : Space l (r*r) (r+r) D) (hw : w.val ∈ sector l (r+r) (copies r)) :
    let P := change l (copies r) (copies r) (low r) (high r)
    ∃ z : Space l (r*r) (r+r) D, z.val = P w.val ∧
      P (evolution (-(fullHamiltonian l (r*r) (r+r) true)) r t w.val) =
        Complex.exp (Complex.I * t * l) •
          (evolution (interaction l (r*r) (r+r) D false) r t z).val ∧
      (evolution (interaction l (r*r) (r+r) D false) r t z).val ∈
        sector l (r+r) (copies r) := by
  intro P
  obtain ⟨ha,hb⟩ := changed_pair hw w.property (fill r) hrD
  let z : Space l (r*r) (r+r) D := ⟨P w.val,hb⟩
  refine ⟨z,rfl,?_⟩
  rw [← OriginalAlphabet.full_evolution,← full_eq,← full_eq]
  exact ⟨corrected hr t w.val,sector_exp ha _ _ _⟩

end FourierSchur.ExteriorPowerWire

end
end

-- Exterior Power Wire Length
section

/-! The same mask and binary time used by the physical phase gates give the
scalar correction for the swap on the two promised words. All subdivisions
have an admissible real time and their count scales with b/r. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open Tableaux HaarPair QueryPrecision ElementaryFixed BitCircuit
open OriginalAlphabet (fullHamiltonian interaction)
variable {l r b m p : ℕ}

theorem by_swaps (hr : 0 < r) (hb : r+r ≤ b) (t : W p) (ht : |val t| ≤ 1)
    (y : Model.Bits (m+1)) (hy : Clock.active y = l)
    (v : Space l (r*r) (r+r) b) (hv : v.val ∈ sector l (r+r) (copies r)) :
    let P := change l (copies r) (copies r) (low r) (high r)
    let θ := short b r (val t)
    let U := evolution (interaction l (r*r) (r+r) b false) b θ
    let x := NandCompiler.join (code t) y
    |θ| ≤ 1 ∧ calls b r * r ≤ 2*b ∧
    ∃ z : Space l (r*r) (r+r) b, z.val = P v.val ∧
      P (evolution (-(fullHamiltonian l (r*r) (r+r) true)) r (val t) v.val) =
        (Model.run (Clock.gates p m) (NandCompiler.ket x) x) •
        ((fun w => U w)^[calls b r] z).val ∧
      ((fun w => U w)^[calls b r] z).val ∈ sector l (r+r) (copies r) := by
  intro P θ U x
  have hb' : r ≤ b := by omega
  obtain ⟨z,hz,he,hs⟩ := actual_call hr hb' (val t) v hv
  have ha : Model.run (Clock.gates p m) (NandCompiler.ket x) x =
      Complex.exp (Complex.I * val t * l) := by
    unfold x
    rw [Clock.run_gates _ t ht,hy]
    simp [NandCompiler.ket]
  have hu : (fun w => U w)^[calls b r] z =
      evolution (interaction l (r*r) (r+r) b false) r (val t) z :=
    subdivide hr hb' _ _ _
  refine ⟨short_bound hr hb' ht,(call_budget hr hb').2,z,hz,?_⟩
  rw [hu,ha]
  exact ⟨he,hs⟩

end FourierSchur.ExteriorPowerWire

namespace FourierSchur.ExteriorPowerWire
open Tableaux HaarPair QueryPrecision ElementaryFixed BitCircuit
open OriginalAlphabet (fullHamiltonian interaction pad pad_norm padJoint)
variable {l r b m p : ℕ}

/-- Norm preservation on the entire alternating sector, including all data slices. -/
theorem norm_after (v : Joint l (r*r) (r+r)) (hv : v ∈ sector l (r+r) (copies r)) :
    ‖change l (copies r) (copies r) (low r) (high r) v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun x _ => ?_
  have he (z : Word (r*r) (r+r)) :
      change l (copies r) (copies r) (low r) (high r) v (x,z) =
        RectSpec.hodge (copies r) (copies r) (low r) (high r) (fun y => v (x,y)) z := rfl
  simp only [he]
  exact RectHodge.norm_sq (f:=fun y => v (x,y)) (fill r) (hv x)

def rounded (b r : ℕ) := calls b r * r

theorem envelope (hr : 0 < r) (hb : r+r ≤ b) : r+r ≤ rounded b r :=
  hb.trans (call_budget hr (by omega)).1

def letters (hr : 0 < r) (hb : r+r ≤ b) : Fin (r+r) ↪ Fin (rounded b r) :=
  ⟨Fin.castLE (envelope hr hb),Fin.castLE_injective _⟩

/-- The promised oracle may itself read the retained dyadic clock. The
alphabet rounds up by at most a factor two. Both padded word registers
are explicitly included. -/
theorem same_clock (hr : 0 < r) (hb : r+r ≤ b) (t : W p) (ht : |val t| ≤ 1)
    (y : Model.Bits (m+1)) (hy : Clock.active y = l)
    (v : Space l (r*r) (r+r) b) (hv : v.val ∈ sector l (r+r) (copies r))
    (hn : ‖v‖ = 1) :
    let B := rounded b r
    let P := change l (copies r) (copies r) (low r) (high r)
    let U := evolution (interaction l (r*r) B B false) B (val t)
    let x := NandCompiler.join (code t) y
    b ≤ B ∧ B ≤ 2*b ∧ l ≤ B^2 ∧ r*r ≤ B^2 ∧
    let e := letters hr hb
    ∃ z : Space l (r*r) B B,
      z.val = padJoint l (r*r) e (P v.val) ∧ ‖z‖ = 1 ∧
      padJoint l (r*r) e (P (evolution (-(fullHamiltonian l (r*r) (r+r) true)) r (val t) v.val)) =
        (Model.run (Clock.gates p m) (NandCompiler.ket x) x) •
          ((fun w => U w)^[calls b r] z).val := by
  intro B P U x
  have h : b ≤ B ∧ B ≤ 2*b := call_budget hr (by omega)
  let e := letters hr hb
  obtain ⟨_,_,z,hz,he,_⟩ := by_swaps hr hb t ht y hy v hv
  rw [subdivide hr (show r ≤ b by omega)] at he
  have hn' : ‖z‖ = 1 := by
    change ‖z.val‖ = 1
    rw [hz,norm_after _ hv]
    exact hn
  have hc := caps hb v hn
  have hw : b^2 ≤ B^2 := Nat.pow_le_pow_left h.1 2
  refine ⟨h.1,h.2,hc.1.trans hw,hc.2.trans hw,pad l (r*r) e h.1 z,?_,?_,?_⟩
  · exact congrArg (padJoint l (r*r) e) hz
  · rw [pad_norm,hn']
  · have hu : (fun w => U w)^[calls b r] (pad l (r*r) e h.1 z) =
        pad l (r*r) e h.1 (evolution (interaction l (r*r) (r+r) b false) r (val t) z) :=
      (same_time hr (show 0 < calls b r from Nat.succ_pos _) (interaction l (r*r) B B false)
        (val t) (pad l (r*r) e h.1 z)).trans
        (embed_flow e h.1 (by exact_mod_cast hr : (0:ℝ) < r) (val t) z)
    rw [hu]
    have hh := congrArg (padJoint l (r*r) e) he
    rw [map_smul] at hh
    exact hh

end FourierSchur.ExteriorPowerWire

end
end
