import Mathlib.Analysis.Complex.ExponentialBounds
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.HarmonicAnalysis.FockExpansion

-- Small Uniform Chronology Positive Cost Join Log
section

/-! # A factor of three in precision costs a factor of two in the logarithm -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open FourierSchur.Uniform (generated)
open GateBounds (Task)
open scoped Classical
variable {n d q s : ℕ} {C c K C' c' : ℝ}
variable {T U : ℕ → ℕ → Task} {P Q : ℕ → ℕ → Prop} {F G : ℕ → ℕ → ℝ}

theorem psCost_log_one (hn : 2≤n) (hq : 10≤q) :
    1 ≤ Real.log (2*(n:ℝ)*q) := by
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have hq' : (10:ℝ)≤q := by exact_mod_cast hq
  have h : 40 ≤ 2*(n:ℝ)*q := by nlinarith
  exact (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith))

theorem psCost_log_triple (hn : 2≤n) (hq : 10≤q) :
    Real.log (2*(n:ℝ)*((3*q:ℕ):ℝ)) ≤ 2*Real.log (2*(n:ℝ)*q) := by
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have hq' : (10:ℝ)≤q := by exact_mod_cast hq
  have h : 40 ≤ 2*(n:ℝ)*q := by nlinarith
  have he : 2*(n:ℝ)*((3*q:ℕ):ℝ) = 3*(2*(n:ℝ)*q) := by push_cast; ring
  rw [he,Real.log_mul (by norm_num) (by linarith)]
  have hl := Real.log_le_log (by norm_num) (show (3:ℝ)≤2*(n:ℝ)*q by linarith)
  linarith

def psCostConstant (C c K : ℝ) := C*2^c+K

theorem psCostConstant_le (hC : 0<C) (hc : 0<c) (hK : 0<K) :
    C ≤ psCostConstant C c K := by
  exact (le_mul_of_one_le_right hC.le (Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hc.le)).trans
    (le_add_of_nonneg_right hK.le)

theorem psCostConstant_pos (hC : 0<C) (hc : 0<c) (hK : 0<K) :
    0 < psCostConstant C c K := hC.trans_le (psCostConstant_le hC hc hK)

theorem psCost_rate_mono (hC : 0<C) (hCC : C≤C') (hcc : c≤c') (hn : 2≤n) (hq : 10≤q) :
    C*Real.log (2*(n:ℝ)*q)^c ≤ C'*Real.log (2*(n:ℝ)*q)^c' := by
  have h := psCost_log_one hn hq
  have hp : 0<Real.log (2*(n:ℝ)*q) := zero_lt_one.trans_le h
  exact mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le h hcc) (by positivity) (hC.le.trans hCC)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Cost Join Mono
section

/-! # Raising one or two uniform cost estimates without changing the gate printers -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open FourierSchur.Uniform (generated)
open GateBounds (Task)
open scoped Classical
variable {n d q s : ℕ} {C c K C' c' : ℝ}
variable {T U : ℕ → ℕ → Task} {P Q : ℕ → ℕ → Prop} {F G : ℕ → ℕ → ℝ}

theorem psGenerated_mono (hC : 0<C) (hCC : C≤C') (hcc : c≤c')
    (hn : ∀ n d, P n d → 2≤n) (hf : ∀ n d, P n d → 0≤F n d)
    (hg : generated T P F C c) : generated T P F C' c' := by
  obtain ⟨a,circs,hu,hv,h⟩ := hg
  refine ⟨a,circs,hu,hv,?_⟩
  intro x hx hq
  obtain ⟨hb,he⟩ := h x hx hq
  exact ⟨hb.trans (mul_le_mul_of_nonneg_left
    (psCost_rate_mono hC hCC hcc (hn _ _ hx) hq) (hf _ _ hx)),he⟩

theorem psGenerated_weaken (hC : 0<C) (hCC : C≤C') (hcc : c≤c')
    (hn : ∀ n d, P n d → 2≤n) (hf : ∀ n d, 0≤F n d)
    (hg : generated T P F C c) : generated T P F C' c' :=
  psGenerated_mono hC hCC hcc hn (fun n d _ => hf n d) hg

theorem psGenerated_pair (hC : 0<C) (hC' : 0<C')
    (hp : ∀ n d, P n d → 2≤n) (hq : ∀ n d, Q n d → 2≤n)
    (hf : ∀ n d, P n d → 0≤F n d) (hg : ∀ n d, Q n d → 0≤G n d)
    (ht : generated T P F C c) (hu : generated U Q G C' c') :
    generated T P F (max C C') (max c c') ∧ generated U Q G (max C C') (max c c') :=
  ⟨psGenerated_mono hC (le_max_left _ _) (le_max_left _ _) hp hf ht,
    psGenerated_mono hC' (le_max_right _ _) (le_max_right _ _) hq hg hu⟩

theorem psGenerated_raise (hC : 0<C) (hCC : C≤C') (hcc : c≤c')
    (hn : ∀ n d, P n d → 2≤n) (hg : generated T P F C c) :
    generated T P F C' c' := by
  refine psGenerated_mono hC hCC hcc hn ?_ hg
  intro n d h
  obtain ⟨a,circs,_,_,he⟩ := hg
  have hh : 0 ≤ F n d*(C*Real.log (2*(n:ℝ)*((10:ℕ):ℝ))^c) :=
    (Nat.cast_nonneg _).trans (he (n,d,10) h le_rfl).1
  have hl := zero_lt_one.trans_le (psCost_log_one (hn _ _ h) (q:=10) le_rfl)
  exact nonneg_of_mul_nonneg_left hh (by positivity)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Cost Join
section

/-! # Combining the one Fourier call and the linear alphabet overhead at one common rate -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open FourierSchur.Uniform (generated)
open GateBounds (Task)
open scoped Classical
variable {n d q s : ℕ} {C c K C' c' : ℝ}
variable {T U : ℕ → ℕ → Task} {P Q : ℕ → ℕ → Prop} {F G : ℕ → ℕ → ℝ}

theorem psCostJoin_call (hC : 0<C) (hc : 0<c) (hK : 0<K)
    (hn : 2≤n) (hq : 10≤q) (s : ℕ) :
    C*Real.log (2*(n:ℝ)*((3*q:ℕ):ℝ))^c ≤
      psCostConstant C c K * Real.log (2*(n:ℝ)*q)^(c+(s:ℝ)) := by
  have hp := zero_lt_one.trans_le (psCost_log_one hn hq)
  have hp' := zero_lt_one.trans_le (psCost_log_one hn (q:=3*q) (by omega))
  have he := Real.rpow_le_rpow hp'.le (psCost_log_triple hn hq) hc.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hp.le] at he
  refine (mul_le_mul_of_nonneg_left he hC.le).trans ?_
  rw [← mul_assoc]
  exact psCost_rate_mono (by positivity) (le_add_of_nonneg_right hK.le)
    (le_add_of_nonneg_right (Nat.cast_nonneg s)) hn hq

theorem psCostJoin_extra (hC : 0<C) (hc : 0<c) (hK : 0<K)
    (hn : 2≤n) (hq : 10≤q) (s : ℕ) :
    K*Real.log (2*(n:ℝ)*q)^s ≤ psCostConstant C c K * Real.log (2*(n:ℝ)*q)^(c+(s:ℝ)) := by
  rw [← Real.rpow_natCast]
  exact psCost_rate_mono hK (le_add_of_nonneg_left (by positivity : (0:ℝ)≤C*2^c))
    (le_add_of_nonneg_left hc.le) hn hq

theorem psCostJoin_bound (hC : 0<C) (hc : 0<c) (hK : 0<K) (hn : 2≤n) (hq : 10≤q)
    {w x y : ℝ} (hw : 0≤w)
    (hx : x ≤ w*(C*Real.log (2*(n:ℝ)*((3*q:ℕ):ℝ))^c))
    (hy : y ≤ K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s) :
    x+y ≤ ((n:ℝ)*GateBounds.bits d+w)*
      (psCostConstant C c K * Real.log (2*(n:ℝ)*q)^(c+(s:ℝ))) := by
  rw [add_mul,add_comm (_*_)]
  refine add_le_add (hx.trans (mul_le_mul_of_nonneg_left (psCostJoin_call hC hc hK hn hq s) hw))
    (hy.trans ?_)
  rw [show K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s =
    (n:ℝ)*GateBounds.bits d*(K*Real.log (2*(n:ℝ)*q)^s) by ring]
  exact mul_le_mul_of_nonneg_left (psCostJoin_extra hC hc hK hn hq s) (by positivity)

theorem psCostJoin (hC : 0<C) (hc : 0<c) (hK : 0<K) (s : ℕ) :
    ∃ C' c' : ℝ, 0<C' ∧ 0<c' ∧ ∀ n d q : ℕ, 2≤n → 2≤d → 10≤q →
      ∀ w x y : ℝ, 0≤w → x ≤ w*(C*Real.log (2*(n:ℝ)*((3*q:ℕ):ℝ))^c) →
      y ≤ K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s →
      x+y ≤ ((n:ℝ)*GateBounds.bits d+w)*(C'*Real.log (2*(n:ℝ)*q)^c') :=
  ⟨psCostConstant C c K,c+(s:ℝ),psCostConstant_pos hC hc hK,by positivity,
    fun _ _ _ hn _ hq _ _ _ hw hx hy => psCostJoin_bound hC hc hK hn hq hw hx hy⟩

theorem psGenerated_join (hC : 0<C) (hc : 0<c) (hK : 0<K) (s : ℕ)
    (hn : ∀ n d, P n d → 2≤n) (hg : generated T P F C c) :
    generated T P F (psCostConstant C c K) (c+(s:ℝ)) :=
  psGenerated_raise hC (psCostConstant_le hC hc hK) (le_add_of_nonneg_right (Nat.cast_nonneg s)) hn hg

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Instance
section

/-! # Transporting a generated circuit to the exact Schur task width -/
set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open SchurCode (wires)
open FourierSchur.Uniform (Instance params)
variable {w v : Instance → ℕ} {n d : ℕ} {δ : ℝ}

theorem psWire_mono : wires n d ≤ wires (max 2 n) (max 2 d) := by
  have hn := le_max_right 2 n
  have hd := le_max_right 2 d
  have ha : GateBounds.bits n ≤ GateBounds.bits (max 2 n) := Nat.clog_mono_right 2 hn
  have hb : GateBounds.bits d ≤ GateBounds.bits (max 2 d) := Nat.clog_mono_right 2 hd
  unfold wires
  exact Nat.add_le_add (Nat.mul_le_mul hn (Nat.add_le_add (Nat.add_le_add ha ha) hb))
    (Nat.mul_le_mul hn (Nat.add_le_add ha ha))

theorem psUniform_cast (hw : ∀ x, w x = v x) {C : ∀ x, Circuit (w x)}
    (h : Generation.Uniform params w C) :
    Generation.Uniform params v (fun x => cast (congrArg Circuit (hw x)) (C x)) := by
  obtain rfl := funext hw
  exact h

theorem psCast_length {u t : ℕ} (e : u=t) (C : Circuit u) :
    (cast (congrArg Circuit e) C).length = C.length := by
  subst t
  rfl

def psInstanceExtra (_hw : ∀ x, wires x.1 x.2.1 ≤ w x) (x : Instance) :=
  w x - wires x.1 x.2.1

theorem psInstance_width (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (x : Instance) :
    w x = wires x.1 x.2.1 + psInstanceExtra hw x :=
  (Nat.add_sub_of_le (hw x)).symm

def psInstance (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (C : ∀ x, Circuit (w x)) (x : Instance) :
    Circuit (wires x.1 x.2.1 + psInstanceExtra hw x) :=
  cast (congrArg Circuit (psInstance_width hw x)) (C x)

theorem psInstance_uniform (hw : ∀ x, wires x.1 x.2.1 ≤ w x) {C : ∀ x, Circuit (w x)}
    (h : Generation.Uniform params w C) :
    Generation.Uniform params (fun x => wires x.1 x.2.1 + psInstanceExtra hw x)
      (psInstance hw C) :=
  psUniform_cast (psInstance_width hw) h

theorem psInstance_length (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (C : ∀ x, Circuit (w x))
    (x : Instance) : (psInstance hw C x).length = (C x).length :=
  psCast_length (psInstance_width hw x) (C x)

theorem psInstance_heq (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (C : ∀ x, Circuit (w x))
    (x : Instance) : HEq (psInstance hw C x) (C x) :=
  cast_heq _ _

theorem psInstance_task (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (C : ∀ x, Circuit (w x))
    (x : Instance) (k : ℕ) (hk : w x = wires x.1 x.2.1+k)
    {D : Circuit (wires x.1 x.2.1+k)} (hc : HEq (C x) D)
    (he : CleanImplements D (Physical.Source x.1 x.2.1) (Bridge.ideal x.1 x.2.1) δ) :
    ∀ s t : Space (wires x.1 x.2.1), (GateBounds.schur Main.data x.1 x.2.1).valid s t → ‖s‖=1 →
      ‖run (psInstance hw C x) (clean _ (psInstanceExtra hw x) s) -
        clean _ (psInstanceExtra hw x) t‖ ≤ δ := by
  have ha : k = psInstanceExtra hw x :=
    Nat.add_left_cancel (hk.symm.trans (psInstance_width hw x))
  subst k
  have hb : psInstance hw C x = D := eq_of_heq ((psInstance_heq hw C x).trans hc)
  rw [hb]
  exact (Bridge.clean_iff (n:=x.1) (d:=x.2.1) D).mp he

end FourierSchur.SmallUniform

end
end
