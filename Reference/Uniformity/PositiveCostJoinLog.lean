import Mathlib.Analysis.Complex.ExponentialBounds
import Reference.Uniformity.GeneratedCircuits
import Reference.HarmonicAnalysis.FockExpansion

-- Small Uniform Chronology Positive Cost Join Log
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    1 ≤ Real.log (2*(n:ℝ)*q) := by sorry

theorem psCost_log_triple (hn : 2≤n) (hq : 10≤q) :
    Real.log (2*(n:ℝ)*((3*q:ℕ):ℝ)) ≤ 2*Real.log (2*(n:ℝ)*q) := by sorry

def psCostConstant (C c K : ℝ) := C*2^c+K

theorem psCostConstant_le (hC : 0<C) (hc : 0<c) (hK : 0<K) :
    C ≤ psCostConstant C c K := by sorry

theorem psCostConstant_pos (hC : 0<C) (hc : 0<c) (hK : 0<K) :
    0 < psCostConstant C c K := by sorry

theorem psCost_rate_mono (hC : 0<C) (hCC : C≤C') (hcc : c≤c') (hn : 2≤n) (hq : 10≤q) :
    C*Real.log (2*(n:ℝ)*q)^c ≤ C'*Real.log (2*(n:ℝ)*q)^c' := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Cost Join Mono
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hg : generated T P F C c) : generated T P F C' c' := by sorry

theorem psGenerated_weaken (hC : 0<C) (hCC : C≤C') (hcc : c≤c')
    (hn : ∀ n d, P n d → 2≤n) (hf : ∀ n d, 0≤F n d)
    (hg : generated T P F C c) : generated T P F C' c' := by sorry

theorem psGenerated_pair (hC : 0<C) (hC' : 0<C')
    (hp : ∀ n d, P n d → 2≤n) (hq : ∀ n d, Q n d → 2≤n)
    (hf : ∀ n d, P n d → 0≤F n d) (hg : ∀ n d, Q n d → 0≤G n d)
    (ht : generated T P F C c) (hu : generated U Q G C' c') :
    generated T P F (max C C') (max c c') ∧ generated U Q G (max C C') (max c c') := by sorry

theorem psGenerated_raise (hC : 0<C) (hCC : C≤C') (hcc : c≤c')
    (hn : ∀ n d, P n d → 2≤n) (hg : generated T P F C c) :
    generated T P F C' c' := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Cost Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      psCostConstant C c K * Real.log (2*(n:ℝ)*q)^(c+(s:ℝ)) := by sorry

theorem psCostJoin_extra (hC : 0<C) (hc : 0<c) (hK : 0<K)
    (hn : 2≤n) (hq : 10≤q) (s : ℕ) :
    K*Real.log (2*(n:ℝ)*q)^s ≤ psCostConstant C c K * Real.log (2*(n:ℝ)*q)^(c+(s:ℝ)) := by sorry

theorem psCostJoin_bound (hC : 0<C) (hc : 0<c) (hK : 0<K) (hn : 2≤n) (hq : 10≤q)
    {w x y : ℝ} (hw : 0≤w)
    (hx : x ≤ w*(C*Real.log (2*(n:ℝ)*((3*q:ℕ):ℝ))^c))
    (hy : y ≤ K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s) :
    x+y ≤ ((n:ℝ)*GateBounds.bits d+w)*
      (psCostConstant C c K * Real.log (2*(n:ℝ)*q)^(c+(s:ℝ))) := by sorry

theorem psCostJoin (hC : 0<C) (hc : 0<c) (hK : 0<K) (s : ℕ) :
    ∃ C' c' : ℝ, 0<C' ∧ 0<c' ∧ ∀ n d q : ℕ, 2≤n → 2≤d → 10≤q →
      ∀ w x y : ℝ, 0≤w → x ≤ w*(C*Real.log (2*(n:ℝ)*((3*q:ℕ):ℝ))^c) →
      y ≤ K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s →
      x+y ≤ ((n:ℝ)*GateBounds.bits d+w)*(C'*Real.log (2*(n:ℝ)*q)^c') := by sorry

theorem psGenerated_join (hC : 0<C) (hc : 0<c) (hK : 0<K) (s : ℕ)
    (hn : ∀ n d, P n d → 2≤n) (hg : generated T P F C c) :
    generated T P F (psCostConstant C c K) (c+(s:ℝ)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Instance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem psWire_mono : wires n d ≤ wires (max 2 n) (max 2 d) := by sorry

theorem psUniform_cast (hw : ∀ x, w x = v x) {C : ∀ x, Circuit (w x)}
    (h : Generation.Uniform params w C) :
    Generation.Uniform params v (fun x => cast (congrArg Circuit (hw x)) (C x)) := by sorry

theorem psCast_length {u t : ℕ} (e : u=t) (C : Circuit u) :
    (cast (congrArg Circuit e) C).length = C.length := by sorry

def psInstanceExtra (_hw : ∀ x, wires x.1 x.2.1 ≤ w x) (x : Instance) :=
  w x - wires x.1 x.2.1

theorem psInstance_width (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (x : Instance) :
    w x = wires x.1 x.2.1 + psInstanceExtra hw x := by sorry

def psInstance (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (C : ∀ x, Circuit (w x)) (x : Instance) :
    Circuit (wires x.1 x.2.1 + psInstanceExtra hw x) :=
  cast (congrArg Circuit (psInstance_width hw x)) (C x)

theorem psInstance_uniform (hw : ∀ x, wires x.1 x.2.1 ≤ w x) {C : ∀ x, Circuit (w x)}
    (h : Generation.Uniform params w C) :
    Generation.Uniform params (fun x => wires x.1 x.2.1 + psInstanceExtra hw x)
      (psInstance hw C) := by sorry

theorem psInstance_length (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (C : ∀ x, Circuit (w x))
    (x : Instance) : (psInstance hw C x).length = (C x).length := by sorry

theorem psInstance_heq (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (C : ∀ x, Circuit (w x))
    (x : Instance) : HEq (psInstance hw C x) (C x) := by sorry

theorem psInstance_task (hw : ∀ x, wires x.1 x.2.1 ≤ w x) (C : ∀ x, Circuit (w x))
    (x : Instance) (k : ℕ) (hk : w x = wires x.1 x.2.1+k)
    {D : Circuit (wires x.1 x.2.1+k)} (hc : HEq (C x) D)
    (he : CleanImplements D (Physical.Source x.1 x.2.1) (Bridge.ideal x.1 x.2.1) δ) :
    ∀ s t : Space (wires x.1 x.2.1), (GateBounds.schur Main.data x.1 x.2.1).valid s t → ‖s‖=1 →
      ‖run (psInstance hw C x) (clean _ (psInstanceExtra hw x) s) -
        clean _ (psInstanceExtra hw x) t‖ ≤ δ := by sorry

end FourierSchur.SmallUniform

end
end
