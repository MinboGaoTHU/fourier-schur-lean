import Reference.Recursion.RelayBits
import Reference.Recursion.LatchInput
import Reference.Recursion.LatchRest
import Reference.Recursion.Twin

-- Recursive Compiler Relay Arm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform common stop position for different physical gate lists. Padding preserves both the logical action and the vacuum bound. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}

def grow (D : ℕ) (v : Cell) : Cell := ⟨max D v.1,widen (le_max_right ..) v.2⟩
def wrap (D : ℕ) (v : Cell) := echo (grow D v)

theorem grow_print (hf : Fast f) (hc : Printed C) :
    Printed (fun q => grow (f q) (C q)) := by sorry

theorem wrap_print (hf : Fast f) (hc : Printed C) :
    Printed (fun q => wrap (f q) (C q)) := by sorry

theorem grow_run (D : ℕ) {ψ : Space n} {φ : Space m} (hv : Maps v ψ φ ε) :
    Maps (grow D v) ψ φ ε := by sorry

theorem grow_rest (D : ℕ) (hv : Rest v.2 δ) : Rest (grow D v).2 δ := by sorry

theorem wrap_map (D : ℕ) {ψ : Space n} {φ : Space m} (hv : Rest v.2 δ)
    (ha : Maps v ψ φ ε) : Maps (wrap D v) ψ φ (‖ψ‖*δ+ε) := by sorry

theorem wrap_dim (D : ℕ) (v : Cell) : (wrap D v).1 = index (max D v.1) + 1 := by sorry

theorem wrap_size (D : ℕ) (v : Cell) :
    (wrap D v).2.length = 2*v.2.length + 14*(max D v.1+1)+2 := by sorry

theorem wrap_paid (h : v.1 ≤ D) (hv : Paid lib v.2 J K H) :
    Paid lib (wrap D v).2 (2*J+14*(D+1)+2) (2*K) H := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The disabled branch is exactly fixed, for every joint basis state of the work registers and any unused workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}

open Control (flat)
open RowRecursionBoundary (branches)
open Strict.UniformStop (guardList halted)

theorem stop_basis (F : Circuit D) (w : Bits (index D+1)) (hw : w (Fin.last (index D)) = true) :
    run (guardList F) (ket w) = ket w := by sorry

theorem wrapped_stop (hv : v.1≤D) (w : Bits (wrap D v).1)
    (hw : ∀ j : Fin (wrap D v).1, j.val = index D → w j = true) :
    run (wrap D v).2 (ket w) = ket w := by sorry

theorem widen_fixed {c : Circuit n} (h : n≤N) (w : Bits N)
    (hw : ∀ x : Bits n, (∀ j : Fin n, x j = w ⟨j.val,j.isLt.trans_le h⟩) →
      run c (ket x) = ket x) : run (widen h c) (ket w) = ket w := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Place
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A halted branch can contain arbitrary data, work and earlier flags. All later controls fix it exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}

def stopped (D i : ℕ) (w : Bits N) : Prop :=
  (∀ j : Fin N, j.val = index D → w j = true) ∧
  (∀ j : Fin N, index D+1+i ≤ j.val → w j = false)

def bypass (D i : ℕ) (v : Cell) : Prop :=
  ∀ w : Bits v.1, stopped D i w → run v.2 (ket w) = ket w

theorem bypass.widened (hv : bypass D i v) (h : v.1≤N)
    (w : Bits N) (hw : stopped D i w) : run (widen h v.2) (ket w) = ket w := by sorry

theorem bypass.seq {c d : Cell} (hc : bypass D i c) (hd : bypass D i d) :
    bypass D i (chain c d) := by sorry

theorem bypass.earlier {t : ℕ} (hv : bypass D i v) (ht : t ≤ i) : bypass D t v := by sorry

theorem post_bypass (D i p : ℕ) : bypass D i (write D i p) := by sorry

theorem wrap_bypass (hv : v.1 ≤ D) (i : ℕ) : bypass D i (wrap D v) := by sorry

theorem fixed_point (hv : bypass D i v) (w : Bits v.1) (hw : stopped D i w) :
    run (dagger v.2) (ket w) = ket w := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Vac
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A normalized inverse Fourier image with empty tableau pair, simultaneously in every promised support. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}

def shapePair (q : Inputs M r w) : GateBounds.Pairs M :=
  ⟨q.1,HeckePermutation.includeLabel q.2.val⟩

theorem shapePair_inj : Function.Injective (@shapePair M r w) := by sorry

def voidIndex (M r w : ℕ) := Strict.UniformStop.empty M r w

def unitVector (M r w : ℕ) : GateBounds.Pairs M → ℂ :=
  (EuclideanSpace.single (shapePair (voidIndex M r w)) (1:ℂ)).ofLp

theorem unitVector_at (q : GateBounds.Pairs M) : unitVector M r w q =
    if q = shapePair (voidIndex M r w) then 1 else 0 := by sorry

theorem unit_norm (M r w : ℕ) : ‖WithLp.toLp 2 (Coherent.inverse (unitVector M r w))‖ = 1 := by sorry

def vacuum (M r w : ℕ) : Domain M r w := by
  refine ⟨⟨Coherent.inverse (unitVector M r w),unit_norm M r w⟩,?_⟩
  intro l hl
  change GateBounds.qft YoungForm.young (Coherent.inverse (unitVector M r w)) l = 0
  rw [Coherent.qft_inverse,unitVector_at,if_neg]
  intro he
  subst l
  exact hl.elim (not_lt.mpr (voidIndex M r w).2.val.1.property) (not_lt.mpr (voidIndex M r w).2.property)

theorem vacuum_amplitude (q : Inputs M r w) :
    amplitude (vacuum M r w) q = if q = voidIndex M r w then 1 else 0 := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Rest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Empty Fourier data is the all-zero string in every deformation basis. This supplies the echo workspace bound on the same circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}

theorem empty_state (hd : 2≤d) (hr : r≤d) (t : ℝ) (M w : ℕ) :
    state hd hr t (vacuum M r w) = ket (zeros _) := by sorry

theorem empty_end (hr : 2≤r) (M w : ℕ) :
    permuted hr (vacuum M r w) = ket (zeros _) := by sorry

theorem from_blank (hv : Maps v (ket (zeros n)) (ket (zeros m)) ε) : Rest v.2 ε := by sorry

theorem phase_rest (hd : 2≤d) (hv : MainPhysical.PhysicalAction v M d w θ ε) : Rest v.2 ε := by sorry

theorem end_rest (hd : 2≤d) (hr : 2≤r) (h : r≤d)
    (hv : ∀ y : Domain M r w, Maps v (state hd h 1 y) (permuted hr y) ε) : Rest v.2 ε := by sorry

theorem wrap_phase (D : ℕ) (hd : 2≤d) (hr : r≤d)
    (hv : MainPhysical.PhysicalAction v M d w θ ε) (y : Domain M r w) :
    Maps (wrap D v) (state hd hr 1 y) (state hd hr θ y) (2*ε) := by sorry

theorem wrap_terminal (D : ℕ) (hd : 2≤d) (hr : 2≤r) (h : r≤d)
    (hv : ∀ y : Domain M r w, Maps v (state hd h 1 y) (permuted hr y) ε) (y : Domain M r w) :
    Maps (wrap D v) (state hd h 1 y) (permuted hr y) (2*ε) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
