import FourierSchur.Recursion.RelayBits
import FourierSchur.Recursion.LatchInput
import FourierSchur.Recursion.LatchRest
import FourierSchur.Recursion.Twin

-- Recursive Compiler Relay Arm
section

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
    Printed (fun q => grow (f q) (C q)) := by
  have hw := max_fast hf hc.1
  have ha := widen_uniform hc.2.1 hw (fun _ => le_max_right _ _)
  exact ⟨hw,ha,TMAdjoint.uniform_dagger ha⟩

theorem wrap_print (hf : Fast f) (hc : Printed C) :
    Printed (fun q => wrap (f q) (C q)) := echo_print (grow_print hf hc)

theorem grow_run (D : ℕ) {ψ : Space n} {φ : Space m} (hv : Maps v ψ φ ε) :
    Maps (grow D v) ψ φ ε := by
  obtain ⟨a,b,he⟩ := hv
  let h := le_max_right D v.1
  refine ⟨a.trans h,b.trans h,?_⟩
  change ‖run (widen h v.2) (ReachPad (a.trans h) ψ) - ReachPad (b.trans h) φ‖ ≤ _
  rw [← ReachPad_comp a h,← ReachPad_comp b h,SmallUniform.widen_run,
    ← map_sub,LinearIsometry.norm_map]
  exact he

theorem grow_rest (D : ℕ) (hv : Rest v.2 δ) : Rest (grow D v).2 δ := by
  let h := le_max_right D v.1
  change ‖run (widen h v.2) (ket (zeros (max D v.1))) - ket (zeros (max D v.1))‖ ≤ δ
  rw [← pad_zero h,SmallUniform.widen_run,← map_sub,LinearIsometry.norm_map]
  exact hv

theorem wrap_map (D : ℕ) {ψ : Space n} {φ : Space m} (hv : Rest v.2 δ)
    (ha : Maps v ψ φ ε) : Maps (wrap D v) ψ φ (‖ψ‖*δ+ε) :=
  echo_run (grow_rest D hv) (grow_run D ha)

theorem wrap_dim (D : ℕ) (v : Cell) : (wrap D v).1 = index (max D v.1) + 1 := rfl

theorem wrap_size (D : ℕ) (v : Cell) :
    (wrap D v).2.length = 2*v.2.length + 14*(max D v.1+1)+2 := by
  rw [wrap,echo,Strict.UniformStop.length]
  simp [grow,widen_length]

theorem wrap_paid (h : v.1 ≤ D) (hv : Paid lib v.2 J K H) :
    Paid lib (wrap D v).2 (2*J+14*(D+1)+2) (2*K) H := by
  have ha : Paid lib (grow D v).2 J K H := hv.layout (widenLayout (le_max_right D v.1))
  have hh := guarded_paid ha
  have he : 2*J+14*(D+1)+2 = 2*J+14*((grow D v).1+1)+2 := by
    rw [show (grow D v).1 = D from max_eq_left h]
  rw [he]
  exact hh

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Action
section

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
    run (guardList F) (ket w) = ket w := by
  let e := flat (index D) 1
  obtain ⟨⟨a,b⟩,he⟩ := (splitBits e).symm.surjective w
  change Control.pack e a b = w at he
  have ha : a = fun _ => true := by
    funext j
    rw [← Control.pack_right e a b j,he]
    have hj : e (.inr j) = Fin.last (index D) := by
      rw [Subsingleton.elim j 0]
      exact Fin.ext (Nat.add_zero (index D))
    rw [hj,hw]
  have hz : branches 0 (ket b) = ket w := by
    rw [branches,map_zero,zero_add,ShuffleLift.slot_ket]
    exact congrArg ket (ha ▸ he)
  rw [← hz]
  exact (halted F (ket b)).1

theorem wrapped_stop (hv : v.1≤D) (w : Bits (wrap D v).1)
    (hw : ∀ j : Fin (wrap D v).1, j.val = index D → w j = true) :
    run (wrap D v).2 (ket w) = ket w := by
  exact stop_basis (grow D v).2 w
    (hw (Fin.last (index (max D v.1))) (by simp only [Fin.val_last,max_eq_left hv]))

theorem widen_fixed {c : Circuit n} (h : n≤N) (w : Bits N)
    (hw : ∀ x : Bits n, (∀ j : Fin n, x j = w ⟨j.val,j.isLt.trans_le h⟩) →
      run c (ket x) = ket x) : run (widen h c) (ket w) = ket w := by
  let e := widenLayout h
  obtain ⟨⟨a,b⟩,he⟩ := (splitBits e).symm.surjective w
  change Control.pack e a b = w at he
  have hb : run c (ket b) = ket b := hw b fun j => by
    rw [← he,← Control.pack_left e a b j]
    rfl
  rw [← he]
  exact packed_action e a b b hb

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Place
section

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
    (w : Bits N) (hw : stopped D i w) : run (widen h v.2) (ket w) = ket w := by
  refine widen_fixed h w fun u hu => hv u ⟨?_,?_⟩
  · intro j hj
    exact (hu j).trans (hw.1 _ hj)
  · intro j hj
    exact (hu j).trans (hw.2 _ hj)

theorem bypass.seq {c d : Cell} (hc : bypass D i c) (hd : bypass D i d) :
    bypass D i (chain c d) := by
  intro w hw
  change run (widen (le_max_left c.1 d.1) c.2 ++ widen (le_max_right c.1 d.1) d.2)
      (ket w) = ket w
  erw [run_append,hc.widened _ w hw,hd.widened _ w hw]

theorem bypass.earlier {t : ℕ} (hv : bypass D i v) (ht : t ≤ i) : bypass D t v :=
  fun w hw => hv w ⟨hw.1,fun k hk => hw.2 k (by omega)⟩

theorem post_bypass (D i p : ℕ) : bypass D i (write D i p) := by
  intro w hw
  exact write_off w (hw.2 (slot D i) le_rfl) (hw.1 (stop D i) rfl) p

theorem wrap_bypass (hv : v.1 ≤ D) (i : ℕ) : bypass D i (wrap D v) :=
  fun w hw => wrapped_stop hv w hw.1

theorem fixed_point (hv : bypass D i v) (w : Bits v.1) (hw : stopped D i w) :
    run (dagger v.2) (ket w) = ket w := by
  rw [run_dagger]
  exact (run v.2).symm_apply_eq.mpr (hv w hw).symm

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Vac
section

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

theorem shapePair_inj : Function.Injective (@shapePair M r w) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hij : i=j := congrArg Sigma.fst he
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (HeckePermutation.include_injective
    (eq_of_heq (Sigma.mk.inj he).2)))

def voidIndex (M r w : ℕ) := Strict.UniformStop.empty M r w

def unitVector (M r w : ℕ) : GateBounds.Pairs M → ℂ :=
  (EuclideanSpace.single (shapePair (voidIndex M r w)) (1:ℂ)).ofLp

theorem unitVector_at (q : GateBounds.Pairs M) : unitVector M r w q =
    if q = shapePair (voidIndex M r w) then 1 else 0 := by
  simp [unitVector,PiLp.single_apply]

theorem unit_norm (M r w : ℕ) : ‖WithLp.toLp 2 (Coherent.inverse (unitVector M r w))‖ = 1 := by
  rw [← Coherent.qft_norm,Coherent.qft_inverse]
  change ‖EuclideanSpace.single (shapePair (voidIndex M r w)) (1:ℂ)‖ = 1
  simp

def vacuum (M r w : ℕ) : Domain M r w := by
  refine ⟨⟨Coherent.inverse (unitVector M r w),unit_norm M r w⟩,?_⟩
  intro l hl
  change GateBounds.qft YoungForm.young (Coherent.inverse (unitVector M r w)) l = 0
  rw [Coherent.qft_inverse,unitVector_at,if_neg]
  intro he
  subst l
  exact hl.elim (not_lt.mpr (voidIndex M r w).2.val.1.property) (not_lt.mpr (voidIndex M r w).2.property)

theorem vacuum_amplitude (q : Inputs M r w) :
    amplitude (vacuum M r w) q = if q = voidIndex M r w then 1 else 0 := by
  rw [amplitude,InitPromise.value]
  change GateBounds.qft YoungForm.young (Coherent.inverse (unitVector M r w)) (shapePair q) = _
  simp only [Coherent.qft_inverse,unitVector_at,shapePair_inj.eq_iff]

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Rest
section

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
    state hd hr t (vacuum M r w) = ket (zeros _) := by
  rw [InteractionLayerNext.Order.half_columns]
  simp only [vacuum_amplitude,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact (order_eq hd t (liftLabel hr (voidIndex M r w))).symm.trans
    (column_zero hd t _ rfl)

theorem empty_end (hr : 2≤r) (M w : ℕ) :
    permuted hr (vacuum M r w) = ket (zeros _) := by
  rw [permuted_sum]
  simp only [vacuum_amplitude,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact column_zero hr _ _ rfl

theorem from_blank (hv : Maps v (ket (zeros n)) (ket (zeros m)) ε) : Rest v.2 ε := by
  obtain ⟨a,b,h⟩ := hv
  rw [pad_zero,pad_zero] at h
  exact h

theorem phase_rest (hd : 2≤d) (hv : MainPhysical.PhysicalAction v M d w θ ε) : Rest v.2 ε := by
  have he := PermutationCalls.on_state hd (le_refl d) hv (vacuum M d w)
  rw [empty_state,empty_state] at he
  exact from_blank he

theorem end_rest (hd : 2≤d) (hr : 2≤r) (h : r≤d)
    (hv : ∀ y : Domain M r w, Maps v (state hd h 1 y) (permuted hr y) ε) : Rest v.2 ε := by
  have he := hv (vacuum M r w)
  rw [empty_state,empty_end] at he
  exact from_blank he

theorem wrap_phase (D : ℕ) (hd : 2≤d) (hr : r≤d)
    (hv : MainPhysical.PhysicalAction v M d w θ ε) (y : Domain M r w) :
    Maps (wrap D v) (state hd hr 1 y) (state hd hr θ y) (2*ε) := by
  have he := wrap_map D (phase_rest hd hv) (PermutationCalls.on_state hd hr hv y)
  rwa [InteractionLayerNext.Order.half_norm hd hr zero_lt_one,one_mul,← two_mul] at he

theorem wrap_terminal (D : ℕ) (hd : 2≤d) (hr : 2≤r) (h : r≤d)
    (hv : ∀ y : Domain M r w, Maps v (state hd h 1 y) (permuted hr y) ε) (y : Domain M r w) :
    Maps (wrap D v) (state hd h 1 y) (permuted hr y) (2*ε) := by
  have he := wrap_map D (end_rest hd hr h hv) (hv y)
  rwa [InteractionLayerNext.Order.half_norm hd h zero_lt_one,one_mul,← two_mul] at he

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
