import FourierSchur.PulseCircuits.MaskedWires
import FourierSchur.PulseCircuits.VariableSites

-- Pulse Slot Masked Machine
section

/-! Uniform generation on the physical register including the contiguous scratch suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

variable {R : ℕ → Bool}

theorem uniform_both {C D : ∀ z, Circuit (N z)} (hN : Fast N)
    (hc : Uniform parameters N C) (hd : Uniform parameters N D) :
    Uniform parameters (fun z => N z+N z) (fun z => both (C z) (D z)) := by
  have hl := OriginalAlphabet.Rewire.uniform (M:=fun z => N z+N z) hc
    (fun z => flat (N z) (N z)) id (SmallUniform.binary_k _) _ (fadd hN hN)
    (fun _ => rfl) (fun _ j => j) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl)
  have hi := fast_id (α:=ℕ × ℕ)
  have hr := OriginalAlphabet.Rewire.uniform (M:=fun z => N z+N z) hd
    (fun z => turn (flat (N z) (N z))) id (SmallUniform.binary_k _) _ (fadd hN hN)
    (fun _ => rfl) (fun z j => N z + j) (fadd (hN.comp hi.fst) hi.snd) (fun _ _ => rfl)
  exact TMAdjoint.uniform_append hl hr

def total (K p w : ℕ) := (K+K)*(p+w+2)+(K+K)*1

theorem total_fast (hN : Fast N) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => total (N z) (P z) (W z)) :=
  fadd (fmul (fadd hN hN) (fadd (fadd hp hw) (fast_const 2)))
    (fmul (fadd hN hN) (fast_const 1))

theorem wire_uniform {V : ∀ z, Circuit (N z*(S z+1)+N z*(S z+1))} (hN : Fast N) (hs : Fast S)
    (hv : Uniform parameters _ V) :
    Uniform parameters (fun z => (N z+N z)*S z+(N z+N z)*1)
      (fun z => relabel (wire (N z) (S z)) (V z)) := by
  have hb (K d : ℕ) (i : Fin (K*(d+1)+K*(d+1))) :
      Stripe.addr (K+K) d 1 i.val = (wire K d i).val :=
    Stripe.addr_eq (K+K) d 1 (cut K (d+1) i)
  have ha := Stripe.addr_fast (G:=fun z => N z+N z) (M:=S) (W:=fun _ => 1)
    (fadd hN hN) hs (fast_const 1)
  have hw := fadd (fmul (fadd hN hN) hs) (fmul (fadd hN hN) (fast_const 1))
  exact Stripe.uniform (C:=V) (M:=fun z => N z*(S z+1)+N z*(S z+1))
    (W:=fun z => (N z+N z)*S z+(N z+N z)*1) (fun z => wire (N z) (S z))
    (fun z => Stripe.addr (N z+N z) (S z) 1)
    ha (fun z i => hb (N z) (S z) i) hw hv

theorem duo_uniform (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => N z*(P z+W z+3)+N z*(P z+W z+3))
      (fun z => duo (N z) (P z) (W z) (A z) (R z)) := by
  unfold duo
  exact uniform_both (fmul hN (fadd (fadd hp hw) (fast_const 3)))
    (enable_uniform hn hN hp hw ha hr.not) (enable_uniform hn hN hp hw ha hr)

theorem generated (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => circuit (N z) (P z) (W z) (A z) (R z)) := by
  unfold total circuit
  exact wire_uniform (V:=fun z => duo (N z) (P z) (W z) (A z) (R z)) hN
    (fadd (fadd hp hw) (fast_const 2)) (duo_uniform hn hN hp hw ha hr)

theorem inverse_generated (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => dagger (circuit (N z) (P z) (W z) (A z) (R z))) :=
  TMAdjoint.uniform_dagger (generated hn hN hp hw ha hr)

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Clean
section

/-! Norm preservation upgrades the compressed matrix identity to an equality including all workspace, and also gives the inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open scoped InnerProductSpace
variable {m : ℕ}

theorem full_action (J : Space n →ₗᵢ[ℂ] Space m) (U : Circuit n) (V : Circuit m)
    (h : ∀ x y : Bits n, ⟪J (ket y),run V (J (ket x))⟫_ℂ =
      ⟪ket y,run U (ket x)⟫_ℂ) (z : Space n) :
    run V (J z) = J (run U z) := by
  have hi (x : Bits n) (v : Space n) :
      ⟪J v,run V (J (ket x))⟫_ℂ = ⟪v,run U (ket x)⟫_ℂ := by
    rw [← NandCompiler.expand v,map_sum,sum_inner,sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,inner_smul_left,inner_smul_left,h]
  have he (x : Bits n) : run V (J (ket x)) = J (run U (ket x)) := by
    symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq (𝕜:=ℂ),hi,J.norm_map,LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map,J.norm_map,← norm_sq_eq_re_inner,LinearIsometryEquiv.norm_map]
    ring
  rw [← NandCompiler.expand z]
  simp only [map_sum,map_smul,he]

theorem reverse_action (J : Space n →ₗᵢ[ℂ] Space m) (U : Circuit n) (V : Circuit m)
    (h : ∀ z, run V (J z) = J (run U z)) (z : Space n) :
    run (dagger V) (J z) = J (run (dagger U) z) := by
  rw [run_dagger,run_dagger,LinearIsometryEquiv.symm_apply_eq,h,
    LinearIsometryEquiv.apply_symm_apply]

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Install
section

/-! Full-space intertwining for every input on both words, with no workspace garbage. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

def loaded (K p w : ℕ) : Space (width (Pair p w K)) →ₗᵢ[ℂ]
    Space ((K+K)*(p+w+2)+(K+K)*1) :=
  (Model.clean (dataSize K K (digits p w)) ((K+K)*1)).comp
    (transport (wires K p w).symm).toLinearIsometry

theorem loaded_ket (x : Pair p w K) : loaded K p w (ket (code x)) = ket (ready x) := by
  change Model.clean _ _ (transport (wires K p w).symm (ket (code x))) = _
  rw [transport_ket,Equiv.symm_symm,order,NandCompiler.clean_ket]
  rfl

theorem install (a r : Bool) {C D : Circuit (width (Initial p w K))}
    (hc : realizes K p w a (!r) C) (hd : realizes K p w a r D)
    (x : Space (width (Pair p w K))) :
    run (circuit K p w a r) (loaded K p w x) = loaded K p w (run (both C D) x) := by
  apply full_action (loaded K p w) (both C D) (circuit K p w a r) _ x
  intro u v
  obtain ⟨b,rfl⟩ := pair_full p w K u
  obtain ⟨z,rfl⟩ := pair_full p w K v
  erw [loaded_ket,loaded_ket,ket,ket,ket,ket,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp only [map_one,one_mul]
  exact circuit_entry a r b z hc hd

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Basis
section

/-! The printed basis change on both words, including dual letters, arbitrary spare contents and all length sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

open HaarDynamics HaarTail HaarPulse HaarPulse.Pulse HaarLoops FockUnitary PulseGrid
open PulseRoute RoutingRecord
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

def basis (K p w : ℕ) (y : PulseChoice) := circuit K p w y.2.1 y.1

theorem action (dual : Bool) (y : PulseChoice)
    (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :
    run (basis K p w y) (loaded K p w (registerPair c f v)) =
      loaded K p w (registerPair c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v)) := by
  let op := chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y
  let U := if y.1 then 1 else op.change.val
  let V := if y.1 then HaarPair.secondUnitary op.change dual else 1
  have hA : Variable.Letter (p:=p) (w:=w) (pick p w y.2.1 (!y.1)) U := by
    intro i j
    unfold pick U
    cases e : y.1
    · exact letter_chosen (b:=p) (t:=w) rfl rfl dual y i j
    exact idle_entry i j
  have hB : Variable.Letter (p:=p) (w:=w) (pick p w y.2.1 y.1) V := by
    intro i j
    unfold pick V
    split
    · unfold base
      rw [letter_chosen (b:=p) (t:=w) rfl rfl dual y]
      unfold HaarPair.secondUnitary op
      split
      · rw [Haar.bar_eq,chosen_real]
      · rfl
    exact idle_entry i j
  obtain ⟨C,hc⟩ := available K p w y.2.1 (!y.1)
  obtain ⟨D,hd⟩ := available K p w y.2.1 y.1
  exact (install y.2.1 y.1 hc hd _).trans
    (congrArg (loaded K p w) (change_pair c f hA hB hc.1 hd.1 v))

theorem uncompute (dual : Bool) (y : PulseChoice)
    (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :
    run (dagger (basis K p w y))
      (loaded K p w (registerPair c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v))) =
      loaded K p w (registerPair c f v) := by
  rw [← action dual y c f v,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
