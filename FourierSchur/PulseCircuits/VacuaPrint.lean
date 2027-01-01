import FourierSchur.AlphabetCircuits.ClockFan
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.Gaussian.StatePreparation

-- Pulse Slot Vacua Print
section

/-! The per-coordinate list is permitted to be empty. A cancelling pair on its
first wire pays for iterating through the coordinates, even on such inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

def marker (n : ℕ) : Circuit n :=
  if h : 0 < n then [SmallUniform.bitNot ⟨0,h⟩] else []

def marked (C : Circuit n) := C ++ marker n ++ dagger (marker n)

theorem marked_run (C : Circuit n) (x : Space n) : run (marked C) x = run C x := by
  rw [marked,run_append,run_append,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem marked_cost (C : Circuit n) (hn : 0 < n) :
    (marked C).length = C.length + 2 := by
  rw [marked,List.length_append,dagger_cost,List.length_append,marker,dif_pos hn]
  rfl

theorem marked_uniform (hw : Fast W) (hp : ∀ i, 0 < W i)
    {C : ∀ i, Circuit (W i)} (hC : Uniform parameters W C) :
    Uniform parameters W (fun i => marked (C i)) := by
  have h : Uniform parameters W (fun i => marker (W i)) := by
    simp only [marker,dif_pos (hp _)]
    exact SmallUniform.uniform_not (i:=fun i => ⟨0,hp i⟩) hw (fast_const 0)
  exact uniform_append (uniform_append hC h) (uniform_dagger h)

def assemble (s k a : ℕ) (C : Circuit (k+a)) : Circuit (s*k+s*a) :=
  relabel (merge s k a) (bank (fun _ : Fin s => marked C))

theorem count (s k a : ℕ) (C : Circuit (k+a)) (hk : 0 < k) :
    (assemble s k a C).length = s*(C.length + 2) := by
  have e := marked_cost C (Nat.add_pos_left hk a)
  have h := length_bank (fun _ : Fin s => marked C) (fun _ => ⟨e.ge,e.le⟩)
  rw [assemble,relabel_length]
  exact le_antisymm h.2 h.1

theorem unmark (s : ℕ) (C : Circuit n) :
    run (bank (fun _ : Fin s => marked C)) (ket (zeros (s*n))) =
      run (bank (fun _ : Fin s => C)) (ket (zeros (s*n))) := by
  have h : GridTensorCore.state (rows s n) (fun _ => ket (zeros n)) = ket (zeros (s*n)) :=
    GridTensor.state_zero (rows s n)
  rw [← h,run_bank,run_bank]
  simp only [marked_run]

theorem action (s k a : ℕ) (C : Circuit (k+a)) :
    run (assemble s k a C) (ket (zeros (s*k+s*a))) =
      transport (merge s k a)
        (run (bank (fun _ : Fin s => C)) (ket (zeros (s*(k+a))))) := by
  have h : transport (merge s k a) (ket (zeros (s*(k+a)))) = ket (zeros (s*k+s*a)) := by
    rw [transport_ket]
    rfl
  rw [assemble,← h,run_relabel,unmark]

theorem generated (hs : Fast S) (hk : Fast K) (ha : Fast A)
    (hp : ∀ i, 0 < S i) (hq : ∀ i, 0 < K i)
    {C : ∀ i, Circuit (K i + A i)}
    (hc : Uniform parameters _ C) :
    Uniform parameters (fun i => S i * K i + S i * A i)
      (fun i => assemble (S i) (K i) (A i) (C i)) ∧
    Uniform parameters (fun i => S i * K i + S i * A i)
      (fun i => dagger (assemble (S i) (K i) (A i) (C i))) := by
  have hz : ∀ i, 0 < K i + A i := fun i => Nat.add_pos_left (hq i) _
  have hd := marked_uniform (fadd hk ha) hz hc
  have hb := OriginalAlphabet.PulseAddress.Bank.uniform (D:=fun i _ => marked (C i))
    hp hs (fadd hk ha) (SmallUniform.uniform_reindex hd TMPair.unpair.fst)
    (fun i _ => by rw [marked_cost _ (hz i)]; exact Nat.succ_pos _)
  have h := OriginalAlphabet.ClockLift.Stripe.uniform
    (fun i => merge (S i) (K i) (A i))
    (fun i => OriginalAlphabet.ClockLift.Stripe.addr (S i) (K i) (A i))
    (OriginalAlphabet.ClockLift.Stripe.addr_fast hs hk ha)
    (fun _ => OriginalAlphabet.ClockLift.Stripe.addr_eq _ _ _)
    (fadd (fmul hs hk) (fmul hs ha)) hb
  exact ⟨h,uniform_dagger h⟩

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
