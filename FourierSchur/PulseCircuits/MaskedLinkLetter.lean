import FourierSchur.PulseCircuits.MaskedMachine

-- Pulse Slot Masked Link Letter
section

/-! Use occupancy as the new most significant group digit, preserving both the set digit and the entire within-group symbol. -/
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

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

def group (o : Bool) (i : Fin (2^p)) : Fin (2^(p+1)) :=
  Fin.cast (pow_succ' 2 p).symm (finProdFinEquiv (high o,i))

theorem group_value (o : Bool) (i : Fin (2^p)) :
    (group o i).val = i.val + 2^p*o.toNat := rfl

def item (o : Bool) (x : CharAt p w) : CharAt (p+1) w :=
  let z := (HaarExpand.alphabet (2^p) (2^w)).symm x
  HaarExpand.alphabet (2^(p+1)) (2^w) (z.1,group o z.2.1,z.2.2)

theorem char_item (o s : Bool) (i : Fin (2^p)) (j : Fin (2^w)) :
    item o (char s i j) = char s (group o i) j := by
  change item o (HaarExpand.alphabet (2^p) (2^w) (high s,i,j)) = _
  simp only [item,Equiv.symm_apply_apply]
  rfl

def source (x : Initial p w K) : Source (p+1) w K := fun i => item (x.1 i) (x.2 i)

theorem mask_source (x : Initial p w K) (i : Fin K) :
    mask (source x) i = group (x.1 i) (mask x.2 i) := by
  simp only [mask,source,item,PulseRoute.outer,Equiv.symm_apply_apply]

theorem body_source (x : Initial p w K) (i : Fin K) :
    PulseRoute.body (source x i) = PulseRoute.body (x.2 i) := by
  simp only [PulseRoute.body,source,item,PulseRoute.inner,Equiv.symm_apply_apply]

theorem group_eq (o u : Bool) (i j : Fin (2^p)) :
    group o i = group u j ↔ o = u ∧ i = j := by
  have h : Function.Injective (Fin.cast (pow_succ' 2 p).symm) := (finCongr (pow_succ' 2 p).symm).injective
  simp only [group,h.eq_iff,Equiv.apply_eq_iff_eq,Prod.mk.injEq,high_eq]

theorem requested (x : Initial p w K) (i : Fin K) (j : Fin (2^p)) :
    mask (source x) i = group true j ↔ x.1 i = true ∧ mask x.2 i = j := by
  rw [mask_source,group_eq]

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Link Turn
section

/-! A three-CNOT transposition on the two high wires of a masked letter. -/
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

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

def bit (n : ℕ) : Fin (n+2) := ⟨n,by omega⟩
def flag (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩
theorem apart (n : ℕ) : bit n ≠ flag n := by simp [bit,flag]
def step (n : ℕ) := [controlNot (bit n) (flag n) (apart n)]
def back (n : ℕ) := [controlNot (flag n) (bit n) (apart n).symm]
def rotate (n : ℕ) := step n ++ back n ++ step n

def pair (x : Bits n) (s o : Bool) := field (field x s) o

theorem bit_at (x : Bits n) (s o : Bool) : pair x s o (bit n) = s := by
  change join (join x (fun _ : Fin 1 => s)) (fun _ : Fin 1 => o)
    (left (n+1) 1 (right n 1 0)) = _
  rw [join_left,join_right]

theorem flag_at (x : Bits n) (s o : Bool) : pair x s o (flag n) = o :=
  join_right (field x s) (fun _ : Fin 1 => o) 0

theorem reset (x : Bits n) (s o u : Bool) :
    Function.update (pair x s o) (bit n) u = pair x u o := by
  apply bits_ext (n:=n) (m:=2)
  · intro i
    have h : left n 2 i ≠ bit n := fun e => i.isLt.ne (congrArg Fin.val e)
    rw [Function.update_of_ne h]
    change pair x s o (left (n+1) 1 (left n 1 i)) = pair x u o (left (n+1) 1 (left n 1 i))
    simp only [pair,field,join_left]
  · intro i
    fin_cases i
    · change Function.update (pair x s o) (bit n) u (bit n) = pair x u o (bit n)
      rw [Function.update_self,bit_at]
    change Function.update (pair x s o) (bit n) u (flag n) = pair x u o (flag n)
    rw [Function.update_of_ne (apart n).symm,flag_at,flag_at]

theorem rewrite_flag (x : Bits n) (s o u : Bool) :
    Function.update (pair x s o) (flag n) u = pair x s u := by
  apply bits_ext (n:=n+1) (m:=1)
  · intro i
    have h : left (n+1) 1 i ≠ flag n := fun e => i.isLt.ne (congrArg Fin.val e)
    simp only [Function.update_of_ne h,pair,field,join_left]
  · intro i
    fin_cases i
    change Function.update (pair x s o) (flag n) u (flag n) = pair x s u (flag n)
    rw [Function.update_self,flag_at]

theorem rotated (x : Bits n) (s o : Bool) :
    run (rotate n) (ket (pair x s o)) = ket (pair x o s) := by
  rw [rotate,step,back,run_append,run_append,controlledNot_run,flag_at,bit_at,rewrite_flag,
    controlledNot_run,bit_at,flag_at,reset,controlledNot_run,flag_at,bit_at,rewrite_flag]
  cases s <;> cases o <;> rfl

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
