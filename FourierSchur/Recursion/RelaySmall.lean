import FourierSchur.Recursion.RelayGlobal

-- Recursive Compiler Relay Small
section

/-! The final inverse extension has four ordered digital calls. -/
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
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)

open PermutationCalls (Budget tailKeys)

theorem end_budget (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    Budget T (endGate T (job L M r w A i)) (tailKeys L M r w A [] [])
      (material L M r A e + external L M r w) := by
  have h := PermutationCalls.tail_bill (T:=T) (E:=block 3) (F:=block 2) (A:=A) x i
    (Budget.gates _) (Budget.gates _)
  have hf := PermutationCalls.four_bound ht ho hn x ha hX hb hs hp
  have ht' := Permutation.terminal_bill x (PermutationCalls.closing x ha hX hb hs).1 A i
  apply h.weaken
  unfold material PermutationCalls.overhead
  dsimp only at hf ht' ⊢
  omega

theorem pay_four (h : Covers (Lock T) lib (fun _ => J) (fun _ => J) H (codes L M r w A))
    {S : ℕ} (g : Budget T v (tailKeys L M r w A [] []) S) :
    v.1 ≤ S ∧ Paid lib v.2 (S+4*J) (4*J) H := by
  obtain ⟨p,hh,hp⟩ := g
  have sub : Covers (Lock T) lib (fun _ => J) (fun _ => J) H (tailKeys L M r w A [] []) := by
    intro n hn
    apply h
    rw [PermutationCalls.codes_eq]
    exact List.mem_append.mpr (.inr hn)
  have y := sub.expand hh
  have eq : ((tailKeys L M r w A [] []).map (fun _ => J)).sum = 4*J := by
    change J+(J+(J+(J+0))) = 4*J
    omega
  rw [eq] at y
  exact ⟨by omega,y.relax (Nat.add_le_add_right (by omega) _)⟩

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Store
section

/-! A uniform bound for every pair of forward and reverse slots. -/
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
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)

def initial (L M r A : ℕ) := 10^10*M*(initialWidth L M r A+1)^3

def spaceFee (L M r A e : ℕ) :=
  (explicitJ L M r A+1)*(PermutationCalls.slotWidth L M r A e + fee L M r A)

theorem storage (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A) (i : ℕ) :
    PermutationCalls.Line.room ticks (localWord T) (job L M r w A i) ≤ spaceFee L M r A e := by
  have he := ticks_job L M r w A i
  unfold spaceFee
  rw [← he] -- only the coefficient
  apply PermutationCalls.Line.room_bound (he.symm ▸ PermutationCalls.positive_depth x A)
  intro j hj
  rw [he] at hj
  have hf := (PermutationCalls.round_action ho hn x ha hX hb hs hj).1
  rw [PermutationCalls.step, chain_width, chain_width,max_le_iff,max_le_iff] at hf
  have hc := check_budget x hj
  rw [local_job,raw,chain_width,chain_width]
  exact max_le (hf.1.trans (Nat.le_add_right ..)) (max_le
    ((show (check M (axis L M r A j)).1 ≤ fee L M r A by
      unfold fee
      dsimp only at hc
      omega).trans (Nat.le_add_left ..)) (hf.2.2.trans (Nat.le_add_right ..)))

theorem start_pay (x : Input L M r w) (i A : ℕ) :
    let u := sampler (job L M r w A i)
    u.2.length + 6*u.1 ≤ initial L M r A := by
  have h := (RowHalvingScale.data x).2.2
  exact sampler_budget h.2.1 (by have := h.1;omega) L w A i

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Frame
section

/-! Binary capacities use linear data storage and polynomial scratch. -/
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
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open Direct.Explicit
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)

theorem digit_sum (n : ℕ) : SmallDigits.size n ≤ n*(bits n+1) := by
  induction n with
  | zero => simp [SmallDigits.size]
  | succ n ih =>
    cases n with
    | zero => simp [SmallDigits.size]
    | succ k =>
      rw [SmallDigits.size,Nat.succ_mul,add_comm]
      have ht : bits (k+1) ≤ bits (k+2) := Nat.clog_mono_right 2 (Nat.le_succ _)
      apply Nat.add_le_add
      · exact ih.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ ht))
      · exact Nat.succ_le_succ ht

theorem frame_cost (hn : 2≤n) (D : ℕ) :
    capacityWidth n D ≤ 500*n*(bits n+1) + allot n D := by
  have hd := digit_sum n
  have hb := Nat.le_mul_of_pos_left (bits n) (by omega : 0<n)
  have hp := Nat.sub_add_cancel hn
  simp only [capacityWidth,capacityBank,frameWidth,frameExtra,frameRoom,peelRoom,
    splitRoom,cosetBatch,cosetFee,sumFee,skipWidth,skipFee,missSize,exactCost,
    work,degree,SmallUniform.request,Nat.unpair_pair,hp,SchurSlice.W,FourierCode.wires,registers]
  rw [show SmallCycleControl.bits n = bits n from rfl,show Nat.clog 2 (n+1) = bits n from rfl]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hd ⊢
  ring_nf at hb hd ⊢
  omega

theorem binary_frame (hn : 2≤n) (N : ℕ) :
    (Binary.callAt N n).1 ≤ 500*n*(bits n+1)+allot n (Binary.precision N n) := by
  simp only [Binary.callAt,Binary.address,rawWidth,capWidth,capRequest,degree,SmallUniform.request,
    Nat.unpair_pair,Nat.sub_add_cancel hn]
  exact frame_cost hn _

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Free
section

/-! The polynomial bound is independent of capacities and the caller. -/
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
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open Direct.Explicit
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)

def scratch (N : ℕ) := SmallCost.poly (11+6*N)

theorem scratch_power : ∃ c d : ℕ, ∀ N : ℕ, 1 ≤ N → scratch N ≤ c*N^d := by
  obtain ⟨P,hP⟩ := SmallCost.polynomial
  have aux (Q : Polynomial ℕ) : ∃ c d : ℕ, ∀ N : ℕ, 1≤N →
      Q.eval (11+6*N) ≤ c*N^d := by
    induction Q using Polynomial.induction_on' with
    | add p q u v =>
      obtain ⟨b,e,h⟩ := u
      obtain ⟨c,d,k⟩ := v
      refine ⟨b+c,max e d,fun N hn => ?_⟩
      rw [Polynomial.eval_add,Nat.add_mul]
      exact Nat.add_le_add ((h N hn).trans (Nat.mul_le_mul_left b
        (Nat.pow_le_pow_right hn (le_max_left _ _)))) ((k N hn).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hn (le_max_right _ _))))
    | monomial i a =>
      refine ⟨a*17^i,i,fun N hn => ?_⟩
      rw [Polynomial.eval_monomial,Nat.mul_assoc,← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨c,d,h⟩ := aux P
  exact ⟨c,d,fun N hn => (hP _).symm.le.trans (h N hn)⟩

def memoryFee (M N : ℕ) := 5000000000000*(M*N + scratch N)

theorem memory_fit (hn : 2≤n) (h : n ≤ M) (hm : bits M+1 ≤ N) :
    (Binary.callAt N n).1 ≤ memoryFee M N := by
  have hb : bits n ≤ bits M := Nat.clog_mono_right 2 (Nat.succ_le_succ h)
  have hd : Nat.clog 2 n ≤ bits n := Nat.clog_mono_right 2 (Nat.le_succ _)
  have hp : SmallDigits.precision n (Binary.precision N n) ≤ 11+6*N := by
    unfold SmallDigits.precision Binary.precision
    omega
  obtain ⟨P,hP⟩ := SmallCost.polynomial
  have hs := SmallCost.eval_mono P hp
  rw [hP,hP] at hs
  have h₁ := Nat.mul_le_mul h (by omega : bits n+1 ≤ N)
  have h₂ := Nat.mul_le_mul h (by omega : Nat.clog 2 n+1 ≤ N)
  apply (binary_frame hn N).trans
  unfold memoryFee scratch allot SmallCost.memory SmallValid.bits
  rw [Nat.mul_assoc 500]
  omega

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Head
section

/-! The terminal control only pays for the two scratch regions. -/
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
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open Direct.Explicit
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)

def tiles (M N : ℕ) := coefficient*M*(N+2)^5

theorem bank_space (hd : 2≤d) (hw : 1≤w) (h : d*w ≤ M) (hm : (M:ℝ) ≤ Real.exp N)
    (hb : bits M+1 ≤ N) :
    (bank N d w).1 ≤ tiles M N + memoryFee M N := by
  have a := Nat.le_mul_of_pos_right d hw
  have b := Nat.le_mul_of_pos_left w (by omega : 0<d)
  rw [bank_eq hd hw]
  exact (Strict.UniformStop.rectangle_width (hd.trans a) hd a b
    ((Nat.cast_le.mpr h).trans hm)).trans (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) (memory_fit (hd.trans a) h hb))

theorem rooms (x : Input L M r w) (hm : (M:ℝ)≤Real.exp (L^2:ℕ))
    (hb : bits M+1 ≤ L^2) (A i : ℕ) :
    let z := job L M r w A i
    (block 3 z).1 + (block 2 z).1 ≤ 2*(tiles M (L^2) + memoryFee M (L^2)) := by
  have hd := (RowHalvingScale.data x).2.2.2.2.2.1
  have hv := (RowHalvingScale.cut x).2.2.2.1
  obtain ⟨_,_,_,_,a,b,_⟩ := RowHalvingScale.areas x
  dsimp only
  rw [block_at,block_at,two_mul (tiles M (L^2)+memoryFee M (L^2))]
  exact Nat.add_le_add (bank_space (d:=3*delta L r) (by omega) hv b hm hb)
    (bank_space (d:=2*delta L r) (by omega) hv a hm hb)

theorem delta_terminal (T : Machine) (z : ℕ) :
    (endGate T z).2.length = (inverseEnd T idle idle z).2.length +
      (block 3 z).2.length + (block 2 z).2.length := by
  simp only [endGate,inverseEnd,roll,chain_length]
  rw [Permutation.delta_middle (block 3) (block 2)]
  omega

theorem locked_gap {a b : Cell} {l : List ℕ} {s m : ℕ}
    (u : Budget T a l (m+s)) (v : PermutationCalls.Has T b l)
    (h : a.2.length = b.2.length + m) : a.1 ≤ s := by
  obtain ⟨g,hg,hu⟩ := u
  obtain ⟨p,hh⟩ := v
  rw [RowEncoding.locked_length hg,RowEncoding.locked_length hh] at h
  omega

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
