import FourierSchur.Recursion.RelayIn

-- Recursive Compiler Relay Global
section

/-! Print the entire circuit and its adjoint, including the two rectangle encoders. The initialization writes the first history bit before any halving. -/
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

def endGate (T : Machine) := inverseEnd T (block 3) (block 2)

theorem end_print (ht : Printed T) : Printed (endGate T) :=
  Direct.binary ht (block_print 3) (block_print 2)

def first (T Z : Machine) (q : ℕ) :=
  chain (sampler q)
    (write (rack T Z q) 0 (pairBits (PermutationPreparation.capacity q) (dimension q)))

def assemble (T Z : Machine) (q : ℕ) :=
  let D := rack T Z q
  chain (first T Z q) (chain (rounds T Z q) (wrap D (Z q)))

def circuit (T : Machine) := assemble T (endGate T)

theorem first_print (ht : Printed T) (hz : Printed Z) : Printed (first T Z) := by
  have hm : Fast PermutationPreparation.capacity := (TMPair.unpair.comp TMPair.unpair.snd).fst
  exact chain_printed sampler_printed (write_print (rack_fast ht hz) (fast_const 0)
    (RowHalvingPrint.pairBits_fast hm PermutationPreparation.dimension_fast))

theorem circuit_print (ht : Printed T) : Printed (circuit T) := by
  have hz := end_print ht
  exact chain_printed (first_print ht hz)
    (chain_printed (rounds_print ht hz) (wrap_print (rack_fast ht hz) hz))

theorem first_at (T Z : Machine) (L M r w A i : ℕ) :
    let q := job L M r w A i
    first T Z q = chain (sampler q) (write (rack T Z q) 0 (pairBits M (alphabet L M r A))) := by
  simp only [first,PermutationPreparation.capacity,dimension,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem first_action (h : Input L M r w) (A i : ℕ) (T Z : Machine) :
    PermutationCalls.Prepared (first T Z (job L M r w A i)) h A (tolerance A L) := by
  unfold PermutationCalls.Prepared
  intro J hr hd y
  have hm := (RowHalvingScale.data h).2.2.2.1
  have hp := sampled hm (by have := (RowHalvingScale.data h).2.2.1;omega : 0<r) h.site i h.scale A y
  have hs : pairBits M (alphabet L M r A) ≤ (sampler (job L M r w A i)).1 := hp.choose_spec.choose
  have hf := hs.trans (show (sampler (job L M r w A i)).1 ≤ rack T Z (job L M r w A i)
    from le_max_left _ _)
  rw [first_at]
  exact (hp.seq (write_map le_rfl hf 0 (state hd hr 1 y))).weaken (by rw [add_zero])

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Widen
section

/-! Per-occurrence costs for the two guarded calls and the reversible cutoff checks on the complete register bank. -/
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

def fee (L M r A : ℕ) := 4000*M*(initialWidth L M r A+1)

theorem call_paid (h : Covers (Lock T) lib (fun _ => J) (fun _ => J) H (codes L M r w A))
    (hi : i < 2*explicitJ L M r A) :
    Paid lib (runAt T (job L M r w A i)).2 J J H := by
  let p := RowEncoding.label L (RowHalvingPrint.requestAt L M r w (explicitJ L M r A) i,A)
  have ha : p ∈ codes L M r w A := by
    rw [PermutationCalls.codes_eq]
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  have hu : Covers (Lock T) lib (fun _ => J) (fun _ => J) H [p] := by
    intro a he
    rw [List.mem_singleton] at he
    exact he.symm ▸ h p ha
  have hp := hu.expand (PermutationCalls.billed_at T L M r w A i)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,zero_add] at hp
  exact hp

theorem row_paid (h : Covers (Lock T) lib (fun _ => J) (fun _ => J) H (codes L M r w A))
    (hx : Input L M r w) (Z : Machine) (u : ℕ) (hi : i < explicitJ L M r A) :
    let q := job L M r w A u
    Paid lib (row T Z (Nat.pair q i)).2 (cycleFee (rack T Z q) J (fee L M r A)) (4*J) H := by
  intro q
  have hf := rack_fit (w:=w) T Z u hi
  rw [raw,chain_width,chain_width,max_le_iff,max_le_iff] at hf
  have hc := check_budget hx hi
  rw [show q = job L M r w A u from rfl,row_job]
  exact cycle_paid hf.1 hf.2.2 hf.2.1
    (call_paid (i:=2*i) h (by omega)) (call_paid (i:=2*i+1) h (by omega))
    ((Nat.le_add_right ..).trans hc) i

theorem rounds_paid (h : Covers (Lock T) lib (fun _ => J) (fun _ => J) H (codes L M r w A))
    (hx : Input L M r w) (Z : Machine) (u : ℕ) :
    let q := job L M r w A u
    let n := explicitJ L M r A
    Paid lib (rounds T Z q).2 (n*cycleFee (rack T Z q) J (fee L M r A)) (n*(4*J)) H := by
  intro q n
  have eq : ticks q = n := ticks_job ..
  have hp := line_paid (k:=ticks) (q:=q) (C:=row T Z)
    (J:=cycleFee (rack T Z q) J (fee L M r A)) (K:=4*J) (H:=H) (lib:=lib)
    (fun i hi => row_paid h hx Z u (hi.trans_eq eq))
  rw [eq] at hp
  exact hp

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Last
section

/-! Complete forward and inverse error for the circuit containing the literal flag-controlled loop. The last inverse extension is guarded as well. -/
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

theorem accumulated (h : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L))
    (hX : 0≤X) (hb : 16*(factor A X+1) ≤ (L:ℝ)) :
    tolerance A L + (loss L M r A + 2*(6*tolerance A L+(tolerance A L+tolerance A L)))
      ≤ Real.exp (-(A:ℝ)*L) := by
  obtain ⟨_,_,hj,hw,_⟩ := PermutationNetwork.schedule h ha hX hb
  have hf : 0 ≤ factor A X := by unfold factor; positivity
  have hL : 0 ≤ (L:ℝ) := by positivity
  have hk : (explicitJ L M r A:ℝ) ≤ factor A X*L :=
    le_trans (Nat.cast_le.mpr hj) (by linarith only [hw])
  have he : 5*(explicitJ L M r A:ℝ)+17 ≤ Real.exp L := by
    linarith only [hk,hb,hf,Real.quadratic_le_exp_of_nonneg hL,
      mul_le_mul_of_nonneg_right hb hL,Nat.cast_nonneg (α:=ℝ) (explicitJ L M r A)]
  have hid : Real.exp (-(A:ℝ)*L) = Real.exp L * tolerance A L := by
    rw [tolerance,← Real.exp_add]
    congr 1
    ring
  have ht : 0 ≤ tolerance A L := (Real.exp_pos _).le
  unfold loss
  linarith only [mul_le_mul_of_nonneg_right he ht,hid]

theorem circuit_action (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0≤X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (hL : 840+5*X+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ) (y : Domain M r w) :
    Maps (circuit T (job L M r w A i)) (InitWires.src y.val)
      (permuted (RowHalvingScale.data h).2.2.1 y) (Real.exp (-(A:ℝ)*L)) := by
  have he : 0 ≤ tolerance A L := (Real.exp_pos _).le
  have ch := Permutation.children h hX hb i
  have h₁ := rounds_action hT hn h ha hX hb hs (endGate T) i y
  have h₂ := PermutationCalls.terminal ht hT hn h ha hX hb hs hp hL he he
    (block 3) (block 2) i ch.1 ch.2
  have h₃ := wrap_terminal (rack T (endGate T) (job L M r w A i)) _ _ _ h₂ y
  exact ((first_action h A i T (endGate T) y).seq
    (h₁.seq h₃)).weaken (accumulated h ha hX hb)

theorem exact_output {a : ℝ} (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0≤X)
    (hb : 16*(factor ⌈a⌉₊ X+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r w ⌈a⌉₊)
    (hp : 0<a) (hL : 840+5*X+((⌈a⌉₊:ℕ):ℝ)+1 ≤ (L:ℝ)) (i : ℕ) :
    Permutation.exact_output h (circuit T (job L M r w ⌈a⌉₊ i)) a := by
  intro y
  have hu := Nat.le_ceil a
  have h₁ := circuit_action ht hT hn h ha hX hb hs (hp.trans_le hu) (by linarith) i y
  have h₂ := h₁.weaken (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hu) (Nat.cast_nonneg L)))
  exact ⟨h₂,h₂.reverse⟩

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay High
section

/-! Every later controlled operation and flag update fixes a branch whose first failure has already been stored. -/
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

theorem cycle_bypass {a b : Cell} (ha : a.1≤D) (hc : (check M j).1≤D)
    (hb : b.1≤D) (h : k ≤ i+1) :
    bypass D k (cycle D M j i a b) :=
  (wrap_bypass ha k).seq ((wrap_bypass hc k).seq
    (((post_bypass D (i+1) (pairBits M j)).earlier h).seq (wrap_bypass hb k)))

theorem turn_bypass (T Z : Machine) (u : ℕ) (hi : i < explicitJ L M r A)
    (hk : k ≤ i+1) :
    let D := rack T Z (job L M r w A u)
    bypass D k (turn D T L M r w A i) := by
  have ha := rack_fit (w:=w) T Z u hi
  rw [raw,chain_width,chain_width,max_le_iff,max_le_iff] at ha
  exact cycle_bypass ha.1 ha.2.1 ha.2.2 hk

theorem row_bypass (T Z : Machine) (hi : i < explicitJ L M r A)
    (hk : k ≤ i+1) (u : ℕ) :
    let q := job L M r w A u
    let D := rack T Z q
    let N := PermutationCalls.Line.room ticks (row T Z) q
    ∀ b : Bits N, stopped D k b →
      run (PermutationCalls.Line.row ticks (row T Z) q i) (ket b) = ket b := by
  intro q D N b hh
  have ha : bypass D k (row T Z (PermutationCalls.Line.select ticks q i)) := by
    rw [PermutationCalls.Line.at_index (hi.trans_eq (ticks_job L M r w A u).symm),
      row_job]
    exact turn_bypass (w:=w) T Z u hi hk
  exact ha.widened (PermutationCalls.Line.fits ticks (row T Z) q i) b hh

def tailLoop (T Z : Machine) (q s : ℕ) : Cell :=
  ⟨PermutationCalls.Line.room ticks (row T Z) q,
    ((List.range (ticks q)).drop s).flatMap (PermutationCalls.Line.row ticks (row T Z) q)⟩

theorem discard (F : ℕ → Circuit N) (b : Bits N) (s J : ℕ)
    (h : ∀ i, s ≤ i → i < J → run (F i) (ket b) = ket b) :
    run (((List.range J).drop s).flatMap F) (ket b) = ket b := by
  have aux (l : List ℕ) (hl : ∀ i ∈ l, s ≤ i ∧ i < J) :
      run (l.flatMap F) (ket b) = ket b := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      obtain ⟨ha,hb⟩ := hl i List.mem_cons_self
      rw [List.flatMap_cons,run_append,h i ha hb,ih (fun j hj => hl _ (List.mem_cons_of_mem _ hj))]
  apply aux
  intro i hi
  obtain ⟨t,ht,he⟩ := List.mem_iff_getElem.mp hi
  rw [List.getElem_drop,List.getElem_range] at he
  rw [List.length_drop,List.length_range] at ht
  omega

theorem tail_bypass (T Z : Machine) (L M r w A u s : ℕ) :
    let q := job L M r w A u
    let D := rack T Z q
    bypass D (s+1) (tailLoop T Z q s) := by
  dsimp only [bypass,tailLoop]
  intro b hh
  refine discard _ b _ _ ?_
  intro i ha hb
  rw [ticks_job] at hb
  exact row_bypass (L:=L) (r:=r) (w:=w) (M:=M) (A:=A) (k:=s+1) (i:=i)
    T Z hb (Nat.succ_le_succ ha) u b hh

theorem suffix_bypass (T Z : Machine) (L M r w A u s : ℕ) :
    let q := job L M r w A u
    let D := rack T Z q
    bypass D (s+1) (chain (tailLoop T Z q s) (wrap D (Z q))) := by
  intro q D
  have hz : (Z q).1≤D := (le_max_right ..).trans (le_max_right ..)
  exact (tail_bypass T Z L M r w A u s).seq (wrap_bypass hz _)

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Low
section

/-! A hit leaves the running bit set, the history trace intact and no unassigned history wire charged. This applies also to the very first collision flag. -/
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

theorem prefix_hit (w : Bits (room D i)) (hz : w (slot D i) = false)
    (hy : w (stop D i) = false) (hx : w (sense D i p) = true) :
    ∃ w' : Bits (room D i), run (write D i p).2 (ket w) = ket w' ∧
      stopped D (i+1) w' ∧ w' (slot D i) = true ∧
      ∀ j : Fin (room D i), j.val < index D → w' j = w j := by
  let z := Function.update (Function.update w (slot D i) true) (stop D i) true
  have he := write_hit w hz hy p
  rw [hx] at he
  refine ⟨z,he,⟨?_,?_⟩,?_,?_⟩
  · intro k hk
    have ha : k=stop D i := Fin.ext hk
    simp [z,ha]
  · intro k hk
    have hb := k.isLt
    unfold room at hb
    omega
  · simp [z,(later D i).ne.symm]
  · intro k hk
    have ht : k < stop D i := hk
    simp [z,ht.ne,(ht.trans (later D i)).ne]

theorem stopped_pad (w : Bits n) (hw : stopped D i w) (ha : n≤N) (hb : index D < n) :
    stopped D i (Reach.zeroFill N w) := by
  constructor
  · intro j hj
    have hj' : j.val<n := hj.symm ▸ hb
    change (if h : j.val<n then w ⟨j.val,h⟩ else false) = true
    rw [dif_pos hj']
    exact hw.1 _ hj
  · intro j hj
    change (if h : j.val<n then w ⟨j.val,h⟩ else false) = false
    split
    · exact hw.2 _ hj
    · rfl

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
