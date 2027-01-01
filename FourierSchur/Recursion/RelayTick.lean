import FourierSchur.Recursion.RelayFee

-- Recursive Compiler Relay Tick
section

/-! From a local bad bit to an exact halt on the complete padded suffix, preserving all data. -/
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
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)
open VariableBack (bit)
open Tableaux (Word)
open InitLayout (Index)
open BitCircuit (code)
open RowHalvingPrint (packed)
open NandCompiler (left right join_left join_right)

def halts (D i p : ℕ) (u : Bits n) (v : Cell) : Prop :=
  let R := room D i
  let W := max R v.1
  let F := chain (write D i p) v
  ∃ u' : Bits R, u' (slot D i) = true ∧ u' (stop D i) = true ∧
    (∀ j : Fin R, j.val < index D → u' j = Reach.zeroFill R u j) ∧
    run F.2 (ket (Reach.zeroFill W u)) = ket (Reach.zeroFill W u') ∧
    run (dagger F.2) (ket (Reach.zeroFill W u')) = ket (Reach.zeroFill W u)

theorem pad_twice (u : Bits n) (h : n ≤ m) (N : ℕ) :
    Reach.zeroFill N (Reach.zeroFill m u) = Reach.zeroFill N u := by
  funext j
  unfold Reach.zeroFill
  by_cases hj : j.val < m
  · rw [dif_pos hj]
  · rw [dif_neg hj,dif_neg (fun hu => hj (hu.trans_le h))]

theorem halt (u : Bits n) (h : n≤D) (hx : lane p u D i = true)
    (hc : bypass D (i+1) v) : halts D i p u v := by
  let R := room D i
  let W := max R v.1
  have ht : index D < R := by unfold R room;omega
  obtain ⟨u',he,hs,hz,hg⟩ := prefix_hit (Reach.zeroFill R u)
    (show Reach.zeroFill R u (slot D i) = false from dif_neg
      (by change ¬index D+1+i<n;unfold index;omega))
    (show Reach.zeroFill R u (stop D i) = false from dif_neg
      (by change ¬index D<n;unfold index;omega)) hx
  refine ⟨u',hz,hs.1 _ rfl,hg,?_⟩
  suffices hy : run (chain (write D i p) v).2 (ket (Reach.zeroFill W u)) =
      ket (Reach.zeroFill W u') by
    refine ⟨hy,?_⟩
    rw [run_dagger]
    exact (run _).symm_apply_eq.mpr hy.symm
  have hl : R ≤ W := le_max_left ..
  have leftRun : run (widen hl (write D i p).2) (ket (Reach.zeroFill W u)) =
      ket (Reach.zeroFill W u') := by
    have eh (x : Bits R) : ReachPad hl (ket x) = ket (Reach.zeroFill W x) := ReachPad_ket hl x
    erw [← pad_twice u (h.trans (margin D i)) W,← eh,SmallUniform.widen_run,he,eh]
  change run (widen hl (write D i p).2 ++ widen (le_max_right R v.1) v.2)
    (ket (Reach.zeroFill W u)) = _
  erw [run_append,leftRun,hc.widened _ _ (stopped_pad u' hs hl ht)]

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay First
section

/-! Collisions during initialization set the first flag and skip every remaining gate block. -/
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
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)
open VariableBack (bit)
open Tableaux (Word)
open InitLayout (Index)
open BitCircuit (code)
open RowHalvingPrint (packed)
open NandCompiler (left right join_left join_right)

def restOf (T Z : Machine) (q s : ℕ) :=
  chain (tailLoop T Z q s) (wrap (rack T Z q) (Z q))

def firstCase (T Z : Machine) (L M r w A i : ℕ) : Prop :=
  let q := job L M r w A i
  let D := rack T Z q
  let d := alphabet L M r A
  ∃ hd : 2≤d, ∀ z : Index M, ∀ x : Word z.1.val d,
    (lane (pairBits M d) (tag hd z x) D 0 = true ↔ ¬Function.Injective x) ∧
    (¬Function.Injective x → halts D 0 (pairBits M d) (tag hd z x) (restOf T Z q 0))

theorem collision_stop (T Z : Machine) (x : Input L M r w) (A i : ℕ) :
    firstCase T Z L M r w A i := by
  have hm := (RowHalvingScale.data x).2.2.2.1
  have hr := (RowHalvingScale.data x).2.2.1
  have hd := hm.trans (PermutationPreparation.big L M A (show 0<r by omega))
  have hw : marked M (alphabet L M r A) ≤ rack T Z (job L M r w A i) := by
    apply le_trans _ (le_max_left _ _)
    rw [sampler_job,sampleCell_eq hm hd,seed,chain_width]
    exact (launch_out hm hd).trans (le_max_right ..)
  refine ⟨hd,fun z y => ?_⟩
  have he := read_collision hd z y ((Nat.le_add_right ..).trans hw)
  exact ⟨he,fun hy => halt _ hw (he.mpr hy) (suffix_bypass T Z L M r w A i 0)⟩

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Half
section

/-! An overflow at step i keeps the failed pair and skips the immediate inverse, the remaining rounds and the final inverse extension. -/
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
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)
open VariableBack (bit)
open Tableaux (Word)
open InitLayout (Index)
open BitCircuit (code)
open RowHalvingPrint (packed)
open NandCompiler (left right join_left join_right)

def afterTest (T Z : Machine) (q L M r w A i : ℕ) :=
  chain (wrap (rack T Z q) (runAt T (job L M r w A (2*i+1)))) (restOf T Z q (i+1))

def stepCase (T Z : Machine) (L M r w A u i : ℕ) : Prop :=
  let q := job L M r w A u
  let D := rack T Z q
  let j := axis L M r A i
  ∃ hj : 2≤j, ∀ x : HalfRoute.Layout M (2*j),
    let o := recordBits (HalfRoute.mark hj (by omega : j≤2*j) x)
    lane (pairBits M j) o D (i+1) = HalfRoute.bad j x ∧
    (HalfRoute.bad j x = true → halts D (i+1) (pairBits M j) o (afterTest T Z q L M r w A i))

theorem test_stop (T Z : Machine) (h : Input L M r w) (u : ℕ) (hi : i<explicitJ L M r A) :
    stepCase T Z L M r w A u i := by
  let q := job L M r w A u
  let D := rack T Z q
  let j := axis L M r A i
  have hj : 2≤j := (RowHalvingPrint.level_bounds h hi).1
  have hm := (RowHalvingScale.data h).2.2.2.1
  have hf := rack_fit (w:=w) T Z u hi
  rw [raw,chain_width,chain_width,max_le_iff,max_le_iff] at hf
  have hc := hf.2.1
  rw [check_eq hm hj] at hc
  have hw : span M (2*j) j ≤ D := (cut_out hm (by omega : 2≤2*j) j).trans hc
  have hg : bypass D (i+1+1) (afterTest T Z q L M r w A i) :=
    (wrap_bypass hf.2.2 _).seq (suffix_bypass T Z L M r w A u (i+1))
  refine ⟨hj,?_⟩
  intro x o
  have he : lane (pairBits M j) o D (i+1) = HalfRoute.bad j x :=
    read_bad hj (by omega : j≤2*j) x ((Nat.le_add_right ..).trans hw) i
  exact ⟨he,fun hx => halt o hw (he.trans hx) hg⟩

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Control
section

/-! The concrete loop, both exact stopping conditions, and the resource lists for both copies of each Fourier block. -/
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
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)
open VariableBack (bit)
open Tableaux (Word)
open InitLayout (Index)
open BitCircuit (code)
open RowHalvingPrint (packed)
open NandCompiler (left right join_left join_right)

def controlled (T : Machine) (L M r w A u : ℕ) : Prop :=
  let Z := endGate T
  let q := job L M r w A u
  let D := rack T Z q
  circuit T q = chain
    (chain (sampler q) (write D 0 (pairBits M (alphabet L M r A))))
    (chain (rounds T Z q) (wrap D (Z q))) ∧
  ticks q = explicitJ L M r A ∧
  firstCase T Z L M r w A u ∧
  (∀ i < explicitJ L M r A,
    row T Z (Nat.pair q i) = turn D T L M r w A i ∧ stepCase T Z L M r w A u i) ∧
  ∀ i, bypass D (i+1) (restOf T Z q i)

theorem controls (T : Machine) (x : Input L M r w) (A u : ℕ) :
    controlled T L M r w A u := by
  refine ⟨?_,ticks_job ..,collision_stop _ _ x A u,fun i hi =>
    ⟨row_job ..,test_stop _ _ x u hi⟩,fun i => suffix_bypass T (endGate T) L M r w A u i⟩
  dsimp only [circuit,assemble]
  rw [first_at]

def guardedList (L M r w : ℕ) :=
  let l := RowHalvingScale.fourier L M r w
  l ++ l.reverse

theorem doubled (h : Permutation.calls_at L M r w A) :
    let l := guardedList L M r w
    l.length = 12 ∧ L^5*(l.map Prod.fst).sum ≤ 180*M ∧
    (l.map (Permutation.lengths L)).sum = 2*total L M r w ∧
    ∀ z ∈ l, z.2=w ∧ 1≤z.1 ∧ z.1≤M := by
  obtain ⟨hl,hp,hr⟩ := h
  dsimp only [guardedList,total]
  simp only [List.length_append,List.length_reverse,List.map_append,List.map_reverse,
    List.sum_append,List.sum_reverse,Nat.mul_add,List.mem_append,List.mem_reverse,or_self]
  refine ⟨by omega,by omega,by omega,fun z hz => ?_⟩
  have h := hr z hz
  exact ⟨h.2.2.1,h.1,h.2.1⟩

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Final
section

/-! Algorithm 5.3. One fixed uniform machine with the specified collision and overflow flags, forward and reverse error, and physical resource bounds. -/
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
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)
open VariableBack (bit)
open Tableaux (Word)
open InitLayout (Index)
open BitCircuit (code)
open RowHalvingPrint (packed)
open NandCompiler (left right join_left join_right)
open MainPhysical (hardware access joinBank)
open Permutation (start table_of equipped)
variable {table : ℕ → ℕ → ℕ → Library}

def realization (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t e c d : ℕ)
    (x : Input L M r w) (a : ℝ) : Prop :=
  let A := ⌈a⌉₊
  let J := explicitJ L M r A
  let q := InitSchedule.precision A L
  let lib := joinBank table (L^2)
  let l := guardedList L M r w
  (∀ j < J, ¬ InitSchedule.fits M q (InitSchedule.size (base L r) j)) ∧
  InitSchedule.fits M q (InitSchedule.size (base L r) J) ∧
  (calls L M r w J).length = 2*J+4 ∧ 2*J+4≤L^2 ∧
  regular V lib t L M r w A ∧ Permutation.calls_at L M r w A ∧
  l.length = 12 ∧ L^5*(l.map Prod.fst).sum ≤ 180*M ∧
  (l.map (Permutation.lengths L)).sum = 2*total L M r w ∧
  (∀ z ∈ l, z.2=w ∧ 1≤z.1 ∧ z.1≤M) ∧
  ∀ i : ℕ,
    let u := circuit T (job L M r w A i)
    controlled T L M r w A i ∧
    Permutation.exact_output x u a ∧
    Strict.UniformStop.bothWays lib u
      (coefficientAll c*(M*L^(2*(e+d+9)))+2*total L M r w)
      (2*(M*L^(2*(e+d+8)))) (((M:ℝ)/r)*(L:ℝ)^(2*e))

theorem complete (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (hc : ∀ N : ℕ, 1≤N → scratch N ≤ c*N^d)
    {a : ℝ} (hp : 0<a) (hX : 0≤X) (x : Input L M r w)
    (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hL : start K ⌈a⌉₊ X ≤ L) :
    realization V T table t e c d x a := by
  obtain ⟨hn,hb,hr⟩ := Permutation.stages hL
  obtain ⟨m,g,_,_,_,hj,_⟩ := PermutationNetwork.schedule x ha hX hb
  have hs := equipped h hn x ha hX hb
  have hu := Permutation.six x hX hb
  obtain ⟨b,f,s,hg⟩ := doubled hu
  refine ⟨m,g,RowHalvingScale.call_count ..,hj,hs,hu,b,f,s,hg,?_⟩
  intro i
  exact ⟨controls T x _ i,exact_output ht ho hn x ha hX hb hs hp hr i,
    charge ht ho hn x ha hX hb hs (hp.trans_le (Nat.le_ceil a)) i (hc _ (by omega))⟩

theorem algorithm_5_3 :
    ∃ (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e c d : ℕ),
      0 < coefficientAll c ∧
      Printed V ∧ Printed T ∧ access V table t K ∧
      MainPhysical.Digital.row_program V T t K e ∧
      Printed sampler ∧ Printed (endGate T) ∧ Printed (circuit T) ∧
      ∀ a X : ℝ, 0<a → 0≤X → ∀ {L M r w : ℕ}, ∀ x : Input L M r w,
        ((r*w:ℕ):ℝ) ≤ Real.exp (X*L) → start K ⌈a⌉₊ X ≤ L →
        realization V T table t e c d x a := by
  obtain ⟨V,T,t,K,e,hv,_,hi,hp,_⟩ := MainPhysical.Digital.row_supply
  obtain ⟨table,h⟩ := table_of hi
  obtain ⟨c,d,hc⟩ := scratch_power
  exact ⟨V,T,table,t,K,e,c,d,by unfold coefficientAll;omega,hv,hp.1,h,hp,sampler_printed,
    end_print hp.1,circuit_print hp.1,
    fun _ _ ha hX _ _ _ _ x hu hl => complete hp.1 hp.2.1 h hc ha hX x hu hl⟩

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
