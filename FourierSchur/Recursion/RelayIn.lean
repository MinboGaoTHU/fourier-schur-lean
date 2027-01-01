import FourierSchur.Recursion.RelayArm
import FourierSchur.Recursion.TapePrice

-- Recursive Compiler Relay In
section

/-! One high call, a test, a permanent record and one inverse low call. Each conditional circuit reads the common stop wire. -/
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

theorem wrap_inverse (D : ℕ) (hd : 2≤d) (hr : r≤d) (ht : 0<θ)
    (hv : MainPhysical.PhysicalAction v M d w θ ε) (y : Domain M r w) :
    Maps (wrap D (directed v true)) (state hd hr θ y) (state hd hr 1 y) (2*ε) := by
  have hh : Rest (directed v true).2 ε := (phase_rest hd hv).inverse
  have he := wrap_map D hh (PermutationCalls.on_state hd hr hv y).reverse
  rwa [InteractionLayerNext.Order.half_norm hd hr ht,one_mul,← two_mul] at he

theorem wrap_test (D : ℕ) (hm : 2≤M) (hj : 2≤j)
    {ψ : Space n} {φ : Space m} (hv : Maps (check M j) ψ φ ε) :
    Maps (wrap D (check M j)) ψ φ ε := by
  have hz : Rest (check M j).2 0 := by
    rw [check_eq hm hj]
    unfold Rest
    rw [cut_zero hm hj (by omega : j ≤ 2*j),sub_self,norm_zero]
  have hh := wrap_map D hz hv
  rwa [mul_zero,zero_add] at hh

def cycle (D M j i : ℕ) (a b : Cell) :=
  chain (wrap D a) (chain (wrap D (check M j))
    (chain (write D (i+1) (pairBits M j)) (wrap D b)))

theorem cycle_maps {a b : Cell} (D i : ℕ) (hm : 2≤M) (hj : 2≤j)
    (hr : r≤j) (ht : 0<θ) (y : Domain M r w)
    (ha : MainPhysical.PhysicalAction a M (2*j) w θ δ)
    (hb : MainPhysical.PhysicalAction b M j w θ δ)
    (hc : Maps (check M j) (state (by omega : 2≤2*j) (by omega : r≤2*j) θ y)
      (state hj hr θ y) ε)
    (hd : pairBits M j ≤ D) (he : δ≤ε) :
    Maps (cycle D M j i (directed a false) (directed b true))
      (state (by omega : 2≤2*j) (by omega : r≤2*j) 1 y) (state hj hr 1 y) (5*ε) := by
  have high := wrap_phase D (by omega : 2≤2*j) (by omega : r≤2*j) ha y
  have low := wrap_inverse D hj hr ht hb y
  have mid := wrap_test D hm hj hc
  have add := write_map le_rfl hd (i+1) (state hj hr θ y)
  exact (high.seq (mid.seq (add.seq low))).weaken (by linarith only [he])

def turn (D : ℕ) (T : Machine) (L M r w A i : ℕ) :=
  cycle D M (axis L M r A i) i (runAt T (job L M r w A (2*i)))
    (runAt T (job L M r w A (2*i+1)))

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Out
section

/-! The two physical calls use the same parameter. On the common success image the only new error is the cost of the two vacuum work registers. -/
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

def raw (T : Machine) (L M r w A i : ℕ) :=
  chain (runAt T (job L M r w A (2*i)))
    (chain (check M (axis L M r A i)) (runAt T (job L M r w A (2*i+1))))

theorem pair_fits (hm : 2≤M) (hj : 2≤j) : pairBits M j ≤ (check M j).1 := by
  rw [check_eq hm hj]
  exact cut_pair _ _ _

theorem turn_action (hT : Ordered V T t K e) (hn : K ≤ L^2) (h : Input L M r w)
    (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r w A)
    (hi : i < explicitJ L M r A) (hf : (raw T L M r w A i).1 ≤ D) :
    let j := axis L M r A i
    ∃ hj : 2 ≤ j, ∃ hr : r ≤ j, ∀ y : Domain M r w,
      Maps (turn D T L M r w A i) (state (by omega : 2 ≤ 2*j) (by omega) 1 y)
        (state hj hr 1 y) (5*tolerance A L) := by
  intro j
  have h₁ : 4 ≤ (L:ℝ) ∧ (A:ℝ)+1+X+2 ≤ L ∧ (A:ℝ)+1 ≤ L := by
    have := Nat.cast_nonneg (α:=ℝ) A
    unfold factor at hb
    constructor
    · linarith
    constructor <;> linarith
  have hl : 4 ≤ L := by exact_mod_cast h₁.1
  obtain ⟨hv,_⟩ := PermutationNetwork.accuracy h ha hX hb
  obtain ⟨_,hu,hd,_⟩ := RowHalvingPrint.paired L M r w hi
  obtain ⟨h₂,h₃⟩ := RowHalvingPrint.level_parameter h hl hi
  have hu' := List.mem_of_getElem? hu
  have hd' := List.mem_of_getElem? hd
  obtain ⟨_,pu⟩ := PermutationCalls.supplied hT hn h hu' (hv _ hu') (hs _ hu')
  obtain ⟨_,pd⟩ := PermutationCalls.supplied hT hn h hd' (hv _ hd') (hs _ hd')
  rw [h₂] at pu
  rw [h₃] at pd
  have hm := (RowHalvingScale.data h).2.2.2.1
  obtain ⟨hj,hr,mid⟩ := check_action h hi ha hX h₁.2.1
  have hloss : Real.exp (-((L^2:ℕ):ℝ)) ≤ tolerance A L := by
    rw [tolerance,Real.exp_le_exp,Nat.cast_pow,pow_two,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right h₁.2.2 (by positivity)
  unfold raw at hf
  rw [chain_width,chain_width,max_le_iff,max_le_iff] at hf
  have fw := (pair_fits hm hj).trans hf.2.1
  refine ⟨hj,hr,fun y => ?_⟩
  unfold turn
  rw [PermutationNetwork.runAt_eq T h hu,PermutationNetwork.runAt_eq T h hd]
  exact cycle_maps D i hm hj hr (Real.exp_pos _) y pu pd (mid y) fw hloss

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Table
section

/-! The widths are computed from binary printers before the shared stop wire is placed. All rounds, including the last one, address the same stop wire. -/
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

def localWord (T : Machine) (z : ℕ) :=
  let q := z.unpair.1
  raw T (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.1
    (Nat.clog 2 q.unpair.1.unpair.2) z.unpair.2

def rack (T Z : Machine) (q : ℕ) :=
  max (sampler q).1 (max (PermutationCalls.Line.room ticks (localWord T) q) (Z q).1)

def row (T Z : Machine) (z : ℕ) :=
  let q := z.unpair.1
  turn (rack T Z q) T (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.1
    (Nat.clog 2 q.unpair.1.unpair.2) z.unpair.2

def rounds (T Z : Machine) := build ticks (row T Z)

theorem local_job (T : Machine) (L M r w A j i : ℕ) :
    localWord T (Nat.pair (job L M r w A j) i) = raw T L M r w A i := by
  simp only [localWord,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem row_job (T Z : Machine) (L M r w A j i : ℕ) :
    row T Z (Nat.pair (job L M r w A j) i) =
      turn (rack T Z (job L M r w A j)) T L M r w A i := by
  simp only [row,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem local_print (ht : Printed T) : Printed (localWord T) := by
  have top := TMPair.unpair.comp TMPair.unpair.fst
  have u := TMPair.unpair.comp top.fst
  have b := TMPair.unpair.comp top.snd
  have c := TMPair.unpair.comp b.snd
  have y := TMPair.unpair.comp c.snd
  have l := RowHalvingPrint.small_clog.comp u.fst
  have a := RowHalvingPrint.small_clog.comp u.snd
  have h := PermutationNetwork.runAt_printed ht
  have hx := nprod (fast_const 2) TMPair.unpair.snd
  have h₁ := h.reindex (PermutationNetwork.job_fast l b.fst c.fst y.fst a hx)
  have h₂ := h.reindex (PermutationNetwork.job_fast l b.fst c.fst y.fst a
    (nplus hx (fast_const 1)))
  have hb := check_print b.fst (PermutationCalls.axis_fast l b.fst c.fst a TMPair.unpair.snd)
  exact chain_printed h₁ (chain_printed hb h₂)

theorem rack_fast (ht : Printed T) (hz : Printed Z) : Fast (rack T Z) :=
  max_fast sampler_printed.1 (max_fast
    (PermutationCalls.Line.room_fast ticks_small (local_print ht)) hz.1)

theorem rack_fit (T Z : Machine) (j : ℕ) (hi : i < explicitJ L M r A) :
    (raw T L M r w A i).1 ≤ rack T Z (job L M r w A j) := by
  let q := job L M r w A j
  have hh : i < ticks q := hi.trans_eq (ticks_job L M r w A j).symm
  have ha := PermutationCalls.Line.fits ticks (localWord T) q i
  rw [PermutationCalls.Line.at_index hh,local_job] at ha
  exact ha.trans ((le_max_left _ (Z q).1).trans (le_max_right _ _))

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Size
section

/-! Two directions of the entire loop are printed at the same binary input. Every round has at least the eight gates of its flag update. -/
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

theorem row_print (ht : Printed T) (hz : Printed Z) : Printed (row T Z) := by
  have top := TMPair.unpair.comp TMPair.unpair.fst
  have u := TMPair.unpair.comp top.fst
  have b := TMPair.unpair.comp top.snd
  have c := TMPair.unpair.comp b.snd
  have y := TMPair.unpair.comp c.snd
  have l := RowHalvingPrint.small_clog.comp u.fst
  have a := RowHalvingPrint.small_clog.comp u.snd
  have h := PermutationNetwork.runAt_printed ht
  have hx := nprod (fast_const 2) TMPair.unpair.snd
  have h₁ := h.reindex (PermutationNetwork.job_fast l b.fst c.fst y.fst a hx)
  have h₂ := h.reindex (PermutationNetwork.job_fast l b.fst c.fst y.fst a
    (nplus hx (fast_const 1)))
  have hj := PermutationCalls.axis_fast l b.fst c.fst a TMPair.unpair.snd
  have hb := check_print b.fst hj
  have hr := (rack_fast ht hz).comp TMPair.unpair.fst
  have hs := write_print hr (nplus TMPair.unpair.snd (fast_const 1))
    (RowHalvingPrint.pairBits_fast b.fst hj)
  exact chain_printed (wrap_print hr h₁) (chain_printed (wrap_print hr hb)
    (chain_printed hs (wrap_print hr h₂)))

theorem cycle_length (D M j i : ℕ) (a b : Cell) :
    8 ≤ (cycle D M j i a b).2.length := by
  rw [cycle,chain_length,chain_length,chain_length,write_fee]
  omega

theorem rounds_print (ht : Printed T) (hz : Printed Z) : Printed (rounds T Z) :=
  PermutationCalls.Line.printed ticks_small (row_print ht hz)
    (fun z => (show 1≤8 by decide).trans (cycle_length _ _ _ _ _ _))

def loss (L M r A : ℕ) : ℝ := (explicitJ L M r A:ℝ)*(5*tolerance A L)

theorem rounds_action (hT : Ordered V T t K e) (hn : K ≤ L^2) (h : Input L M r w)
    (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r w A)
    (Z : Machine) (j : ℕ) :
    let J := explicitJ L M r A
    let hr : r ≤ base L r := Nat.le_add_right _ _
    let hd : 2 ≤ base L r := (RowHalvingScale.data h).2.2.1.trans hr
    ∀ y : Domain M r w, Maps (rounds T Z (job L M r w A j))
      (state (hd.trans (RowHalving.base_le _ J)) (hr.trans (RowHalving.base_le _ J)) 1 y)
      (state hd hr 1 y) (loss L M r A) := by
  intro J hr hd y
  let q := job L M r w A j
  have eq : ticks q = J := ticks_job ..
  have hk : 0 < ticks q := eq.symm ▸ PermutationCalls.positive_depth h A
  have hy (i : ℕ) (hi : i < ticks q) :
      Maps (row T Z (Nat.pair q i)) (PermutationCalls.point h y J i)
        (PermutationCalls.point h y J (i+1)) (5*tolerance A L) := by
    have hi' : i < explicitJ L M r A := hi.trans_eq eq
    rw [show q = job L M r w A j from rfl,row_job]
    obtain ⟨hj,hj',u⟩ := turn_action hT hn h ha hX hb hs hi' (rack_fit (w:=w) T Z j hi')
    exact PermutationCalls.at_step h y hi' (d:=2*axis L M r A i) rfl
      (by omega) (by omega) (u y)
  have hh := PermutationCalls.Line.maps (U:=row T Z) (PermutationCalls.point h y J) hk hy
  rw [eq] at hh
  exact PermutationCalls.at_zero h y J hd hr hh

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Paid
section

/-! Charge every occurrence in the common register layout, including all copies in the reversed loop. -/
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

open Ledger (serial)
open PermutationCalls.Line (select at_index fits)

theorem line_paid {k : ℕ → ℕ} (h : ∀ i < k q,
    Paid lib (C (Nat.pair q i)).2 J K H) :
    Paid lib (build k C q).2 (k q * J) (k q * K) H := by
  let f := PermutationCalls.Line.row k C q
  have one (i : ℕ) (hi : i < k q) : Paid lib (f i) J K H := by
    have hh : Paid lib (C (select k q i)).2 J K H := by
      rw [at_index hi]
      exact h i hi
    exact hh.layout (widenLayout (fits k C q i))
  have pieces (l : List ℕ) (hl : ∀ i ∈ l, i < k q) :
      Paid lib (l.flatMap f) (l.length*J) (l.length*K) H := by
    induction l with
    | nil =>
      simp only [List.flatMap_nil,List.length_nil,Nat.zero_mul]
      exact Paid.gates lib [] H
    | cons i l ih =>
      have hs := (one i (hl i List.mem_cons_self)).append
        (ih fun j hj => hl _ (List.mem_cons_of_mem _ hj))
      rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul,
        Nat.add_comm _ J,Nat.add_comm _ K]
      exact hs
  have hh := pieces (List.range (k q)) (fun _ hi => List.mem_range.mp hi)
  rw [List.length_range] at hh
  exact hh

def cycleFee (D J s : ℕ) := 4*J+2*s+42*(D+1)+14

theorem cycle_paid {a b : Cell} (ha : a.1≤D) (hb : b.1≤D) (hc : (check M j).1≤D)
    (pa : Paid lib a.2 J K H) (pb : Paid lib b.2 J K H)
    (hs : (check M j).2.length ≤ n) (i : ℕ) :
    Paid lib (cycle D M j i a b).2 (cycleFee D J n) (4*K) H := by
  have pw := Paid.gates lib (write D (i+1) (pairBits M j)).2 H
  rw [write_fee] at pw
  have pc := (Paid.gates lib (check M j).2 H).relax hs
  have hh := serial (wrap_paid ha pa) (serial (wrap_paid hc pc) (serial
    (x:=write D (i+1) (pairBits M j)) pw (wrap_paid hb pb)))
  rw [show 2*K + (2*0 + (0+2*K)) = 4*K by omega] at hh
  exact hh.relax (by unfold cycleFee;omega)

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
