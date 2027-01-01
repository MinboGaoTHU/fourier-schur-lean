import FourierSchur.Recursion.BrakeCompute
import FourierSchur.Permutations.RegisterInitialization
import FourierSchur.Permutations.PreparationError
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.Interactions.WindowMarks

-- Recursive Compiler Brake Value
section

/-! The retained collision branch is included in the coherent error bound. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.StopLoop
open PermutationPreparation
open Model NandCompiler
open InitLayout (Input Index)
open InitLaunch (Domain)
open InitPacking (Out addr)
open Tableaux (Word)
open RowHalvingPrint (pairBits enc state)
open scoped Classical Matrix
variable {M d r v N : ℕ}

def tagColumn (hm : 2≤M) (hd : 2≤d) :=
  PermutationPreparation.column hd (launch hm hd).2 (launch_in hm hd) (launch_pair hm hd)

theorem tag_at (hm : 2≤M) (hd : 2≤d) (z : Index M) (x : Word z.1.val d) :
    tagColumn hm hd (InitPacking.addr ⟨z,x⟩) =
      run (launch hm hd).2 (ReachPad (launch_in hm hd) (ket (PermutationPreparation.entry hd z x))) := by
  by_cases hi : Function.Injective x
  · rw [cleared hm hd z x hi]
    rcases z with ⟨k,g⟩
    simp only [tagColumn,InitPacking.addr,InitFlag.label,if_pos hi,PermutationPreparation.column]
  · rcases z with ⟨k,g⟩
    simp only [tagColumn,InitPacking.addr,InitFlag.label,if_neg hi,PermutationPreparation.column,if_true]

theorem tag_input (hm : 2≤M) (hd : 2≤d) (a : Input M) :
    ∑ z, (InitCoherent.start M d *ᵥ a.val) z • tagColumn hm hd z =
      run (launch hm hd).2 (ReachPad (launch_in hm hd) (PermutationPreparation.sample hd a)) := by
  simp only [Matrix.mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  change _ = run (launch hm hd).2 (ReachPad (launch_in hm hd)
    (∑ z : Index M, a.val z • ∑ x : Word z.1.val d,
      InitFlag.amplitude z.1.val d • (ket (PermutationPreparation.entry hd z x) : Space (short M d))))
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [InitPacking.entry,Finset.sum_mul,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul,zero_mul,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,mul_comm (InitFlag.amplitude _ _),mul_smul,tag_at]

theorem tag_target (hm : 2≤M) (hd : 2≤d) (hr : r≤d) (a : Domain M r v) :
    ∑ z, (InitCoherent.target M d *ᵥ a.val.val) z • tagColumn hm hd z =
      ReachPad (launch_pair hm hd) (RowHalvingPrint.state hd hr 1 a) := by
  rw [InitPromise.coefficients a.property hr,RowHalvingPrint.state,SignPost.load_eq,map_sum,
    Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type]
  simp [InitPromise.clean,HalfOverlap.image,Coherent.block_action,InitFlag.clean,
    tagColumn,PermutationPreparation.column]

theorem tag_error (hm : 2≤M) (hd : M≤d) (hr : r≤d) (a : Domain M r v) :
    ‖run (launch hm (hm.trans hd)).2
          (ReachPad (launch_in hm (hm.trans hd)) (PermutationPreparation.sample (hm.trans hd) a.val)) -
        ReachPad (launch_pair hm (hm.trans hd)) (RowHalvingPrint.state (hm.trans hd) hr 1 a)‖ ≤
      4*(M:ℝ)/Real.sqrt d := by
  let u := (InitCoherent.start M d - InitCoherent.target M d) *ᵥ a.val.val
  have hu : ‖WithLp.toLp 2 u‖ ≤ 2*(M:ℝ)/Real.sqrt d := by
    have he := InitPacking.error (by omega) hd a.val
    rw [InitPacking.difference,Coherent.load_norm] at he
    exact he
  rw [← tag_input hm (hm.trans hd) a.val,← tag_target hm (hm.trans hd) hr a,
    ← Finset.sum_sub_distrib]
  have hc := PermutationPreparation.column_norm (hm.trans hd) (launch hm (hm.trans hd)).2
    (launch_in hm (hm.trans hd)) (launch_pair hm (hm.trans hd)) u
  have he : ‖∑ z, u z • tagColumn hm (hm.trans hd) z‖ ≤ 4*(M:ℝ)/Real.sqrt d :=
    hc.trans ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans_eq (by ring))
  simpa only [u,Matrix.sub_mulVec,Pi.sub_apply,sub_smul] using he

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Rest
section

/-! The first physical sampleCell of Algorithm 5.3, driven by the same job key
as all subsequent rounds. All gates, including their dagger, have the TM
printer of Definition 2.1. The output error includes every collision. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.StopLoop
open PermutationPreparation
open Model SmallUniform SmallEraseTM EffectiveLibraryBits
open InteractionLayerNext (Printed chain chain_printed)
open RowHalvingPrint (explicitJ state small_clog)
open RowHalvingScale (base)
open PermutationNetwork (job)
open RowRecursionPrice (tolerance)
open RecursiveCompiler (Maps)
open InitLaunch (Domain)
open InitSchedule (size precision fits)
variable {M d L r v A : ℕ} {f g : ℕ → ℕ}

def seed (hm : 2≤M) (hd : 2≤d) : Σ n, Circuit n :=
  chain ⟨PermutationPreparation.room M d d, prepare hm hd d⟩ (launch hm hd)

theorem seed_printed (hf : Fast f) (hg : Fast g)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Printed (fun j => seed (hn j) (hd j)) := by
  have hp := prepare_print hf hg hg hn hd
  exact chain_printed (U:=fun j => ⟨PermutationPreparation.room (f j) (g j) (g j),prepare (hn j) (hd j) (g j)⟩)
    ⟨room_fast hf hg hg,hp,TMAdjoint.uniform_dagger hp⟩ (launch_print hf hg hn hd)

theorem seed_run (hm : 2≤M) (hd : M≤d) (hr : r≤d) (x : Domain M r v) :
    Maps (seed hm (hm.trans hd)) (InitWires.src x.val)
      (state (hm.trans hd) hr 1 x) (5*(M:ℝ)/Real.sqrt d) := by
  have ha : Maps ⟨PermutationPreparation.room M d d,prepare hm (hm.trans hd) d⟩
      (InitWires.src x.val) (sample (hm.trans hd) x.val) ((M:ℝ)*(1/(d:ℝ))) :=
    ⟨room_in M d d,room_out M d d,prepare_run hm _ (by omega) x.val⟩
  have hb : Maps (launch hm (hm.trans hd))
      (sample (hm.trans hd) x.val) (state (hm.trans hd) hr 1 x) (4*(M:ℝ)/Real.sqrt d) :=
    ⟨launch_in hm _,launch_pair hm _,tag_error hm hd hr x⟩
  apply (ha.seq hb).weaken
  have hn : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1≤d)
  have hh : Real.sqrt d ≤ (d:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have ht : (M:ℝ)/d ≤ M/Real.sqrt d :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith)) hh
  rw [← mul_div_assoc,mul_one]
  exact (add_le_add ht le_rfl).trans_eq (by ring)

def sampleCell (M d : ℕ) := seed (le_max_left 2 M) (le_max_left 2 d)

theorem sampleCell_eq (hm : 2≤M) (hd : 2≤d) : sampleCell M d = seed hm hd := by
  unfold sampleCell
  simp only [max_eq_right hm,max_eq_right hd]

def sampler (z : ℕ) := sampleCell (capacity z) (dimension z)

theorem sampler_printed : Printed sampler := by
  have hm : Fast capacity := (TMPair.unpair.comp TMPair.unpair.snd).fst
  exact seed_printed (max_fast (fast_const 2) hm) (max_fast (fast_const 2) PermutationPreparation.dimension_fast)
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)

theorem sampler_job (L M r v A i : ℕ) :
    sampler (job L M r v A i) = sampleCell M (alphabet L M r A) := by
  simp only [sampler,capacity,dimension,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem sampled (hm : 2≤M) (hr : 0<r) (hs : r≤M) (i : ℕ) (hl : 2≤L)
    (A : ℕ) (x : Domain M r v) :
    Maps (sampler (job L M r v A i)) (InitWires.src x.val)
      (state (hm.trans (big L M A hr)) (hs.trans (big L M A hr)) 1 x) (tolerance A L) := by
  have hd := big L M A hr
  rw [sampler_job,sampleCell_eq hm (hm.trans hd)]
  exact (seed_run hm hd (hs.trans hd) x).weaken
    (accuracy hl (RowHalvingPrint.schedule L M r A hr).2.1)

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Step
section

/-! Resource bound on the same sampleCell printed and run in the seed. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RecursiveCompiler.StopLoop
open PermutationPreparation
open Model InteractionLayerNext PermutationNetwork
open RowHalvingPrint (initialWidth)
variable {M d L r v A b : ℕ}

theorem seed_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    (seed hm hd).2.length + 6*(seed hm hd).1 ≤ 10^10*volume M b := by
  have ha := prepare_budget hm hd hb
  have hc := launch_budget hm hd hb
  rw [seed,chain_length,chain_width]
  change (prepare hm hd d).length + (launch hm hd).2.length +
    6*max (PermutationPreparation.room M d d) (launch hm hd).1 ≤ _
  omega

theorem sampler_budget (hm : 2≤M) (hr : 0<r) (L v A i : ℕ) :
    let u := sampler (job L M r v A i)
    u.2.length + 6*u.1 ≤ 10^10*M*(initialWidth L M r A+1)^3 := by
  dsimp only
  rw [sampler_job,sampleCell_eq hm (hm.trans (big L M A hr)),Nat.mul_assoc]
  exact seed_budget hm _ (RowHalvingPrint.schedule L M r A hr).2.2.2.2

end FourierSchur.RecursiveCompiler.StopLoop

end
end
