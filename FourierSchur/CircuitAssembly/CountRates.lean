import FourierSchur.Uniformity.CosetBack
import FourierSchur.ExteriorPowers.ExteriorDualWoven
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.Uniformity.StageIOBounds

-- Main Count Rates
section

/-! # Precision budget using the uniform preparation at zero count -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open OccupationPreparation (step positive_step)
open CountBudget (budget step_le)
open GridGaussian (tolerance tolerance_pos)

theorem phase (hκ : 2 ≤ κ) (b : ℕ) :
    phaseErr κ (2^b) ≤ 50000*((κ:ℝ)+1)*((2:ℝ)^b)^2*tolerance κ := by
  have ht := tolerance_pos κ
  have hκ' : 1 ≤ ((κ:ℝ)+1) := by simp
  have hh : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hv : LinearOccupationOracle.accuracy κ 0 ≤
      20000*((κ:ℝ)+1)*((2:ℝ)^b)^2*tolerance κ := by
    refine (CountBudget.preparation κ 0).trans ?_
    gcongr <;> norm_num
  have hl : CountQuant.bound κ (2^b) ≤ 8000*((κ:ℝ)+1)*((2:ℝ)^b)^2*tolerance κ := by
    unfold CountQuant.bound
    push_cast
    rw [div_eq_mul_inv,tolerance]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg ((2:ℝ)^b-1), mul_le_mul_of_nonneg_right hκ' (sq_nonneg ((2:ℝ)^b))]
  unfold phaseErr
  linarith [show 0 ≤ ((κ:ℝ)+1)*((2:ℝ)^b)^2*tolerance κ by positivity]

theorem erase_rate (hκ : 2 ≤ κ) (m : ℕ) :
    totalErr m κ ≤ CountBudget.budget κ (2^(bits m)) / 2 := by
  let r := (2:ℝ)^(bits m)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hb : (bits m:ℝ) ≤ r := by
    unfold r
    exact_mod_cast (Nat.lt_two_pow_self (n:=bits m)).le
  have ht := tolerance_pos κ
  have hm : (m:ℝ) ≤ r := CountRates.labels_le m
  have hv : 0 ≤ phaseErr κ (2^(bits m)) := by
    have := LinearOccupationOracle.accuracy_nonneg κ 0
    unfold phaseErr CountQuant.bound
    positivity
  unfold totalErr CountParallel.factor eraseErr
  calc
    _ ≤ 2*r*(r*2*(r*(50000*((κ:ℝ)+1)*r^2*tolerance κ))) := by
      gcongr
      exact phase hκ _
    _ = 200000*((κ:ℝ)+1)*r^5*tolerance κ := by ring
    _ ≤ 500000*((κ:ℝ)+1)*r^6*tolerance κ := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) κ])
        (pow_le_pow_right₀ hr (by decide)) (by positivity) (by positivity)
    _ = CountBudget.budget κ r / 2 := by unfold CountBudget.budget; ring

end FourierSchur.MainCount

end
end

-- Main Count Tick
section

/-! # A nonempty identity suffix for batch printing -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open Toffoli
def tick (hn : 0<n) (c : Circuit n) :=
  c ++ [bitNot ⟨0,hn⟩] ++ [bitNot ⟨0,hn⟩]

theorem tick_length (hn : 0<n) (c : Circuit n) : (tick hn c).length = c.length+2 := by
  simp [tick]

theorem tick_run (hn : 0<n) (c : Circuit n) (v : Space n) : run (tick hn c) v = run c v := by
  have hi (i : Fin n) (x : Bits n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases h : j = i
    · subst j; simp [flip_same]
    · rw [flip_other h,flip_other h]
  rw [tick,run_append,run_append]
  conv_rhs => rw [BinaryQFT.expansion (run c v)]
  conv_lhs => rw [BinaryQFT.expansion (run c v)]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul,map_smul]
  change _ • run _ (run _ (ket x)) = _ • ket x
  rw [not_run,not_run,hi]

theorem tick_print {C : ∀ z, Circuit (f z)} (hf : Fast f)
    (hn : ∀ z, 0<f z) (hc : Uniform parameters f C) :
    Uniform parameters f (fun z => tick (hn z) (C z)) := by
  have hi := uniform_not (i:=fun z => ⟨0,hn z⟩) hf (fast_const 0)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hc hi) hi

theorem planeWidth_fast (hf : Fast f) : Fast (fun q => planeWidth (f q)) :=
  nplus (nprod (fast_const 2) hf) (nprod (fast_const 2) hf)

end FourierSchur.MainCount

end
end

-- Main Count Low
section

/-! # Indexed precision and low-bit placement for each sorted mode -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open LinearOccupationParallel (low)
open BinaryQFT (localLayout layout_active auxCount)

def cutLayout (a : ℕ) (hb : b ≤ q) : Model.Layout (a+q) (a+b) (auxCount (low hb)) :=
  promote (flat a q) (localLayout (low hb))

theorem cut_active (a : ℕ) (hb : b ≤ q) (j : Fin (a+b)) :
    (cutLayout a hb (.inl j)).val = j.val := by
  obtain ⟨i,rfl⟩ := (flat a b).surjective j
  unfold cutLayout promote flat
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
  cases i with
  | inl i => rfl
  | inr i =>
    change (flat a q (.inr (localLayout (low hb) (.inl i)))).val = _
    rw [layout_active]
    rfl

theorem cut_print {C : ∀ z, Circuit (f z+g z)}
    (hf : Fast f) (hh : Fast h) (hb : ∀ z, g z ≤ h z)
    (hC : Uniform parameters (fun z => f z+g z) C) :
    Uniform parameters (fun z => f z+h z)
      (fun z => place (cutLayout (f z) (hb z)) (C z)) := by
  have hx := (nplus hf hh).apply (u:=Prod.fst) (binary_k C)
  have hy := TMPlaceCore.fast_unsigned.apply (u:=fun z : ℕ × ℕ => f z.1+h z.1) hx
  exact uniform_place (u:=fun z => f z+h z) (a:=fun z => auxCount (low (hb z)))
    hC (fun z => cutLayout (f z) (hb z)) (fun z => f z+h z) (fun _ j => j)
    (fast_id (α:=ℕ × ℕ)).snd (fun z => cut_active _ _) hy hx

theorem bits_compute (hf : Fast f) : Small (fun q => bits (f q)) := by
  have hu := bits_small.comp (nat_sub.comp ((nprod (fast_const 2) hf).pair (fast_const 1)))
  have hh (n : ℕ) : bits n = SmallCycleControl.bits (2*n-1) := by
    change Nat.clog 2 (2*n) = Nat.clog 2 (2*n-1+1)
    by_cases h : 0 < n
    · rw [Nat.sub_add_cancel (by omega)]
    · have : n = 0 := by omega
      subst n
      decide
  simp only [hh]
  exact hu

theorem local_compute {i : ∀ q, Fin (f q)}
    (hf : Fast f) (hi : Fast (fun q => (i q).val)) : Small (fun q => localBits (i q)) := by
  have hh {m : ℕ} (j : Fin m) : LinearOccupationSort.group j =
      SmallCycleControl.bits (m-j.val)-1 := by
    let r := m-j.val
    have hr : r ≠ 0 := by unfold r; omega
    have hu : Nat.log 2 r < Nat.clog 2 (r+1) :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mpr (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hr))
    have hv : Nat.clog 2 (r+1) ≤ Nat.log 2 r+1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) r)
    change Nat.log 2 r = Nat.clog 2 (r+1)-1
    omega
  simp only [localBits,hh]
  exact (bits_compute hf).sub ((bits_small.comp (nat_sub.comp (hf.pair hi))).sub (Small.const 1))

end FourierSchur.MainCount

end
end

-- Main Count Single
section

/-! # Adaptation of the single-mode programs to the common bank -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Driver
open LinearOccupationParallel (low cut branch_error)
open LinearOccupationOracle (accuracy number_code)
open OccupationPreparation (positive_step)
open LinearOccupationSort (local_le)

variable (D : Driver)

def gate (hκ : 2≤κ) (i : Fin m) : Circuit (planeWidth κ + D.aux κ + bits m) :=
  tick (by unfold planeWidth; omega)
    (place (cutLayout _ (local_le i)) (D.prepare κ (localBits i)))

def release (hκ : 2≤κ) (m : ℕ) : Circuit (planeWidth κ + D.spare κ + bits m) :=
  tick (by unfold planeWidth; omega) (D.erase κ (bits m))

theorem gate_run (hκ : 2≤κ) (fit : Fits κ (2^bits m)) (i : Fin m)
    (u : BitVec (bits m)) (hu : u.toNat < 2^localBits i) :
    ‖run (D.gate hκ i) (branch (code u) (ket (zeroBits (planeWidth κ+D.aux κ)))) -
       branch (code u) (clean (planeWidth κ) (D.aux κ) (signedFamily κ (bits m) (code u)))‖ ≤
        accuracy κ (localBits i) := by
  let b := localBits i
  have hb : b ≤ bits m := local_le i
  have hs := positive_step κ
  have hf : Fits κ (2^b) := by
    unfold Fits at *
    push_cast at *
    refine le_trans ?_ fit
    gcongr
    norm_num
  let L := BinaryQFT.localLayout (low hb)

  have e : signedFamily κ (bits m) (code u) = signedFamily κ b (code (u.setWidth b)) := by
    unfold signedFamily
    rw [number_code,number_code,BitVec.toNat_setWidth,Nat.mod_eq_of_lt hu]
  have hj : code u = pack L ((splitBits L (code u)).1) (code (u.setWidth b)) := by
    rw [← cut hb]
    exact ((splitBits L).symm_apply_apply _).symm
  rw [gate,tick_run,cutLayout,e,hj,branch_error]
  exact D.prep_run hκ hf _

theorem gate_print {i : ∀ q, Fin (f q)} (hf : Fast f) (hk : Small k)
    (hi : Fast (fun q => (i q).val)) (hu : ∀ q, 2≤k q) (hv : ∀ q, bits (f q) ≤ k q+1) :
    Uniform parameters (fun q => planeWidth (k q)+D.aux (k q)+bits (f q))
      (fun q => D.gate (hu q) (i q)) := by
  have ha := nplus (planeWidth_fast hk.binary) (D.aux_fast hk)
  have hb := (bits_compute hf).binary
  exact tick_print (nplus ha hb) (fun z => by unfold planeWidth; have := hu z; omega)
    (cut_print ha hb (fun q => local_le (i q)) (D.prep_print hk (local_compute hf hi)
      hu (fun z => (local_le _).trans (hv z))))

end Driver

end FourierSchur.MainCount

end
end

-- Main Count Dump
section

/-! # Coherent count erasure on every promised array -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Driver
open Finset CountParallel
open OccupationPreparation (step)

variable (D : Driver)

def dump (hm : 0<m) (hκ : 2≤κ) :=
  Batch.device hm (bank m (planeWidth κ) (D.spare κ) (bits m)) (fun _ => D.release hκ m)

theorem dump_run (hm : 0<m) (hκ : 2≤κ) (fit : Fits κ (2^bits m))
    (h₀ : 40*OccupationPreparation.step κ^2*(2:ℝ)^(bits m) ≤ 1/2)
    (hsmall : totalErr m κ ≤ 1) (S : Finset (Labels m)) (α : Labels m → ℂ) :
    ‖run (D.dump hm hκ) (∑ x ∈ S, α x • branch (label x)
        (clean (m*planeWidth κ) (m*D.spare κ) (output κ x))) -
          ∑ x ∈ S, α x • branch (zeroBits (m*bits m))
            (clean (m*planeWidth κ) (m*D.spare κ) (output κ x))‖ ≤
        totalErr m κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  let b := bits m
  let n := planeWidth κ
  let t := D.spare κ
  let ψ := signedFamily κ b
  let δ := eraseErr κ b
  let c := D.release hκ m
  let K := array m n
  let A := array m t
  let L := GridTensor.merge K A
  let R := array m b
  let W := GridTensor.merge L R
  let v := fun i => clean n t (ψ i)
  let f := fun (x : Labels m) i => (code (x i) : Bits b)

  have hv (i) : 1/2 ≤ ‖v i‖ := by
    unfold v
    rw [LinearIsometry.norm_map]
    exact CountArray.lower hκ h₀ i
  have h (i : Bits b) : ‖run c (low v i) - erased v i‖ ≤ δ := by
    unfold c release
    rw [tick_run]
    exact D.erase_run hκ fit i
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h (zeroBits b))
  have hh := Batch.synthesis (n:=n+t) (b:=b) hm W v c S f hv hδ h
    (by rw [Fintype.card_fin]; exact hsmall) α m le_rfl
  let out := fun x : Labels m => clean (m*n) (m*t) (output κ x)
  have h₁ (x : Labels m) : state W (oneSlot v f ∅ x) = branch (label x) (out x) := by
    have hi := GridTensor.state_branch L R (label x) (fun i => v (f x i))
    rw [show read R (label x) = f x from array_read _] at hi
    have hs : oneSlot v f ∅ x = (fun i => branch (f x i) (v (f x i))) := by
      funext i
      simp [oneSlot,low]
    rw [hs]
    exact hi.trans <| congrArg (branch (label x)) (GridTensor.state_clean K A
      (fun i => ψ (code (x i))))
  have h₂ (x : Labels m) :
      state W (oneSlot v f univ x) = branch (zeroBits (m*b)) (out x) := by
    have hi := GridTensor.state_branch L R (zeroBits (m*b)) (fun i => v (f x i))
    have hr : read R (zeroBits (m*b)) = fun _ => zeroBits b := rfl
    rw [hr] at hi
    have hs : oneSlot v f univ x = (fun i => branch (zeroBits b) (v (f x i))) := by
      funext i
      simp [oneSlot,erased]
    rw [hs]
    exact hi.trans <| congrArg (branch (zeroBits (m*b))) (GridTensor.state_clean K A
      (fun i => ψ (code (x i))))
  have hu (x : Labels m) : ‖out x‖ ≤ 1 := by
    unfold out output
    rw [LinearIsometry.norm_map,state_norm]
    refine prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ?_
    exact LinearOccupationRetained.contractive _ _ hκ _

  simp only [Batch.full,partialState,h₁,h₂,card_univ,Fintype.card_fin] at hh
  have hp : 0 ≤ 2*(m:ℝ)*factor b δ := by unfold factor; positivity
  exact hh.trans (mul_le_mul_of_nonneg_left (CountArray.branch_bound S label label_inj out hu α) hp)

end Driver

end FourierSchur.MainCount

end
end

-- Main Count Draw
section

/-! # Parallel preparation with rank-dependent precision -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Driver

variable (D : Driver)

def draw (hm : 0<m) (hκ : 2≤κ) :=
  Batch.device hm (bank m (planeWidth κ) (D.aux κ) (bits m)) (D.gate hκ)

theorem draw_run (hm : 0<m) (hκ : 2≤κ) (fit : Fits κ (2^bits m))
    (x : Labels m) (hx : valid x) :
    ‖run (D.draw hm hκ) (branch (label (sorted x)) (ket (zeroBits (m*planeWidth κ+m*D.aux κ)))) -
      branch (label (sorted x)) (clean (m*planeWidth κ) (m*D.aux κ) (output κ (sorted x)))‖ ≤
      LinearOccupationParallel.error m κ := by
  let n := planeWidth κ
  let t := D.aux κ
  let L := GridTensor.merge (array m n) (array m t)
  let R := array m (bits m)
  let y := sorted x
  let a := fun i => branch (code (y i)) (ket (zeroBits (n+t)))
  let b := fun i => branch (code (y i)) (clean n t (target κ y i))
  have ha (i : Fin m) : ‖a i‖ ≤ 1 := by
    unfold a
    rw [GridTensor.branch_norm]
    exact (ket_norm _).le
  have hb (i : Fin m) : ‖b i‖ ≤ 1 := by
    unfold b
    rw [GridTensor.branch_norm,LinearIsometry.norm_map]
    exact LinearOccupationRetained.contractive _ _ hκ _

  have he := Batch.parallel hm (GridTensor.merge L R) (D.gate hκ) a b
    (fun i => LinearOccupationOracle.accuracy κ (localBits i)) ha hb
    (fun i => D.gate_run hκ fit i _ (LinearOccupationParallel.sorted_bound x hx i))
  have h₁ := GridTensor.state_branch L R (label y) (fun _ => ExactThree.ket (zeroBits (n+t)))
  have h₂ := GridTensor.state_branch L R (label y) (fun i => clean n t (target κ y i))
  have hy : read R (label y) = fun i => code (y i) := array_read _
  rw [hy,GridTensor.state_zero] at h₁
  rw [hy,show state L (fun i => clean n t (target κ y i)) = _ from
    GridTensor.state_clean (array m n) (array m t) (target κ y)] at h₂
  change state (GridTensor.merge L R) a = _ at h₁
  change state (GridTensor.merge L R) b = _ at h₂
  rw [h₁,h₂] at he
  exact he

end Driver

end FourierSchur.MainCount

end
end

-- Main Grover Signal
section

/-! # Explicit circuit for the controlled signal -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place place_length)
open GridFlagAux (copyOp addr scratch evaluator flag record ket_conjugate copy_input compute_entry flag_entry)
open GridFlag (data data_pack sandwich)

def signal (ha : 0<a) (P : Circuit (n+a+m+u)) (D : Circuit (m+q)) :
    Circuit (n+(a+scratch m u q)+a) :=
  let e := data n a (scratch m u q)
  let l := flat (n+(a+scratch m u q)) a
  let v := copy ha (addr n a (scratch m u q)) ++ place l (place (evaluator e) P)
  v ++ place l (place (flag e) D) ++ dagger v

theorem signal_length (ha : 0<a) (P : Circuit (n+a+m+u)) (D : Circuit (m+q)) :
    (signal ha P D).length = 2*(a+P.length) + D.length := by
  simp only [signal,List.length_append,dagger_cost,place_length,copy_length]
  omega

theorem signal_run (ha : 0<a) (g : Bits (n+a) → Bits m) (P : Circuit (n+a+m+u))
    (hp : ∀ x, run P (ket (join (join x (zeros m)) (zeros u))) =
      ket (join (join x (g x)) (zeros u))) (D : Circuit (m+q)) :
    let t := a + scratch m u q
    ∃ (U : Bits a → UnitaryOn (n+t)),
      run (signal ha P D) = multiplex (flat (n+t) a) U ∧
      ∀ (x : Bits n) (i : Bits a),
        split (flat n t) (U i (ket (join x (zeros t)))) (zeros t) =
          (run D (ket (join (g (join x i)) (zeros q))) (join (g (join x i)) (zeros q))) • ket x := by
  intro t
  let r := scratch m u q
  let e := data n a r
  let E := place (evaluator (m:=m) (u:=u) (q:=q) e) P
  let F := place (flag (m:=m) (u:=u) (q:=q) e) D
  let l := flat (n+t) a
  let c := copy ha (addr n a r)
  have h := copy_run ha (addr n a r)
  let W := fun i => (copyOp (addr n a r) i).trans (run E)
  refine ⟨fun i => (W i).trans ((run F).trans (W i).symm),
    sandwich c _ h E F,?_⟩
  · intro x i
    have hw (x : Bits n) : W i (ket (join x (zeros t))) =
        ket (record (u:=u) (q:=q) e (join x i) (g (join x i))) := by
      change run E (copyOp (addr n a r) i (ket (join x (zeros (a+r))))) = _
      rw [copy_input, ← data_pack]
      exact compute_entry e P (join x i) _ (hp _)
    apply PiLp.ext
    intro y
    change (W i).symm (run F (W i (ket (join x (zeros t))))) (join y (zeros t)) = _
    rw [ket_conjugate (W i) (run F) _ _ _ _ (hw x) (hw y)]
    unfold F
    rw [flag_entry]
    have hi : join y i = join x i ↔ y = x := by simp [join]
    by_cases hy : y = x
    · subst y; simp [ket]
    · simp [hi,hy,ket]

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Count Parallel
section

/-! # Uniform generation and linear resource bounds for both sweeps -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Driver
open LinearOccupationSort (local_le budget_pos)

variable (D : Driver)

theorem draw_print (hf : Fast f) (hk : Small k)
    (hm : ∀ z, 0<f z) (hu : ∀ z, 2≤k z) (hv : ∀ z, bits (f z) ≤ k z+1) :
    Uniform parameters (fun z => span (f z) (planeWidth (k z)) (D.aux (k z)) (bits (f z)))
      (fun z => D.draw (hm z) (hu z)) := by
  have ht := TMPair.unpair.fst
  have hf' := hf.comp ht
  have hi := min_fast.comp (TMPair.unpair.snd.pair (nat_sub.comp (hf'.pair (fast_const 1))))
  exact Batch.print (D:=fun z => D.gate (m:=f z) (hu z)) hf (planeWidth_fast hk.binary)
    (D.aux_fast hk) (bits_compute hf).binary hm
    (fun z i => by rw [gate,tick_length]; omega)
    (D.gate_print (i:=fun z : ℕ => Batch.site (hm z.unpair.1) z.unpair.2)
      hf' (hk.comp ht) hi (fun z => hu z.unpair.1) (fun z => hv z.unpair.1))

theorem dump_print (hf : Fast f) (hk : Small k)
    (hm : ∀ z, 0<f z) (hu : ∀ z, 2≤k z) (hv : ∀ z, bits (f z) ≤ k z+1) :
    Uniform parameters (fun z => span (f z) (planeWidth (k z)) (D.spare (k z)) (bits (f z)))
      (fun z => D.dump (hm z) (hu z)) := by
  have hb := bits_compute hf
  have hc := D.erase_print hk hb hu hv (fun z => Nat.clog_pos (by decide) (by have := hm z; omega))
  have ha := nplus (nplus (planeWidth_fast hk.binary) (D.spare_fast hk)) hb.binary
  have hd := tick_print ha (fun q => by unfold planeWidth; have := hu q; omega) hc
  exact Batch.print (D:=fun z _ => D.release (hu z) (f z)) hf (planeWidth_fast hk.binary)
    (D.spare_fast hk) hb.binary hm (fun z i => by rw [release,tick_length]; omega)
    (uniform_reindex hd TMPair.unpair.fst)

theorem dump_bound (hm : 0<m) (hu : 2≤κ) (hv : bits m ≤ κ+1) :
    (D.dump hm hu).length ≤ m*(D.fee κ+2) := by
  rw [dump,Batch.length]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,release,tick_length]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (D.bound _ _ hu hv).2.2.2 _)

theorem draw_bound (hm : 0<m) (hu : 2≤κ) (hv : bits m ≤ κ+1) :
    (D.draw hm hu).length ≤ m*((κ+2)*8*D.fee κ+2) := by
  rw [draw,Batch.length]
  calc
    _ ≤ ∑ i : Fin m, (2^localBits i*D.fee κ+2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [gate,tick_length,place_length]
      exact Nat.add_le_add_right (D.bound _ _ hu ((local_le i).trans hv)).2.2.1 _
    _ ≤ ((κ+2)*(8*m))*D.fee κ+m*2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _
        ((budget_pos hm).trans (Nat.mul_le_mul_right _ (by omega)))) _
    _ = _ := by ring

end Driver

end FourierSchur.MainCount

end
end

-- Main Grover Signal TM
section

/-! # Compilation of the two active-register layouts -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open GridFlagAux (scratch evaluator flag)
open GridFlag (data)

theorem evaluator_address (n a m u q : ℕ) (i : Fin (n+a+m+u)) :
    (evaluator (m:=m) (u:=u) (q:=q) (data n a _) (.inl i)).val = i.val := by
  unfold evaluator data
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [show j.castAdd u = left _ _ j from rfl,promote_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [show k.castAdd m = left _ _ k from rfl,promote_left]
      refine Fin.addCases (fun v => ?_) (fun v => ?_) k
      · rw [show v.castAdd a = left _ _ v from rfl,promote_left]; rfl
      · rw [show Fin.natAdd n v = right _ _ v from rfl,promote_right]; rfl
    · rw [show Fin.natAdd (n+a) k = right _ _ k from rfl,promote_right,promote_passive]
      change n+(a+k.val) = n+a+k.val
      omega
  · rw [show Fin.natAdd (n+a+m) j = right _ _ j from rfl,promote_right,promote_passive,promote_passive]
    change n+(a+(m+j.val)) = n+a+m+j.val
    omega

theorem flag_address (n a m u q : ℕ) (i : Fin (m+q)) :
    (flag (m:=m) (u:=u) (q:=q) (data n a _) (.inl i)).val =
      if i.val < m then n+a+i.val else n+a+i.val+u := by
  unfold flag data
  rw [nest_active]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [show j.castAdd q = left _ _ j from rfl,promote_left,if_pos (show (left m q j).val < m from j.isLt)]
    change n+(a+j.val) = n+a+j.val
    omega
  · rw [show Fin.natAdd m j = right _ _ j from rfl,promote_right,if_neg (show ¬(right m q j).val < m from Nat.not_lt.mpr (Nat.le_add_right _ _))]
    change n+(a+(m+(u+j.val))) = n+a+(m+j.val)+u
    omega

theorem signal_print (hn : Fast f) (ha : Fast g) (hm : Fast h) (hu : Fast l) (hq : Fast e)
    (hpos : ∀ i, 0<g i)
    {P : ∀ i, Circuit (f i+g i+h i+l i)} {D : ∀ i, Circuit (h i+e i)}
    (hp : Uniform parameters _ P) (hd : Uniform parameters _ D) :
    Uniform parameters (fun i => f i+(g i+scratch (h i) (l i) (e i))+g i)
      (fun i => signal (hpos i) (P i) (D i)) := by
  have hr := nplus hm (nplus hu hq)
  have hw := nplus hn (nplus ha hr)
  have hc := copy_addr_print hn ha hr hpos
  have hv := TMAdjoint.uniform_append hc (flat_print (place_print hp
    (fun i => evaluator (data (f i) (g i) (scratch (h i) (l i) (e i)))) hw
    (fun _ v => v) (fun _ hv => hv) (fun i => evaluator_address _ _ _ _ _)) hw ha)
  refine TMAdjoint.uniform_append (TMAdjoint.uniform_append hv (flat_print (place_print hd
    (fun i => flag (m:=h i) (u:=l i) (q:=e i) (data (f i) (g i) _)) hw
    (fun i v => if v<h i then f i+g i+v else f i+g i+v+l i) ?_
    (fun i => flag_address _ _ _ _ _)) hw ha)) (TMAdjoint.uniform_dagger hv)
  intro v j hv hj
  have hsum := nplus ((nplus hn ha).comp hv) hj
  exact A2TM.choose (p:=fun i => j i<h (v i))
    (nat_lt.comp (hj.pair (hm.comp hv))) hsum (nplus hsum (hu.comp hv))

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Reflection
section

/-! # Printed reflections with temporary work -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open SmallReflection (phase phase_apply weight)
open SmallReflectionTM (reflect reflect_length reflect_run uniform_reflect)
open SmallBatch (clear_iff tail)
open Control (split_pack)
open ExactThree (zeroBits)
open GridGroverCircuit (Marks)

theorem vacant_tail (x : Bits n) (y : Bits t) :
    vacancy n (n+t) (join x y) = true ↔ y = zeroBits t := by
  rw [vacancy,clear_iff]
  constructor
  · intro h
    funext j
    rw [← join_right x y j]
    exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
  · rintro rfl i
    refine Fin.addCases (fun j h => ?_) (fun j h => ?_) i
    · exact False.elim (j.isLt.not_ge (Finset.mem_filter.mp h).2)
    · exact join_right x (zeroBits t) j

theorem vacant_all (x : Bits N) : vacancy 0 N x = true ↔ x = zeroBits N := by
  rw [vacancy,clear_iff]
  exact ⟨fun h => funext (fun i => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _⟩)),
    fun h _ _ => by rw [h]; rfl⟩

theorem mark_signal (n t : ℕ) : Marks n t (phase (vacancy n (n+t)) true) := by
  intro ψ r
  apply PiLp.ext
  intro i
  rw [split_pack,phase_apply]
  change weight (vacancy n (n+t) (join i r)) true * ψ (join i r) = _
  simp only [weight,vacant_tail]
  split_ifs <;> simp only [PiLp.neg_apply,neg_one_mul,one_mul,split_pack] <;> rfl

theorem mark_input (ψ : Space N) :
    phase (vacancy 0 N) false ψ = Errors.rayReflection (ExactThree.ket (zeroBits N)) ψ := by
  apply PiLp.ext
  intro i
  rw [phase_apply, Errors.rayReflection, ExactThree.ket_inner,
    PiLp.sub_apply,PiLp.smul_apply,ExactThree.ket,PiLp.single_apply,weight]
  simp only [Bool.eq_false_iff, ne_eq, vacant_all]
  split_ifs <;> simp_all only [smul_eq_mul] <;> subst_vars <;> ring

theorem room (n N : ℕ) (h : N+6≤t) : N+(1+vacuumWork n N) ≤ N+t := by
  unfold vacuumWork trailing
  omega

def mirror (b : Bool) (hn : n<N) (ht : N+6≤t) : Circuit (N+t) :=
  widen (room n N ht) (reflect b (vacuumTest hn))

theorem mirror_length (b : Bool) (hn : n<N) (ht : N+6≤t) :
    1 ≤ (mirror b hn ht).length ∧ (mirror b hn ht).length ≤ 56*N+23 := by
  rw [mirror,widen_length,reflect_length]
  have := vacuum_fee hn
  omega

theorem mirror_run (b : Bool) (hn : n<N) (ht : N+6≤t) (v : Space N) :
    run (mirror b hn ht) (clean N t v) = clean N t (phase (vacancy n N) b v) := by
  have h := reflect_run b (vacuum_sets hn) v
  rw [← ReachPad_add] at h ⊢
  rw [← ReachPad_comp (Nat.le_add_right N (1+vacuumWork n N)) (room n N ht),
    mirror,widen_run,h,ReachPad_comp]

theorem mirror_print (b : Bool) (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ i, f i<g i) (ht : ∀ i, g i+6≤h i) :
    Uniform parameters (fun i => g i+h i) (fun i => mirror b (hn i) (ht i)) :=
  widen_uniform (uniform_reflect b hg (vacuumWork_fast hf hg) (vacuum_print hf hg hn))
    (nplus hg hh) (fun i => room (f i) (g i) (ht i))

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Gap
section

/-! # A workspace between the signal and the query register -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place pack promote nest place_length)
open GridFlagAux (branch_action)
open ShuffleLift (slot slot_run slot_ket)

def gap (n t a : ℕ) : Model.Layout (n+t+a) (n+a) t :=
  promote (nest (flat (n+t) a) (flat n t)) (turn (flat t a))

theorem gap_pack (x : Bits n) (r : Bits t) (i : Bits a) :
    pack (gap n t a) r (join x i) = join (join x r) i := by
  change pack (gap n t a) r (pack (flat n a) i x) = _
  rw [gap,Control.pack_promote,pack_turn,Control.pack_nest]
  rfl

theorem gap_address (n t a : ℕ) (i : Fin (n+a)) :
    (gap n t a (.inl i)).val = if i.val<n then i.val else i.val+t := by
  unfold gap
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [show j.castAdd a = left _ _ j from rfl,promote_left,
      if_pos (show (left n a j).val<n from j.isLt)]
    rfl
  · rw [show Fin.natAdd n j = right _ _ j from rfl,promote_right,
      if_neg (show ¬(right n a j).val<n from Nat.not_lt.mpr (Nat.le_add_right _ _))]
    change (nest (flat (n+t) a) (flat n t) (.inr (right t a j))).val = n+j.val+t
    simp [nest,right,flat]
    omega

theorem gap_print {A : ∀ i, Circuit (f i+g i)} (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hA : Uniform parameters _ A) :
    Uniform parameters (fun i => f i+h i+g i)
      (fun i => place (gap (f i) (h i) (g i)) (A i)) := by
  refine place_print hA _ (nplus (nplus hf hh) hg)
    (fun i k => if k<f i then k else k+h i) ?_ (fun i => gap_address _ _ _)
  intro v j hv hj
  exact A2TM.choose (p:=fun i => j i<f (v i))
    (nat_lt.comp (hj.pair (hf.comp hv))) hj (nplus hj (hh.comp hv))

theorem gap_slot (i : Bits a) (x : Space n) (t : ℕ) :
    branch i (clean n t x) = slot (gap n t a) (zeros t) (branch i x) := by
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,branch_ket,NandCompiler.clean_ket,slot_ket,gap_pack]

theorem flat_slot (i : Bits a) (x : Space n) : branch i x = slot (flat n a) i x := by
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,branch_ket,slot_ket]
  rfl

theorem branch_norm (i : Bits a) (x : Space n) : ‖branch i x‖ = ‖x‖ := by
  rw [flat_slot,LinearIsometry.norm_map]

theorem gap_run (A : Circuit (n+a)) (U : Bits a → UnitaryOn n)
    (hA : run A = multiplex (flat n a) U) (i : Bits a) (x : Space n) (t : ℕ) :
    run (place (gap n t a) A) (branch i (clean n t x)) = branch i (clean n t (U i x)) := by
  rw [gap_slot,slot_run,hA,branch_action,← gap_slot]

theorem gap_inverse (A : Circuit (n+a)) (U : Bits a → UnitaryOn n)
    (hA : run A = multiplex (flat n a) U) (i : Bits a) (x : Space n) (t : ℕ) :
    run (dagger (place (gap n t a) A)) (branch i (clean n t x)) =
      branch i (clean n t ((U i).symm x)) := by
  rw [run_dagger]
  apply (run (place (gap n t a) A)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,gap_run A U hA,LinearIsometryEquiv.apply_symm_apply]

theorem flat_run (A : Circuit n) (i : Bits a) (x : Space n) :
    run (place (flat n a) A) (branch i x) = branch i (run A x) := by
  rw [flat_slot,slot_run,← flat_slot]

theorem clean_clean (x : Space n) (t u : ℕ) :
    clean (n+t) u (clean n t x) = ReachPad (show n≤n+t+u by omega) x := by
  rw [← ReachPad_add,← ReachPad_add,ReachPad_comp]

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Cycle
section

/-! # Clean execution of each amplification round -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place place_length)
open GridGroverCircuit (program program_length dynamics)
open SmallReflection (phase)
open ExactThree (zeroBits)

def iter (A : Circuit (N+a)) (hn : n<N) (hr : N+6≤r) (p : ℕ) : Circuit (N+r+a) :=
  program (place (gap N r a) A) (mirror true hn hr) (mirror false (Nat.zero_lt_of_lt hn) hr) p

theorem iter_length (A : Circuit (N+a)) (hn : n<N) (hr : N+6≤r) (p : ℕ) :
    (iter A hn hr p).length ≤ (2*p+1)*A.length + p*(112*N+46) := by
  rw [iter,program_length,place_length]
  have h := (mirror_length true hn hr).2
  have h' := (mirror_length false (Nat.zero_lt_of_lt hn) hr).2
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem iter_run (A : Circuit (N+a)) (U : Bits a → UnitaryOn N)
    (hA : run A = multiplex (flat N a) U) (hn : n<N) (hr : N+6≤r)
    (i : Bits a) (x : Space N) (p : ℕ) :
    run (iter A hn hr p) (branch i (clean N r x)) =
      branch i (clean N r (dynamics (U i) (phase (vacancy n N) true)
        (phase (vacancy 0 N) false) p x)) := by
  unfold iter
  induction p with
  | zero => exact gap_run A U hA i x r
  | succ p ih =>
    rw [program,run_append,run_append,run_append,run_append,ih,flat_run,mirror_run,
      gap_inverse A U hA,flat_run,mirror_run,gap_run A U hA,dynamics]
    rfl

theorem iter_error (A : Circuit (n+t+a)) (U : Bits a → UnitaryOn (n+t))
    (hA : run A = multiplex (flat (n+t) a) U) (ht : 0<t) (hr : n+t+6≤r)
    (hp : 1≤p) (i : Bits a) (v z : Space n) (δ : ℝ)
    (hs : split (flat n t) (U i (ket (zeroBits (n+t)))) (zeroBits t) =
      (Real.sin (GridAmplification.angle p):ℂ) • v)
    (hd : ‖v - z‖ ≤ δ) :
    ‖run (iter A (Nat.lt_add_of_pos_right ht) hr p)
      (branch i (clean (n+t) r (ket (zeroBits (n+t))))) -
      branch i (clean (n+t) r (clean n t z))‖ ≤
        (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by
  rw [iter_run A U hA,← map_sub,branch_norm,← map_sub,LinearIsometry.norm_map]
  exact GridGrover.block_error ht hp (U i) _ _ (mark_signal n t) mark_input v z δ hs hd

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Cycle TM
section

/-! # Uniform generation of the repeated Grover stage -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place)
open GridGroverCircuit (program)

def body (A : Circuit (N+a)) (S D : Circuit N) :=
  place (flat N a) S ++ dagger A ++ place (flat N a) D ++ A

theorem program_eq (A : Circuit (N+a)) (S D : Circuit N) (p : ℕ) :
    program A S D p = A ++ rowRange (fun _ => body A S D) p := by
  induction p with
  | zero => simp [program,rowRange]
  | succ p ih =>
    simp only [program,ih,rowRange,List.range_succ,List.flatMap_append,
      List.flatMap_singleton,List.append_assoc,body]

theorem program_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    {A : ∀ i, Circuit (f i+g i)} {S D : ∀ i, Circuit (f i)}
    (hA : Uniform parameters _ A) (hS : Uniform parameters _ S)
    (hD : Uniform parameters _ D) (hs : ∀ i, 1≤(S i).length) :
    Uniform parameters (fun i => f i+g i) (fun i => program (A i) (S i) (D i) (h i)) := by
  have hB := TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (TMAdjoint.uniform_append
      (flat_print hS hf hg) (TMAdjoint.uniform_dagger hA)) (flat_print hD hf hg)) hA
  simp only [program_eq]
  refine TMAdjoint.uniform_append hA (uniform_range (fun i _ => body (A i) (S i) (D i))
    (nplus hf hg) hh ?_ (uniform_reindex hB TMPair.unpair.fst))
  intro i
  unfold rows
  generalize h i = p
  induction p with
  | zero => omega
  | succ p ih =>
    have := hs i
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      body,Control.place_length] at ih ⊢
    omega

theorem iter_print (hn : Fast f) (hN : Fast g) (ha : Fast h) (hr : Fast l) (hp : Fast e)
    {A : ∀ i, Circuit (g i+h i)} (hA : Uniform parameters _ A)
    (ht : ∀ i, f i<g i) (hu : ∀ i, g i+6≤l i) :
    Uniform parameters (fun i => g i+l i+h i) (fun i => iter (A i) (ht i) (hu i) (e i)) :=
  program_print (nplus hN hr) ha hp (gap_print hN ha hr hA)
    (mirror_print true hn hN hr ht hu)
    (mirror_print false (fast_const 0) hN hr (fun i => Nat.zero_lt_of_lt (ht i)) hu)
    (fun i => (mirror_length true (ht i) (hu i)).1)

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Matrix Dot
section

/-! # Binary-addressed dot products on fixed-width words -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

def pmDot (n z w : ℕ) (A B : DataBank) :=
  tile (hornerStep w) (fun j =>
    let base := hornerBase n w j
    concatAt (mulFee w) (mulRows base z w (A j) (B j))
      (sumRows (base+mulFee w) (hornerPrev n z w j) (mulWord base w)))

theorem pmDot_safe (hz : z<n) (ha : Available n r w A) (hb : Available n r w B) :
    Live n (hornerFee w r) (pmDot n z w A B) := by
  apply tile_safe
  intro j hj
  have hh : n ≤ hornerBase n w j := Nat.le_add_right _ _
  exact concat_safe (mul_safe (hz.trans_le hh) ((ha _ hj).weaken hh) ((hb _ hj).weaken hh))
    (sum_safe ((horner_before hz w j).weaken (Nat.le_add_right ..)) (mul_before _ _))

theorem pmDot_run {a b : Fin r → BitVec w}
    (hz : FixedPair v z)
    (ha : ∀ i : Fin r, Stores v (A i.val) (a i)) (hb : ∀ i : Fin r, Stores v (B i.val) (b i))
    (hr : Runs n (hornerFee w r) (pmDot n z w A B) v) :
    Stores v (hornerPrev n z w r) (∑ i, a i*b i) := by
  suffices hs : ∀ j (hj : j≤r), Stores v (hornerPrev n z w j)
      (∑ i : Fin j, a (Fin.castLE hj i)*b (Fin.castLE hj i)) by
    simpa using hs r le_rfl
  intro j hj
  induction j with
  | zero =>
    simp only [hornerPrev,if_pos rfl,Finset.univ_eq_empty,Finset.sum_empty]
    exact zero_stores hz _
  | succ i ih =>
    obtain ⟨hf,hg⟩ := concat_run (tile_run hr i hj)
    rw [hornerPrev_next,Fin.sum_univ_castSucc]
    exact sum_run (ih (by omega)) (mul_run hz (ha ⟨i,hj⟩) (hb ⟨i,hj⟩) hf) hg

theorem pmDot_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (ha : BinaryBank H) (hb : BinaryBank G) :
    TableRows (fun q => pmDot (l q) (f q) (e q) (H q) (G q)) := by
  intro i hi
  apply tile_fast (hornerStep_fast he) hi
  intro j k hj hk
  have hp := hornerBase_fast hl he hj
  exact concat_fast (mulFee_fast he)
    (mulRows_fast hp hf he (ha hj) (hb hj))
    (sumRows_fast (nplus hp (mulFee_fast he)) (hornerPrev_fast hl hf he hj) (mulWord_fast hp he)) hk

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Grid
section

/-! # Row-major matrix banks and two nested loops over variable dimensions -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

abbrev PMat := ℕ → DataBank
def PMReady (n r w : ℕ) (D : PMat) := ∀ i<r, Available n r w (D i)
def PMRead (v : ℕ → Bool) (D : PMat) (M : Words (Fin r) w) :=
  ∀ i j : Fin r, Stores v (D i.val j.val) (M i j)
def PMFast (D : ℕ → PMat) := ∀ {i : ℕ → ℕ}, Fast i → BinaryBank (fun q => D q (i q))

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

theorem PMReady.lift (ha : PMReady n r w D) (hn : n≤N) : PMReady N r w D :=
  fun i hi => lift_bank (ha i hi) hn

def pmFee (r s : ℕ) := s*r*r
def pmAt (n r s i j : ℕ) := n+s*r*i+s*j
def pmGrid (r s : ℕ) (P : ℕ → ℕ → ℕ → Step) := tile (s*r) (fun i => tile s (P i))

theorem pmGrid_safe {P : ℕ → ℕ → ℕ → Step}
    (h : ∀ i<r, ∀ j<r, Live (pmAt n r s i j) s (P i j)) :
    Live n (pmFee r s) (pmGrid r s P) :=
  tile_safe (fun i hi => tile_safe (fun j hj => h i hi j hj))

theorem pmGrid_run {P : ℕ → ℕ → ℕ → Step} (hh : Runs n (pmFee r s) (pmGrid r s P) v)
    (i j : Fin r) : Runs (pmAt n r s i.val j.val) s (P i.val j.val) v :=
  tile_run (tile_run hh i.val i.isLt) j.val j.isLt

theorem pmAt_le (n r s i j : ℕ) : n≤pmAt n r s i j :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem pmAt_end (hi : i<r) (hj : j<r) (n s : ℕ) :
    pmAt n r s i j+s ≤ n+pmFee r s := by
  have ha := Nat.mul_le_mul_left (s*r) hi
  have hb := Nat.mul_le_mul_left s hj
  rw [Nat.mul_succ] at ha hb
  unfold pmAt pmFee
  omega

theorem pmGrid_before (h : ∀ i<r, ∀ j<r, Accepts (pmAt n r s i j+s) w (D i j)) :
    PMReady (n+pmFee r s) r w D :=
  fun i hi j hj => (h i hi j hj).weaken (pmAt_end hi hj _ _)

theorem pmFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmFee (f q) (e q)) := nprod (nprod he hf) hf

theorem pmAt_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => pmAt (l q) (f q) (e q) (g q) (h q)) :=
  nplus (nplus hl (nprod (nprod he hf) hg)) (nprod he hh)

theorem pmGrid_fast {P : ℕ → ℕ → ℕ → ℕ → Step} (hf : Fast f) (he : Fast e)
    (hp : ∀ {i j : ℕ → ℕ}, Fast i → Fast j → TableRows (fun q => P q (i q) (j q))) :
    TableRows (fun q => pmGrid (f q) (e q) (P q)) := by
  intro t ht
  apply tile_fast (nprod he hf) ht
  intro i a hi ha
  apply tile_fast he ha
  intro j b hj hb
  exact hp hi hj hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Multiply
section

/-! # Actual matrix products and traces with shared subexpressions -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

def pmMFee (r w : ℕ) := pmFee r (hornerFee w r)
def pmMM (n z r w : ℕ) (D E : PMat) :=
  pmGrid r (hornerFee w r) (fun i j =>
    pmDot (pmAt n r (hornerFee w r) i j) z w (D i) (fun k => E k j))
def pmMBank (n z r w i j : ℕ) :=
  hornerPrev (pmAt n r (hornerFee w r) i j) z w r

theorem pmMM_safe (hz : z<n) (ha : PMReady n r w D) (hb : PMReady n r w E) :
    Live n (pmMFee r w) (pmMM n z r w D E) := by
  apply pmGrid_safe
  intro i hi j hj
  have hp := pmAt_le n r (hornerFee w r) i j
  exact pmDot_safe (hz.trans_le hp) (lift_bank (ha i hi) hp)
    (fun k hk => (hb k hk j hj).weaken hp)

theorem pmMM_before (hz : z<n) (r w : ℕ) :
    PMReady (n+pmMFee r w) r w (pmMBank n z r w) := by
  apply pmGrid_before
  intro i hi j hj
  exact horner_before (hz.trans_le (pmAt_le _ _ _ _ _)) _ _

theorem pmMM_run (hz : FixedPair v z) (ha : PMRead v D M) (hb : PMRead v E U)
    (hr : Runs n (pmMFee r w) (pmMM n z r w D E) v) :
    PMRead v (pmMBank n z r w) (CTwoDet.mm (M,U)) := by
  intro i j
  exact pmDot_run hz (ha i) (fun k => hb k j) (pmGrid_run hr i j)

theorem pmMFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmMFee (f q) (e q)) := pmFee_fast hf (hornerFee_fast he hf)

theorem pmMM_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hu : PMFast E') :
    TableRows (fun q => pmMM (l q) (g q) (f q) (e q) (D' q) (E' q)) := by
  intro t ht
  apply pmGrid_fast hf (hornerFee_fast he hf) _ ht
  intro i j hi hj b hb
  exact pmDot_fast (pmAt_fast hl hf (hornerFee_fast he hf) hi hj) hg he
    (hd hi) (fun {_} hk => hu hk hj) hb

theorem pmMBank_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmMBank (l q) (g q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb =>
    hornerPrev_fast (pmAt_fast hl hf (hornerFee_fast he hf) hi hj) hg he hf hb

def pmTrace (n z w : ℕ) (D : PMat) :=
  pmDot n z w (fun i => D i i) (fun _ => fixedWord z 1)

theorem pmTrace_safe (hz : z+2≤n) (ha : PMReady n r w D) :
    Live n (hornerFee w r) (pmTrace n z w D) :=
  pmDot_safe (by omega) (fun i hi => ha i hi i hi)
    (fun _ _ => (fixedWord_safe _ _ _).weaken hz)

theorem pmTrace_run (hz : FixedPair v z) (ha : PMRead v D M)
    (hr : Runs n (hornerFee w r) (pmTrace n z w D) v) :
    Stores v (hornerPrev n z w r) (CTwoDet.tr M) := by
  have hu := pmDot_run (a:=fun i => M i i) (b:=fun _ => (1 : BitVec w))
    hz (fun i => ha i i) (fun _ => const_stores hz _ _) hr
  simpa only [CTwoDet.tr,mul_one] using hu

theorem pmTrace_fast (hl : Fast l) (hg : Fast g) (he : Fast e) (hd : PMFast D') :
    TableRows (fun q => pmTrace (l q) (g q) (e q) (D' q)) :=
  fun {_} ht => pmDot_fast hl hg he (fun {_} hi => hd hi hi)
    (fun {_} _ => fixedWord_fast hg (fast_const 1)) ht

end FourierSchur.SmallUniform

end
end
