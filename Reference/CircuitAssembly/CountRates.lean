import Reference.Uniformity.CosetBack
import Reference.ExteriorPowers.ExteriorDualWoven
import Reference.Hecke.SuccessiveMeasurements
import Reference.Uniformity.StageIOBounds

-- Main Count Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    phaseErr κ (2^b) ≤ 50000*((κ:ℝ)+1)*((2:ℝ)^b)^2*tolerance κ := by sorry

theorem erase_rate (hκ : 2 ≤ κ) (m : ℕ) :
    totalErr m κ ≤ CountBudget.budget κ (2^(bits m)) / 2 := by sorry

end FourierSchur.MainCount

end
end

-- Main Count Tick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem tick_length (hn : 0<n) (c : Circuit n) : (tick hn c).length = c.length+2 := by sorry

theorem tick_run (hn : 0<n) (c : Circuit n) (v : Space n) : run (tick hn c) v = run c v := by sorry

theorem tick_print {C : ∀ z, Circuit (f z)} (hf : Fast f)
    (hn : ∀ z, 0<f z) (hc : Uniform parameters f C) :
    Uniform parameters f (fun z => tick (hn z) (C z)) := by sorry

theorem planeWidth_fast (hf : Fast f) : Fast (fun q => planeWidth (f q)) := by sorry

end FourierSchur.MainCount

end
end

-- Main Count Low
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (cutLayout a hb (.inl j)).val = j.val := by sorry

theorem cut_print {C : ∀ z, Circuit (f z+g z)}
    (hf : Fast f) (hh : Fast h) (hb : ∀ z, g z ≤ h z)
    (hC : Uniform parameters (fun z => f z+g z) C) :
    Uniform parameters (fun z => f z+h z)
      (fun z => place (cutLayout (f z) (hb z)) (C z)) := by sorry

theorem bits_compute (hf : Fast f) : Small (fun q => bits (f q)) := by sorry

theorem local_compute {i : ∀ q, Fin (f q)}
    (hf : Fast f) (hi : Fast (fun q => (i q).val)) : Small (fun q => localBits (i q)) := by sorry

end FourierSchur.MainCount

end
end

-- Main Count Single
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        accuracy κ (localBits i) := by sorry

theorem gate_print {i : ∀ q, Fin (f q)} (hf : Fast f) (hk : Small k)
    (hi : Fast (fun q => (i q).val)) (hu : ∀ q, 2≤k q) (hv : ∀ q, bits (f q) ≤ k q+1) :
    Uniform parameters (fun q => planeWidth (k q)+D.aux (k q)+bits (f q))
      (fun q => D.gate (hu q) (i q)) := by sorry

end Driver

end FourierSchur.MainCount

end
end

-- Main Count Dump
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        totalErr m κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

end Driver

end FourierSchur.MainCount

end
end

-- Main Count Draw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      LinearOccupationParallel.error m κ := by sorry

end Driver

end FourierSchur.MainCount

end
end

-- Main Grover Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (signal ha P D).length = 2*(a+P.length) + D.length := by sorry

theorem signal_run (ha : 0<a) (g : Bits (n+a) → Bits m) (P : Circuit (n+a+m+u))
    (hp : ∀ x, run P (ket (join (join x (zeros m)) (zeros u))) =
      ket (join (join x (g x)) (zeros u))) (D : Circuit (m+q)) :
    let t := a + scratch m u q
    ∃ (U : Bits a → UnitaryOn (n+t)),
      run (signal ha P D) = multiplex (flat (n+t) a) U ∧
      ∀ (x : Bits n) (i : Bits a),
        split (flat n t) (U i (ket (join x (zeros t)))) (zeros t) =
          (run D (ket (join (g (join x i)) (zeros q))) (join (g (join x i)) (zeros q))) • ket x := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Count Parallel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun z => D.draw (hm z) (hu z)) := by sorry

theorem dump_print (hf : Fast f) (hk : Small k)
    (hm : ∀ z, 0<f z) (hu : ∀ z, 2≤k z) (hv : ∀ z, bits (f z) ≤ k z+1) :
    Uniform parameters (fun z => span (f z) (planeWidth (k z)) (D.spare (k z)) (bits (f z)))
      (fun z => D.dump (hm z) (hu z)) := by sorry

theorem dump_bound (hm : 0<m) (hu : 2≤κ) (hv : bits m ≤ κ+1) :
    (D.dump hm hu).length ≤ m*(D.fee κ+2) := by sorry

theorem draw_bound (hm : 0<m) (hu : 2≤κ) (hv : bits m ≤ κ+1) :
    (D.draw hm hu).length ≤ m*((κ+2)*8*D.fee κ+2) := by sorry

end Driver

end FourierSchur.MainCount

end
end

-- Main Grover Signal TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (evaluator (m:=m) (u:=u) (q:=q) (data n a _) (.inl i)).val = i.val := by sorry

theorem flag_address (n a m u q : ℕ) (i : Fin (m+q)) :
    (flag (m:=m) (u:=u) (q:=q) (data n a _) (.inl i)).val =
      if i.val < m then n+a+i.val else n+a+i.val+u := by sorry

theorem signal_print (hn : Fast f) (ha : Fast g) (hm : Fast h) (hu : Fast l) (hq : Fast e)
    (hpos : ∀ i, 0<g i)
    {P : ∀ i, Circuit (f i+g i+h i+l i)} {D : ∀ i, Circuit (h i+e i)}
    (hp : Uniform parameters _ P) (hd : Uniform parameters _ D) :
    Uniform parameters (fun i => f i+(g i+scratch (h i) (l i) (e i))+g i)
      (fun i => signal (hpos i) (P i) (D i)) := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Reflection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    vacancy n (n+t) (join x y) = true ↔ y = zeroBits t := by sorry

theorem vacant_all (x : Bits N) : vacancy 0 N x = true ↔ x = zeroBits N := by sorry

theorem mark_signal (n t : ℕ) : Marks n t (phase (vacancy n (n+t)) true) := by sorry

theorem mark_input (ψ : Space N) :
    phase (vacancy 0 N) false ψ = Errors.rayReflection (ExactThree.ket (zeroBits N)) ψ := by sorry

theorem room (n N : ℕ) (h : N+6≤t) : N+(1+vacuumWork n N) ≤ N+t := by sorry

def mirror (b : Bool) (hn : n<N) (ht : N+6≤t) : Circuit (N+t) :=
  widen (room n N ht) (reflect b (vacuumTest hn))

theorem mirror_length (b : Bool) (hn : n<N) (ht : N+6≤t) :
    1 ≤ (mirror b hn ht).length ∧ (mirror b hn ht).length ≤ 56*N+23 := by sorry

theorem mirror_run (b : Bool) (hn : n<N) (ht : N+6≤t) (v : Space N) :
    run (mirror b hn ht) (clean N t v) = clean N t (phase (vacancy n N) b v) := by sorry

theorem mirror_print (b : Bool) (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ i, f i<g i) (ht : ∀ i, g i+6≤h i) :
    Uniform parameters (fun i => g i+h i) (fun i => mirror b (hn i) (ht i)) := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pack (gap n t a) r (join x i) = join (join x r) i := by sorry

theorem gap_address (n t a : ℕ) (i : Fin (n+a)) :
    (gap n t a (.inl i)).val = if i.val<n then i.val else i.val+t := by sorry

theorem gap_print {A : ∀ i, Circuit (f i+g i)} (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hA : Uniform parameters _ A) :
    Uniform parameters (fun i => f i+h i+g i)
      (fun i => place (gap (f i) (h i) (g i)) (A i)) := by sorry

theorem gap_slot (i : Bits a) (x : Space n) (t : ℕ) :
    branch i (clean n t x) = slot (gap n t a) (zeros t) (branch i x) := by sorry

theorem flat_slot (i : Bits a) (x : Space n) : branch i x = slot (flat n a) i x := by sorry

theorem branch_norm (i : Bits a) (x : Space n) : ‖branch i x‖ = ‖x‖ := by sorry

theorem gap_run (A : Circuit (n+a)) (U : Bits a → UnitaryOn n)
    (hA : run A = multiplex (flat n a) U) (i : Bits a) (x : Space n) (t : ℕ) :
    run (place (gap n t a) A) (branch i (clean n t x)) = branch i (clean n t (U i x)) := by sorry

theorem gap_inverse (A : Circuit (n+a)) (U : Bits a → UnitaryOn n)
    (hA : run A = multiplex (flat n a) U) (i : Bits a) (x : Space n) (t : ℕ) :
    run (dagger (place (gap n t a) A)) (branch i (clean n t x)) =
      branch i (clean n t ((U i).symm x)) := by sorry

theorem flat_run (A : Circuit n) (i : Bits a) (x : Space n) :
    run (place (flat n a) A) (branch i x) = branch i (run A x) := by sorry

theorem clean_clean (x : Space n) (t u : ℕ) :
    clean (n+t) u (clean n t x) = ReachPad (show n≤n+t+u by omega) x := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Cycle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (iter A hn hr p).length ≤ (2*p+1)*A.length + p*(112*N+46) := by sorry

theorem iter_run (A : Circuit (N+a)) (U : Bits a → UnitaryOn N)
    (hA : run A = multiplex (flat N a) U) (hn : n<N) (hr : N+6≤r)
    (i : Bits a) (x : Space N) (p : ℕ) :
    run (iter A hn hr p) (branch i (clean N r x)) =
      branch i (clean N r (dynamics (U i) (phase (vacancy n N) true)
        (phase (vacancy 0 N) false) p x)) := by sorry

theorem iter_error (A : Circuit (n+t+a)) (U : Bits a → UnitaryOn (n+t))
    (hA : run A = multiplex (flat (n+t) a) U) (ht : 0<t) (hr : n+t+6≤r)
    (hp : 1≤p) (i : Bits a) (v z : Space n) (δ : ℝ)
    (hs : split (flat n t) (U i (ket (zeroBits (n+t)))) (zeroBits t) =
      (Real.sin (GridAmplification.angle p):ℂ) • v)
    (hd : ‖v - z‖ ≤ δ) :
    ‖run (iter A (Nat.lt_add_of_pos_right ht) hr p)
      (branch i (clean (n+t) r (ket (zeroBits (n+t))))) -
      branch i (clean (n+t) r (clean n t z))‖ ≤
        (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Cycle TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    program A S D p = A ++ rowRange (fun _ => body A S D) p := by sorry

theorem program_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    {A : ∀ i, Circuit (f i+g i)} {S D : ∀ i, Circuit (f i)}
    (hA : Uniform parameters _ A) (hS : Uniform parameters _ S)
    (hD : Uniform parameters _ D) (hs : ∀ i, 1≤(S i).length) :
    Uniform parameters (fun i => f i+g i) (fun i => program (A i) (S i) (D i) (h i)) := by sorry

theorem iter_print (hn : Fast f) (hN : Fast g) (ha : Fast h) (hr : Fast l) (hp : Fast e)
    {A : ∀ i, Circuit (g i+h i)} (hA : Uniform parameters _ A)
    (ht : ∀ i, f i<g i) (hu : ∀ i, g i+6≤l i) :
    Uniform parameters (fun i => g i+l i+h i) (fun i => iter (A i) (ht i) (hu i) (e i)) := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Matrix Dot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (hornerFee w r) (pmDot n z w A B) := by sorry

theorem pmDot_run {a b : Fin r → BitVec w}
    (hz : FixedPair v z)
    (ha : ∀ i : Fin r, Stores v (A i.val) (a i)) (hb : ∀ i : Fin r, Stores v (B i.val) (b i))
    (hr : Runs n (hornerFee w r) (pmDot n z w A B) v) :
    Stores v (hornerPrev n z w r) (∑ i, a i*b i) := by sorry

theorem pmDot_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (ha : BinaryBank H) (hb : BinaryBank G) :
    TableRows (fun q => pmDot (l q) (f q) (e q) (H q) (G q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem PMReady.lift (ha : PMReady n r w D) (hn : n≤N) : PMReady N r w D := by sorry

def pmFee (r s : ℕ) := s*r*r
def pmAt (n r s i j : ℕ) := n+s*r*i+s*j
def pmGrid (r s : ℕ) (P : ℕ → ℕ → ℕ → Step) := tile (s*r) (fun i => tile s (P i))

theorem pmGrid_safe {P : ℕ → ℕ → ℕ → Step}
    (h : ∀ i<r, ∀ j<r, Live (pmAt n r s i j) s (P i j)) :
    Live n (pmFee r s) (pmGrid r s P) := by sorry

theorem pmGrid_run {P : ℕ → ℕ → ℕ → Step} (hh : Runs n (pmFee r s) (pmGrid r s P) v)
    (i j : Fin r) : Runs (pmAt n r s i.val j.val) s (P i.val j.val) v := by sorry

theorem pmAt_le (n r s i j : ℕ) : n≤pmAt n r s i j := by sorry

theorem pmAt_end (hi : i<r) (hj : j<r) (n s : ℕ) :
    pmAt n r s i j+s ≤ n+pmFee r s := by sorry

theorem pmGrid_before (h : ∀ i<r, ∀ j<r, Accepts (pmAt n r s i j+s) w (D i j)) :
    PMReady (n+pmFee r s) r w D := by sorry

theorem pmFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmFee (f q) (e q)) := by sorry

theorem pmAt_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => pmAt (l q) (f q) (e q) (g q) (h q)) := by sorry

theorem pmGrid_fast {P : ℕ → ℕ → ℕ → ℕ → Step} (hf : Fast f) (he : Fast e)
    (hp : ∀ {i j : ℕ → ℕ}, Fast i → Fast j → TableRows (fun q => P q (i q) (j q))) :
    TableRows (fun q => pmGrid (f q) (e q) (P q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Multiply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (pmMFee r w) (pmMM n z r w D E) := by sorry

theorem pmMM_before (hz : z<n) (r w : ℕ) :
    PMReady (n+pmMFee r w) r w (pmMBank n z r w) := by sorry

theorem pmMM_run (hz : FixedPair v z) (ha : PMRead v D M) (hb : PMRead v E U)
    (hr : Runs n (pmMFee r w) (pmMM n z r w D E) v) :
    PMRead v (pmMBank n z r w) (CTwoDet.mm (M,U)) := by sorry

theorem pmMFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmMFee (f q) (e q)) := by sorry

theorem pmMM_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hu : PMFast E') :
    TableRows (fun q => pmMM (l q) (g q) (f q) (e q) (D' q) (E' q)) := by sorry

theorem pmMBank_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmMBank (l q) (g q) (f q) (e q)) := by sorry

def pmTrace (n z w : ℕ) (D : PMat) :=
  pmDot n z w (fun i => D i i) (fun _ => fixedWord z 1)

theorem pmTrace_safe (hz : z+2≤n) (ha : PMReady n r w D) :
    Live n (hornerFee w r) (pmTrace n z w D) := by sorry

theorem pmTrace_run (hz : FixedPair v z) (ha : PMRead v D M)
    (hr : Runs n (hornerFee w r) (pmTrace n z w D) v) :
    Stores v (hornerPrev n z w r) (CTwoDet.tr M) := by sorry

theorem pmTrace_fast (hl : Fast l) (hg : Fast g) (he : Fast e) (hd : PMFast D') :
    TableRows (fun q => pmTrace (l q) (g q) (e q) (D' q)) := by sorry

end FourierSchur.SmallUniform

end
end
