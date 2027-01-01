import FourierSchur.Workspace.StackSweep
import FourierSchur.Workspace.Core
import FourierSchur.Uniformity.RefinementMap
import FourierSchur.Uniformity.RefineSlotCircuit
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Uniformity.RefineSlotPrefix
import FourierSchur.Workspace.Ledger
import FourierSchur.Workspace.Step
import FourierSchur.MatrixMultiplication.Bill

-- Main Horner Compact Program
section

/-! # Reversible controlled rotation on a common clean workspace -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

def forward (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    MainXor.Map (regWidth n p (2*κ)) (regWidth n p (2*κ)) :=
  let H := process F hn hp (work_pos p κ d) κ d
  let C := (MainXor.Map.lift (BinaryMap.fst (sz hn hp) (planeWidth n (2*κ))))
  let Z := (MainXor.Map.lift (BinaryMap.snd (size n p) (pl hn (two_pos hk))))
  let A := pushTriple F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
  let B := (MainXor.Map.lift (BinaryMap.snd (size n (ShearGatesBudget.work p κ d)) (pl hn (two_pos hk))))
  C.pair (B.comp (A.comp ((H.comp C).pair Z)))

def backward (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    MainXor.Map (regWidth n p (2*κ)) (regWidth n p (2*κ)) :=
  let H := process F hn hp (work_pos p κ d) κ d
  let C := (MainXor.Map.lift (BinaryMap.fst (sz hn hp) (planeWidth n (2*κ))))
  let Z := (MainXor.Map.lift (BinaryMap.snd (size n p) (pl hn (two_pos hk))))
  let A := pullTriple F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
  let B := (MainXor.Map.lift (BinaryMap.snd (size n (ShearGatesBudget.work p κ d)) (pl hn (two_pos hk))))
  C.pair (B.comp (A.comp ((H.comp C).pair Z)))

theorem forward_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    MainXor.Evaluates (forward F hn hp hk d) (reg x)
      (reg ((relative (control κ d (ShearGatesBudget.work p κ d)) (2*κ)) x)) := by
  have C := (eval_lift (ComputesBits.fst (sz hn hp) (block x.1) (join (block x.2.1) (block x.2.2))))
  have Z := (eval_lift (ComputesBits.snd (pl hn (two_pos hk)) (block x.1) (join (block x.2.1) (block x.2.2))))
  have H := process_run F hn hp (work_pos p κ d) κ d x.1
  have A := pushTriple_run F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
    (prepare κ d (ShearGatesBudget.work p κ d) x.1,x.2)
  exact C.pair ((eval_lift (ComputesBits.snd (pl hn (two_pos hk)) _ _)).comp (A.comp ((H.comp C).pair Z)))

theorem forward_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    MainXor.Printed (fun a => forward F (hn a) (h₁ a) (hk a) (l a)) := by
  have hw := work_small hp hκ hd
  have hq := nprod (fast_const 2) hκ.binary
  have h₂ : ∀ a, 0 < ShearGatesBudget.work (u a) (e a) (l a) := fun _ => work_pos ..
  have h₃ : ∀ a, 0 < 2 * e a := fun a => two_pos (hk a)
  have hb : ∀ a, precision (e a) (l a) + 1 + 2*e a ≤ ShearGatesBudget.work (u a) (e a) (l a) :=
    fun _ => work_fit ..
  have H := process_print F hf hp.binary hw hn h₁ h₂ hκ hd
  have C := (MainXor.Printed.lift (WordPrinted.fst (zf hf hp.binary) (pf hf hq) (fun a => sz (hn a) (h₁ a))))
  have Z := (MainXor.Printed.lift (WordPrinted.snd (zf hf hp.binary) (pf hf hq) (fun a => pl (hn a) (h₃ a))))
  have A := pushMap_print F hf hw hq (prec_small hκ hd).binary hn h₂ h₃ hb
  have B := (MainXor.Printed.lift (WordPrinted.snd (zf hf hw.binary) (pf hf hq) (fun a => pl (hn a) (h₃ a))))
  exact C.pair (B.comp (((A false).comp ((A true).comp (A false))).comp ((H.comp C).pair Z)))

theorem backward_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    MainXor.Evaluates (backward F hn hp hk d) (reg x)
      (reg ((relative (control κ d (ShearGatesBudget.work p κ d)) (2*κ)).symm x)) := by
  have C := (eval_lift (ComputesBits.fst (sz hn hp) (block x.1) (join (block x.2.1) (block x.2.2))))
  have Z := (eval_lift (ComputesBits.snd (pl hn (two_pos hk)) (block x.1) (join (block x.2.1) (block x.2.2))))
  have H := process_run F hn hp (work_pos p κ d) κ d x.1
  have A := pullTriple_run F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
    (prepare κ d (ShearGatesBudget.work p κ d) x.1,x.2)
  exact C.pair ((eval_lift (ComputesBits.snd (pl hn (two_pos hk)) _ _)).comp (A.comp ((H.comp C).pair Z)))

theorem backward_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    MainXor.Printed (fun a => backward F (hn a) (h₁ a) (hk a) (l a)) := by
  have hw := work_small hp hκ hd
  have hq := nprod (fast_const 2) hκ.binary
  have h₂ : ∀ a, 0 < ShearGatesBudget.work (u a) (e a) (l a) := fun _ => work_pos ..
  have h₃ : ∀ a, 0 < 2 * e a := fun a => two_pos (hk a)
  have hb : ∀ a, precision (e a) (l a) + 1 + 2*e a ≤ ShearGatesBudget.work (u a) (e a) (l a) :=
    fun _ => work_fit ..
  have H := process_print F hf hp.binary hw hn h₁ h₂ hκ hd
  have C := (MainXor.Printed.lift (WordPrinted.fst (zf hf hp.binary) (pf hf hq) (fun a => sz (hn a) (h₁ a))))
  have Z := (MainXor.Printed.lift (WordPrinted.snd (zf hf hp.binary) (pf hf hq) (fun a => pl (hn a) (h₃ a))))
  have A := pullMap_print F hf hw hq (prec_small hκ hd).binary hn h₂ h₃ hb
  have B := (MainXor.Printed.lift (WordPrinted.snd (zf hf hw.binary) (pf hf hq) (fun a => pl (hn a) (h₃ a))))
  exact C.pair (B.comp (((A false).comp ((A true).comp (A false))).comp ((H.comp C).pair Z)))

def room (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :=
  MainXor.room (forward F hn hp hk d) (backward F hn hp hk d)

def program (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    Circuit (room F hn hp hk d) :=
  MainXor.bridge (forward F hn hp hk d) (backward F hn hp hk d)

theorem reg_fit (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    regWidth n p (2*κ) ≤ room F hn hp hk d :=
  (Nat.le_add_right ..).trans (MainXor.both_fit (forward F hn hp hk d) (backward F hn hp hk d))

attribute [local irreducible] forward backward MainXor.bridge MainXor.room
theorem program_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    run (program F hn hp hk d) (basisPad (room F hn hp hk d) (reg x)) =
      basisPad (room F hn hp hk d)
        (reg (relative (control κ d (ShearGatesBudget.work p κ d)) (2*κ) x)) := by
  have hb := backward_run F hn hp hk d (relative (control κ d (ShearGatesBudget.work p κ d)) (2*κ) x)
  rw [Equiv.symm_apply_apply] at hb
  rw [basisPad_eq (reg_fit F hn hp hk d),basisPad_eq (reg_fit F hn hp hk d)]
  delta program room
  exact MainXor.bridge_run (F:=forward F hn hp hk d) (G:=backward F hn hp hk d)
    (forward_run F hn hp hk d x).run hb.run

theorem room_fast (F : MainSpace.Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    Fast (fun a => room F (hn a) (h₁ a) (hk a) (l a)) := by
  have hf' := forward_print F hf hp hκ hd hn h₁ hk
  exact MainXor.room_fast hf' (backward_print F hf hp hκ hd hn h₁ hk)

theorem program_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    Uniform parameters (fun a => room F (hn a) (h₁ a) (hk a) (l a))
      (fun a => program F (hn a) (h₁ a) (hk a) (l a)) := by
  have hf' := forward_print F hf hp hκ hd hn h₁ hk
  exact MainXor.bridge_print hf' (backward_print F hf hp hκ hd hn h₁ hk)

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Apply
section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model Control GridFlagAux CountLayout ShearEndLayout
open NandCompiler (ket join zeros quantum quantum_ket clean_ket expand)
open SmallUniform (basisPad basisPad_trailing)
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesHorner (control)
open ShearGatesBudget (work)
open MainSpace (Family)
open MainHorner.Compact (room program reg_fit program_run)
open scoped Classical ShearGatesPhysical

variable {n p κ t a r w s m : ℕ} {τ : ℝ}

def extra (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :=
  room F hn hp hk d - regSize n p (2*κ)

theorem total (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    regSize n p (2*κ) + extra F hn hp hk d = room F hn hp hk d :=
  Nat.add_sub_of_le (reg_fit F hn hp hk d)

def gate (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    Circuit (widthAll n p κ t+extra F hn hp hk d) :=
  place (programLayout n p κ t _ (total F hn hp hk d)) (program F hn hp hk d)

theorem gate_length (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    (gate F hn hp hk d t).length = (program F hn hp hk d).length := place_length _ _

theorem gate_applied (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    Applied (κ:=κ) (a:=extra F hn hp hk d) (t:=t) (control κ d (work p κ d)) (gate F hn hp hk d t) :=
  placed t (total F hn hp hk d) _ (program_run F hn hp hk d)

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Horner Compact Charge
section

/-! # Simultaneous workspace and gate bounds for reusable XOR maps -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

/-- The workspace estimate always holds. Setting `full` additionally
includes an upper bound for every placement of the emitted gate list. -/
structure Pay (full : Bool) (F : MainXor.Map n m) (u : ℕ) : Prop where
  space : F.scratch ≤ u
  gates : full=true → MainXor.Bound F u

variable {full : Bool} {s j : ℕ}

theorem Pay.mono {A : MainXor.Map n m} (ha : Pay full A s) (h : s≤j) : Pay full A j :=
  ⟨ha.space.trans h,fun e => MainXor.Bound.mono (ha.gates e) h⟩

theorem Pay.lift (full : Bool) (A : BinaryMap n m) :
    Pay full (MainXor.Map.lift A) (12*A.count+m) := by
  refine ⟨?_, fun _ => MainXor.Bound.lift A⟩
  change A.count ≤ _
  omega

theorem Pay.comp {A : MainXor.Map n m} {B : MainXor.Map m k}
    (hb : Pay full B j) (ha : Pay full A s) : Pay full (B.comp A) (m+2*s+j) := by
  constructor
  · change m+max A.scratch B.scratch ≤ _
    have := ha.space
    have := hb.space
    omega
  · intro e
    exact MainXor.Bound.mono (MainXor.Bound.comp (hb.gates e) (ha.gates e)) (by omega)

theorem Pay.pair {A : MainXor.Map n m} {B : MainXor.Map n k}
    (ha : Pay full A s) (hb : Pay full B j) : Pay full (A.pair B) (s+j) :=
  ⟨max_le (ha.space.trans (Nat.le_add_right ..)) (hb.space.trans (Nat.le_add_left ..)),
    fun e => MainXor.Bound.pair (ha.gates e) (hb.gates e)⟩

theorem Pay.chain {T : ℕ → MainXor.Map n n} {Z : MainXor.Map n m}
    (ht : ∀ i, Pay full (T i) s) (hz : Pay full Z j) (d : ℕ)
    (h : ∀ i, (T i).scratch ≤ (T 0).scratch) (h₀ : Z.scratch ≤ (T 0).scratch) :
    Pay full (MainXor.Map.chain T Z d (T 0).scratch h h₀) ((d+1)*(n+2*s)+j) := by
  constructor
  · change (d+1)*n+(T 0).scratch ≤ _
    rw [mul_add,add_mul d 1 (2*s),one_mul]
    have := (ht 0).space
    omega
  · intro e
    refine MainXor.Bound.mono (MainXor.Bound.chain (T:=T) (d:=d) (fun i _ => (ht i).gates e) (hz.gates e) h h₀) ?_
    rw [mul_add,add_mul d 1 (2*s),one_mul,mul_left_comm d 2 s]
    omega

def cap (n w t : ℕ) := 30*(w+1)^2*n*n + t

variable {F : MainSpace.Family τ} {hn : 0<n} {hp : 0<p} {hw : 0<w} {hq : 0<q} {hb : b+1+q≤w}

theorem cap_base (hc : k ≤ 30*(w+1)^2) : k*n*n ≤ cap n w t :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans (Nat.le_add_right ..)

theorem cap_three (hn : 0<n) : 3 ≤ cap n w t :=
  calc
    3 ≤ 3*n*n := by
      rw [Nat.mul_assoc]
      simpa using Nat.mul_le_mul_left 3 (Nat.mul_pos hn hn)
    _ ≤ _ := cap_base (le_trans (by decide : 3 ≤ 30) (Nat.le_mul_of_pos_right 30 (by positivity)))

theorem cap_span (hq : q≤w) : span n q ≤ cap n w t := by
  rw [show span n q = q*n*n by unfold span; ring]
  exact cap_base (by nlinarith)

theorem cap_atom (op : WordOp) (hq : 0<q) (h : q≤w) :
    (arith op hn hq).count ≤ cap n w t := by
  change (atom op hq).count*n*n ≤ _
  exact cap_base (by nlinarith [atom_bound op hq])

theorem cap_fill (m : ℕ) (a : Fin n → Fin n → ℕ) :
    (fill hn hw m a).count ≤ cap n w t := by
  change 2*n*n ≤ _
  exact cap_base (by nlinarith)

theorem cap_trim (hq : 0<q) (hb : b+1+q≤w) :
    (trim hn hw hq hb).count ≤ cap n w t := by
  change (2+(atom .plus hw).count)*n*n ≤ _
  exact cap_base (by nlinarith [atom_bound .plus hw])

theorem cap_vec (op : WordOp) (hq : 0<q) (h : q≤w) :
    (vector op hn hq).count ≤ 2*cap n w t := by
  have ha := cap_atom (t:=t) (hn:=hn) (w:=w) op hq h
  simp only [vector,combo,charge_p,charge_c,charge_d,charge_l,charge_r,zero_add]
  omega

theorem cap_minus : (minus hn hw).count ≤ 2*cap n w t := by
  have ha := cap_atom (t:=t) (hn:=hn) (w:=w) .diff hw le_rfl
  have ht := cap_fill (t:=t) (hn:=hn) (hw:=hw) (span n w) (fun _ _ => 0)
  simp only [minus,charge_p,charge_c,charge_i]
  omega

theorem cap_turn (flag : Bool) : (turnMap hn hw flag).count ≤ 2*cap n w t := by
  have ha := cap_minus (t:=t) (hn:=hn) (hw:=hw)
  cases flag <;> simp only [turnMap,if_true,Bool.false_eq_true,if_false,charge_d,charge_i,charge_t] <;> omega

theorem cap_center (hq : 0<q) : (center hn hq hw).count ≤ 6*cap n w t := by
  have ha := cap_vec (t:=t) (hn:=hn) (w:=w) .plus hw le_rfl
  have ht := cap_fill (t:=t) (hn:=hn) (hw:=hw) (size n q) (fun _ _ => 1)
  simp only [center,charge_p,charge_c,charge_d,charge_e]
  omega

theorem cap_diag (m : ℕ) (a : ℤ) : (diagonal hn hw m a).count ≤ 2*cap n w t := by
  rw [diagonal,charge_p,two_mul]
  exact Nat.add_le_add (cap_fill ..) (cap_fill ..)

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Joint
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model Finset Matrix Control
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesDecode (lift sandwich)
open ShearEndAction ShearEndUnitary
open ShearEndCircuit (output transfer)
open ShearEndJoint (State operator weights normalized restore conditional_norm weight_norm weight_ne)
open ShearEndEncoder (threshold)
open ShearGatesBudget (work)
open ShearGatesHorner (control)
open ShearGatesAccuracy (control_error)
open MainSpace (Family)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

variable {R : Type} [Fintype R] {n p l κ t a : ℕ} {A c L τ : ℝ}

def sweep (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t+extra F hn hp hk d) :=
  sandwich (prepareGate n p κ t _ J) (gate F hn hp hk d t)

theorem sweep_length (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) :
    (sweep F hn hp hk d J).length =
      2*J.length+(MainHorner.Compact.program F hn hp hk d).length := by
  rw [sweep,ShearGatesDecode.length,prepare_cost,gate_length]

theorem sweep_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (J : Circuit (SumWidth n κ t))
    (hJ : Tested (κ:=κ) (t:=t) (cutoff n l) (Real.exp (-A*L)/5) J)
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    ‖lift (sweep F hn hp hk d J) (encode κ t (extra F hn hp hk d) v) -
      encode κ t (extra F hn hp hk d) (operator U v)‖ ≤ Real.exp (-A*L) := by
  have hu := fun r h hz => promised hn d κ h (U h) (hU r h ((weight_ne v r h).mp hz))
  have he := simulate (U:=U) hn hl hL ha hκ J hJ (gate F hn hp hk d t)
    (gate_applied F hn hp hk d t) (weights v) (weight_norm v hv)
    (normalized v) (conditional_norm v)
    (fun r h hz => (hu r h hz).1) (fun r h hz => (hu r h hz).2)
  rw [assemble (restore v),assembled_output] at he
  exact he

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Horner Compact Length
section

/-! # Integer upper bounds through the two clean relative passes -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

variable {F : MainSpace.Family τ} {hn : 0<n} {hp : 0<p} {hw : 0<w} {hq : 0<q} {hb : b+1+q≤w}
variable {full : Bool}

theorem cap_mul (h : Pay full (F.low hn hw) t) :
    Pay full (mult F hn hw) (86*cap n w t) := by
  let R := BinaryMap.fst (sp hn hw) (span n w)
  let I := BinaryMap.snd (span n w) (sp hn hw)
  have J := fun (A B : BinaryMap (size n w) (span n w)) =>
    h.comp (Pay.lift full (duo (sz hn hw) (sz hn hw) A B))
  have h₁ := (Pay.lift full (arith .diff hn hw)).comp ((J R R).pair (J I I))
  have h₂ := (Pay.lift full (arith .plus hn hw)).comp ((J R I).pair (J I R))
  have ha := cap_atom (t:=t) (hn:=hn) (w:=w) .plus hw le_rfl
  have hb := cap_atom (t:=t) (hn:=hn) (w:=w) .diff hw le_rfl
  have ht : t ≤ cap n w t := Nat.le_add_left ..
  have hs := cap_span (t:=t) (n:=n) (w:=w) le_rfl
  refine (h₁.pair h₂).mono ?_
  simp only [R,I,charge_d,charge_l,charge_r,size]
  omega

theorem cap_shift (h : Pay full (F.low hn hw) t) (hq : 0<q) (hb : b+1+q≤w) (flag : Bool) :
    Pay full (shift F hn hw hq hb flag) (608*cap n w t) := by
  have h₁ := Pay.lift full (duo (sz hn hw) (sz hn hq) (turnMap hn hw flag) (center hn hq hw))
  have h₂ := Pay.lift full (duo (sp hn hw) (sp hn hw) (trim hn hw hq hb) (trim hn hw hq hb))
  have ha := cap_turn (t:=t) (hn:=hn) (hw:=hw) flag
  have ht := cap_center (t:=t) (hn:=hn) (hw:=hw) hq
  have he := cap_trim (t:=t) (hn:=hn) (hw:=hw) hq hb
  have hs := cap_span (t:=t) (n:=n) (w:=w) le_rfl
  have hq' := cap_span (t:=t) (n:=n) (w:=w) (show q≤w by omega)
  refine (h₂.comp ((cap_mul h).comp h₁)).mono ?_
  simp only [size,charge_d]
  omega

theorem cap_pass (h : Pay full (F.low hn hw) t) (hp : 0<p) (he : p≤w) (κ d i : ℕ) :
    Pay full (pass F hn hp hw κ d i) (400*cap n w t) := by
  have h₁ := Pay.lift full (BinaryMap.fst (sz hn hp) (size n w))
  have h₂ := Pay.lift full (diagonal hn hw (size n p+size n w) (coef κ d i))
  have h₃ := Pay.lift full (((imaginary hn hp hw).comp
    (BinaryMap.fst (sz hn hp) (size n w))).pair (BinaryMap.snd (size n p) (sz hn hw)))
  have h₄ := Pay.lift full (vector .plus hn hw)
  have ha := cap_diag (t:=t) (hn:=hn) (hw:=hw) (size n p+size n w) (coef κ d i)
  have hb := cap_vec (t:=t) (hn:=hn) (w:=w) .plus hw le_rfl
  have hc := cap_minus (t:=t) (hn:=hn) (hw:=hw)
  have hs := cap_span (t:=t) (n:=n) (w:=w) le_rfl
  have hp' := cap_span (t:=t) (n:=n) (w:=w) he
  refine (h₁.pair (h₄.comp (h₂.pair ((cap_mul h).comp h₃)))).mono ?_
  simp only [size,imaginary,charge_p,charge_c,charge_l,charge_r,charge_e] at ha ⊢
  omega

theorem cap_process (h : Pay full (F.low hn hw) t) (hp : 0<p) (he : p≤w) (κ d : ℕ) :
    Pay full (process F hn hp hw κ d) ((1000+1000*depth κ)*cap n w t) := by
  have h₀ := Pay.lift full ((positiveId (sz hn hp)).pair (diagonal hn hw (size n p) 0))
  have h₁ := cap_pass h hp he κ d
  have h₂ := Pay.lift full (BinaryMap.snd (size n p) (sz hn hw))
  have h₃ := Pay.chain h₁ h₂ (depth κ) (pass_storage F hn hp hw κ d) (Nat.zero_le _)
  have ha := cap_diag (t:=t) (hn:=hn) (hw:=hw) (size n p) 0
  have hs := cap_span (t:=t) (n:=n) (w:=w) le_rfl
  have hp' := cap_span (t:=t) (n:=n) (w:=w) he
  have hv : stateSpan n p w ≤ 4*cap n w t := by unfold stateSpan size; omega
  have ht := Nat.mul_le_mul_left (depth κ+1)
    (show stateSpan n p w + 2*(400*cap n w t) ≤ 804*cap n w t by omega)
  refine (h₃.comp h₀).mono ?_
  rw [show (1000+1000*depth κ)*cap n w t = 1000*((depth κ+1)*cap n w t) by ring]
  rw [mul_left_comm (depth κ+1) 804] at ht
  have hm : cap n w t ≤ (depth κ+1)*cap n w t := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [charge_r,charge_i,charge_p]
  simp only [stateSpan,size] at ha hv ht ⊢
  omega

theorem cap_push (h : Pay full (F.low hn hw) t) (hq : 0<q) (hb : b+1+q≤w) (flag : Bool) :
    Pay full (pushMap F hn hw hq hb flag) (1400*cap n w t) := by
  have C := Pay.lift full (BinaryMap.fst (sz hn hw) (planeWidth n q))
  have Z := Pay.lift full (BinaryMap.snd (size n w) (pl hn hq))
  have I := (Pay.lift full (BinaryMap.fst (sz hn hq) (size n q))).comp Z
  have J := (Pay.lift full (BinaryMap.snd (size n q) (sz hn hq))).comp Z
  have D := (Pay.lift full (vector .diff hn hq)).comp
    (J.pair ((cap_shift h hq hb flag).comp (C.pair I)))
  have ha := cap_vec (t:=t) (hn:=hn) (w:=w) .diff hq (by omega)
  have hs := cap_span (t:=t) (n:=n) (w:=w) le_rfl
  have hq' := cap_span (t:=t) (n:=n) (w:=w) (show q≤w by omega)
  refine (C.pair (D.pair I)).mono ?_
  simp only [planeWidth,size,charge_l,charge_r]
  omega

theorem cap_pull (h : Pay full (F.low hn hw) t) (hq : 0<q) (hb : b+1+q≤w) (flag : Bool) :
    Pay full (pullMap F hn hw hq hb flag) (1400*cap n w t) := by
  have C := Pay.lift full (BinaryMap.fst (sz hn hw) (planeWidth n q))
  have Z := Pay.lift full (BinaryMap.snd (size n w) (pl hn hq))
  have I := (Pay.lift full (BinaryMap.fst (sz hn hq) (size n q))).comp Z
  have J := (Pay.lift full (BinaryMap.snd (size n q) (sz hn hq))).comp Z
  have D := (Pay.lift full (vector .plus hn hq)).comp
    (I.pair ((cap_shift h hq hb flag).comp (C.pair J)))
  have ha := cap_vec (t:=t) (hn:=hn) (w:=w) .plus hq (by omega)
  have hs := cap_span (t:=t) (n:=n) (w:=w) le_rfl
  have hq' := cap_span (t:=t) (n:=n) (w:=w) (show q≤w by omega)
  refine (C.pair (J.pair D)).mono ?_
  simp only [planeWidth,size,charge_l,charge_r]
  omega

theorem cap_forward (hk : 2≤κ) (d : ℕ) (h : Pay full (F.low hn (work_pos p κ d)) t) :
    Pay full (forward F hn hp hk d) ((30000+5000*depth κ)*cap n (ShearGatesBudget.work p κ d) t) := by
  have H := cap_process h hp (by unfold ShearGatesBudget.work; omega) κ d
  have C := Pay.lift full (BinaryMap.fst (sz hn hp) (planeWidth n (2*κ)))
  have Z := Pay.lift full (BinaryMap.snd (size n p) (pl hn (two_pos hk)))
  have B := Pay.lift full (BinaryMap.snd (size n (ShearGatesBudget.work p κ d)) (pl hn (two_pos hk)))
  have A := cap_push h (two_pos hk) (work_fit p κ d)
  have T := (A false).comp ((A true).comp (A false))
  have hs := cap_span (t:=t) (n:=n) (w:=ShearGatesBudget.work p κ d) le_rfl
  have hp' := cap_span (t:=t) (n:=n) (w:=ShearGatesBudget.work p κ d) (show p≤_ by unfold ShearGatesBudget.work; omega)
  have hq' := cap_span (t:=t) (n:=n) (w:=ShearGatesBudget.work p κ d) (show 2*κ≤_ by unfold ShearGatesBudget.work; omega)
  refine (C.pair (B.comp (T.comp ((H.comp C).pair Z)))).mono ?_
  simp only [regWidth,planeWidth,size,charge_l,charge_r]
  rw [add_mul 30000,add_mul 1000,mul_assoc 5000,mul_assoc 1000]
  omega

theorem cap_backward (hk : 2≤κ) (d : ℕ) (h : Pay full (F.low hn (work_pos p κ d)) t) :
    Pay full (backward F hn hp hk d) ((30000+5000*depth κ)*cap n (ShearGatesBudget.work p κ d) t) := by
  have H := cap_process h hp (by unfold ShearGatesBudget.work; omega) κ d
  have C := Pay.lift full (BinaryMap.fst (sz hn hp) (planeWidth n (2*κ)))
  have Z := Pay.lift full (BinaryMap.snd (size n p) (pl hn (two_pos hk)))
  have B := Pay.lift full (BinaryMap.snd (size n (ShearGatesBudget.work p κ d)) (pl hn (two_pos hk)))
  have A := cap_pull h (two_pos hk) (work_fit p κ d)
  have T := (A false).comp ((A true).comp (A false))
  have hs := cap_span (t:=t) (n:=n) (w:=ShearGatesBudget.work p κ d) le_rfl
  have hp' := cap_span (t:=t) (n:=n) (w:=ShearGatesBudget.work p κ d) (show p≤_ by unfold ShearGatesBudget.work; omega)
  have hq' := cap_span (t:=t) (n:=n) (w:=ShearGatesBudget.work p κ d) (show 2*κ≤_ by unfold ShearGatesBudget.work; omega)
  refine (C.pair (B.comp (T.comp ((H.comp C).pair Z)))).mono ?_
  simp only [regWidth,planeWidth,size,charge_l,charge_r]
  rw [add_mul 30000,add_mul 1000,mul_assoc 5000,mul_assoc 1000]
  omega

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Cost
section

/-! # Quadratic workspace and exponent-sensitive gate bound -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

def factor (κ : ℕ) := 100000+20000*depth κ

theorem factor_bound (n p κ : ℕ) : factor κ ≤ 500000*parameter n p κ := by
  unfold factor depth parameter
  omega

theorem cap_program (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    {full : Bool} (h : Pay full (F.low hn (work_pos p κ d)) t) :
    room F hn hp hk d ≤ factor κ * cap n (ShearGatesBudget.work p κ d) t ∧
    (full=true → room F hn hp hk d + (program F hn hp hk d).length ≤
      factor κ * cap n (ShearGatesBudget.work p κ d) t) := by
  have h₁ := cap_forward (hp:=hp) hk d h
  have h₂ := cap_backward (hp:=hp) hk d h
  let M := cap n (ShearGatesBudget.work p κ d) t
  have hs : regWidth n p (2*κ) ≤ 6*M := by
    have h₃ : span n p ≤ M := cap_span (by unfold ShearGatesBudget.work; omega)
    have h₄ : span n (2*κ) ≤ M := cap_span (by unfold ShearGatesBudget.work; omega)
    unfold regWidth planeWidth size
    omega
  have hm : 3 ≤ M := cap_three hn
  have hr : room F hn hp hk d ≤ (30015+5000*depth κ)*M := by
    unfold room MainXor.room
    have ha := h₁.space
    have hb := h₂.space
    change _ ≤ (30000+5000*depth κ)*M at ha hb
    rw [add_mul] at ha hb ⊢
    omega
  constructor
  · exact hr.trans (Nat.mul_le_mul_right _ (by unfold factor; omega))
  intro e
  have he : (program F hn hp hk d).length ≤
      (30000+5000*depth κ)*M+(30000+5000*depth κ)*M+regWidth n p (2*κ) :=
    MainXor.bridge_cost (h₁.gates e) (h₂.gates e)
  change _ ≤ (100000+20000*depth κ)*M
  rw [add_mul,mul_assoc 5000] at hr
  rw [add_mul,mul_assoc 5000] at he
  rw [add_mul,mul_assoc 20000]
  omega

def roomFee (F : MainSpace.Family τ) (z : ℕ) := 500000000000*(30+F.W)*z^13

theorem roomFee_poly (F : MainSpace.Family τ) : ElementarySize.IsPolynomial (roomFee F) :=
  (ElementarySize.const (500000000000*(30+F.W))).mul (ElementarySize.index.pow 13)

theorem cap_workspace (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) :
    cap n w (F.low hn hw).scratch ≤ (30+F.W)*n^2*(w+Nat.clog 2 n+1)^6 := by
  have h : (w+1)^2 ≤ (w+Nat.clog 2 n+1)^6 :=
    (Nat.pow_le_pow_left (show w+1 ≤ w+Nat.clog 2 n+1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 2≤6))
  unfold cap
  rw [add_mul,add_mul]
  apply Nat.add_le_add _ (F.room hn hw)
  rw [show 30*(w+1)^2*n*n = 30*n^2*(w+1)^2 by ring]
  exact Nat.mul_le_mul_left _ h

theorem program_width (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (hd : d≤p) :
    room F hn hp hk d ≤ n^2 * roomFee F (parameter n p κ) := by
  have h : Pay false (F.low hn (work_pos p κ d)) (F.low hn (work_pos p κ d)).scratch :=
    ⟨le_rfl,fun e => by cases e⟩
  have hw : ShearGatesBudget.work p κ d + Nat.clog 2 n+1 ≤ 10*parameter n p κ ^ 2 := by
    have := ShearGatesBudget.work_bound (κ:=κ) (n:=n) hd
    omega
  apply (cap_program F hn hp hk d h).1.trans
  apply (Nat.mul_le_mul (factor_bound n p κ) (cap_workspace F hn (work_pos p κ d))).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 6))).trans
  unfold roomFee
  exact le_of_eq (by ring)

def programFee (F : MainSpace.Family τ) := 500000000000 * (30 + (F.W:ℝ) + F.K)

theorem programFee_pos (F : MainSpace.Family τ) : 0 < programFee F := by
  have := F.pos
  unfold programFee
  positivity

theorem cap_estimate (F : MainSpace.Family τ) (hτ : Rank.omega < τ) (hn : 0<n) (hw : 0<w)
    (ht : (t:ℝ) ≤ F.K*(n:ℝ)^τ*((w:ℝ)+(Nat.clog 2 n:ℝ)+1)^6) :
    (cap n w ((F.low hn hw).scratch+t):ℝ) ≤
      (30+(F.W:ℝ)+F.K)*(n:ℝ)^τ*((w:ℝ)+(Nat.clog 2 n:ℝ)+1)^6 := by
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h₂ : (n:ℝ)^2 ≤ (n:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith [Rank.two_le_omega])
  rw [show cap n w ((F.low hn hw).scratch+t) = cap n w (F.low hn hw).scratch+t by simp only [cap,add_assoc],
    Nat.cast_add,add_mul (30+(F.W:ℝ)) F.K,add_mul]
  apply add_le_add _ ht
  have hs := (Nat.cast_le (α:=ℝ)).mpr (cap_workspace F hn hw)
  push_cast at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity))

theorem program_cost (F : MainSpace.Family τ) (hτ : Rank.omega < τ) (hn : 0<n) (hp : 0<p)
    (hk : 2≤κ) (hd : d≤p) :
    ((room F hn hp hk d + (program F hn hp hk d).length:ℕ):ℝ) ≤
      ShearEndBudget.bound (programFee F) τ n p κ := by
  obtain ⟨t,hq,hb⟩ := F.bound hn (work_pos p κ d)
  have h : Pay true (F.low hn (work_pos p κ d)) ((F.low hn (work_pos p κ d)).scratch+t) :=
    ⟨Nat.le_add_right ..,fun _ => MainXor.Bound.mono hq (Nat.le_add_left ..)⟩
  have h₀ := F.pos
  have ht : 1 ≤ (parameter n p κ:ℝ) := by
    exact_mod_cast (show 1 ≤ parameter n p κ by unfold parameter; omega)
  have h₁ : (factor κ:ℝ) ≤ 500000*(parameter n p κ:ℝ) := by
    exact_mod_cast factor_bound n p κ
  have h₂ : (ShearGatesBudget.work p κ d:ℝ)+(Nat.clog 2 n:ℝ)+1 ≤ 10*(parameter n p κ:ℝ)^2 := by
    exact_mod_cast (show ShearGatesBudget.work p κ d+Nat.clog 2 n+1 ≤ 10*parameter n p κ^2 by
      have := ShearGatesBudget.work_bound (κ:=κ) (n:=n) hd
      omega)
  apply (Nat.cast_le.mpr ((cap_program F hn hp hk d h).2 rfl)).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul h₁ (cap_estimate F hτ hn (work_pos p κ d) hb) (by positivity) (by positivity)).trans

  calc
    _ ≤ 500000*(parameter n p κ:ℝ) * ((30+(F.W:ℝ)+F.K)*(n:ℝ)^τ*(10*(parameter n p κ:ℝ)^2)^6) := by gcongr
    _ = programFee F * (n:ℝ)^τ * (parameter n p κ:ℝ)^13 := by unfold programFee; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 13≤22))
      (mul_nonneg (programFee_pos F).le (by positivity))

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Gate TM
section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_sub nat_lt)
open SmallEraseTM SmallUniform
open MainShear (span)
open MainSpace (Family)

open Control (place)
open MainHorner.Compact (room program)
open ShearGatesDecode (sandwich)
variable {τ : ℝ} {f u e l b : ℕ → ℕ}

theorem extra_fast (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) :
    Fast (fun z => extra F (hn z) (h₁ z) (hk z) (l z)) := by
  exact difference_fast (MainHorner.Compact.room_fast F hf hp hκ hd hn h₁ hk)
    (regSize_fast hf hp.binary hκ.binary)

theorem gate_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) (hb : Fast b) :
    Uniform parameters (fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => gate F (hn z) (h₁ z) (hk z) (l z) (b z)) := by
  have hc := MainHorner.Compact.program_print F hf hp hκ hd hn h₁ hk
  have hj := binary_k (fun z => program F (hn z) (h₁ z) (hk z) (l z))
  have hw := nplus (width_fast hf hp.binary hκ.binary hb) (extra_fast F hf hp hκ hd hn h₁ hk)
  have hu := (TMPlaceCore.fast_unsigned.comp hw).apply (u:=Prod.fst) hj
  have hq := nprod (fast_const 2) hκ.binary
  have hs := (hf.pair (hp.binary.pair (hq.pair (sum_fast hf hκ.binary hb)))).apply (u:=Prod.fst) hj
  exact uniform_place (u:=fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
    (a:=fun z => b z+B (modes (f z))) hc
    (fun z => programLayout (f z) (u z) (e z) (b z) _ (total F (hn z) (h₁ z) (hk z) (l z)))
    (fun z => (f z,u z,2*e z,SumWidth (f z) (e z) (b z))) position position_fast
    (fun z i => wire _ _) hu hs

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Space Low
section

/-! # Complete input and output handling for the compact product -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainSpace
open MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

variable (S : Scheme)

def init (k : ℕ) (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    BinaryMap (span n p + span n p) (size S.v w k + size S.v w k) :=
  let A := inlet n (S.v^k) (pos S.hv k) hp hw
  let h := Nat.mul_pos hn (Nat.mul_pos hn hp)
  (A.comp (BinaryMap.fst h (span n p))).pair (A.comp (BinaryMap.snd (span n p) h))

def initial (k w : ℕ) (X : Words n p) := start (cap S.v k) (S.v^k) w X

theorem init_run (k : ℕ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (x : Inputs n p) :
    ComputesBits (init S k hn hp hw) (join (table x.1) (table x.2))
      (join (frame (initial S k w x.1)) (frame (initial S k w x.2))) := by
  have h := Nat.mul_pos hn (Nat.mul_pos hn hp)
  have ht := (inlet_run (S.v^k) (pos S.hv k) hp hw x.1).comp
    (ComputesBits.fst h (table x.1) (table x.2))
  have hu := (inlet_run (S.v^k) (pos S.hv k) hp hw x.2).comp
    (ComputesBits.snd h (table x.1) (table x.2))
  exact ht.pair hu

def output (x : Inputs n p) :=
  product S.hv S.hR S.a S.b S.c (S.width n p) (S.depth n)
    (initial S (S.depth n) (S.width n p) x.1) (initial S (S.depth n) (S.width n p) x.2)

theorem exact_scaled (x : Inputs n p) (i j : Fin n) :
    output S x (clip (pos S.hv (S.depth n)) (addr (S.size n) 0 i.val j.val)) =
      BitVec.ofInt (S.width n p) ((S.d:ℤ)^(S.depth n) *
        (ModularProduct.signed x.1 * ModularProduct.signed x.2) i j) := by
  let emb := Fin.castLE (Nat.le_pow_clog S.rad n)
  change view (pos S.hv (S.depth n)) (S.size n) 0 (output S x) (emb i) (emb j) = _
  rw [output,view_product,initial,initial,start_view _ le_rfl,start_view _ le_rfl]
  exact ModularProduct.scaled_correct S.exact_mul S.rad (S.width n p) x i j

def low (hn : 0<n) (hp : 0<p) : MainXor.Map (span n p + span n p) (span n p) :=
  let k := S.depth n
  let hw := work_pos S.d k hp
  let finish := MainXor.Map.lift (outlet S.D k (S.size n) hn hp (pos S.hv k))
  (finish.comp (block S hw k)).comp (MainXor.Map.lift (init S k hn hp hw))

theorem low_run (hn : 0<n) (hp : 0<p) (x : Inputs n p) :
    MainXor.Computes (low S hn hp) (join (table x.1) (table x.2))
      (table (ShearGatesWords.lowProduct x)) := by
  rw [ShearGatesWords.lowProduct_signed]
  let k := S.depth n
  let hw := work_pos S.d k hp
  intro N a b c w
  exact MainXor.Computes.comp (MainXor.Computes.comp
    (MainXor.Computes.lift
      (outlet_run S.D k (S.size n) hn hp (pos S.hv k) _ _ (exact_scaled S x)))
    (block_run S hw (initial S k (S.width n p) x.1) (initial S k (S.width n p) x.2)))
    (MainXor.Computes.lift (init_run S k hn hp hw x)) w

theorem smaller (S : Scheme) (n : ℕ) : n^2 ≤ cap S.v (S.depth n) :=
  Nat.pow_le_pow_left (Nat.le_pow_clog S.rad n) 2

theorem init_fee (k : ℕ) (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    (init S k hn hp hw).count = 4*cap S.v k := by
  change 0+2*cap S.v k+(0+2*cap S.v k)=_
  ring

theorem low_room_raw (hn : 0<n) (hp : 0<p) :
    (low S hn hp).scratch ≤ 1024*(S.R+1)^2*(S.width n p+1)^2 * cap S.v (S.depth n) := by
  let k := S.depth n
  let hw := work_pos S.d k hp
  change size S.v (S.width n p) k + size S.v (S.width n p) k +
    max (init S k hn hp hw).count (size S.v (S.width n p) k +
       max (block S hw k).scratch ((restore S.D k hp).count*n*n)) ≤ _
  rw [init_fee,block_room,restore_count]
  exact total_room (smaller S n) (atom_bound .times hw)

def total (hn : 0<n) (hp : 0<p) :=
  let k := S.depth n
  let hw := work_pos S.d k hp
  2*(12*(init S k hn hp hw).count + (size S.v (S.width n p) k + size S.v (S.width n p) k)) +
    (2*gate S.v S.R (S.width n p) k + (12*((restore S.D k hp).count*n*n) + span n p))

theorem low_bound (hn : 0<n) (hp : 0<p) : MainXor.Bound (low S hn hp) (total S hn hp) := by
  let k := S.depth n
  let hw := work_pos S.d k hp
  intro N a b c w
  exact MainXor.Bound.comp (MainXor.Bound.comp
    (MainXor.Bound.lift (outlet S.D k (S.size n) hn hp (pos S.hv k)))
    (block_bound S hw k)) (MainXor.Bound.lift (init S k hn hp hw)) w

theorem total_bound (hn : 0<n) (hp : 0<p) :
    total S hn hp ≤ 65536*(S.R+1)^2*(S.width n p+1)^2 *
        Rank.arithmetic S.v (2*S.R) (S.v^2+2) (S.depth n) := by
  simp only [total]
  rw [init_fee,restore_count]
  exact total_cost S.capacity (smaller S n)
    (atom_bound .times (work_pos S.d (S.depth n) hp)) (Nat.le_add_right p _)

end FourierSchur.MainSpace

end
end

-- Main Horner Compact Budget
section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model ElementarySize
open MainSpace (Family)
open MainHorner.Compact (room program program_cost programFee)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)

variable {n p d κ t : ℕ} {τ : ℝ} {P : ℕ → ℕ}

def toll (F : Family τ) (P : ℕ → ℕ) (z : ℕ) :=
  2*(z+2*P z)+⌈programFee F⌉₊*z^22

theorem toll_poly (F : Family τ) (hP : IsPolynomial P) : IsPolynomial (toll F P) :=
  ((const 2).mul (ElementarySize.index.add ((const 2).mul hP))).add
    ((const ⌈programFee F⌉₊).mul (ElementarySize.index.pow 22))

theorem sweep_eq (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ)
    (d : ℕ) (J : Circuit (SumWidth n κ t)) :
    widthAll n p κ t + extra F hn hp hk d + (sweep F hn hp hk d J).length =
      B (modes n) + (t+2*J.length) + (room F hn hp hk d + (program F hn hp hk d).length) := by
  rw [sweep_length]
  conv_rhs =>
    arg 2
    arg 1
    rw [← total F hn hp hk d,← width_eq]
  unfold widthAll SumWidth
  ring

theorem sweep_cost (F : Family τ) (hτ : Rank.omega<τ) (hP : IsPolynomial P)
    (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (hd : d≤p) (hv : bits (modes n) ≤ κ+1)
    (J : Circuit (SumWidth n κ t)) (hc : t+J.length ≤ modes n*P κ) :
    ((widthAll n p κ t + extra F hn hp hk d + (sweep F hn hp hk d J).length:ℕ):ℝ) ≤
      (n:ℝ)^τ * (toll F P (parameter n p κ):ℝ) := by
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h₂ : (n:ℝ)^2 ≤ (n:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith [Rank.two_le_omega])
  rw [sweep_eq,Nat.cast_add]
  apply (add_le_add (Nat.cast_le.mpr (charge (p:=p) hP hv hc))
    (program_cost F hτ hn hp hk hd)).trans
  unfold toll modes ShearEndBudget.bound
  push_cast
  calc
    _ ≤ 2*(n:ℝ)^τ * ((parameter n p κ:ℝ)+2*P (parameter n p κ)) +
        (⌈programFee F⌉₊:ℝ)*(n:ℝ)^τ*(parameter n p κ:ℝ)^22 := by
      have he := Nat.le_ceil (programFee F)
      gcongr
    _ = _ := by ring

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Horner Compact Printed
section

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform
open MainSpace (Family)
open MainHorner.Compact (room program)
open ShearGatesDecode (sandwich)
variable {τ : ℝ} {f u e l b : ℕ → ℕ}

theorem sweep_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) (hb : Fast b)
    {J : ∀ z, Circuit (SumWidth (f z) (e z) (b z))}
    (hj : Uniform parameters (fun z => SumWidth (f z) (e z) (b z)) J) :
    Uniform parameters (fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => sweep F (hn z) (h₁ z) (hk z) (l z) (J z)) := by
  have hw := width_fast hf hp.binary hκ.binary hb
  have hx := extra_fast F hf hp hκ hd hn h₁ hk
  have hc := uniform_flat hj (fun z => controlWidth (f z) (u z)) hw
  have ht := uniform_flat hc (fun z => extra F (hn z) (h₁ z) (hk z) (l z)) (nplus hw hx)
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append ht (gate_print F hf hp hκ hd hn h₁ hk hb))
    (TMAdjoint.uniform_dagger ht)

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Space Print
section

/-! # Parameters and literal printers for the reusable blocks -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainSpace
open MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

variable (S : Scheme)

theorem cap_fast (v : ℕ) (hl : Small l) : Fast (fun q => cap v (l q)) :=
  npow (power_fast (fast_const v) hl) 2

theorem size_fast (v : ℕ) (hg : Fast g) (hl : Small l) :
    Fast (fun q => size v (g q) (l q)) :=
  nprod (cap_fast v hl) hg

theorem room_fast (R : ℕ) (hg : Fast g) (hf : Fast f) :
    Fast (fun q => room R (g q) (f q)) :=
  nprod (nprod (fast_const (512*(R+1)^2)) (npow (nplus hg (fast_const 1)) 2)) hf

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem prep_fast (v R : ℕ) (hg : Fast g) (hl : Small l) :
    Fast (fun q => prep v R (g q) (cap v (l q))) := by
  have hz := nprod (fast_const R) (size_fast v hg hl)
  have hu := room_fast R hg (nprod (fast_const (v^2)) (cap_fast v hl))
  unfold prep
  exact nat_sub.comp (hu.pair (nplus hz hz))

theorem offset_fast (hg : Fast g) (hl : Small l) :
    Fast (fun q => MainXor.Stack.off (size S.v) S.R (g q) (l q)) := by
  have hp := nat_sub.comp ((cap_fast S.v hl).pair (fast_const 1))
  have ha := TMDiv.nat_div.comp (hp.pair (fast_const (S.v^2-1)))
  have he (q : ℕ) : MainXor.Stack.off (size S.v) S.R (g q) (l q) =
      (cap S.v (l q)-1)/(S.v^2-1) * ((3*S.R+2)*g q) :=
    offset_exact S.rad _ _ _
  simp_rw [he]
  exact nprod ha (nprod (fast_const (3*S.R+2)) hg)

theorem block_scratch (hg : Fast g) (hl : Small l) (hw : ∀ q, 0<g q) :
    Fast (fun q => (block S (hw q) (l q)).scratch) := by
  simp_rw [block_room]
  exact room_fast S.R hg (cap_fast S.v hl)

theorem pick_print (hg : Fast g) (hl : Small l) (hw : ∀ q, 0<g q)
    {r : ℕ → Fin S.R} (hr : Fast (fun q => (r q).val)) :
    MainXor.Printed (fun q => pick S (hw q) (l q) (r q)) := by
  have hi := size_fast S.v hg hl
  have hn := fun q => Nat.mul_pos (pos S.hv (l q)) (hw q)
  have hM := nprod (fast_const S.R) hi
  have hpos := fun q => Nat.mul_pos S.hR (hn q)
  have he := WordPrinted.entry (i:=r) (fast_const S.R) hi hn hr
  exact MainXor.Printed.lift ((he.comp (WordPrinted.fst hM hM hpos)).pair
    (he.comp (WordPrinted.snd hM hM hpos)))

theorem base_print (hg : Fast g) (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => base S (hw q)) := by
  have h := size_fast S.v hg (Small.const 0)
  refine MainXor.Printed.lift ⟨nplus h h,h,?_⟩
  exact (point_print (fast_const (cap S.v 0)) hg (fun _ => pos S.hv 0) hw).pad
    (room_fast S.R hg (fast_const 1)) (fun q => leaf_fee S (hw q))

theorem enter_print (a : Fin S.R → ZMat S.v) (hg : Small g) (hl : Small l)
    (hw : ∀ q, 0<g q) :
    WordPrinted (fun q => enter S.hv S.hR a (hw q) (l q)) := by
  have hx := TMPair.unpair.fst
  have hf := cap_fast S.v (hl.add (Small.const 1))
  have hm := nprod (fast_const S.R) (cap_fast S.v hl)
  have hz := power_fast (fast_const S.v) hl
  have ht := feed_print (D:=fun q => branch S.hR a (S.v^l q)) hf hm hg
    (fun q => pos S.hv (l q+1)) (fun q => Nat.mul_pos S.hR (pos S.hv (l q))) hw
    (branch_fast S.hR a (hz.comp hx) TMPair.unpair.snd)
  have hi := nprod hf hg.binary
  exact ⟨hi,nprod (fast_const S.R) (size_fast S.v hg.binary hl),
    (group_print S.hR (fun q => pos S.hv (l q)) hw).comp ht hi (nprod hm hg.binary)⟩

theorem pre_print (hg : Small g) (hl : Small l) (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => pre S (hw q) (l q)) := by
  have hi := size_fast S.v hg.binary (hl.add (Small.const 1))
  have hn := fun q => Nat.mul_pos (pos S.hv (l q+1)) (hw q)
  have ht := ((enter_print S S.a hg hl hw).comp (WordPrinted.fst hi hi hn)).pair
    ((enter_print S S.b hg hl hw).comp (WordPrinted.snd hi hi hn))
  exact MainXor.Printed.lift (ht.pad (prep_fast S.v S.R hg.binary hl)
    (fun q => start_fee S (hw q) (l q)))

theorem post_print (hg : Small g) (hl : Small l) (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => post S (hw q) (l q)) := by
  have hx := TMPair.unpair.fst
  have hf := cap_fast S.v (hl.add (Small.const 1))
  have hm := nprod (fast_const S.R) (cap_fast S.v hl)
  have hz := power_fast (fast_const S.v) hl
  have ht := feed_print (D:=fun q => collect S.hv S.c (S.v^l q)) hm hf hg
    (fun q => Nat.mul_pos S.hR (pos S.hv (l q))) (fun q => pos S.hv (l q+1)) hw
    (collect_fast S.hv S.c (hz.comp hx) TMPair.unpair.snd)
  have hi := nprod (fast_const S.R) (size_fast S.v hg.binary hl)
  exact MainXor.Printed.lift ⟨hi,nprod hf hg.binary,
    ht.comp (ungroup_print S.hR (fun q => pos S.hv (l q)) hw) hi (nprod hm hg.binary)⟩

theorem init_print (hl : Small l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hn : ∀ q, 0<f q) (hp : ∀ q, 0<e q) (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => MainXor.Map.lift (init S (l q) (hn q) (hp q) (hw q))) := by
  have hi := cap_fast S.v hl
  have ht := inlet_print hf (power_fast (fast_const S.v) hl) hi he hg
    (fun q => pos S.hv (l q)) hp hw
  have hh := span_fast hf he
  have hz := fun q => Nat.mul_pos (hn q) (Nat.mul_pos (hn q) (hp q))
  have ha := nplus hh hh
  have hb := nprod hi hg
  have hd := (ht.comp (BinaryPrinted.fst hz _) ha hh).pair
    (ht.comp (BinaryPrinted.snd hh hz) ha hh) ha hb
  exact MainXor.Printed.lift ⟨ha,nplus hb hb,hd⟩

theorem outlet_machine (hf : Fast f) (he : Small e) (hn : ∀ q, 0<f q) (hp : ∀ q, 0<e q) :
    MainXor.Printed (fun q => MainXor.Map.lift (outlet S.D (S.depth (f q)) (S.size (f q))
      (hn q) (hp q) (pos S.hv (S.depth (f q))))) := by
  have hl := (log_small S.rad).comp hf
  have hw := work_small S.d hl he
  have hi := cap_fast S.v hl
  have hz := power_fast (fast_const S.v) hl
  have hd := outlet_print S.D hl he hp hz hi (fun q => pos S.hv (S.depth (f q))) hf hn
  exact MainXor.Printed.lift ⟨nprod hi hw.binary,span_fast hf he.binary,hd⟩

end FourierSchur.MainSpace

end
end
