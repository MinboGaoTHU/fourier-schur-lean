import FourierSchur.Foundations.MatrixMultiplication
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.SchurTransform.MultisetShuffles
import Mathlib.Data.List.Dedup
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.Hecke.InitialState
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.AlphabetCircuits.GridSurround
import Mathlib.Algebra.Order.Floor.Semifield

-- Main Space Ledger
section

/-! # Simultaneous space and gate budgets for a reversible bilinear step -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.MainSpace

variable {v R k w T t n : ℕ}

/-- Capacity of one bank. -/
abbrev cells (v k : ℕ) := (v^k)^2

/-- Width of all live temporary registers in a call of height k. -/
def room (R w n : ℕ) := 512*(R+1)^2*(w+1)^2*n

/-- Preprocessing can occupy the part of the frame not dedicated to its output. -/
def prep (v R w n : ℕ) := room R w (v^2*n) - (R*(n*w)+R*(n*w))

theorem cells_succ (v k : ℕ) : cells v (k+1) = v^2*cells v k := by
  rw [cells, cells, pow_succ' v k,mul_pow]

theorem room_up (h : 2 ≤ v) (R w n : ℕ) :
    4*room R w n ≤ room R w (v^2*n) := by
  have h4 : 4 ≤ v^2 := by nlinarith
  calc
    _ = room R w (4*n) := by unfold room;ring
    _ ≤ _ := by unfold room;gcongr

theorem room_word (R w n : ℕ) :
    R*(n*w)+R*(n*w)+R*(n*w)+(n*w+n*w) ≤ room R w n := by
  unfold room
  ring_nf
  omega

theorem prep_room (hv : 2≤v) (R w n : ℕ) :
    R*(n*w)+R*(n*w)+prep v R w n = room R w (v^2*n) := by
  have := room_word R w n
  have := room_up hv R w n
  unfold prep
  omega

theorem prep_bound (hv : 2 ≤ v) (hc : v^2 ≤ R) (w n : ℕ) :
    2*((2+v^2*(2+52*(w+1)^2))*(R*n)) ≤ prep v R w n := by
  have h : 2*((2+v^2*(2+52*(w+1)^2))*(R*n)) ≤ room R w n := by
    refine le_trans (b:=2*((2+R*(2+52*(w+1)^2))*(R*n))) (by gcongr) ?_
    unfold room
    ring_nf
    omega
  have := prep_room hv R w n
  have := room_up hv R w n
  have := room_word R w n
  omega

theorem post_bound (hc : v^2 ≤ R) (w n : ℕ) :
    (2+R*(2+52*(w+1)^2))*(v^2*n) ≤ room R w n := by
  refine le_trans (b:=(2+R*(2+52*(w+1)^2))*(R*n)) (by gcongr) ?_
  unfold room
  ring_nf
  omega

theorem reusable (hv : 2 ≤ v) (ht : t ≤ room R w n) :
    R*(n*w)+R*(n*w) + max (prep v R w n)
      (R*(n*w) + max ((n*w+n*w) + max 0 (room R w n)) t) =
      room R w (v^2*n) := by
  have := prep_room hv R w n
  have := room_up hv R w n
  have := room_word R w n
  omega

theorem base_bound (R w : ℕ) : 26*(w+1)^2 ≤ room R w 1 := by
  unfold room
  ring_nf
  omega

/-- Length including both evaluation and erasure of each child. -/
def gate (v R w k : ℕ) :=
  (16384*(R+1)^2*(w+1)^2) * Rank.arithmetic v (2*R) (v^2+2) k

theorem gate_zero (v R w : ℕ) : 12*room R w 1+w ≤ gate v R w 0 := by
  unfold gate room
  rw [Rank.arithmetic]
  ring_nf
  omega

theorem gate_step (ht : t ≤ room R w (cells v k)) :
    2*(12*prep v R w (cells v k)+(R*(cells v k*w)+R*(cells v k*w))) +
      (2*(R*(2*(12*0+(cells v k*w+cells v k*w)) + gate v R w k))+
      (12*t + cells v (k+1)*w)) ≤ gate v R w (k+1) := by
  have hp : prep v R w (cells v k) ≤ room R w (v^2*cells v k) := Nat.sub_le ..
  rw [cells_succ]
  unfold gate
  rw [Rank.arithmetic,pow_right_comm v 2 k]
  change _ ≤ _ * (_ + _ * cells v k)
  refine le_trans (b:=
    2*(12*room R w (v^2*cells v k)+(R*(cells v k*w)+R*(cells v k*w))) +
      (2*(R*(2*(12*0+(cells v k*w+cells v k*w)) + gate v R w k))+
      (12*room R w (cells v k) + v^2*cells v k*w))) (by unfold gate;gcongr) ?_
  unfold gate room
  ring_nf
  omega

end FourierSchur.MainSpace

end
end

-- Main Space Rank
section

/-! # Tensor powers absorb the cost of uncomputing recursive products. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.MainSpace
open Rank

variable {v w R S : ℕ}

def blockForm (f : Mat v →ₗ[ℚ] ℚ) : Mat (v*w) →ₗ[ℚ] Mat w where
  toFun X := combine f (X.submatrix finProdFinEquiv finProdFinEquiv)
  map_add' X Y := by
    ext i j
    change f _ = f _ + f _
    rw [← map_add]
    rfl
  map_smul' a X := by
    ext i j
    change f _ = a • f _
    rw [← map_smul]
    rfl

theorem tensor (A : HasAlgorithm v R) (B : HasAlgorithm w S) :
    HasAlgorithm (v*w) (R*S) := by
  obtain ⟨fa,ga,ha,hA⟩ := A
  obtain ⟨fb,gb,hb,hB⟩ := B
  let e : Fin v × Fin w ≃ Fin (v*w) := finProdFinEquiv
  let d : Fin (R*S) ≃ Fin R × Fin S := finProdFinEquiv.symm
  let out (r : Fin R × Fin S) : Mat (v*w) := Matrix.of fun i j =>
    hb r.2 (e.symm i).2 (e.symm j).2 * ha r.1 (e.symm i).1 (e.symm j).1
  refine ⟨fun t => (fb (d t).2).comp (blockForm (fa (d t).1)),
    fun t => (gb (d t).2).comp (blockForm (ga (d t).1)), fun t => out (d t), ?_⟩
  intro X Y
  let term (r : Fin R × Fin S) :=
    (fb r.2 (blockForm (fa r.1) X) * gb r.2 (blockForm (ga r.1) Y)) • out r
  change X * Y = ∑ t, term (d t)
  rw [Equiv.sum_comp d term, Fintype.sum_prod_type]
  ext i j
  obtain ⟨⟨a,i⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩, rfl⟩ := e.surjective j
  have h := block_identity hA (X.submatrix e e) (Y.submatrix e e) i j
  rw [Matrix.submatrix_mul_equiv] at h
  simp_rw [hB] at h
  have H := congrArg (fun Z : Mat v => Z a b) h
  simp only [slices, Matrix.of_apply, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc] at H
  simp only [term, out, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    Equiv.symm_apply_apply, smul_eq_mul, mul_assoc]
  exact H

theorem tensor_power (A : HasAlgorithm v R) (l : ℕ) :
    HasAlgorithm (v^l) (R^l) := by
  induction l with
  | zero => simpa using schoolbook 1
  | succ l ih => rw [pow_succ, pow_succ]; exact tensor ih A

theorem blocked {τ : ℝ} (hτ : Rank.omega < τ) (d : ℕ) :
    ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧ ((d*R : ℕ) : ℝ) < (v : ℝ)^τ := by
  obtain ⟨v,R,hv,A,hg⟩ := exists_algorithm hτ
  have hR : 0 < (R:ℝ) := by
    have hp : 0 < v^2 := by positivity
    exact_mod_cast hp.trans_le (square_le_rank A)
  have hg' : 1 < (v:ℝ)^τ / R := (one_lt_div hR).mpr hg
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt ((d:ℝ)+1) hg'
  have hl' : 1 ≤ l := by
    by_contra! hl'
    rw [show l = 0 by omega,pow_zero] at hl
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨v^l,R^l,hv.trans (Nat.le_self_pow (by omega) v),tensor_power A l,?_⟩
  rw [div_pow] at hl
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg v)]
  exact (lt_div_iff₀ (pow_pos hR l)).mp (lt_trans (lt_add_one _) hl)

theorem padded {τ : ℝ} (hτ : Rank.omega < τ) (d : ℕ) (hd : 0 < d) :
    ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧
      ∀ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
        (arithmetic v (d*R) c (Nat.clog v n) : ℝ) ≤ C * (n:ℝ)^τ := by
  obtain ⟨v,R,hv,A,hr⟩ := blocked hτ d
  have hs : v ^ 2 ≤ d*R := (square_le_rank A).trans (Nat.le_mul_of_pos_left R hd)
  refine ⟨v,R,hv,A,?_⟩
  intro c
  have hg : 0 < (v:ℝ)^τ - ↑(d*R) := sub_pos.mpr hr
  have hv0 : 0 < (v:ℝ) := by exact_mod_cast show 0 < v by omega
  have ht : 0 ≤ τ := by linarith [two_le_omega]
  let C := 1 + (c : ℝ) / ((v:ℝ)^τ - ↑(d*R))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C * (v:ℝ)^τ, by positivity, ?_⟩
  intro n hn
  have hp : (v:ℝ) ^ Nat.clog v n ≤ (v:ℝ) * n := by
    exact_mod_cast (padding hv hn).2
  refine (geometric_bound hs hr c _).trans ?_
  rw [Real.rpow_pow_comm hv0.le, mul_assoc, ← Real.mul_rpow hv0.le (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hp ht) hC.le
end FourierSchur.MainSpace

end
end

-- Main Tensor Rank Three
section

/-! A strict cubic cap lets the physical implementation choose an exponent
at most three even when the requested exponent exceeds three. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.MainTensor
open Rank (Mat HasAlgorithm)

theorem rank_seven : HasAlgorithm 2 7 := by
  let x : Fin 2 → Fin 2 → Mat 2 →ₗ[ℚ] ℚ := Matrix.entryLinearMap ℚ ℚ
  refine ⟨![x 0 0 + x 1 1, x 1 0 + x 1 1, x 0 0, x 1 1, x 0 0 + x 0 1,
      x 1 0 - x 0 0, x 0 1 - x 1 1],
    ![x 0 0 + x 1 1, x 0 0, x 0 1 - x 1 1, x 1 0 - x 0 0, x 1 1,
      x 0 0 + x 0 1, x 1 0 + x 1 1],
    ![!![1,0;0,1], !![0,0;1,-1], !![0,1;0,1], !![1,0;1,0],
      !![-1,1;0,0], !![0,0;0,1], !![1,0;0,0]], ?_⟩
  intro A B
  have entry (i j : Fin 2) (M : Mat 2) : x i j M = M i j := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entry, Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem cubic_cap : Rank.omega < 3 := by
  refine Rank.omega_lt_of_algorithm (v:=2) le_rfl rank_seven ?_
  norm_num

theorem dispatch_exponent {τ : ℝ} (hτ : Rank.omega < τ) : Rank.omega < min τ 3 :=
  lt_min hτ cubic_cap

end FourierSchur.MainTensor

end
end

-- Main Space Charge
section

/-! # Padded product and final truncation costs -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.MainSpace

variable {v R M k w T t n p : ℕ}

theorem cells_cost (hc : v^2≤R) (k : ℕ) :
    cells v k ≤ Rank.arithmetic v (2*R) (v^2+2) k := by
  induction k with
  | zero => simp [cells,Rank.arithmetic]
  | succ k ih =>
    rw [cells_succ,Rank.arithmetic]
    exact (Nat.mul_le_mul (show v^2 ≤ 2*R by omega) ih).trans (Nat.le_add_right ..)

theorem total_room {R : ℕ} (hn : n^2≤M) (ht : t≤26*(w+1)^2) :
    M*w + M*w + max (4*M) (M*w + max (room R w M) ((2+t)*n*n)) ≤
      1024*(R+1)^2*(w+1)^2*M := by
  have h : (2+t)*n*n ≤ (2+26*(w+1)^2)*M := by
    rw [Nat.mul_assoc (2+t),←pow_two]
    gcongr
  have hu : (2+26*(w+1)^2)*M ≤ room R w M := by
    unfold room
    ring_nf
    omega
  have hb : 4*M ≤ room R w M := by unfold room;ring_nf;omega
  rw [max_eq_left (h.trans hu),max_eq_right (by omega : 4*M ≤ M*w + room R w M)]
  unfold room
  ring_nf
  omega

theorem total_cost (hc : v^2≤R) (hn : n^2 ≤ cells v k) (ht : t≤26*(w+1)^2) (hp : p≤w) :
    2*(12*(4*cells v k)+(cells v k*w+cells v k*w)) +
      (2*gate v R w k+(12*((2+t)*n*n)+n*(n*p))) ≤
      65536*(R+1)^2*(w+1)^2 * Rank.arithmetic v (2*R) (v^2+2) k := by
  let A := Rank.arithmetic v (2*R) (v^2+2) k
  have hm : cells v k ≤ A := cells_cost hc k
  have ha : n^2 ≤ A := hn.trans hm
  rw [Nat.mul_assoc (2+t),←pow_two,←Nat.mul_assoc n n,←pow_two]
  refine le_trans (b:=2*(12*(4*A)+(A*w+A*w)) +
    (2*gate v R w k+(12*((2+26*(w+1)^2)*A)+A*w))) (by gcongr) ?_
  unfold gate A
  ring_nf
  omega

theorem offset_exact (hv : 2≤v) (R w k : ℕ) :
    ∑ i ∈ Finset.range k, (R*(cells v i*w)+R*(cells v i*w)+R*(cells v i*w) +
        (cells v i*w+cells v i*w)) =
      (cells v k - 1) / (v^2 - 1) * ((3*R+2)*w) := by
  have h4 : 4≤v^2 := by nlinarith
  have hv' : 0<v^2-1 := by omega
  have he (l : ℕ) : (cells v l-1)/(v^2-1) = ∑ i ∈ Finset.range l, cells v i := by
    have H : cells v l = (v^2-1) * (∑ i ∈ Finset.range l, cells v i) + 1 := by
      induction l with
      | zero => simp [cells]
      | succ l ih =>
        rw [Finset.sum_range_succ,cells_succ]
        have hr := Nat.sub_add_cancel (show 1 ≤ v^2 by omega)
        calc
          _ = (v^2-1+1)*cells v l := by rw [hr]
          _ = _ := by rw [ih]; ring
    rw [H,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hv']
  rw [he,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end FourierSchur.MainSpace

end
end

-- Main Space Scale
section

/-! Closed forms for the depth, retained matrix banks and reversible
two-pass arithmetic count. The constants depend only on the fixed
bilinear scheme. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.MainSpace.Scale
variable {v n w R d p t : ℕ} {τ : ℝ}

def factor (R d : ℕ) := 65536*(R+1)^2*(d+1)^2

theorem precision (hv : 2 ≤ v) (n p d : ℕ) :
    p+d*Nat.clog v n + 1 ≤ (d+1)*(p+Nat.clog 2 n+1) := by
  have ht : Nat.clog v n ≤ Nat.clog 2 n := Nat.clog_anti_left (by decide) hv
  nlinarith [Nat.mul_le_mul_left d ht]

theorem rate (hv : 2 ≤ v) (n p d R : ℕ) :
    65536*(R+1)^2*(p+d*Nat.clog v n+1)^2 ≤ factor R d * (p+Nat.clog 2 n+1)^6 := by
  have h : 1 ≤ p+Nat.clog 2 n+1 := Nat.succ_pos _
  calc
    _ ≤ 65536*(R+1)^2*((d+1)*(p+Nat.clog 2 n+1))^2 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (precision hv n p d) 2)
    _ = factor R d * (p+Nat.clog 2 n+1)^2 := by unfold factor;ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))

theorem storage (hv : 2 ≤ v) (hn : 0<n) {t : ℕ}
    (ht : t ≤ 1024*(R+1)^2*(p+d*Nat.clog v n+1)^2*(v^Nat.clog v n)^2) :
    t ≤ (factor R d * v^2)*n^2*(p+Nat.clog 2 n+1)^6 := by
  have ha : (v^Nat.clog v n)^2 ≤ (v*n)^2 :=
    Nat.pow_le_pow_left (Rank.padding hv hn).2 _
  apply ht.trans
  calc
    _ ≤ 65536*(R+1)^2*(p+d*Nat.clog v n+1)^2 * (v^Nat.clog v n)^2 := by
      gcongr
      decide
    _ ≤ factor R d*(p+Nat.clog 2 n+1)^6 * (v*n)^2 :=
      Nat.mul_le_mul (rate hv n p d R) ha
    _ = _ := by ring

theorem time (hv : 2 ≤ v) (hR : v^2 ≤ R) (d : ℕ) (hτ : Rank.omega < τ)
    (hr : ((2*R : ℕ):ℝ) < (v:ℝ)^τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n p t : ℕ}, 0<n →
      t ≤ 65536*(R+1)^2*(p+d*Nat.clog v n+1)^2 *
        Rank.arithmetic v (2*R) (v^2+2) (Nat.clog v n) →
      (t:ℝ) ≤ K*(n:ℝ)^τ*((p:ℝ)+↑(Nat.clog 2 n)+1)^6 := by
  let c := v^2+2
  let C := 1 + (c:ℝ) / ((v:ℝ)^τ - ↑(2*R:ℕ))
  have hg : 0 < (v:ℝ)^τ - ↑(2*R:ℕ) := sub_pos.mpr hr
  have hv0 : 0 < (v:ℝ) := by exact_mod_cast show 0 < v by omega
  have hC : 0<C := by unfold C; positivity
  have ht : 0≤τ := by linarith [Rank.two_le_omega]
  have hrate : 0<factor R d := by unfold factor; positivity
  refine ⟨(factor R d:ℝ) * (C*(v:ℝ)^τ),by positivity,?_⟩
  intro n p t hn h
  let A := Rank.arithmetic v (2*R) c (Nat.clog v n)
  have hu : (A:ℝ) ≤ (C*(v:ℝ)^τ)*(n:ℝ)^τ := by
    have hs : v^2 ≤ 2*R := hR.trans (by omega)
    have he : (v:ℝ) ^ Nat.clog v n ≤ (v:ℝ) * n := by
      exact_mod_cast (Rank.padding hv hn).2
    refine (Rank.geometric_bound hs hr c _).trans ?_
    rw [Real.rpow_pow_comm hv0.le, mul_assoc, ← Real.mul_rpow hv0.le (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) he ht) hC.le
  have hb : t ≤ factor R d * (p+Nat.clog 2 n+1)^6 * A :=
    h.trans (Nat.mul_le_mul_right _ (rate hv n p d R))
  have hh := (Nat.cast_le (α:=ℝ)).mpr hb
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (factor R d:ℝ)*((p:ℝ)+↑(Nat.clog 2 n)+1)^6 by positivity)).trans ?_)
  exact le_of_eq (by ring)

end FourierSchur.MainSpace.Scale

end
end

-- Main Space Layout
section

/-! Regrouping a packed matrix bank changes only the dependent wire type.
In both directions the physical gate reads the identical bit address. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.MainSpace
open Model SchurCode
variable {R m w : ℕ}

theorem flatten_bit (r : Fin R) (i : Fin m) (j : Fin w) :
    (finProdFinEquiv (finProdFinEquiv (r,i),j)).val =
      (finProdFinEquiv (r,finProdFinEquiv (i,j))).val := by
  change j.val + w*(i.val + m*r.val) = j.val+w*i.val + m*w*r.val
  ring

theorem regroup (X : Fin (R*m) → Bits w) (i : Fin (R*(m*w))) :
    pack X ⟨i.val,by simpa only [Nat.mul_assoc] using i.isLt⟩ =
      pack (fun r => pack (fun j => X (finProdFinEquiv (r,j)))) i := by
  obtain ⟨⟨r,i⟩,rfl⟩ := (finProdFinEquiv : Fin R × Fin (m*w) ≃ Fin _).surjective i
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin m × Fin w ≃ Fin _).surjective i
  refine (congrArg (pack X) (Fin.ext (flatten_bit r i j).symm)).trans ?_
  simp only [pack_bit]

theorem unregroup (X : Fin R → Fin m → Bits w) (i : Fin (R*m*w)) :
    pack (fun r => pack (X r)) ⟨i.val,by simpa only [Nat.mul_assoc] using i.isLt⟩ =
      pack (fun j => X (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) i := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin (R*m) × Fin w ≃ Fin _).surjective i
  obtain ⟨⟨r,i⟩,rfl⟩ := (finProdFinEquiv : Fin R × Fin m ≃ Fin _).surjective i
  refine (congrArg (pack (fun r => pack (X r))) (Fin.ext (flatten_bit r i j))).trans ?_
  simp only [pack_bit,Equiv.symm_apply_apply]

end FourierSchur.MainSpace

end
end

-- Main Tensor Keys
section

/-! Capacity, precision and multiplicity of the actual tensor queries. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.MainTensor
open RecursionNode (tensorCalls)
open LabelConversion (digits)
variable {a d s v R : ℕ}

def target (a s v : ℕ) := 12 * (a^2 / max 1 s + 2) * 2^v

theorem target_large (a s v : ℕ) : 10 ≤ target a s v := by
  have h : 0 < 2^v := by positivity
  have hl : 2 ≤ a^2 / max 1 s + 2 := Nat.le_add_left ..
  exact ((by decide : 10 ≤ 12*2).trans (Nat.mul_le_mul_left 12 hl)).trans
    (Nat.le_mul_of_pos_right _ h)

def keys (a s v : ℕ) : List FourierSchur.Uniform.Instance :=
  (tensorCalls (max 1 s) a).map fun x => (x.1,x.2,3*target a s v)

theorem square_mem {x : ℕ × ℕ} (hx : x ∈ tensorCalls (max 1 s) a) : x.1 = x.2 := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
  unfold RecursionNode.fourierList at hi
  split at hi
  · contradiction
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hi
    rfl

theorem child_range (hi : (d,d) ∈ tensorCalls (max 1 s) a) :
    2 ≤ d ∧ d ≤ max 1 s ∧ d ≤ a^2 := by
  obtain ⟨i,hm,hh⟩ := List.mem_flatMap.mp hi
  by_cases hl : i ≤ 1
  · simp [RecursionNode.fourierList,hl] at hh
  rw [RecursionNode.fourierList,if_neg hl,List.mem_replicate] at hh
  have he : d = i := congrArg Prod.fst hh.2
  subst i
  exact ⟨by omega, RecursionNode.segment_fit (le_max_left 1 s) hm⟩

theorem target_digits (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) :
    digits (target a s v) ≤ 3*R + 6 := by
  have ha : a ≤ 2^R := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hm
  have ht := (Nat.div_le_self (a^2) (max 1 s)).trans (Nat.pow_le_pow_left ha 2)
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 12 (Nat.add_le_add_right ht 2))
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  refine (Nat.succ_le_succ hh).trans ?_
  rw [pow_add,mul_comm 3 R,pow_mul]
  have h : 1 ≤ 2^R := Nat.one_le_pow R 2 (by decide)
  have h' : 2^R ≤ (2^R)^3 := Nat.le_self_pow (by decide) _
  nlinarith only [h,h']

end FourierSchur.MainTensor

end
end

-- Main Install Sums
section

/-! List identities and quantitative bounds for the physical recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open QueryPhysical Recursion
open RecursionNode (residueCost segmentList segment_cover tensorCalls invoice tensorRows node_bill rows_bill sum_list_get)
open MainTensor (keys)
variable {p J X : ℝ} {m w k : ℕ}
def pair (x : FourierSchur.Uniform.Instance) := (x.1,x.2.1)

theorem repeated {R : Type} [Semiring R] (f : ℕ → R) (bs : List ℕ) :
    ((bs.flatMap (fun b => List.replicate 30 b)).map f).sum = 30*(bs.map f).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_replicate,
      List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons,mul_add]
    norm_num

theorem key_pairs (b s d : ℕ) : (keys b s d).map pair = tensorCalls (max 1 s) b := by
  unfold keys pair
  rw [List.map_map]
  exact List.map_id _

theorem residue_bound {b u R X t : ℕ} (hb : 2 ≤ b) (hp : 0 ≤ 2+p) (hu : u ≤ R)
    (ht : (t:ℝ) ≤ (((b^2/k:ℕ):ℝ)+2) * ((b:ℝ)^(2+p) * (X:ℝ))) :
    ((30 * (2*(u+1)+t):ℕ):ℝ) ≤ 30*residueCost p k b * ((2*(R+1+X):ℕ):ℝ) := by
  let q := ((b^2/k:ℕ):ℝ)
  let v := (b:ℝ)^(2+p)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hv : 1 ≤ v := Real.one_le_rpow hb' hp
  have h₁ : 2*((u:ℝ)+1) ≤ (q+1)*v*(2*((R:ℝ)+1)) :=
    (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hu) le_rfl) (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) hv))
  have h₂ : (t:ℝ) ≤ (q+1)*v*(2*(X:ℝ)) := by
    refine ht.trans ?_
    calc
      (q+2) * (v*(X:ℝ)) ≤ (2*(q+1)) * (v*(X:ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by unfold v; positivity)
      _ = _ := by ring
  rw [residueCost,(segment_cover _ _).1]
  push_cast
  change 30*(2*((u:ℝ)+1)+t) ≤ 30*((q+1)*v)*(2*((R:ℝ)+1+X))
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 30)).trans_eq
    (by ring)

theorem build_node (calls ts : List ℕ)
    (hc : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (hm : (squares ts:ℝ) ≤ (m:ℝ)*J)
    (hb : ∀ b ∈ ts, (b:ℝ) ≤ radius m w * J) :
    ∃ E : Node m w J, List.ofFn E.d = calls ∧ List.ofFn E.a = ts := by
  have h₁ : (∑ i, (calls.get i:ℝ)) ≤ (m:ℝ)/2 := by
    have he : ∑ i, calls.get i = calls.sum := by simp
    rw [← Nat.cast_sum,he,le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact_mod_cast hh
  have h₂ : (∑ i, (ts.get i:ℝ)^2) ≤ m*J := by
    have he : (∑ i, (ts.get i)^2) = squares ts := sum_list_get ts (· ^ 2)
    rw [← he] at hm
    exact_mod_cast hm
  have h₃ : ∀ i, (ts.get i:ℝ) ≤ radius m w * J := fun i => hb _ (List.get_mem _ i)
  exact ⟨⟨calls.length,calls.get,ts.length,ts.get,
    fun i => hc _ (List.get_mem _ i),h₁,h₂,h₃⟩,List.ofFn_get _,List.ofFn_get _⟩

theorem combine {b g c : ℝ} {f : ℕ → ℕ → ℝ} {ts calls : List ℕ}
    (E : Node m w J) (hd : List.ofFn E.d = calls) (ht : List.ofFn E.a = ts)
    (hj : b ≤ J) (hg : g ≤ m*J)
    (hc : c ≤ g + ((tensorRows (segmentSize (radius m w) X) ts).map
      (RecursionNode.reserve b p f)).sum) :
    c + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f := by
  rw [rows_bill] at hc
  have he : 0 ≤ (ts.map (residueCost p (segmentSize (radius m w) X))).sum := by
    refine List.sum_nonneg (fun z hz => ?_)
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    unfold residueCost
    positivity
  have hv := hc.trans (add_le_add hg (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj he)))
  rw [← node_bill E p X f hd ht,rows_bill]
  exact (add_le_add hv le_rfl).trans_eq (by ring)

end FourierSchur.MainInstall.Ticket

end
end

-- Main Tensor Unique
section

/-! Distinct labels in the actual gate stream. Each last occurrence is
detected by a terminal scan, in time polynomial in the tape length. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model.Generation Computability EffectiveLibraryBits EffectiveLibraryBinary TMList
open A2TM

theorem rowsLength : Fast (fun r : Rows ℕ => r.vals.length) := by
  have h : Small (fun r : Rows ℕ => r.vals.length) :=
    writes_length (e:=code) (xs:=fun r : Rows ℕ => r.vals) fast_id
  exact h.binary

def keep (xs : List ℕ) (j : ℕ) : List ℕ :=
  let v := xs[j]?.getD 0
  if ((xs.drop (j+1)).filter (fun u => decide (v = u))).length = 0 then [v] else []

theorem keep_head (x : ℕ) (xs : List ℕ) :
    keep (x::xs) 0 = if x ∈ xs then [] else [x] := by
  have he : (xs.filter (fun u => decide (x = u))).length = 0 ↔ x ∉ xs := by
    rw [List.length_eq_zero_iff]
    constructor
    · intro h hx
      have hh : x ∈ xs.filter (fun u => decide (x=u)) :=
        List.mem_filter.mpr ⟨hx,by simp⟩
      rw [h] at hh
      contradiction
    · intro h
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      obtain ⟨hi,hj⟩ := List.mem_filter.mp hu
      exact h ((of_decide_eq_true hj).symm ▸ hi)
  simp only [keep,List.getElem?_cons_zero,Option.getD_some,List.drop_succ_cons,
    List.drop_zero,he]
  split_ifs <;> simp_all

theorem keep_tail (x : ℕ) (xs : List ℕ) (i : ℕ) :
    keep (x::xs) (i+1) = keep xs i := by simp [keep]

theorem distinct (xs : List ℕ) :
    (List.range xs.length).flatMap (keep xs) = xs.dedup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,keep_head]
    have ht : (fun j => keep (x::xs) (Nat.succ j)) = keep xs :=
      funext (keep_tail x xs)
    change _ ++ (List.range xs.length).flatMap (fun j => keep (x::xs) (Nat.succ j)) = _
    rw [ht,ih]
    by_cases h : x ∈ xs
    · simp [h,List.dedup_cons_of_mem h]
    · simp [h,List.dedup_cons_of_notMem h]

def step (x : Rows ℕ × List Bool) : Rows ℕ := ⟨keep x.1.vals x.2.length⟩

theorem step_fast : Fast step := by
  have hs := fast_get (0:ℕ)
  have ht := fast_drop.comp ((fast_drop (β:=ℕ)).pair (fast_const [false]))
  have he := (TMSearch.fast_filter nat_eq).comp (hs.pair ht)
  have hk := nat_eq.comp ((rowsLength.comp he).pair (fast_const 0))
  have hb := hk.branch (fast_singleton.comp hs) (fast_const (Rows.mk []))
  simp only [List.length_cons,List.length_nil,List.drop_drop,decide_eq_true_eq] at hb
  have eq : step = (fun a : Rows ℕ × List Bool =>
      let v := a.1.vals[a.2.length]?.getD 0
      if ((a.1.vals.drop (a.2.length+1)).filter (fun u => decide (v = u))).length = 0
        then Rows.mk [v] else Rows.mk []) := by
    funext a
    dsimp only [step,keep]
    split <;> rfl
  rw [eq]
  exact hb

def unique (x : Rows ℕ) : Rows ℕ := ⟨x.vals.dedup⟩

theorem unique_fast : Fast unique := by
  have ht := (fast_flatMap step_fast).comp
    ((fast_id (α:=Rows ℕ)).pair (TMList.fast_range.comp fast_length))
  simp only [step,List.length_replicate,List.flatMap_map,distinct] at ht
  exact ht

end FourierSchur.MainTensor.Live

end
end

-- Main Xor Range
section

/-! # Uniform row families with polynomially affordable enumeration -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.MainXor
open SmallUniform
open Model BinaryQFT SmallCycleControl SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SKInput (Slot description)
open EffectiveLibraryScan (poly_id)
open EffectiveLibraryLoop (unary unary_length)
open Polynomial (eval_add eval_mul eval_ofNat eval_one)

variable {w : ℕ → ℕ} {C : ∀ i, Circuit (w i)}

theorem uniform_range_paid (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hk : Writes (charge parameters (rows D r)) (query parameters)
      (fun q => unary (r q.1)))
    (hD : Uniform parameters (fun z => w z.unpair.1) (indexed D)) :
    Uniform parameters w (rows D r) := by
  obtain ⟨S,hS,hu⟩ := SKInput.input (indexed D) hD
  let req := fun (q : ℕ × ℕ) j => description (S (Nat.pair q.1 j)) q.2
  let gen := fun q j => TMParse.rest (req q j)
  have ha := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => q.1) (g:=fun q => Ix.mk q.2)
    (binary_k (rows D r)) ((fast_id (α:=Ix × Ix)).snd.apply
      (u:=SmallEraseTM.input) (parse (rows D r)))
  have he : Writes (charge parameters (rows D r)) (query parameters)
      (fun q => (List.range (r q.1)).flatMap (gen q)) := by
    obtain ⟨P,hP⟩ := ha.output_bound
    obtain ⟨Q,hQ⟩ := hk.output_bound
    refine TMList.writes_flat_tabulate (k:=fun q => r q.1) (f:=gen) ha hk ?_
    let J := {t : (ℕ × ℕ) × ℕ // t.2 < r t.1.1}
    let a := fun t : J => ((t.val.1.1,Ix.mk t.val.1.2),Ix.mk t.val.2)
    let v := fun t : J => charge parameters (rows D r) t.val.1
    have hx : Writes v (fun t => code (a t)) (fun t => code (a t)) := by
      apply poly_id.apply (Q:=2*P+1+Q)
      intro t
      have hq := hQ t.val.1
      rw [unary_length] at hq
      change (EffectiveLibraryBits.pack (code (t.val.1.1,Ix.mk t.val.1.2))
        (unary t.val.2)).length ≤ _
      rw [TMList.pack_length,eval_add,eval_add,eval_mul,eval_ofNat,eval_one]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hP _)) _)
        ((unary_length t.val.2).le.trans (t.property.le.trans hq))
    have H := fast_id (α:=(ℕ × Ix) × Ix)
    have hi := (TMPair.pair.comp (H.fst.fst.pair (Small.of_fast H.snd).binary)).apply (u:=a) hx
    have hp := H.fst.snd.apply (u:=a) hx
    have hc : ∀ t : J, (indexed D (Nat.pair t.val.1.1 t.val.2)).length ≤ v t := by
      intro t
      have he := congrArg (fun u : ℕ × ℕ => (D u.1 u.2).length)
        (Nat.unpair_pair t.val.1.1 t.val.2)
      apply le_trans he.le
      unfold v EffectiveLibraryTime.charge
      exact (length_member (D t.val.1.1) (List.mem_range.mpr t.property)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hrow := TMRequestTable.row (params:=parameters) (C:=indexed D)
      (i:=fun t : J => Nat.pair t.val.1.1 t.val.2) (p:=fun t : J => t.val.1.2)
      S hu hi hp hc
    exact TMParse.rest_fast.apply (u:=fun t : J => req t.val.1 t.val.2) hrow
  have hs (q : ℕ × ℕ) (j : ℕ) : Stream q.2 (D q.1 j) (gen q j) := by
    have hstream (z : ℕ) : Stream q.2 (indexed D z) (TMParse.rest (description (S z) q.2)) := by
      rw [← hS z,description,TMParse.rest_unsigned]
      exact slot_stream (S z) q.2
    have hm (y : Tape) (u : ℕ × ℕ) (he : u = (q.1,j)) :
        Stream q.2 (D u.1 u.2) y → Stream q.2 (D q.1 j) y := by rw [he]; exact id
    exact hm _ _ (Nat.unpair_pair q.1 j) (hstream (Nat.pair q.1 j))
  have ht := (fast_unsigned.comp hw).apply (u:=Prod.fst) (binary_k (rows D r))
  apply (uniform_iff parameters (rows D r)).mpr
  refine ⟨_,ht.append he,?_⟩
  intro q
  obtain ⟨ts,h,he⟩ := stream_list (D q.1) (gen q) q.2 (hs q) (List.range (r q.1))
  exact ⟨ts,h,congrArg (fun x => unsigned (w q.1) ++ x) he⟩

theorem uniform_range_small (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hr : Small r)
    (hD : Uniform parameters (fun z => w z.unpair.1) (indexed D)) :
    Uniform parameters w (rows D r) := by
  unfold A2TM.Small at hr
  exact uniform_range_paid D hw (hr.apply (u:=Prod.fst) (binary_k (rows D r))) hD

theorem uniform_range_weak (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hr : Fast r) (t : ℕ) (hl : ∀ k, r k ≤ (1+(rows D r k).length)^t)
    (hD : Uniform parameters (fun z => w z.unpair.1) (indexed D)) :
    Uniform parameters w (rows D r) := by
  let C := rows D r
  have hn : Writes (charge parameters C) (query parameters) (fun q => unsigned (r q.1)) :=
    (fast_unsigned.comp hr).apply (u:=fun q : ℕ × ℕ => q.1) (binary_k C)
  refine uniform_range_paid D hw ?_ hD
  apply EffectiveLibraryArithmetic.decode (n:=fun q : ℕ × ℕ => r q.1) hn ((1+X)^t)
  intro q
  rw [Polynomial.eval_pow,eval_add,eval_one,eval_X,EffectiveLibraryTime.charge]
  exact (hl q.1).trans (Nat.pow_le_pow_left (Nat.add_le_add_left
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _) _)

end FourierSchur.MainXor

end
end

-- Main Xor Stack Order
section

/-! Depth-first traversal with a fixed radix. One row per leaf prints the
opening actions of newly visited frames, the leaf itself and the closing
actions of the exhausted frames. This is a list equality, before running
any gates or imposing a promise on their inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section
namespace FourierSchur.MainXor.Stack
variable {α : Type} {B k t x n : ℕ}

structure Words (α : Type) where
  before : ℕ → ℕ → ℕ → List α
  after : ℕ → ℕ → ℕ → List α
  leaf : ℕ → List α

namespace Words
variable (D : Words α)

def tree (B k x : ℕ) : List α :=
  Nat.rec (motive:=fun _ => ℕ → List α) D.leaf (fun h visit y =>
    (List.range B).flatMap fun r =>
      D.before h y r ++ visit (y*B+r) ++ D.after h y r) k x

theorem tree_zero (B x : ℕ) : D.tree B 0 x = D.leaf x := rfl

theorem tree_succ (B k x : ℕ) :
    D.tree B (k+1) x = (List.range B).flatMap (fun r =>
      D.before k x r ++ D.tree B k (x*B+r) ++ D.after k x r) := rfl

def enter (B t h : ℕ) : List α :=
  if t%B^h = 0 then D.before h (t/B^h/B) (t/B^h%B) else []

def leave (B t h : ℕ) : List α :=
  if t%B^h+1 = B^h then D.after h (t/B^h/B) (t/B^h%B) else []

def row (B k t : ℕ) :=
  (List.range k).reverse.flatMap (D.enter B t) ++ D.leaf t ++
    (List.range k).flatMap (D.leave B t)

theorem row_succ (B k t : ℕ) :
    D.row B (k+1) t = D.enter B t k ++ D.row B k t ++ D.leave B t k := by
  simp only [row,List.range_succ,List.reverse_append,List.reverse_singleton,
    List.flatMap_append,List.flatMap_singleton,List.append_assoc]

theorem grid (r n : ℕ) :
    List.range (r*n) = (List.range r).flatMap (fun i => (List.range n).map (i*n+·)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,List.range_add,ih,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem frame (a b : List α) (g : ℕ → List α) (hn : 0<n) :
    (List.range n).flatMap (fun i => (if i=0 then a else []) ++ g i ++
      if i+1=n then b else []) = a ++ (List.range n).flatMap g ++ b := by
  have hL (f : ℕ → List α) :
      (List.range n).flatMap (fun i => (if i=0 then a else []) ++ f i) =
      a ++ (List.range n).flatMap f := by
    rcases n with _|n
    · exact absurd hn (Nat.lt_irrefl _)
    simp [List.range_succ_eq_map,List.flatMap_map]
  have hR : (List.range n).flatMap (fun i => g i ++ if i+1=n then b else []) =
      (List.range n).flatMap g ++ b := by
    rcases n with _|n
    · exact absurd hn (Nat.lt_irrefl _)
    rw [List.range_succ,List.flatMap_append,List.flatMap_append]
    have he : (List.range n).flatMap (fun i => g i ++ if i+1=n+1 then b else []) =
        (List.range n).flatMap g := by
      apply List.flatMap_congr
      intro i hi
      have := List.mem_range.mp hi
      rw [if_neg (by omega),List.append_nil]
    rw [he]
    simp
  simp only [List.append_assoc]
  rw [hL,hR]

theorem align (hB : 0<B) (k x r i : ℕ) (hr : r<B) (hi : i<B^k) :
    D.row B (k+1) (x*B^(k+1)+(r*B^k+i)) =
      (if i=0 then D.before k x r else []) ++ D.row B k ((x*B+r)*B^k+i) ++
      if i+1=B^k then D.after k x r else [] := by
  have hp : 0<B^k := pow_pos hB _
  have he : x*B^(k+1)+(r*B^k+i) = (x*B+r)*B^k+i := by ring
  rw [he,row_succ]
  have hd : ((x*B+r)*B^k+i)/B^k = x*B+r := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hi,Nat.zero_add]
  have hc : (x*B+r)/B = x := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt hr,Nat.zero_add]
  simp only [enter,leave,hd,hc,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hr]

theorem flatten (hB : 0<B) (k x : ℕ) :
    D.tree B k x = (List.range (B^k)).flatMap (fun i => D.row B k (x*B^k+i)) := by
  induction k generalizing x with
  | zero => simp [tree_zero,row]
  | succ k ih =>
    rw [tree_succ,show List.range (B^(k+1)) =
      (List.range B).flatMap (fun r => (List.range (B^k)).map (r*B^k+·)) from
        (congrArg List.range (pow_succ' B k)).trans (grid B (B^k)),List.flatMap_assoc]
    apply List.flatMap_congr
    intro r hr
    rw [List.flatMap_map,ih,← frame _ _ _ (pow_pos hB k)]
    apply List.flatMap_congr
    intro i hi
    exact (D.align hB k x r i (List.mem_range.mp hr) (List.mem_range.mp hi)).symm

theorem row_pos (hb : ∀ i, 0<(D.leaf i).length) (B k t : ℕ) : 0<(D.row B k t).length := by
  rw [row,List.length_append,List.length_append]
  have := hb t
  omega

theorem room (hb : ∀ i, 0<(D.leaf i).length) (B k r : ℕ) :
    r ≤ ((List.range r).flatMap (D.row B k)).length := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_singleton]
    exact Nat.add_le_add ih (D.row_pos hb B k r)

end Words
end FourierSchur.MainXor.Stack

end
end

-- Main Tensor Cost Math
section

/-! Resource estimates for instantiated query lists, before attaching
the row and segment implementations. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.MainTensor
open RecursionNode (segmentList tensorCalls fourierList invoice)
open LabelConversion (digits)
variable {a s v R i : ℕ} {τ : ℝ}

namespace Segment

theorem child_mem (hi : 2 ≤ i) (h : i ∈ segmentList (max 1 s) (a^2)) :
    (i,i) ∈ tensorCalls (max 1 s) a := by
  refine List.mem_flatMap.mpr ⟨i,h,?_⟩
  simp [fourierList,show ¬ i ≤ 1 by omega]

end Segment
open Segment (child_mem)

theorem target_limit (a s v : ℕ) :
    (((a^2/max 1 s:ℕ):ℝ)+2) * (12/(target a s v:ℝ)) = ((2:ℝ)^v)⁻¹ := by
  unfold target
  push_cast
  have h : 0 < (((a^2/max 1 s:ℕ):ℝ)+2) := by positivity
  field_simp

theorem square_digits (hm : Nat.clog 2 a ≤ R) (hi : i ≤ a^2) :
    digits i ≤ 2*R+1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have ha : a ≤ 2^R := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hm
  have hb := hi.trans (Nat.pow_le_pow_left ha 2)
  have hp : 0 < (2^R)^2 := by positivity
  rw [pow_succ,mul_comm 2 R,pow_mul]
  omega

theorem child_log (hi : 2 ≤ i) (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) (ht : i ≤ a^2) :
    Real.log (2 * (i:ℝ) * ((3*target a s v:ℕ):ℝ)) ≤ ((5*R+9:ℕ):ℝ) := by
  have ha : a ≤ 2^R := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hm
  have he : i ≤ 2^(2*R) := by
    rw [mul_comm 2 R,pow_mul]
    exact ht.trans (Nat.pow_le_pow_left ha 2)
  have hv : target a s v + 1 ≤ 2^(3*R+6) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (target_digits s hm hr)
  have hq : 3*target a s v ≤ 2^(3*R+8) := by
    rw [show 3*R+8 = (3*R+6)+2 by omega,pow_add]
    omega
  have hd : 2*i*(3*target a s v) ≤ 2^(5*R+9) := by
    rw [show 5*R+9 = 1 + (2*R) + (3*R+8) by omega,pow_add,pow_add 2 1,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ he) hq
  have hi' : 0 < i := by omega
  have hq' : 0 < target a s v := by have := target_large a s v; omega
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine le_trans (b:=(2:ℝ)^(5*R+9)) (by exact_mod_cast hd) ?_
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [← Real.exp_nat_mul,mul_one] using
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₂ (5*R+9))

theorem bounded_child_invoice (s a : ℕ) {f : ℕ → ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hc : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a → f i i ≤ x) :
    invoice f (tensorCalls (max 1 s) a) ≤ 4 * ((((a^2/max 1 s:ℕ):ℝ)+1)*x) := by
  have h : ∀ i ∈ segmentList (max 1 s) (a^2), (if i ≤ 1 then 0 else f i i) ≤ x := by
    intro i hi
    split
    · exact hx
    · exact hc i (child_mem (by omega) hi)
  rw [RecursionNode.invoice_tensor,Recursion.packed,add_mul,one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (h _ ?_)) (by norm_num)
  · by_cases hz : a^2/max 1 s = 0
    · simp [hz]
    · refine mul_le_mul_of_nonneg_left (h _ ?_) (by positivity)
      exact List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨hz,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))

theorem cubic_majorant (ha : 2 ≤ a) (hτ : τ ≤ 3) (s b g : ℕ) :
    4*((((a^2/max 1 s:ℕ):ℝ)+1)*((a:ℝ)^3*(b:ℝ))) +
      (((a^2/max 1 s:ℕ):ℝ)+2)*((a:ℝ)^τ*(g:ℝ)) ≤
        (a:ℝ)^5 * (8*(b:ℝ)+2*(g:ℝ)) := by
  have h : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  have lh : ((a^2/max 1 s:ℕ):ℝ) ≤ (a:ℝ)^2 := by
    exact_mod_cast Nat.div_le_self (a^2) (max 1 s)
  have hi : (a:ℝ)^τ ≤ (a:ℝ)^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; exact hτ)
  have h₁ : ((a^2/max 1 s:ℕ):ℝ)+1 ≤ 2*(a:ℝ)^2 := by nlinarith
  have h₂ : ((a^2/max 1 s:ℕ):ℝ)+2 ≤ 2*(a:ℝ)^2 := by nlinarith
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (a:ℝ)^3*(b:ℝ)))
    (by norm_num : (0:ℝ) ≤ 4)) (mul_le_mul h₂ (mul_le_mul_of_nonneg_right hi
      (Nat.cast_nonneg g)) (by positivity) (by positivity))).trans_eq ?_
  ring

theorem sum_bound {f : ℕ → ℝ} {g : ℝ} (xs : List ℕ) (h : ∀ i ∈ xs, f i ≤ (i:ℝ)*g) :
    (xs.map f).sum ≤ (xs.sum:ℝ)*g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (h x (by simp)) (ih fun i hi => h i (List.mem_cons_of_mem x hi))

end FourierSchur.MainTensor

end
end

-- Main Tensor Address
section

/-! Random access to the exact tensor query stream. The machine takes
binary registers for the alphabet, segment length and site number. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.MainTensor
open SmallUniform A2TM EffectiveLibraryBits
open EffectiveLibraryBinary (nat_lt nat_le)
open RecursionNode (fourierList segmentList tensorCalls)
open FourierSchur.Uniform (Instance)
variable {H S E J : ℕ → ℕ}

theorem target_fast (ha : Fast H) (hs : Fast S) (hv : Small E) :
    Fast (fun z => target (H z) (S z) (E z)) := by
  have hi := TMDiv.nat_div.comp ((nprod ha ha).pair (max_fast (fast_const 1) hs))
  unfold target
  simp only [sq]
  exact nprod (nprod (fast_const 12) (nplus hi (fast_const 2))) (A2TMSqrt.power hv)

def visits (i : ℕ) := if i ≤ 1 then 0 else 4
def heads (a s : ℕ) := a^2 / max 1 s * visits (max 1 s)
def count (a s : ℕ) := heads a s + visits (a^2 % max 1 s)
def keyFor (a s v i : ℕ) : Instance := (i,i,3*target a s v)
def address (a s v j : ℕ) : Instance :=
  if j < heads a s then keyFor a s v (max 1 s) else keyFor a s v (a^2 % max 1 s)
def lookup (a s v j : ℕ) : Instance :=
  if j < count a s then address a s v j else (0,0,0)

theorem visits_eq (i : ℕ) : fourierList i = List.replicate (visits i) (i,i) := by
  unfold visits fourierList
  split <;> rfl

theorem repeated_keys (i n : ℕ) :
    (List.replicate n i).flatMap fourierList = List.replicate (n * visits i) (i,i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,ih,visits_eq,Nat.succ_mul,add_comm,
      List.replicate_add]

theorem query_list (a s v : ℕ) :
    keys a s v = List.replicate (heads a s) (keyFor a s v (max 1 s)) ++
      List.replicate (visits (a^2 % max 1 s)) (keyFor a s v (a^2 % max 1 s)) := by
  rw [keys,tensorCalls,segmentList,List.flatMap_append,repeated_keys,List.flatMap_singleton,
    visits_eq,List.map_append,List.map_replicate,List.map_replicate]
  rfl

theorem query_count (a s v : ℕ) : (keys a s v).length = count a s := by
  rw [query_list,List.length_append,List.length_replicate,List.length_replicate,count]

theorem query_index (a s v j : ℕ) : (keys a s v)[j]? =
    if j < count a s then some (lookup a s v j) else none := by
  simp only [query_list,lookup,address,count]
  by_cases h : j < heads a s
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact h),
      List.getElem?_replicate]
    split_ifs <;> first | rfl | omega
  · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
      List.length_replicate,List.getElem?_replicate]
    split_ifs <;> first | rfl | omega

theorem visits_fast (h : Fast H) : Fast (fun x => visits (H x)) :=
  A2TM.choose (nat_le.comp (h.pair (fast_const 1))) (fast_const 0) (fast_const 4)

theorem heads_fast (ha : Fast H) (hs : Fast S) :
    Fast (fun x => heads (H x) (S x)) := by
  have hl := max_fast (fast_const 1) hs
  exact nprod (TMDiv.nat_div.comp ((npow ha 2).pair hl)) (visits_fast hl)

theorem count_fast (ha : Fast H) (hs : Fast S) :
    Fast (fun x => count (H x) (S x)) :=
  nplus (heads_fast ha hs) (visits_fast (TMDiv.nat_mod.comp
    ((npow ha 2).pair (max_fast (fast_const 1) hs))))

theorem query_fast (ha : Fast H) (hs : Fast S) (hv : Small E) (hj : Fast J) :
    Fast (fun x => lookup (H x) (S x) (E x) (J x)) := by
  have hl := max_fast (fast_const 1) hs
  have hr := TMDiv.nat_mod.comp ((npow ha 2).pair hl)
  have hq := nprod (fast_const 3) (target_fast ha hs hv)
  exact A2TM.choose (nat_lt.comp (hj.pair (count_fast ha hs)))
    (A2TM.choose (nat_lt.comp (hj.pair (heads_fast ha hs)))
      (hl.pair (hl.pair hq)) (hr.pair (hr.pair hq)))
    (fast_const (0,0,0))

end FourierSchur.MainTensor

end
end

-- Main Tensor Live Pad
section

/-! Zero spectators for the subset of occupied addresses.
This is the special case of PulseSlot.Visit.trim_pad that only needs
an injection fixing the public prefix, independent of any pulse visit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Control NandCompiler ShuffleLift PulseCompact
variable {n m k a : ℕ} {e : Layout n (k+m) a} {h : k ≤ n}
def keeps (h : k ≤ n) (e : Layout n (k+m) a) :=
  ∀ i : Fin k, e (.inl (Fin.castAdd m i)) = Fin.castLE h i

theorem kept_idle (he : keeps h e) {z : Fin (k+m) ⊕ Fin a}
    (hz : ∀ i : Fin k, z ≠ .inl (Fin.castAdd m i)) : ¬(e z).val < k := by
  intro hc
  let i : Fin k := ⟨_,hc⟩
  exact hz i (e.injective ((show e z = Fin.castLE h i by rfl).trans (he i).symm))

theorem trim_ket (he : keeps h e) (x : Bits k) :
    slot e (zeros a) (ReachPad (Nat.le_add_right k m) (ket x)) = ReachPad h (ket x) := by
  rw [ReachPad_ket,ReachPad_ket,slot_ket]
  congr 1
  funext i
  obtain ⟨z,rfl⟩ := e.surjective i
  cases z with
  | inr j =>
    rw [pack_right,dif_neg (kept_idle he fun i => Sum.inr_ne_inl)]
    rfl
  | inl j =>
    rw [pack_left]
    by_cases hj : j.val < k
    · let t : Fin k := ⟨_,hj⟩
      have ht : j = Fin.castAdd m t := rfl
      rw [ht,he t,dif_pos (show (Fin.castAdd m t).val < k from t.isLt),
        dif_pos (show (Fin.castLE h t).val < k from t.isLt)]
      rfl
    · rw [dif_neg hj,dif_neg (kept_idle he (by
        intro i hi
        apply hj
        rw [Sum.inl.inj hi]
        exact i.isLt))]

theorem trim_pad (he : keeps h e) (x : Space k) :
    slot e (zeros a) (ReachPad (Nat.le_add_right k m) x) = ReachPad h x := by
  rw [← expand x]
  simp only [map_sum,map_smul,trim_ket he]

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Dispatch
section

/-! The actual query keys forget to the contractive list of Proposition 3.2.
The floor of the squared radius can be computed entirely with binary naturals. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits
open RecursionNode (tensorCalls invoice)
open Recursion (Node segmentSize radius weight)
open RecursionNode (childList)

def binarySegment (m w X : ℕ) := max 1 (min (w^2) m / X)

theorem binary_segment_fast {M H X : ℕ → ℕ} (hm : Fast M) (hw : Fast H) (hx : Fast X) :
    Fast (fun i => binarySegment (M i) (H i) (X i)) :=
  max_fast (fast_const 1) (TMDiv.nat_div.comp ((min_binary (npow hw 2) hm).pair hx))

theorem radius_sq (m w : ℕ) : (radius m w)^2 = ((min (w^2) m:ℕ):ℝ) := by
  rw [radius,Nat.cast_min,Nat.cast_pow]
  rcases le_total (w:ℝ) (Real.sqrt m) with h|h
  · have hs : (w:ℝ)^2 ≤ m := (pow_le_pow_left₀ (by positivity) h 2).trans_eq
      (Real.sq_sqrt (by positivity))
    rw [min_eq_left h,min_eq_left hs]
  · have hs : (m:ℝ) ≤ (w:ℝ)^2 := by
      simpa only [Real.sq_sqrt (Nat.cast_nonneg m)] using pow_le_pow_left₀ (by positivity) h 2
    rw [min_eq_right h,min_eq_right hs,Real.sq_sqrt (Nat.cast_nonneg m)]

theorem binary_segment_eq (m w X : ℕ) :
    binarySegment m w X = segmentSize (radius m w) (X:ℝ) := by
  rw [binarySegment,segmentSize,radius_sq,Nat.floor_div_eq_div]

def dimensions (z : FourierSchur.Uniform.Instance) := (z.1,z.2.1)

def dispatch (w s : ℕ) (calls tensors : List (ℕ × ℕ)) : List FourierSchur.Uniform.Instance :=
  calls.map (fun c => (c.1,min w c.1,c.2)) ++
    tensors.flatMap (fun z => keys z.1 s z.2)

theorem dispatch_shape (w s : ℕ) (hs : 0 < s) (calls tensors : List (ℕ × ℕ)) :
    (dispatch w s calls tensors).map dimensions =
      childList w s (calls.map Prod.fst) (tensors.map Prod.fst) := by
  have he : (tensors.flatMap (fun z => keys z.1 s z.2)).map dimensions =
      (tensors.map Prod.fst).flatMap (tensorCalls s) := by
    induction tensors with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.map_append,ih,List.map_cons,List.flatMap_cons]
      simp only [keys,List.map_map,Function.comp_def,dimensions,max_eq_right (show 1 ≤ s from hs),
        List.map_id_fun',id_eq]
  rw [dispatch,List.map_append,he,childList,List.map_map,List.map_map]
  rfl

theorem dispatch_budget {m w : ℕ} {X p b : ℝ} (D : Node m w b)
    (hp : 0 < p) (hx : 1 < X) (hd : 16 * b ≤ X ^ (p/2))
    {calls tensors : List (ℕ × ℕ)} (hc : List.ofFn D.d = calls.map Prod.fst)
    (ht : List.ofFn D.a = tensors.map Prod.fst) :
    ((dispatch w (segmentSize (radius m w) X) calls tensors).map
      (fun z => weight p z.1 z.2.1)).sum ≤ 3 * weight p m w / 4 := by
  have he := RecursionNode.child_equation D X (weight p) hc ht
  rw [← dispatch_shape _ _ (Recursion.size_pos _ _) calls tensors] at he
  rw [invoice,List.map_map] at he
  exact he.trans_le (Recursion.contraction D hp hx hd)

theorem dispatch_strict {m w : ℕ} {X b : ℝ} (D : Node m w b)
    (hm : 2 ≤ m) (hw : 1 ≤ w) (hx : 1 < X)
    {calls tensors : List (ℕ × ℕ)} (hc : List.ofFn D.d = calls.map Prod.fst)
    (ht : List.ofFn D.a = tensors.map Prod.fst)
    {z : FourierSchur.Uniform.Instance} (hz : z ∈ dispatch w (segmentSize (radius m w) X) calls tensors) :
    2 ≤ z.1 ∧ z.1 < m ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 := by
  have he := List.mem_map_of_mem (f:=dimensions) hz
  rw [dispatch_shape _ _ (Recursion.size_pos _ _)] at he
  have hv := RecursionNode.child_valid D hm hw hx hc ht he
  exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1⟩

end FourierSchur.MainTensor

end
end
