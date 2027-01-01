import FourierSchur.Recursion.Signature
import FourierSchur.Recursion.TapePrice

-- Recursive Compiler Plain
section

/-! Integer bounds on the ordinary work, including the width conversions,
the two independent length tests and the forward and reverse routes. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open RowRecursionPrint (bits)
open RowRecursionPrint.Stage (allowance)
open InteractionLayerNext.Order (pairSize wordSize pairSize_eq)
open Direct.Explicit.Restricted (ordinary)
variable {M d v : ℕ}

theorem cheap (hm : 1≤M) : bits M+1 ≤ allowance M ∧ M*(bits M+1) ≤ allowance M := by
  have h : M*(bits M+1) ≤ allowance M := Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)
  exact ⟨(Nat.le_mul_of_pos_left _ hm).trans h,h⟩

theorem ordering (hm : 1≤M) (hd : d≤M) : Direct.Supplier.fee M d ≤ 60*allowance M := by
  have a := (cheap hm).1
  have b : Nat.clog 2 d ≤ bits M+1 :=
    (Nat.clog_mono_right _ (hd.trans (Nat.le_succ _))).trans (Nat.le_succ _)
  have c := (Nat.mul_le_mul_left M b).trans (cheap hm).2
  unfold Direct.Supplier.fee Direct.Supplier.price
  rw [← pairSize_eq]
  unfold pairSize wordSize
  change Nat.clog 2 (M+1)+1 ≤ _ at a
  omega

theorem other (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hn : d*v≤M) (ε : ℝ) :
    ordinary M d v ε ≤ 4000*allowance M + RectEncoder.fee (d*v) d v ε := by
  have a := ordering hm ((Nat.le_mul_of_pos_right d hv).trans hn)
  have b := Direct.frame_bound hm hm (le_refl M)
  have c := Direct.frame_bound hm (Nat.mul_pos (by omega : 1≤d) hv) hn
  have h := RowRecursionBoundary.price_bound hm hn ((Nat.le_mul_of_pos_right d hv).trans hn)
  rw [Nat.mul_assoc] at h
  have e := h.trans (Nat.mul_le_mul_left 3200 (cheap hm).2)
  have f := (cheap hm).1
  change RectRegisters.W M ≤ _ at b
  change RectRegisters.W (d*v) ≤ _ at c
  unfold ordinary
  omega

theorem full_cost (hm : 1≤M) (B J : ℕ) :
    stoppedCost M B (AppendRoute.fee M + J) ≤ 1100000000*allowance M + 67*B + 22*J := by
  have a := (cheap hm).1
  have e : AppendRoute.fee M = 15000000*allowance M := Nat.mul_assoc _ _ _
  unfold stoppedCost RowRecursionPrint.count RowRecursionPrint.block
  omega

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Power Scale
section

/-! One linear function of the global precision bounds every logarithm
appearing in the row insertion. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open RowRecursionPrint (bits)
open RowRecursionPrice (tolerance)
open RectPrecision (depth)
variable {N M L : ℕ} {A B : ℝ}

def factor (K : ℕ) (A B : ℝ) := MainPhysical.multiplier K A B +
  ⌈8*(Real.log 40+B+(A+1))⌉₊ + 1

theorem clocks (K : ℕ) (hL : 1≤L) :
    1≤factor K A B * L ∧ MainPhysical.multiplier K A B * L ≤ factor K A B * L := by
  unfold factor
  exact ⟨Nat.mul_pos (by omega) hL, Nat.mul_le_mul_right _ (by omega)⟩

theorem digits (K : ℕ) (ha : 0<A) (hL : 1≤L) (hn : 1≤N)
    (h : (N:ℝ)≤Real.exp (B*L)) :
    depth N (tolerance A L) ≤ factor K A B * L ∧ bits N+1 ≤ factor K A B * L := by
  have ht : 0<tolerance A L := Real.exp_pos _
  have he : tolerance A L ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have H := RectEncoder.depth hn h (by exact_mod_cast hL : 1≤(L:ℝ)) (by linarith : 0<A+1)
  have hf : 8*(Real.log 40+B+(A+1)) ≤ (factor K A B:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold factor; omega))
  have h' : depth N (tolerance A L/10) ≤ factor K A B * L := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul]
    exact H.trans (mul_le_mul_of_nonneg_right hf (by positivity))
  have q : depth N (tolerance A L) ≤ factor K A B * L := by
    apply le_trans _ h'
    unfold depth
    exact Nat.add_le_add_right (Nat.clog_mono_right _ (Nat.ceil_mono
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))) _
  exact ⟨q, (RectPrecision.widths ht he (le_refl N)).1.trans q⟩

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Small Cost
section

/-! The constants in the ordinary cost are chosen before capacity,
precision, width, and the two subroutines are supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open RowRecursionPrint.Stage (allowance)
open RowRecursionPrice (tolerance)
open Direct.Explicit.Restricted (ordinary)
variable {M N d v c L : ℕ} {A B : ℝ}

theorem block (h : 1≤N) (hb : RowRecursionPrint.bits M + 1 ≤ N) (hc : 3≤c) :
    allowance M ≤ M*N^c :=
  Nat.mul_le_mul_left M ((Nat.pow_le_pow_left hb 3).trans (Nat.pow_le_pow_right h hc))

theorem small :
    ∃ C c : ℕ, 3≤c ∧ ∀ (K : ℕ) {A B : ℝ} {M d v L : ℕ},
      0<A → 1≤L → 1≤M → (M:ℝ)≤Real.exp (B*L) → 2≤d → 1≤v → d*v≤M →
      ordinary M d v (tolerance A L) ≤ C*(M*(factor K A B * L)^c) := by
  obtain ⟨D,b,r⟩ := RectEncoder.bound
  refine ⟨4000+D,3+b,by omega,?_⟩
  intro K A B M d v L ha hL hm hM hd hv hn
  have H := (clocks (A:=A) (B:=B) K hL).1
  have a := block H (digits K ha hL hm hM).2 (by omega : 3≤3+b)
  have h : 1≤d*v := Nat.mul_pos (by omega) hv
  have z := (digits K ha hL h ((Nat.cast_le.mpr hn).trans hM)).1
  have ht : 0<tolerance A L := Real.exp_pos _
  have he : tolerance A L ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have f := r (N:=d*v) rfl (by omega : 1≤d) hv ht he
  have e := (Nat.pow_le_pow_left z b).trans (Nat.pow_le_pow_right H (by omega : b≤3+b))
  apply (other hm hd hv hn _).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ a)
    (f.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left D hn) e).trans_eq (Nat.mul_assoc _ _ _)))

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Poly Cost
section

/-! Separate the supplied recursive and Fourier costs. The ordinary
constant is independent of both capacities and of the supplied circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7900
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open RowRecursionPrint.Stage (allowance)
open RowRecursionPrice (tolerance)
open Direct.Explicit.Restricted (ordinary)
open MainPhysical (multiplier)

def Within (M L b q C c : ℕ) :=
  4*b ≤ C*M*L^c ∧
  ∀ J j : ℕ,
    stoppedCost M b (AppendRoute.fee M + J + (q + 3*j)) ≤ C*M*L^c + 22*(J+3*j) ∧
    3*AppendRoute.fee M + 4*b + J + (q + 3*j) ≤ C*M*L^c + J + 3*j

theorem poly (K e : ℕ) (A B : ℝ) (ha : 0<A) :
    ∃ C c : ℕ, 0<C ∧ 3≤c ∧ ∀ {M d v L : ℕ}, 1≤L → 1≤M → (M:ℝ)≤Real.exp (B*L) →
      2≤d → 1≤v → d*v≤M →
      Within M L (M*(multiplier K A B * L)^e) (ordinary M d v (tolerance A L)) C c := by
  obtain ⟨D,f,hf,h⟩ := small
  let c := f+e
  let a := factor K A B
  let C := 1100000100+22*D
  refine ⟨C*a^c,c,Nat.mul_pos (by unfold C; omega)
    (pow_pos (by unfold a factor; omega) _), by unfold c; omega,?_⟩
  intro M d v L hL hm hM hd hv hn
  obtain ⟨h₀,h₁⟩ := clocks (A:=A) (B:=B) K hL
  let z := M*(a*L)^c
  have ha' : allowance M ≤ z := block h₀ (digits K ha hL hm hM).2 (by unfold c; omega)
  have hb : M*(multiplier K A B * L)^e ≤ z :=
    Nat.mul_le_mul_left M ((Nat.pow_le_pow_left h₁ e).trans (Nat.pow_le_pow_right h₀ (by unfold c; omega)))
  have hq : ordinary M d v (tolerance A L) ≤ D*z :=
    (h K ha hL hm hM hd hv hn).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h₀ (by unfold c; omega))))
  have eq : C*a^c*M*L^c = 1100000100*z+22*(D*z) := by unfold C z; rw [mul_pow]; ring
  have ar : AppendRoute.fee M = 15000000*allowance M := Nat.mul_assoc _ _ _
  unfold Within
  rw [eq]
  refine ⟨by omega,?_⟩
  intro J j
  rw [Nat.add_assoc (AppendRoute.fee M)]
  have g := full_cost hm (M*(multiplier K A B * L)^e) (J+(ordinary M d v (tolerance A L)+3*j))
  constructor <;> omega

end FourierSchur.RecursiveCompiler.Ledger

end
end
