import FourierSchur.RepresentationTheory.PieriRule
import FourierSchur.RepresentationTheory.RowCut

-- Bottom Swap
section

/-! Lemma D.5. One legal crossing in either word of a lifted matrix unit. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.BottomSwap
open Tableaux HeckeTensor HeckeCharacter Hecke Matrix
variable {k d : ℕ} {s : Shape k} {t : ℝ}

theorem left_action (t : ℝ) (P U Q : SYT s) (i j : Fin k) (hij : i.val + 1 = j.val)
    (hu : U.val = P.val.trans (Equiv.swap i j)) :
    HeckeForm.family t k i.val * unit P Q =
      (p t (axial P i j) : ℂ) • unit P Q + (offDiag t (axial P i j) : ℂ) • unit U Q := by
  funext r
  by_cases hr : r = s
  · subst r
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,unit_self]
    ext V W
    by_cases hw : W = Q
    · subst W
      rw [mul_single_apply_same, HeckeForm.family_entry _ _ _ hij]
      have he : V.val = P.val.trans (Equiv.swap i j) ↔ V = U := by
        rw [← hu, Subtype.val_inj]
      simp only [HeckeForm.gen, Matrix.of_apply, he, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, and_true, @eq_comm _ P V, @eq_comm _ U V]
      split_ifs <;> simp
    · rw [mul_single_apply_of_ne _ _ _ _ _ hw]
      simp [Ne.symm hw]
  · simp [unit_other P Q hr, unit_other U Q hr]

theorem tensor_mul (t : ℝ) (A : Mat k d) (x y : Word k d)
    (i j : Fin k) (hij : i.val + 1 = j.val) :
    (family t k d i.val * A) x y =
      A (exchange i j x) y + Hecke.diagonal (t : ℂ) (x i) (x j) * A x y := by
  rw [family_adj t d hij]
  change (LinearMap.toMatrix' (Hecke.tensor (t : ℂ) i j) *ᵥ (fun z => A z y)) x = _
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', Hecke.tensor_apply]

theorem left (ht : 1 < t) (P U Q : SYT s) (i j : Fin k) (hij : i.val + 1 = j.val)
    (hu : U.val = P.val.trans (Equiv.swap i j)) (x y : Word k d)
    (h : lift k d t (unit P Q) x y = 0) :
    lift k d t (unit P Q) (exchange i j x) y =
      (offDiag t (YoungIrrep.colVal P j - YoungIrrep.colVal P i) : ℂ) *
        lift k d t (unit U Q) x y := by
  have he := congrArg (fun A : Blocks k => lift k d t A x y) (left_action t P U Q i j hij hu)
  simp only [map_mul, lift_generator k d (zero_lt_one.trans ht), tensor_mul t _ x y i j hij,
    map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h, mul_zero,
    add_zero, zero_add] at he
  exact he

theorem flip (ht : 1 < t) (P Q : SYT s) (x y : Word k d) :
    lift k d t (unit P Q) x y = lift k d t (unit Q P) y x := by
  rw [← PathMarginals.transpose_unit d (zero_lt_one.trans ht), Matrix.transpose_apply]

theorem right (ht : 1 < t) (P U Q : SYT s) (i j : Fin k) (hij : i.val + 1 = j.val)
    (hu : U.val = P.val.trans (Equiv.swap i j)) (x y : Word k d)
    (h : lift k d t (unit Q P) x y = 0) :
    lift k d t (unit Q P) x (exchange i j y) =
      (offDiag t (YoungIrrep.colVal P j - YoungIrrep.colVal P i) : ℂ) *
        lift k d t (unit Q U) x y := by
  rw [flip ht Q P] at h
  rw [flip ht Q P, flip ht Q U]
  exact left ht P U Q i j hij hu y x h

theorem q_inverse (ht : 1 < t) (r : ℕ) :
    (qInteger t ((r+1 : ℕ) : ℤ))⁻¹ =
      t⁻¹ ^ r * (1 - t⁻¹ ^ 2) / (1 - (t⁻¹ ^ 2) ^ (r+1)) := by
  have hp := zero_lt_one.trans ht
  rw [qInteger, if_neg ht.ne', zpow_neg, zpow_natCast, inv_div,
    ← mul_div_mul_left _ _ (show (t^(r+1))⁻¹ ≠ 0 from by positivity)]
  congr 1
  · rw [pow_succ, _root_.mul_inv_rev, ← inv_pow]
    field_simp
  · rw [mul_sub, inv_mul_cancel₀ (by positivity : t ^ (r+1) ≠ 0),
      ← sq, ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem crossing_succ (ht : 1 < t) (r : ℕ) :
    offDiag t ((r+1 : ℕ) : ℤ) ^ 2 = RowCut.crossing (t⁻¹ ^ 2) r := by
  have hq : t⁻¹ ^ 2 < 1 := by
    have hp := zero_lt_one.trans ht
    have h := inv_lt_one_of_one_lt₀ ht
    nlinarith [inv_pos.mpr hp]
  have he : 1 - (qInteger t ((r+1 : ℕ) : ℤ))⁻¹ ^ 2 = RowCut.crossing (t⁻¹ ^ 2) r := by
    rw [q_inverse ht, div_pow, mul_pow, ← pow_mul, Nat.mul_comm r 2, pow_mul,
      RowCut.crossing_identity (sq_nonneg _) hq]
  have hpos : 0 ≤ RowCut.crossing (t⁻¹ ^ 2) r := by
    have hpow (n : ℕ) : 0 ≤ 1 - (t⁻¹ ^ 2) ^ n :=
      sub_nonneg.mpr (pow_le_one₀ (sq_nonneg _) hq.le)
    exact div_nonneg (mul_nonneg (hpow _) (hpow _)) (sq_nonneg _)
  rw [offDiag, he, Real.sq_sqrt hpos]

theorem crossing (ht : 1 < t) (D : ℕ) (hD : 2 ≤ D) :
    0 < offDiag t D ∧ offDiag t D ^ 2 = RowCut.crossing (t⁻¹ ^ 2) (D-1) := by
  refine ⟨Hecke.offDiag_pos (zero_lt_one.trans ht) (by omega), ?_⟩
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ D)] using crossing_succ ht (D-1)

end FourierSchur.BottomSwap

end
end
