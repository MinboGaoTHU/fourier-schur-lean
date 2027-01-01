import Reference.RepresentationTheory.PieriRule
import Reference.RepresentationTheory.RowCut

-- Bottom Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (p t (axial P i j) : ℂ) • unit P Q + (offDiag t (axial P i j) : ℂ) • unit U Q := by sorry

theorem tensor_mul (t : ℝ) (A : Mat k d) (x y : Word k d)
    (i j : Fin k) (hij : i.val + 1 = j.val) :
    (family t k d i.val * A) x y =
      A (exchange i j x) y + Hecke.diagonal (t : ℂ) (x i) (x j) * A x y := by sorry

theorem left (ht : 1 < t) (P U Q : SYT s) (i j : Fin k) (hij : i.val + 1 = j.val)
    (hu : U.val = P.val.trans (Equiv.swap i j)) (x y : Word k d)
    (h : lift k d t (unit P Q) x y = 0) :
    lift k d t (unit P Q) (exchange i j x) y =
      (offDiag t (YoungIrrep.colVal P j - YoungIrrep.colVal P i) : ℂ) *
        lift k d t (unit U Q) x y := by sorry

theorem flip (ht : 1 < t) (P Q : SYT s) (x y : Word k d) :
    lift k d t (unit P Q) x y = lift k d t (unit Q P) y x := by sorry

theorem right (ht : 1 < t) (P U Q : SYT s) (i j : Fin k) (hij : i.val + 1 = j.val)
    (hu : U.val = P.val.trans (Equiv.swap i j)) (x y : Word k d)
    (h : lift k d t (unit Q P) x y = 0) :
    lift k d t (unit Q P) x (exchange i j y) =
      (offDiag t (YoungIrrep.colVal P j - YoungIrrep.colVal P i) : ℂ) *
        lift k d t (unit Q U) x y := by sorry

theorem q_inverse (ht : 1 < t) (r : ℕ) :
    (qInteger t ((r+1 : ℕ) : ℤ))⁻¹ =
      t⁻¹ ^ r * (1 - t⁻¹ ^ 2) / (1 - (t⁻¹ ^ 2) ^ (r+1)) := by sorry

theorem crossing_succ (ht : 1 < t) (r : ℕ) :
    offDiag t ((r+1 : ℕ) : ℤ) ^ 2 = RowCut.crossing (t⁻¹ ^ 2) r := by sorry

theorem crossing (ht : 1 < t) (D : ℕ) (hD : 2 ≤ D) :
    0 < offDiag t D ∧ offDiag t D ^ 2 = RowCut.crossing (t⁻¹ ^ 2) (D-1) := by sorry

end FourierSchur.BottomSwap

end
end
