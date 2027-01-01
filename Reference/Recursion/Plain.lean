import Reference.Recursion.Signature
import Reference.Recursion.TapePrice

-- Recursive Compiler Plain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cheap (hm : 1≤M) : bits M+1 ≤ allowance M ∧ M*(bits M+1) ≤ allowance M := by sorry

theorem ordering (hm : 1≤M) (hd : d≤M) : Direct.Supplier.fee M d ≤ 60*allowance M := by sorry

theorem other (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hn : d*v≤M) (ε : ℝ) :
    ordinary M d v ε ≤ 4000*allowance M + RectEncoder.fee (d*v) d v ε := by sorry

theorem full_cost (hm : 1≤M) (B J : ℕ) :
    stoppedCost M B (AppendRoute.fee M + J) ≤ 1100000000*allowance M + 67*B + 22*J := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Power Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    1≤factor K A B * L ∧ MainPhysical.multiplier K A B * L ≤ factor K A B * L := by sorry

theorem digits (K : ℕ) (ha : 0<A) (hL : 1≤L) (hn : 1≤N)
    (h : (N:ℝ)≤Real.exp (B*L)) :
    depth N (tolerance A L) ≤ factor K A B * L ∧ bits N+1 ≤ factor K A B * L := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Small Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    allowance M ≤ M*N^c := by sorry

theorem small :
    ∃ C c : ℕ, 3≤c ∧ ∀ (K : ℕ) {A B : ℝ} {M d v L : ℕ},
      0<A → 1≤L → 1≤M → (M:ℝ)≤Real.exp (B*L) → 2≤d → 1≤v → d*v≤M →
      ordinary M d v (tolerance A L) ≤ C*(M*(factor K A B * L)^c) := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Poly Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Within M L (M*(multiplier K A B * L)^e) (ordinary M d v (tolerance A L)) C c := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end
