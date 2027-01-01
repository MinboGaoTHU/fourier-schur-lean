import Reference.AlphabetCircuits.GridSurround
import Reference.AlphabetCircuits.DensePair
import Reference.SchurTransform.LabelConversion

-- Main Install Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printer for the complete forward and reversed coin schedule.
Every reversal toggles the direction of each primitive gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
noncomputable section
namespace FourierSchur.MainInstall.Hook.Schedule
open TMList A2TM EffectiveLibraryBits
open Polynomial (X eval_X eval_mul eval_add eval_ofNat)
abbrev Token := Ix × Bool
abbrev Register := Ix × Rows Token

def home : Token := (⟨0⟩,false)
def testQ : Token := (⟨1⟩,false)
def testP : Token := (⟨2⟩,false)
def draw (k : ℕ) : Token := (⟨k+3⟩,false)
def flip (a : Token) : Token := (a.1,!a.2)
def invert (l : List Token) := l.reverse.map flip
def attach (l : List Token) := l ++ [testQ] ++ invert l ++ [testP] ++ l
def script : ℕ → List Token :=
  Nat.rec (motive:=fun _ => List Token) [home] (fun k prev => attach (prev ++ [draw k]))

theorem script_start : script 0 = [home] := by sorry

theorem script_next (k : ℕ) : script (k+1) = attach (script k ++ [draw k]) := by sorry

def advance (s : Register) : Register :=
  (⟨s.1.val+1⟩,⟨attach (s.2.vals ++ [draw s.1.val])⟩)

def status (k : ℕ) : Register := (⟨k⟩,⟨script k⟩)

theorem steps (k : ℕ) : advance^[k] (status 0) = status k := by sorry

theorem length_step (k : ℕ) : (script (k+1)).length = 3*(script k).length + 5 := by sorry

theorem length_limit (k : ℕ) : (script k).length+3 ≤ 3^k*4 := by sorry

theorem max_index (k : ℕ) (a : Token) (ha : a ∈ script k) : a.1.val ≤ k+2 := by sorry

theorem tape_bound (k : ℕ) (l : List Token) (h : ∀ t ∈ l, t.1.val ≤ k+2) :
    size (Rows.mk l) ≤ l.length*(4*k+13) := by sorry

theorem status_bound (k : ℕ) :
    size (status k) ≤ 2*k+1+(3^k*4)*(4*k+13) := by sorry

theorem advance_fast : Fast advance := by sorry

theorem script_fast {α : Type} [Data α] {j p : α → ℕ} (hj : Small j) (hp : Small p)
    (hh : ∀ x, 3^j x ≤ p x) : Fast (fun x => Rows.mk (script (j x))) := by sorry

end FourierSchur.MainInstall.Hook.Schedule

end
end
