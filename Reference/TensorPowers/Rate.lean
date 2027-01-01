import Mathlib.Analysis.Complex.ExponentialBounds
import Reference.Workspace.Ledger
import Reference.Recursion.RecursionNodeTreeCost
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Interactions.LedgerChosen
import Reference.MatrixMultiplication.Tables
import Reference.ExteriorPowers.ExteriorFlowParameters
import Reference.SparsePulses.Resources

-- Main Tensor Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary precision for Lemma 3.3. Only integer ceilings of the fixed
exponents are used in the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform A2TM EffectiveLibraryBits
open ElementarySize (IsPolynomial index const)
open LabelConversion (digits)
variable {L a p : ℕ} {A c : ℝ}

def rate (A : ℝ) := 2 * ⌈A⌉₊
def demand (A : ℝ) (L : ℕ) := 2^(rate A * L)

theorem exp_bound (c : ℝ) (L : ℕ) :
    Real.exp (c * L) ≤ (2:ℝ)^(rate c * L) := by sorry

theorem dim_bits (ha : (a:ℝ) ≤ Real.exp (c*L)) :
    Nat.clog 2 a ≤ rate c * L := by sorry

theorem demand_pos (A : ℝ) (L : ℕ) : 0 < demand A L := by sorry

theorem demand_bits (A : ℝ) (L : ℕ) : digits (12*demand A L) ≤ rate A * L + 4 := by sorry

theorem demand_error (A : ℝ) (L : ℕ) :
    1/(demand A L:ℝ) ≤ Real.exp (-A*L) := by sorry

theorem demand_child (A : ℝ) (hL : 1 ≤ L) :
    Real.exp (-((rate A:ℝ)+6)*L) ≤ 1/((3*(12*demand A L):ℕ):ℝ) := by sorry

theorem demand_fast {H : ℕ → ℕ} (A : ℝ) (h : Small H) :
    Fast (fun x => demand A (H x)) := by sorry

def rowBudget (A c : ℝ) (C L : ℕ) :=
  L^⌈c⌉₊ + C*(rate c * L + (rate A * L + 4) + 1) + rate c * L + 2

theorem rowBudget_poly (A c : ℝ) (C : ℕ) :
    IsPolynomial (rowBudget A c C) := by sorry

theorem rowBudget_le (A : ℝ) (C : ℕ) (hL : 1 ≤ L)
    (ha : (a:ℝ) ≤ Real.exp (c*L)) (hp : (p:ℝ) ≤ (L:ℝ)^c) :
    p + C*(Nat.clog 2 a + digits (12*demand A L) + 1) + Nat.clog 2 a + 2 ≤
      rowBudget A c C L := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Error Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The mass of the four-call query list, weighted by the exact binary
tolerances sent to the children, and the error left for local arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.MainTensor
open FourierSchur.Uniform (Instance)
variable {a s v : ℕ}

def quotaError (q : Instance) : ℝ := 1/(q.2.2:ℝ)

theorem disbursement (a s v : ℕ) :
    ((keys a s v).map quotaError).sum =
      (count a s:ℝ) * (1/((3*target a s v:ℕ):ℝ)) := by sorry

theorem count_le (a s : ℕ) : count a s ≤ 4*(a^2 / max 1 s + 1) := by sorry

theorem subcall_error (a s v : ℕ) :
    ((keys a s v).map quotaError).sum ≤ ((2:ℝ)^v)⁻¹ / 9 := by sorry

theorem charge_precision (a s v : ℕ) :
    ((keys a s v).map quotaError).sum +
      (((a^2/max 1 s:ℕ):ℝ)+2) * (9/(target a s v:ℝ)) ≤ ((2:ℝ)^v)⁻¹ := by sorry

theorem tiny_children (ha : a ≤ 1) (s v : ℕ) : keys a s v = [] := by sorry

theorem unit_segments (a v : ℕ) : keys a 0 v = [] ∧ keys a 1 v = [] := by sorry

end FourierSchur.MainTensor

end
end

-- Exterior Sparse Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I. The letters of a word identify the only groups whose
one-site exterior registers can change in a routed pulse. Bound the
other groups at the amplitude level, allowing entangled words. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (support mem_support)
open ExteriorHaar (Register W lettersByGroup)
open ExteriorPulse (Row Slot)
open HaarLoops (letterIndex)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l K : ℕ}

abbrev Digits (p k : ℕ) := Tableaux.Word k (2*(2^p*1))

def home (i : Fin (2*(2^p*1))) : Fin (2^p) :=
  ((HaarExpand.alphabet (2^p) 1).symm i).2.1

def mark (a : Fin (2^p)) (i : Row 1) :=
  letterIndex (lettersByGroup (2^p) 1 (a,i))

theorem home_mark (a : Fin (2^p)) (i : Row 1) : home (mark a i) = a := by sorry

def sites (u : Digits p k) : Finset (Fin (2^p)) :=
  Finset.univ.image (fun t => home (u t))

theorem sites_card (u : Digits p k) : (sites u).card ≤ k := by sorry

theorem sites_mem {a : Fin (2^p)} {u : Digits p k} {t : Fin k} {i : Row 1}
    (h : u t = mark a i) : a ∈ sites u := by sorry

theorem sites_edit {a : Fin (2^p)} {u : Digits p k} {t : Fin k} {i : Row 1}
    (h : u t = mark a i) (j : Row 1) :
    sites (Function.update u t (mark a j)) = sites u := by sorry

def visit (w : Bool) (u : Digits p k) (v : Digits p l) :=
  if w then sites v else sites u

theorem visit_card (w : Bool) (u : Digits p k) (v : Digits p l) (hk : k ≤ K) (hl : l ≤ K) :
    (visit w u v).card ≤ K := by sorry

def Small (m : ℕ) (s : Finset (Fin (2^p))) (z : Register (2^p) 1) : Prop :=
  ∀ side, (support (payloads z side) \ s).card ≤ m

theorem Fits.small {z : Register (2^p) 1} (hz : Fits m z) (s : Finset (Fin (2^p))) :
    Small m s z := by sorry

theorem Small.fits {s : Finset (Fin (2^p))} {z : Register (2^p) 1}
    (hz : Small m s z) (hs : s.card ≤ K) : Fits (m+K) z := by sorry

theorem small_restore {s : Finset (Fin (2^p))} {z : Register (2^p) 1}
    {a : Fin (2^p)} (ha : a ∈ s) (q : Bool) (j : Row 1)
    (hz : Small m s (z.1,Function.update z.2 (((q,a),0),0) j)) : Small m s z := by sorry

def quiet (k l p m : ℕ) (w : Bool) : Submodule ℂ (W k l (2^p) 1) where
  carrier := {x | ∀ z u v, ¬ Small m (visit w u v) z → (x z).val (u,v) = 0}
  zero_mem' := by intro z u v _; rfl
  add_mem' := by
    intro x y hx hy z u v hz
    change (x z).val (u,v) + (y z).val (u,v) = 0
    rw [hx z u v hz,hy z u v hz,add_zero]
  smul_mem' := by
    intro c x hx z u v hz
    change c • (x z).val (u,v) = 0
    rw [hx z u v hz,smul_zero]

theorem Supported.quiet_mem {x : W k l (2^p) 1} (hx : Supported m x) (w : Bool) :
    x ∈ quiet k l p m w := by sorry

theorem quiet_supported {x : W k l (2^p) 1} {w : Bool} (hx : x ∈ quiet k l p m w)
    (hk : k ≤ K) (hl : l ≤ K) : Supported (m+K) x := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Canonical one-bit directory requests. The requested addresses
are exactly the groups of the selected word, including repetitions.
On a nonzero routed coefficient, adjoining all requested zero rows
fits in the same capacity that suffices at the end of the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame Requests occupied key opened blocked domain support
    request request_mem selected selected_once visible rows)
open ExteriorHaar (Register W)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l K n : ℕ}

def make (R : Bool → Requests p K) (side : Bool) (z : Register (2^p) 1) (h : Fits m z) :
    Frame p 1 m K := ⟨payloads z side,R side,h side⟩

theorem request_occupied (u : Digits p k) (hk : k ≤ K) :
    occupied (request K u) = sites u := by sorry

abbrev requests (K : ℕ) (w : Bool) (u : Digits p k) (v : Digits p l) : Requests p K :=
  PulseSparse.requests K (w,u,v)

theorem requested (w : Bool) (u : Digits p k) (v : Digits p l) (hk : k ≤ K) (hl : l ≤ K) :
    occupied (requests K w u v) = visit w u v := by sorry

theorem Small.domain_bound {s : Finset (Fin (2^p))} {z : Register (2^p) 1}
    (hz : Small n s z) (hs : s.card ≤ K) (side : Bool) (r : Requests p K)
    (hr : occupied r = s) : (domain (payloads z side) r).card ≤ n+K := by sorry

def exactRows (r : Requests p K) (x : PulseSparse.Modes p 1) (m : ℕ) :=
  rows m x (domain x r)

theorem opened_exact {r : Requests p K} {z : Register (2^p) 1}
    (hs : Fits m z) (side : Bool) (hc : (domain (payloads z side) r).card ≤ m) :
    let F := make (fun _ => r) side z hs
    blocked F = false ∧ (opened F).2.1 = exactRows r (payloads z side) m ∧
      ∀ a ∈ occupied r, ∃! i, selected F i = true ∧ (opened F).2.1 i = (PulseSparse.key a,payloads z side a) := by sorry

theorem active_rows {x : W k l (2^p) 1} {w : Bool} (hx : x ∈ quiet k l p n w)
    (hk : k ≤ K) (hl : l ≤ K) (hcap : n+K ≤ m)
    (z : Register (2^p) 1) (u : Digits p k) (v : Digits p l)
    (ha : (x z).val (u,v) ≠ 0) :
    ∃ hs : Fits m z, ∀ side,
      let F := make (fun _ => requests K w u v) side z hs
      blocked F = false ∧
        (opened F).2.1 = exactRows (requests K w u v) (payloads z side) m ∧
        ∀ a ∈ visit w u v, ∃! i, selected F i = true ∧ (opened F).2.1 i = (PulseSparse.key a,payloads z side a) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Changing a requested exterior letter, including creating a new
excitation in a vacant row, leaves the entire opened directory fixed
except for the payload of its unique row. The physical bit is the
complement of the two-letter mode index. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame Requests occupied support key key_lt opened blocked visible
    opened_rep domain domain_same selected selected_iff selected_once rows)
open ExteriorHaar (Register W)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l K n : ℕ}

def edit (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) (u : Fin (1+1)) :
    Register (2^p) 1 :=
  (z.1,fun s => if s.1.1 = (q,a) then finSumFinEquiv.symm u else z.2 s)

theorem edit_self (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) :
    edit z q a (finSumFinEquiv (z.2 (((q,a),0),0))) = z := by sorry

theorem read_edit (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) (u : Fin (1+1)) :
    (payloads (edit z q a u) q a).val.testBit 0 = (!u.val.testBit 0) := by sorry

theorem off_edit (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) (u : Fin (1+1))
    (f : Bool) (j : Fin (2^p)) (hj : (f,j) ≠ (q,a)) :
    payloads (edit z q a u) f j = payloads z f j := by sorry

theorem domain_edit (z : Register (2^p) 1) (q : Bool) (a : Fin (2^p)) (u : Fin (1+1))
    (r : Requests p K) (ha : a ∈ occupied r) :
    domain (payloads (edit z q a u) q) r = domain (payloads z q) r := by sorry

theorem fits_edit {z : Register (2^p) 1} (hz : Fits m z) (q : Bool) (a : Fin (2^p))
    (r : Requests p K) (ha : a ∈ occupied r) (hc : (domain (payloads z q) r).card ≤ m)
    (u : Fin (1+1)) : Fits m (edit z q a u) := by sorry

def Same (A B : Frame p 1 m K) : Prop :=
  A.q = B.q ∧ blocked A = blocked B ∧
    (fun j => ((opened A).2.1 j).1) = (fun j => ((opened B).2.1 j).1)

theorem Same.selected_eq {A B : Frame p 1 m K} (h : Same A B) : selected A = selected B := by sorry

theorem same_of_domain {A B : Frame p 1 m K} (hq : A.q = B.q)
    (he : domain A.x A.q = domain B.x B.q) (hc : (domain B.x B.q).card ≤ m) :
    Same A B := by sorry

theorem same_off {A B : Frame p 1 m K} (h : Same A B) (a : Fin (2^p)) {i : Fin m}
    (hi : ((opened B).2.1 i).1 = PulseSparse.key a) (ho : ∀ c, c ≠ a → A.x c = B.x c)
    (j : Fin m) (hj : j ≠ i) : (opened A).2.1 j = (opened B).2.1 j := by sorry

theorem edit_row {z : Register (2^p) 1} (hz : Fits m z) (q : Bool)
    (a : Fin (2^p)) (r : Requests p K) (ha : a ∈ occupied r)
    (hc : (domain (payloads z q) r).card ≤ m) :
    let B := make (fun _ => r) q z hz
    ∃ i : Fin m, selected B i = true ∧ ((opened B).2.1 i).1 = PulseSparse.key a ∧
      ∀ u : Fin (1+1), ∃ h : Fits m (edit z q a u),
        let A := make (fun _ => r) q (edit z q a u) h
        Same A B ∧ selected A = selected B ∧
        ((opened A).2.1 i).2.val.testBit 0 = (!u.val.testBit 0) ∧
        ∀ j, j ≠ i → (opened A).2.1 j = (opened B).2.1 j := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end
