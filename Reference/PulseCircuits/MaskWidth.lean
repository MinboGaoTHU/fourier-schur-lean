import Reference.PulseCircuits.Masks

-- Pulse Slot Mask Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two width conditions of a physical slot are precisely the joint
conditions on its active words, for every assignment of the other sites. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Tableaux SiteWidth WordCasimir HaarPair
open scoped Classical
variable {n j D : ℕ} {s t : Finset (Fin n)}

def words (v : Register n j) : V n j := (vec n j).symm (fun w => v w)

theorem words_coeff (v : Register n j) (w : Word n j) :
    vec n j (words v) w = v w := by sorry

theorem words_apply (v : Register n j) : TransportWords.wordMap n j (words v) = v := by sorry

theorem first_slice (z : Rest s t j) (v : Register n j) (y : Word t.card j) :
    first y (slice s t z v) = subword s (words v) (other s t z y) := by sorry

theorem second_slice (hst : Disjoint s t) (z : Rest s t j) (v : Register n j)
    (x : Word s.card j) :
    second x (slice s t z v) = subword t (words v) (other t s (reverseRest z) x) := by sorry

theorem joint_width (hst : Disjoint s t) (z : Rest s t j) (v : Register n j)
    (hs : QueryPhysical.fits D s v) (ht : QueryPhysical.fits D t v) :
    slice s t z v ∈ space s.card t.card j D := by sorry

theorem supported {p K : ℕ} (v : QueryPhysical.Sections p K j)
    (hv : QueryPhysical.Supported D v) (c : QueryPhysical.Controls p K)
    (z : Rest (QueryPhysical.left c) (QueryPhysical.right c) j) :
    slice (QueryPhysical.left c) (QueryPhysical.right c) z (v c) ∈
      space (QueryPhysical.left c).card (QueryPhysical.right c).card j D := by sorry

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Mask Evolution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical swap and contraction generators intertwine with the
two-word operators at each spectator assignment. The identity passes to
the full real-time evolution by the operator power series. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 275000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Tableaux SiteWidth WordCasimir HaarPair Collective OriginalAlphabet
open QueryPrecision (direct)
open scoped Classical
variable {n j D : ℕ} {s t : Finset (Fin n)}

theorem direct_words (s : Finset (Fin n)) (i b : Fin j) (v : Register n j) :
    words (direct s i b v) = units s i b (words v) := by sorry

theorem slice_left (s t : Finset (Fin n)) (z : Rest s t j) (i b : Fin j) (v : Register n j) :
    slice s t z (direct s i b v) = fullEntries s.card t.card j false i b (slice s t z v) := by sorry

theorem slice_right (hst : Disjoint s t) (z : Rest s t j) (i b : Fin j) (v : Register n j) :
    slice s t z (direct t i b v) = fullEntries s.card t.card j true i b (slice s t z v) := by sorry

theorem slice_hamiltonian (hst : Disjoint s t) (z : Rest s t j)
    (dual : Bool) (v : Register n j) :
    slice s t z (QueryPrecision.interaction j s t dual v) =
      fullHamiltonian s.card t.card j dual (slice s t z v) := by sorry

theorem slice_evolution (hst : Disjoint s t) (z : Rest s t j)
    (dual : Bool) (D x : ℝ) (v : Register n j) :
    slice s t z (QueryPrecision.evolution (QueryPrecision.interaction j s t dual) D x v) =
      QueryPrecision.evolution (fullHamiltonian s.card t.card j dual) D x (slice s t z v) := by sorry

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Mask Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error of a signed pulse on the full physical output. Every other
time sector is proved zero, so the estimate includes all work wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Model BitCircuit Control ShuffleLift PulseGrid PulseCompact
open OriginalAlphabet OriginalAlphabet.VacuumGrid OriginalAlphabet.Retained
open scoped Classical Real
variable {k l j D M p : ℕ} {δ : ℝ} {dual : Bool}

def block (u : Bits (2*p+4)) (v : HaarPair.Joint k l j) :=
  slot (front (2*p+4) (rawBits k l j)) u (raw k l j v)

theorem query_block (hw : rawBits k l j ≤ M) (V : Circuit (2*p+4+M))
    (h : Signed.query p k l j D dual hw V δ) (u : Bits (2*p+4))
    (v : State k l j D) (ht : v ≠ 0 → |Signed.duration p u| ≤ 1) :
    ‖defect V (Nat.add_le_add_left hw (2*p+4)) (block u v.val)
        (block u (evolution k l j D dual (Signed.duration p u) v).val)‖ ≤ ‖v‖*δ := by sorry

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Mask Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Summation over masked two-word sectors. Circuits are indexed only by
the two active lengths and the orientation, never by the amplitudes, the
site masks, the spectator assignments, or the retained time. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Model BitCircuit PulseCompact QueryPhysical
open OriginalAlphabet OriginalAlphabet.VacuumGrid OriginalAlphabet.Retained
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
variable {k l j D M p K : ℕ} {δ : ℝ}

abbrev Key (K : ℕ) := Fin (K+1) × Fin (K+1) × Bool
def key (c : Controls p K) : Key K :=
  (⟨(left c).card,Nat.lt_succ_iff.mpr (masks c).2.1⟩,
   ⟨(right c).card,Nat.lt_succ_iff.mpr (masks c).2.2⟩,c.2.1)

def piece (v : Sections p K j) (c : Controls p K)
    (z : Rest (left c) (right c) j) :=
  block (p:=p) (code c.1) (slice (left c) (right c) z (v c))

theorem part_error (v : Sections p K j) (hv : Supported D v) (c : Controls p K)
    (hw : rawBits (left c).card (right c).card j ≤ M) (V : Circuit (2*p+4+M))
    (hq : Signed.query p (left c).card (right c).card j D c.2.1 hw V δ)
    (z : Rest (left c) (right c) j) :
    ‖defect V (Nat.add_le_add_left hw (2*p+4))
      (piece v c z) (piece (pulse D digital v) c z)‖ ≤
      ‖slice (left c) (right c) z (v c)‖ * δ := by sorry

theorem branch_error (v : Sections p K j) (hv : Supported D v) (c : Controls p K)
    (hw : rawBits (left c).card (right c).card j ≤ M) (V : Circuit (2*p+4+M))
    (hq : Signed.query p (left c).card (right c).card j D c.2.1 hw V δ) :
    ∑ z, ‖defect V (Nat.add_le_add_left hw (2*p+4))
      (piece v c z) (piece (pulse D digital v) c z)‖^2 ≤ ‖v c‖^2 * δ^2 := by sorry

theorem total_error (v : Sections p K j) (hv : Supported D v)
    (M : Key K → ℕ) (hw : ∀ b, rawBits b.1.val b.2.1.val j ≤ M b)
    (V : ∀ b, Circuit (2*p+4+M b))
    (hq : ∀ b, Signed.query p b.1.val b.2.1.val j D b.2.2 (hw b) (V b) δ) :
    (∑ c, ∑ z, ‖defect (V (key c)) (Nat.add_le_add_left (hw (key c)) (2*p+4))
      (piece v c z) (piece (pulse D digital v) c z)‖^2) ≤ ‖state v‖^2 * δ^2 := by sorry

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Mask Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One collection of physical signed circuits covers all masks at once.
The cost here is the cost of each selected member. It does not charge a
multiplexer for the collection. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Model BitCircuit PulseCompact QueryPhysical
open OriginalAlphabet OriginalAlphabet.VacuumGrid OriginalAlphabet.Retained
open PaddedPhysical (countPower)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
variable {j D p K L : ℕ} {A C σ : ℝ}

theorem digital_family (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ originalThreshold (A+1) C, ∀ p : ℕ, p+3 ≤ L^2 →
      ∀ (K D g r : ℕ),
        g = Moments.groupCount K (HaarFinalParam.bits L countPower D) →
        r = Moments.groupSize K (HaarFinalParam.bits L countPower D) →
        (D:ℝ) ≤ Real.exp (C*L) → ∀ j, 1 ≤ j → j ≤ D →
      ∃ M : Key K → ℕ, ∃ hw : ∀ b, rawBits b.1.val b.2.1.val j ≤ M b,
      ∃ V : ∀ b, Circuit (2*p+4+M b),
        (∀ b, (V b).length ≤ (p+3)*(22*originalPrice K b.1.val b.2.1.val g r L D
          (A+1) C σ F B s E)) ∧
        (∀ b, Signed.query p b.1.val b.2.1.val j D b.2.2 (hw b) (V b) (Real.exp (-A*L))) ∧
        ∀ v : Sections p K j, Supported D v →
          (∑ c, ∑ z, ‖defect (V (key c)) (Nat.add_le_add_left (hw (key c)) (2*p+4))
            (piece v c z) (piece (pulse D digital v) c z)‖^2) ≤
          ‖state v‖^2 * Real.exp (-A*L)^2 := by sorry

end FourierSchur.PulseSlot.Masked

end
end
