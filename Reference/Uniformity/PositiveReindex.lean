import Reference.Hecke.SuccessiveMeasurements

-- Small Uniform Chronology Positive Reindex
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equivalence of the lane indices for rounded inverse circuits

The word permutation is just a wiring change.  Reindexing both axes preserves
the determinant, inverse and all the specified entrywise error estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open CTwoRound (M Kernel decode cost)
open CTwoRoundMatrix (Data Last)
open BitCircuit (HasCost)

variable {I J : Type} {w : ℕ}

def positivePull (e : I ≃ J) (A : M J w) : M I w := fun i j => A (e i) (e j)

theorem positivePull_symm (e : I ≃ J) (A : M I w) :
    positivePull e (positivePull e.symm A) = A := by sorry

namespace PositiveReindex

def last (e : I ≃ J) (z : Last J w) : Last I w :=
  (positivePull e z.1,positivePull e z.2.1,positivePull e z.2.2)
def data (e : I ≃ J) (z : Data J w) : Data I w :=
  (positivePull e z.1,last e z.2)

variable [Fintype I] [Fintype J]

theorem pull_cost (e : I ≃ J) (w : ℕ) : HasCost (positivePull (w:=w) e) 0 := by sorry

theorem last_cost (e : I ≃ J) (w : ℕ) : HasCost (last (w:=w) e) 0 := by sorry

theorem data_cost (e : I ≃ J) (w : ℕ) : HasCost (data (w:=w) e) 0 := by sorry

variable [DecidableEq I] [DecidableEq J]

theorem det_unit (e : I ≃ J) {A : Matrix J J ℝ} (h : IsUnit A.det) :
    IsUnit (A.submatrix e e).det := by sorry

theorem inverse (e : I ≃ J) (A : Matrix J J ℝ) (i j : J) :
    (A.submatrix e e)⁻¹ (e.symm i) (e.symm j) = A⁻¹ i j := by sorry

theorem entry (e : I ≃ J) (D F A B : M J w) (i j : J) :
    (decode (positivePull e A) *
      (decode (positivePull e D) - decode (positivePull e F))⁻¹ * decode (positivePull e B))
        (e.symm i) (e.symm j) = (decode A * (decode D - decode F)⁻¹ * decode B) i j := by sorry

def transport (e : I ≃ J) (K : Kernel I w) : Kernel J w where
  product z := positivePull e.symm (K.product (data e z))
  finish L i j z := K.finish L (e.symm i) (e.symm j) (last e z)
  product_cost := by
    have h := (pull_cost e.symm w).comp (K.product_cost.comp (data_cost e w))
    simpa only [Nat.zero_add,Nat.add_zero,Fintype.card_congr e] using h
  finish_cost L i j := by
    have h := (K.finish_cost L (e.symm i) (e.symm j)).comp (last_cost e w)
    simpa only [Nat.zero_add,Fintype.card_congr e] using h
  product_error D F A B h i j ht := by
    have he := entry e D F A B i j
    have hx := K.product_error (positivePull e D) (positivePull e F) (positivePull e A)
      (positivePull e B) (det_unit e h) (e.symm i) (e.symm j) (by rw [he]; exact ht)
    rw [he] at hx
    exact hx
  finish_error D F G h L i j := by
    have hx := K.finish_error (positivePull e D) (positivePull e F) (positivePull e G)
      (det_unit e h) L (e.symm i) (e.symm j)
    have he : (decode (positivePull e D) - decode (positivePull e F) -
        decode (positivePull e G))⁻¹ (e.symm i) (e.symm j) =
        (decode D - decode F - decode G)⁻¹ i j :=
      inverse e (decode D - decode F - decode G) i j
    rw [he] at hx
    exact hx
  finish_bound L i j z := K.finish_bound L _ _ (last e z)

end PositiveReindex

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def positiveReindex (e : I ≃ J) (w : ℕ) : Kernel J w :=
  PositiveReindex.transport e (CTwoRound.kernel I w)

theorem positiveReindex_product (e : I ≃ J) (D F A B : M J w) :
    positivePull e ((positiveReindex e w).product (D,F,A,B)) =
      CTwoRound.product (positivePull e D,positivePull e F,positivePull e A,positivePull e B) := by sorry

theorem positiveReindex_finish (e : I ≃ J) (L : ℕ) (i j : I) (D F G : M J w) :
    (positiveReindex e w).finish L (e i) (e j) (D,F,G) =
      CTwoRound.finish L i j (positivePull e D,positivePull e F,positivePull e G) := by sorry

end FourierSchur.SmallUniform

end
end
