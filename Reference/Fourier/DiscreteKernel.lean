import Reference.Foundations.Interpolation

-- C Four Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two traversals and the actual dyadic cells of C.4. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourKernel
open Interpolation Finset Matrix

variable {m n L : ℕ}

def rank (b : Bool) (i : Fin m) := if b then i.val else m-1-i.val

def dir (i j : Fin m) : Bool := decide (j < i)

theorem rank_lt {i j : Fin m} {b : Bool} :
    rank b j < rank b i ↔ j ≠ i ∧ b = dir i j := by sorry

theorem rank_eq {i j : Fin m} {b : Bool} : rank b j = rank b i ↔ j = i := by sorry

def size (L : ℕ) : ℝ := 2^L

structure Sites (m L : ℕ) where
  x : Nodes m
  tick : Bool → Fin m → ℕ
  monotone : ∀ b i j, tick b j < tick b i ↔ rank b j < rank b i
  gap : ∀ b i j, (tick b i : ℝ) - tick b j = signed 1 b * (x i - x j)
  cap : ∀ b i, tick b i ≤ 2^L
  geom : Geometry x (size L)
  large : 32 ≤ size L
  count : 2*(m : ℝ) ≤ size L

def clockTick (n : ℕ) (v : Fin m → ℤ) (b : Bool) (i : Fin m) :=
  if b then ((n : ℤ)+v i).toNat else ((n : ℤ)-v i).toNat

theorem tick_laws {v : Fin m → ℤ} (hv : StrictMono v)
    (hb : ∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n) (hn : 1 ≤ n) (hm : m ≤ n)
    (hN : 32*n ≤ 2^L) :
    (∀ b i j, clockTick n v b j < clockTick n v b i ↔ rank b j < rank b i) ∧
    (∀ b i j, (clockTick n v b i : ℝ) - clockTick n v b j =
      signed 1 b * ((v i:ℝ) - v j)) ∧
    (∀ b i, clockTick n v b i ≤ 2^L) ∧ Geometry (fun i => (v i:ℝ)) (size L) ∧
    32 ≤ size L ∧ 2*(m : ℝ) ≤ size L := by sorry

def from_int {v : Fin m → ℤ} (hv : StrictMono v)
    (hb : ∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n) (hn : 1 ≤ n) (hm : m ≤ n)
    (hN : 32*n ≤ 2^L) : Sites m L :=
  let P := tick_laws hv hb hn hm hN
  ⟨fun i => (v i:ℝ), clockTick n v, P.1, P.2.1, P.2.2.1, P.2.2.2.1, P.2.2.2.2.1, P.2.2.2.2.2⟩

def left (L t z : ℕ) : ℕ := z / 2^(level L t z) * 2^(level L t z)

theorem cell {z t : ℕ} (_hz : z < t) (L : ℕ) :
    let w := 2^(level L t z)
    left L t z ≤ z ∧ z < left L t z + w ∧
    (w = 1 ∨ left L t z + 2*w ≤ t) := by sorry

variable (A : Sites m L)

def lower (b : Bool) (i j : Fin m) : ℝ := left L (A.tick b i) (A.tick b j)

def gap (b : Bool) (i j : Fin m) (s : ℝ) :=
  (A.tick b i : ℝ) + signed 1 b * s - lower A b i j

def fraction (b : Bool) (i j : Fin m) (s : ℝ) :=
  ((A.tick b j : ℝ) - lower A b i j) / gap A b i j s

theorem separation {b : Bool} {i j : Fin m} {s : ℝ} (hij : rank b j < rank b i)
    (hs : |s| ≤ 1/2) :
    1/2 ≤ gap A b i j s ∧ 0 ≤ fraction A b i j s ∧ fraction A b i j s ≤ 1/2 := by sorry

theorem gap_formula {b : Bool} {i j : Fin m} {s : ℝ} (hij : rank b j < rank b i)
    (hs : |s| ≤ 1/2) : gap A b i j s * (1-fraction A b i j s) =
      signed 1 b * (A.x i + s - A.x j) := by sorry

def reciprocal (i : Fin m) (s : ℝ) (j : Fin m) :=
  let b := dir i j
  signed 1 b * ((∑ k ∈ range (100*L+1), fraction A b i j s ^ k) / gap A b i j s)

def logarithm (i : Fin m) (s : ℝ) (j : Fin m) :=
  let b := dir i j
  Real.log (gap A b i j s) - ∑ k ∈ range (100*L), fraction A b i j s ^ (k+1) / (k+1)

theorem reciprocal_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) {j : Fin m} (h : j ≠ i) :
    |reciprocal A i s j - 1/(A.x i+s-A.x j)| ≤ 2/(size L)^100 := by sorry

theorem logarithm_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) {j : Fin m} (h : j ≠ i) :
    |logarithm A i s j - Real.log (A.x i+s-A.x j)| ≤ 1/(size L)^100 := by sorry

end FourierSchur.CFourKernel

end
end

-- C Four Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Incoming moment errors follow a unique sequence of slots, in
either traversal, and interval boundaries truncate the same sequence. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourRoute
open Interpolation CFourKernel Finset Matrix

variable {m : ℕ} {S : Type*}

structure Plan (m : ℕ) (S : Type*) where
  go : Bool → Fin m → Fin m → S → S
  refl : ∀ b j s, go b j j s = s
  trans : ∀ b i j k s, rank b k ≤ rank b j → rank b j ≤ rank b i →
    go b i j (go b j k s) = go b i k s

def Interval (J : Finset (Fin m)) : Prop :=
  ∀ i ∈ J, ∀ k ∈ J, ∀ j, i ≤ j → j ≤ k → j ∈ J

variable {J : Finset (Fin m)}

theorem advance (h : Interval J) (b : Bool) (j i : J) (he : rank b j.val < rank b i.val) :
    ∃ k : J, rank b k.val = rank b j.val + 1 := by sorry

abbrev State (J : Finset (Fin m)) (S : Type*) := J × Bool × S

variable (A : Plan m S)

def Path (i j : State J S) : Prop :=
  i.2.1 = j.2.1 ∧ rank j.2.1 j.1.val ≤ rank j.2.1 i.1.val ∧
    i.2.2 = A.go j.2.1 i.1.val j.1.val j.2.2

def Step (i j : State J S) : Prop :=
  Path A i j ∧ rank j.2.1 i.1.val = rank j.2.1 j.1.val + 1

def R (J : Finset (Fin m)) : Matrix (State J S) (State J S) ℝ :=
  of fun i j => if Step A i j then 1 else 0

def P (J : Finset (Fin m)) : Matrix (State J S) (State J S) ℝ :=
  of fun i j => if Path A i j then 1 else 0

def Z [DecidableEq S] (J : Finset (Fin m)) : Matrix (State J S) (State J S) ℝ := 1 - R A J

theorem equal (i j : State J S) (h : Path A i j)
    (he : rank j.2.1 i.1.val = rank j.2.1 j.1.val) : i = j := by sorry

theorem trans {i k j : State J S} (hi : Path A i k) (hj : Step A k j) :
    Path A i j ∧ i ≠ j := by sorry

theorem unique {k l j : State J S} (hk : Step A k j) (hl : Step A l j) : k = l := by sorry

theorem split (h : Interval J) (i j : State J S) (hi : Path A i j) (hn : i ≠ j) :
    ∃ k, Path A i k ∧ Step A k j := by sorry

variable [Fintype S] [DecidableEq S]

theorem inverse (h : Interval J) : P A J * Z A J = 1 := by sorry

theorem right_inverse (h : Interval J) : Z A J * P A J = 1 := by sorry

omit [Fintype S] [DecidableEq S] in
theorem restrict (J : Finset (Fin m)) (i j : State J S) :
    P A J i j = P A univ (⟨i.1.val,mem_univ _⟩,i.2) (⟨j.1.val,mem_univ _⟩,j.2) := by sorry

omit [Fintype S] [DecidableEq S] in
theorem propagation (J : Finset (Fin m)) (i j : State J S) : |P A J i j| ≤ 1 := by sorry

end FourierSchur.CFourRoute

end
end
