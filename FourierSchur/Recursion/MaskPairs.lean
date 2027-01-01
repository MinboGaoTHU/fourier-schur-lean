import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.AlphabetCircuits.RankScan
import FourierSchur.Uniformity.Program
import FourierSchur.ExteriorPowers.WireOperations

-- Recursive Compiler Mask Pairs
section

/-! A query key has two coordinate fields and an activity bit. The bit
distinguishes the genuine upper-left cell from any number of blank
records, including the empty tableau case. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}

abbrev point (n : ℕ) := Fin (n+1) × Fin (n+1)
def span (n : ℕ) := bits n + bits n
def keySize (n : ℕ) := span n + 1

theorem fits (x : Fin (n+1)) : x.val < 2^bits n :=
  x.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) _)

def location (x : point n) := field (bits n) x.2.val x.1.val
theorem location_bound (x : point n) : location x < 2^span n :=
  field_bound (fits x.2) (fits x.1)

def key (x : point n) (active : Bool) : Word (keySize n) :=
  ⟨field (span n) active.toNat (location x),
    field_bound (a:=1) (by cases active <;> decide) (location_bound x)⟩

theorem faithful {x y u z : ℕ} (hy : y<2^w) (hz : z<2^w)
    (he : field w x y = field w u z) : x = u ∧ y = z := by
  rcases lt_trichotomy x u with h|h|h
  · exact False.elim ((field_lt hy (Or.inl h) (y':=z)).ne he)
  · subst u
    exact ⟨rfl,Nat.add_right_cancel he⟩
  · exact False.elim ((field_lt hz (Or.inl h) (y':=y)).ne he.symm)

theorem key_eq {x z : point n} {t : Bool} :
    key x t = key z true ↔ t = true ∧ x = z := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := faithful (location_bound x) (location_bound z) (congrArg Fin.val h)
    obtain ⟨hc,hd⟩ := faithful (fits x.1) (fits z.1) hb
    exact ⟨by cases t <;> simp_all,Prod.ext (Fin.ext hd) (Fin.ext hc)⟩
  · rintro ⟨rfl,rfl⟩; rfl

def book (i : Item n d v) : RoutingRecord.Data (keySize n) 0 n :=
  fun j => (key (coord 1 i j,coord 0 i j) (decide (j.val < i.l.val)),0)

theorem has (hd : d≤n) (hv : v≤n) (i : Item n d v) (x : Fin v × Fin d) :
    (∃ j, (book i j).1 = key (wide hd hv x) true) ↔ ∃ t, frontCell i t = x := by
  simp only [book,key_eq,decide_eq_true_eq]
  exact RectWire.mask_spec hd hv i x

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Mask Grid
section

/-! Columns precede rows in the ordering of the grid, independently of
the width of the occupied shape. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}

def cell (h : n=v*d) := (finCongr h).trans finProdFinEquiv.symm

theorem coord_col (h : n=v*d) (j : Fin n) : (cell h j).1.val = j.val/d := rfl
theorem coord_row (h : n=v*d) (j : Fin n) : (cell h j).2.val = j.val%d := rfl

def queries (h : n=v*d) (hd : d≤n) (hv : v≤n) (j : Fin n) :=
  key (wide hd hv (cell h j)) true

theorem answer (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v) (j : Fin n) :
    (PulseRoute.lookup (book i) (queries h hd hv) j).1 = marked i (cell h j) := by
  have t := has hd hv i (cell h j)
  rcases PulseRoute.lookup_spec (book i) (queries h hd hv) j with ⟨a,b⟩ | ⟨l,hl,a⟩
  · rw [a,marked,decide_eq_false (fun z => by
      obtain ⟨r,hr⟩ := t.mpr z
      exact b r hr)]
  · rw [a,marked,decide_eq_true (t.mp ⟨l,hl⟩)]

theorem ordered (h : n=v*d) : StrictMono (toLex ∘ cell h) := by
  intro j l hl
  have e (x : Fin n) :
      (cell h x).2.val + d*(cell h x).1.val = x.val := by
    rw [coord_row,coord_col,Nat.mod_add_div]
  have y : (cell h j).2.val + d*(cell h j).1.val <
      (cell h l).2.val + d*(cell h l).1.val := by rw [e,e];exact hl
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases lt_trichotomy (cell h j).1 (cell h l).1 with a|a|a
  · exact Or.inl a
  · rw [a] at y
    exact Or.inr ⟨a,Nat.lt_of_add_lt_add_right y⟩
  · have g := Nat.mul_le_mul_left d (show (cell h l).1.val+1 ≤ (cell h j).1.val from a)
    rw [Nat.mul_succ] at g
    have := (cell h l).2.isLt
    omega

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Mask Tags
section

/-! Compare each slot number against the length once. All inactive
records have the high key bit clear. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}

def header (n : ℕ) := wordAt 0 (bits n) 0
def stride (n : ℕ) := 1+7*bits n
def beginAt (n j : ℕ) := W n+2 + stride n*j
def liveAt (n j : ℕ) := beginAt n j + 7*bits n
def boundary (n : ℕ) := beginAt n n
def tags (n : ℕ) := tile (stride n) (fun j =>
  compareRows (beginAt n j) (fixedWord (W n) j) (header n))

theorem header_ready (n : ℕ) : Accepts (W n) (bits n) (header n) := by
  intro j hj
  exact ((wordAt_before 0 (n*4+1) (bits n)) 0 (by omega) j hj).trans_le
    (by rw [Nat.zero_add];exact le_rfl)

theorem record (i : Item n d v) (hx : AtBits y 0 i.copyQ) (u : Fin (n*4+1)) :
    Encodes y (bits n) (wordAt 0 (bits n) u.val) ((RectWire.copy i).data u).val := by
  intro j hj
  have h := (hx (finProdFinEquiv (u,⟨j,hj⟩))).trans
    (record_bit (Nat.le_of_lt_succ i.l.isLt) (FourierCode.coords ⟨i.r,i.Q,i.Q⟩) u ⟨j,hj⟩)
  change y (0+(j+bits n*u.val)) = _ at h
  rw [Nat.add_comm j,← Nat.add_assoc] at h
  exact h

theorem header_run (i : Item n d v) (hx : AtBits y 0 i.copyQ) :
    Encodes y (bits n) (header n) i.l.val := record i hx 0

theorem field_run (i : Item n d v) (hx : AtBits y 0 i.copyQ) (j : Fin n) (z : Fin 4) :
    Encodes y (bits n) (portField n j.val z.val) (coord z i j).val :=
  record i hx (finProdFinEquiv (j,z)).succ

theorem tags_safe (n : ℕ) : Live (W n+2) (stride n*n) (tags n) := by
  apply tile_safe
  intro j hj
  exact compare_safe ((fixedWord_safe _ _ _).weaken (Nat.le_add_right _ _))
    ((header_ready n).weaken (by omega))

theorem live_ready (hj : k<n) : liveAt n k < boundary n := by
  have h := Nat.mul_le_mul_left (stride n) (show k+1≤n from hj)
  rw [Nat.mul_succ] at h
  unfold liveAt boundary beginAt
  unfold stride at *
  omega

theorem live_run (i : Item n d v) (hx : AtBits y 0 i.copyQ)
    (hz : FixedPair y (W n)) (h : Runs (W n+2) (stride n*n) (tags n) y) (j : Fin n) :
    y (liveAt n j.val) = decide (j.val < i.l.val) :=
  compare_result (tile_run h j.val j.isLt) (fixedWord_run hz _ _) (header_run i hx)
    (fits j.castSucc) (fits i.l)

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Mask Bank
section

/-! The key sources use only integer offsets and projections. No
operation depends on the enumeration of a finite function type. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}

def input (n j : ℕ) := joinAt (span n)
  (joinAt (bits n) (portField n j 1) (portField n j 0)) (fun _ => liveAt n j)
def probe (n d j : ℕ) := joinAt (span n)
  (joinAt (bits n) (fixedWord (W n) (j/d)) (fixedWord (W n) (j%d))) (fixedWord (W n) 1)
def blank : DataBank := fun _ _ => 0

theorem banks (n d : ℕ) :
    GroupQuery.Valid (boundary n) (keySize n) 0 n n (input n) blank (probe n d) := by
  have r : W n+2 ≤ boundary n := Nat.le_add_right _ _
  have t : W n ≤ boundary n := by omega
  refine ⟨⟨?_,fun _ _ _ e => by omega⟩,?_⟩
  · intro j hj
    exact join_safe (join_safe ((portField_safe hj (by decide : 1<4) le_rfl).weaken t)
      ((portField_safe hj (by decide : 0<4) le_rfl).weaken t)) (fun _ _ => live_ready hj)
  · intro j _
    exact join_safe (join_safe ((fixedWord_safe _ _ _).weaken r)
      ((fixedWord_safe _ _ _).weaken r)) ((fixedWord_safe _ _ _).weaken r)

theorem singleton_bit (u : ℕ) :
    Encodes y 1 (fun _ => u) (y u).toNat := by
  intro j hj
  obtain rfl : j=0 := by omega
  cases h : y u <;> simp [h]

theorem read_input (i : Item n d v) (hx : AtBits y 0 i.copyQ)
    (hz : FixedPair y (W n)) (e : Runs (W n+2) (stride n*n) (tags n) y) :
    RecordInputs y (book i) (input n) blank := by
  intro j
  have h := singleton_bit (y:=y) (liveAt n j.val)
  rw [live_run i hx hz e j] at h
  exact ⟨join_value (location_bound (n:=n) (coord 1 i j,coord 0 i j))
    (join_value (fits (coord 1 i j)) (field_run i hx j 1) (field_run i hx j 0)) h,
    fun _ e => by omega⟩

theorem read_probe (h : n=v*d) (hd : d≤n) (hv : v≤n) (hz : FixedPair y (W n)) :
    RankScan.values y (probe n d) (queries h hd hv) := by
  intro j
  let z := wide hd hv (cell h j)
  exact join_value (location_bound z)
    (join_value (fits z.1) (fixedWord_run hz z.1.val (bits n))
      (fixedWord_run hz z.2.val (bits n))) (fixedWord_run hz 1 1)

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Mask Code
section

/-! One lookup table computes the entire grid mask. The data width
is zero because only the hit flag is ever read. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}

def fee (n : ℕ) := 2+(stride n*n+GroupQuery.fee n n (keySize n) 0)
def list (n d : ℕ) := concatAt 2 firstPair (concatAt (stride n*n) (tags n)
  (GroupQuery.records (boundary n) n n (keySize n) 0 (input n) blank (probe n d)))
def hit (n : ℕ) := GroupQuery.hit (boundary n) n n (keySize n) 0
def cursor (n : ℕ) := W n + fee n

theorem safe (n d : ℕ) : Live (W n) (fee n) (list n d) :=
  concat_safe (firstPair_safe _)
    (concat_safe (tags_safe n) (GroupQuery.safe (banks n d)))

theorem accessible (n : ℕ) : Accepts (cursor n) n (hit n) := by
  rw [cursor,fee,← Nat.add_assoc,← Nat.add_assoc]
  exact (GroupQuery.accessible (banks n 1)).1

theorem exact_mask (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (fee n) (list n d) y) (j : Fin n) :
    y (hit n j.val) = marked i (cell h j) := by
  obtain ⟨hz,hu⟩ := concat_run e
  obtain ⟨ht,hk⟩ := concat_run hu
  have f := firstPair_run hz
  have r : GroupQuery.Read y (book i) (queries h hd hv) (input n) blank (probe n d) :=
    ⟨read_input i hx f ht,read_probe h hd hv f⟩
  exact (GroupQuery.result r hk j).1.trans (answer h hd hv i j)

end FourierSchur.RecursiveCompiler.Grid

end
end
