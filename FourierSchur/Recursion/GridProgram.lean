import FourierSchur.Recursion.MaskPrint
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.Uniformity.AlphabetSupport

-- Recursive Compiler Grid Program
section

/-! Derive both ordered lists from the same copy of Q. All temporary
storage is part of the explicit cost of this Boolean straight-line program. -/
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

def base (n : ℕ) := cursor n+n
def gateCost (n : ℕ) := fee n+(n+(price n+price n))
def startAt (n : ℕ) (rev : Bool) := if rev then base n+price n else base n
def output (n d : ℕ) (rev : Bool) := cells (startAt n rev) n d rev

def circuit (n d : ℕ) := concatAt (fee n) (list n d) (concatAt n (flips n)
  (concatAt (price n) (sort (base n) n d false) (sort (base n+price n) n d true)))

theorem circuit_safe (n d : ℕ) : Live (W n) (gateCost n) (circuit n d) :=
  concat_safe (safe n d) (concat_safe (flip_safe n)
    (concat_safe (sort_safe le_rfl d false) (sort_safe (Nat.le_add_right _ _) d true)))

theorem available (n d : ℕ) (rev : Bool) :
    Available (W n+gateCost n) n (span n) (output n d rev) := by
  have p : cursor n+n ≤ startAt n rev := by unfold startAt base;split <;> omega
  apply lift_bank (ready_cells p d rev)
  unfold startAt base cursor gateCost
  split <;> omega

theorem computes (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (gateCost n) (circuit n d) y)
    (rev : Bool) (j : Fin n) :
    Encodes y (span n) (output n d rev j.val) (location (wide hd hv (sequence rev i j))) := by
  obtain ⟨a,b⟩ := concat_run e
  obtain ⟨g,r⟩ := concat_run b
  obtain ⟨s,t⟩ := concat_run r
  cases rev
  · exact read_cells h hd hv i hx a g s j
  · exact read_cells h hd hv i hx a g t j

def col (n d : ℕ) (rev : Bool) := output n d rev
def row (n d : ℕ) (rev : Bool) (j : ℕ) := beyond (bits n) (col n d rev j)

theorem ranges (n d : ℕ) (rev : Bool) :
    Available (W n+gateCost n) n (bits n) (col n d rev) ∧
    Available (W n+gateCost n) n (bits n) (row n d rev) :=
  ⟨fun _ hi => (split_safe (w:=bits n) (d:=bits n) (available n d rev _ hi)).1,
   fun _ hi => (split_safe (w:=bits n) (d:=bits n) (available n d rev _ hi)).2⟩

theorem coordinates (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (gateCost n) (circuit n d) y)
    (rev : Bool) (j : Fin n) :
    Encodes y (bits n) (col n d rev j.val) (sequence rev i j).1.val ∧
    Encodes y (bits n) (row n d rev j.val) (sequence rev i j).2.val :=
  split_value (d:=bits n) (fits (wide hd hv (sequence rev i j)).1)
    (computes h hd hv i hx e rev j)

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Grid Print
section

/-! Widths, length, gates and the two result addresses have binary
random access for arbitrary binary functions of the problem address. -/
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
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}

theorem base_fast (hf : Fast f) : Fast (fun q => base (f q)) := nplus (cursor_fast hf) hf
theorem price_fast (hf : Fast f) : Fast (fun q => price (f q)) :=
  stableCost_fast hf (fast_const 1) (span_fast hf)
theorem gateCost_fast (hf : Fast f) : Fast (fun q => gateCost (f q)) :=
  nplus (fee_fast hf) (nplus hf (nplus (price_fast hf) (price_fast hf)))
theorem start_fast (hf : Fast f) (rev : Bool) : Fast (fun q => startAt (f q) rev) := by
  cases rev
  · exact base_fast hf
  · exact nplus (base_fast hf) (price_fast hf)

theorem flips_fast (hf : Fast f) : TableRows (fun q => flips (f q)) :=
  fun {_} hi => fast_nand (hit_fast hf hi) (hit_fast hf hi)

theorem flags_fast (hf : Fast f) (rev : Bool) : BinaryBank (fun q => flags (f q) rev) := by
  intro i hi j _
  cases rev
  · exact nplus (cursor_fast hf) hi
  · exact hit_fast hf hi

theorem payload_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => payload (f q) (g q)) := by
  intro i hi j hj
  have hw := recordSize_fast.comp hf
  exact joinAt_fast (bits_fast hf) (fixedWord_fast hw (TMDiv.nat_div.comp (hi.pair hg)))
    (fixedWord_fast hw (TMDiv.nat_mod.comp (hi.pair hg))) hj

theorem sort_fast (hu : Fast u) (hf : Fast f) (hg : Fast g) (rev : Bool) :
    TableRows (fun q => sort (u q) (f q) (g q) rev) :=
  fun {_} hj => stableRows_fast hu hf (fast_const 1) (span_fast hf)
    (flags_fast hf rev) (payload_fast hf hg) hj

theorem circuit_fast (hf : Fast f) (hg : Fast g) :
    TableRows (fun q => circuit (f q) (g q)) := by
  intro j hj
  exact concat_fast (fee_fast hf) (list_fast hf hg)
    (fun {_} hk => concat_fast hf (flips_fast hf)
      (fun {_} hi => concat_fast (price_fast hf) (sort_fast (base_fast hf) hf hg false)
        (sort_fast (nplus (base_fast hf) (price_fast hf)) hf hg true) hi) hk) hj

theorem col_fast (hf : Fast f) (hg : Fast g) (rev : Bool) :
    BinaryBank (fun q => col (f q) (g q) rev) :=
  fun {_} hi {_} hj => stableBank_fast (start_fast hf rev) hf (fast_const 1) (span_fast hf)
    (flags_fast hf rev) (payload_fast hf hg) hi hj

theorem row_fast (hf : Fast f) (hg : Fast g) (rev : Bool) :
    BinaryBank (fun q => row (f q) (g q) rev) :=
  fun {_} hi {_} hj => beyond_fast (bits_fast hf) (col_fast hf hg rev hi) hj

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Grid Price
section

/-! Charge the full-capacity parallel lookup and the two stable
sorts. The bound does not depend on the input length or the shape. -/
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
def scale (n : ℕ) := n*(bits n+1)^3

theorem basics (n : ℕ) : n ≤ scale n ∧ stride n*n ≤ 7*scale n := by
  have h : bits n+1 ≤ (bits n+1)^3 := Nat.le_self_pow (by decide) _
  constructor
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  · unfold scale
    rw [Nat.mul_comm (stride n),Nat.mul_left_comm 7]
    exact Nat.mul_le_mul_left _ ((show stride n ≤ 7*(bits n+1) by unfold stride;omega).trans
      (Nat.mul_le_mul_left _ h))

theorem twice (n : ℕ) : bits (n+n) ≤ bits n + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  have t : n+1 ≤ 2^bits n := Nat.le_pow_clog (by decide : 1<2) (n+1)
  rw [pow_succ]
  omega

theorem query_mass (n : ℕ) : joinMass (n+n) (keySize n) 0 ≤ 8*scale n := by
  change (n+n) * (keySize n+0+bits (n+n)+1) * bits (n+n)^2 ≤ _
  calc
    _ ≤ (n+n)*(4*(bits n+1))*(bits n+1)^2 := by
      have u := twice n
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by unfold keySize span;omega))
        (Nat.pow_le_pow_left u _)
    _ = _ := by unfold scale;ring

theorem sort_mass (n : ℕ) : joinMass n 1 (span n) ≤ 3*scale n := by
  change n*(1+span n+bits n+1)*bits n^2 ≤ _
  calc
    _ ≤ n*(3*(bits n+1))*(bits n+1)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by unfold span;omega))
        (Nat.pow_le_pow_left (Nat.le_succ _) _)
    _ = _ := by unfold scale;ring

theorem cost (hn : 2≤n) : gateCost n ≤ 1160*scale n := by
  have a := (answerCost_bound (show 2≤n+n by omega) (keySize n) 0).trans
    (Nat.mul_le_mul_left 125 (query_mass n))
  have s := (stableCost_bound hn 1 (span n)).trans (Nat.mul_le_mul_left 25 (sort_mass n))
  obtain ⟨u,t⟩ := basics n
  unfold gateCost fee price GroupQuery.fee
  omega

end FourierSchur.RecursiveCompiler.Grid

end
end
