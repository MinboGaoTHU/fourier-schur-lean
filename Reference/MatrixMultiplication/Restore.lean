import Reference.CircuitAssembly.StablePrint
import Reference.Discretization.GridCutoffKernel
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.CircuitPrimitives.CountPhase

-- Main Shear Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform exact division by the fixed denominator raised to the recursion depth -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

def unit (m w : ℕ) := (1 + (m-1)*2^(Nat.totient m*w))/m

theorem odd_positive (hm : Odd m) : 0<m := by sorry

theorem unit_property (hm : Odd m) (w : ℕ) :
    unit m w * m ≡ 1 [MOD 2^w] := by sorry

theorem unit_power (hm : Odd m) (w k : ℕ) :
    BitVec.ofNat w (unit m w ^ k) * BitVec.ofInt w ((m:ℤ)^k) = BitVec.ofNat w 1 := by sorry

theorem unit_fast (m : ℕ) (hg : Small g) :
    Fast (fun q => unit m (g q)) := by sorry

structure Divisor (d : ℕ) where
  s : ℕ
  base : ℕ
  odd : Odd base
  eqn : d = 2^s*base
  bound : s≤d

theorem divisor_exists (hd : 0<d) : Nonempty (Divisor d) := by sorry

def work (d k p : ℕ) := p+d*k

theorem room (D : Divisor d) (k p : ℕ) : D.s*k+p ≤ work d k p := by sorry

theorem recover (D : Divisor d) (k p : ℕ) (z : ℤ) :
    BitVec.extractLsb' (D.s*k) p
      (BitVec.ofNat (work d k p) (unit D.base (work d k p)^k) *
       BitVec.ofInt (work d k p) ((d:ℤ)^k * z)) = BitVec.ofInt p z := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Update TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing all slot transitions in the same physical register order -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

namespace PS

theorem own_print (hf : Fast f) : BinaryPrinted (fun q => own (f q)) := by sorry

theorem lastSlot_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => lastSlot (f q) (g q)) := by sorry

theorem nextSlot_print (hf : Fast f) (cont : Bool) (hg : Fast g) :
    BinaryPrinted (fun q => nextSlot (f q) cont (g q)) := by sorry

theorem state_print (hf : Fast f) (cont : Bool) :
    BinaryPrinted (fun q => state (f q) cont) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Deck
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Packed site addressing for the sweep from the right endpoint -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

open CTwoBase (diag side)
variable {Q : psBand m r w} {j₀ : Fin m} {V : psM r w} {b₀ : Bool}

theorem psUnpack {Y : Fin m → Bits k} (hh : AtBits v 0 (SchurCode.pack Y)) (i : Fin m) :
    AtBits v (k*i.val) (Y i) := by sorry

theorem psPack {Y : Fin m → Bits k} (hh : ∀ i : Fin m, Reads v (A i.val) (Y i)) :
    Reads v (interleave k A) (SchurCode.pack Y) := by sorry

def psDeckWidth (m r w : ℕ) := m*psDataWidth r w
noncomputable def psColumn (r w i : ℕ) : ℕ → ℕ
  | 0 => psDataWidth r w*i
  | t+1 => psColumn r w i t + pmWidth r w
def psPort (r w i t : ℕ) := pmPorts (psColumn r w i t) r w

theorem psColumn_eq (r w i t : ℕ) : psColumn r w i t = psDataWidth r w*i+t*pmWidth r w := by sorry

theorem psPort_safe (hi : i<m) (ht : t<5) (hn : psDeckWidth m r w≤n) :
    PMReady n r (2*w+4) (psPort r w i t) := by sorry

structure psStored (v : ℕ → Bool) (Q : psBand m r w) (i : Fin m) : Prop where
  main : PMRead v (psPort r w i.val 0) (Q i).1
  off : PMRead v (psPort r w i.val 1) (Q i).2.1
  on : PMRead v (psPort r w i.val 2) (Q i).2.2.1
  lo : PMRead v (psPort r w i.val 3) (side Q false i)
  hi : PMRead v (psPort r w i.val 4) (side Q true i)

theorem psPort_read (hh : AtBits v 0 (psDeck Q)) (i : Fin m) : psStored v Q i := by sorry

theorem psDeckWidth_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => psDeckWidth (l q) (f q) (e q)) := by sorry

theorem psColumn_fast (hf : Fast f) (he : Fast e) (hu : Fast u) (t : ℕ) :
    Fast (fun q => psColumn (f q) (e q) (u q) t) := by sorry

theorem psPort_fast (hf : Fast f) (he : Fast e) (hu : Fast u) (t : ℕ) :
    PMFast (fun q => psPort (f q) (e q) (u q) t) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Retaining the sorted keys and permutation in the physical refinement record -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model RefineCode RefineMatch RefineKeys
open LabelConversion (Packed Tableau)
open NandCompiler (join)
open SmallCycleControl (bits)
open Tableaux (SYT Refines)
open scoped Classical
variable {n d h N : ℕ}

def psPermutation (σ : Equiv.Perm (Fin n)) : Bits (n * bits n) :=
  rfWord n (bits n) (fun i => if hi : i<n then (σ ⟨i,hi⟩).val else 0)

def psSorted (J : Tableau n d) (K : Keys n h) :
    Bits (compactCellsSize n d + n*h + n * bits n) :=
  let σ := order (sites J) K
  join (join (decodeData J) (psKeys (K ∘ σ))) (psPermutation σ)

theorem psPermutation_injective : Function.Injective (psPermutation (n := n)) := by sorry

theorem psSorted_injective (J : Tableau n d) (h : ℕ) :
    Function.Injective (psSorted J (h := h)) := by sorry

theorem psPermutation_route (J : Tableau n d) (T : SYT J.1) :
    psPermutation (route J T) = rfWord n (bits n) (rfHistory n T) := by sorry

theorem psHistory_injective (J : Tableau n d) :
    Function.Injective (fun T : SYT J.1 => rfWord n (bits n) (rfHistory n T)) := by sorry

theorem psSorted_unsort (J : Tableau n d) (T : SYT J.1) (ht : Refines J.2 T) (K : Keys n h)
    (hk : good J K) :
    psSorted J (unsort J T K) =
      join (join (decodeData J) (psKeys K)) (rfWord n (bits n) (rfHistory n T)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Pool
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Detecting membership from the observed refinement prefix -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

def stripMarks (T : SYT μ) (k t : ℕ) := stripUsed n k (rfHistory t T)

theorem stripMarks_zero (T : SYT μ) (ht : l.val ≤ t) (x : Cell μ) :
    stripMarks T l.val t (rfIndex x) = 0 ↔ l ≤ T.val x := by sorry

theorem stripDigit_index (G : SSYT μ d) (x : Cell μ) :
    stripDigit G (rfIndex x) = (G.val x).val := by sorry

theorem stripLess_zero (G : SSYT μ d) (T : SYT μ) (ht : l.val ≤ t) (x : Cell μ) :
    stripLess n (stripMarks T l.val t) (stripDigit G) (rfIndex x) = 0 ↔
    ∀ y : Cell μ, l ≤ T.val y → G.val x ≤ G.val y := by sorry

theorem stripMembership (hT : Refines G T) (ht : l.val ≤ t) (x : Cell μ) :
    stripMarks T l.val t (rfIndex x)=0 ∧
    stripLess n (stripMarks T l.val t) (stripDigit G) (rfIndex x)=0 ↔
    x∈StripLaw.pool G T l := by sorry

def stripValue (n : ℕ) (A C R S : ℕ → ℕ) (j : ℕ) : ℤ :=
  if A j=0 ∧ C j=0 then (S j:ℤ) - (R j:ℤ) + (n:ℤ) else 0

theorem stripValue_tape (hT : Refines G T) (ht : l.val ≤ t) (hj : j<n) :
    stripValue n (stripMarks T l.val t) (stripLess n (stripMarks T l.val t) (stripDigit G))
      (stripRow μ) (stripCol μ) j = (rfTape (StripLaw.pool G T l) j:ℤ) := by sorry

end FourierSchur.SmallUniform

end
end
