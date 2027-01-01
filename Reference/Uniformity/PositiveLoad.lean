import Reference.CircuitAssembly.CountControl
import Reference.Uniformity.RefineLookup
import Reference.Uniformity.PositiveScanIter
import Reference.Gaussian.CutoffCircuit
import Reference.MatrixMultiplication.Restore
import Reference.CircuitAssembly.CountRates
import Reference.CircuitAssembly.Dyadic
import Reference.CircuitAssembly.ConstantFactor
import Reference.Uniformity.CosetBack
import Reference.Uniformity.RefineSlotCircuit
set_option Elab.async true

-- Small Uniform Chronology Positive Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Write the next left state past the local work bits -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {N' : ℕ → ℕ} {F : BinaryMap n a} {x : Bits n} {y : Bits a}

theorem psMap_emit (h : n+a+F.count+3≤N) (hf : ComputesBits F x y) :
    run (mapEmit F h) (basisPad N x) = basisPad N (join x y) := by sorry

def psLoad (h : F.count+3≤e) : Circuit (n+e+a) :=
  mapEmit F (by omega) ++ dagger (widen (by omega : n+(e+a)≤n+e+a) (carry n (shift e a)))

theorem psLoad_run (h : F.count+3≤e) (hf : ComputesBits F x y) :
    run (psLoad h) (basisPad (n+e+a) x) = ket (join (join x (zeros e)) y) := by sorry

theorem psLoad_cost (h : F.count+3≤e) :
    0<(psLoad h).length ∧ (psLoad h).length ≤ 12*F.count+2*a := by sorry

theorem psLoad_print {G : ∀ q, BinaryMap (n' q) (a' q)}
    (hn : Fast n') (ha : Fast a') (he : Fast e') (hf : BinaryPrinted G)
    (h : ∀ q, (G q).count+3≤e' q) :
    Uniform parameters (fun q => n' q+e' q+a' q) (fun q => psLoad (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One circuit per bit of the quantum count register -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open TMAdjoint (uniform_append uniform_dagger)
open Control GridFlagAux CountErase CountPhase
open ExactThree (zeroBits ket_norm)
open BinaryQFT (number label transform)
variable {a b κ : ℕ} {f g r s : Circuit n} {δ : ℝ}
variable {B W K : ℕ → ℕ} {F G : ∀ q, Circuit (W q)} {J : ∀ q, Fin (B q)}

def mdStep (f : Circuit n) (C : Fin b → Circuit n) (j : ℕ) : Circuit (n+3+b) :=
  if h : 0<b then mdDigit (positiveClamp h j) f (C (positiveClamp h j)) else []

theorem mdStep_eq (f : Circuit n) (C : Fin b → Circuit n) (j : Fin b) :
    mdStep f C j.val = mdDigit j f (C j) := by sorry

def mdRange (f : Circuit n) (C : Fin b → Circuit n) :=
  rowRange (mdStep f C) b

theorem mdRange_fee (f : Circuit n) (C : Fin b → Circuit n) (h : ∀ j, (C j).length ≤ k) :
    (mdRange f C).length ≤ b*(2*f.length + 29*k + 4) := by sorry

theorem mdRange_print {C : ∀ q, Fin (B q) → Circuit (W q)}
    (hw : Fast W) (hb : Fast B) (hp : ∀ q, 0<B q) (hf : Uniform parameters W F)
    (hc : ∀ {L : ℕ → ℕ} (_ : Fast L) {I : ∀ q, Fin (B (L q))},
      Fast (fun q => (I q).val) →
        Uniform parameters (fun q => W (L q)) (fun q => C (L q) (I q))) :
    Uniform parameters (fun q => W q+3+B q) (fun q => mdRange (F q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Prepare, sort, and unprepare with a single copy of each circuit -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open NandCompiler (join ket zeros)
open GridFlagAux Control ShuffleLift
open SmallCycleControl (bits)
open LabelConversion (Tableau)
open Tableaux (SYT)
open RefineCode (Keys sites consecutive)
open RefineKeys (weight)
open scoped Classical InnerProductSpace
variable {n d h m N w a b : ℕ} {δ ε : ℝ}
variable {f g e l t : ℕ → ℕ}

abbrev psTailRoom (N n : ℕ) := N+1+n*bits n

def psTailTarget (N : ℕ) (J : Tableau n d) : Space N :=
  ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) • basisPad N (rfPrefixBits J n T)

namespace PSTail

theorem keys_fit (hN : psSpan n d h + n*bits n ≤ N) : psSpan n d h < N+1 := by sorry

theorem data_fit (hN : psSpan n d h + n*bits n ≤ N) : compactCellsSize n d < N+1 := by sorry

theorem room_fit (N n : ℕ) : N ≤ psTailRoom N n := by sorry

end PSTail

def psTail (n d h : ℕ) (hN : psSpan n d h + n*bits n ≤ N)
    (P A Q : Circuit N) : Circuit (psTailRoom N n) :=
  widen (PSTail.room_fit N n) (P++A) ++
  (dagger (PSTail.dock (PSTail.keys_fit hN) (n*bits n)) ++
    place (flat (N+1) (n*bits n)) (dagger (widen (Nat.le_succ N) Q))) ++
  PSTail.dock (PSTail.data_fit hN) (n*bits n)

theorem psTail_run {P A Q : Circuit N} (L : ℕ)
    (hN : psSpan n d (4*L) + n*bits n ≤ N)
    (hp : psKeysClose n d (4*L) false P δ) (ha : psSortExact n d (4*L) A)
    (hq : psKeysClose n d (4*L) true Q δ) (J : Tableau n d) :
    ‖run (psTail n d (4*L) hN P A Q) (basisPad (psTailRoom N n) (decodeData J)) -
      psTailTarget (psTailRoom N n) J‖ ≤ 2*δ + (n:ℝ)/((2:ℝ)^L)^2 := by sorry

theorem psTail_cost (hN : psSpan n d h + n*bits n ≤ N) (P A Q : Circuit N) :
    (psTail n d h hN P A Q).length = P.length + A.length + Q.length + 2*(n*bits n) := by sorry

theorem psTailRoom_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => psTailRoom (l q) (f q)) := by sorry

theorem psTail_print {P A Q : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (he : Fast e) (hl : Fast l)
    (hN : ∀ q, psSpan (f q) (g q) (e q) + f q*bits (f q) ≤ l q)
    (hp : Uniform parameters l P) (ha : Uniform parameters l A) (hq : Uniform parameters l Q) :
    Uniform parameters (fun q => psTailRoom (l q) (f q))
      (fun q => psTail (f q) (g q) (e q) (hN q) (P q) (A q) (Q q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Routing the key, column, row and optional payload bit in both branches -/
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
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

def col (n d h : ℕ) (c : Bool) (i : ℕ) :=
  if c then fixedWord (input n d h) i else beyond (bits n) (records n d i)
def row (n d h : ℕ) (c : Bool) (i : ℕ) :=
  if c then fixedWord (input n d h) 0 else records n d i
def letter (n d h : ℕ) (c : Bool) :=
  if c then bank n d h else sym n d

def keyPorts (n d h : ℕ) (c : Bool) (i : ℕ) :=
  joinAt (bits n) (col n d h c i)
    (joinAt h (wordAt (compactCellsSize n d) h i) (letter n d h c i))
def payPorts (n d h : ℕ) (c : Bool) (i : ℕ) :=
  joinAt 1 (fun _ => psSpan n d h+i) (row n d h c i)

theorem ports_safe (n d h : ℕ) (c : Bool) :
    ReadyRows (temp n d h) (psKeyWidth n d h) (psPayloadWidth n) n
      (keyPorts n d h c) (payPorts n d h c) := by sorry

theorem ports_read (c : Bool) (hx : AtBits v 0 (args J K Z))
    (hu : Runs (input n d h) (lettersCost n d) (lettersRows n d h) v) :
    RecordInputs v (jobs c J K Z) (keyPorts n d h c) (payPorts n d h c) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Zip TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary address generators for the low-bit projections -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (join)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (Packed Tableau)
open RefineCode (Sites Keys order)
open RefineKeys (append)
open PSOrder (readsKey readsFlag flagFits readsJoint readsPack packAt)
open scoped Classical
variable {n d h m N : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}
variable {f g e : ℕ → ℕ}

namespace PSAppend

theorem zipOut_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    TableBits (fun q => zipOut (f q) (g q) (e q)) := by sorry

theorem unzipOut_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    TableBits (fun q => unzipOut (f q) (g q) (e q)) := by sorry

theorem zip_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => zip (f q) (g q) (e q) (hn q)) := by sorry

theorem unzip_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => unzip (f q) (g q) (e q) (hn q)) := by sorry

end PSAppend
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Source
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Each spectator word determines a unique valid quantum control -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

def rfSource (d : ℕ) (l : Fin n) (x : Bits (rfPrefixSpan n d)) (V : ℕ → ℕ) :=
   ∃ (J : Tableau n d) (T : SYT J.1), Refines J.2 T ∧
     rfPrefixBits J l.val T=x ∧ rfTape (pool J.2 T l)=V

theorem rfSource_valid {x : Bits (rfPrefixSpan n d)} (h : rfSource d l x V) :
    StripColumn n (bits n) V := by sorry

theorem rfSource_output {x : Bits (rfPrefixSpan n d)} (h : rfSource d l x V)
    (hw : 0<w) :
    ComputesBits (stripLookup n d w l.val (Nat.zero_lt_of_lt l.isLt) hw) x (rfWord n w V) := by sorry

theorem rfPrecision_fit (n p : ℕ) : 2*n<2^rfPrecision (bits n) p := by sorry

theorem rfSource_unique {x : Bits (rfPrefixSpan n d)}
    (h : rfSource d l x V) (h' : rfSource d l x X) : V=X := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Scattering sorted keys along their visible permutation -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open NandCompiler (zeros)
open SchurCode (pack)
open SmallCycleControl (bits)
open RefineCode (Keys)
open LabelConversion (Packed Tableau)
variable {n m d h t w r k a b : ℕ} {J : Tableau n d} {K : Keys n h}
variable {σ : Equiv.Perm (Fin n)} {Z : Bits n} {v : ℕ → Bool}
variable {D : DataBank} {n' d' h' : ℕ → ℕ}

abbrev psSortedWidth (n d h : ℕ) := psSpan n d h + n*bits n

theorem psSortedWidth_fast (hn : Fast n') (hd : Fast d') (hh : Fast h') :
    Fast (fun q => psSortedWidth (n' q) (d' q) (h' q)) := by sorry

theorem psPermutation_image (σ : Equiv.Perm (Fin n)) :
    psPermutation σ = imageBits (bits n) σ := by sorry

namespace PositiveRoute

def records (σ : Equiv.Perm (Fin n)) (K : Keys n h) :
    RoutingRecord.Data (bits n) h n :=
  fun i => (⟨(σ i).val,(σ i).isLt.trans (prefix_digits n)⟩,K (σ i))

def permBank (n d h : ℕ) := wordAt (psSpan n d h) (bits n)
def keyBank (n d h : ℕ) := wordAt (compactCellsSize n d) h

theorem restore_ready (n d h : ℕ) :
    ReadyRows (psSortedWidth n d h) (bits n) h n (permBank n d h) (keyBank n d h) := by sorry

theorem restore_read {J : Tableau n d} {K : Keys n h}
    (hx : AtBits v 0 (psSorted J K)) :
    RecordInputs v (records (RefineCode.order (RefineCode.sites J) K) K) (permBank n d h)
      (keyBank n d h) := by sorry

theorem restore_order {K : Keys n h} {τ : Equiv.Perm (Fin n)}
    (ho : ∀ i j, i≤j → (records σ K (τ i)).1 ≤ (records σ K (τ j)).1) (i : Fin n) :
    σ (τ i) = i := by sorry

def restored (n d h : ℕ) :=
  stableBank (psSortedWidth n d h) n (bits n) h (permBank n d h) (keyBank n d h)

theorem restored_ready (n d h : ℕ) :
    Available (psSortedWidth n d h+stableCost n (bits n) h) n h (restored n d h) := by sorry

theorem restored_read (hx : AtBits v 0 (psSorted J K))
    (hu : Runs (psSortedWidth n d h) (stableCost n (bits n) h)
      (stableRows (psSortedWidth n d h) n (bits n) h (permBank n d h) (keyBank n d h)) v) :
    Reads v (interleave h (restored n d h)) (psKeys K) := by sorry

end PositiveRoute

end FourierSchur.SmallUniform

end
end

-- Main Grover Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The deterministic binary evaluator inside the quantum signal -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place place_length)
open GridFlagAux (scratch)
open ElementaryFixed (C cv)

def output (F : BinaryMap n m) (x : Bits n) : Bits m :=
  fun i => sampleTape x F.rows F.count (F.out i.val)

theorem output_eq {F : BinaryMap n m} {x : Bits n} {y : Bits m}
    (h : ComputesBits F x y) : output F x = y := by sorry

theorem output_computes (F : BinaryMap n m) (x : Bits n) : ComputesBits F x (output F x) := by sorry

def binary (F : BinaryMap n m) : Circuit (n+m+(F.count+3)) :=
  mapEmit F le_rfl

theorem binary_run (F : BinaryMap n m) (x : Bits n) :
    run (binary F) (ket (join (join x (zeros m)) (zeros (F.count+3)))) =
      ket (join (join x (output F x)) (zeros (F.count+3))) := by sorry

theorem binary_length (F : BinaryMap n m) : (binary F).length ≤ 12*F.count+m := by sorry

theorem binary_print {F : ∀ i, BinaryMap (f i) (g i)} (hf : Fast f) (hg : Fast g)
    (hF : BinaryPrinted F) :
    Uniform parameters (fun i => f i+g i+((F i).count+3)) (fun i => binary (F i)) := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Transport a quantum column through any contiguous part of a larger register -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

def psSlice (h : t+n≤N) := nest (widenLayout h) (turn (flat t n))

theorem psActive (h : t+n≤N) (j : Fin n) :
    (psSlice h (.inl j)).val = t+j.val := by sorry

theorem psPassive (h : t+n≤N) (i : Fin (t+(N-(t+n)))) :
    (psSlice h (.inr i)).val<t ∨ t+n≤(psSlice h (.inr i)).val := by sorry

theorem psSlice_print {N' : ℕ → ℕ} {C : ∀ q, Circuit (n' q)} (hc : Uniform parameters n' C)
    (hu : Fast t') (hw : Fast N') (h : ∀ q, t' q+n' q≤N' q) :
    Uniform parameters N' (fun q => place (psSlice (h q)) (C q)) := by sorry

def psIdle (h : t+n≤N) (x : Bits N) : Bits (t+(N-(t+n))) := fun i => x (psSlice h (.inr i))

theorem psSlot {x y : Bits N} {u : Bits n} (h : t+n≤N)
    (he : AtBits (observe y) t u) (hs : Keeps t n (observe x) (observe y)) :
    slot (psSlice h) (psIdle h x) (ket u) = ket y := by sorry

theorem psSlot_self {x : Bits N} {u : Bits n} (h : t+n≤N) (he : AtBits (observe x) t u) :
    slot (psSlice h) (psIdle h x) (ket u) = ket x := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Accum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Accumulation on all count sectors, including zero count bits -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open TMAdjoint (uniform_append uniform_dagger)
open Control GridFlagAux CountErase CountPhase
open ExactThree (zeroBits ket_norm)
open BinaryQFT (number label transform)
variable {a b κ : ℕ} {f g r s : Circuit n} {δ : ℝ}
variable {B W K : ℕ → ℕ} {F G : ∀ q, Circuit (W q)} {J : ∀ q, Fin (B q)}

def mdBits (b m : ℕ) := (Finset.univ : Finset (Fin b)).filter (fun j => j.val<m)

theorem mdBits_end (b : ℕ) : mdBits b b = Finset.univ := by sorry

theorem mdBits_next (h : m<b) :
    mdBits b (m+1) = insert ⟨m,h⟩ (mdBits b m) := by sorry

theorem mdAccum (v : Bits b → Space n) (hδ : 0≤δ)
    {C : Fin b → Circuit n} (hq : ∀ j, quiet (C j))
    (h : ∀ j i, ‖run (f ++ C j ++ dagger f) (v i) - root j ^ number i • v i‖ ≤ δ)
    (m : ℕ) (hm : m≤b) :
    ∃ R : Bits b → UnitaryOn n,
      (∀ t w, run (rowRange (mdStep f C) m) (branch t (clean n 3 w)) =
        branch t (clean n 3 (R t w))) ∧
      ∀ i t, ‖R t (v i) - letters t (mdBits b m) ^ number i • v i‖ ≤ (m:ℝ)*δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Copy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Retaining a copy of the common data prefix during a columnwise approximation -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open NandCompiler (join ket zeros)
open GridFlagAux Control ShuffleLift
open SmallCycleControl (bits)
open LabelConversion (Tableau)
open Tableaux (SYT)
open RefineCode (Keys sites consecutive)
open RefineKeys (weight)
open scoped Classical InnerProductSpace
variable {n d h m N w a b : ℕ} {δ ε : ℝ}
variable {f g e l t : ℕ → ℕ}

namespace PSTail

abbrev copyRoom (m a : ℕ) := m+(m+a)+3

def copyMap (hm : 0<m) (ha : a≤m) : BinaryMap m (m+a) :=
  BinaryMap.wiring (Nat.add_pos_left hm a) (joinAt m id id)
    (join_safe (seq_safe m) (fun _ hi => hi.trans_le ha))

def copy (hm : 0<m) (ha : a≤m) : Circuit (copyRoom m a) :=
  codec (copyMap hm ha) (BinaryMap.fst hm a)

theorem copyMap_run (hm : 0<m) (ha : a≤m) {x : Bits m} {z : Bits a}
    (he : ∀ i : Fin a, x (Fin.castLE ha i) = z i) :
    ComputesBits (copyMap hm ha) x (join x z) := by sorry

theorem active_fit (m a : ℕ) : m+a ≤ copyRoom m a := by sorry

theorem copy_run (hm : 0<m) (ha : a≤m) {x : Bits n} {z : Bits a}
    (hn : n≤m) (he : ∀ i : Fin a, Reach.zeroFill m x (Fin.castLE ha i) = z i) :
    run (copy hm ha) (basisPad (copyRoom m a) x) =
      ReachPad (active_fit m a) (slot (flat m a) z (basisPad m x)) := by sorry

theorem copy_head (hm : 0<m) (ha : a≤m) (z : Bits a) :
    run (copy hm ha) (basisPad (copyRoom m a) z) =
      ReachPad (active_fit m a) (slot (flat m a) z (basisPad m z)) := by sorry

theorem copy_joint (hm : 0<m) (ha : a≤m) (z : Bits a) (y : Bits w) (hw : a+w≤m) :
    run (copy hm ha) (basisPad (copyRoom m a) (join z y)) =
      ReachPad (active_fit m a) (slot (flat m a) z (basisPad m (join z y))) := by sorry

theorem copy_cost (hm : 0<m) (ha : a≤m) : (copy hm ha).length ≤ m + 2*(m+a) := by sorry

theorem copy_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (ha : ∀ q, g q≤f q) :
    Uniform parameters (fun q => copyRoom (f q) (g q)) (fun q => copy (hm q) (ha q)) := by sorry

end PSTail
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The addressed order circuit with and without an incoming payload -/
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
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

theorem psSpan_pos (hn : 2≤n) (d h : ℕ) : 0<psSpan n d h := by sorry

theorem psOrderWidth_pos (n d h : ℕ) : 0<psOrderWidth n d h := by sorry

namespace PSOrder

abbrev orderCost (n d h : ℕ) := stableCost n (psKeyWidth n d h) (psPayloadWidth n)

def orderRows (n d h : ℕ) (c : Bool) :=
  stableRows (temp n d h) n (psKeyWidth n d h) (psPayloadWidth n)
    (keyPorts n d h c) (payPorts n d h c)

def orderBank (n d h : ℕ) (c : Bool) :=
  stableBank (temp n d h) n (psKeyWidth n d h) (psPayloadWidth n)
    (keyPorts n d h c) (payPorts n d h c)

theorem orderReady (n d h : ℕ) (c : Bool) :
    Available (input n d h+(lettersCost n d+orderCost n d h)) n (psOrderWidth n d h)
      (orderBank n d h c) := by sorry

end PSOrder

open PSOrder

def psOrder (n d h : ℕ) (c : Bool) (hn : 2≤n) :
    BinaryMap (psSpan n d h+n) (n*psOrderWidth n d h) where
  count := lettersCost n d + orderCost n d h
  rows := concatAt (lettersCost n d) (lettersRows n d h) (orderRows n d h c)
  out := interleave (psOrderWidth n d h) (orderBank n d h c)
  pos := Nat.mul_pos (by omega) (psOrderWidth_pos _ _ _)
  safe := concat_safe (stable_safe (sym_safe n d h)) (stable_safe (ports_safe n d h c))
  ready := interleave_safe (orderReady n d h c)

theorem psOrder_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (psOrder n d h c hn) (join (psSource J K) Z) (psOrderBits c J K Z) := by sorry

def psZeroOrder (n d h : ℕ) (c : Bool) (hn : 2≤n) :=
  (psOrder n d h c hn).comp ((positiveId (psSpan_pos hn d h)).pair
    (positiveZeros (psSpan n d h) (by omega : 0<n)))

theorem psZeroOrder_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) :
    ComputesBits (psZeroOrder n d h c hn) (psSource J K)
      (psOrderBits c J K (fun _ => false)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent loading of the true row-major cell indices -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

abbrev rfWork (n p : ℕ) := rfPrecision (bits n) p
abbrev rfSpanWord (n p : ℕ) := n*rfWork n p + bits n

def rfState (n p : ℕ) (V : ℕ → ℕ) (i : ℕ) : Bits (rfSpanWord n p) :=
  let z := BitCircuit.code (BitVec.ofNat (bits n) i)
  join (n:=n*rfWork n p) (m:=bits n) (rfWord n (rfWork n p) V) z

theorem rfPoint_eq (n p N : ℕ) (V : ℕ → ℕ) (i : Fin (2^bits n)) :
    rfPoint n (bits n) p N V i=basisPad N (rfState n p V i.val) := by sorry

theorem rfGoal_eq (p N : ℕ) (A : Finset (Cell μ)) :
    rfGoal n (bits n) p N (rfTape A) =
    ∑ c ∈ A, (rfAmp (rfTape A) n (rfIndex c):ℂ) • basisPad N (rfState n p (rfTape A) (rfIndex c)) := by sorry

def rfSlice (n d p : ℕ) := rfPrefixSpan n d + rfChannelRoom n (bits n) p

def rfLocated (n d p N : ℕ) (x : Bits (rfPrefixSpan n d)) (V : ℕ → ℕ) (i : ℕ) :=
  basisPad N (join x (rfState n p V i))

def rfScatter (n d p N : ℕ) (R : BlockFlow N) (l : Fin n) : Prop :=
  ∀ {μ : Shape n} (G : SSYT μ d) (T : SYT μ), Refines G T →
    let x := rfPrefixBits ⟨μ,G⟩ l.val T
    let V := rfTape (pool G T l)
    R.step (rfLocated n d p N x V 0)
      (∑ c∈pool G T l,(rfAmp V n (rfIndex c):ℂ) • rfLocated n d p N x V (rfIndex c))

def rfApply (n d p : ℕ) : Circuit (rfSlice n d p) :=
   carry (rfPrefixSpan n d) (rfChannel n (bits n) p)

theorem rfApply_run (d p : ℕ) (l : Fin n) :
    ∃ R : BlockFlow (rfSlice n d p), R.Implements (rfApply n d p) (rfError (bits n) p) ∧
      rfScatter n d p _ R l := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Unsort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform stable restoration from the sorted-key register -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open NandCompiler (zeros)
open SchurCode (pack)
open SmallCycleControl (bits)
open RefineCode (Keys)
open LabelConversion (Packed Tableau)
variable {n m d h t w r k a b : ℕ} {J : Tableau n d} {K : Keys n h}
variable {σ : Equiv.Perm (Fin n)} {Z : Bits n} {v : ℕ → Bool}
variable {D : DataBank} {n' d' h' : ℕ → ℕ}

open PositiveRoute (permBank restored restored_ready restored_read restore_ready)

def psUnsort (h : ℕ) (hn : 2≤n) (hd : 2≤d) : BinaryMap (psSortedWidth n d h) (psSpan n d h) where
  count := stableCost n (bits n) h
  rows := stableRows (psSortedWidth n d h) n (bits n) h (permBank n d h) (PositiveRoute.keyBank n d h)
  out := joinAt (compactCellsSize n d) id (interleave h (restored n d h))
  pos := Nat.add_pos_left (compactCellsPos hn hd) _
  safe := stable_safe (restore_ready n d h)
  ready := join_safe ((seq_safe _).weaken
    (((Nat.le_add_right (compactCellsSize n d) (n*h)).trans (Nat.le_add_right ..)).trans
      (Nat.le_add_right ..))) (interleave_safe (restored_ready n d h))

theorem psUnsort_run (h : ℕ) (hn : 2≤n) (hd : 2≤d) (J : Tableau n d) (K : Keys n h) :
    ComputesBits (psUnsort h hn hd) (psSorted J K) (join (decodeData J) (psKeys K)) := by sorry

theorem psUnsort_count (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psUnsort h hn hd).count = stableCost n (bits n) h := by sorry

theorem psUnsort_bound (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psUnsort h hn hd).count ≤ 25 * joinMass n (bits n) h := by sorry

theorem psUnsort_print (hf : Fast n') (hg : Fast d') (hh : Fast h')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => psUnsort (h' q) (hn q) (hd q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Grover Queue
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A table query sharing the amplification workspace -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place place_length promote pack)
open ShuffleLift (slot slot_ket slot_run)

def bank (N r a : ℕ) : Model.Layout (N+r+a) (a+r) N :=
  promote (turn (flat (N+r) a)) (turn (flat N r))

theorem bank_pack (x : Bits N) (y : Bits r) (i : Bits a) :
    pack (bank N r a) x (join i y) = join (join x y) i := by sorry

theorem bank_address (N r a : ℕ) (j : Fin (a+r)) :
    (bank N r a (.inl j)).val = if j.val<a then N+r+j.val else N+(j.val-a) := by sorry

def queue (T : Circuit (a+u)) (N : ℕ) (h : u≤r) : Circuit (N+r+a) :=
  place (bank N r a) (widen (Nat.add_le_add_left h a) T)

theorem queue_length (T : Circuit (a+u)) (N : ℕ) (h : u≤r) :
    (queue T N h).length = T.length := by sorry

theorem queue_run (T : Circuit (a+u)) (h : u≤r) (i j : Bits a)
    (hT : run T (ket (join i (zeros u))) = ket (join j (zeros u))) (v : Space N) :
    run (queue T N h) (branch i (clean N r v)) = branch j (clean N r v) := by sorry

theorem queue_print {T : ∀ i, Circuit (f i+g i)} (ha : Fast f) (hN : Fast h) (hr : Fast l)
    (hT : Uniform parameters _ T) (hu : ∀ i, g i≤l i) :
    Uniform parameters (fun i => h i+l i+f i) (fun i => queue (T i) (h i) (hu i)) := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end
