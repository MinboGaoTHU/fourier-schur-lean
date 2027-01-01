import Reference.Uniformity.PositiveLoad
import Reference.CircuitAssembly.CountRates
import Reference.CircuitAssembly.Dyadic
import Reference.CircuitAssembly.DyadicRows

-- Small Uniform Chronology Positive Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Indexing two consecutive records including sentinel -/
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

abbrev psStride (a b e : ℕ) := a+b+1+e

def psRecord (u : Bits a) (x : Bits b) (f : Bool) (e : ℕ) : Bits (psStride a b e) :=
  join (join (join u x) (psFlag f)) (zeros e)

def psRecords (U : ℕ → Bits a) (s : Fin m → Bits b) (z : Bits m) (e : ℕ) :
    Bits (psRack m a b e) :=
  join (SchurCode.pack (fun i => psRecord (U i.val) (s i) (z i) e)) (U m)

def psTwo (u : Bits a) (x : Bits b) (f : Bool) (e : ℕ) (y : Bits a) :=
  join (psRecord u x f e) y

theorem psPair_fit (i : Fin m) (a b e : ℕ) :
    i.val*psStride a b e+(psStride a b e+a) ≤ psRack m a b e := by sorry

variable {U V₀ : ℕ → Bits a} {s₀ : Fin m → Bits b} {z₀ z₁ : Bits m}

theorem psRecord_at (U : ℕ → Bits a) (s₀ : Fin m → Bits b) (z₀ : Bits m) (e : ℕ) (i : Fin m) :
    AtBits (observe (psRecords U s₀ z₀ e)) (i.val*psStride a b e)
      (psRecord (U i.val) (s₀ i) (z₀ i) e) := by sorry

theorem psHead_at (U : ℕ → Bits a) (s₀ : Fin m → Bits b) (z₀ : Bits m) (e : ℕ) (hk : k≤m) :
    AtBits (observe (psRecords U s₀ z₀ e)) (k*psStride a b e) (U k) := by sorry

theorem psTwo_at (U : ℕ → Bits a) (s₀ : Fin m → Bits b) (z₀ : Bits m) (e : ℕ) (i : Fin m) :
    AtBits (observe (psRecords U s₀ z₀ e)) (i.val*psStride a b e)
      (psTwo (U i.val) (s₀ i) (z₀ i) e (U (i.val+1))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Cancel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Inverse binary Fourier cancellation restricted to the clean parking register -/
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

theorem mdColumn (v : Space n) (i : Bits b) :
    run (high n (dagger (transform b))) (branch i v) =
      ∑ y, inverseColumn i y • branch y v := by sorry

theorem mdSplit (v : Space n) (i t : Bits b) {c : Circuit (n+3+b)}
    {R : Bits b → UnitaryOn n}
    (hr : ∀ y w, run c (branch y (clean n 3 w)) = branch y (clean n 3 (R y w))) :
    split (flat (n+3) b) (run c
      (run (high (n+3) (dagger (transform b))) (branch i (clean n 3 v)))) t =
      inverseColumn i t • clean n 3 (R t v) := by sorry

theorem mdCancel (c : Circuit (n+3+b)) (i : Bits b) (v : Space n) (R : Bits b → UnitaryOn n)
    (hr : ∀ y w, run c (branch y (clean n 3 w)) = branch y (clean n 3 (R y w)))
    (hδ : 0 ≤ δ)
    (h : ∀ t, ‖R t v - ZMod.stdAddChar (label b t * label b i) • v‖ ≤ δ) :
    ‖run (CountErase.erase (n:=n+3) (b:=b) c) (branch i (clean n 3 v)) -
      branch (zeroBits b) (clean n 3 v)‖ ≤ δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Retain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From column errors to coherent error, using a retained data register -/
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

def retain (hm : 0<m) (ha : a≤m) (F : Circuit m) : Circuit (copyRoom m a) :=
  copy hm ha ++ widen (active_fit m a) (place (flat m a) F) ++ dagger (copy hm ha)

theorem retain_cost (hm : 0<m) (ha : a≤m) (F : Circuit m) :
    (retain hm ha F).length ≤ F.length + 2*(m+2*(m+a)) := by sorry

theorem retain_print {F : ∀ q, Circuit (f q)}
    (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (ha : ∀ q, g q≤f q)
    (hF : Uniform parameters f F) :
    Uniform parameters (fun q => copyRoom (f q) (g q)) (fun q => retain (hm q) (ha q) (F q)) := by sorry

variable {α : Type} [Fintype α]

theorem retain_sq (hm : 0<m) (ha : a≤m) (F : Circuit m) (r : α → Bits a)
    (hr : Function.Injective r) (x y : α → Space m) (X Y : α → Space (copyRoom m a))
    (hx : ∀ i, run (copy hm ha) (X i) =
      ReachPad (active_fit m a) (slot (flat m a) (r i) (x i)))
    (hy : ∀ i, run (copy hm ha) (Y i) =
      ReachPad (active_fit m a) (slot (flat m a) (r i) (y i)))
    (ψ : α → ℂ) :
    ‖run (retain hm ha F) (∑ i, ψ i • X i) - ∑ i, ψ i • Y i‖^2 =
      ∑ i, ‖ψ i‖^2 * ‖run F (x i) - y i‖^2 := by sorry

theorem retain_run (hm : 0<m) (ha : a≤m) (F : Circuit m) (r : α → Bits a)
    (hr : Function.Injective r) (x y : α → Space m) (X Y : α → Space (copyRoom m a))
    (hx : ∀ i, run (copy hm ha) (X i) =
      ReachPad (active_fit m a) (slot (flat m a) (r i) (x i)))
    (hy : ∀ i, run (copy hm ha) (Y i) =
      ReachPad (active_fit m a) (slot (flat m a) (r i) (y i)))
    (hδ : 0≤δ) (he : ∀ i, ‖run F (x i)-y i‖ ≤ δ) (ψ : α → ℂ) :
    ‖run (retain hm ha F) (∑ i, ψ i • X i) - ∑ i, ψ i • Y i‖ ≤ δ * ‖WithLp.toLp 2 ψ‖ := by sorry

end PSTail
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Ports TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary-time calculation of physical addresses and widths for both branches -/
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

theorem psSpan_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psSpan (f q) (g q) (e q)) := by sorry

theorem psBlockWidth_fast (hg : Fast g) (he : Fast e) :
    Fast (fun q => psBlockWidth (g q) (e q)) := by sorry

theorem psKeyWidth_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psKeyWidth (f q) (g q) (e q)) := by sorry

theorem psPayloadWidth_fast (hf : Fast f) :
    Fast (fun q => psPayloadWidth (f q)) := by sorry

theorem psOrderWidth_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psOrderWidth (f q) (g q) (e q)) := by sorry

namespace PSOrder

theorem input_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => input (f q) (g q) (e q)) := by sorry

theorem temp_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => temp (f q) (g q) (e q)) := by sorry

theorem sym_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => sym (f q) (g q)) := by sorry

theorem letter_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (c : Bool) :
    BinaryBank (fun q => letter (f q) (g q) (e q) c) := by sorry

theorem col_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (c : Bool) :
    BinaryBank (fun q => col (f q) (g q) (e q) c) := by sorry

theorem row_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (c : Bool) :
    BinaryBank (fun q => row (f q) (g q) (e q) c) := by sorry

theorem keyPorts_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (c : Bool) :
    BinaryBank (fun q => keyPorts (f q) (g q) (e q) c) := by sorry

theorem payPorts_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (c : Bool) :
    BinaryBank (fun q => payPorts (f q) (g q) (e q) c) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Aligning the exact history slot with each amplified row-major choice -/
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

theorem rfSlice_fit (n d p : ℕ) : rfPrefixSpan n d+rfSpanWord n p≤rfSlice n d p := by sorry

theorem rfLocated_lift (h : rfSlice n d p ≤ N) (x : Bits (rfPrefixSpan n d)) (V : ℕ → ℕ)
    (i : ℕ) :
    ReachPad h (rfLocated n d p _ x V i)=rfLocated n d p N x V i := by sorry

theorem rfScatter.lift {R : BlockFlow (rfSlice n d p)}
    (h : rfScatter n d p _ R l) (hw : rfSlice n d p≤N) :
    rfScatter n d p N (R.lift hw) l := by sorry

def rfRoom (n d p : ℕ) := rfSlice n d p + rfPortsWidth n d (rfWork n p)
theorem rfRoomL (n d p : ℕ) : rfSlice n d p ≤ rfRoom n d p := by sorry

theorem rfRoomR (n d p : ℕ) : rfPortsWidth n d (rfWork n p) ≤ rfRoom n d p := by sorry

theorem rfRoom_fit (n d p : ℕ) : rfPrefixSpan n d ≤ rfRoom n d p := by sorry

def rfRoute (d p : ℕ) (l : Fin n) : Circuit (rfRoom n d p) :=
  widen (rfRoomR n d p) (rfPorts n d (rfWork n p) l.val l.isLt (rfPrecision_pos _ _))

def rfPath (p : ℕ) (G : SSYT μ d) (k : ℕ) (T : SYT μ) : Space (rfRoom n d p) :=
  basisPad _ (rfPrefixBits ⟨μ,G⟩ k T)

theorem rfRoute_start (p : ℕ) (l : Fin n) (ht : Refines G T) :
    run (rfRoute d p l) (rfPath p G l.val T) =
      rfLocated n d p _ (rfPrefixBits ⟨μ,G⟩ l.val T) (rfTape (pool G T l)) 0 := by sorry

theorem rfRoute_end (p : ℕ) (l : Fin n) (c : Cell μ) (hu : U ∈ child G T l c) :
    run (rfRoute d p l) (rfPath p G (l.val+1) U) =
      rfLocated n d p _ (rfPrefixBits ⟨μ,G⟩ l.val T) (rfTape (pool G T l)) (rfIndex c) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Count Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stable sort of count words with one payload plane per mode -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Route
open NandCompiler (zeros)
variable {u : ℕ → Bool} {x : Labels m} {y : Fin m → BitVec n}

abbrev ix (m : ℕ) := SmallCycleControl.bits m
abbrev src (m n : ℕ) := m*n+m*bits m
abbrev body (m n t : ℕ) := m*n+t+m*bits m
abbrev part (m n t : ℕ) := body m n t+m*bits m
abbrev dst (m n t : ℕ) := part m n t+m*ix m

def data (y : Fin m → BitVec n) := SchurCode.pack (fun i => code (y i))
def source (x : Labels m) (y : Fin m → BitVec n) := join (data y) (label x)
def dest (t : ℕ) (x : Labels m) (y : Fin m → BitVec n) :=
  join (join (join (join (data (y ∘ Tuple.sort x)) (zeros t)) (label (sorted x))) (label x))
    (imageBits (ix m) (Tuple.sort x))

theorem bits_pos (hm : 2≤m) : 0 < bits m := by sorry

theorem span_pos (hm : 2≤m) : 0 < m*bits m := by sorry

def records (x : Labels m) (y : Fin m → BitVec n) : RoutingRecord.Data (bits m) n m :=
  fun i => ((x i).toFin,(y i).toFin)

def inputX (m n : ℕ) := wordAt (m*n) (bits m)
def inputY (n : ℕ) := wordAt 0 n
def sortedData (m n : ℕ) := stableBank (src m n) m (bits m) n (inputX m n) (inputY n)

theorem ready (m n : ℕ) : ReadyRows (src m n) (bits m) n m (inputX m n) (inputY n) := by sorry

theorem inputs (h : AtBits u 0 (source x y)) :
    RecordInputs u (records x y) (inputX m n) (inputY n) := by sorry

theorem run (hx : AtBits u 0 (source x y))
    (hr : Runs (src m n) (stableCost m (bits m) n)
      (stableRows (src m n) m (bits m) n (inputX m n) (inputY n)) u) :
    StableValues u (records x y) (Tuple.sort x) (sortedData m n) := by sorry

end Route

end FourierSchur.MainCount

end
end

-- Small Uniform Chronology Positive Route Extract
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Extracting sorted keys and their original addresses from the sorted records -/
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

namespace PositiveRoute

abbrev gatheredWidth (n d h : ℕ) := compactCellsSize n d + n*psOrderWidth n d h

def orderPort (n d h i : ℕ) :=
  beyond (psPayloadWidth n) (wordAt (compactCellsSize n d) (psOrderWidth n d h) i)

def rankPort (n d h i : ℕ) :=
  beyond (SmallValid.bits n) (beyond (bits n) (orderPort n d h i))

theorem orderPort_safe (n d h : ℕ) :
    Available (gatheredWidth n d h) n (bits n+psKeyWidth n d h) (orderPort n d h) := by sorry

theorem rankPort_safe (n d h : ℕ) :
    Available (gatheredWidth n d h) n h (rankPort n d h) := by sorry

def extractPorts (n d h : ℕ) :=
  joinAt (psSpan n d h) (joinAt (compactCellsSize n d) id (interleave h (rankPort n d h)))
    (interleave (bits n) (orderPort n d h))

theorem extract_ready (n d h : ℕ) :
    Accepts (gatheredWidth n d h) (psSortedWidth n d h) (extractPorts n d h) := by sorry

def extractMap (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    BinaryMap (gatheredWidth n d h) (psSortedWidth n d h) :=
  BinaryMap.wiring (Nat.add_pos_left (Nat.add_pos_left (compactCellsPos hn hd) _) _)
    (extractPorts n d h) (extract_ready n d h)

theorem extract_run (h : ℕ) (hn : 2≤n) (hd : 2≤d) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (extractMap h hn hd)
      (join (decodeData J) (psOrderBits false J K Z)) (psSorted J K) := by sorry

end PositiveRoute

end FourierSchur.SmallUniform

end
end

-- Main Grover Desk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Move the constant field inside the clean workspace -/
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

open Control (place place_length promote nest pack)
open ShuffleLift (slot slot_ket slot_run)
open LinearOccupationRetained (flip pack_flip clean_zero)

def desk (N a b : ℕ) : Model.Layout (N+a+b) (N+(b+a)) 0 :=
  promote (nest (flat (N+a) b) (flat N a)) (flip b a)

theorem desk_pack (x : Bits N) (i : Bits b) (z : Bits a) :
    pack (desk N a b) (zeros 0) (join x (join i z)) = join (join x z) i := by sorry

theorem desk_address (N a b : ℕ) (j : Fin (N+(b+a))) :
    (desk N a b (.inl j)).val =
      if j.val<N then j.val else if j.val<N+b then j.val+a else j.val-b := by sorry

theorem desk_print {A : ∀ i, Circuit (f i+(g i+h i))} (hN : Fast f) (hb : Fast g) (ha : Fast h)
    (hA : Uniform parameters _ A) :
    Uniform parameters (fun i => f i+h i+g i)
      (fun i => place (desk (f i) (h i) (g i)) (A i)) := by sorry

theorem desk_slot (x : Space N) (i : Bits b) (a : ℕ) :
    slot (desk N a b) (zeros 0) (branch (join i (zeros a)) x) = branch i (clean N a x) := by sorry

theorem desk_error (A : Circuit (N+(b+a))) (i : Bits b) (x y : Space N) :
    ‖run (place (desk N a b) A) (branch i (clean N a x)) - branch i (clean N a y)‖ =
    ‖run A (branch (join i (zeros a)) x) - branch (join i (zeros a)) y‖ := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Through
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Untouched wires agree outside one loaded site and the next head -/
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

variable {U V₀ : ℕ → Bits a} {s₀ : Fin m → Bits b} {z₀ z₁ : Bits m}

theorem psJoin_congr {x y : Bits n} (u : Bits b)
    (h : ∀ i : Fin n, a≤ i.val → x i=y i) (j : Fin (n+b)) (he : a≤j.val) :
    join x u j=join y u j := by sorry

theorem psRecord_congr {x y : Bits a} (u : Bits b) (f : Bool) (e : ℕ) (j : Fin (psStride a b e))
    (he : a≤j.val) : psRecord x u f e j = psRecord y u f e j := by sorry

theorem psThrough (i : Fin m) (e : ℕ) (s₀ : Fin m → Bits b)
    (hu : ∀ l, l≠i.val+1 → U l=V₀ l)
    (hz : ∀ j, j≠i → z₀ j=z₁ j) :
    Keeps (i.val*psStride a b e) (psStride a b e + a)
      (observe (psRecords U s₀ z₀ e)) (observe (psRecords V₀ s₀ z₁ e)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Erase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent count erasure with a binary-uniform printer and a common vacuum circuit -/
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

def mdErase (f : Circuit n) (C : Fin b → Circuit n) :=
  CountErase.erase (n:=n+3) (b:=b) (mdRange f C)

theorem mdErase_run (v : Bits b → Space n) (hδ : 0≤δ)
    {C : Fin b → Circuit n} (hq : ∀ j, quiet (C j))
    (h : ∀ j i, ‖run (f ++ C j ++ dagger f) (v i) - root j ^ number i • v i‖ ≤ δ)
    (i : Bits b) :
    ‖run (mdErase f C) (branch i (clean n 3 (v i))) -
      branch (zeroBits b) (clean n 3 (v i))‖ ≤ (b:ℝ)*δ := by sorry

theorem mdErase_fee (f : Circuit n) (C : Fin b → Circuit n) (h : ∀ j, (C j).length ≤ k) :
    (mdErase f C).length ≤ b*(2*f.length + 29*k + 4) + 2*(b^2+b) := by sorry

theorem mdErase_print {C : ∀ q, Fin (B q) → Circuit (W q)}
    (hw : Fast W) (hb : Fast B) (hp : ∀ q, 0<B q) (hf : Uniform parameters W F)
    (hc : ∀ {L : ℕ → ℕ} (_ : Fast L) {I : ∀ q, Fin (B (L q))},
      Fast (fun q => (I q).val) →
        Uniform parameters (fun q => W (L q)) (fun q => C (L q) (I q))) :
    Uniform parameters (fun q => W q+3+B q) (fun q => mdErase (F q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Uniform coherent preparation of the canonical history state -/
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

abbrev psCoherentRoom (N n d : ℕ) :=
  PSTail.copyRoom (psTailRoom N n) (compactCellsSize n d)

namespace PSTail

theorem room_pos (N n : ℕ) : 0 < psTailRoom N n := by sorry

theorem prefix_fit (hN : psSpan n d h + n*bits n ≤ N) :
    compactCellsSize n d + n*bits n ≤ psTailRoom N n := by sorry

theorem target_copy (hm : 0<m) (ha : compactCellsSize n d≤m)
    (hw : compactCellsSize n d + n*bits n ≤ m) (J : Tableau n d) :
    run (copy hm ha) (psTailTarget (copyRoom m (compactCellsSize n d)) J) =
    ReachPad (active_fit m (compactCellsSize n d))
      (slot (flat m (compactCellsSize n d)) (decodeData J) (psTailTarget m J)) := by sorry

theorem label_fit (hN : psSpan n d h + n*bits n ≤ N) :
    compactCellsSize n d ≤ psTailRoom N n := by sorry

end PSTail

def psCoherentTail (n d h : ℕ) (hN : psSpan n d h + n*bits n ≤ N)
    (P A Q : Circuit N) : Circuit (psCoherentRoom N n d) :=
  PSTail.retain (PSTail.room_pos N n) (PSTail.label_fit hN) (psTail n d h hN P A Q)

theorem psCoherentTail_run {P A Q : Circuit N} (L : ℕ)
    (hN : psSpan n d (4*L) + n*bits n ≤ N)
    (hp : psKeysClose n d (4*L) false P δ) (ha : psSortExact n d (4*L) A)
    (hq : psKeysClose n d (4*L) true Q δ) (hδ : 0≤δ) (ψ : Tableau n d → ℂ) :
    ‖run (psCoherentTail n d (4*L) hN P A Q)
        (∑ J, ψ J • basisPad (psCoherentRoom N n d) (decodeData J)) -
      ∑ J, ψ J • psTailTarget (psCoherentRoom N n d) J‖ ≤
      (2*δ + (n:ℝ)/((2:ℝ)^L)^2) * ‖WithLp.toLp 2 ψ‖ := by sorry

theorem psCoherentTail_cost (hN : psSpan n d h + n*bits n ≤ N) (P A Q : Circuit N) :
    (psCoherentTail n d h hN P A Q).length ≤ P.length + A.length + Q.length + 2*(n*bits n) +
       2*(psTailRoom N n + 2*(psTailRoom N n + compactCellsSize n d)) := by sorry

theorem psCoherentRoom_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => psCoherentRoom (l q) (f q) (g q)) := by sorry

theorem psCoherentTail_print {P A Q : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (he : Fast e) (hl : Fast l)
    (hN : ∀ q, psSpan (f q) (g q) (e q) + f q*bits (f q) ≤ l q)
    (hp : Uniform parameters l P) (ha : Uniform parameters l A) (hq : Uniform parameters l Q) :
    Uniform parameters (fun q => psCoherentRoom (l q) (f q) (g q))
      (fun q => psCoherentTail (f q) (g q) (e q) (hN q) (P q) (A q) (Q q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation and near-linear gate counts for both order circuits -/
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

open PSOrder

theorem psOrder_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psOrder (f q) (g q) (e q) c (hn q)) := by sorry

theorem psZeroOrder_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psZeroOrder (f q) (g q) (e q) c (hn q)) := by sorry

theorem psOrder_bound (hn : 2≤n) (d h : ℕ) (c : Bool) :
    (psOrder n d h c hn).count ≤ 50*joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by sorry

theorem psZeroOrder_bound (hn : 2≤n) (d h : ℕ) (c : Bool) :
    (psZeroOrder n d h c hn).count ≤ 51*joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Insert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The full sequence of coherent insertions and terminal amplitude formula -/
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

def rfStep (d p : ℕ) (l : Fin n) : Circuit (rfRoom n d p) :=
  rfRoute d p l ++ widen (rfRoomL n d p) (rfApply n d p) ++ dagger (rfRoute d p l)

theorem rfStep_action (d p : ℕ) (l : Fin n) :
    ∃ R : BlockFlow (rfRoom n d p), R.Implements (rfStep d p l) (rfError (bits n) p) ∧
      ∀ {μ : Shape n} (G : SSYT μ d), StripTransfer G l R (rfPath p G) := by sorry

def rfStage (n d p i : ℕ) : Circuit (rfRoom n d p) :=
  if h : i<n then rfStep d p ⟨i,h⟩ else []

def rfPrepare (n d p : ℕ) := (List.range n).flatMap (rfStage n d p)

theorem rfPrepare_action (n d p : ℕ) :
    ∃ R : BlockFlow (rfRoom n d p),
      R.Implements (rfPrepare n d p) (n*rfError (bits n) p) ∧
      ∀ {μ : Shape n} (G : SSYT μ d), R.step (rfPath p G 0 (Tableaux.standardize G))
        (∑ T, ((Canonical.vectors μ G).coeff T:ℂ) • rfPath p G n T) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Count Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A reversible sorting payload with a clean work register -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Route
open NandCompiler (zeros)
variable {u : ℕ → Bool} {x : Labels m} {y : Fin m → BitVec n}

def forward (hm : 2≤m) (n t : ℕ) : BinaryMap (src m n) (dst m n t) where
  count := stableCost m (bits m) n
  rows := stableRows (src m n) m (bits m) n (inputX m n) (inputY n)
  out := joinAt (part m n t) (joinAt (body m n t) (joinAt (m*n+t)
    (joinAt (m*n) (interleave n (sortedData m n)) (fun _ => src m n))
    (interleave (bits m) (keyBank n m (sortedData m n)))) (fun i => m*n+i))
    (interleave (ix m) (placeBank n (sortedData m n)))
  pos := Nat.add_pos_left (Nat.add_pos_right _ (span_pos hm)) _
  safe := stable_safe (ready _ _)
  ready := by
    have hb := stable_before (ready m n)
    have h : 0 < stableCost m (bits m) n := Nat.add_pos_left (by decide) _
    refine join_safe (join_safe (join_safe (join_safe (interleave_safe ?_)
      (fun _ _ => Nat.lt_add_of_pos_right h)) (interleave_safe ?_))
      ((seq_at _ _).weaken (Nat.le_add_right ..))) (interleave_safe ?_)
    · intro i hi
      exact (split_safe (d:=ix m+bits m)
        (split_safe (d:=1) (hb i hi)).1).1
    · intro i hi
      exact (split_safe (w:=ix m) (d:=bits m) (split_safe (w:=n)
        (split_safe (d:=1) (hb i hi)).1).2).2
    · intro i hi
      exact (split_safe (w:=ix m) (d:=bits m) (split_safe (w:=n)
        (split_safe (d:=1) (hb i hi)).1).2).1

theorem forward_run (hm : 2≤m) (t : ℕ) (x : Labels m) (y : Fin m → BitVec n) :
    ComputesBits (forward hm n t) (source x y) (dest t x y) := by sorry

end Route

end FourierSchur.MainCount

end
end

-- Main Grover Align
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preservation of the basis error under exact reindexing and sign conversion -/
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

open Control (place)
open ExactThree (zeroBits)

def align (h : N=m) (A : Circuit (N+a)) : Circuit (m+a) := h ▸ A

theorem align_length (h : N=m) (A : Circuit (N+a)) :
    (align h A).length = A.length := by sorry

theorem align_print {A : ∀ i, Circuit (f i+h i)} (he : ∀ i, f i=g i)
    (ha : Uniform parameters _ A) :
    Uniform parameters (fun i => g i+h i) (fun i => align (he i) (A i)) := by sorry

theorem align_error (h : N=m) (hn : n≤N) (hm : n≤m) (A : Circuit (N+a)) (i : Bits a)
    (v : Space n) :
    ‖run (align h A) (branch i (ket (zeroBits m))) - branch i (ReachPad hm v)‖ =
    ‖run A (branch i (ket (zeroBits N))) - branch i (ReachPad hn v)‖ := by sorry

theorem pair_error (A D : Circuit N) (x y : Space N) :
    ‖run (D ++ A ++ dagger D) x - y‖ = ‖run A (run D x) - run D y‖ := by sorry

theorem sign_error (A : Circuit (n+t+b)) (C : Circuit n) (i : Bits b) (x y : Space n)
    (h : run C x = y) :
    ‖run (A ++ place (flat (n+t) b) (place (flat n t) C))
        (branch i (ket (zeroBits (n+t)))) - branch i (clean n t y)‖ =
    ‖run A (branch i (ket (zeroBits (n+t)))) - branch i (clean n t x)‖ := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end
