import Reference.PulseCircuits.PaddedClock
import Reference.SparsePulses.SampleFull
import Reference.Interactions.LinkPlan
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.PulseGeneration.GuardBank
import Reference.Recursion.RecursionNodeBatch
import Reference.Interactions.NextBandFinish
import Reference.SparsePulses.BridgeTrajectory
import Reference.Interactions.PriceChecked
import Reference.SparsePulses.PlaceProgram
import Reference.AlphabetCircuits.SignalPort

-- Original Alphabet Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preparing a physical port from an arbitrary wire list

One CNOT per destination bit, with a charged uniform printer. The source
order may include repetitions and need not be monotone. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Port
open Model NandCompiler EffectiveLibraryBits
open Toffoli (basis flipAt flip_other flip_same perm cx)
open SmallUniform (controlNot controlNot_action uniform_two print_perm indexed uniform_range)
open SmallEraseTM (parameters)
open SignalCopy (loc loc_fast)
open GridPrinter (fadd)
variable {M s : ℕ}

def link (r : Fin s → Fin M) (i : Fin s) : Gate (M+s) :=
  controlNot (left M s (r i)) (right M s i) (separate M s _ i)

theorem setting (r : Fin s → Fin M) (i : Fin s) (x : Bits M) (y : Bits s) :
    run [link r i] (ket (join x y)) =
      ket (join x (Function.update y i (y i ^^ x (r i)))) := by sorry

def row (hs : 1 ≤ s) (r : Fin s → Fin M) (i : ℕ) := [link r (loc hs i)]
def part (hs : 1 ≤ s) (r : Fin s → Fin M) (n : ℕ) := (List.range n).flatMap (row hs r)
def program (hs : 1 ≤ s) (r : Fin s → Fin M) := part hs r s

theorem part_action (hs : 1 ≤ s) (r : Fin s → Fin M) (n : ℕ) (hn : n ≤ s) (x : Bits M) :
    run (part hs r n) (ket (join x (zeros s))) = ket (join x (Select.upto n (x ∘ r))) := by sorry

theorem action (hs : 1 ≤ s) (r : Fin s → Fin M) (x : Bits M) :
    run (program hs r) (ket (join x (zeros s))) = ket (join x (x ∘ r)) := by sorry

theorem length (hs : 1 ≤ s) (r : Fin s → Fin M) : (program hs r).length = s := by sorry

variable {W N : ℕ → ℕ} {r : ∀ x, Fin (W x) → Fin (N x)}

theorem uniform (hs : ∀ x, 1 ≤ W x) (hf : Fast W) (hN : Fast N)
    (hr : Fast (Select.addr hs r)) :
    Generation.Uniform parameters (fun x => N x+W x) (fun x => program (hs x) (r x)) := by sorry

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical command decoder for the tensor-power input

The source layout is live data followed by the selected clocks, followed
by the six static controls per pulse. The target is the precise bit encoding
of Header, with no decoding of the time by the classical printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Port
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket)
open PulseSlot (Header)
open BitCircuit (width code)
open GridTensorCore (read read_at)
open Hot (rows)
variable {m n τ : ℕ}

abbrev span (τ : ℕ) := 1+(1+(1+(1+(τ+2))))
abbrev carrier (m n τ : ℕ) := (m+n*(τ+2))+n*6

def flag (m τ : ℕ) (j : Fin n) (b : Fin 6) : Fin (carrier m n τ) :=
  right (m+n*(τ+2)) (n*6) (rows n 6 ⟨j,b⟩)

def tick (m : ℕ) (j : Fin n) (b : Fin (τ+2)) : Fin (carrier m n τ) :=
  left (m+n*(τ+2)) (n*6) (right m (n*(τ+2)) (rows n (τ+2) ⟨j,b⟩))

def source (m τ : ℕ) (j : Fin n) (i : Fin (span τ)) : Fin (carrier m n τ) :=
  if h : i.val < 4 then flag m τ j ⟨i.val,by omega⟩
  else tick m j ⟨i.val-4,by have hi := i.isLt; unfold span at hi; omega⟩

theorem flag_at (x : Bits m) (y : Bits (n*(τ+2))) (z : Bits (n*6))
    (j : Fin n) (b : Fin 6) :
    join (join x y) z (flag m τ j b) = read (rows n 6) z j b := by sorry

theorem tick_at (x : Bits m) (y : Bits (n*(τ+2))) (z : Bits (n*6))
    (j : Fin n) (b : Fin (τ+2)) :
    join (join x y) z (tick m j b) = read (rows n (τ+2)) y j b := by sorry

theorem head_bit {d : ℕ} {f : Bits (1+d)} {b : Bool} {y : Bits d}
    (ho : f (left 1 d 0) = b) (ht : f ∘ right 1 d = y) :
    f = join (code b) y := by sorry

theorem source_flag (j : Fin n) (i : Fin (span τ)) (b : Fin 6) (hb : i.val = b.val)
    (h : b.val < 4) : source m τ j i = flag m τ j b := by sorry

theorem source_tick (j : Fin n) (i : Fin (span τ)) (b : Fin (τ+2)) (hb : i.val = 4+b.val) :
    source m τ j i = tick m j b := by sorry

theorem gather (x : Bits m) (y : Bits (n*(τ+2))) (z : Bits (n*6))
    (j : Fin n) (v : BitVec (τ+2)) (hy : read (rows n (τ+2)) y j = code v) :
    (join (join x y) z) ∘ source m τ j =
      code (Commands.header (read (rows n 6) z j) v) := by sorry

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Empty Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Direct physical wiring for the zero-length flag of a compacted group

A leading flag, both signal matrices, the length and the word are
followed by the cleaned comparison workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
variable {s n w : ℕ}

abbrev room (s n w : ℕ) := s+(n+1+w)
abbrev total (s n w : ℕ) := (1+room s n w)+(n+1)

def compareAddr (s n w k : ℕ) : ℕ :=
  if k < n+1 then 1+(s+k)
  else if k = n+1 then 0 else (1+(s+(n+1+w)))+(k-(n+1+1))

def keepAddr (s n i : ℕ) : ℕ := if i < s then 1+i else 1+(s+(n+1+(i-s)))

def offset (s n w : ℕ) : Fin (testWidth n) ⊕ Fin (s+w) → Fin (total s n w)
  | .inl k => ⟨compareAddr s n w k.val,by
      have hk := k.isLt
      unfold testWidth at hk
      unfold total room compareAddr
      split_ifs <;> omega⟩
  | .inr i => ⟨keepAddr s n i.val,by
      have hi := i.isLt
      unfold total room keepAddr
      split_ifs <;> omega⟩

theorem offset_injective (s n w : ℕ) : Function.Injective (offset s n w) := by sorry

def layout (s n w : ℕ) : Layout (total s n w) (testWidth n) (s+w) :=
  Equiv.ofBijective (offset s n w)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨offset_injective _ _ _,by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      unfold total room testWidth
      omega⟩)

theorem active (s n w : ℕ) (i : Fin (testWidth n)) :
    (layout s n w (.inl i)).val = compareAddr s n w i.val := by sorry

theorem idle (s n w : ℕ) (i : Fin (s+w)) :
    (layout s n w (.inr i)).val = keepAddr s n i.val := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Original Alphabet Port Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Simultaneous coherent routing of all pulse fields

One physical gate is emitted per bit of the new header array. This program
only reads the selected clock and control arrays. No observation of the
word registers is made. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Port
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket)
open PulseSlot (Header)
open BitCircuit (width code)
open GridTensorCore (read read_at)
open Hot (rows)
variable {m n τ : ℕ}

def route (m n τ : ℕ) (b : Fin (n*span τ)) : Fin (carrier m n τ) :=
  let j := (rows n (span τ)).symm b
  source m τ j.1 j.2

theorem route_at (m τ : ℕ) (j : Fin n) (i : Fin (span τ)) :
    route m n τ (rows n (span τ) ⟨j,i⟩) = source m τ j i := by sorry

def table (z : Bits (n*6)) (v : Fin n → BitVec (τ+2)) : Bits (n*span τ) :=
  (read (rows n (span τ))).symm (fun j => code (Commands.header (read (rows n 6) z j) (v j)))

theorem table_at (z : Bits (n*6)) (v : Fin n → BitVec (τ+2)) (j : Fin n) :
    read (rows n (span τ)) (table z v) j =
      code (Commands.header (read (rows n 6) z j) (v j)) := by sorry

theorem complete (x : Bits m) (y : Bits (n*(τ+2))) (z : Bits (n*6))
    (v : Fin n → BitVec (τ+2)) (hy : ∀ j, read (rows n (τ+2)) y j = code (v j)) :
    join (join x y) z ∘ route m n τ = table z v := by sorry

def ports (m τ : ℕ) (hn : 1 ≤ n) : Circuit (carrier m n τ + n*span τ) :=
  program (Nat.mul_pos hn (by unfold span; omega)) (route m n τ)

theorem ports_length (m τ : ℕ) (hn : 1 ≤ n) : (ports m τ hn).length = n*span τ := by sorry

def attach (y : Bits (n*(τ+2))) (z : Bits (n*6)) (ψ : Space m) :=
  slot (flat (m+n*(τ+2)) (n*6)) z (slot (flat m (n*(τ+2))) y ψ)

def routed (y : Bits (n*(τ+2))) (z : Bits (n*6)) (v : Fin n → BitVec (τ+2)) (ψ : Space m) :=
  slot (flat (carrier m n τ) (n*span τ)) (table z v) (attach y z ψ)

theorem ports_action (hn : 1 ≤ n) (y : Bits (n*(τ+2))) (z : Bits (n*6))
    (v : Fin n → BitVec (τ+2)) (hy : ∀ j, read (rows n (τ+2)) y j = code (v j)) (ψ : Space m) :
    run (ports m τ hn) (clean _ (n*span τ) (attach y z ψ)) = routed y z v ψ := by sorry

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Empty Pack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Address verification for routing a comparison onto an interior register -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
variable {s n w : ℕ}

theorem head_addr (s n w : ℕ) (i : Fin (n+1)) :
    layout s n w (.inl (left (n+1) (1+(n+1)) i)) =
      left (1+room s n w) (n+1) (right 1 (room s n w)
        (right s (n+1+w) (left (n+1) w i))) := by sorry

theorem flag_addr (s n w : ℕ) (i : Fin 1) :
    layout s n w (.inl (right (n+1) (1+(n+1)) (left 1 (n+1) i))) =
      left (1+room s n w) (n+1) (left 1 (room s n w) i) := by sorry

theorem scratch_addr (s n w : ℕ) (i : Fin (n+1)) :
    layout s n w (.inl (right (n+1) (1+(n+1)) (right 1 (n+1) i))) =
      right (1+room s n w) (n+1) i := by sorry

theorem signal_addr (s n w : ℕ) (i : Fin s) :
    layout s n w (.inr (left s w i)) =
      left (1+room s n w) (n+1) (right 1 (room s n w) (left s (n+1+w) i)) := by sorry

theorem word_addr (s n w : ℕ) (i : Fin w) :
    layout s n w (.inr (right s w i)) =
      left (1+room s n w) (n+1) (right 1 (room s n w)
        (right s (n+1+w) (right (n+1) w i))) := by sorry

theorem packed (x : Bits s) (z : Bits w) (y : Bits (n+1)) (f : Bits 1) (t : Bits (n+1)) :
    pack (layout s n w) (join x z) (join y (join f t)) =
      join (join f (join x (join y z))) t := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Original Alphabet Port TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary address calculation for the joint read of all clock and flag bits -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Port
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket)
open PulseSlot (Header)
open BitCircuit (width code)
open GridTensorCore (read read_at)
open Hot (rows)
variable {m n τ : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc loc_fast)

def pin (m n τ i : ℕ) :=
  let j := i / span τ
  let b := i % span τ
  if b < 4 then m+n*(τ+2)+(b+6*j) else m+(b-4+(τ+2)*j)

theorem pin_at (b : Fin (n*span τ)) : (route m n τ b).val = pin m n τ b.val := by sorry

variable {M N T I : ℕ → ℕ}

theorem span_fast (ht : Fast T) : Fast (fun z => span (T z)) := by sorry

theorem pin_fast (hm : Fast M) (hn : Fast N) (ht : Fast T) (hi : Fast I) :
    Fast (fun z => pin (M z) (N z) (T z) (I z)) := by sorry

theorem total_pos (τ : ℕ) (hn : 1 ≤ n) : 1 ≤ n*span τ := by sorry

theorem fast_addr (h : ∀ z, 1 ≤ N z) (hm : Fast M) (hn : Fast N) (ht : Fast T) :
    Fast (Select.addr (fun z => total_pos (T z) (h z)) (fun z => route (M z) (N z) (T z))) := by sorry

theorem ports_uniform (h : ∀ z, 1 ≤ N z) (hm : Fast M) (hn : Fast N) (ht : Fast T) :
    Generation.Uniform parameters (fun z => carrier (M z) (N z) (T z) + N z * span (T z))
      (fun z => ports (M z) (T z) (h z)) := by sorry

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Empty Bit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The comparator flips the designated flag exactly for an empty group -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
variable {s n w : ℕ}

abbrev one (b : Bool) : Bits 1 := fun _ => b

def pins (x : BitVec (n+1)) (b : Bool) : Bits (testWidth n) :=
  join (BitCircuit.code x) (join (one b) (zeros (n+1)))

theorem pins_eq (x : BitVec (n+1)) (b : Bool) :
    pins x b = Function.update (cmpInput x) (cmpWire n) b := by sorry

theorem cmp_zero (x : BitVec (n+1)) :
    run (cmp n 1) (ket (pins x false)) = ket (pins x (decide (x.toNat = 0))) := by sorry

theorem compare_at (x : Bits s) (z : Bits w) (y : BitVec (n+1)) :
    let v := join x (join (BitCircuit.code y) z)
    run (place (layout s n w) (cmp n 1))
      (ket (join (join (zeros 1) v) (zeros (n+1)))) =
        ket (join (join (one (decide (y.toNat = 0))) v) (zeros (n+1))) := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Original Alphabet Port Setup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single binary printer for preparing the actual pulse header bank -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Port
open Model Control Retained
open GridPrinter.Request (Input parameters key parse parse_fast parse_key change_width)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open ShuffleLift (slot)
open Hot (rows)
open GridTensorCore (read)
open PulseCompact (clockWord)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j : ℕ}

def extra (A C a : ℝ) (dual : Bool) (x : Input) :=
  Tape.index A C a dual x * span (Tape.depth A a x)

def size (A C a : ℝ) (dual : Bool) (x : Input) :=
  Commands.size A C a dual x + extra A C a dual x

theorem index_fast (A C a : ℝ) (dual : Bool) : Fast (Tape.index A C a dual) := by sorry

theorem cmd_fast (A C a : ℝ) (dual : Bool) : Fast (Commands.size A C a dual) := by sorry

theorem extra_fast (A C a : ℝ) (dual : Bool) : Fast (extra A C a dual) := by sorry

theorem size_fast (A C a : ℝ) (dual : Bool) : Fast (size A C a dual) := by sorry

theorem positive (A C a : ℝ) (dual : Bool) (x : Input) : 1 ≤ Tape.index A C a dual x := by sorry

def dispatch (A C a : ℝ) (dual : Bool) (x : Input) : Circuit (size A C a dual x) :=
  ports (Tape.width A C a dual x) (Tape.depth A a x) (positive A C a dual x)

theorem dispatch_uniform (A C a : ℝ) (dual : Bool) :
    Generation.Uniform parameters _ (dispatch A C a dual) := by sorry

def stream (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Commands.size A C a dual x))
    (x : Input) : Circuit (size A C a dual x) :=
  List.append (α:=Gate (size A C a dual x)) (Timed.extend (extra A C a dual) V x)
    (dispatch A C a dual x)

theorem stream_uniform {V : ∀ x, Circuit (Commands.size A C a dual x)}
    (hV : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters _ (stream A C a dual V) := by sorry

theorem stream_cost (V : ∀ x, Circuit (Commands.size A C a dual x)) (x : Input) :
    (stream A C a dual V x).length = (V x).length + extra A C a dual x := by sorry

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Port State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Read the exact emitted headers at every clock address on the live wires -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Port
open Model Control Retained
open GridPrinter.Request (Input parameters key parse parse_fast parse_key change_width)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open ShuffleLift (slot)
open Hot (rows)
open GridTensorCore (read)
open PulseCompact (clockWord)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j : ℕ}

def values (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) :=
  fun j => clockWord (Tape.depth A a x) (Select.take A C a dual x t s j)

def snapshot (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) : Bits (extra A C a dual x) :=
  table (Commands.staticBits A C a dual x) (values A C a dual x t s)

theorem header_at {x : Input} {s : Fin (Tape.index A C a dual x) → ℝ}
    (hs : Commands.Records A C a dual x s) (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :
    let j := All.address h u i
    let L := All.L (Tape.request x)
    let y := Select.chosenTime A C a dual x t h u
    let q := PulseGrid.traceLabels L dual y i.val
    let w := values A C a dual x t s j
    read (rows (Tape.index A C a dual x) (span (Tape.depth A a x)))
      (snapshot A C a dual x t s) j = BitCircuit.code (PulseSlot.header dual q w) := by sorry

def withPort (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) :=
  slot (flat (Commands.size A C a dual x) (extra A C a dual x)) (snapshot A C a dual x t s)

theorem dispatch_run (A C a : ℝ) (dual : Bool) (x : Input)
    (t : Bits (Timed.clock A C x)) (s : Fin (Tape.index A C a dual x) → ℝ)
    (v : Space (Opening.width a x)) :
    let p := Commands.endState A C a dual x (Select.result A C a dual x t s v)
    run (dispatch A C a dual x) (clean _ (extra A C a dual x) p) =
      withPort A C a dual x t s p := by sorry

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Port Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear cost of both directions, including the dispatched controls -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Port
open Model Control Retained
open GridPrinter.Request (Input parameters key parse parse_fast parse_key change_width)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open ShuffleLift (slot)
open Hot (rows)
open GridTensorCore (read)
open PulseCompact (clockWord)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j : ℕ}

theorem extras (A C a : ℝ) (dual : Bool) (x : Input) :
    extra A C a dual x = Tape.work A C a dual x + Tape.index A C a dual x * 4 := by sorry

theorem bound (A C a : ℝ) (dual : Bool) (k l j : ℕ) (hL : 240 ≤ L) (hd : 1 ≤ d) :
    2*extra A C a dual (k,l,L,d,j) ≤ (Commands.polynomial A C a dual).eval L := by sorry

theorem double_budget {K u v w : ℕ} {P : Polynomial ℕ} (L : ℕ)
    (h : u+u ≤ K * P.eval L) (he : 2*v ≤ P.eval L) (hK : 1 ≤ K) (hw : w = u+v) :
    w+w ≤ K * ((2:Polynomial ℕ)*P).eval L := by sorry

theorem stream_bound {K : ℕ} (V : ∀ x, Circuit (Commands.size A C a dual x))
    (hK : 1 ≤ K) (hL : 240 ≤ L) (hd : 1 ≤ d)
    (h : (V (k,l,L,d,j)).length + (dagger (V (k,l,L,d,j))).length ≤
      K * (Commands.polynomial A C a dual).eval L) :
    let W := stream A C a dual V (k,l,L,d,j)
    W.length + (dagger W).length ≤ K * ((2:Polynomial ℕ)*Commands.polynomial A C a dual).eval L := by sorry

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Port Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Generated physical dispatch on superpositions, with every wire restored by inversion -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Port
open Model Control Retained
open GridPrinter.Request (Input parameters key parse parse_fast parse_key change_width)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open ShuffleLift (slot)
open Hot (rows)
open GridTensorCore (read)
open PulseCompact (clockWord)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (power)

def destination (A C a : ℝ) (dual flip : Bool) (hL : 240 ≤ L) (hj : j ≤ d)
    (s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) :=
  let x := (k,l,L,d,j)
  withPort A C a dual x t s
    (Commands.endState A C a dual x (Select.output A C a dual flip hL hj s t v))

def Delivers (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (W : Circuit (size A C a dual (k,l,L,d,j))) : Prop :=
  let x := (k,l,L,d,j)
  ∃ s : Fin (Tape.index A C a dual x) → ℝ, Select.Controls A C a dual x s ∧
    Commands.Records A C a dual x s ∧
    ∀ (I : Type) [Fintype I] (t : I → Bits (Timed.clock A C x))
      (v : I → State k l j d) (μ : I → ℂ),
      let ψ := clean _ (extra A C a dual x) (clean _ (Commands.extra A C a dual x)
        (∑ i, μ i • Select.start A C a dual hj (t i) (v i)))
      let φ := ∑ i, μ i • destination A C a dual flip hL hj s (t i) (v i)
      run W ψ = φ ∧ run (dagger W) φ = ψ

theorem carry_sum {u w : ℕ} {I : Type} [Fintype I] (U : Circuit (u+w))
    {f : I → Space u} {g : I → Space (u+w)} (μ : I → ℂ)
    (h : ∀ i, run U (clean _ w (f i)) = g i) :
    run U (clean _ w (∑ i, μ i • f i)) = ∑ i, μ i • g i := by sorry

theorem delivers {V : ∀ x, Circuit (Commands.size A C a dual x)} {hL : 240 ≤ L} {hj : j ≤ d}
    (hv : Commands.Implements A C a dual flip k l hL hj (V (k,l,L,d,j))) :
    Delivers A C a dual flip k l hL hj (stream A C a dual V (k,l,L,d,j)) := by sorry

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ W : ∀ x, Circuit (size A C a dual x), Generation.Uniform parameters _ W ∧
      Generation.Uniform parameters _ (fun x => dagger (W x)) ∧
      ∀ (k l L d j K : ℕ), k ≤ K → l ≤ K → 1 ≤ K →
        (power countPower:ℝ) ≤ a → 1 ≤ d → (d:ℝ) ≤ Real.exp (a*L) →
        ∀ (hL : 240 ≤ L), RationalPair.library.constant ≤ L → 80*(a+1)+1 ≤ L →
        ∀ (hj : j ≤ d), Delivers A C a dual flip k l hL hj (W (k,l,L,d,j)) ∧
          (W (k,l,L,d,j)).length + (dagger (W (k,l,L,d,j))).length ≤
            K * ((2:Polynomial ℕ)*Commands.polynomial A C a dual).eval L := by sorry

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Fan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Routing one physically selected header to all allocated groups

Each group receives a copy of the addressed Header followed by its own
matrix bytes. Its position is static. The CNOTs do not inspect the input
word, and the same list applies to superpositions of selected times. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket)
open GridTensorCore (read read_at)
open Hot (rows)
variable {m n g h r : ℕ}

abbrev body (m n g h r : ℕ) := m+n*h+g*r

def fromHeader (m g r : ℕ) (j : Fin n) (i : Fin h) : Fin (body m n g h r) :=
  left _ _ (right m (n*h) (rows n h ⟨j,i⟩))

def fromGrid (m n h : ℕ) (a : Fin g) (i : Fin r) : Fin (body m n g h r) :=
  right (m+n*h) _ (rows g r ⟨a,i⟩)

def src (m h r : ℕ) (j : Fin n) (a : Fin g) (b : Fin (h+r)) : Fin (body m n g h r) :=
  Sum.elim (fromHeader m g r j) (fromGrid m n h a)
    ((finSumFinEquiv : Fin h ⊕ Fin r ≃ _).symm b)

theorem src_head (m r : ℕ) (j : Fin n) (a : Fin g) (i : Fin h) :
    src m h r j a (left h r i) = fromHeader m g r j i := by sorry

theorem src_grid (m h : ℕ) (j : Fin n) (a : Fin g) (i : Fin r) :
    src m h r j a (right h r i) = fromGrid m n h a i := by sorry

def line (m g h r : ℕ) (j : Fin n) (b : Fin (g*(h+r))) : Fin (body m n g h r) :=
  let i := (rows g (h+r)).symm b
  src m h r j i.1 i.2

theorem line_at (m h r : ℕ) (j : Fin n) (a : Fin g) (i : Fin (h+r)) :
    line m g h r j (rows g (h+r) ⟨a,i⟩) = src m h r j a i := by sorry

def output (z : Bits (n*h)) (t : Bits (g*r)) (j : Fin n) : Bits (g*(h+r)) :=
  (read (rows g (h+r))).symm (fun a => join (read (rows n h) z j) (read (rows g r) t a))

theorem output_at (z : Bits (n*h)) (t : Bits (g*r)) (j : Fin n) (a : Fin g) :
    read (rows g (h+r)) (output z t j) a =
      join (read (rows n h) z j) (read (rows g r) t a) := by sorry

theorem reads (x : Bits m) (z : Bits (n*h)) (t : Bits (g*r)) (j : Fin n) :
    (join (join x z) t) ∘ line m g h r j = output z t j := by sorry

theorem pos (hg : 1 ≤ g) (hh : 1 ≤ h) (r : ℕ) : 1 ≤ g*(h+r) := by sorry

def circuit (m r : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n) :=
  Port.program (pos hg hh r) (line m g h r j)

theorem length (m r : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n) :
    (circuit m r hg hh j).length = g*(h+r) := by sorry

def held (z : Bits (n*h)) (t : Bits (g*r)) (ψ : Space m) :=
  slot (flat (m+n*h) (g*r)) t (slot (flat m (n*h)) z ψ)

def sent (z : Bits (n*h)) (t : Bits (g*r)) (j : Fin n) (ψ : Space m) :=
  slot (flat (body m n g h r) (g*(h+r))) (output z t j) (held z t ψ)

theorem send (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n) (z : Bits (n*h))
    (t : Bits (g*r)) (ψ : Space m) :
    run (circuit m r hg hh j) (clean _ (g*(h+r)) (held z t ψ)) = sent z t j ψ := by sorry

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Digital Pulse Edge TM Matrix Add
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reversible arithmetic on contiguous binary registers. Every triple is expanded into five elementary gates. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

structure Field (n w : ℕ) where
  start : ℕ
  fits : start + w ≤ n

def Field.wire (X : Field n w) (h : 0 < w) (j : ℕ) : Fin n :=
  ⟨X.start + min j (w-1), by have := X.fits; omega⟩

def Holds (X : Field n w) (s : Bits n) (u : BitVec w) :=
  ∀ i : Fin n, X.start ≤ i.val → i.val < X.start + w →
    s i = u.getLsbD (i.val - X.start)

def write (X : Field n w) (s : Bits n) (u : BitVec w) : Bits n :=
  fun i => if X.start ≤ i.val ∧ i.val < X.start+w then u.getLsbD (i.val-X.start) else s i

theorem written (X : Field n w) (s : Bits n) (u : BitVec w) : Holds X (write X s u) u := by sorry

theorem written_same {X : Field n w} {s : Bits n} {u : BitVec w} (hv : Holds X s u) :
    write X s u = s := by sorry

theorem written_twice (X : Field n w) (s : Bits n) (u v : BitVec w) :
    write X (write X s u) v = write X s v := by sorry

def Before (X : Field n w) (Y : Field n k) := X.start+w ≤ Y.start

theorem wire_before {X : Field n w} {Y : Field n k} (h : Before X Y)
    (hw : 0 < w) (hk : 0 < k) (i j : ℕ) : X.wire hw i ≠ Y.wire hk j := by sorry

theorem Holds.after {X : Field n w} {Y : Field n k} {s : Bits n} {v : BitVec k}
    (h : Holds Y s v) (hxy : Before X Y) (u : BitVec w) : Holds Y (write X s u) v := by sorry

theorem Holds.before {X : Field n w} {Y : Field n k} {s : Bits n} {v : BitVec w}
    (h : Holds X s v) (hxy : Before X Y) (u : BitVec k) : Holds X (write Y s u) v := by sorry

theorem val_wire (X : Field n w) (hw : 0 < w) (hj : j < w) :
    (X.wire hw j).val = X.start+j := by sorry

theorem Holds.read {X : Field n w} {s : Bits n} {u : BitVec w} (h : Holds X s u)
    (hw : 0 < w) (hj : j < w) : s (X.wire hw j) = u.getLsbD j := by sorry

structure Add (n w : ℕ) where
  pos : 0 < w
  X : Field n w
  Y : Field n w
  C : Field n (w+1)
  xy : Before X Y
  yc : Before Y C

namespace Add

variable (L : Add n w)
def x (j : ℕ) := L.X.wire L.pos j
def y (j : ℕ) := L.Y.wire L.pos j
def c (j : ℕ) := L.C.wire (by omega) (min j (w-1))
def d (j : ℕ) := L.C.wire (by omega) (min j (w-1)+1)

theorem xc : Before L.X L.C := by sorry

theorem diff (j : ℕ) : L.c j ≠ L.d j := by sorry

theorem neqXY (j : ℕ) : L.x j ≠ L.y j := by sorry

theorem neqXC (j : ℕ) : L.x j ≠ L.c j := by sorry

theorem neqYC (j : ℕ) : L.y j ≠ L.c j := by sorry

theorem neqXD (j : ℕ) : L.x j ≠ L.d j := by sorry

theorem neqYD (j : ℕ) : L.y j ≠ L.d j := by sorry

def carry (j : ℕ) : Circuit n :=
  triple (L.x j) (L.y j) (L.d j) (L.neqXY j) (L.neqXD j) (L.neqYD j) ++
  triple (L.x j) (L.c j) (L.d j) (L.neqXC j) (L.neqXD j) (L.diff j) ++
  triple (L.y j) (L.c j) (L.d j) (L.neqYC j) (L.neqYD j) (L.diff j)

def recover (j : ℕ) : Circuit n :=
  [controlNot (L.y j) (L.x j) (L.neqXY j).symm] ++
  [controlNot (L.c j) (L.x j) (L.neqXC j).symm]

def row (p : Bool) (j : ℕ) : Circuit n :=
  if p then L.recover j ++ L.carry j else L.carry j

def pass (p : Bool) (k : ℕ) := (List.range k).flatMap (L.row p)
def device := L.pass false w ++ dagger (L.pass true w)

theorem carry_run (j : ℕ) (s : Bits n) :
    run (L.carry j) (ket s) = ket (Function.update s (L.d j)
      (s (L.d j) ^^ Bool.atLeastTwo (s (L.x j)) (s (L.y j)) (s (L.c j)))) := by sorry

theorem recover_run (j : ℕ) (s : Bits n) :
    run (L.recover j) (ket s) = ket (Function.update s (L.x j)
      (s (L.x j) ^^ s (L.y j) ^^ s (L.c j))) := by sorry

theorem pass_length (p : Bool) (k : ℕ) :
    (L.pass p k).length = k*(if p then 17 else 15) := by sorry

theorem length : L.device.length = 32*w := by sorry

end Add

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Fan TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The Definition 2.1 machine for the actual CNOT fan-out, including the inverse -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket)
open GridTensorCore (read read_at)
open Hot (rows)
variable {m n g h r : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)

def pin (m n h r j b : ℕ) :=
  let a := b / (h+r)
  let i := b % (h+r)
  if i < h then m+(i+h*j) else (m+n*h)+(i-h+r*a)

theorem src_at (j : Fin n) (a : Fin g) (i : Fin (h+r)) :
    (src m h r j a i).val =
      if i.val < h then m+(i.val+h*j.val) else (m+n*h)+(i.val-h+r*a.val) := by sorry

theorem pin_at (j : Fin n) (b : Fin (g*(h+r))) :
    (line m g h r j b).val = pin m n h r j.val b.val := by sorry

variable {M N G H R J I : ℕ → ℕ}

theorem pin_fast (hm : Fast M) (hn : Fast N) (hh : Fast H) (hr : Fast R)
    (hj : Fast J) (hb : Fast I) :
    Fast (fun z => pin (M z) (N z) (H z) (R z) (J z) (I z)) := by sorry

theorem uniform (hg : ∀ z, 1 ≤ G z) (hh : ∀ z, 1 ≤ H z)
    (j : ∀ z, Fin (N z)) (hm : Fast M) (hn : Fast N) (hf : Fast G) (ht : Fast H)
    (hr : Fast R) (hj : Fast (fun z => (j z).val)) :
    Generation.Uniform parameters (fun z => body (M z) (N z) (G z) (H z) (R z) +
      G z*(H z+R z)) (fun z => circuit (M z) (R z) (hg z) (hh z) (j z)) := by sorry

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Digital Pulse Edge TM Matrix Add Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The forward and reverse ripple sweeps meet at identical bits, including all carries. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

namespace Add

variable (L : Add n w) (s : Bits n) (u v : BitVec w)

def state (p : Bool) (j : ℕ) : Bits n := fun i =>
  if L.X.start ≤ i.val ∧ i.val < L.X.start+w then
    if p ∧ L.X.start+j ≤ i.val then (u+v).getLsbD (i.val-L.X.start)
    else u.getLsbD (i.val-L.X.start)
  else if L.C.start ≤ i.val ∧ i.val ≤ L.C.start+j then
    BitVec.carry (i.val-L.C.start) u v false
  else s i

theorem init (hc : Holds L.C s 0) (p : Bool) :
    L.state s u v p 0 = write L.X s (if p then u+v else u) := by sorry

theorem finish : L.state s u v false w = L.state s u v true w := by sorry

theorem x_read (hj : j < w) (p : Bool) :
    L.state s u v p j (L.x j) = if p then (u+v).getLsbD j else u.getLsbD j := by sorry

theorem y_read (hv : Holds L.Y s v) (hj : j < w) (p : Bool) :
    L.state s u v p j (L.y j) = v.getLsbD j := by sorry

theorem c_val (hj : j < w) : (L.c j).val = L.C.start+j := by sorry

theorem d_val (hj : j < w) : (L.d j).val = L.C.start+j+1 := by sorry

theorem c_read (hj : j < w) (p : Bool) :
    L.state s u v p j (L.c j) = BitVec.carry j u v false := by sorry

theorem d_read (hc : Holds L.C s 0) (hj : j < w) (p : Bool) :
    L.state s u v p j (L.d j) = false := by sorry

theorem step (hj : j < w) (p : Bool) :
    Function.update (Function.update (L.state s u v p j) (L.x j) (u.getLsbD j))
      (L.d j) (BitVec.carry (j+1) u v false) = L.state s u v p (j+1) := by sorry

theorem restored (hv : Holds L.Y s v) (hj : j < w) (p : Bool) :
    run (L.row p j) (ket (L.state s u v p j)) =
      run (L.carry j) (ket (Function.update (L.state s u v p j) (L.x j) (u.getLsbD j))) := by sorry

theorem pass_run (hv : Holds L.Y s v) (hc : Holds L.C s 0) (p : Bool) (hj : j ≤ w) :
    run (L.pass p j) (ket (L.state s u v p 0)) = ket (L.state s u v p j) := by sorry

theorem add_run (hx : Holds L.X s u) (hy : Holds L.Y s v) (hc : Holds L.C s 0) :
    run L.device (ket s) = ket (write L.X s (u+v)) := by sorry

end Add

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Add TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary TM printer for each sweep, including an arbitrary wiring offset and the adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open TMAdjoint (uniform_append uniform_dagger)
open Toffoli (perm cx)

variable {N W J : ℕ → ℕ} {L : ∀ k, Add (N k) (W k)}

structure Addresses (L : ∀ k, Add (N k) (W k)) : Prop where
  n : Fast N
  w : Fast W
  x : Fast (fun k => (L k).X.start)
  y : Fast (fun k => (L k).Y.start)
  c : Fast (fun k => (L k).C.start)

theorem Addresses.reindex (a : Addresses L) {f : ℕ → ℕ} (hf : Fast f) :
    Addresses (N:=fun k => N (f k)) (W:=fun k => W (f k)) (fun k => L (f k)) := by sorry

theorem clip_fast (hw : Fast W) (hj : Fast J) : Fast (fun q => min (J q) (W q-1)) := by sorry

theorem cnot_uniform (hn : Fast N) {i j : ∀ k, Fin (N k)}
    (hi : Fast (fun k => (i k).val)) (hj : Fast (fun k => (j k).val))
    (h : ∀ k, i k ≠ j k) :
    Uniform parameters N (fun k => [controlNot (i k) (j k) (h k)]) := by sorry

theorem Addresses.row (a : Addresses L) (hj : Fast J) (p : Bool) :
    Uniform parameters N (fun q => (L q).row p (J q)) := by sorry

theorem Addresses.pass (a : Addresses L) (p : Bool) :
    Uniform parameters N (fun q => (L q).pass p (W q)) := by sorry

theorem Addresses.uniform (a : Addresses L) :
    Uniform parameters N (fun q => (L q).device) := by sorry

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Fan Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The sent words are the signals consumed by the matrix processor -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan
open Model Control
open GridTensorCore (read)
open Hot (rows)
open BitCircuit (width code)
open RoutingRecord (Word)
open ShearGatesWords (Block)
open PulseSlot (Header Signals signals side tapeOf)
open PulseCoordinate (Axis)
open HaarDynamics (PulseChoice)
open Port (span)
open scoped Classical
variable {k l m n g p w r b τ κ : ℕ}

abbrev Planes (r κ : ℕ) := Block r κ × Block r κ
abbrev bytes (r κ : ℕ) := width (Planes r κ)

theorem bytes_eq (r κ : ℕ) : bytes r κ = 4*(r^2*κ) := by sorry

def planes (d : Fin g → Planes r κ) : Bits (g*bytes r κ) :=
  (read (rows g (bytes r κ))).symm (fun i => code (d i))

theorem planes_at (d : Fin g → Planes r κ) (i : Fin g) :
    read (rows g (bytes r κ)) (planes d) i = code (d i) := by sorry

theorem signal (z : Bits (n*span τ)) (d : Fin g → Planes r κ) (j : Fin n)
    (c : Header τ) (hc : read (rows n (span τ)) z j = code c) (i : Fin g) :
    read (rows g (span τ+bytes r κ)) (output z (planes d) j) i = code (c,d i) := by sorry

def dense (z : Axis (2^p) (2^w) → ZMod (2^κ)) (i : Word p) : Planes (2^w) κ :=
  (side (tapeOf z) i false,side (tapeOf z) i true)

theorem dense_at (u : Bits (n*span τ)) (z : Axis (2^p) (2^w) → ZMod (2^κ)) (j : Fin n)
    (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2))
    (hc : read (rows n (span τ)) u j = code (PulseSlot.header dual q v)) (i : Word p) :
    read (rows (2^p) (span τ+bytes (2^w) κ)) (output u (planes (dense z)) j) i =
      code (signals i dual q v z) := by sorry

def sparse (z : Fin g → Word (4*κ)) (i : Fin g) : Planes 1 κ :=
  (PulseSparsePlace.fields (PulseSparse.unfuse (z i)) false,
    PulseSparsePlace.fields (PulseSparse.unfuse (z i)) true)

theorem sparse_at (u : Bits (n*span τ)) (z : Fin g → Word (4*κ)) (j : Fin n)
    (c : Header τ) (hc : read (rows n (span τ)) u j = code c) (i : Fin g) :
    read (rows g (span τ+bytes 1 κ)) (output u (planes (sparse z)) j) i =
      code (PulseSparsePlace.signal c (z i)) := by sorry

theorem occupied (u : Bits (n*span τ)) (z : Fin g → Word (4*κ)) (j : Fin n)
    (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2))
    (hc : read (rows n (span τ)) u j = code (PulseSlot.header dual q v)) (i : Fin g)
    (t : PulseSparseSample.Cells p κ) (a : Word p) (he : z i = PulseSparseSample.digits t a) :
    read (rows g (span τ+bytes 1 κ)) (output u (planes (sparse z)) j) i =
      code (signals (w:=0) a dual q v t) := by sorry

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Digital Pulse Edge TM Matrix Fill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fill a contiguous slice of a zeroed word with one reversible row per output bit. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

variable {i : ℕ}

def segment (Y : Field n w) (s : Bits n) (v : BitVec w) (i k : ℕ) : Bits n := fun a =>
  if Y.start+i ≤ a.val ∧ a.val < Y.start+i+k then v.getLsbD (a.val-Y.start) else s a

theorem segment_zero (Y : Field n w) (s : Bits n) (v : BitVec w) (i : ℕ) :
    segment Y s v i 0 = s := by sorry

theorem segment_next (Y : Field n w) (s : Bits n) (v : BitVec w) (hw : 0 < w)
    (h : i+j < w) :
    Function.update (segment Y s v i j) (Y.wire hw (i+j)) (v.getLsbD (i+j)) =
      segment Y s v i (j+1) := by sorry

theorem segment_before {X : Field n k} {Y : Field n w} (h : Before X Y)
    (s : Bits n) (v : BitVec w) (i j : ℕ) (hk : 0 < k) (t : ℕ) :
    segment Y s v i j (X.wire hk t) = s (X.wire hk t) := by sorry

theorem segment_blank {Y : Field n w} {s : Bits n} (hy : Holds Y s 0) (v : BitVec w)
    (hw : 0 < w) (h : i+j < w) :
    segment Y s v i j (Y.wire hw (i+j)) = false := by sorry

theorem fill_run {Y : Field n w} {s : Bits n} (hy : Holds Y s 0) (v : BitVec w)
    (hw : 0 < w) (hi : i ≤ w) (h₀ : ∀ t < i, v.getLsbD t = false)
    (D : ℕ → Circuit n)
    (hd : ∀ j, i+j < w → run (D j) (ket (segment Y s v i j)) =
      ket (Function.update (segment Y s v i j) (Y.wire hw (i+j)) (v.getLsbD (i+j)))) :
    run ((List.range (w-i)).flatMap D) (ket s) = ket (write Y s v) := by sorry

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Fan Launch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Join the command printer and matrix-array wiring into a single gate list -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket)
open GridTensorCore (read read_at)
open Hot (rows)
variable {m n g h r : ℕ}

open ShuffleLift (slot_run)
open SmallEraseTM (parameters uniform_flat)
open EffectiveLibraryBits
open GridPrinter (fadd fmul)

abbrev size (m n g h r : ℕ) := body m n g h r + g*(h+r)

def launch (r : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n)
    (V : Circuit (m+n*h)) : Circuit (size m n g h r) :=
  place (flat (body m n g h r) (g*(h+r))) (place (flat _ (g*r)) V) ++ circuit m r hg hh j

theorem cost (r : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n) (V : Circuit (m+n*h)) :
    (launch r hg hh j V).length = V.length + g*(h+r) := by sorry

def start (g h r : ℕ) (t : Bits (g*r)) (ψ : Space m) :=
  clean _ (g*(h+r)) (slot (flat m (g*r)) t ψ)

theorem first (x : Space m) (a : ℕ) (V : Circuit m) :
    run (place (flat m a) V) (clean _ a x) = clean _ a (run V x) := by sorry

theorem launched (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n) (V : Circuit (m+n*h))
    (z : Bits (n*h)) (t : Bits (g*r)) (v : Space (m+n*h)) (y : Space m)
    (hv : run V v = slot (flat m (n*h)) z y) :
    run (launch r hg hh j V) (start g h r t v) = sent z t j y := by sorry

variable {M N G H R : ℕ → ℕ}
theorem launch_uniform (hg : ∀ z, 1 ≤ G z) (hh : ∀ z, 1 ≤ H z) (j : ∀ z, Fin (N z))
    (hm : Fast M) (hn : Fast N) (hf : Fast G) (ht : Fast H) (hr : Fast R)
    (hj : Fast (fun z => (j z).val))
    {V : ∀ z, Circuit (M z+N z*H z)} (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters (fun z => size (M z) (N z) (G z) (H z) (R z))
      (fun z => launch (R z) (hg z) (hh z) (j z) (V z)) := by sorry

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Digital Pulse Edge TM Matrix Multiply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Quadratic-size reversible multiplication. The same temporary word and carry register are cleared after every partial product. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

variable {m i : ℕ}

theorem Before.trans {X : Field n w} {Y : Field n m} {Z : Field n k}
    (h : Before X Y) (g : Before Y Z) : Before X Z := by sorry

theorem write_comm {X : Field n w} {Y : Field n k} (h : Before X Y)
    (s : Bits n) (u : BitVec w) (v : BitVec k) :
    write X (write Y s v) u = write Y (write X s u) v := by sorry

structure Multiply (n w : ℕ) where
  A : Field n w
  B : Field n w
  L : Add n w
  ab : Before A B
  bx : Before B L.X

def term (a b : BitVec w) (i : ℕ) : BitVec w := if b.getLsbD i then a <<< i else 0

theorem term_bit (a b : BitVec w) (h : i+j < w) :
    (term a b i).getLsbD (i+j) = (a.getLsbD j && b.getLsbD i) := by sorry

theorem term_zero (a b : BitVec w) (hj : j < i) :
    (term a b i).getLsbD j = false := by sorry

namespace Multiply

variable (D : Multiply n w)

def row (i j : ℕ) : Circuit n :=
  triple (D.A.wire D.L.pos j) (D.B.wire D.L.pos i) (D.L.Y.wire D.L.pos (i+j))
    (wire_before D.ab _ _ _ _) (wire_before ((D.ab.trans D.bx).trans D.L.xy) _ _ _ _)
    (wire_before (D.bx.trans D.L.xy) _ _ _ _)

def shifted (i : ℕ) := (List.range (w-i)).flatMap (D.row i)
def block (i : ℕ) := D.shifted i ++ D.L.device ++ dagger (D.shifted i)
def chunk (k : ℕ) := (List.range k).flatMap D.block
def device := D.chunk (w+1)

theorem shifted_length (i : ℕ) : (D.shifted i).length = 5*(w-i) := by sorry

theorem block_length (i : ℕ) :
    (D.block i).length = 32*w + 10*(w-i) := by sorry

theorem chunk_cost (k : ℕ) :
    k ≤ (D.chunk k).length ∧ (D.chunk k).length ≤ k*(42*w) := by sorry

theorem cost : D.device.length ≤ (w+1)*(42*w) := by sorry

theorem shifted_run {s : Bits n} {a b : BitVec w} (ha : Holds D.A s a) (hb : Holds D.B s b)
    (hy : Holds D.L.Y s 0) (hi : i ≤ w) :
    run (D.shifted i) (ket s) = ket (write D.L.Y s (term a b i)) := by sorry

theorem block_run {s : Bits n} {a b x : BitVec w} (ha : Holds D.A s a) (hb : Holds D.B s b)
    (hx : Holds D.L.X s x) (hy : Holds D.L.Y s 0) (hc : Holds D.L.C s 0) (hi : i ≤ w) :
    run (D.block i) (ket s) = ket (write D.L.X s (x + term a b i)) := by sorry

theorem action {s : Bits n} {a b x : BitVec w} (ha : Holds D.A s a) (hb : Holds D.B s b)
    (hx : Holds D.L.X s x) (hy : Holds D.L.Y s 0) (hc : Holds D.L.C s 0) :
    run D.device (ket s) = ket (write D.L.X s (x+a*b)) := by sorry

end Multiply

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible physical gate list for the empty-group flag -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
variable {s n w : ℕ}

open ShuffleLift (slot_ket)
open GridFlagAux (pack_turn)
open SmallUniform (shift shift_run)

def circuit (s n w : ℕ) : Circuit (total s n w) :=
  place (flat (1+room s n w) (n+1)) (dagger (shift 1 (room s n w))) ++
    place (layout s n w) (cmp n 1)

theorem length (s n w : ℕ) :
    (circuit s n w).length ≤ room s n w + 16*(n+1) := by sorry

theorem insert (x : Bits s) :
    run (dagger (shift 1 s)) (ReachPad (Nat.le_add_left s 1) (ket x)) =
      ket (join (zeros 1) x) := by sorry

theorem action (x : Bits s) (z : Bits w) (y : BitVec (n+1))
    (hi : room s n w ≤ total s n w) (ho : 1+room s n w ≤ total s n w) :
    let v := join x (join (BitCircuit.code y) z)
    run (circuit s n w) (ReachPad hi (ket v)) =
      ReachPad ho (ket (join (one (decide (y.toNat = 0))) v)) := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Multiply TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform printing of concrete circuits for arbitrary shifted signed products in a larger register. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open TMAdjoint (uniform_append uniform_dagger)
variable {N W I J : ℕ → ℕ} {D : ∀ q, Multiply (N q) (W q)}

structure ProductWires (D : ∀ q, Multiply (N q) (W q)) : Prop where
  addresses : Addresses (fun q => (D q).L)
  a : Fast (fun q => (D q).A.start)
  b : Fast (fun q => (D q).B.start)

theorem ProductWires.reindex (h : ProductWires D) {f : ℕ → ℕ} (hf : Fast f) :
    ProductWires (N:=fun k => N (f k)) (W:=fun k => W (f k)) (fun k => D (f k)) := by sorry

theorem ProductWires.row (h : ProductWires D) (hi : Fast I) (hj : Fast J) :
    Uniform parameters N (fun q => (D q).row (I q) (J q)) := by sorry

theorem ProductWires.shifted (h : ProductWires D) (hi : Fast I) :
    Uniform parameters N (fun q => (D q).shifted (I q)) := by sorry

theorem ProductWires.block (h : ProductWires D) (hi : Fast I) :
    Uniform parameters N (fun q => (D q).block (I q)) := by sorry

theorem ProductWires.uniform (h : ProductWires D) :
    Uniform parameters N (fun q => (D q).device) := by sorry

theorem ProductWires.signed (h : ProductWires D) :
    Uniform parameters N (fun q => (D q).device) ∧
    Uniform parameters N (fun q => dagger (D q).device) ∧
    ∀ q, let d := D q
      d.device.length ≤ (W q+1)*(42*W q) ∧
      ∀ (s : Bits (N q)) (a b x : ℤ), Holds d.A s (BitVec.ofInt (W q) a) →
        Holds d.B s (BitVec.ofInt (W q) b) → Holds d.L.X s (BitVec.ofInt (W q) x) →
        Holds d.L.Y s 0 → Holds d.L.C s 0 →
        run d.device (ket s) = ket (write d.L.X s (BitVec.ofInt (W q) (x+a*b))) := by sorry

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Reassoc
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reassociation of the raw guarded input uses no extra gate -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
variable {s n w : ℕ}

structure Same {m n : ℕ} (x : Bits m) (y : Bits n) : Prop where
  width : m = n
  bits : HEq x y

namespace Same
variable {m k N : ℕ} {x : Bits m} {y : Bits n} {z : Bits k}

theorem trans (h : Same x y) (g : Same y z) : Same x z := by sorry

theorem append (h : Same x y) (z : Bits k) : Same (join x z) (join y z) := by sorry

theorem pad (h : Same x y) (hi : m ≤ N) (ho : n ≤ N) :
    ReachPad hi (ket x) = ReachPad ho (ket y) := by sorry

theorem leading (h : m = n) (x : Bits n) : Same (Reach.leading m x) x := by sorry

theorem assoc (x : Bits m) (y : Bits n) (z : Bits k) :
    Same (join x (join y z)) (join (join x y) z) := by sorry

theorem regroup (f : Bits 1) (x : Bits s) (y : Bits w) (z : Bits k) :
    Same (join f (join (join x y) z)) (join (join (join f x) y) z) := by sorry

end Same

theorem bits_action {m : ℕ} (hm : m = n+1) (x : Bits s) (z : Bits w) (y : BitVec m)
    (hi : s+(m+w) ≤ total s n w) (ho : 1+(s+(m+w)) ≤ total s n w) :
    let v := join x (join (BitCircuit.code y) z)
    run (circuit s n w) (ReachPad hi (ket v)) =
      ReachPad ho (ket (join (one (decide (y.toNat = 0))) v)) := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Original Alphabet Empty TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 for the complete empty-group circuit -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
variable {s n w : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open GridPrinter (fadd)
open SmallEraseTM (parameters)
variable {S B W : ℕ → ℕ}

theorem room_fast (hs : Fast S) (hn : Fast B) (hw : Fast W) :
    Fast (fun q => room (S q) (B q) (W q)) := by sorry

theorem total_fast (hs : Fast S) (hn : Fast B) (hw : Fast W) :
    Fast (fun q => total (S q) (B q) (W q)) := by sorry

theorem compare_fast (hs : Fast S) (hn : Fast B) (hw : Fast W) :
    Fast (fun p : ℕ × ℕ => compareAddr (S p.1) (B p.1) (W p.1) p.2) := by sorry

theorem uniform (hs : Fast S) (hn : Fast B) (hw : Fast W) :
    Generation.Uniform parameters _ (fun q => circuit (S q) (B q) (W q)) := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sign extension and coherent loading of a selected axis as the signed odd integer 2z+1. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

theorem Holds.clipped {X : Field n k} {s : Bits n} {v : BitVec k}
    (hx : Holds X s v) (hk : 0 < k) (hj : j < w) :
    s (X.wire hk j) = (v.signExtend w).getLsbD j := by sorry

def Apart (X : Field n k) (Y : Field n w) := Before X Y ∨ Before Y X

theorem Apart.ne {X : Field n k} {Y : Field n w} (h : Apart X Y)
    (hx : 0 < k) (hy : 0 < w) (i j : ℕ) : X.wire hx i ≠ Y.wire hy j := by sorry

theorem Holds.other {X : Field n k} {Y : Field n w} {s : Bits n} {u : BitVec k}
    (h : Holds X s u) (ha : Apart X Y) (v : BitVec w) : Holds X (write Y s v) u := by sorry

theorem segment_other {X : Field n k} {Y : Field n w} (h : Apart X Y)
    (s : Bits n) (v : BitVec w) (hj : j < w) (hk : 0 < k) (t : ℕ) :
    segment Y s v 0 j (X.wire hk t) = s (X.wire hk t) := by sorry

structure Copy (n k w : ℕ) where
  X : Field n k
  Y : Field n w
  source : 0 < k
  target : 0 < w
  disjoint : Apart X Y

def Copy.row (D : Copy n k w) (i : ℕ) :=
  [controlNot (D.X.wire D.source i) (D.Y.wire D.target i) (D.disjoint.ne _ _ _ _)]

def Copy.device (D : Copy n k w) := (List.range w).flatMap D.row

theorem Copy.length (D : Copy n k w) : D.device.length = w := by sorry

theorem Copy.action (D : Copy n k w) {s : Bits n} {v : BitVec k}
    (hx : Holds D.X s v) (hy : Holds D.Y s 0) :
    run D.device (ket s) = ket (write D.Y s (v.signExtend w)) := by sorry

def odd (w : ℕ) (x : BitVec k) (b : Bool) : BitVec w :=
  if b then (x.signExtend w).shiftConcat true else 0

theorem odd_value (x : BitVec k) (b : Bool) (w : ℕ) :
    odd w x b = BitVec.ofInt w (if b then 2*x.toInt+1 else 0) := by sorry

structure Mask (n k w : ℕ) extends Copy n k w where
  F : Field n 1
  xf : Before X F
  fy : Before F Y

namespace Mask

variable (D : Mask n k w)

abbrev flag := D.F.wire (by decide) 0

def low (i : ℕ) :=
  [controlNot D.flag (D.Y.wire D.target i) (wire_before D.fy _ _ _ _)]

def high (i : ℕ) :=
  triple (D.X.wire D.source (i-1)) D.flag (D.Y.wire D.target i)
    (wire_before D.xf _ _ _ _) (D.disjoint.ne _ _ _ _) (wire_before D.fy _ _ _ _)

def row (i : ℕ) := if decide (i = 0) then D.low i else D.high i
def device := (List.range w).flatMap D.row

theorem length : w ≤ D.device.length ∧ D.device.length ≤ 5*w := by sorry

theorem action {s : Bits n} {v : BitVec k} (hx : Holds D.X s v) (hy : Holds D.Y s 0) :
    run D.device (ket s) = ket (write D.Y s (odd w v (s D.flag))) := by sorry

end Mask

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact empty-flag semantics for the paper's raw guarded input -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
open PulseSlot (Port Raw supply Signals overhead Slice)
open BitCircuit (width code)
open RoutingCircuit (toBits toBits_val)
open Tableaux (Word)
variable {s n w d u r b κ τ K : ℕ}

abbrev front (r κ τ : ℕ) := width (Signals r κ τ)
abbrev back (b u : ℕ) := width (Word (b^2) u)
abbrev nbits (d : ℕ) := Nat.clog 2 d - 1
abbrev space (d u r b κ τ : ℕ) := total (front r κ τ) (nbits d) (back b u)

def program (d u r b κ τ : ℕ) : Circuit (space d u r b κ τ) :=
  circuit (front r κ τ) (nbits d) (back b u)

theorem width_in (d u r b κ τ : ℕ) :
    width (Port d u r b κ τ) = front r κ τ + (Nat.clog 2 d + back b u) := by sorry

theorem width_out (d u r b κ τ : ℕ) :
    width (Raw d u r b κ τ) = 1 + width (Port d u r b κ τ) := by sorry

theorem fits_out (d u r b κ τ : ℕ) : width (Raw d u r b κ τ) ≤ space d u r b κ τ := by sorry

theorem fits_in (d u r b κ τ : ℕ) : width (Port d u r b κ τ) ≤ space d u r b κ τ := by sorry

theorem price (d u r b κ τ : ℕ) :
    (program d u r b κ τ).length ≤ overhead d u r b κ τ := by sorry

theorem supplied (hd : 1 < d) (x : Port d u r b κ τ) :
    run (program d u r b κ τ) (ReachPad (fits_in d u r b κ τ) (ket (code x))) =
      ReachPad (fits_out d u r b κ τ) (ket (code (supply x))) := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Mask TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printing of all sign-extension, truncation and odd-axis control gates. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

variable {N K W I : ℕ → ℕ}
    {D : ∀ q, Copy (N q) (K q) (W q)}
    {M : ∀ q, Mask (N q) (K q) (W q)}

theorem wire_fast {X : ∀ q, Field (N q) (K q)}
    (hx : Fast (fun q => (X q).start)) (hk : Fast K) (hi : Fast I)
    (hp : ∀ q, 0 < K q) :
    Fast (fun q => ((X q).wire (hp q) (I q)).val) := by sorry

theorem Copy.uniform (hn : Fast N) (hk : Fast K) (hw : Fast W)
    (hx : Fast (fun q => (D q).X.start)) (hy : Fast (fun q => (D q).Y.start)) :
    Uniform parameters N (fun q => (D q).device) := by sorry

theorem Mask.uniform_row (hn : Fast N) (hk : Fast K) (hw : Fast W)
    (hx : Fast (fun q => (M q).X.start)) (hy : Fast (fun q => (M q).Y.start))
    (hf : Fast (fun q => (M q).F.start)) (hi : Fast I) :
    Uniform parameters N (fun q => (M q).row (I q)) := by sorry

theorem Mask.uniform (hn : Fast N) (hk : Fast K) (hw : Fast W)
    (hx : Fast (fun q => (M q).X.start)) (hy : Fast (fun q => (M q).Y.start))
    (hf : Fast (fun q => (M q).F.start)) :
    Uniform parameters N (fun q => (M q).device) := by sorry

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Contiguous placement of a binary coefficient printer, framing every other bit of the ambient state. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Control (place place_length pack pack_left pack_right)
open NandCompiler (zeros)
open BitCircuit (code)

namespace Field
variable (X : Field n k)

def layout := Guard.field X.start X.fits
def atField (P : Circuit k) := place X.layout P

theorem addr (i : Fin k) : (X.layout (.inl i)).val = X.start+i.val := by sorry

theorem skirt (j : Fin (X.start+(n-(X.start+k)))) :
    (X.layout (.inr j)).val < X.start ∨ X.start+k ≤ (X.layout (.inr j)).val := by sorry

theorem packed (s : Bits n) (u : BitVec k) :
    pack X.layout (fun j => s (X.layout (.inr j))) (code u) = write X s u := by sorry

theorem action {P : Circuit k} {u v : BitVec k} (h : run P (ket (code u)) = ket (code v))
    {s : Bits n} (hs : Holds X s u) :
    run (X.atField P) (ket s) = ket (write X s v) := by sorry

theorem init {P : Circuit k} {v : BitVec k} (h : run P (ket (zeros k)) = ket (code v))
    {s : Bits n} (hs : Holds X s 0) : run (X.atField P) (ket s) = ket (write X s v) := by sorry

theorem length (P : Circuit k) : (X.atField P).length = P.length := by sorry

variable {N K : ℕ → ℕ} {U : ∀ q, Field (N q) (K q)} {P : ∀ q, Circuit (K q)}

theorem uniform (hn : Fast N) (hu : Fast (fun q => (U q).start))
    (hp : Uniform parameters K P) :
    Uniform parameters N (fun q => (U q).atField (P q)) := by sorry

end Field

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Zero
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Degenerate length register

For width zero the comparator reads an unused trailing zero. No word
position is used as a length bit, including for empty words. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
open PulseSlot (Port Raw supply Signals overhead Slice)
open BitCircuit (width code)
open RoutingCircuit (toBits toBits_val)
open Tableaux (Word)
variable {s n w d u r b κ τ K : ℕ}

theorem trailing (x : Bits s) :
    join x (join (BitCircuit.code (BitVec.ofNat 1 0)) (zeros 0)) = join x (zeros 1) := by sorry

theorem zero_action (x : Bits s) (hi : s ≤ total s 0 0) (ho : 1+s ≤ total s 0 0) :
    run (circuit s 0 0) (ReachPad hi (ket x)) =
      ReachPad ho (ket (join (one true) x)) := by sorry

theorem supply_zero (hd : Nat.clog 2 d = 0) (x : Port d u r b κ τ)
    (hi : width (Port d u r b κ τ) ≤ total (width (Port d u r b κ τ)) 0 0)
    (ho : width (Raw d u r b κ τ) ≤ total (width (Port d u r b κ τ)) 0 0) :
    run (circuit (width (Port d u r b κ τ)) 0 0) (ReachPad hi (ket (code x))) =
      ReachPad ho (ket (code (supply x))) := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Contribution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The flag selects the actual signed odd-axis contribution, with exact uncomputation of the temporary factor. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

theorem Multiply.undo (D : Multiply n w) {s : Bits n} {a b x : BitVec w}
    (ha : Holds D.A s a) (hb : Holds D.B s b)
    (hx : Holds D.L.X s x) (hy : Holds D.L.Y s 0) (hc : Holds D.L.C s 0) :
    run (dagger D.device) (ket s) = ket (write D.L.X s (x-(a*b))) := by sorry

def Multiply.signed (D : Multiply n w) (minus : Bool) :=
  if minus then dagger D.device else D.device

theorem Multiply.signed_run (D : Multiply n w) (minus : Bool) {s : Bits n} {a b x : ℤ}
    (ha : Holds D.A s (BitVec.ofInt w a)) (hb : Holds D.B s (BitVec.ofInt w b))
    (hx : Holds D.L.X s (BitVec.ofInt w x)) (hy : Holds D.L.Y s 0) (hc : Holds D.L.C s 0) :
    run (D.signed minus) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (x + a*(if minus then -b else b)))) := by sorry

structure Contribution (n k w : ℕ) extends Multiply n w where
  Axis : Field n k
  F : Field n 1
  hk : 0 < k
  xf : Before Axis F
  fa : Before F A

namespace Contribution

variable (D : Contribution n k w)

def mask : Mask n k w where
  X := D.Axis
  Y := D.B
  F := D.F
  source := D.hk
  target := D.L.pos
  disjoint := .inl ((D.xf.trans D.fa).trans D.ab)
  xf := D.xf
  fy := D.fa.trans D.ab

def device (minus : Bool) :=
  D.mask.device ++ D.toMultiply.signed minus ++ dagger D.mask.device

theorem length (minus : Bool) :
    (D.device minus).length ≤ 10*w + (w+1)*(42*w) := by sorry

def value (x : BitVec k) (enabled minus : Bool) : ℤ :=
  if enabled then (if minus then -(2*x.toInt+1) else 2*x.toInt+1) else 0

theorem action (minus : Bool) {s : Bits n} {a x : ℤ} {v : BitVec k}
    (hv : Holds D.Axis s v) (ha : Holds D.A s (BitVec.ofInt w a)) (hb : Holds D.B s 0)
    (hx : Holds D.L.X s (BitVec.ofInt w x)) (hy : Holds D.L.Y s 0) (hc : Holds D.L.C s 0) :
    run (D.device minus) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (x + a*value v (s D.mask.flag) minus))) := by sorry

variable {N K W : ℕ → ℕ} {P : ∀ q, Contribution (N q) (K q) (W q)}

theorem uniform (minus : Bool) (ha : ProductWires (fun q => (P q).toMultiply))
    (hk : Fast K) (hx : Fast (fun q => (P q).Axis.start)) (hf : Fast (fun q => (P q).F.start)) :
    Uniform parameters N (fun q => (P q).device minus) := by sorry

end Contribution

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single list constructor handles every length width -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
open PulseSlot (Port Raw supply Signals overhead Slice)
open BitCircuit (width code)
open RoutingCircuit (toBits toBits_val)
open Tableaux (Word)
variable {s n w d u r b κ τ K : ℕ}

def before (d u r b κ τ : ℕ) :=
  if Nat.clog 2 d = 0 then width (Port d u r b κ τ) else front r κ τ

def after (d u b : ℕ) :=
  if Nat.clog 2 d = 0 then 0 else back b u

abbrev size (d u r b κ τ : ℕ) :=
  total (before d u r b κ τ) (nbits d) (after d u b)

def gates (d u r b κ τ : ℕ) : Circuit (size d u r b κ τ) :=
  circuit (before d u r b κ τ) (nbits d) (after d u b)

theorem size_eq (d u r b κ τ : ℕ) :
    size d u r b κ τ = space d u r b κ τ := by sorry

theorem input (d u r b κ τ : ℕ) :
    width (Port d u r b κ τ) ≤ size d u r b κ τ := by sorry

theorem output (d u r b κ τ : ℕ) :
    width (Raw d u r b κ τ) ≤ size d u r b κ τ := by sorry

theorem cost (d u r b κ τ : ℕ) :
    (gates d u r b κ τ).length ≤ overhead d u r b κ τ := by sorry

theorem circuit_supply (x : Port d u r b κ τ) (hs : s = before d u r b κ τ)
    (hn : n = nbits d) (hw : w = after d u b)
    (hi : width (Port d u r b κ τ) ≤ total s n w)
    (ho : width (Raw d u r b κ τ) ≤ total s n w) :
    run (circuit s n w) (ReachPad hi (ket (code x))) =
      ReachPad ho (ket (code (supply x))) := by sorry

theorem forward (x : Port d u r b κ τ) :
    run (gates d u r b κ τ) (ReachPad (input d u r b κ τ) (ket (code x))) =
      ReachPad (output d u r b κ τ) (ket (code (supply x))) := by sorry

theorem backward (x : Port d u r b κ τ) :
    run (dagger (gates d u r b κ τ)) (ReachPad (output d u r b κ τ) (ket (code (supply x)))) =
      ReachPad (input d u r b κ τ) (ket (code x)) := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Equals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed five-bit equality test for the empty, representation, dual, array and imaginary phase bits. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open NandCompiler (join zeros left right join_left join_right bits_ext)
open Toffoli (flip_same flip_other)
open SmallReflectionTM (Sets)

def onBits (x : Bits n) := (List.finRange n).filter x
def xorBits (x : Bits n) := (onBits x).map bitNot

theorem xor_action_aux (l : List (Fin n)) (hl : l.Nodup) (y : Bits n) :
    run (l.map bitNot) (ket y) = ket (fun i => if i ∈ l then !y i else y i) := by sorry

theorem xor_action (x y : Bits n) :
    run (xorBits x) (ket y) = ket (fun i => y i ^^ x i) := by sorry

theorem xor_uniform (x : Bits n) :
    Uniform parameters (fun _ => n) (fun _ => xorBits x) := by sorry

def equals (x : Bits 5) := xorBits (join x (zeros 6)) ++ blankTest 4

theorem equals_sets (x : Bits 5) :
    Sets (a:=5) (fun y => decide (y = x)) (equals x) := by sorry

theorem equals_length (x : Bits 5) : (equals x).length ≤ 47 := by sorry

theorem equals_uniform (x : Bits 5) :
    Uniform parameters (fun _ => 5+(1+5)) (fun _ => equals x) := by sorry

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical action, restoration and width ledger on every guarded slice -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
open PulseSlot (Port Raw supply Signals overhead Slice)
open BitCircuit (width code)
open RoutingCircuit (toBits toBits_val)
open Tableaux (Word)
variable {s n w d u r b κ τ K : ℕ}

theorem setup_all (x : Slice K d r κ τ) (hx : x.actual)
    (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    run (gates d u r b κ τ) (ReachPad (input d u r b κ τ) (x.start b hu hp)) =
      ReachPad (output d u r b κ τ) (x.source b hu hp) := by sorry

theorem undo_all (x : Slice K d r κ τ) (hx : x.actual)
    (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    run (dagger (gates d u r b κ τ)) (ReachPad (output d u r b κ τ) (x.source b hu hp)) =
      ReachPad (input d u r b κ τ) (x.start b hu hp) := by sorry

theorem extra (d u r b κ τ : ℕ) :
    size d u r b κ τ = width (Port d u r b κ τ) +
      (1+(nbits d+1)+(nbits d+1-Nat.clog 2 d)) := by sorry

theorem cost_both (d u r b κ τ : ℕ) :
    (gates d u r b κ τ).length + (dagger (gates d u r b κ τ)).length ≤
      2 * overhead d u r b κ τ := by sorry

theorem setup_linear {ι : Type} [Fintype ι] (x : ι → Slice K d r κ τ)
    (hx : ∀ i, (x i).actual) (μ : ι → ℂ) (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    let y := ∑ i, μ i • (x i).start b hu hp
    let z := ∑ i, μ i • (x i).source b hu hp
    run (gates d u r b κ τ) (ReachPad (input d u r b κ τ) y) =
      ReachPad (output d u r b κ τ) z ∧
    run (dagger (gates d u r b κ τ)) (ReachPad (output d u r b κ τ) z) =
      ReachPad (input d u r b κ τ) y := by sorry

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The five-bit word is read in place. Internal test ancillas are cleaned before any signed arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

structure Select (n : ℕ) where
  F : Field n 1
  start : 0+5 ≤ F.start
  fits : F.start+3+(1+5) ≤ n

def Header (s : Bits n) (x : Bits 5) :=
  ∀ j : Fin 5, ∀ i : Fin n, i.val = j.val → s i = x j

theorem Header.after {s : Bits n} {x : Bits 5} (hs : Header s x)
    (Y : Field n w) (hy : 5 ≤ Y.start) (u : BitVec w) : Header (write Y s u) x := by sorry

namespace Select

variable (S : Select n)

def Bank := (⟨S.F.start,by have := S.fits; omega⟩ : Field n 9)
abbrev bit := S.F.wire (by decide) 0

theorem zone : S.F.start ≤ S.bit.val ∧ S.bit.val < S.F.start+3 := by sorry

def device (x : Bits 5) := probe S.start S.fits S.bit S.zone (equals x)

theorem length (x : Bits 5) : (S.device x).length ≤ 95 := by sorry

theorem action {s : Bits n} {y : Bits 5} (hy : Header s y) (hz : Holds S.Bank s 0)
    (x : Bits 5) :
    run (S.device x) (ket s) = ket (Function.update s S.bit (decide (y = x))) := by sorry

variable {N : ℕ → ℕ} {T : ∀ q, Select (N q)}

theorem uniform (x : Bits 5) (hn : Fast N) (hf : Fast (fun q => (T q).F.start)) :
    Uniform parameters N (fun q => (T q).device x) := by sorry

end Select

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A uniform machine including every zero-width branch -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty
open Model Control
open NandCompiler (ket zeros left right join join_left join_right bits_ext)
open SmallUniform (testWidth cmp cmpInput cmpWire)
open scoped Classical
open PulseSlot (Port Raw supply Signals overhead Slice)
open BitCircuit (width code)
open RoutingCircuit (toBits toBits_val)
open Tableaux (Word)

open EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_eq nat_sub)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {D U R B P T : ℕ → ℕ}

theorem printer
    (hs : Fast (fun x => front (R x) (P x) (T x)))
    (hn : Fast (fun x => Nat.clog 2 (D x)))
    (hw : Fast (fun x => back (B x) (U x))) :
    Generation.Uniform parameters _ (fun x => gates (D x) (U x) (R x) (B x) (P x) (T x)) := by sorry

theorem output_size_fast
    (hs : Fast (fun x => front (R x) (P x) (T x)))
    (hn : Fast (fun x => Nat.clog 2 (D x)))
    (hw : Fast (fun x => back (B x) (U x))) :
    Fast (fun x => size (D x) (U x) (R x) (B x) (P x) (T x)) := by sorry

namespace Request
open SignalCopy.Port (k m r b κ τ signals Payload signal_fast)
open PulseRoute (widthN)
open Hot.Actual (fast_clog)

def d (x : ℕ) := 2 ^ widthN (k x + m x)
def u (x : ℕ) := 2 ^ (Nat.clog 2 (r x)+1)
def wires (x : ℕ) := size (d x) (u x) (r x) (b x) (κ x) (τ x)
def program (x : ℕ) : Circuit (wires x) := gates (d x) (u x) (r x) (b x) (κ x) (τ x)

theorem d_fast : Fast (fun x => Nat.clog 2 (d x)) := by sorry

theorem back_eq (b u : ℕ) : back b u = b*b*Nat.clog 2 u := by sorry

theorem back_fast : Fast (fun x => back (b x) (u x)) := by sorry

theorem wires_fast : Fast wires := by sorry

theorem uniform : Generation.Uniform parameters wires program := by sorry

theorem uniform_inverse : Generation.Uniform parameters wires (fun x => dagger (program x)) := by sorry

end Request
end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A conditioned multiply-accumulate, including the sign choice, its five-bit selector, and all uncomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

theorem Holds.change_other {X : Field n k} {s : Bits n} {u : BitVec k}
    (h : Holds X s u) (i : Fin n) (hi : i.val < X.start ∨ X.start+k ≤ i.val) (v : Bool) :
    Holds X (Function.update s i v) u := by sorry

theorem write_after (X : Field n w) (s : Bits n) (i : Fin n) (hi : i.val < X.start)
    (u : BitVec w) (b : Bool) :
    write X (Function.update s i b) u = Function.update (write X s u) i b := by sorry

structure Slot (n w : ℕ) extends Multiply n w where
  S : Select n
  sa : Before S.Bank A

structure Pick (S : Select n) (k : ℕ) where
  Axis : Field n k
  pos : 0 < k
  before : Before Axis S.F
  minus : Bool

namespace Slot
variable (D : Slot n w)

theorem fa : Before D.S.F D.A := by sorry

def part (p : Pick D.S k) : Contribution n k w where
  toMultiply := D.toMultiply
  Axis := p.Axis
  F := D.S.F
  hk := p.pos
  xf := p.before
  fa := D.fa

def branch (x : Bits 5) (p : Pick D.S k) :=
  D.S.device x ++ (D.part p).device p.minus ++ dagger (D.S.device x)

theorem branch_length (x : Bits 5) (p : Pick D.S k) :
    (D.branch x p).length ≤ 190 + 10*w + (w+1)*(42*w) := by sorry

theorem earlier : 5 ≤ D.L.X.start := by sorry

structure Ready (s : Bits n) (y : Bits 5) (a : ℤ) : Prop where
  code : Header s y
  zero : Holds D.S.Bank s 0
  left : Holds D.A s (BitVec.ofInt w a)
  right : Holds D.B s 0
  temp : Holds D.L.Y s 0
  carry : Holds D.L.C s 0

theorem Ready.writeX {D : Slot n w} {s : Bits n} {y : Bits 5} {a : ℤ}
    (h : D.Ready s y a) (u : BitVec w) : D.Ready (write D.L.X s u) y a := by sorry

def amount (v : BitVec k) (minus : Bool) : ℤ :=
  if minus then -(2*v.toInt+1) else 2*v.toInt+1

theorem branch_run (x : Bits 5) (p : Pick D.S k)
    {s : Bits n} {y : Bits 5} {a z : ℤ} {v : BitVec k}
    (h : D.Ready s y a) (hv : Holds p.Axis s v) (hx : Holds D.L.X s (BitVec.ofInt w z)) :
    run (D.branch x p) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (z + if y=x then a*amount v p.minus else 0))) := by sorry

end Slot

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Generated setup and restoration on the entire coherent slice state -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.Empty.Request

open Model Control BitCircuit
open PulseSlot (Slice Raw overhead)
open SignalCopy.Port (r b κ τ Payload)
open SmallEraseTM (parameters)

def Drives (d u r b κ τ : ℕ) (W : Circuit (size d u r b κ τ)) : Prop :=
    W.length + (dagger W).length ≤ 2 * overhead d u r b κ τ ∧
    ∃ (hi : width (PulseSlot.Port d u r b κ τ) ≤ size d u r b κ τ)
      (ho : width (Raw d u r b κ τ) ≤ size d u r b κ τ),
    ∀ (K : ℕ) (ι : Type) [Fintype ι] (x : ι → Slice K (d) (r) (κ) (τ)),
      (∀ i, (x i).actual) → ∀ (μ : ι → ℂ) (hu : 2*r ≤ u) (hp : 0 < u),
    let y := ∑ i, μ i • (x i).start b hu hp
    let t := ∑ i, μ i • (x i).source b hu hp
    run W (ReachPad hi y) = ReachPad ho t ∧
    run (dagger W) (ReachPad ho t) = ReachPad hi y
theorem drives (d u r b κ τ : ℕ) : Drives d u r b κ τ (gates d u r b κ τ) := by sorry

theorem generated :
    Generation.Uniform parameters wires program ∧
    Generation.Uniform parameters wires (fun z => dagger (program z)) ∧
    ∀ z, Drives (d z) (u z) (r z) (b z) (κ z) (τ z) (program z) := by sorry

end FourierSchur.OriginalAlphabet.Empty.Request

end
end

-- Digital Pulse Edge TM Matrix Slot Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single gate list implements the full header truth table, with no operation when the group is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

namespace Slot
variable (D : Slot n w) (p : Bits 5 → Pick D.S k)

def live : List (Bits 5) := (Finset.univ : Finset (Bits 5)).toList.filter (fun x => !x 0)

theorem live_length : live.length ≤ 32 := by sorry

def block (l : List (Bits 5)) := l.flatMap (fun x => D.branch x (p x))
def device := D.block p live

def unitCost (w : ℕ) := 190+10*w+(w+1)*(42*w)

theorem block_length (l : List (Bits 5)) : (D.block p l).length ≤ l.length*unitCost w := by sorry

theorem cost : (D.device p).length ≤ 32*unitCost w := by sorry

theorem block_run (l : List (Bits 5)) (hl : l.Nodup)
    {s : Bits n} {y : Bits 5} {a z : ℤ} {v : Bits 5 → BitVec k}
    (h : D.Ready s y a) (hv : ∀ i, Holds (p i).Axis s (v i))
    (hx : Holds D.L.X s (BitVec.ofInt w z)) :
    run (D.block p l) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (z + if y ∈ l then a*amount (v y) (p y).minus else 0))) := by sorry

theorem action {s : Bits n} {y : Bits 5} {a : ℤ} {v : Bits 5 → BitVec k}
    (h : D.Ready s y a) (hv : ∀ i, Holds (p i).Axis s (v i)) (hx : Holds D.L.X s 0) :
    run (D.device p) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (if y 0 then 0 else a*amount (v y) (p y).minus))) := by sorry

end Slot

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Erase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Erasing the source from inverse bit addresses and returning the destination to the front -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
variable {m n p : ℕ}

def swap (m n : ℕ) : Layout (m+n) (n+m) 0 :=
  (Equiv.sumEmpty _ _).trans ((flat n m).symm.trans (turn (flat m n)))

theorem swap_left (i : Fin n) :
    swap m n (.inl (left n m i)) = right m n i := by sorry

theorem swap_right (i : Fin m) :
    swap m n (.inl (right n m i)) = left m n i := by sorry

theorem swap_at (x : Bits m) (y : Bits n) :
    pack (swap m n) (zeros 0) (join y x) = join x y := by sorry

def restore (hm : 1 ≤ m) (r : Fin m → Fin n) : Circuit (m+n) :=
  place (swap m n) (Port.program hm r)

theorem restore_run (hm : 1 ≤ m) (r : Fin m → Fin n) (y : Bits n) :
    run (restore hm r) (ket (join (zeros m) y)) = ket (join (y ∘ r) y) := by sorry

def erase (hm : 1 ≤ m) (r : Fin m → Fin n) :=
  dagger (restore hm r) ++ shift m n

theorem erase_run (hm : 1 ≤ m) (r : Fin m → Fin n) (x : Bits m) (y : Bits n)
    (hx : y ∘ r = x) :
    run (erase hm r) (ket (join x y)) = ReachPad (Nat.le_add_left n m) (ket y) := by sorry

theorem erase_length (hm : 1 ≤ m) (r : Fin m → Fin n) : (erase hm r).length = m+n := by sorry

def swapAddr (m n i : ℕ) := if i < n then m+i else i-n

theorem swapAddr_eq (i : Fin (n+m)) : swapAddr m n i.val = (swap m n (.inl i)).val := by sorry

theorem erase_uniform {M N : ℕ → ℕ} {r : ∀ z, Fin (M z) → Fin (N z)}
    (hm : ∀ z, 1 ≤ M z) (hM : Fast M) (hN : Fast N) (hr : Fast (Select.addr hm r)) :
    Generation.Uniform parameters _ (fun z => erase (hm z) (r z)) := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Slot TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation and its reverse for the same five-bit truth table, over arbitrary polynomial-time wire schedules. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

variable {N W K : ℕ → ℕ} {D : ∀ q, Slot (N q) (W q)}
    {P : ∀ q, Bits 5 → Pick (D q).S (K q)}

structure SlotWires (D : ∀ q, Slot (N q) (W q)) : Prop where
  product : ProductWires (fun q => (D q).toMultiply)
  flag : Fast (fun q => (D q).S.F.start)

theorem SlotWires.reindex (h : SlotWires D) {f : ℕ → ℕ} (hf : Fast f) :
    SlotWires (N:=fun q => N (f q)) (W:=fun q => W (f q)) (fun q => D (f q)) := by sorry

structure PickWires (P : ∀ q, Bits 5 → Pick (D q).S (K q)) : Prop where
  k : Fast K
  axis : ∀ i, Fast (fun q => (P q i).Axis.start)
  sign : ∀ i, ∃ b, ∀ q, (P q i).minus = b

theorem PickWires.branch (h : PickWires P) (hd : SlotWires D) (x : Bits 5) :
    Uniform parameters N (fun q => (D q).branch x (P q x)) := by sorry

theorem PickWires.block (h : PickWires P) (hd : SlotWires D) (l : List (Bits 5)) :
    Uniform parameters N (fun q => (D q).block (P q) l) := by sorry

theorem PickWires.uniform (h : PickWires P) (hd : SlotWires D) :
    Uniform parameters N (fun q => (D q).device (P q)) := by sorry

theorem PickWires.uniform_inverse (h : PickWires P) (hd : SlotWires D) :
    Uniform parameters N (fun q => dagger ((D q).device (P q))) := by sorry

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Prep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Retain an all-ones control and compare a zero-extended length once -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
variable {m n p : ℕ}
open FourierSchur.OriginalAlphabet.Empty (one pins pins_eq)
open SmallUniform (bitNot not_run cmpInput cmpWire)

abbrev inputs (m : ℕ) := (m+1)+1
abbrev bank (m p : ℕ) := inputs m + testWidth p
theorem test_pos (p : ℕ) : 1 ≤ testWidth p := by sorry

theorem bank_pos (m p : ℕ) : 1 ≤ bank m p := by sorry

def cleanWord (x : Bits m) := join x (zeros 1)
def regs (x : Bits m) := join (cleanWord x) (one true)
def fresh (x : Bits m) (p : ℕ) : Bits (bank m p) :=
  join (join (cleanWord x) (zeros 1)) (zeros (testWidth p))
def ready (x : Bits m) (v : BitVec (p+1)) (b : Bool) : Bits (bank m p) :=
  join (regs x) (pins v b)

def mark (m : ℕ) : Circuit (inputs m) := [bitNot (right (m+1) 1 0)]

theorem mark_run (x : Bits m) :
    run (mark m) (ket (join (cleanWord x) (zeros 1))) = ket (regs x) := by sorry

theorem mark_clean (x : Bits m) (p : ℕ) :
    run (place (flat (inputs m) (testWidth p)) (mark m)) (ket (fresh x p)) =
      ket (join (regs x) (zeros (testWidth p))) := by sorry

theorem compare (v t : BitVec (p+1)) :
    run (cmp p t.toNat) (ket (pins v false)) =
      ket (pins v (decide (v.toNat < t.toNat))) := by sorry

def build (q : Fin (testWidth p) → Fin (inputs m)) (d : ℕ) : Circuit (bank m p) :=
  place (flat (inputs m) (testWidth p)) (mark m) ++ Port.program (test_pos p) q ++
    place (turn (flat (inputs m) (testWidth p))) (cmp p d)

theorem built (q : Fin (testWidth p) → Fin (inputs m)) (x : Bits m)
    (v t : BitVec (p+1)) (h : regs x ∘ q = pins v false) :
    run (build q t.toNat) (ket (fresh x p)) =
      ket (ready x v (decide (v.toNat < t.toNat))) := by sorry

theorem build_length (q : Fin (testWidth p) → Fin (inputs m)) (d : ℕ) :
    (build q d).length ≤ 1+testWidth p+16*(p+1) := by sorry

theorem fresh_pad (x : Bits m) (p : ℕ) (hi : m ≤ bank m p) :
    ReachPad hi (ket x) = ket (fresh x p) := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Value
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two off-diagonal rectangles of the actual padded matrix, including the transpose, the conjugate sign and both phase choices. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input axis oddAxis phaseAxis bothInt crop value)
variable {r b τ : ℕ}

def switches (x : Input r k τ) : Bits 5 :=
  ![x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2.1,x.1.2.2.2.2.1]

def lane (x : Input r k τ) (i j : Fin r) (im : Bool) (h : Bits 5) : BitVec k :=
  if h 3 then
    if im ^^ h 4 then x.2.2.2 i j else x.2.2.1 i j
  else if im ^^ h 4 then x.2.1.2 i j else x.2.1.1 i j

def minus (lower im : Bool) (h : Bits 5) : Bool :=
  let rev := h 1 && h 2
  let neg := if lower then !(rev && !im) else !(rev || im)
  neg ^^ (h 4 && !im)

def low (j : Fin r) : Fin (2*r) := finProdFinEquiv ((0 : Fin 2),j)
def high (i : Fin r) : Fin (2*r) := finProdFinEquiv ((1 : Fin 2),i)

def row (hr : 2*r ≤ b) (i j : Fin r) (lower : Bool) :=
  Fin.castLE hr (if lower then high i else low j)
def col (hr : 2*r ≤ b) (i j : Fin r) (lower : Bool) :=
  Fin.castLE hr (if lower then low j else high i)

theorem crop_cast (hr : 2*r ≤ b) (x : Input r k τ) (i j : Fin (2*r)) (im : Bool) :
    crop x (Fin.castLE hr i) (Fin.castLE hr j) im = bothInt x i j im := by sorry

theorem entry_lower (hr : 2*r ≤ b) (x : Input r k τ) (i j : Fin r) (im : Bool) :
    crop x (Fin.castLE hr (high i)) (Fin.castLE hr (low j)) im = phaseAxis x i j im := by sorry

theorem entry_upper (hr : 2*r ≤ b) (x : Input r k τ) (i j : Fin r) (im : Bool) :
    crop x (Fin.castLE hr (low j)) (Fin.castLE hr (high i)) im =
      if im then -phaseAxis x i j im else phaseAxis x i j im := by sorry

theorem phase_sign (x : Input r k τ) (i j : Fin r) (im : Bool) :
    phaseAxis x i j im =
      Slot.amount (lane x i j im (switches x)) (switches x 4 && !im) := by sorry

theorem amount_xor (v : BitVec k) (a c : Bool) :
    Slot.amount v (a ^^ c) =
      if a then -Slot.amount v c else Slot.amount v c := by sorry

theorem entry (hr : 2*r ≤ b) (x : Input r k τ) (i j : Fin r) (lower im : Bool) (z : ℤ) :
    value z x (row hr i j lower) (col hr i j lower) im =
      if switches x 0 then 0 else
        (z * Arithmetic.number x) * Slot.amount (lane x i j im (switches x))
          (minus lower im (switches x)) := by sorry

theorem off_diagonal {x : Input r k τ} {i j : Fin b}
    (h : ¬ ((r ≤ i.val ∧ i.val < 2*r ∧ j.val < r) ∨
      (r ≤ j.val ∧ j.val < 2*r ∧ i.val < r))) (im : Bool) (z : ℤ) :
    value z x i j im = 0 := by sorry

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Move
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Masked writes, inverse comparison and reversible deletion of the old data -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
variable {m n p : ℕ}
open FourierSchur.OriginalAlphabet.Empty (pins)

def data (p : ℕ) (j : Fin (m+1)) : Fin (bank m p) :=
  left (inputs m) (testWidth p) (left (m+1) 1 j)

def ctl (m p : ℕ) (u : Bool) : Fin (bank m p) :=
  if u then left (inputs m) (testWidth p) (right (m+1) 1 0)
  else right (inputs m) (testWidth p) (right (p+1) (1+(p+1)) (left 1 (p+1) 0))

theorem distinct (u : Bool) (p : ℕ) (j : Fin (m+1)) : ctl m p u ≠ data p j := by sorry

theorem read_ctl (x : Bits m) (v : BitVec (p+1)) (b u : Bool) :
    ready x v b (ctl m p u) = (u || b) := by sorry

theorem read_data (x : Bits m) (v : BitVec (p+1)) (b : Bool) (i : Fin (m+1)) :
    ready x v b (data p i) = cleanWord x i := by sorry

def enable (m p : ℕ) (u : Fin n → Bool) := fun i => ctl m p (u i)
def route (p : ℕ) (r : Fin n → Fin (m+1)) := fun i => data p (r i)

theorem separate_ctl (p : ℕ) (u : Fin n → Bool) (r : Fin n → Fin (m+1)) :
    ∀ i, enable m p u i ≠ route p r i := by sorry

def target (u : Fin n → Bool) (r : Fin n → Fin (m+1)) (x : Bits m) (b : Bool) : Bits n :=
  fun i => (u i || b) && cleanWord x (r i)

theorem read_mask (u : Fin n → Bool) (r : Fin n → Fin (m+1))
    (x : Bits m) (v : BitVec (p+1)) (b : Bool) :
    Select.mask (enable m p u) (route p r) (ready x v b) = target u r x b := by sorry

def program (hn : 1 ≤ n) (q : Fin (testWidth p) → Fin (inputs m)) (d : ℕ)
    (u : Fin n → Bool) (r : Fin n → Fin (m+1)) (f : Fin (bank m p) → Fin n) :=
  let a := place (flat (bank m p) n) (build q d)
  a ++ Select.program hn (separate_ctl p u r) ++ dagger a ++ erase (bank_pos m p) f

theorem program_length (hn : 1 ≤ n) (q : Fin (testWidth p) → Fin (inputs m)) (d : ℕ)
    (u : Fin n → Bool) (r : Fin n → Fin (m+1)) (f : Fin (bank m p) → Fin n) :
    (program hn q d u r f).length ≤ m + 6*n + 48*(p+1) := by sorry

theorem across {x y : Bits m} {C : Circuit m} (h : run C (ket x) = ket y) (z : Bits n) :
    run (place (flat m n) C) (ket (join x z)) = ket (join y z) := by sorry

theorem move (hn : 1 ≤ n) (q : Fin (testWidth p) → Fin (inputs m))
    (u : Fin n → Bool) (r : Fin n → Fin (m+1)) (f : Fin (bank m p) → Fin n)
    (x : Bits m) (y : Bits n) (v t : BitVec (p+1))
    (hq : regs x ∘ q = pins v false)
    (hr : target u r x (decide (v.toNat < t.toNat)) = y)
    (hf : y ∘ f = fresh x p)
    (hi : m ≤ bank m p + n) :
    run (program hn q t.toNat u r f) (ReachPad hi (ket x)) =
      ReachPad (Nat.le_add_left n (bank m p)) (ket y) := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Board
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit row-major addresses. Coordinates are ordered by array, component, row and column, then little-endian bit index. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input value)
variable {r b τ : ℕ}

def digit (i : Bool) : Fin 2 := if i then 1 else 0

def component (r : ℕ) (im : Bool) (i j : Fin r) : Fin (2*(r*r)) :=
  finProdFinEquiv (digit im,finProdFinEquiv (i,j))

def signal (r : ℕ) (arr im : Bool) (i j : Fin r) : Fin (2*(2*(r*r))) :=
  finProdFinEquiv (digit arr,component r im i j)

theorem digit_val (i : Bool) : (digit i).val = i.toNat := by sorry

theorem component_val (im : Bool) (i j : Fin r) :
    (component r im i j).val = j.val + r*i.val + (r*r)*im.toNat := by sorry

theorem signal_val (arr im : Bool) (i j : Fin r) :
    (signal r arr im i j).val =
      (component r im i j).val + (2*(r*r))*arr.toNat := by sorry

theorem component_inj {im im' : Bool} {i j i' j' : Fin r}
    (h : component r im i j = component r im' i' j') :
    im = im' ∧ i = i' ∧ j = j' := by sorry

def dataStart (τ : ℕ) := 5+(τ+2)
def source (r k τ : ℕ) := dataStart τ + (2*(2*(r*r)))*k
def result (b w : ℕ) := 2*(b*b)*w

variable {a m : ℕ}

theorem within (i : Fin m) (a w : ℕ) : a+i.val*w+w ≤ a+m*w := by sorry

def register (ha : a+m*w ≤ n) (i : Fin m) : Field n w :=
  ⟨a+i.val*w, (within i a w).trans ha⟩

theorem apart_register (ha : a+m*w ≤ n) {i j : Fin m} (h : i ≠ j) :
    Apart (register ha i) (register ha j) := by sorry

structure Board (n r b k w τ : ℕ) where
  D : Slot n w
  pos : 0 < k
  hr : 2*r ≤ b
  base : ℕ
  src : source r k τ ≤ base
  dst : base + result b w ≤ D.S.F.start

namespace Board

variable (B : Board n r b k w τ)

theorem fit : B.base + result b w ≤ n := by sorry

theorem flag : source r k τ ≤ B.D.S.F.start := by sorry

include B in
theorem room : source r k τ ≤ n := by sorry

def axis (arr im : Bool) (i j : Fin r) : Field n k :=
  register (a:=dataStart τ) B.room (signal r arr im i j)

def output (im : Bool) (i j : Fin b) : Field n w :=
  register (a:=B.base) B.fit (component b im i j)

theorem axis_end (arr im : Bool) (i j : Fin r) :
    (B.axis arr im i j).start+k ≤ B.base := by sorry

theorem output_start (im : Bool) (i j : Fin b) :
    B.base ≤ (B.output im i j).start := by sorry

theorem output_end (im : Bool) (i j : Fin b) : Before (B.output im i j) B.D.S.F := by sorry

def pick (i j : Fin r) (lower im : Bool) (x : Bits 5) : Pick B.D.S k where
  Axis := B.axis (x 3) (im ^^ x 4) i j
  pos := B.pos
  before := (within (signal r (x 3) (im ^^ x 4) i j) _ _).trans B.flag
  minus := minus lower im x

def coord (x : Input r k τ) (arr im : Bool) (i j : Fin r) : BitVec k :=
  if arr then
    if im then x.2.2.2 i j else x.2.2.1 i j
  else if im then x.2.1.2 i j else x.2.1.1 i j

structure Ready (s : Bits n) (x : Input r k τ) (z : ℤ) : Prop where
  slot : B.D.Ready s (switches x) (z*Arithmetic.number x)
  clear : Holds B.D.L.X s 0
  fields : ∀ arr im i j, Holds (B.axis arr im i j) s (coord x arr im i j)

theorem scalar (i j : Fin r) (lower im : Bool) {s : Bits n} {x : Input r k τ} {z : ℤ}
    (h : B.Ready s x z) :
    run (B.D.device (B.pick i j lower im)) (ket s) =
      ket (write B.D.L.X s (BitVec.ofInt w (value z x (row B.hr i j lower)
        (col B.hr i j lower) im))) := by sorry

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Move TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single generator for the row conversion from effective wire addresses -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
variable {m n p : ℕ}
variable {M N P D : ℕ → ℕ}
variable {q : ∀ z, Fin (testWidth (P z)) → Fin (inputs (M z))}
  {u : ∀ z, Fin (N z) → Bool} {r : ∀ z, Fin (N z) → Fin (M z+1)}
  {f : ∀ z, Fin (bank (M z) (P z)) → Fin (N z)}

theorem inputs_fast (hm : Fast M) : Fast (fun z => inputs (M z)) := by sorry

theorem test_fast (hp : Fast P) : Fast (fun z => testWidth (P z)) := by sorry

theorem bank_fast (hm : Fast M) (hp : Fast P) : Fast (fun z => bank (M z) (P z)) := by sorry

theorem build_uniform (hm : Fast M) (hp : Fast P) (hd : Fast D)
    (hq : Fast (Select.addr (fun z => test_pos (P z)) q)) :
    Generation.Uniform parameters _ (fun z => build (q z) (D z)) := by sorry

theorem uniform (hn : ∀ z, 1 ≤ N z) (hm : Fast M) (hN : Fast N) (hp : Fast P) (hd : Fast D)
    (hq : Fast (Select.addr (fun z => test_pos (P z)) q))
    (hu : Fast (Select.addr hn (fun z => enable (M z) (P z) (u z))))
    (hr : Fast (Select.addr hn (fun z => route (P z) (r z))))
    (hf : Fast (Select.addr (fun z => bank_pos (M z) (P z)) f)) :
    Generation.Uniform parameters _ (fun z => program (hn z) (q z) (D z) (u z) (r z) (f z)) := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Save
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each physical matrix word is written by computation, a contiguous CNOT copy and exact inverse computation. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input value)
variable {r b τ : ℕ}

namespace Board
variable (B : Board n r b k w τ)

theorem min_base : 5 ≤ B.base := by sorry

theorem Ready.keep {B : Board n r b k w τ}
    {s : Bits n} {x : Input r k τ} {z : ℤ} (h : B.Ready s x z)
    {Y : Field n w} (hb : B.base ≤ Y.start) (hy : Before Y B.D.S.F)
    (u : BitVec w) : B.Ready (write Y s u) x z := by sorry

abbrev dest (i j : Fin r) (lower im : Bool) :=
  B.output im (row B.hr i j lower) (col B.hr i j lower)

theorem dest_before (i j : Fin r) (lower im : Bool) :
    Before (B.dest i j lower im) B.D.L.X := by sorry

def save (i j : Fin r) (lower im : Bool) : Copy n w w where
  X := B.D.L.X
  Y := B.dest i j lower im
  source := B.D.L.pos
  target := B.D.L.pos
  disjoint := .inr (B.dest_before i j lower im)

def gate (i j : Fin r) (lower im : Bool) : Circuit n :=
  B.D.device (B.pick i j lower im) ++ (B.save i j lower im).device ++
    dagger (B.D.device (B.pick i j lower im))

def wordCost (w : ℕ) := 2*(32*Slot.unitCost w)+w

theorem gate_length (i j : Fin r) (lower im : Bool) :
    w ≤ (B.gate i j lower im).length ∧ (B.gate i j lower im).length ≤ wordCost w := by sorry

theorem gate_run (i j : Fin r) (lower im : Bool) {s : Bits n} {x : Input r k τ} {z : ℤ}
    (h : B.Ready s x z) (hz : Holds (B.dest i j lower im) s 0) :
    run (B.gate i j lower im) (ket s) = ket (write (B.dest i j lower im) s
      (BitVec.ofInt w (value z x (row B.hr i j lower) (col B.hr i j lower) im))) := by sorry

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Effective reads of fixed-width subregisters, including zero extension -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove.Field
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
variable {m n p a b d t u v o δ : ℕ} {x : ℕ → Bool}

def cut (n : ℕ) (f g : ℕ → ℕ) (i : ℕ) := if i < n then f i else g (i-n)
def get (z : Bits n) (i : ℕ) := if h : i < n then z ⟨i,h⟩ else false
def take (n : ℕ) (x : ℕ → Bool) (f : ℕ → ℕ) : Bits n := fun i => x (f i.val)
def loc (o : ℕ) (i : ℕ) := o+i
def resize (δ o u : ℕ) (i : ℕ) := if i < u then o+i else δ

theorem take_cut (f g : ℕ → ℕ) (x : ℕ → Bool) (n m : ℕ) :
    take (n+m) x (cut n f g) = join (take n x f) (take m x g) := by sorry

theorem take_empty (h : x δ = false) (m : ℕ) :
    take m x (fun _ => δ) = zeros m := by sorry

def At (x : ℕ → Bool) (o : ℕ) (z : Bits n) : Prop :=
  ∀ i : Fin n, x (o+i.val) = z i

theorem at_get (z : Bits n) : At (get z) 0 z := by sorry

namespace At
variable {y : Bits m} {z : Bits n}

theorem read (h : At x o z) : take n x (loc o) = z := by sorry

theorem left (h : At x o (join y z)) : At x o y := by sorry

theorem right (h : At x o (join y z)) : At x (o+m) z := by sorry

theorem zero (h : At x o (zeros (n+1))) : x o = false := by sorry

end At

def label (u a : ℕ) : Bits u := fun i => a.testBit i.val

theorem label_fin (i : Fin d) : label (Nat.clog 2 d) i.val = BitCircuit.code i := by sorry

theorem label_bitvec (i : BitVec d) : label d i.toNat = BitCircuit.code i := by sorry

theorem high {i : ℕ} (h : a < 2^u) (hi : u ≤ i) : a.testBit i = false := by sorry

theorem At.resize_label (h : At x o (label u a)) (h₀ : x δ = false) (ha : a < 2^u) (v : ℕ) :
    take v x (resize δ o u) = label v a := by sorry

end FourierSchur.OriginalAlphabet.RowMove.Field

end
end

-- Digital Pulse Edge TM Matrix Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four rectangular scans visit exactly the two off-diagonal rectangles in both real and imaginary planes, without duplicates. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input value)
variable {r b τ : ℕ}

namespace Board
variable (B : Board n r b k w τ)

abbrev Site (b : ℕ) := Bool × Fin b × Fin b
abbrev Step (r : ℕ) := Bool × Bool × Fin (r*r)

def plan (r : ℕ) : List (Step r) :=
  [false,true].product ([false,true].product (List.finRange (r*r)))

theorem unique (r : ℕ) : (plan r).Nodup := by sorry

theorem present (t : Step r) : t ∈ plan r := by sorry

theorem plan_length (r : ℕ) : (plan r).length = 4*(r*r) := by sorry

def fst (u : Fin (r*r)) : Fin r := (finProdFinEquiv.symm u).1
def snd (u : Fin (r*r)) : Fin r := (finProdFinEquiv.symm u).2
def site (hr : 2*r ≤ b) (t : Step r) : Site b :=
  (t.2.1,row hr (fst t.2.2) (snd t.2.2) t.1,col hr (fst t.2.2) (snd t.2.2) t.1)

theorem high_val (i : Fin r) : (high i).val = i.val+r := by sorry

theorem low_val (i : Fin r) : (low i).val = i.val := by sorry

theorem site_injective (hr : 2*r ≤ b) : Function.Injective (site hr) := by sorry

def word (p : Site b) (x : Input r k τ) (z : ℤ) (w : ℕ) :=
  BitVec.ofInt w (value z x p.2.1 p.2.2 p.1)

theorem zero_else (hr : 2*r ≤ b) (p : Site b) (hp : p ∉ (plan r).map (site hr))
    (x : Input r k τ) (z : ℤ) (w : ℕ) : word p x z w = 0 := by sorry

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Letters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Consecutive little-endian letters and their exact logical interpretation -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove.Field
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
variable {m n p a b d t u v o δ : ℕ} {x : ℕ → Bool}
open Hot (rows)
open GridTensorCore (read read_at)
open BitCircuit (width code)
open Tableaux (Word)
open PulseRoutePlace (transport transport_ket)

def letters (u : ℕ) (w : Fin t → ℕ) : Bits (t*u) :=
  (read (rows t u)).symm (fun i => label u (w i))

theorem letter_at (u : ℕ) (w : Fin t → ℕ) (i : Fin t) (b : Fin u) :
    letters u w (rows t u ⟨i,b⟩) = (w i).testBit b.val := by sorry

def wordAddr (δ o u v : ℕ) (j : ℕ) :=
  resize δ (o + u*(j/v)) u (j%v)

theorem wordAddr_at (i : Fin t) (b : Fin v) :
    wordAddr δ o u v (rows t v ⟨i,b⟩).val = resize δ (o+u*i.val) u b.val := by sorry

theorem At.letters_read {w : Fin t → ℕ} (h : At x o (letters u w))
    (h₀ : x δ = false) (hw : ∀ i, w i < 2^u) (v : ℕ) :
    take (t*v) x (wordAddr δ o u v) = letters v w := by sorry

def order (t d : ℕ) : Fin (t*Nat.clog 2 d) ≃ Fin (width (Word t d)) :=
  finProdFinEquiv.symm.trans (BitCircuit.loc (Fin t) (width (Fin d)))

theorem ordered (w : Word t d) :
    code w ∘ order t d = letters (Nat.clog 2 d) (fun i => (w i).val) := by sorry

theorem physical (w : Word t d) :
    PulseRoutePlace.transport (order t d).symm (ket (code w)) =
      ket (letters (Nat.clog 2 d) (fun i => (w i).val)) := by sorry

end FourierSchur.OriginalAlphabet.RowMove.Field

end
end

-- Digital Pulse Edge TM Matrix Trail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All matrix words are computed in place. Every wire outside the destination is restored, including all carries and both header tests. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input value)
variable {r b τ : ℕ}

namespace Board
variable (B : Board n r b k w τ)

def target (p : Site b) := B.output p.1 p.2.1 p.2.2

theorem apart {p q : Site b} (h : p ≠ q) : Apart (B.target p) (B.target q) := by sorry

def Values (s : Bits n) (v : Site b → BitVec w) :=
  ∀ p, Holds (B.target p) s (v p)

def Outside (s t : Bits n) : Prop :=
  ∀ i : Fin n, (∀ p, i.val < (B.target p).start ∨ (B.target p).start+w ≤ i.val) → t i = s i

theorem Values.record {B : Board n r b k w τ} {s : Bits n} {v : Site b → BitVec w}
    (h : B.Values s v) (p : Site b) (u : BitVec w) :
    B.Values (write (B.target p) s u) (Function.update v p u) := by sorry

def step (t : Step r) := B.gate (fst t.2.2) (snd t.2.2) t.1 t.2.1
def trail (l : List (Step r)) := l.flatMap B.step
def device := B.trail (plan r)

theorem trail_cost (l : List (Step r)) : l.length*w ≤ (B.trail l).length ∧
    (B.trail l).length ≤ l.length*wordCost w := by sorry

theorem cost : 4*(r*r)*w ≤ B.device.length ∧ B.device.length ≤ 4*(r*r)*wordCost w := by sorry

theorem trail_run {s : Bits n} {x : Input r k τ} {z : ℤ} {v : Site b → BitVec w}
    (l : List (Step r)) (hl : l.Nodup) (h : B.Ready s x z) (hv : B.Values s v)
    (hz : ∀ u ∈ l, v (site B.hr u) = 0) :
    ∃ t, run (B.trail l) (ket s) = ket t ∧ B.Outside s t ∧
      B.Values t (fun p => if p ∈ l.map (site B.hr) then word p x z w else v p) := by sorry

theorem action {s : Bits n} {x : Input r k τ} {z : ℤ}
    (h : B.Ready s x z) (hz : B.Values s (fun _ => 0)) :
    ∃ t, run B.device (ket s) = ket t ∧ B.Outside s t ∧
      B.Values t (fun p => word p x z w) := by sorry

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Shape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Concrete source, comparator and load packet addresses -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.RowMove
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open SmallUniform (testWidth cmp shift)
open SmallEraseTM (parameters)
open GridFlagAux (turn pack_turn place_ket)
open FourierSchur.OriginalAlphabet.RowMove.Field (cut take loc resize At label letters wordAddr)
open FourierSchur.OriginalAlphabet.Empty (pins)
variable {m n p : ℕ}

structure Shape where
  a : ℕ
  d : ℕ
  u : ℕ
  t : ℕ
  p : ℕ
  s : ℕ
  v : ℕ

namespace Shape
variable (S : Shape)

abbrev raw := S.a + (S.d + S.t*S.u)
abbrev load := S.a + (S.s + S.t*S.v)
abbrev out := S.a + ((S.p+1) + S.load)
abbrev memory := bank S.raw S.p
abbrev wires := S.memory + S.out

theorem positive : 1 ≤ S.out := by sorry

theorem fits : S.raw ≤ S.wires := by sorry

def source (z : Bits S.a) (k : ℕ) (w : Fin S.t → ℕ) : Bits S.raw :=
  join z (join (label S.d k) (letters S.u w))

def packet (z : Bits S.a) (k : ℕ) (w : Fin S.t → ℕ) : Bits S.load :=
  join z (join (label S.s k) (letters S.v w))

def result (z : Bits S.a) (k : ℕ) (w : Fin S.t → ℕ) (b : Bool) : Bits S.out :=
  join z (join (join (label S.p k) (zeros 1)) (if b then S.packet z k w else zeros S.load))

def queryAt : ℕ → ℕ :=
  cut (S.p+1) (resize S.raw S.a S.d) (fun _ => S.raw)

def loadAt : ℕ → ℕ :=
  cut S.a (loc 0) (cut S.s (resize S.raw S.a S.d)
    (wordAddr S.raw (S.a+S.d) S.u S.v))

def forwardAt : ℕ → ℕ :=
  cut S.a (loc 0) (cut (S.p+1) (cut S.p (resize S.raw S.a S.d)
    (fun _ => S.raw)) S.loadAt)

def blank := S.a+S.p
def reverseAt : ℕ → ℕ :=
  cut S.raw (cut S.a (loc 0) (cut S.d (resize S.blank S.a S.p)
    (wordAddr S.blank (S.a+(S.p+1)+S.a+S.s) S.v S.u))) (fun _ => S.blank)

def blankId : Fin S.out := ⟨S.blank, by unfold out blank; omega⟩

def query (i : Fin (testWidth S.p)) : Fin (inputs S.raw) :=
  left (S.raw+1) 1 (SignalCopy.loc (Nat.succ_pos S.raw) (S.queryAt i.val))

def always (i : Fin S.out) := decide (i.val < S.a+(S.p+1))

def forward (i : Fin S.out) : Fin (S.raw+1) :=
  SignalCopy.loc (Nat.succ_pos S.raw) (S.forwardAt i.val)

def reverse (i : Fin S.memory) : Fin S.out :=
  if h : S.reverseAt i.val < S.out then ⟨S.reverseAt i.val,h⟩ else S.blankId

def circuit : Circuit S.wires :=
  program S.positive S.query (S.t+1) S.always S.forward S.reverse

theorem length : S.circuit.length ≤ S.raw + 6*S.out + 48*(S.p+1) := by sorry

end Shape

theorem get_clean (x : Bits m) (i : ℕ) :
    cleanWord x (SignalCopy.loc (Nat.succ_pos m) i) = Field.get x i := by sorry

end FourierSchur.OriginalAlphabet.RowMove

end
end
