import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.Interactions.LinkPlan
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.PulseGeneration.GuardBank
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.SparsePulses.BridgeTrajectory
import FourierSchur.Interactions.PriceChecked
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.AlphabetCircuits.SignalPort

-- Original Alphabet Port
section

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
      ket (join x (Function.update y i (y i ^^ x (r i)))) := by
  change (controlNot (left M s (r i)) (right M s i) _).act (basis (join x y)) = _
  rw [controlNot_action,join_left]
  cases hb : x (r i) with
  | false =>
    simp only [Bool.false_eq_true,if_false,Bool.xor_false,Function.update_eq_self]
    rfl
  | true =>
    simp only [if_true,Bool.xor_true]
    change ket (flipAt (right M s i) (join x y)) = _
    apply congrArg ket
    apply bits_ext
    · intro j
      rw [flip_other (separate M s j i),join_left,join_left]
    · intro j
      by_cases hj : j = i
      · subst j
        rw [flip_same,join_right,join_right,Function.update_self]
      rw [flip_other ((right_inj M s).ne hj),join_right,join_right,Function.update_of_ne hj]

def row (hs : 1 ≤ s) (r : Fin s → Fin M) (i : ℕ) := [link r (loc hs i)]
def part (hs : 1 ≤ s) (r : Fin s → Fin M) (n : ℕ) := (List.range n).flatMap (row hs r)
def program (hs : 1 ≤ s) (r : Fin s → Fin M) := part hs r s

theorem part_action (hs : 1 ≤ s) (r : Fin s → Fin M) (n : ℕ) (hn : n ≤ s) (x : Bits M) :
    run (part hs r n) (ket (join x (zeros s))) = ket (join x (Select.upto n (x ∘ r))) := by
  induction n with
  | zero =>
    have hz : Select.upto 0 (x ∘ r) = zeros s := by funext i; simp [Select.upto,zeros]
    rw [hz]
    rfl
  | succ n ih =>
    have he : part hs r (n+1) = part hs r n ++ row hs r n := by simp [part,List.range_succ]
    rw [he,run_append,ih (by omega),row,setting]
    exact congrArg (fun b => ket (join x b)) (Select.advance hs hn (x ∘ r))

theorem action (hs : 1 ≤ s) (r : Fin s → Fin M) (x : Bits M) :
    run (program hs r) (ket (join x (zeros s))) = ket (join x (x ∘ r)) := by
  have he : Select.upto s (x ∘ r) = x ∘ r := by funext i; simp [Select.upto,i.isLt]
  rw [program,part_action hs r s le_rfl,he]

theorem length (hs : 1 ≤ s) (r : Fin s → Fin M) : (program hs r).length = s := by
  simp [program,part,List.length_flatMap,row]

variable {W N : ℕ → ℕ} {r : ∀ x, Fin (W x) → Fin (N x)}

theorem uniform (hs : ∀ x, 1 ≤ W x) (hf : Fast W) (hN : Fast N)
    (hr : Fast (Select.addr hs r)) :
    Generation.Uniform parameters (fun x => N x+W x) (fun x => program (hs x) (r x)) := by
  refine uniform_range (fun x => row (hs x) (r x)) (fadd hN hf) hf
    (fun x => (length (hs x) (r x)).symm.le) ?_
  have hm := hN.comp TMPair.unpair.fst
  exact uniform_two (i:=Select.gate hs r) (j:=SignalCopy.dest N hs) (perm cx) (print_perm cx)
    (fadd hm (hf.comp TMPair.unpair.fst)) hr (fadd hm (loc_fast hs hf))
    (fun _ => separate _ _ _ _)

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Ports
section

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
    join (join x y) z (flag m τ j b) = read (rows n 6) z j b := by
  rw [flag,join_right,read_at]

theorem tick_at (x : Bits m) (y : Bits (n*(τ+2))) (z : Bits (n*6))
    (j : Fin n) (b : Fin (τ+2)) :
    join (join x y) z (tick m j b) = read (rows n (τ+2)) y j b := by
  rw [tick,join_left,join_right,read_at]

theorem head_bit {d : ℕ} {f : Bits (1+d)} {b : Bool} {y : Bits d}
    (ho : f (left 1 d 0) = b) (ht : f ∘ right 1 d = y) :
    f = join (code b) y := by
  apply bits_ext
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    erw [join_left]
    exact ho
  intro i
  erw [join_right]
  exact congrFun ht i

theorem source_flag (j : Fin n) (i : Fin (span τ)) (b : Fin 6) (hb : i.val = b.val)
    (h : b.val < 4) : source m τ j i = flag m τ j b := by
  rw [source,dif_pos (by omega)]
  exact congrArg (flag m τ j) (Fin.ext hb)

theorem source_tick (j : Fin n) (i : Fin (span τ)) (b : Fin (τ+2)) (hb : i.val = 4+b.val) :
    source m τ j i = tick m j b := by
  rw [source,dif_neg (by omega)]
  apply congrArg (tick m j (τ:=τ))
  exact Fin.ext (by dsimp only; omega)

theorem gather (x : Bits m) (y : Bits (n*(τ+2))) (z : Bits (n*6))
    (j : Fin n) (v : BitVec (τ+2)) (hy : read (rows n (τ+2)) y j = code v) :
    (join (join x y) z) ∘ source m τ j =
      code (Commands.header (read (rows n 6) z j) v) := by
  let f := read (rows n 6) z j
  simp only [Commands.header,GridFlagAux.code_pair]
  change _ = join (code (f 0)) (join (code (f 1))
    (join (code (f 2)) (join (code (f 3)) (code v))))
  apply head_bit
  · simp only [Function.comp_apply]
    rw [source_flag _ _ 0 rfl (by decide)]
    exact flag_at x y z j 0
  apply head_bit
  · simp only [Function.comp_apply]
    rw [source_flag _ _ 1 rfl (by decide)]
    exact flag_at x y z j 1
  apply head_bit
  · simp only [Function.comp_apply]
    rw [source_flag _ _ 2 rfl (by decide)]
    exact flag_at x y z j 2
  apply head_bit
  · simp only [Function.comp_apply]
    rw [source_flag _ _ 3 rfl (by decide)]
    exact flag_at x y z j 3
  funext i
  simp only [Function.comp_apply]
  rw [source_tick _ _ i (by change 1+(1+(1+(1+i.val))) = 4+i.val; omega),tick_at,hy]

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Empty Layout
section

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

theorem offset_injective (s n w : ℕ) : Function.Injective (offset s n w) := by
  intro i j h
  have e := congrArg Fin.val h
  cases i <;> cases j <;> simp only [offset,compareAddr,keepAddr] at e
  · apply congrArg Sum.inl
    apply Fin.ext
    split_ifs at e <;> omega
  · split_ifs at e <;> omega
  · split_ifs at e <;> omega
  · apply congrArg Sum.inr
    apply Fin.ext
    split_ifs at e <;> omega

def layout (s n w : ℕ) : Layout (total s n w) (testWidth n) (s+w) :=
  Equiv.ofBijective (offset s n w)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨offset_injective _ _ _,by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      unfold total room testWidth
      omega⟩)

theorem active (s n w : ℕ) (i : Fin (testWidth n)) :
    (layout s n w (.inl i)).val = compareAddr s n w i.val := rfl

theorem idle (s n w : ℕ) (i : Fin (s+w)) :
    (layout s n w (.inr i)).val = keepAddr s n i.val := rfl

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Original Alphabet Port Bank
section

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
    route m n τ (rows n (span τ) ⟨j,i⟩) = source m τ j i := by
  simp only [route,Equiv.symm_apply_apply]

def table (z : Bits (n*6)) (v : Fin n → BitVec (τ+2)) : Bits (n*span τ) :=
  (read (rows n (span τ))).symm (fun j => code (Commands.header (read (rows n 6) z j) (v j)))

theorem table_at (z : Bits (n*6)) (v : Fin n → BitVec (τ+2)) (j : Fin n) :
    read (rows n (span τ)) (table z v) j =
      code (Commands.header (read (rows n 6) z j) (v j)) := by
  rw [table,Equiv.apply_symm_apply]

theorem complete (x : Bits m) (y : Bits (n*(τ+2))) (z : Bits (n*6))
    (v : Fin n → BitVec (τ+2)) (hy : ∀ j, read (rows n (τ+2)) y j = code (v j)) :
    join (join x y) z ∘ route m n τ = table z v := by
  apply (read (rows n (span τ))).injective
  funext j i
  rw [table_at,read_at,Function.comp_apply,route_at]
  exact congrFun (gather x y z j _ (hy j)) i

def ports (m τ : ℕ) (hn : 1 ≤ n) : Circuit (carrier m n τ + n*span τ) :=
  program (Nat.mul_pos hn (by unfold span; omega)) (route m n τ)

theorem ports_length (m τ : ℕ) (hn : 1 ≤ n) : (ports m τ hn).length = n*span τ :=
  length _ _

def attach (y : Bits (n*(τ+2))) (z : Bits (n*6)) (ψ : Space m) :=
  slot (flat (m+n*(τ+2)) (n*6)) z (slot (flat m (n*(τ+2))) y ψ)

def routed (y : Bits (n*(τ+2))) (z : Bits (n*6)) (v : Fin n → BitVec (τ+2)) (ψ : Space m) :=
  slot (flat (carrier m n τ) (n*span τ)) (table z v) (attach y z ψ)

theorem ports_action (hn : 1 ≤ n) (y : Bits (n*(τ+2))) (z : Bits (n*6))
    (v : Fin n → BitVec (τ+2)) (hy : ∀ j, read (rows n (τ+2)) y j = code (v j)) (ψ : Space m) :
    run (ports m τ hn) (clean _ (n*span τ) (attach y z ψ)) = routed y z v ψ := by
  have hk (b : Bits m) : run (ports m τ hn) (clean _ (n*span τ) (attach y z (ket b))) =
      routed y z v (ket b) := by
    rw [routed,attach,slot_ket,slot_ket,slot_ket,NandCompiler.clean_ket]
    erw [ports,action,complete b y z v hy]
    rfl
  rw [← NandCompiler.expand ψ]
  simp only [routed,attach,map_sum,map_smul]
  exact Finset.sum_congr rfl fun b _ => congrArg (fun u => ψ b • u) (hk b)

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Empty Pack
section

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
        (right s (n+1+w) (left (n+1) w i))) := by
  apply Fin.ext
  change compareAddr s n w i.val = 1+(s+i.val)
  rw [compareAddr,if_pos i.isLt]

theorem flag_addr (s n w : ℕ) (i : Fin 1) :
    layout s n w (.inl (right (n+1) (1+(n+1)) (left 1 (n+1) i))) =
      left (1+room s n w) (n+1) (left 1 (room s n w) i) := by
  apply Fin.ext
  change compareAddr s n w (n+1+i.val) = i.val
  unfold compareAddr
  split_ifs <;> omega

theorem scratch_addr (s n w : ℕ) (i : Fin (n+1)) :
    layout s n w (.inl (right (n+1) (1+(n+1)) (right 1 (n+1) i))) =
      right (1+room s n w) (n+1) i := by
  apply Fin.ext
  change compareAddr s n w (n+1+(1+i.val)) = 1+room s n w+i.val
  unfold compareAddr room
  split_ifs <;> omega

theorem signal_addr (s n w : ℕ) (i : Fin s) :
    layout s n w (.inr (left s w i)) =
      left (1+room s n w) (n+1) (right 1 (room s n w) (left s (n+1+w) i)) := by
  apply Fin.ext
  change keepAddr s n i.val = 1+i.val
  rw [keepAddr,if_pos i.isLt]

theorem word_addr (s n w : ℕ) (i : Fin w) :
    layout s n w (.inr (right s w i)) =
      left (1+room s n w) (n+1) (right 1 (room s n w)
        (right s (n+1+w) (right (n+1) w i))) := by
  apply Fin.ext
  change keepAddr s n (s+i.val) = 1+(s+(n+1+i.val))
  unfold keepAddr
  split_ifs <;> omega

theorem packed (x : Bits s) (z : Bits w) (y : Bits (n+1)) (f : Bits 1) (t : Bits (n+1)) :
    pack (layout s n w) (join x z) (join y (join f t)) =
      join (join f (join x (join y z))) t := by
  funext i
  obtain ⟨j,rfl⟩ := (layout s n w).surjective i
  cases j with
  | inl j =>
    rw [pack_left]
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin (n+1) ⊕ Fin (1+(n+1)) ≃ Fin (testWidth n)).surjective j
    cases i with
    | inl i =>
      change join y (join f t) (left (n+1) (1+(n+1)) i) = join _ t (layout s n w (.inl (left (n+1) (1+(n+1)) i)))
      rw [head_addr,join_left,join_left,join_right,join_right,join_left]
    | inr i =>
      obtain ⟨u,rfl⟩ := (finSumFinEquiv : Fin 1 ⊕ Fin (n+1) ≃ Fin (1+(n+1))).surjective i
      cases u with
      | inl u =>
        let v := right (n+1) (1+(n+1)) (left 1 (n+1) u)
        change join y (join f t) v = join _ t (layout s n w (.inl v))
        dsimp only [v]
        rw [flag_addr,join_right,join_left,join_left,join_left]
      | inr u =>
        let v := right (n+1) (1+(n+1)) (right 1 (n+1) u)
        change join y (join f t) v = join _ t (layout s n w (.inl v))
        dsimp only [v]
        rw [scratch_addr,join_right,join_right,join_right]
  | inr j =>
    rw [pack_right]
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin w ≃ Fin (s+w)).surjective j
    cases i with
    | inl i =>
      change join x z (left s w i) = join _ t (layout s n w (.inr (left s w i)))
      rw [signal_addr,join_left,join_left,join_right,join_left]
    | inr i =>
      change join x z (right s w i) = join _ t (layout s n w (.inr (right s w i)))
      rw [word_addr,join_right,join_left,join_right,join_right,join_right]

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Original Alphabet Port TM
section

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

theorem pin_at (b : Fin (n*span τ)) : (route m n τ b).val = pin m n τ b.val := by
  obtain ⟨⟨j,i⟩,rfl⟩ := (rows n (span τ)).surjective b
  rw [route_at,pin,Select.rows_div]
  have hh : (rows n (span τ) ⟨j,i⟩).val % span τ = i.val := by
    change (i.val+span τ*j.val) % span τ = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
  rw [hh,source]
  split <;> rfl

variable {M N T I : ℕ → ℕ}

theorem span_fast (ht : Fast T) : Fast (fun z => span (T z)) := by
  have h := fast_const (α:=ℕ) 1
  exact fadd h (fadd h (fadd h (fadd h (fadd ht (fast_const 2)))))

theorem pin_fast (hm : Fast M) (hn : Fast N) (ht : Fast T) (hi : Fast I) :
    Fast (fun z => pin (M z) (N z) (T z) (I z)) := by
  have hj := fdiv hi (span_fast ht)
  have hb := fmod hi (span_fast ht)
  have hw := fadd ht (fast_const 2)
  exact A2TM.choose (nat_lt.comp (hb.pair (fast_const 4)))
    (fadd (fadd hm (fmul hn hw)) (fadd hb (fmul (fast_const 6) hj)))
    (fadd hm (fadd (RawShuffle.difference hb (fast_const 4)) (fmul hw hj)))

theorem total_pos (τ : ℕ) (hn : 1 ≤ n) : 1 ≤ n*span τ :=
  Nat.mul_pos hn (by unfold span; omega)

theorem fast_addr (h : ∀ z, 1 ≤ N z) (hm : Fast M) (hn : Fast N) (ht : Fast T) :
    Fast (Select.addr (fun z => total_pos (T z) (h z)) (fun z => route (M z) (N z) (T z))) := by
  have hl := loc_fast (fun z => total_pos (T z) (h z)) (fmul hn (span_fast ht))
  unfold Select.addr
  simp only [pin_at]
  exact pin_fast (hm.comp TMPair.unpair.fst) (hn.comp TMPair.unpair.fst)
    (ht.comp TMPair.unpair.fst) hl

theorem ports_uniform (h : ∀ z, 1 ≤ N z) (hm : Fast M) (hn : Fast N) (ht : Fast T) :
    Generation.Uniform parameters (fun z => carrier (M z) (N z) (T z) + N z * span (T z))
      (fun z => ports (M z) (T z) (h z)) := by
  exact uniform (fun z => total_pos (T z) (h z)) (fmul hn (span_fast ht))
    (fadd (fadd hm (fmul hn (fadd ht (fast_const 2)))) (fmul hn (fast_const 6)))
    (fast_addr h hm hn ht)

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Empty Bit
section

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
    pins x b = Function.update (cmpInput x) (cmpWire n) b := by
  unfold pins
  apply bits_ext
  · intro i
    rw [join_left,Function.update_of_ne (show left (n+1) (1+(n+1)) i ≠ cmpWire n from
      NandCompiler.separate _ _ _ _),cmpInput,join_left]
  · intro i
    obtain ⟨u,rfl⟩ := (finSumFinEquiv : Fin 1 ⊕ Fin (n+1) ≃ Fin (1+(n+1))).surjective i
    cases u with
    | inl u =>
      let v := right (n+1) (1+(n+1)) (left 1 (n+1) u)
      have hv : v = cmpWire n := by
        apply Fin.ext
        change n+1+u.val = n+1
        omega
      change join _ (join (one b) (zeros (n+1))) v = Function.update (cmpInput x) (cmpWire n) b v
      exact (join_right _ _ _).trans ((join_left _ _ _).trans
        (show b = Function.update (cmpInput x) (cmpWire n) b v by rw [hv,Function.update_self]))
    | inr u =>
      let v := right (n+1) (1+(n+1)) (right 1 (n+1) u)
      have hv : v ≠ cmpWire n := by
        intro e
        have hh : n+1+(1+u.val) = n+1 := congrArg Fin.val e
        omega
      change join _ (join (one b) (zeros (n+1))) v = Function.update (cmpInput x) (cmpWire n) b v
      rw [Function.update_of_ne hv]
      dsimp only [v]
      rw [join_right,join_right,cmpInput,join_right]
      rfl

theorem cmp_zero (x : BitVec (n+1)) :
    run (cmp n 1) (ket (pins x false)) = ket (pins x (decide (x.toNat = 0))) := by
  have ht : cmpInput x (cmpWire n) = false := join_right _ _ _
  have he : Function.update (cmpInput x) (cmpWire n) false = cmpInput x := by
    rw [← ht,Function.update_eq_self]
  let v := BitVec.ofNat (n+1) 1
  have hv : v.toNat = 1 := by
    rw [show v = BitVec.ofNat (n+1) 1 from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    exact Nat.one_lt_pow (by omega) (by decide)
  have hc := SmallUniform.cmp_action x v
  simp only [BitVec.ult_eq_decide,hv,Nat.lt_one_iff] at hc
  rw [pins_eq,pins_eq,he]
  exact hc

theorem compare_at (x : Bits s) (z : Bits w) (y : BitVec (n+1)) :
    let v := join x (join (BitCircuit.code y) z)
    run (place (layout s n w) (cmp n 1))
      (ket (join (join (zeros 1) v) (zeros (n+1)))) =
        ket (join (join (one (decide (y.toNat = 0))) v) (zeros (n+1))) := by
  have hc := GridFlagAux.place_ket (layout s n w) (join x z) _ _ _ (cmp_zero y)
  simp only [pins,packed] at hc
  exact hc

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Original Alphabet Port Setup
section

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

theorem index_fast (A C a : ℝ) (dual : Bool) : Fast (Tape.index A C a dual) :=
  (All.cells_fast A C (Tape.outer A a) a dual).comp Tape.request_fast

theorem cmd_fast (A C a : ℝ) (dual : Bool) : Fast (Commands.size A C a dual) :=
  fadd (Commands.dynamic_fast A C a dual) (Commands.extra_fast A C a dual)

theorem extra_fast (A C a : ℝ) (dual : Bool) : Fast (extra A C a dual) := by
  have h := fast_const (α:=Input) 1
  exact fmul (index_fast A C a dual) (fadd h (fadd h (fadd h
    (fadd h (fadd (Select.depth_fast A a) (fast_const 2))))))

theorem size_fast (A C a : ℝ) (dual : Bool) : Fast (size A C a dual) :=
  fadd (cmd_fast A C a dual) (extra_fast A C a dual)

theorem positive (A C a : ℝ) (dual : Bool) (x : Input) : 1 ≤ Tape.index A C a dual x :=
  All.cells_pos A C (Tape.outer A a) a dual (Tape.request x)

def dispatch (A C a : ℝ) (dual : Bool) (x : Input) : Circuit (size A C a dual x) :=
  ports (Tape.width A C a dual x) (Tape.depth A a x) (positive A C a dual x)

theorem dispatch_uniform (A C a : ℝ) (dual : Bool) :
    Generation.Uniform parameters _ (dispatch A C a dual) := by
  have hd : Generation.Uniform SmallEraseTM.parameters (fun z => size A C a dual (parse z))
      (fun z => dispatch A C a dual (parse z)) :=
    ports_uniform (fun z => positive A C a dual (parse z))
      ((Select.width_fast A C a dual).comp parse_fast)
      ((index_fast A C a dual).comp parse_fast) ((Select.depth_fast A a).comp parse_fast)
  have hu := uniform_pullback hd key parameters id EffectiveLibraryScan.poly_id (by
    intro x p
    rw [parameters,Printer.request,SmallEraseTM.query_eq]
    rfl)
  refine change_width hu ?_ ?_
  · intro x
    exact congrArg (size A C a dual) (parse_key x)
  intro x
  rw [parse_key]

def stream (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Commands.size A C a dual x))
    (x : Input) : Circuit (size A C a dual x) :=
  List.append (α:=Gate (size A C a dual x)) (Timed.extend (extra A C a dual) V x)
    (dispatch A C a dual x)

theorem stream_uniform {V : ∀ x, Circuit (Commands.size A C a dual x)}
    (hV : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters _ (stream A C a dual V) :=
  TMAdjoint.uniform_append (Timed.extend_uniform (extra_fast A C a dual) (cmd_fast A C a dual) hV)
    (dispatch_uniform A C a dual)

theorem stream_cost (V : ∀ x, Circuit (Commands.size A C a dual x)) (x : Input) :
    (stream A C a dual V x).length = (V x).length + extra A C a dual x := by
  erw [stream,List.length_append,Timed.extend,PulseGrid.extend_length,dispatch,ports_length]
  rfl

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Port State
section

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
      (snapshot A C a dual x t s) j = BitCircuit.code (PulseSlot.header dual q w) := by
  intro j L y q w
  have hg := (hs t h u i).2.1
  exact (table_at (Commands.staticBits A C a dual x) (values A C a dual x t s) j).trans
    (congrArg BitCircuit.code hg)

def withPort (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) :=
  slot (flat (Commands.size A C a dual x) (extra A C a dual x)) (snapshot A C a dual x t s)

theorem dispatch_run (A C a : ℝ) (dual : Bool) (x : Input)
    (t : Bits (Timed.clock A C x)) (s : Fin (Tape.index A C a dual x) → ℝ)
    (v : Space (Opening.width a x)) :
    let p := Commands.endState A C a dual x (Select.result A C a dual x t s v)
    run (dispatch A C a dual x) (clean _ (extra A C a dual x) p) =
      withPort A C a dual x t s p := by
  intro p
  let n := Tape.index A C a dual x
  let τ := Tape.depth A a x
  let y := Select.words τ (Select.take A C a dual x t s)
  let z := Commands.staticBits A C a dual x
  let w := values A C a dual x t s
  have hy (j : Fin n) : read (rows n (τ+2)) y j = BitCircuit.code (w j) := by
    unfold y Select.words
    rw [Equiv.apply_symm_apply]
    rfl
  exact ports_action (positive A C a dual x) y z w hy
    (Select.prepared t (Select.words τ s) v)

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Port Bound
section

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
    extra A C a dual x = Tape.work A C a dual x + Tape.index A C a dual x * 4 := by
  rw [extra,show span (Tape.depth A a x) = Tape.depth A a x+2+4 by unfold span; omega,
    Nat.mul_add _ _ 4]
  rfl

theorem bound (A C a : ℝ) (dual : Bool) (k l j : ℕ) (hL : 240 ≤ L) (hd : 1 ≤ d) :
    2*extra A C a dual (k,l,L,d,j) ≤ (Commands.polynomial A C a dual).eval L := by
  obtain ⟨hi,hw⟩ := Commands.tape_size A C a dual k l j hL hd
  rw [extras,Commands.eval A C a dual k l j (by omega : 1 ≤ L) d]
  omega

theorem double_budget {K u v w : ℕ} {P : Polynomial ℕ} (L : ℕ)
    (h : u+u ≤ K * P.eval L) (he : 2*v ≤ P.eval L) (hK : 1 ≤ K) (hw : w = u+v) :
    w+w ≤ K * ((2:Polynomial ℕ)*P).eval L := by
  have hh := he.trans (Nat.le_mul_of_pos_left _ hK)
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.mul_left_comm K]
  omega

theorem stream_bound {K : ℕ} (V : ∀ x, Circuit (Commands.size A C a dual x))
    (hK : 1 ≤ K) (hL : 240 ≤ L) (hd : 1 ≤ d)
    (h : (V (k,l,L,d,j)).length + (dagger (V (k,l,L,d,j))).length ≤
      K * (Commands.polynomial A C a dual).eval L) :
    let W := stream A C a dual V (k,l,L,d,j)
    W.length + (dagger W).length ≤ K * ((2:Polynomial ℕ)*Commands.polynomial A C a dual).eval L := by
  intro W
  rw [dagger_cost] at h ⊢
  exact double_budget L h (bound A C a dual k l j hL hd) hK (stream_cost V (k,l,L,d,j))

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Port Result
section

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
    run U (clean _ w (∑ i, μ i • f i)) = ∑ i, μ i • g i := by
  simp only [map_sum,map_smul,h]

theorem delivers {V : ∀ x, Circuit (Commands.size A C a dual x)} {hL : 240 ≤ L} {hj : j ≤ d}
    (hv : Commands.Implements A C a dual flip k l hL hj (V (k,l,L,d,j))) :
    Delivers A C a dual flip k l hL hj (stream A C a dual V (k,l,L,d,j)) := by
  obtain ⟨_,s,hc,hr,h⟩ := hv
  refine ⟨s,hc,hr,?_⟩
  intro I inst t v μ ψ φ
  let x := (k,l,L,d,j)
  apply Commands.reversible
  unfold ψ φ
  erw [stream,run_append,Timed.extend,← ReachPad_add,PulseGrid.extend_action,(h I t v μ).1,
    ReachPad_add]
  simp only [Commands.endState,map_sum,map_smul]
  refine carry_sum (u:=Commands.size A C a dual x) (w:=extra A C a dual x)
    (dispatch A C a dual x) (f:=fun i => Commands.endState A C a dual x
      (Select.output A C a dual flip hL hj s (t i) (v i))) (g:=fun i =>
      destination A C a dual flip hL hj s (t i) (v i)) μ ?_
  intro i
  exact dispatch_run A C a dual x (t i) s
    (Timed.encoded (s:=2^HaarFinalParam.bits L countPower d) rfl hL hj a dual flip (v i))

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ W : ∀ x, Circuit (size A C a dual x), Generation.Uniform parameters _ W ∧
      Generation.Uniform parameters _ (fun x => dagger (W x)) ∧
      ∀ (k l L d j K : ℕ), k ≤ K → l ≤ K → 1 ≤ K →
        (power countPower:ℝ) ≤ a → 1 ≤ d → (d:ℝ) ≤ Real.exp (a*L) →
        ∀ (hL : 240 ≤ L), RationalPair.library.constant ≤ L → 80*(a+1)+1 ≤ L →
        ∀ (hj : j ≤ d), Delivers A C a dual flip k l hL hj (W (k,l,L,d,j)) ∧
          (W (k,l,L,d,j)).length + (dagger (W (k,l,L,d,j))).length ≤
            K * ((2:Polynomial ℕ)*Commands.polynomial A C a dual).eval L := by
  obtain ⟨V,hV,_,hv⟩ := Commands.full A C a dual flip
  have h := stream_uniform hV
  refine ⟨_,h,TMAdjoint.uniform_dagger h,?_⟩
  intro k l L d j K hk hl hK ha hd hD hL hR ht hj
  obtain ⟨h₁,h₂⟩ := hv k l L d j K hk hl hK ha hd hD hL hR ht hj
  exact ⟨delivers h₁,stream_bound V hK hL hd h₂⟩

end FourierSchur.OriginalAlphabet.Port

end
end

-- Original Alphabet Fan
section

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
    src m h r j a (left h r i) = fromHeader m g r j i := by
  simp only [src,left,Equiv.symm_apply_apply,Sum.elim_inl]

theorem src_grid (m h : ℕ) (j : Fin n) (a : Fin g) (i : Fin r) :
    src m h r j a (right h r i) = fromGrid m n h a i := by
  simp only [src,right,Equiv.symm_apply_apply,Sum.elim_inr]

def line (m g h r : ℕ) (j : Fin n) (b : Fin (g*(h+r))) : Fin (body m n g h r) :=
  let i := (rows g (h+r)).symm b
  src m h r j i.1 i.2

theorem line_at (m h r : ℕ) (j : Fin n) (a : Fin g) (i : Fin (h+r)) :
    line m g h r j (rows g (h+r) ⟨a,i⟩) = src m h r j a i := by
  simp only [line,Equiv.symm_apply_apply]

def output (z : Bits (n*h)) (t : Bits (g*r)) (j : Fin n) : Bits (g*(h+r)) :=
  (read (rows g (h+r))).symm (fun a => join (read (rows n h) z j) (read (rows g r) t a))

theorem output_at (z : Bits (n*h)) (t : Bits (g*r)) (j : Fin n) (a : Fin g) :
    read (rows g (h+r)) (output z t j) a =
      join (read (rows n h) z j) (read (rows g r) t a) := by
  rw [output,Equiv.apply_symm_apply]

theorem reads (x : Bits m) (z : Bits (n*h)) (t : Bits (g*r)) (j : Fin n) :
    (join (join x z) t) ∘ line m g h r j = output z t j := by
  apply (read (rows g (h+r))).injective
  funext a
  rw [output_at]
  apply bits_ext
  · intro i
    rw [read_at,Function.comp_apply,line_at,src_head,fromHeader,join_left,join_right,
      join_left,read_at]
  · intro i
    rw [read_at,Function.comp_apply,line_at,src_grid,fromGrid,join_right,join_right,read_at]

theorem pos (hg : 1 ≤ g) (hh : 1 ≤ h) (r : ℕ) : 1 ≤ g*(h+r) :=
  Nat.mul_pos hg (by omega)

def circuit (m r : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n) :=
  Port.program (pos hg hh r) (line m g h r j)

theorem length (m r : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n) :
    (circuit m r hg hh j).length = g*(h+r) := Port.length _ _

def held (z : Bits (n*h)) (t : Bits (g*r)) (ψ : Space m) :=
  slot (flat (m+n*h) (g*r)) t (slot (flat m (n*h)) z ψ)

def sent (z : Bits (n*h)) (t : Bits (g*r)) (j : Fin n) (ψ : Space m) :=
  slot (flat (body m n g h r) (g*(h+r))) (output z t j) (held z t ψ)

theorem send (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n) (z : Bits (n*h))
    (t : Bits (g*r)) (ψ : Space m) :
    run (circuit m r hg hh j) (clean _ (g*(h+r)) (held z t ψ)) = sent z t j ψ := by
  have hk (b : Bits m) :
      run (circuit m r hg hh j) (clean _ (g*(h+r)) (held z t (ket b))) = sent z t j (ket b) := by
    rw [sent,held,slot_ket,slot_ket,slot_ket,NandCompiler.clean_ket]
    erw [circuit,Port.action,reads b z t j]
    rfl
  rw [← NandCompiler.expand ψ]
  simp only [sent,held,map_sum,map_smul]
  exact Finset.sum_congr rfl fun b _ => congrArg (fun u => ψ b • u) (hk b)

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Digital Pulse Edge TM Matrix Add
section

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

theorem written (X : Field n w) (s : Bits n) (u : BitVec w) : Holds X (write X s u) u := by
  intro i hi ht
  rw [write,if_pos ⟨hi,ht⟩]

theorem written_same {X : Field n w} {s : Bits n} {u : BitVec w} (hv : Holds X s u) :
    write X s u = s := by
  funext i
  unfold write
  split
  · exact (hv i (by tauto) (by tauto)).symm
  · rfl

theorem written_twice (X : Field n w) (s : Bits n) (u v : BitVec w) :
    write X (write X s u) v = write X s v := by
  funext i
  unfold write
  split <;> rfl

def Before (X : Field n w) (Y : Field n k) := X.start+w ≤ Y.start

theorem wire_before {X : Field n w} {Y : Field n k} (h : Before X Y)
    (hw : 0 < w) (hk : 0 < k) (i j : ℕ) : X.wire hw i ≠ Y.wire hk j := by
  intro e
  have := congrArg Fin.val e
  unfold Before at h
  simp only [Field.wire] at this
  omega

theorem Holds.after {X : Field n w} {Y : Field n k} {s : Bits n} {v : BitVec k}
    (h : Holds Y s v) (hxy : Before X Y) (u : BitVec w) : Holds Y (write X s u) v := by
  intro i hi ht
  unfold Before at hxy
  rw [write,if_neg (by omega),h i hi ht]

theorem Holds.before {X : Field n w} {Y : Field n k} {s : Bits n} {v : BitVec w}
    (h : Holds X s v) (hxy : Before X Y) (u : BitVec k) : Holds X (write Y s u) v := by
  intro i hi ht
  unfold Before at hxy
  rw [write,if_neg (by omega),h i hi ht]

theorem val_wire (X : Field n w) (hw : 0 < w) (hj : j < w) :
    (X.wire hw j).val = X.start+j := by
  change X.start + min _ _ = _
  omega

theorem Holds.read {X : Field n w} {s : Bits n} {u : BitVec w} (h : Holds X s u)
    (hw : 0 < w) (hj : j < w) : s (X.wire hw j) = u.getLsbD j := by
  have hv := val_wire X hw hj
  rw [h _ (by omega) (by omega),hv,Nat.add_sub_cancel_left]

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

theorem xc : Before L.X L.C :=
  Nat.le_trans L.xy (Nat.le_trans (Nat.le_add_right _ _) L.yc)

theorem diff (j : ℕ) : L.c j ≠ L.d j := by
  have := L.pos
  intro h
  have := congrArg Fin.val h
  simp only [c,d,Field.wire] at this
  omega

theorem neqXY (j : ℕ) : L.x j ≠ L.y j := wire_before L.xy _ _ _ _
theorem neqXC (j : ℕ) : L.x j ≠ L.c j := wire_before L.xc _ _ _ _
theorem neqYC (j : ℕ) : L.y j ≠ L.c j := wire_before L.yc _ _ _ _
theorem neqXD (j : ℕ) : L.x j ≠ L.d j := wire_before L.xc _ _ _ _
theorem neqYD (j : ℕ) : L.y j ≠ L.d j := wire_before L.yc _ _ _ _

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
      (s (L.d j) ^^ Bool.atLeastTwo (s (L.x j)) (s (L.y j)) (s (L.c j)))) := by
  rw [carry,run_append,run_append,triple_action,triple_action,triple_action]
  simp only [Function.update_self,Function.update_of_ne (L.neqXD j),
    Function.update_of_ne (L.neqYD j),Function.update_of_ne (L.diff j),Function.update_idem]
  cases s (L.d j) <;> cases s (L.x j) <;> cases s (L.y j) <;> cases s (L.c j) <;> rfl

theorem recover_run (j : ℕ) (s : Bits n) :
    run (L.recover j) (ket s) = ket (Function.update s (L.x j)
      (s (L.x j) ^^ s (L.y j) ^^ s (L.c j))) := by
  rw [recover,run_append,controlledNot_run,controlledNot_run,Function.update_self,
    Function.update_of_ne (L.neqXC j).symm,Function.update_idem]

theorem pass_length (p : Bool) (k : ℕ) :
    (L.pass p k).length = k*(if p then 17 else 15) := by
  induction k with
  | zero => simp [pass]
  | succ k ih =>
    unfold pass at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
    cases p <;> rfl

theorem length : L.device.length = 32*w := by
  rw [device,List.length_append,dagger_cost,pass_length,pass_length]
  simp only [Bool.false_eq_true,if_false,if_true]
  omega

end Add

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Fan TM
section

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
      if i.val < h then m+(i.val+h*j.val) else (m+n*h)+(i.val-h+r*a.val) := by
  obtain ⟨s,rfl⟩ := (finSumFinEquiv : Fin h ⊕ Fin r ≃ Fin (h+r)).surjective i
  cases s with
  | inl i =>
    change (src m h r j a (left h r i)).val = if i.val < h then m+(i.val+h*j.val)
      else (m+n*h)+(i.val-h+r*a.val)
    rw [src_head,if_pos i.isLt]
    rfl
  | inr i =>
    change (src m h r j a (right h r i)).val = if h+i.val < h then m+(h+i.val+h*j.val)
      else (m+n*h)+(h+i.val-h+r*a.val)
    rw [src_grid,if_neg (by omega),Nat.add_sub_cancel_left]
    rfl

theorem pin_at (j : Fin n) (b : Fin (g*(h+r))) :
    (line m g h r j b).val = pin m n h r j.val b.val := by
  obtain ⟨⟨a,i⟩,rfl⟩ := (rows g (h+r)).surjective b
  rw [line_at,src_at,pin,Select.rows_div]
  have hh : (rows g (h+r) ⟨a,i⟩).val % (h+r) = i.val := by
    change (i.val+(h+r)*a.val) % (h+r) = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
  rw [hh]

variable {M N G H R J I : ℕ → ℕ}

theorem pin_fast (hm : Fast M) (hn : Fast N) (hh : Fast H) (hr : Fast R)
    (hj : Fast J) (hb : Fast I) :
    Fast (fun z => pin (M z) (N z) (H z) (R z) (J z) (I z)) := by
  have ha := fdiv hb (fadd hh hr)
  have hi := fmod hb (fadd hh hr)
  exact A2TM.choose (nat_lt.comp (hi.pair hh)) (fadd hm (fadd hi (fmul hh hj)))
    (fadd (fadd hm (fmul hn hh)) (fadd (RawShuffle.difference hi hh) (fmul hr ha)))

theorem uniform (hg : ∀ z, 1 ≤ G z) (hh : ∀ z, 1 ≤ H z)
    (j : ∀ z, Fin (N z)) (hm : Fast M) (hn : Fast N) (hf : Fast G) (ht : Fast H)
    (hr : Fast R) (hj : Fast (fun z => (j z).val)) :
    Generation.Uniform parameters (fun z => body (M z) (N z) (G z) (H z) (R z) +
      G z*(H z+R z)) (fun z => circuit (M z) (R z) (hg z) (hh z) (j z)) := by
  have hs z := pos (hg z) (hh z) (R z)
  have hw := fmul hf (fadd ht hr)
  have hq := fadd (fadd hm (fmul hn ht)) (fmul hf hr)
  refine Port.uniform (r:=fun z => line (M z) (G z) (H z) (R z) (j z)) hs hw hq ?_
  have hb := loc_fast hs hw
  unfold Select.addr
  simp only [pin_at]
  have h := TMPair.unpair.fst
  exact pin_fast (hm.comp h) (hn.comp h) (ht.comp h) (hr.comp h) (hj.comp h) hb

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Digital Pulse Edge TM Matrix Add Run
section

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
    L.state s u v p 0 = write L.X s (if p then u+v else u) := by
  funext i
  unfold state write
  by_cases hx : L.X.start ≤ i.val ∧ i.val < L.X.start+w
  · rw [if_pos hx,if_pos hx]
    cases p <;> simp [hx.1]
  rw [if_neg hx,if_neg hx]
  split
  · have he : i.val = L.C.start := by omega
    rw [hc i (by omega) (by omega),he,Nat.sub_self,BitVec.carry_zero]
    simp
  · rfl

theorem finish : L.state s u v false w = L.state s u v true w := by
  funext i
  unfold state
  split
  · rw [if_neg (by simp),if_neg (by omega)]
  · rfl

theorem x_read (hj : j < w) (p : Bool) :
    L.state s u v p j (L.x j) = if p then (u+v).getLsbD j else u.getLsbD j := by
  have h : (L.x j).val = L.X.start+j := val_wire _ _ hj
  simp [state,h,hj]

theorem y_read (hv : Holds L.Y s v) (hj : j < w) (p : Bool) :
    L.state s u v p j (L.y j) = v.getLsbD j := by
  have h : (L.y j).val = L.Y.start+j := val_wire _ _ hj
  have hx := L.xy
  have hy := L.yc
  unfold Before at hx hy
  rw [state,if_neg (by omega),if_neg (by omega)]
  exact hv.read _ hj

theorem c_val (hj : j < w) : (L.c j).val = L.C.start+j := by
  simp only [c,Field.wire]; omega
theorem d_val (hj : j < w) : (L.d j).val = L.C.start+j+1 := by
  simp only [d,Field.wire]; omega

theorem c_read (hj : j < w) (p : Bool) :
    L.state s u v p j (L.c j) = BitVec.carry j u v false := by
  have h := L.c_val hj
  have hx := L.xc
  unfold Before at hx
  rw [state,if_neg (by omega),if_pos (by omega),h,Nat.add_sub_cancel_left]

theorem d_read (hc : Holds L.C s 0) (hj : j < w) (p : Bool) :
    L.state s u v p j (L.d j) = false := by
  have h := L.d_val hj
  have hx := L.xc
  unfold Before at hx
  rw [state,if_neg (by omega),if_neg (by omega),hc _ (by omega) (by omega)]
  simp

theorem step (hj : j < w) (p : Bool) :
    Function.update (Function.update (L.state s u v p j) (L.x j) (u.getLsbD j))
      (L.d j) (BitVec.carry (j+1) u v false) = L.state s u v p (j+1) := by
  have hx : (L.x j).val = L.X.start+j := val_wire _ _ hj
  have hd := L.d_val hj
  have he := L.xc
  unfold Before at he
  funext i
  by_cases hi : i = L.d j
  · subst i
    rw [Function.update_self,state,if_neg (by omega),if_pos (by omega),
      show (L.d j).val-L.C.start=j+1 by omega]
  rw [Function.update_of_ne hi]
  by_cases hi' : i = L.x j
  · subst i
    rw [Function.update_self,state,if_pos (by omega),if_neg (by omega),hx,Nat.add_sub_cancel_left]
  rw [Function.update_of_ne hi']
  have hdi : i.val ≠ (L.d j).val := fun e => hi (Fin.ext e)
  have hxi : i.val ≠ (L.x j).val := fun e => hi' (Fin.ext e)
  have ha : (L.X.start+j ≤ i.val) = (L.X.start+(j+1) ≤ i.val) := propext (by omega)
  have hb : (i.val ≤ L.C.start+j) = (i.val ≤ L.C.start+(j+1)) := propext (by omega)
  simp only [state,ha,hb]

theorem restored (hv : Holds L.Y s v) (hj : j < w) (p : Bool) :
    run (L.row p j) (ket (L.state s u v p j)) =
      run (L.carry j) (ket (Function.update (L.state s u v p j) (L.x j) (u.getLsbD j))) := by
  cases p
  · have ht := L.x_read s u v hj false
    rw [if_neg (by decide)] at ht
    rw [← ht,Function.update_eq_self]
    rfl
  · rw [row,if_pos rfl,run_append,recover_run,L.x_read s u v hj,L.y_read s u v hv hj,
      L.c_read s u v hj,if_pos rfl,BitVec.getLsbD_add hj]
    cases u.getLsbD j <;> cases v.getLsbD j <;> cases BitVec.carry j u v false <;> rfl

theorem pass_run (hv : Holds L.Y s v) (hc : Holds L.C s 0) (p : Bool) (hj : j ≤ w) :
    run (L.pass p j) (ket (L.state s u v p 0)) = ket (L.state s u v p j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < w := hj
    have h : L.pass p (j+1) = L.pass p j ++ L.row p j := by
      simp [pass,List.range_succ]
    rw [h,run_append,ih (by omega),L.restored s u v hv hj',carry_run,Function.update_self,
      Function.update_of_ne (L.neqXD j).symm,Function.update_of_ne (L.neqXY j).symm,
      Function.update_of_ne (L.neqXC j).symm,L.y_read s u v hv hj',L.c_read s u v hj',
      L.d_read s u v hc hj',Bool.false_xor,← BitVec.carry_succ,L.step s u v hj']

theorem add_run (hx : Holds L.X s u) (hy : Holds L.Y s v) (hc : Holds L.C s 0) :
    run L.device (ket s) = ket (write L.X s (u+v)) := by
  have a := L.pass_run s u v hy hc false (le_refl w)
  have b := L.pass_run s u v hy hc true (le_refl w)
  rw [L.init s u v hc,if_neg (by decide),written_same hx,L.finish] at a
  rw [L.init s u v hc,if_pos rfl] at b
  rw [device,run_append,a,← b,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end Add

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Add TM
section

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
    Addresses (N:=fun k => N (f k)) (W:=fun k => W (f k)) (fun k => L (f k)) :=
  ⟨a.n.comp hf,a.w.comp hf,a.x.comp hf,a.y.comp hf,a.c.comp hf⟩

theorem clip_fast (hw : Fast W) (hj : Fast J) : Fast (fun q => min (J q) (W q-1)) :=
  fast_two (f:=min) min_fast hj (nat_sub.comp (hw.pair (fast_const 1)))

theorem cnot_uniform (hn : Fast N) {i j : ∀ k, Fin (N k)}
    (hi : Fast (fun k => (i k).val)) (hj : Fast (fun k => (j k).val))
    (h : ∀ k, i k ≠ j k) :
    Uniform parameters N (fun k => [controlNot (i k) (j k) (h k)]) :=
  uniform_two (perm cx) (print_perm cx) hn hi hj h

theorem Addresses.row (a : Addresses L) (hj : Fast J) (p : Bool) :
    Uniform parameters N (fun q => (L q).row p (J q)) := by
  have hm := clip_fast a.w hj
  have hx : Fast (fun q => ((L q).x (J q)).val) := nat_add.comp (a.x.pair hm)
  have hy : Fast (fun q => ((L q).y (J q)).val) := nat_add.comp (a.y.pair hm)
  have hc : Fast (fun q => ((L q).c (J q)).val) :=
    nat_add.comp (a.c.pair (clip_fast (succ_fast.comp a.w) hm))
  have hd : Fast (fun q => ((L q).d (J q)).val) :=
    nat_add.comp (a.c.pair (clip_fast (succ_fast.comp a.w) (succ_fast.comp hm)))
  have ha : Uniform parameters N (fun q => (L q).carry (J q)) :=
    uniform_append (uniform_append
      (uniform_triple a.n hx hy hd (fun q => (L q).neqXY (J q))
        (fun q => (L q).neqXD (J q)) (fun q => (L q).neqYD (J q)))
      (uniform_triple a.n hx hc hd (fun q => (L q).neqXC (J q))
        (fun q => (L q).neqXD (J q)) (fun q => (L q).diff (J q))))
      (uniform_triple a.n hy hc hd (fun q => (L q).neqYC (J q))
        (fun q => (L q).neqYD (J q)) (fun q => (L q).diff (J q)))
  cases p
  · simp only [Add.row,Bool.false_eq_true,if_false]
    exact ha
  · simp only [Add.row,if_true]
    exact uniform_append (uniform_append
      (cnot_uniform a.n hy hx (fun q => ((L q).neqXY (J q)).symm))
      (cnot_uniform a.n hc hx (fun q => ((L q).neqXC (J q)).symm))) ha

theorem Addresses.pass (a : Addresses L) (p : Bool) :
    Uniform parameters N (fun q => (L q).pass p (W q)) := by
  refine uniform_range (fun q => (L q).row p) a.n a.w ?_
    ((a.reindex TMPair.unpair.fst).row TMPair.unpair.snd p)
  intro q
  change W q ≤ ((L q).pass p (W q)).length
  rw [Add.pass_length]
  apply Nat.le_mul_of_pos_right
  split <;> decide

theorem Addresses.uniform (a : Addresses L) :
    Uniform parameters N (fun q => (L q).device) :=
  uniform_append (a.pass false) (uniform_dagger (a.pass true))

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Fan Signal
section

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

theorem bytes_eq (r κ : ℕ) : bytes r κ = 4*(r^2*κ) := by
  simp only [bytes,Planes,Block,BitCircuit.width_product,IntegerGates.width_words]
  omega

def planes (d : Fin g → Planes r κ) : Bits (g*bytes r κ) :=
  (read (rows g (bytes r κ))).symm (fun i => code (d i))

theorem planes_at (d : Fin g → Planes r κ) (i : Fin g) :
    read (rows g (bytes r κ)) (planes d) i = code (d i) := by
  rw [planes,Equiv.apply_symm_apply]

theorem signal (z : Bits (n*span τ)) (d : Fin g → Planes r κ) (j : Fin n)
    (c : Header τ) (hc : read (rows n (span τ)) z j = code c) (i : Fin g) :
    read (rows g (span τ+bytes r κ)) (output z (planes d) j) i = code (c,d i) := by
  rw [output_at,hc,planes_at,GridFlagAux.code_pair c (d i)]
  rfl

def dense (z : Axis (2^p) (2^w) → ZMod (2^κ)) (i : Word p) : Planes (2^w) κ :=
  (side (tapeOf z) i false,side (tapeOf z) i true)

theorem dense_at (u : Bits (n*span τ)) (z : Axis (2^p) (2^w) → ZMod (2^κ)) (j : Fin n)
    (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2))
    (hc : read (rows n (span τ)) u j = code (PulseSlot.header dual q v)) (i : Word p) :
    read (rows (2^p) (span τ+bytes (2^w) κ)) (output u (planes (dense z)) j) i =
      code (signals i dual q v z) :=
  signal u (dense z) j _ hc i

def sparse (z : Fin g → Word (4*κ)) (i : Fin g) : Planes 1 κ :=
  (PulseSparsePlace.fields (PulseSparse.unfuse (z i)) false,
    PulseSparsePlace.fields (PulseSparse.unfuse (z i)) true)

theorem sparse_at (u : Bits (n*span τ)) (z : Fin g → Word (4*κ)) (j : Fin n)
    (c : Header τ) (hc : read (rows n (span τ)) u j = code c) (i : Fin g) :
    read (rows g (span τ+bytes 1 κ)) (output u (planes (sparse z)) j) i =
      code (PulseSparsePlace.signal c (z i)) :=
  signal u (sparse z) j _ hc i

theorem occupied (u : Bits (n*span τ)) (z : Fin g → Word (4*κ)) (j : Fin n)
    (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2))
    (hc : read (rows n (span τ)) u j = code (PulseSlot.header dual q v)) (i : Fin g)
    (t : PulseSparseSample.Cells p κ) (a : Word p) (he : z i = PulseSparseSample.digits t a) :
    read (rows g (span τ+bytes 1 κ)) (output u (planes (sparse z)) j) i =
      code (signals (w:=0) a dual q v t) := by
  rw [sparse_at _ _ _ _ hc,he,PulseSparseSample.digits_signal]

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Digital Pulse Edge TM Matrix Fill
section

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
    segment Y s v i 0 = s := by
  funext a
  rw [segment,if_neg (by omega)]

theorem segment_next (Y : Field n w) (s : Bits n) (v : BitVec w) (hw : 0 < w)
    (h : i+j < w) :
    Function.update (segment Y s v i j) (Y.wire hw (i+j)) (v.getLsbD (i+j)) =
      segment Y s v i (j+1) := by
  have ha := val_wire Y hw h
  funext a
  by_cases he : a = Y.wire hw (i+j)
  · subst a
    rw [Function.update_self,segment,if_pos (by omega),ha,Nat.add_sub_cancel_left]
  have hb : a.val ≠ (Y.wire hw (i+j)).val := fun e => he (Fin.ext e)
  rw [Function.update_of_ne he]
  unfold segment
  simp only [show (a.val < Y.start+i+j) = (a.val < Y.start+i+(j+1)) from propext (by omega)]

theorem segment_before {X : Field n k} {Y : Field n w} (h : Before X Y)
    (s : Bits n) (v : BitVec w) (i j : ℕ) (hk : 0 < k) (t : ℕ) :
    segment Y s v i j (X.wire hk t) = s (X.wire hk t) := by
  unfold Before at h
  rw [segment,if_neg (by simp only [Field.wire]; omega)]

theorem segment_blank {Y : Field n w} {s : Bits n} (hy : Holds Y s 0) (v : BitVec w)
    (hw : 0 < w) (h : i+j < w) :
    segment Y s v i j (Y.wire hw (i+j)) = false := by
  have ha := val_wire Y hw h
  rw [segment,if_neg (by omega),hy.read hw h]
  simp

theorem fill_run {Y : Field n w} {s : Bits n} (hy : Holds Y s 0) (v : BitVec w)
    (hw : 0 < w) (hi : i ≤ w) (h₀ : ∀ t < i, v.getLsbD t = false)
    (D : ℕ → Circuit n)
    (hd : ∀ j, i+j < w → run (D j) (ket (segment Y s v i j)) =
      ket (Function.update (segment Y s v i j) (Y.wire hw (i+j)) (v.getLsbD (i+j)))) :
    run ((List.range (w-i)).flatMap D) (ket s) = ket (write Y s v) := by
  have hr (k : ℕ) (hk : k ≤ w-i) :
      run ((List.range k).flatMap D) (ket s) = ket (segment Y s v i k) := by
    induction k with
    | zero => rw [segment_zero]; rfl
    | succ k ih =>
      have he : i+k < w := by omega
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,ih (by omega),
        hd k he,segment_next _ _ _ _ he]
  rw [hr _ le_rfl]
  congr 1
  funext a
  unfold write segment
  by_cases he : Y.start+i ≤ a.val ∧ a.val < Y.start+i+(w-i)
  · rw [if_pos he,if_pos (by omega)]
  rw [if_neg he]
  split
  · rw [hy a (by omega) (by omega),h₀ _ (by omega)]
    simp
  · rfl

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Fan Launch
section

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
    (launch r hg hh j V).length = V.length + g*(h+r) := by
  rw [launch,List.length_append,place_length,place_length,length]

def start (g h r : ℕ) (t : Bits (g*r)) (ψ : Space m) :=
  clean _ (g*(h+r)) (slot (flat m (g*r)) t ψ)

theorem first (x : Space m) (a : ℕ) (V : Circuit m) :
    run (place (flat m a) V) (clean _ a x) = clean _ a (run V x) := by
  apply (split (flat m a)).injective
  apply PiLp.ext
  intro b
  erw [place_run,clean_block,clean_block]
  split <;> simp

theorem launched (hg : 1 ≤ g) (hh : 1 ≤ h) (j : Fin n) (V : Circuit (m+n*h))
    (z : Bits (n*h)) (t : Bits (g*r)) (v : Space (m+n*h)) (y : Space m)
    (hv : run V v = slot (flat m (n*h)) z y) :
    run (launch r hg hh j V) (start g h r t v) = sent z t j y := by
  rw [launch,start,run_append,first,slot_run,hv]
  exact send hg hh j z t y

variable {M N G H R : ℕ → ℕ}
theorem launch_uniform (hg : ∀ z, 1 ≤ G z) (hh : ∀ z, 1 ≤ H z) (j : ∀ z, Fin (N z))
    (hm : Fast M) (hn : Fast N) (hf : Fast G) (ht : Fast H) (hr : Fast R)
    (hj : Fast (fun z => (j z).val))
    {V : ∀ z, Circuit (M z+N z*H z)} (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters (fun z => size (M z) (N z) (G z) (H z) (R z))
      (fun z => launch (R z) (hg z) (hh z) (j z) (V z)) := by
  have hw := fadd (fadd hm (fmul hn ht)) (fmul hf hr)
  have ha := uniform_flat hv (fun z => G z*R z) hw
  have hb := uniform_flat ha (fun z => G z*(H z+R z)) (fadd hw (fmul hf (fadd ht hr)))
  exact TMAdjoint.uniform_append hb (uniform hg hh j hm hn hf ht hr hj)

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Digital Pulse Edge TM Matrix Multiply
section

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
    (h : Before X Y) (g : Before Y Z) : Before X Z :=
  Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) g)

theorem write_comm {X : Field n w} {Y : Field n k} (h : Before X Y)
    (s : Bits n) (u : BitVec w) (v : BitVec k) :
    write X (write Y s v) u = write Y (write X s u) v := by
  funext a
  unfold Before at h
  unfold write
  split_ifs <;> first | rfl | omega

structure Multiply (n w : ℕ) where
  A : Field n w
  B : Field n w
  L : Add n w
  ab : Before A B
  bx : Before B L.X

def term (a b : BitVec w) (i : ℕ) : BitVec w := if b.getLsbD i then a <<< i else 0

theorem term_bit (a b : BitVec w) (h : i+j < w) :
    (term a b i).getLsbD (i+j) = (a.getLsbD j && b.getLsbD i) := by
  unfold term
  cases b.getLsbD i <;> simp [h,show j < w by omega]

theorem term_zero (a b : BitVec w) (hj : j < i) :
    (term a b i).getLsbD j = false := by
  unfold term
  cases b.getLsbD i <;> simp [hj]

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

theorem shifted_length (i : ℕ) : (D.shifted i).length = 5*(w-i) := by
  have h (k : ℕ) : ((List.range k).flatMap (D.row i)).length = 5*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.mul_succ]
      rfl
  exact h _

theorem block_length (i : ℕ) :
    (D.block i).length = 32*w + 10*(w-i) := by
  rw [block,List.length_append,List.length_append,dagger_cost,D.shifted_length,D.L.length]
  omega

theorem chunk_cost (k : ℕ) :
    k ≤ (D.chunk k).length ∧ (D.chunk k).length ≤ k*(42*w) := by
  induction k with
  | zero => simp [chunk]
  | succ k ih =>
    have h : D.chunk (k+1) = D.chunk k ++ D.block k := by
      simp [chunk,List.range_succ]
    rw [h,List.length_append,block_length,Nat.succ_mul k (42*w)]
    have := D.L.pos
    omega

theorem cost : D.device.length ≤ (w+1)*(42*w) := (D.chunk_cost _).2

theorem shifted_run {s : Bits n} {a b : BitVec w} (ha : Holds D.A s a) (hb : Holds D.B s b)
    (hy : Holds D.L.Y s 0) (hi : i ≤ w) :
    run (D.shifted i) (ket s) = ket (write D.L.Y s (term a b i)) := by
  apply fill_run hy _ D.L.pos hi (fun _ hj => term_zero _ _ hj)
  intro j hj
  rw [row,triple_action,segment_blank hy _ _ hj,segment_before ((D.ab.trans D.bx).trans D.L.xy),
    segment_before (D.bx.trans D.L.xy),Bool.false_xor,ha.read _ (by omega),hb.read _ (by omega),
    term_bit _ _ hj]

theorem block_run {s : Bits n} {a b x : BitVec w} (ha : Holds D.A s a) (hb : Holds D.B s b)
    (hx : Holds D.L.X s x) (hy : Holds D.L.Y s 0) (hc : Holds D.L.C s 0) (hi : i ≤ w) :
    run (D.block i) (ket s) = ket (write D.L.X s (x + term a b i)) := by
  let t := term a b i
  have hz := D.shifted_run (ha.before (D.ab.trans D.bx) (x+t)) (hb.before D.bx (x+t))
    (hy.after D.L.xy (x+t)) hi
  rw [block,run_append,run_append,D.shifted_run ha hb hy hi,
    D.L.add_run _ _ _ (hx.before D.L.xy t) (written _ _ _) (hc.after D.L.yc t),
    write_comm D.L.xy,← hz,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem action {s : Bits n} {a b x : BitVec w} (ha : Holds D.A s a) (hb : Holds D.B s b)
    (hx : Holds D.L.X s x) (hy : Holds D.L.Y s 0) (hc : Holds D.L.C s 0) :
    run D.device (ket s) = ket (write D.L.X s (x+a*b)) := by
  have h (k : ℕ) (hk : k ≤ w) :
      run (D.chunk (k+1)) (ket s) = ket (write D.L.X s (x+BitVec.mulRec a b k)) := by
    induction k with
    | zero =>
      have hz : D.chunk 1 = D.block 0 := by simp [chunk]
      rw [hz,D.block_run ha hb hx hy hc (Nat.zero_le w),BitVec.mulRec_zero_eq]
      simp [term]
    | succ k ih =>
      have he : D.chunk (k+1+1) = D.chunk (k+1) ++ D.block (k+1) := by
        simp [chunk,List.range_succ]
      rw [he,run_append,ih (by omega),
        D.block_run (ha.before (D.ab.trans D.bx) _) (hb.before D.bx _) (written _ _ _)
          (hy.after D.L.xy _) (hc.after D.L.xc _) hk,written_twice,BitVec.mulRec_succ_eq,
          BitVec.add_assoc]
      rfl
  rw [BitVec.mul_eq_mulRec]
  exact h _ le_rfl

end Multiply

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Run
section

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
    (circuit s n w).length ≤ room s n w + 16*(n+1) := by
  rw [circuit,List.length_append,place_length,dagger_cost,place_length,shift,
    SmallUniform.pull_length (by decide)]
  have h := (SmallUniform.cmp_length n 1).2
  omega

theorem insert (x : Bits s) :
    run (dagger (shift 1 s)) (ReachPad (Nat.le_add_left s 1) (ket x)) =
      ket (join (zeros 1) x) := by
  have h := shift_run (t:=1) (by decide) (ket x)
  rw [slot_ket,pack_turn] at h
  rw [run_dagger,← h]
  exact (run _).symm_apply_apply _

theorem action (x : Bits s) (z : Bits w) (y : BitVec (n+1))
    (hi : room s n w ≤ total s n w) (ho : 1+room s n w ≤ total s n w) :
    let v := join x (join (BitCircuit.code y) z)
    run (circuit s n w) (ReachPad hi (ket v)) =
      ReachPad ho (ket (join (one (decide (y.toNat = 0))) v)) := by
  intro v
  rw [circuit,run_append,← ReachPad_comp (Nat.le_add_left (room s n w) 1)
    (Nat.le_add_right _ (n+1)), ReachPad_add, Fan.first, insert, NandCompiler.clean_ket]
  rw [NandCompiler.clean_ket]
  exact compare_at _ _ _

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Multiply TM
section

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
    ProductWires (N:=fun k => N (f k)) (W:=fun k => W (f k)) (fun k => D (f k)) :=
  ⟨h.addresses.reindex hf,h.a.comp hf,h.b.comp hf⟩

theorem ProductWires.row (h : ProductWires D) (hi : Fast I) (hj : Fast J) :
    Uniform parameters N (fun q => (D q).row (I q) (J q)) := by
  have hw := h.addresses.w
  have ha : Fast (fun q => ((D q).A.wire (D q).L.pos (J q)).val) :=
    nat_add.comp (h.a.pair (clip_fast hw hj))
  have hb : Fast (fun q => ((D q).B.wire (D q).L.pos (I q)).val) :=
    nat_add.comp (h.b.pair (clip_fast hw hi))
  have hy : Fast (fun q => ((D q).L.Y.wire (D q).L.pos (I q+J q)).val) :=
    nat_add.comp (h.addresses.y.pair (clip_fast hw (nat_add.comp (hi.pair hj))))
  exact uniform_triple h.addresses.n ha hb hy
    (fun q => wire_before (D q).ab _ _ _ _)
    (fun q => wire_before (((D q).ab.trans (D q).bx).trans (D q).L.xy) _ _ _ _)
    (fun q => wire_before ((D q).bx.trans (D q).L.xy) _ _ _ _)

theorem ProductWires.shifted (h : ProductWires D) (hi : Fast I) :
    Uniform parameters N (fun q => (D q).shifted (I q)) := by
  refine uniform_range (fun q => (D q).row (I q)) h.addresses.n
    (nat_sub.comp (h.addresses.w.pair hi)) ?_
    ((h.reindex TMPair.unpair.fst).row (hi.comp TMPair.unpair.fst) TMPair.unpair.snd)
  intro q
  change W q - I q ≤ ((D q).shifted (I q)).length
  rw [Multiply.shifted_length]
  omega

theorem ProductWires.block (h : ProductWires D) (hi : Fast I) :
    Uniform parameters N (fun q => (D q).block (I q)) :=
  uniform_append (uniform_append (h.shifted hi) h.addresses.uniform)
    (uniform_dagger (h.shifted hi))

theorem ProductWires.uniform (h : ProductWires D) :
    Uniform parameters N (fun q => (D q).device) :=
  uniform_range (fun q => (D q).block) h.addresses.n (succ_fast.comp h.addresses.w)
    (fun q => ((D q).chunk_cost _).1)
    ((h.reindex TMPair.unpair.fst).block TMPair.unpair.snd)

theorem ProductWires.signed (h : ProductWires D) :
    Uniform parameters N (fun q => (D q).device) ∧
    Uniform parameters N (fun q => dagger (D q).device) ∧
    ∀ q, let d := D q
      d.device.length ≤ (W q+1)*(42*W q) ∧
      ∀ (s : Bits (N q)) (a b x : ℤ), Holds d.A s (BitVec.ofInt (W q) a) →
        Holds d.B s (BitVec.ofInt (W q) b) → Holds d.L.X s (BitVec.ofInt (W q) x) →
        Holds d.L.Y s 0 → Holds d.L.C s 0 →
        run d.device (ket s) = ket (write d.L.X s (BitVec.ofInt (W q) (x+a*b))) := by
  refine ⟨h.uniform,uniform_dagger h.uniform,?_⟩
  intro q d
  refine ⟨d.cost,?_⟩
  intro s a b x ha hb hx hy hc
  rw [d.action ha hb hx hy hc,BitVec.ofInt_add,BitVec.ofInt_mul]

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Reassoc
section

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

theorem trans (h : Same x y) (g : Same y z) : Same x z :=
  ⟨h.width.trans g.width,h.bits.trans g.bits⟩

theorem append (h : Same x y) (z : Bits k) : Same (join x z) (join y z) := by
  rcases h with ⟨rfl,e⟩
  rw [eq_of_heq e]
  exact ⟨rfl,HEq.rfl⟩

theorem pad (h : Same x y) (hi : m ≤ N) (ho : n ≤ N) :
    ReachPad hi (ket x) = ReachPad ho (ket y) := by
  rcases h with ⟨rfl,e⟩
  rw [eq_of_heq e]

theorem leading (h : m = n) (x : Bits n) : Same (Reach.leading m x) x := by
  subst m
  have he : Reach.leading n x = x := by
    funext i
    rw [Reach.leading,dif_pos i.isLt]
  exact ⟨rfl,heq_of_eq he⟩

theorem assoc (x : Bits m) (y : Bits n) (z : Bits k) :
    Same (join x (join y z)) (join (join x y) z) := by
  rw [PulseSlot.Playback.assoc_bits]
  exact leading (by omega) _

theorem regroup (f : Bits 1) (x : Bits s) (y : Bits w) (z : Bits k) :
    Same (join f (join (join x y) z)) (join (join (join f x) y) z) :=
  (assoc f (join x y) z).trans ((assoc f x y).append z)

end Same

theorem bits_action {m : ℕ} (hm : m = n+1) (x : Bits s) (z : Bits w) (y : BitVec m)
    (hi : s+(m+w) ≤ total s n w) (ho : 1+(s+(m+w)) ≤ total s n w) :
    let v := join x (join (BitCircuit.code y) z)
    run (circuit s n w) (ReachPad hi (ket v)) =
      ReachPad ho (ket (join (one (decide (y.toNat = 0))) v)) := by
  subst m
  exact action x z y hi ho

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Original Alphabet Empty TM
section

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
    Fast (fun q => room (S q) (B q) (W q)) :=
  fadd hs (fadd (fadd hn (fast_const 1)) hw)

theorem total_fast (hs : Fast S) (hn : Fast B) (hw : Fast W) :
    Fast (fun q => total (S q) (B q) (W q)) :=
  fadd (fadd (fast_const 1) (room_fast hs hn hw)) (fadd hn (fast_const 1))

theorem compare_fast (hs : Fast S) (hn : Fast B) (hw : Fast W) :
    Fast (fun p : ℕ × ℕ => compareAddr (S p.1) (B p.1) (W p.1) p.2) := by
  have hi := fast_id (α:=ℕ × ℕ)
  have h := fadd (hn.comp hi.fst) (fast_const 1)
  have hp := fadd (fast_const 1) (fadd (hs.comp hi.fst) hi.snd)
  have hq := fadd (fast_const 1) ((room_fast hs hn hw).comp hi.fst)
  have ht := nat_sub.comp (hi.snd.pair (fadd h (fast_const 1)))
  exact A2TM.choose (nat_lt.comp (hi.snd.pair h)) hp
    (A2TM.choose (nat_eq.comp (hi.snd.pair h)) (fast_const 0) (fadd hq ht))

theorem uniform (hs : Fast S) (hn : Fast B) (hw : Fast W) :
    Generation.Uniform parameters _ (fun q => circuit (S q) (B q) (W q)) := by
  have hh := total_fast hs hn hw
  have hu := SmallUniform.uniform_shift (fast_const 1) (room_fast hs hn hw) (fun _ => by decide)
  have hv := SmallEraseTM.uniform_flat (TMAdjoint.uniform_dagger hu) (fun q => B q+1) hh
  have hc := SmallUniform.uniform_cmp hn (fast_const 1)
  have hd := Rewire.uniform (M:=fun q => total (S q) (B q) (W q)) hc
    (fun q => layout (S q) (B q) (W q)) id
    (SmallUniform.binary_k _) _ hh (fun _ => rfl)
    (fun q => compareAddr (S q) (B q) (W q)) (compare_fast hs hn hw) (fun _ _ => rfl)
  exact TMAdjoint.uniform_append hv hd

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Mask
section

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
    s (X.wire hk j) = (v.signExtend w).getLsbD j := by
  rw [BitVec.getLsbD_signExtend,decide_eq_true hj,Bool.true_and]
  split
  · exact hx.read _ (by omega)
  · have hm : X.wire hk j = X.wire hk (k-1) := by
      apply Fin.ext
      simp only [Field.wire]
      omega
    rw [hm,hx.read _ (by omega),BitVec.msb_eq_getLsbD_last]

def Apart (X : Field n k) (Y : Field n w) := Before X Y ∨ Before Y X

theorem Apart.ne {X : Field n k} {Y : Field n w} (h : Apart X Y)
    (hx : 0 < k) (hy : 0 < w) (i j : ℕ) : X.wire hx i ≠ Y.wire hy j := by
  rcases h with h|h
  · exact wire_before h _ _ _ _
  · exact (wire_before h _ _ _ _).symm

theorem Holds.other {X : Field n k} {Y : Field n w} {s : Bits n} {u : BitVec k}
    (h : Holds X s u) (ha : Apart X Y) (v : BitVec w) : Holds X (write Y s v) u := by
  rcases ha with ha|ha
  · exact h.before ha v
  · exact h.after ha v

theorem segment_other {X : Field n k} {Y : Field n w} (h : Apart X Y)
    (s : Bits n) (v : BitVec w) (hj : j < w) (hk : 0 < k) (t : ℕ) :
    segment Y s v 0 j (X.wire hk t) = s (X.wire hk t) := by
  rcases h with h|h
  · exact segment_before h _ _ _ _ _ _
  · unfold Before at h
    rw [segment,if_neg (by simp only [Field.wire]; omega)]

structure Copy (n k w : ℕ) where
  X : Field n k
  Y : Field n w
  source : 0 < k
  target : 0 < w
  disjoint : Apart X Y

def Copy.row (D : Copy n k w) (i : ℕ) :=
  [controlNot (D.X.wire D.source i) (D.Y.wire D.target i) (D.disjoint.ne _ _ _ _)]

def Copy.device (D : Copy n k w) := (List.range w).flatMap D.row

theorem Copy.length (D : Copy n k w) : D.device.length = w := by
  have h (m : ℕ) : ((List.range m).flatMap D.row).length = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih]
      rfl
  exact h _

theorem Copy.action (D : Copy n k w) {s : Bits n} {v : BitVec k}
    (hx : Holds D.X s v) (hy : Holds D.Y s 0) :
    run D.device (ket s) = ket (write D.Y s (v.signExtend w)) := by
  have ht := fill_run hy (v.signExtend w) D.target (Nat.zero_le w)
    (fun t ht => by omega) D.row
  rw [Nat.sub_zero] at ht
  apply ht
  intro j hj
  have hh : j < w := by omega
  have hi := segment_blank hy (v.signExtend w) D.target hj
  rw [Nat.zero_add] at hi ⊢
  rw [row,controlledNot_run,hi,Bool.false_xor,segment_other D.disjoint _ _ hh,hx.clipped _ hh]

def odd (w : ℕ) (x : BitVec k) (b : Bool) : BitVec w :=
  if b then (x.signExtend w).shiftConcat true else 0

theorem odd_value (x : BitVec k) (b : Bool) (w : ℕ) :
    odd w x b = BitVec.ofInt w (if b then 2*x.toInt+1 else 0) := by
  cases b
  · simp [odd]
  simp only [odd,if_true,two_mul,BitVec.ofInt_add]
  change (x.signExtend w).shiftConcat true =
    x.signExtend w + x.signExtend w + BitVec.ofInt w 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq,Nat.mul_two,BitVec.toNat_add,Nat.add_mod_mod,Nat.mod_add_mod]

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

theorem length : w ≤ D.device.length ∧ D.device.length ≤ 5*w := by
  have h (m : ℕ) : m ≤ ((List.range m).flatMap D.row).length ∧
      ((List.range m).flatMap D.row).length ≤ 5*m := by
    induction m with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ m ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,row]
      split
      · rw [show (D.low m).length = 1 from rfl]; omega
      · rw [show (D.high m).length = 5 from rfl]; omega
  exact h _

theorem action {s : Bits n} {v : BitVec k} (hx : Holds D.X s v) (hy : Holds D.Y s 0) :
    run D.device (ket s) = ket (write D.Y s (odd w v (s D.flag))) := by
  let u := odd w v (s D.flag)
  have ht := fill_run hy u D.target (Nat.zero_le w) (fun t ht => by omega) D.row
  rw [Nat.sub_zero] at ht
  apply ht
  intro j hj
  have hh : j < w := by omega
  have hi := segment_blank hy u D.target hj
  have hf : segment D.Y s u 0 j D.flag = s D.flag := segment_before D.fy _ _ _ _ _ _
  rw [Nat.zero_add] at hi ⊢
  by_cases he : j = 0
  · subst j
    rw [row,if_pos (by decide),low,controlledNot_run,hi,hf,Bool.false_xor]
    unfold u odd
    cases s D.flag <;> simp [hh]
  rw [row,if_neg (by simp [he]),high,triple_action,hi,hf,Bool.false_xor,
    segment_other D.disjoint _ _ hh,hx.clipped D.source (show j-1 < w by omega)]
  unfold u odd
  cases s D.flag <;> simp [BitVec.getElem_shiftConcat,hh,he,show j-1 < w by omega]

end Mask

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Port
section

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
    width (Port d u r b κ τ) = front r κ τ + (Nat.clog 2 d + back b u) := rfl

theorem width_out (d u r b κ τ : ℕ) :
    width (Raw d u r b κ τ) = 1 + width (Port d u r b κ τ) := by
  rw [PulseGrid.raw_row_width,PulseGrid.port_width]
  omega

theorem fits_out (d u r b κ τ : ℕ) : width (Raw d u r b κ τ) ≤ space d u r b κ τ := by
  rw [width_out,width_in]
  unfold space total room nbits
  omega

theorem fits_in (d u r b κ τ : ℕ) : width (Port d u r b κ τ) ≤ space d u r b κ τ := by
  have h := fits_out d u r b κ τ
  rw [width_out] at h
  exact (Nat.le_add_left _ 1).trans h

theorem price (d u r b κ τ : ℕ) :
    (program d u r b κ τ).length ≤ overhead d u r b κ τ := by
  apply (length _ _ _).trans
  unfold overhead
  rw [width_out,width_in]
  unfold room nbits
  omega

theorem supplied (hd : 1 < d) (x : Port d u r b κ τ) :
    run (program d u r b κ τ) (ReachPad (fits_in d u r b κ τ) (ket (code x))) =
      ReachPad (fits_out d u r b κ τ) (ket (code (supply x))) := by
  rcases x with ⟨⟨h,a⟩,y,z⟩
  have hm : Nat.clog 2 d = nbits d + 1 :=
    (Nat.sub_add_cancel (Nat.clog_pos (by decide) hd)).symm
  have ho := fits_out d u r b κ τ
  rw [width_out] at ho
  have e := bits_action (n:=nbits d) hm (code (h,a)) (code z) (toBits y)
    (fits_in d u r b κ τ) ho
  simp only [toBits_val] at e
  refine Eq.trans ?_ (Eq.trans e ?_)
  · rw [GridFlagAux.code_pair (h,a),GridFlagAux.code_pair y]
    rfl
  · simp only [supply,GridFlagAux.code_pair]
    exact (Same.regroup (one (decide (y.val = 0))) (code h) (code a)
      (join (code (toBits y)) (code z))).pad ho (fits_out d u r b κ τ)

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Mask TM
section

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
    Fast (fun q => ((X q).wire (hp q) (I q)).val) :=
  nat_add.comp (hx.pair (clip_fast hk hi))

theorem Copy.uniform (hn : Fast N) (hk : Fast K) (hw : Fast W)
    (hx : Fast (fun q => (D q).X.start)) (hy : Fast (fun q => (D q).Y.start)) :
    Uniform parameters N (fun q => (D q).device) := by
  refine uniform_range (fun q => (D q).row) hn hw (fun q => (D q).length.ge) ?_
  exact cnot_uniform (hn.comp TMPair.unpair.fst)
    (wire_fast (hx.comp TMPair.unpair.fst) (hk.comp TMPair.unpair.fst) TMPair.unpair.snd
      (fun q => (D q.unpair.1).source))
    (wire_fast (hy.comp TMPair.unpair.fst) (hw.comp TMPair.unpair.fst) TMPair.unpair.snd
      (fun q => (D q.unpair.1).target))
    (fun q => (D q.unpair.1).disjoint.ne _ _ _ _)

theorem Mask.uniform_row (hn : Fast N) (hk : Fast K) (hw : Fast W)
    (hx : Fast (fun q => (M q).X.start)) (hy : Fast (fun q => (M q).Y.start))
    (hf : Fast (fun q => (M q).F.start)) (hi : Fast I) :
    Uniform parameters N (fun q => (M q).row (I q)) := by
  have ha : Fast (fun q => (M q).flag.val) :=
    wire_fast hf (fast_const 1) (fast_const 0) (fun _ => by decide)
  have ha' := wire_fast hx hk (nat_sub.comp (hi.pair (fast_const 1))) (fun q => (M q).source)
  have hb := wire_fast hy hw hi (fun q => (M q).target)
  have hl : Uniform parameters N (fun q => (M q).low (I q)) :=
    cnot_uniform hn ha hb (fun q => wire_before (M q).fy _ _ _ _)
  have hh : Uniform parameters N (fun q => (M q).high (I q)) :=
    uniform_triple hn ha' ha hb (fun q => wire_before (M q).xf _ _ _ _)
      (fun q => (M q).disjoint.ne _ _ _ _) (fun q => wire_before (M q).fy _ _ _ _)
  exact uniform_branch hl hh (EffectiveLibraryBinary.nat_eq.comp (hi.pair (fast_const 0)))
    5 (fun _ => by exact (show 1 ≤ 5 by decide)) (fun _ => le_rfl)

theorem Mask.uniform (hn : Fast N) (hk : Fast K) (hw : Fast W)
    (hx : Fast (fun q => (M q).X.start)) (hy : Fast (fun q => (M q).Y.start))
    (hf : Fast (fun q => (M q).F.start)) :
    Uniform parameters N (fun q => (M q).device) :=
  uniform_range (fun q => (M q).row) hn hw (fun q => (M q).length.1)
    (Mask.uniform_row (M:=fun q => M q.unpair.1) (hn.comp TMPair.unpair.fst)
      (hk.comp TMPair.unpair.fst) (hw.comp TMPair.unpair.fst) (hx.comp TMPair.unpair.fst)
      (hy.comp TMPair.unpair.fst) (hf.comp TMPair.unpair.fst) TMPair.unpair.snd)

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Field
section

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

theorem addr (i : Fin k) : (X.layout (.inl i)).val = X.start+i.val := rfl

theorem skirt (j : Fin (X.start+(n-(X.start+k)))) :
    (X.layout (.inr j)).val < X.start ∨ X.start+k ≤ (X.layout (.inr j)).val := by
  by_contra! h
  let i : Fin k := ⟨(X.layout (.inr j)).val - X.start,by omega⟩
  have e : X.layout (.inr j) = X.layout (.inl i) := by
    apply Fin.ext
    rw [X.addr]
    dsimp only [i]
    omega
  cases X.layout.injective e

theorem packed (s : Bits n) (u : BitVec k) :
    pack X.layout (fun j => s (X.layout (.inr j))) (code u) = write X s u := by
  funext i
  obtain ⟨j,rfl⟩ := X.layout.surjective i
  cases j with
  | inl j =>
    rw [pack_left,write,X.addr,if_pos (by omega),Nat.add_sub_cancel_left]
    rfl
  | inr j =>
    have := X.skirt j
    rw [pack_right,write,if_neg (by omega)]

theorem action {P : Circuit k} {u v : BitVec k} (h : run P (ket (code u)) = ket (code v))
    {s : Bits n} (hs : Holds X s u) :
    run (X.atField P) (ket s) = ket (write X s v) := by
  have he := packed_action X.layout (fun j => s (X.layout (.inr j))) (code u) (code v) h
  rw [X.packed,X.packed,written_same hs] at he
  exact he

theorem init {P : Circuit k} {v : BitVec k} (h : run P (ket (zeros k)) = ket (code v))
    {s : Bits n} (hs : Holds X s 0) : run (X.atField P) (ket s) = ket (write X s v) := by
  have h₀ : code (0 : BitVec k) = zeros k := by
    funext i
    change (0 : BitVec k).getLsbD i.val = false
    simp
  rw [← h₀] at h
  exact X.action h hs

theorem length (P : Circuit k) : (X.atField P).length = P.length := place_length _ _

variable {N K : ℕ → ℕ} {U : ∀ q, Field (N q) (K q)} {P : ∀ q, Circuit (K q)}

theorem uniform (hn : Fast N) (hu : Fast (fun q => (U q).start))
    (hp : Uniform parameters K P) :
    Uniform parameters N (fun q => (U q).atField (P q)) := by
  have hk := binary_k P
  exact uniform_place (a:=fun q => (U q).start+(N q-((U q).start+K q))) (u:=N)
    hp (fun q => (U q).layout) (fun q => (U q).start) (fun a j => a+j) nat_add
    (fun q => (U q).addr) ((TMPlaceCore.fast_unsigned.comp hn).apply (u:=Prod.fst) hk)
    (hu.apply (u:=Prod.fst) hk)

end Field

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Zero
section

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
    join x (join (BitCircuit.code (BitVec.ofNat 1 0)) (zeros 0)) = join x (zeros 1) := by
  have e : join (BitCircuit.code (BitVec.ofNat 1 0)) (zeros 0) = zeros 1 := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α:=Fin 1) i 0
    exact join_left _ (zeros 0) 0
  rw [e]

theorem zero_action (x : Bits s) (hi : s ≤ total s 0 0) (ho : 1+s ≤ total s 0 0) :
    run (circuit s 0 0) (ReachPad hi (ket x)) =
      ReachPad ho (ket (join (one true) x)) := by
  have h : s+1 ≤ total s 0 0 := by unfold total room; omega
  have g : 1+(s+1) ≤ total s 0 0 := by unfold total room; omega
  have e := action (n:=0) x (zeros 0) (BitVec.ofNat 1 0) h g
  dsimp only at e
  rw [trailing] at e
  rw [← ReachPad_comp (Nat.le_add_right s 1) h, ReachPad_add, NandCompiler.clean_ket, e]
  have hp : 1+s+1 ≤ total s 0 0 := by omega
  refine Eq.trans ((Same.assoc (one true) x (zeros 1)).pad g hp) ?_
  have eq := ReachPad_comp (Nat.le_add_right (1+s) 1) hp (ket (join (one true) x))
  rw [ReachPad_add (n:=1+s) 1,NandCompiler.clean_ket] at eq
  exact eq

theorem supply_zero (hd : Nat.clog 2 d = 0) (x : Port d u r b κ τ)
    (hi : width (Port d u r b κ τ) ≤ total (width (Port d u r b κ τ)) 0 0)
    (ho : width (Raw d u r b κ τ) ≤ total (width (Port d u r b κ τ)) 0 0) :
    run (circuit (width (Port d u r b κ τ)) 0 0) (ReachPad hi (ket (code x))) =
      ReachPad ho (ket (code (supply x))) := by
  rcases x with ⟨⟨h,a⟩,y,z⟩
  have hy : y.val = 0 := by
    have he := Nat.le_pow_clog (by decide : 1 < 2) d
    rw [hd,pow_zero] at he
    omega
  have hm := ho
  rw [width_out] at hm
  rw [zero_action _ hi hm]
  simp only [supply,hy,decide_true,GridFlagAux.code_pair]
  exact (Same.regroup (one true) (code h) (code a) (join (code (toBits y)) (code z))).pad hm ho

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Contribution
section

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
    run (dagger D.device) (ket s) = ket (write D.L.X s (x-(a*b))) := by
  let t := x - a*b
  have h := D.action (ha.before (D.ab.trans D.bx) t) (hb.before D.bx t) (written _ _ t)
    (hy.after D.L.xy t) (hc.after D.L.xc t)
  have he : t+a*b = x := by simp [t]
  rw [he,written_twice,written_same hx] at h
  rw [run_dagger,← h,LinearIsometryEquiv.symm_apply_apply]

def Multiply.signed (D : Multiply n w) (minus : Bool) :=
  if minus then dagger D.device else D.device

theorem Multiply.signed_run (D : Multiply n w) (minus : Bool) {s : Bits n} {a b x : ℤ}
    (ha : Holds D.A s (BitVec.ofInt w a)) (hb : Holds D.B s (BitVec.ofInt w b))
    (hx : Holds D.L.X s (BitVec.ofInt w x)) (hy : Holds D.L.Y s 0) (hc : Holds D.L.C s 0) :
    run (D.signed minus) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (x + a*(if minus then -b else b)))) := by
  cases minus
  · rw [signed,if_neg (by decide),if_neg (by decide),D.action ha hb hx hy hc,
      BitVec.ofInt_add,BitVec.ofInt_mul]
  rw [signed,if_pos rfl,if_pos rfl,D.undo ha hb hx hy hc,mul_neg,BitVec.sub_eq_add_neg,
    BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.ofInt_mul]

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
    (D.device minus).length ≤ 10*w + (w+1)*(42*w) := by
  have h := D.mask.length.2
  have hm := D.toMultiply.cost
  rw [device,List.length_append,List.length_append,dagger_cost,Multiply.signed]
  split
  · rw [dagger_cost]; omega
  · omega

def value (x : BitVec k) (enabled minus : Bool) : ℤ :=
  if enabled then (if minus then -(2*x.toInt+1) else 2*x.toInt+1) else 0

theorem action (minus : Bool) {s : Bits n} {a x : ℤ} {v : BitVec k}
    (hv : Holds D.Axis s v) (ha : Holds D.A s (BitVec.ofInt w a)) (hb : Holds D.B s 0)
    (hx : Holds D.L.X s (BitVec.ofInt w x)) (hy : Holds D.L.Y s 0) (hc : Holds D.L.C s 0) :
    run (D.device minus) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (x + a*value v (s D.mask.flag) minus))) := by
  let b := if s D.mask.flag then 2*v.toInt+1 else 0
  let t := BitVec.ofInt w (x + a*(if minus then -b else b))
  have he : value v (s D.mask.flag) minus = if minus then -b else b := by
    unfold value b
    cases s D.mask.flag <;> cases minus <;> simp
  have h₁ : run D.mask.device (ket s) = ket (write D.B s (BitVec.ofInt w b)) := by
    rw [D.mask.action hv hb,odd_value]
    rfl
  have h₂ : run D.mask.device (ket (write D.L.X s t)) =
      ket (write D.B (write D.L.X s t) (BitVec.ofInt w b)) := by
    have hf : write D.L.X s t D.mask.flag = s D.mask.flag := by
      have h := ((D.fa.trans D.ab).trans D.bx)
      unfold Before at h
      rw [write,if_neg (by simp only [Mask.flag,mask,Field.wire]; omega)]
    rw [D.mask.action (hv.before ((D.xf.trans (D.fa.trans D.ab)).trans D.bx) t)
      (hb.before D.bx t),hf,odd_value]
    rfl
  rw [device,run_append,run_append,h₁,D.toMultiply.signed_run minus
    (ha.before D.ab _) (written _ _ _) (hx.after D.bx _) (hy.after (D.bx.trans D.L.xy) _)
    (hc.after (D.bx.trans D.L.xc) _),← write_comm D.bx,← h₂,run_dagger,
    LinearIsometryEquiv.symm_apply_apply,he]

variable {N K W : ℕ → ℕ} {P : ∀ q, Contribution (N q) (K q) (W q)}

theorem uniform (minus : Bool) (ha : ProductWires (fun q => (P q).toMultiply))
    (hk : Fast K) (hx : Fast (fun q => (P q).Axis.start)) (hf : Fast (fun q => (P q).F.start)) :
    Uniform parameters N (fun q => (P q).device minus) := by
  have hm := Mask.uniform (M:=fun q => (P q).mask) ha.addresses.n hk ha.addresses.w hx ha.b hf
  have hs : Uniform parameters N (fun q => (P q).toMultiply.signed minus) := by
    cases minus
    · exact ha.uniform
    · exact TMAdjoint.uniform_dagger ha.uniform
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hm hs) (TMAdjoint.uniform_dagger hm)

end Contribution

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty All
section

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
    size d u r b κ τ = space d u r b κ τ := by
  unfold size space before after
  split
  · rename_i h
    rw [width_in,h]
    unfold total room
    omega
  · rfl

theorem input (d u r b κ τ : ℕ) :
    width (Port d u r b κ τ) ≤ size d u r b κ τ := by
  rw [size_eq]
  exact fits_in _ _ _ _ _ _

theorem output (d u r b κ τ : ℕ) :
    width (Raw d u r b κ τ) ≤ size d u r b κ τ := by
  rw [size_eq]
  exact fits_out _ _ _ _ _ _

theorem cost (d u r b κ τ : ℕ) :
    (gates d u r b κ τ).length ≤ overhead d u r b κ τ := by
  apply (length _ _ _).trans
  unfold overhead before after room nbits
  rw [width_out,width_in]
  split <;> omega

theorem circuit_supply (x : Port d u r b κ τ) (hs : s = before d u r b κ τ)
    (hn : n = nbits d) (hw : w = after d u b)
    (hi : width (Port d u r b κ τ) ≤ total s n w)
    (ho : width (Raw d u r b κ τ) ≤ total s n w) :
    run (circuit s n w) (ReachPad hi (ket (code x))) =
      ReachPad ho (ket (code (supply x))) := by
  by_cases h : Nat.clog 2 d = 0
  · simp only [before,after,nbits,h,if_true,Nat.zero_sub] at hs hn hw
    subst s n w
    exact supply_zero h x hi ho
  simp only [before,after,if_neg h] at hs hw
  subst s n w
  have hd : 1 < d := by
    by_contra! h'
    apply h
    interval_cases d <;> decide
  exact supplied hd x

theorem forward (x : Port d u r b κ τ) :
    run (gates d u r b κ τ) (ReachPad (input d u r b κ τ) (ket (code x))) =
      ReachPad (output d u r b κ τ) (ket (code (supply x))) :=
  circuit_supply x rfl rfl rfl _ _

theorem backward (x : Port d u r b κ τ) :
    run (dagger (gates d u r b κ τ)) (ReachPad (output d u r b κ τ) (ket (code (supply x)))) =
      ReachPad (input d u r b κ τ) (ket (code x)) := by
  rw [← forward,run_dagger]
  exact (run _).symm_apply_apply _

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Equals
section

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
    run (l.map bitNot) (ket y) = ket (fun i => if i ∈ l then !y i else y i) := by
  induction l generalizing y with
  | nil => simp [run]
  | cons a l ih =>
    obtain ⟨ha,h⟩ := List.nodup_cons.mp hl
    rw [show (a::l).map bitNot = [bitNot a] ++ l.map bitNot from rfl,run_append,not_run,ih h]
    apply congrArg ket
    funext i
    by_cases hi : i = a
    · subst i
      simp [ha,flip_same]
    · simp [hi,flip_other]

theorem xor_action (x y : Bits n) :
    run (xorBits x) (ket y) = ket (fun i => y i ^^ x i) := by
  have h : (onBits x).Nodup := (List.nodup_finRange _).filter _
  rw [xorBits,xor_action_aux _ h]
  apply congrArg ket
  funext i
  cases he : x i <;> simp [onBits,he]

theorem xor_uniform (x : Bits n) :
    Uniform parameters (fun _ => n) (fun _ => xorBits x) := by
  unfold xorBits
  generalize onBits x = l
  induction l with
  | nil => exact uniform_blank (fast_const n)
  | cons i l ih =>
    exact TMAdjoint.uniform_append
      (uniform_not (i:=fun _ => i) (fast_const n) (fast_const i.val)) ih

def equals (x : Bits 5) := xorBits (join x (zeros 6)) ++ blankTest 4

theorem equals_sets (x : Bits 5) :
    Sets (a:=5) (fun y => decide (y = x)) (equals x) := by
  intro y
  let z : Bits 5 := fun i => y i ^^ x i
  have he : (fun i => join y (zeros 6) i ^^ join x (zeros 6) i) = join z (zeros 6) := by
    apply bits_ext
    · intro i
      rw [join_left,join_left,join_left]
    · intro i
      rw [join_right,join_right,join_right]
      rfl
  obtain ⟨v,hv,ht⟩ := blank_flag 4 z
  refine ⟨v,?_,?_⟩
  · rw [equals,run_append,xor_action,he,hv]
  rw [ht]
  apply Bool.eq_iff_iff.mpr
  rw [SmallBatch.word_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨_,h⟩
    funext i
    have hi : false = (y i ^^ x i) := congrFun h i
    cases hy : y i <;> cases hx : x i <;> simp [hy,hx] at hi ⊢
  · intro e
    subst y
    exact ⟨(),by funext i; simp [z,zeros]⟩

theorem equals_length (x : Bits 5) : (equals x).length ≤ 47 := by
  have h : (onBits (join x (zeros 6))).length ≤ 11 :=
    (List.length_filter_le _ _).trans_eq (List.length_finRange)
  rw [equals,List.length_append,xorBits,List.length_map,test_length]
  omega

theorem equals_uniform (x : Bits 5) :
    Uniform parameters (fun _ => 5+(1+5)) (fun _ => equals x) :=
  TMAdjoint.uniform_append (xor_uniform _) (uniform_reindex uniform_blankTest (fast_const 4))

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Slice
section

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
      ReachPad (output d u r b κ τ) (x.source b hu hp) := by
  simp only [Slice.start, Slice.source, map_sum, map_smul, forward, Slice.supplied x hx]

theorem undo_all (x : Slice K d r κ τ) (hx : x.actual)
    (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    run (dagger (gates d u r b κ τ)) (ReachPad (output d u r b κ τ) (x.source b hu hp)) =
      ReachPad (input d u r b κ τ) (x.start b hu hp) := by
  rw [← setup_all x hx,run_dagger]
  exact (run _).symm_apply_apply _

theorem extra (d u r b κ τ : ℕ) :
    size d u r b κ τ = width (Port d u r b κ τ) +
      (1+(nbits d+1)+(nbits d+1-Nat.clog 2 d)) := by
  rw [size_eq,width_in]
  unfold space total room nbits
  omega

theorem cost_both (d u r b κ τ : ℕ) :
    (gates d u r b κ τ).length + (dagger (gates d u r b κ τ)).length ≤
      2 * overhead d u r b κ τ := by
  rw [dagger_cost,two_mul]
  exact Nat.add_le_add (cost _ _ _ _ _ _) (cost _ _ _ _ _ _)

theorem setup_linear {ι : Type} [Fintype ι] (x : ι → Slice K d r κ τ)
    (hx : ∀ i, (x i).actual) (μ : ι → ℂ) (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    let y := ∑ i, μ i • (x i).start b hu hp
    let z := ∑ i, μ i • (x i).source b hu hp
    run (gates d u r b κ τ) (ReachPad (input d u r b κ τ) y) =
      ReachPad (output d u r b κ τ) z ∧
    run (dagger (gates d u r b κ τ)) (ReachPad (output d u r b κ τ) z) =
      ReachPad (input d u r b κ τ) y := by
  intro y z
  constructor
  · simp only [y,z,map_sum,map_smul,setup_all _ (hx _)]
  · simp only [y,z,map_sum,map_smul,undo_all _ (hx _)]

end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Select
section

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
    (Y : Field n w) (hy : 5 ≤ Y.start) (u : BitVec w) : Header (write Y s u) x := by
  intro j i hi
  rw [write,if_neg (by omega),hs j i hi]

namespace Select

variable (S : Select n)

def Bank := (⟨S.F.start,by have := S.fits; omega⟩ : Field n 9)
abbrev bit := S.F.wire (by decide) 0

theorem zone : S.F.start ≤ S.bit.val ∧ S.bit.val < S.F.start+3 := by
  simp [bit,Field.wire]

def device (x : Bits 5) := probe S.start S.fits S.bit S.zone (equals x)

theorem length (x : Bits 5) : (S.device x).length ≤ 95 := by
  rw [device,probe_length]
  have := equals_length x
  omega

theorem action {s : Bits n} {y : Bits 5} (hy : Header s y) (hz : Holds S.Bank s 0)
    (x : Bits 5) :
    run (S.device x) (ket s) = ket (Function.update s S.bit (decide (y = x))) := by
  have h₀ : s S.bit = false := by
    have := S.zone
    rw [hz _ (by dsimp only [Bank]; omega) (by dsimp only [Bank]; omega)]
    simp
  have ha := copyBack_test (equals_sets x) (probeLayout S.start S.fits)
    S.bit (probe_fresh S.start S.fits S.zone) s y
    (fun j => hy j _ (by rw [probe_input]; omega))
    (fun j => by
      rw [hz _ (by rw [probe_work]; dsimp only [Bank]; omega)
        (by rw [probe_work]; dsimp only [Bank]; omega)]
      simp)
  rw [h₀,Bool.false_xor] at ha
  exact ha

variable {N : ℕ → ℕ} {T : ∀ q, Select (N q)}

theorem uniform (x : Bits 5) (hn : Fast N) (hf : Fast (fun q => (T q).F.start)) :
    Uniform parameters N (fun q => (T q).device x) :=
  uniform_probe (n':=fun _ => 5) (a':=fun _ => 5) (equals_uniform x)
    (fast_const 0) (fast_const 5) hf hn (fun q => (T q).start) (fun q => (T q).fits)
    (fun q => (T q).bit) (fun q => (T q).zone)
    (by simp only [bit,Field.wire,Nat.min_eq_left (Nat.zero_le _),Nat.add_zero]; exact hf)

end Select

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Printer
section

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
    Generation.Uniform parameters _ (fun x => gates (D x) (U x) (R x) (B x) (P x) (T x)) := by
  have h := nat_eq.comp (hn.pair (fast_const 0))
  have hu := A2TM.choose h (fadd hs (fadd hn hw)) hs
  have hv := nat_sub.comp (hn.pair (fast_const 1))
  have ht := A2TM.choose h (fast_const 0) hw
  exact uniform (S:=fun x => before (D x) (U x) (R x) (B x) (P x) (T x))
    (B:=fun x => nbits (D x)) (W:=fun x => after (D x) (U x) (B x)) hu hv ht

theorem output_size_fast
    (hs : Fast (fun x => front (R x) (P x) (T x)))
    (hn : Fast (fun x => Nat.clog 2 (D x)))
    (hw : Fast (fun x => back (B x) (U x))) :
    Fast (fun x => size (D x) (U x) (R x) (B x) (P x) (T x)) := by
  simp only [size_eq]
  exact total_fast hs (nat_sub.comp (hn.pair (fast_const 1))) hw

namespace Request
open SignalCopy.Port (k m r b κ τ signals Payload signal_fast)
open PulseRoute (widthN)
open Hot.Actual (fast_clog)

def d (x : ℕ) := 2 ^ widthN (k x + m x)
def u (x : ℕ) := 2 ^ (Nat.clog 2 (r x)+1)
def wires (x : ℕ) := size (d x) (u x) (r x) (b x) (κ x) (τ x)
def program (x : ℕ) : Circuit (wires x) := gates (d x) (u x) (r x) (b x) (κ x) (τ x)

theorem d_fast : Fast (fun x => Nat.clog 2 (d x)) := by
  have h := TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.fst).fst
  simp only [d,Nat.clog_pow _ _ (by decide : 1 < 2)]
  exact fast_clog.comp (fadd (fadd h.fst h.snd) (fast_const 1))

theorem back_eq (b u : ℕ) : back b u = b*b*Nat.clog 2 u := by
  have h := PulseGrid.packed_width 1 u b
  change Nat.clog 2 1 + back b u = _ at h
  rw [sq] at h
  exact Nat.add_left_cancel h

theorem back_fast : Fast (fun x => back (b x) (u x)) := by
  have h := TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.fst).snd
  simp only [back_eq,u,Nat.clog_pow _ _ (by decide : 1 < 2)]
  exact fmul (fmul h.snd h.snd) (fadd (fast_clog.comp h.fst) (fast_const 1))

theorem wires_fast : Fast wires :=
  output_size_fast (R:=r) (B:=b) (P:=κ) (T:=τ) (D:=d) (U:=u) signal_fast d_fast back_fast

theorem uniform : Generation.Uniform parameters wires program :=
  printer (R:=r) (B:=b) (P:=κ) (T:=τ) (D:=d) (U:=u) signal_fast d_fast back_fast

theorem uniform_inverse : Generation.Uniform parameters wires (fun x => dagger (program x)) :=
  TMAdjoint.uniform_dagger uniform

end Request
end FourierSchur.OriginalAlphabet.Empty

end
end

-- Digital Pulse Edge TM Matrix Slot
section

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
    Holds X (Function.update s i v) u := by
  intro j hj ht
  rw [Function.update_of_ne (by rintro rfl; omega),h j hj ht]

theorem write_after (X : Field n w) (s : Bits n) (i : Fin n) (hi : i.val < X.start)
    (u : BitVec w) (b : Bool) :
    write X (Function.update s i b) u = Function.update (write X s u) i b := by
  funext j
  by_cases e : j = i
  · subst j
    rw [write,if_neg (by omega),Function.update_self,Function.update_self]
  rw [Function.update_of_ne e,write,write,Function.update_of_ne e]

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

theorem fa : Before D.S.F D.A := by
  have h : D.S.F.start+9 ≤ D.A.start := D.sa
  unfold Before
  omega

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
    (D.branch x p).length ≤ 190 + 10*w + (w+1)*(42*w) := by
  rw [branch,List.length_append,List.length_append,dagger_cost]
  have := D.S.length x
  have := (D.part p).length p.minus
  omega

theorem earlier : 5 ≤ D.L.X.start := by
  have hs := D.S.start
  have h := (D.fa.trans D.ab).trans D.bx
  unfold Before at h
  omega

structure Ready (s : Bits n) (y : Bits 5) (a : ℤ) : Prop where
  code : Header s y
  zero : Holds D.S.Bank s 0
  left : Holds D.A s (BitVec.ofInt w a)
  right : Holds D.B s 0
  temp : Holds D.L.Y s 0
  carry : Holds D.L.C s 0

theorem Ready.writeX {D : Slot n w} {s : Bits n} {y : Bits 5} {a : ℤ}
    (h : D.Ready s y a) (u : BitVec w) : D.Ready (write D.L.X s u) y a :=
  ⟨h.code.after _ D.earlier _,h.zero.before ((D.sa.trans D.ab).trans D.bx) _,
    h.left.before (D.ab.trans D.bx) _,h.right.before D.bx _,h.temp.after D.L.xy _,
    h.carry.after D.L.xc _⟩

def amount (v : BitVec k) (minus : Bool) : ℤ :=
  if minus then -(2*v.toInt+1) else 2*v.toInt+1

theorem branch_run (x : Bits 5) (p : Pick D.S k)
    {s : Bits n} {y : Bits 5} {a z : ℤ} {v : BitVec k}
    (h : D.Ready s y a) (hv : Holds p.Axis s v) (hx : Holds D.L.X s (BitVec.ofInt w z)) :
    run (D.branch x p) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (z + if y=x then a*amount v p.minus else 0))) := by
  let b := decide (y=x)
  have hb : D.S.bit.val = D.S.F.start := by simp [Select.bit,Field.wire]
  have hp := p.before
  have ha := D.fa
  have h₁ := D.ab
  have h₂ := D.bx
  have h₃ := D.L.xy
  have h₄ := D.L.yc
  unfold Before at hp ha h₁ h₂ h₃ h₄
  have hh := (D.part p).action p.minus
    (hv.change_other D.S.bit (.inr (by omega)) b)
    (h.left.change_other D.S.bit (.inl (by omega)) b)
    (h.right.change_other D.S.bit (.inl (by omega)) b)
    (hx.change_other D.S.bit (.inl (by omega)) b)
    (h.temp.change_other D.S.bit (.inl (by omega)) b)
    (h.carry.change_other D.S.bit (.inl (by omega)) b)
  have he : (D.part p).mask.flag = D.S.bit := rfl
  have hg : a*Contribution.value v b p.minus = if y=x then a*amount v p.minus else 0 := by
    by_cases hy : y=x <;> simp [b,Contribution.value,amount,hy]
  rw [he,Function.update_self,hg] at hh
  let u := BitVec.ofInt w (z + if y=x then a*amount v p.minus else 0)
  have hf := h.writeX u
  rw [branch,run_append,run_append,D.S.action h.code h.zero x,hh,show (D.part p).L.X = D.L.X from rfl,
    write_after _ _ _ (show D.S.bit.val < D.L.X.start by omega),
    ← D.S.action hf.code hf.zero x,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end Slot

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Empty Result
section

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
theorem drives (d u r b κ τ : ℕ) : Drives d u r b κ τ (gates d u r b κ τ) := by
  refine ⟨cost_both d u r b κ τ,input d u r b κ τ,output d u r b κ τ,?_⟩
  intro K ι inst x hx μ hu hp
  exact setup_linear x hx μ b hu hp

theorem generated :
    Generation.Uniform parameters wires program ∧
    Generation.Uniform parameters wires (fun z => dagger (program z)) ∧
    ∀ z, Drives (d z) (u z) (r z) (b z) (κ z) (τ z) (program z) :=
  ⟨uniform,uniform_inverse,fun z => drives (d z) (u z) (r z) (b z) (κ z) (τ z)⟩

end FourierSchur.OriginalAlphabet.Empty.Request

end
end

-- Digital Pulse Edge TM Matrix Slot Table
section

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

theorem live_length : live.length ≤ 32 := by
  have h : (Finset.univ : Finset (Bits 5)).toList.length = 32 := by
    simp [Bits,Fintype.card_fun]
  exact (List.length_filter_le _ _).trans_eq h

def block (l : List (Bits 5)) := l.flatMap (fun x => D.branch x (p x))
def device := D.block p live

def unitCost (w : ℕ) := 190+10*w+(w+1)*(42*w)

theorem block_length (l : List (Bits 5)) : (D.block p l).length ≤ l.length*unitCost w := by
  induction l with
  | nil => simp [block]
  | cons x l ih =>
    rw [show D.block p (x::l) = D.branch x (p x) ++ D.block p l from rfl,
      List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (D.branch_length x (p x))

theorem cost : (D.device p).length ≤ 32*unitCost w :=
  (D.block_length p live).trans (Nat.mul_le_mul_right _ live_length)

theorem block_run (l : List (Bits 5)) (hl : l.Nodup)
    {s : Bits n} {y : Bits 5} {a z : ℤ} {v : Bits 5 → BitVec k}
    (h : D.Ready s y a) (hv : ∀ i, Holds (p i).Axis s (v i))
    (hx : Holds D.L.X s (BitVec.ofInt w z)) :
    run (D.block p l) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (z + if y ∈ l then a*amount (v y) (p y).minus else 0))) := by
  induction l generalizing s z with
  | nil =>
    rw [if_neg (by simp),add_zero,written_same hx]
    rfl
  | cons x l ih =>
    obtain ⟨hn,h₁⟩ := List.nodup_cons.mp hl
    let u := BitVec.ofInt w (z + if y=x then a*amount (v x) (p x).minus else 0)
    have hm (i : Bits 5) : Holds (p i).Axis (write D.L.X s u) (v i) :=
      (hv i).before ((p i).before.trans ((D.fa.trans D.ab).trans D.bx)) _
    rw [show D.block p (x::l) = D.branch x (p x) ++ D.block p l from rfl,
      run_append,D.branch_run x (p x) h (hv x) hx,
      ih h₁ (h.writeX u) hm (written _ _ _),written_twice]
    by_cases he : y = x
    · subst y
      simp [hn,u]
    · simp [he,u]

theorem action {s : Bits n} {y : Bits 5} {a : ℤ} {v : Bits 5 → BitVec k}
    (h : D.Ready s y a) (hv : ∀ i, Holds (p i).Axis s (v i)) (hx : Holds D.L.X s 0) :
    run (D.device p) (ket s) =
      ket (write D.L.X s (BitVec.ofInt w (if y 0 then 0 else a*amount (v y) (p y).minus))) := by
  have hz : Holds D.L.X s (BitVec.ofInt w 0) := by simpa using hx
  have h₁ : live.Nodup := (Finset.nodup_toList _).filter _
  rw [device,D.block_run p live h₁ h hv hz]
  cases he : y 0 <;> simp [live,he]

end Slot

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Erase
section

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
    swap m n (.inl (left n m i)) = right m n i := by
  change turn (flat m n) ((flat n m).symm (flat n m (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem swap_right (i : Fin m) :
    swap m n (.inl (right n m i)) = left m n i := by
  change turn (flat m n) ((flat n m).symm (flat n m (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem swap_at (x : Bits m) (y : Bits n) :
    pack (swap m n) (zeros 0) (join y x) = join x y := by
  apply bits_ext
  · intro i
    rw [join_left,← swap_right,pack_left,join_right]
  · intro i
    rw [join_right,← swap_left,pack_left,join_left]

def restore (hm : 1 ≤ m) (r : Fin m → Fin n) : Circuit (m+n) :=
  place (swap m n) (Port.program hm r)

theorem restore_run (hm : 1 ≤ m) (r : Fin m → Fin n) (y : Bits n) :
    run (restore hm r) (ket (join (zeros m) y)) = ket (join (y ∘ r) y) := by
  have h := place_ket (swap m n) (zeros 0) _ _ _ (Port.action hm r y)
  rw [swap_at,swap_at] at h
  exact h

def erase (hm : 1 ≤ m) (r : Fin m → Fin n) :=
  dagger (restore hm r) ++ shift m n

theorem erase_run (hm : 1 ≤ m) (r : Fin m → Fin n) (x : Bits m) (y : Bits n)
    (hx : y ∘ r = x) :
    run (erase hm r) (ket (join x y)) = ReachPad (Nat.le_add_left n m) (ket y) := by
  have e := SmallUniform.shift_run hm (ket y)
  rw [ShuffleLift.slot_ket,pack_turn] at e
  subst x
  rw [erase,run_append,← restore_run hm,run_dagger,LinearIsometryEquiv.symm_apply_apply]
  exact e

theorem erase_length (hm : 1 ≤ m) (r : Fin m → Fin n) : (erase hm r).length = m+n := by
  rw [erase,List.length_append,dagger_cost,restore,place_length,Port.length,SmallUniform.shift,
    SmallUniform.pull_length hm]

def swapAddr (m n i : ℕ) := if i < n then m+i else i-n

theorem swapAddr_eq (i : Fin (n+m)) : swapAddr m n i.val = (swap m n (.inl i)).val := by
  obtain ⟨j,rfl⟩ := (flat n m).surjective i
  cases j with
  | inl j =>
    change swapAddr m n j.val = (swap m n (.inl (left n m j))).val
    rw [swap_left,swapAddr,if_pos j.isLt]
    rfl
  | inr j =>
    change swapAddr m n (n+j.val) = (swap m n (.inl (right n m j))).val
    rw [swap_right,swapAddr,if_neg (by omega),Nat.add_sub_cancel_left]
    rfl

theorem erase_uniform {M N : ℕ → ℕ} {r : ∀ z, Fin (M z) → Fin (N z)}
    (hm : ∀ z, 1 ≤ M z) (hM : Fast M) (hN : Fast N) (hr : Fast (Select.addr hm r)) :
    Generation.Uniform parameters _ (fun z => erase (hm z) (r z)) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hu := A2TM.choose (nat_lt.comp (h.snd.pair (hN.comp h.fst)))
    (fadd (hM.comp h.fst) h.snd) (nat_sub.comp (h.snd.pair (hN.comp h.fst)))
  have hc := Rewire.uniform (M:=fun z => M z+N z) (Port.uniform hm hM hN hr)
    (fun z => swap (M z) (N z)) id (SmallUniform.binary_k _)
    _ (fadd hM hN) (fun _ => rfl) (fun z => swapAddr (M z) (N z)) hu
    (fun _ => swapAddr_eq)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_dagger hc) (SmallUniform.uniform_shift hM hN hm)

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Slot TM
section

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
    SlotWires (N:=fun q => N (f q)) (W:=fun q => W (f q)) (fun q => D (f q)) :=
  ⟨h.product.reindex hf,h.flag.comp hf⟩

structure PickWires (P : ∀ q, Bits 5 → Pick (D q).S (K q)) : Prop where
  k : Fast K
  axis : ∀ i, Fast (fun q => (P q i).Axis.start)
  sign : ∀ i, ∃ b, ∀ q, (P q i).minus = b

theorem PickWires.branch (h : PickWires P) (hd : SlotWires D) (x : Bits 5) :
    Uniform parameters N (fun q => (D q).branch x (P q x)) := by
  have hs := Select.uniform (T:=fun q => (D q).S) x hd.product.addresses.n hd.flag
  obtain ⟨b,hb⟩ := h.sign x
  have hu := Contribution.uniform (P:=fun q => (D q).part (P q x)) b hd.product
    h.k (h.axis x) hd.flag
  simp only [Slot.branch,hb]
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hs hu) (TMAdjoint.uniform_dagger hs)

theorem PickWires.block (h : PickWires P) (hd : SlotWires D) (l : List (Bits 5)) :
    Uniform parameters N (fun q => (D q).block (P q) l) := by
  induction l with
  | nil => exact uniform_blank hd.product.addresses.n
  | cons x l ih => exact TMAdjoint.uniform_append (h.branch hd x) ih

theorem PickWires.uniform (h : PickWires P) (hd : SlotWires D) :
    Uniform parameters N (fun q => (D q).device (P q)) := h.block hd Slot.live

theorem PickWires.uniform_inverse (h : PickWires P) (hd : SlotWires D) :
    Uniform parameters N (fun q => dagger ((D q).device (P q))) :=
  TMAdjoint.uniform_dagger (h.uniform hd)

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Prep
section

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
theorem test_pos (p : ℕ) : 1 ≤ testWidth p := by unfold testWidth; omega
theorem bank_pos (m p : ℕ) : 1 ≤ bank m p := by unfold bank inputs; omega

def cleanWord (x : Bits m) := join x (zeros 1)
def regs (x : Bits m) := join (cleanWord x) (one true)
def fresh (x : Bits m) (p : ℕ) : Bits (bank m p) :=
  join (join (cleanWord x) (zeros 1)) (zeros (testWidth p))
def ready (x : Bits m) (v : BitVec (p+1)) (b : Bool) : Bits (bank m p) :=
  join (regs x) (pins v b)

def mark (m : ℕ) : Circuit (inputs m) := [bitNot (right (m+1) 1 0)]

theorem mark_run (x : Bits m) :
    run (mark m) (ket (join (cleanWord x) (zeros 1))) = ket (regs x) := by
  rw [mark,not_run,regs]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [Toffoli.flip_other (separate _ _ _ _),join_left,join_left]
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [Toffoli.flip_same,join_right,join_right]
  rfl

theorem mark_clean (x : Bits m) (p : ℕ) :
    run (place (flat (inputs m) (testWidth p)) (mark m)) (ket (fresh x p)) =
      ket (join (regs x) (zeros (testWidth p))) :=
  place_ket (flat (inputs m) (testWidth p)) (zeros _) _ _ _ (mark_run x)

theorem compare (v t : BitVec (p+1)) :
    run (cmp p t.toNat) (ket (pins v false)) =
      ket (pins v (decide (v.toNat < t.toNat))) := by
  have ht : cmpInput v (cmpWire p) = false := join_right _ _ _
  have he : Function.update (cmpInput v) (cmpWire p) false = cmpInput v := by
    rw [← ht,Function.update_eq_self]
  rw [pins_eq,pins_eq,he,SmallUniform.cmp_action,BitVec.ult_eq_decide]

def build (q : Fin (testWidth p) → Fin (inputs m)) (d : ℕ) : Circuit (bank m p) :=
  place (flat (inputs m) (testWidth p)) (mark m) ++ Port.program (test_pos p) q ++
    place (turn (flat (inputs m) (testWidth p))) (cmp p d)

theorem built (q : Fin (testWidth p) → Fin (inputs m)) (x : Bits m)
    (v t : BitVec (p+1)) (h : regs x ∘ q = pins v false) :
    run (build q t.toNat) (ket (fresh x p)) =
      ket (ready x v (decide (v.toNat < t.toNat))) := by
  rw [build,run_append,run_append,mark_clean,Port.action,h,ready]
  have e := place_ket (turn (flat (inputs m) (testWidth p))) (regs x) _ _ _ (compare v t)
  rw [pack_turn,pack_turn] at e
  exact e

theorem build_length (q : Fin (testWidth p) → Fin (inputs m)) (d : ℕ) :
    (build q d).length ≤ 1+testWidth p+16*(p+1) := by
  rw [build,List.length_append,List.length_append,place_length,place_length,mark,
    List.length_singleton,Port.length]
  have h := (SmallUniform.cmp_length p d).2
  omega

theorem fresh_pad (x : Bits m) (p : ℕ) (hi : m ≤ bank m p) :
    ReachPad hi (ket x) = ket (fresh x p) := by
  have h := ReachPad_comp (Nat.le_add_right m 1) (Nat.le_add_right _ 1) (ket x)
  rw [ReachPad_add,ReachPad_add,clean_ket,clean_ket] at h
  rw [← ReachPad_comp (Nat.le_add_right m 2) (Nat.le_add_right (inputs m) (testWidth p)),
    ReachPad_add,← h,clean_ket]
  rfl

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Value
section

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
    crop x (Fin.castLE hr i) (Fin.castLE hr j) im = bothInt x i j im := by
  simp [crop]

theorem entry_lower (hr : 2*r ≤ b) (x : Input r k τ) (i j : Fin r) (im : Bool) :
    crop x (Fin.castLE hr (high i)) (Fin.castLE hr (low j)) im = phaseAxis x i j im := by
  rw [crop_cast]
  simp [bothInt,Arithmetic.forwardInt,high,low]

theorem entry_upper (hr : 2*r ≤ b) (x : Input r k τ) (i j : Fin r) (im : Bool) :
    crop x (Fin.castLE hr (low j)) (Fin.castLE hr (high i)) im =
      if im then -phaseAxis x i j im else phaseAxis x i j im := by
  rw [crop_cast]
  simp [bothInt,Arithmetic.forwardInt,high,low]

theorem phase_sign (x : Input r k τ) (i j : Fin r) (im : Bool) :
    phaseAxis x i j im =
      Slot.amount (lane x i j im (switches x)) (switches x 4 && !im) := by
  cases im <;> cases hp : x.1.2.2.2.2.1 <;>
    simp [phaseAxis,hp,Slot.amount,lane,oddAxis,axis,switches]

theorem amount_xor (v : BitVec k) (a c : Bool) :
    Slot.amount v (a ^^ c) =
      if a then -Slot.amount v c else Slot.amount v c := by
  cases a <;> cases c <;> simp [Slot.amount]

theorem entry (hr : 2*r ≤ b) (x : Input r k τ) (i j : Fin r) (lower im : Bool) (z : ℤ) :
    value z x (row hr i j lower) (col hr i j lower) im =
      if switches x 0 then 0 else
        (z * Arithmetic.number x) * Slot.amount (lane x i j im (switches x))
          (minus lower im (switches x)) := by
  have he : switches x 0 = x.1.1 := rfl
  have hr' : (switches x 1 && switches x 2) = Arithmetic.reverse x := rfl
  rw [value,he,minus,amount_xor,← phase_sign]
  cases lower <;> cases im <;> cases hv : Arithmetic.reverse x <;>
    simp [row,col,entry_lower,entry_upper,hv,hr']

theorem off_diagonal {x : Input r k τ} {i j : Fin b}
    (h : ¬ ((r ≤ i.val ∧ i.val < 2*r ∧ j.val < r) ∨
      (r ≤ j.val ∧ j.val < 2*r ∧ i.val < r))) (im : Bool) (z : ℤ) :
    value z x i j im = 0 := by
  have f {a b : Fin (2*r)} (h : ¬ (r ≤ a.val ∧ b.val < r)) :
      Arithmetic.forwardInt x a b im = 0 := by
    obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨s,t⟩,rfl⟩ := finProdFinEquiv.surjective b
    fin_cases u <;> fin_cases s <;>
      simp [Arithmetic.forwardInt] at * <;> omega
  have hh {a b : Fin (2*r)}
      (h₁ : ¬ (r ≤ a.val ∧ b.val < r)) (h₂ : ¬ (r ≤ b.val ∧ a.val < r)) :
      bothInt x a b im = 0 := by rw [bothInt,f h₁,f h₂]; simp
  have hi : crop x i j im = 0 := by
    unfold crop
    split_ifs <;> first | rfl | apply hh <;> dsimp only <;> omega
  have hj : crop x j i im = 0 := by
    unfold crop
    split_ifs <;> first | rfl | apply hh <;> dsimp only <;> omega
  simp [value,hi,hj]

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Move
section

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

theorem distinct (u : Bool) (p : ℕ) (j : Fin (m+1)) : ctl m p u ≠ data p j := by
  cases u
  · exact (separate _ _ _ _).symm
  exact (left_inj _ _).ne (separate _ _ _ _).symm

theorem read_ctl (x : Bits m) (v : BitVec (p+1)) (b u : Bool) :
    ready x v b (ctl m p u) = (u || b) := by
  cases u <;> simp only [ctl,ready,regs,pins,Bool.false_eq_true,if_false,if_true,
    join_left,join_right,Bool.false_or,Bool.true_or]

theorem read_data (x : Bits m) (v : BitVec (p+1)) (b : Bool) (i : Fin (m+1)) :
    ready x v b (data p i) = cleanWord x i := by
  rw [data,ready,join_left,regs,join_left]

def enable (m p : ℕ) (u : Fin n → Bool) := fun i => ctl m p (u i)
def route (p : ℕ) (r : Fin n → Fin (m+1)) := fun i => data p (r i)

theorem separate_ctl (p : ℕ) (u : Fin n → Bool) (r : Fin n → Fin (m+1)) :
    ∀ i, enable m p u i ≠ route p r i := fun i => distinct (u i) p (r i)

def target (u : Fin n → Bool) (r : Fin n → Fin (m+1)) (x : Bits m) (b : Bool) : Bits n :=
  fun i => (u i || b) && cleanWord x (r i)

theorem read_mask (u : Fin n → Bool) (r : Fin n → Fin (m+1))
    (x : Bits m) (v : BitVec (p+1)) (b : Bool) :
    Select.mask (enable m p u) (route p r) (ready x v b) = target u r x b := by
  funext i
  rw [Select.mask,enable,route,read_ctl,read_data,target]

def program (hn : 1 ≤ n) (q : Fin (testWidth p) → Fin (inputs m)) (d : ℕ)
    (u : Fin n → Bool) (r : Fin n → Fin (m+1)) (f : Fin (bank m p) → Fin n) :=
  let a := place (flat (bank m p) n) (build q d)
  a ++ Select.program hn (separate_ctl p u r) ++ dagger a ++ erase (bank_pos m p) f

theorem program_length (hn : 1 ≤ n) (q : Fin (testWidth p) → Fin (inputs m)) (d : ℕ)
    (u : Fin n → Bool) (r : Fin n → Fin (m+1)) (f : Fin (bank m p) → Fin n) :
    (program hn q d u r f).length ≤ m + 6*n + 48*(p+1) := by
  simp only [program,List.length_append,dagger_cost,place_length,Select.length,erase_length]
  have h := build_length q d
  unfold bank inputs testWidth at *
  omega

theorem across {x y : Bits m} {C : Circuit m} (h : run C (ket x) = ket y) (z : Bits n) :
    run (place (flat m n) C) (ket (join x z)) = ket (join y z) :=
  place_ket _ _ _ _ _ h

theorem move (hn : 1 ≤ n) (q : Fin (testWidth p) → Fin (inputs m))
    (u : Fin n → Bool) (r : Fin n → Fin (m+1)) (f : Fin (bank m p) → Fin n)
    (x : Bits m) (y : Bits n) (v t : BitVec (p+1))
    (hq : regs x ∘ q = pins v false)
    (hr : target u r x (decide (v.toNat < t.toNat)) = y)
    (hf : y ∘ f = fresh x p)
    (hi : m ≤ bank m p + n) :
    run (program hn q t.toNat u r f) (ReachPad hi (ket x)) =
      ReachPad (Nat.le_add_left n (bank m p)) (ket y) := by
  have h := built q x v t hq
  have hm : m ≤ bank m p := by unfold bank inputs; omega
  rw [← ReachPad_comp hm (Nat.le_add_right _ n), ReachPad_add, fresh_pad,clean_ket]
  simp only [program,run_append]
  rw [across h,Select.action,read_mask,hr,← across h,run_dagger,
    LinearIsometryEquiv.symm_apply_apply]
  exact erase_run _ _ _ _ hf

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Board
section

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

theorem digit_val (i : Bool) : (digit i).val = i.toNat := by cases i <;> rfl

theorem component_val (im : Bool) (i j : Fin r) :
    (component r im i j).val = j.val + r*i.val + (r*r)*im.toNat := by
  rw [← digit_val]
  rfl

theorem signal_val (arr im : Bool) (i j : Fin r) :
    (signal r arr im i j).val =
      (component r im i j).val + (2*(r*r))*arr.toNat := by
  rw [← digit_val]
  rfl

theorem component_inj {im im' : Bool} {i j i' j' : Fin r}
    (h : component r im i j = component r im' i' j') :
    im = im' ∧ i = i' ∧ j = j' := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj (finProdFinEquiv.injective h₂)
  refine ⟨?_,h₃,h₄⟩
  cases im <;> cases im' <;> first | rfl | contradiction

def dataStart (τ : ℕ) := 5+(τ+2)
def source (r k τ : ℕ) := dataStart τ + (2*(2*(r*r)))*k
def result (b w : ℕ) := 2*(b*b)*w

variable {a m : ℕ}

theorem within (i : Fin m) (a w : ℕ) : a+i.val*w+w ≤ a+m*w := by
  rw [Nat.add_assoc,← Nat.succ_mul i.val w]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right w i.isLt) _

def register (ha : a+m*w ≤ n) (i : Fin m) : Field n w :=
  ⟨a+i.val*w, (within i a w).trans ha⟩

theorem apart_register (ha : a+m*w ≤ n) {i j : Fin m} (h : i ≠ j) :
    Apart (register ha i) (register ha j) := by
  rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun e => h (Fin.ext e)) with he|he
  · left
    change a+i.val*w+w ≤ a+j.val*w
    rw [Nat.add_assoc,← Nat.succ_mul i.val w]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w he) _
  · right
    change a+j.val*w+w ≤ a+i.val*w
    rw [Nat.add_assoc,← Nat.succ_mul j.val w]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w he) _

structure Board (n r b k w τ : ℕ) where
  D : Slot n w
  pos : 0 < k
  hr : 2*r ≤ b
  base : ℕ
  src : source r k τ ≤ base
  dst : base + result b w ≤ D.S.F.start

namespace Board

variable (B : Board n r b k w τ)

theorem fit : B.base + result b w ≤ n :=
  B.dst.trans ((Nat.le_add_right _ _).trans B.D.S.F.fits)

theorem flag : source r k τ ≤ B.D.S.F.start :=
  B.src.trans ((Nat.le_add_right _ _).trans B.dst)

include B in
theorem room : source r k τ ≤ n := B.src.trans ((Nat.le_add_right _ _).trans B.fit)

def axis (arr im : Bool) (i j : Fin r) : Field n k :=
  register (a:=dataStart τ) B.room (signal r arr im i j)

def output (im : Bool) (i j : Fin b) : Field n w :=
  register (a:=B.base) B.fit (component b im i j)

theorem axis_end (arr im : Bool) (i j : Fin r) :
    (B.axis arr im i j).start+k ≤ B.base :=
  (within (signal r arr im i j) _ _).trans B.src

theorem output_start (im : Bool) (i j : Fin b) :
    B.base ≤ (B.output im i j).start := Nat.le_add_right _ _

theorem output_end (im : Bool) (i j : Fin b) : Before (B.output im i j) B.D.S.F :=
  (within (component b im i j) _ _).trans B.dst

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
        (col B.hr i j lower) im))) := by
  rw [entry]
  exact B.D.action (B.pick i j lower im) (v:=lane x i j im) h.slot
    (fun c => h.fields (c 3) (im ^^ c 4) i j) h.clear

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Move TM
section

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

theorem inputs_fast (hm : Fast M) : Fast (fun z => inputs (M z)) :=
  fadd (fadd hm (fast_const 1)) (fast_const 1)
theorem test_fast (hp : Fast P) : Fast (fun z => testWidth (P z)) :=
  SmallUniform.testWidth_fast.comp hp
theorem bank_fast (hm : Fast M) (hp : Fast P) : Fast (fun z => bank (M z) (P z)) :=
  fadd (inputs_fast hm) (test_fast hp)

theorem build_uniform (hm : Fast M) (hp : Fast P) (hd : Fast D)
    (hq : Fast (Select.addr (fun z => test_pos (P z)) q)) :
    Generation.Uniform parameters _ (fun z => build (q z) (D z)) := by
  have h₀ := inputs_fast hm
  have h₁ := test_fast hp
  have h₂ := bank_fast hm hp
  have h : Generation.Uniform parameters _ (fun z => mark (M z)) :=
    SmallUniform.uniform_not (i:=fun z => right (M z+1) 1 0) h₀ (fadd (fadd hm (fast_const 1)) (fast_const 0))
  have h₃ := SmallEraseTM.uniform_flat h (fun z => testWidth (P z)) h₂
  have h₄ := Port.uniform (fun z => test_pos (P z)) h₁ h₀ hq
  have hi := fast_id (α:=ℕ × ℕ)
  have h₅ := Rewire.uniform (M:=fun z => bank (M z) (P z)) (SmallUniform.uniform_cmp hp hd)
    (fun z => turn (flat (inputs (M z)) (testWidth (P z)))) id (SmallUniform.binary_k _)
    _ h₂ (fun _ => rfl) (fun z j => inputs (M z)+j) (fadd (h₀.comp hi.fst) hi.snd)
    (fun _ _ => rfl)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₃ h₄) h₅

theorem uniform (hn : ∀ z, 1 ≤ N z) (hm : Fast M) (hN : Fast N) (hp : Fast P) (hd : Fast D)
    (hq : Fast (Select.addr (fun z => test_pos (P z)) q))
    (hu : Fast (Select.addr hn (fun z => enable (M z) (P z) (u z))))
    (hr : Fast (Select.addr hn (fun z => route (P z) (r z))))
    (hf : Fast (Select.addr (fun z => bank_pos (M z) (P z)) f)) :
    Generation.Uniform parameters _ (fun z => program (hn z) (q z) (D z) (u z) (r z) (f z)) := by
  have hb := bank_fast hm hp
  have h₁ := SmallEraseTM.uniform_flat (build_uniform hm hp hd hq) N (fadd hb hN)
  have h₂ := Select.uniform hn (fun z => separate_ctl (P z) (u z) (r z)) hN hb hu hr
  have h₃ := erase_uniform (fun z => bank_pos (M z) (P z)) hb hN hf
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ h₂) (TMAdjoint.uniform_dagger h₁)) h₃

end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Matrix Save
section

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

theorem min_base : 5 ≤ B.base := by
  have h := B.src
  unfold source dataStart at h
  omega

theorem Ready.keep {B : Board n r b k w τ}
    {s : Bits n} {x : Input r k τ} {z : ℤ} (h : B.Ready s x z)
    {Y : Field n w} (hb : B.base ≤ Y.start) (hy : Before Y B.D.S.F)
    (u : BitVec w) : B.Ready (write Y s u) x z := by
  have hs : Before Y B.D.S.Bank := hy
  have ha := hs.trans B.D.sa
  have hc := ha.trans B.D.ab
  have hx := hc.trans B.D.bx
  refine ⟨⟨h.slot.code.after Y (B.min_base.trans hb) _,h.slot.zero.after hs _,
    h.slot.left.after ha _,h.slot.right.after hc _,h.slot.temp.after (hx.trans B.D.L.xy) _,
    h.slot.carry.after (hx.trans B.D.L.xc) _⟩, h.clear.after hx _,?_⟩
  intro arr im i j
  exact (h.fields arr im i j).before ((B.axis_end arr im i j).trans hb) _

abbrev dest (i j : Fin r) (lower im : Bool) :=
  B.output im (row B.hr i j lower) (col B.hr i j lower)

theorem dest_before (i j : Fin r) (lower im : Bool) :
    Before (B.dest i j lower im) B.D.L.X :=
  (B.output_end _ _ _).trans ((B.D.fa.trans B.D.ab).trans B.D.bx)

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
    w ≤ (B.gate i j lower im).length ∧ (B.gate i j lower im).length ≤ wordCost w := by
  rw [gate,List.length_append,List.length_append,dagger_cost,Copy.length,wordCost]
  have := B.D.cost (B.pick i j lower im)
  omega

theorem gate_run (i j : Fin r) (lower im : Bool) {s : Bits n} {x : Input r k τ} {z : ℤ}
    (h : B.Ready s x z) (hz : Holds (B.dest i j lower im) s 0) :
    run (B.gate i j lower im) (ket s) = ket (write (B.dest i j lower im) s
      (BitVec.ofInt w (value z x (row B.hr i j lower) (col B.hr i j lower) im))) := by
  let u := BitVec.ofInt w (value z x (row B.hr i j lower) (col B.hr i j lower) im)
  have ht : run (B.save i j lower im).device (ket (write B.D.L.X s u)) =
      ket (write (B.dest i j lower im) (write B.D.L.X s u) u) := by
    have hc := (B.save i j lower im).action (written B.D.L.X s u)
      (hz.before (B.dest_before i j lower im) u)
    rw [BitVec.signExtend_eq] at hc
    exact hc
  have hf := h.keep (B.output_start im (row B.hr i j lower) (col B.hr i j lower))
    (B.output_end _ _ _) u
  rw [gate,run_append,run_append,B.scalar i j lower im h,ht,
    write_comm (B.dest_before i j lower im),← B.scalar i j lower im hf,
    run_dagger,LinearIsometryEquiv.symm_apply_apply]

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Field
section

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
    take (n+m) x (cut n f g) = join (take n x f) (take m x g) := by
  apply bits_ext
  · intro i
    rw [join_left]
    change x (cut n f g i.val) = _
    rw [cut,if_pos i.isLt]
    rfl
  intro i
  rw [join_right]
  change x (cut n f g (n+i.val)) = _
  rw [cut,if_neg (by omega),Nat.add_sub_cancel_left]
  rfl

theorem take_empty (h : x δ = false) (m : ℕ) :
    take m x (fun _ => δ) = zeros m := by
  funext i
  exact h

def At (x : ℕ → Bool) (o : ℕ) (z : Bits n) : Prop :=
  ∀ i : Fin n, x (o+i.val) = z i

theorem at_get (z : Bits n) : At (get z) 0 z := by
  intro i
  rw [get,Nat.zero_add,dif_pos i.isLt]

namespace At
variable {y : Bits m} {z : Bits n}

theorem read (h : At x o z) : take n x (loc o) = z := funext h

theorem left (h : At x o (join y z)) : At x o y := by
  intro i
  exact (h (NandCompiler.left m n i)).trans (join_left _ _ _)

theorem right (h : At x o (join y z)) : At x (o+m) z := by
  intro i
  rw [Nat.add_assoc]
  exact (h (NandCompiler.right m n i)).trans (join_right _ _ _)

theorem zero (h : At x o (zeros (n+1))) : x o = false := by
  simpa only [Nat.add_zero,Fin.val_zero,zeros] using h 0

end At

def label (u a : ℕ) : Bits u := fun i => a.testBit i.val

theorem label_fin (i : Fin d) : label (Nat.clog 2 d) i.val = BitCircuit.code i :=
  funext (fun j => (LabelRankBits.code_fin i j).symm)

theorem label_bitvec (i : BitVec d) : label d i.toNat = BitCircuit.code i :=
  funext (fun _ => BitVec.testBit_toNat i)

theorem high {i : ℕ} (h : a < 2^u) (hi : u ≤ i) : a.testBit i = false := by
  have hg := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt hg]
  rfl

theorem At.resize_label (h : At x o (label u a)) (h₀ : x δ = false) (ha : a < 2^u) (v : ℕ) :
    take v x (resize δ o u) = label v a := by
  funext i
  unfold take resize
  split
  · rename_i hi
    exact h ⟨i.val,hi⟩
  · rename_i hi
    exact h₀.trans (high ha (Nat.le_of_not_gt hi)).symm

end FourierSchur.OriginalAlphabet.RowMove.Field

end
end

-- Digital Pulse Edge TM Matrix Plan
section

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

theorem unique (r : ℕ) : (plan r).Nodup :=
  (show [false,true].Nodup by decide).product
    ((show [false,true].Nodup by decide).product (List.nodup_finRange _))

theorem present (t : Step r) : t ∈ plan r := by
  rcases t with ⟨l,m,u⟩
  cases l <;> cases m <;> simp [plan]

theorem plan_length (r : ℕ) : (plan r).length = 4*(r*r) := by
  simp [plan,List.product]
  ring

def fst (u : Fin (r*r)) : Fin r := (finProdFinEquiv.symm u).1
def snd (u : Fin (r*r)) : Fin r := (finProdFinEquiv.symm u).2
def site (hr : 2*r ≤ b) (t : Step r) : Site b :=
  (t.2.1,row hr (fst t.2.2) (snd t.2.2) t.1,col hr (fst t.2.2) (snd t.2.2) t.1)

theorem high_val (i : Fin r) : (high i).val = i.val+r := by
  change i.val + r*1 = _
  simp
theorem low_val (i : Fin r) : (low i).val = i.val := by
  change i.val + r*0 = _
  simp

theorem site_injective (hr : 2*r ≤ b) : Function.Injective (site hr) := by
  rintro ⟨l,m,u⟩ ⟨l',m',u'⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h₂
  replace ha := congrArg Fin.val ha
  replace hb := congrArg Fin.val hb
  change m=m' at h₁
  subst m'
  have hin : (fst u = fst u' ∧ snd u = snd u') → u=u' :=
    fun he => finProdFinEquiv.symm.injective (Prod.ext he.1 he.2)
  cases l <;> cases l' <;> simp [row,col,high_val,low_val] at ha hb <;>
    first | omega | congr 2; exact hin ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

def word (p : Site b) (x : Input r k τ) (z : ℤ) (w : ℕ) :=
  BitVec.ofInt w (value z x p.2.1 p.2.2 p.1)

theorem zero_else (hr : 2*r ≤ b) (p : Site b) (hp : p ∉ (plan r).map (site hr))
    (x : Input r k τ) (z : ℤ) (w : ℕ) : word p x z w = 0 := by
  have h : value z x p.2.1 p.2.2 p.1 = 0 := by
    apply off_diagonal
    rintro (⟨hi,hi',hj⟩|⟨hj,hj',hi⟩)
    · let i : Fin r := ⟨p.2.1.val-r,by omega⟩
      let j : Fin r := ⟨p.2.2.val,hj⟩
      let t : Step r := (true,p.1,finProdFinEquiv (i,j))
      apply hp (List.mem_map.mpr ⟨t,present t,?_⟩)
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        simp [t,site,fst,snd,row,col,high_val,low_val,i,j]
      omega
    · let i : Fin r := ⟨p.2.2.val-r,by omega⟩
      let j : Fin r := ⟨p.2.1.val,hi⟩
      let t : Step r := (false,p.1,finProdFinEquiv (i,j))
      apply hp (List.mem_map.mpr ⟨t,present t,?_⟩)
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        simp [t,site,fst,snd,row,col,high_val,low_val,i,j]
      omega
  simp [word,h]

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Letters
section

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
    letters u w (rows t u ⟨i,b⟩) = (w i).testBit b.val := by
  rw [← read_at (rows t u) (letters u w) i b,letters,Equiv.apply_symm_apply]
  rfl

def wordAddr (δ o u v : ℕ) (j : ℕ) :=
  resize δ (o + u*(j/v)) u (j%v)

theorem wordAddr_at (i : Fin t) (b : Fin v) :
    wordAddr δ o u v (rows t v ⟨i,b⟩).val = resize δ (o+u*i.val) u b.val := by
  have h : (rows t v ⟨i,b⟩).val % v = b.val := by
    change (b.val+v*i.val) % v = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]
  rw [wordAddr,Select.rows_div,h]

theorem At.letters_read {w : Fin t → ℕ} (h : At x o (letters u w))
    (h₀ : x δ = false) (hw : ∀ i, w i < 2^u) (v : ℕ) :
    take (t*v) x (wordAddr δ o u v) = letters v w := by
  funext j
  obtain ⟨⟨i,b⟩,rfl⟩ := (rows t v).surjective j
  rw [letter_at,take,wordAddr_at]
  unfold resize
  split
  · rename_i hb
    let c : Fin u := ⟨b.val,hb⟩
    have he : o+u*i.val+b.val = o+(rows t u ⟨i,c⟩).val := by
      change o+u*i.val+b.val = o+(b.val+u*i.val)
      omega
    rw [he,h _,letter_at]
  · rename_i hb
    exact h₀.trans (high (hw i) (Nat.le_of_not_gt hb)).symm

def order (t d : ℕ) : Fin (t*Nat.clog 2 d) ≃ Fin (width (Word t d)) :=
  finProdFinEquiv.symm.trans (BitCircuit.loc (Fin t) (width (Fin d)))

theorem ordered (w : Word t d) :
    code w ∘ order t d = letters (Nat.clog 2 d) (fun i => (w i).val) := by
  funext j
  obtain ⟨⟨i,b⟩,rfl⟩ := (rows t (Nat.clog 2 d)).surjective j
  rw [letter_at,Function.comp_apply]
  change code w (BitCircuit.loc _ _ (finProdFinEquiv.symm (finProdFinEquiv (i,b)))) = _
  rw [Equiv.symm_apply_apply,BitCircuit.code_loc,LabelRankBits.code_fin]

theorem physical (w : Word t d) :
    PulseRoutePlace.transport (order t d).symm (ket (code w)) =
      ket (letters (Nat.clog 2 d) (fun i => (w i).val)) := by
  rw [transport_ket,Equiv.symm_symm,ordered]

end FourierSchur.OriginalAlphabet.RowMove.Field

end
end

-- Digital Pulse Edge TM Matrix Trail
section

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

theorem apart {p q : Site b} (h : p ≠ q) : Apart (B.target p) (B.target q) := by
  apply apart_register (a:=B.base) B.fit
  intro e
  obtain ⟨h₁,h₂,h₃⟩ := component_inj e
  exact h (Prod.ext h₁ (Prod.ext h₂ h₃))

def Values (s : Bits n) (v : Site b → BitVec w) :=
  ∀ p, Holds (B.target p) s (v p)

def Outside (s t : Bits n) : Prop :=
  ∀ i : Fin n, (∀ p, i.val < (B.target p).start ∨ (B.target p).start+w ≤ i.val) → t i = s i

theorem Values.record {B : Board n r b k w τ} {s : Bits n} {v : Site b → BitVec w}
    (h : B.Values s v) (p : Site b) (u : BitVec w) :
    B.Values (write (B.target p) s u) (Function.update v p u) := by
  intro q
  by_cases he : q = p
  · subst q
    rw [Function.update_self]
    exact written _ _ _
  rw [Function.update_of_ne he]
  exact (h q).other (B.apart he) _

def step (t : Step r) := B.gate (fst t.2.2) (snd t.2.2) t.1 t.2.1
def trail (l : List (Step r)) := l.flatMap B.step
def device := B.trail (plan r)

theorem trail_cost (l : List (Step r)) : l.length*w ≤ (B.trail l).length ∧
    (B.trail l).length ≤ l.length*wordCost w := by
  induction l with
  | nil => simp [trail]
  | cons t l ih =>
    have hs := B.gate_length (fst t.2.2) (snd t.2.2) t.1 t.2.1
    rw [show B.trail (t::l) = B.step t ++ B.trail l from rfl,List.length_append,
      List.length_cons,Nat.succ_mul l.length w,Nat.succ_mul l.length (wordCost w),step]
    omega

theorem cost : 4*(r*r)*w ≤ B.device.length ∧ B.device.length ≤ 4*(r*r)*wordCost w := by
  simpa only [device,plan_length] using B.trail_cost (plan r)

theorem trail_run {s : Bits n} {x : Input r k τ} {z : ℤ} {v : Site b → BitVec w}
    (l : List (Step r)) (hl : l.Nodup) (h : B.Ready s x z) (hv : B.Values s v)
    (hz : ∀ u ∈ l, v (site B.hr u) = 0) :
    ∃ t, run (B.trail l) (ket s) = ket t ∧ B.Outside s t ∧
      B.Values t (fun p => if p ∈ l.map (site B.hr) then word p x z w else v p) := by
  induction l generalizing s v with
  | nil =>
    refine ⟨s,rfl,fun _ _ => rfl,?_⟩
    simpa using hv
  | cons u l ih =>
    obtain ⟨hn,hl'⟩ := List.nodup_cons.mp hl
    let p := site B.hr u
    let a := word p x z w
    let s' := write (B.target p) s a
    let v' := Function.update v p a
    have hr : B.Ready s' x z := h.keep (B.output_start _ _ _) (B.output_end _ _ _) a
    have hp : Holds (B.target p) s 0 := by
      have := hv p
      rw [show v p = 0 from hz u (by simp)] at this
      exact this
    have hg : run (B.step u) (ket s) = ket s' :=
      B.gate_run (fst u.2.2) (snd u.2.2) u.1 u.2.1 h hp
    have hz' : ∀ i ∈ l, v' (site B.hr i) = 0 := by
      intro i hi
      have he : site B.hr i ≠ p := fun h' => hn ((site_injective B.hr h') ▸ hi)
      unfold v'
      rw [Function.update_of_ne he,hz i (by simp [hi])]
    obtain ⟨t,ht,ho,hw⟩ := ih hl' hr (hv.record p a) hz'
    refine ⟨t,?_,?_,?_⟩
    · rw [show B.trail (u::l) = B.step u ++ B.trail l from rfl,run_append,hg,ht]
    · intro i hi
      have := hi p
      rw [ho i hi,show s' = write (B.target p) s a from rfl,write,if_neg (by omega)]
    · intro q
      have hh := hw q
      by_cases he : q=p
      · subst q
        simpa [v',a,p] using hh
      · have he' : q ≠ site B.hr u := he
        simpa [v',Function.update_of_ne he,he'] using hh

theorem action {s : Bits n} {x : Input r k τ} {z : ℤ}
    (h : B.Ready s x z) (hz : B.Values s (fun _ => 0)) :
    ∃ t, run B.device (ket s) = ket t ∧ B.Outside s t ∧
      B.Values t (fun p => word p x z w) := by
  obtain ⟨t,ht,ho,hw⟩ := B.trail_run (plan r) (unique _) h hz (fun _ _ => rfl)
  refine ⟨t,ht,ho,?_⟩
  intro p
  by_cases hp : p ∈ (plan r).map (site B.hr)
  · simpa only [if_pos hp] using hw p
  · dsimp only
    rw [zero_else B.hr p hp x z w]
    simpa only [if_neg hp] using hw p

end Board

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Original Alphabet Row Shape
section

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

theorem positive : 1 ≤ S.out := by unfold out; omega
theorem fits : S.raw ≤ S.wires := by unfold wires memory bank inputs; omega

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

theorem length : S.circuit.length ≤ S.raw + 6*S.out + 48*(S.p+1) :=
  program_length _ _ _ _ _ _

end Shape

theorem get_clean (x : Bits m) (i : ℕ) :
    cleanWord x (SignalCopy.loc (Nat.succ_pos m) i) = Field.get x i := by
  unfold cleanWord Field.get
  split
  · rename_i h
    have e : SignalCopy.loc (Nat.succ_pos m) i = left m 1 ⟨i,h⟩ :=
      Fin.ext (min_eq_left (by omega))
    rw [e,join_left]
  · rename_i h
    have e : SignalCopy.loc (Nat.succ_pos m) i = right m 1 0 :=
      Fin.ext (min_eq_right (by omega))
    rw [e,join_right]
    rfl

end FourierSchur.OriginalAlphabet.RowMove

end
end
