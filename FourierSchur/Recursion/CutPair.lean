import FourierSchur.Recursion.CutTemplate

-- Recursive Compiler Cut Pair
section

/-! Repacking two words of the same variable length and recovering their zero tails. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

def twins (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d) :=
  frame i (zeroWord hd i.l x) (zeroWord hd i.l z)
def undo (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d) :=
  restored i (zeroWord hd i.l x) (bound i false) z

theorem keep (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (a : State y i false inv)
    (hx : storesLetters y (headAt n d) (zeroWord hd i.l x)) :
    storesLetters y (xs n d) (zeroWord hd i.l x) := by
  apply retained hd i x a rfl
  intro j hj
  have t := hx j
  rw [zeroWord,dif_pos hj] at t
  exact t

theorem twins_run (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d)
    (hx : AtBits y 0 (twins hd i x z)) (a : State y i false false) :
    storesLetters y (xs n d) (zeroWord hd i.l x) ∧
    storesLetters y (ys n d) (CosetPad.pad (bound i false) z) := by
  unfold twins at hx
  obtain ⟨_,u,w⟩ := read_data hx
  refine ⟨keep hd i x a u,extend_run (rev:=false) (w:=bits d)
    (X:=fromY n d false) a.toView z ?_ a.second⟩
  intro j hj
  change j.val < i.l.val at hj
  have h := w j
  rw [zeroWord,dif_pos hj] at h
  exact ⟨(LabelRank.letter (z ⟨j.val,hj⟩)).isLt,h⟩

theorem undo_run (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d)
    (hx : AtBits y 0 (undo hd i x z)) (a : State y i false true) :
    storesLetters y (xs n d) (zeroWord hd i.l x) ∧
    storesLetters y (ys n d) (zeroWord hd i.l z) := by
  unfold undo at hx
  obtain ⟨_,u,w⟩ := recover_data hx
  refine ⟨keep hd i x a u,?_⟩
  intro j l hl
  rw [ys,extend_cell a.toView a.second j l
    (hl.trans_le (Nat.clog_mono_right 2 (Nat.le_add_right d n))),zeroWord]
  change (if j.val < i.l.val then _ else _) = _
  by_cases hj : j.val < i.l.val
  · rw [if_pos hj,dif_pos hj]
    have t := w j
    have eq := live_crop (k:=i.l.val) (Nat.le_of_lt_succ i.l.isLt) z (j:=j) hj
    exact zeroHigh_nat (small (bound i false) z j).isLt a.fixed t (bits d) l hl |>.trans
      (congrArg (fun r : ℕ => r.testBit l) eq)
  · rw [if_neg hj,dif_neg hj]
    exact fixedWord_run a.fixed 0 _ l hl

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Check
section

/-! Both column arrays come from the tableau in the input register. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

theorem col_fits (hv : v ≤ n) (c : Fin v) : c.val < 2^B n :=
  c.isLt.trans_le (hv.trans ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1<2) (n+1))))

theorem cols_right (hv : v≤n) (i : Item n d v) (a : State y i true false) :
    storesLetters y (ms n d v) (CosetPad.pad (bound i true) i.us) := by
  refine extend_run (rev:=true) (w:=B n) (X:=column n d true) a.toView i.us ?_ a.third
  exact fun j hj => ⟨col_fits hv _,tail_col i a.toView j hj⟩

theorem cols_left (hv : v≤n) (i : Item n d v) (a : State y i false false) :
    storesLetters y (ms n d v) (CosetPad.pad (bound i false) i.ms) := by
  refine extend_run (rev:=false) (w:=B n) (X:=column n d false) a.toView i.ms ?_ a.third
  exact fun j hj => ⟨col_fits hv _,first_col i a.toView j hj⟩

def out (n d v : ℕ) := joinAt (W n) id
  (joinAt (digitLength n d) (interleave (bits d) (xs n d))
    (joinAt (digitLength n (d+n)) (interleave (bits (d+n)) (ys n d))
      (interleave (bits (v+n)) (ms n d v))))

def firstOut (n d : ℕ) := joinAt (W n) id
  (joinAt (B n) (fixedWord (zero n d) n) (interleave (bits d) (xs n d)))
def twinOut (n d : ℕ) := joinAt (W n) id
  (joinAt (wordSize n d)
    (joinAt (B n) (Grid.header n) (interleave (bits d) (xs n d)))
    (joinAt (B n) (Grid.header n) (interleave (bits d) (ys n d))))

theorem front_read (hd : 2≤d) (hv : v≤n) (i : Item n d v) (x : Word i.l.val d)
    (z : Word i.n d) (hx : AtBits y 0 (single hd i x z)) (a : State y i true false) :
    Reads y (out n d v) (before hd i x z) := by
  unfold single at hx
  obtain ⟨u,w⟩ := split_run hd i x z hx a
  exact (reads_seq (read_data hx).1).joined ((digitLetters_write u).joined
    ((digitLetters_write w).joined (digitLetters_write (cols_right hv i a))))

theorem pair_read (hd : 2≤d) (hv : v≤n) (i : Item n d v) (x z : Word i.l.val d)
    (hx : AtBits y 0 (twins hd i x z)) (a : State y i false false) :
    Reads y (out n d v) (after hd i x z) := by
  unfold twins at hx
  obtain ⟨u,w⟩ := twins_run hd i x z hx a
  exact (reads_seq (read_data hx).1).joined ((digitLetters_write u).joined
    ((digitLetters_write w).joined (digitLetters_write (cols_left hv i a))))

theorem whole_read (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d)
    (z : Word i.n d) (hx : AtBits y 0 (back hd i x z)) (a : State y i true true) :
    Reads y (firstOut n d) (whole hd i x z) := by
  unfold back at hx
  have u := merge_run hd i x z hx a
  have eq : i.last.val = n := i.size
  have h : Reads y (fixedWord (zero n d) n) (code i.last) := by
    rw [reads_word (fin_numbered i.last),eq]
    exact fixedWord_run a.fixed n _
  exact (reads_seq (recover_data hx).1).joined (h.joined (digitLetters_write u))

theorem double_read (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d)
    (hx : AtBits y 0 (undo hd i x z)) (a : State y i false true) :
    Reads y (twinOut n d) (double hd i x z) := by
  unfold undo at hx
  obtain ⟨u,w⟩ := undo_run hd i x z hx a
  have t := (recover_data hx).1
  have h : Reads y (Grid.header n) (code i.l) :=
    (reads_word (fin_numbered i.l)).mpr (Grid.header_run i t)
  exact (reads_seq t).joined ((h.joined (digitLetters_write u)).joined
    (h.joined (digitLetters_write w)))

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Core
section

/-! Total Boolean maps with certified input and output ranges. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

abbrev wide (n d v : ℕ) := W n + (digitLength n d + Complement.inputSize n d v)
abbrev short (n d : ℕ) := W n + wordSize n d
abbrev two (n d : ℕ) := W n + pairSize n d

theorem q_ready (n d v : ℕ) : Accepts (finish n d v) (W n) id :=
  fun _ hi => hi.trans_le ((Nat.le_add_right _ _).trans (static_ready n d v).1)

theorem size_pos (hn : 2≤n) (d : ℕ) : 0 < size n d :=
  (Complement.packet_pos hn).trans_le (Nat.le_add_right _ _)

def expand (hn : 2≤n) (d v : ℕ) (rev : Bool) : BinaryMap (size n d) (wide n d v) :=
  ⟨count n d v,program n d v rev false,out n d v,(Complement.packet_pos hn).trans_le (Nat.le_add_right _ _),live n d v rev false,by
    rw [total]
    obtain ⟨s,t,u⟩ := arrays n d v
    exact join_safe (q_ready n d v) (join_safe (interleave_safe s)
      (join_safe (interleave_safe t) (interleave_safe u)))⟩

def shrink (hn : 2≤n) (d v : ℕ) : BinaryMap (size n d) (short n d) :=
  ⟨count n d v,program n d v true true,firstOut n d,(Complement.packet_pos hn).trans_le (Nat.le_add_right _ _),live n d v true true,by
    rw [total]
    exact join_safe (q_ready n d v) (join_safe
      ((fixedWord_safe (zero n d) n (B n)).weaken (static_ready n d v).2)
      (interleave_safe (arrays n d v).1))⟩

def compress (hn : 2≤n) (d v : ℕ) : BinaryMap (size n d) (two n d) :=
  ⟨count n d v,program n d v false true,twinOut n d,(Complement.packet_pos hn).trans_le (Nat.le_add_right _ _),live n d v false true,by
    rw [total]
    obtain ⟨s,t,_⟩ := arrays n d v
    have g := (Grid.header_ready n).weaken
      ((Nat.le_add_right _ _).trans (static_ready n d v).1)
    have u : Available (finish n d v) n (bits d) (ys n d) := fun j hj l hl =>
      t j hj l (hl.trans_le (Nat.clog_mono_right _ (Nat.le_add_right d n)))
    exact join_safe (q_ready n d v) (join_safe (join_safe g (interleave_safe s))
      (join_safe g (interleave_safe u)))⟩

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Cost
section

/-! Charge every row, including the masked arrays even on inverse calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

open Grid (scale)

theorem fee_cost (ha : a≤n+n) : fee n (bits a) ≤ 4*scale n := by
  have t := Nat.mul_le_mul_left 4 (Alternating.payload_limit ha)
  unfold digitLength at t
  rw [fee,Nat.mul_assoc,Nat.mul_comm (bits a)]
  exact t

theorem count_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) : count n d v ≤ 1272*scale n := by
  have hg := Grid.cost hn
  have hs : bill n d ≤ 100*scale n := Alternating.step_limit hn (by omega) (by omega)
  have hx := fee_cost (n:=n) (a:=d) (by omega)
  have hy := fee_cost (n:=n) (a:=d+n) (by omega)
  have hm := fee_cost (n:=n) (a:=v+n) (by omega)
  unfold count
  omega

theorem widths (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    size n d ≤ 7*scale n ∧ wide n d v ≤ 8*scale n ∧ short n d ≤ 7*scale n ∧
    two n d ≤ 9*scale n := by
  have hb : n*B n ≤ scale n := Nat.mul_le_mul_left _
    ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
  have h : B n ≤ scale n := (Nat.le_mul_of_pos_left _ (by omega : 0<n)).trans hb
  have w : W n ≤ 5*scale n := by
    change (n*4+1)*B n ≤ _
    calc
      _ ≤ (5*n)*B n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hb
  have hx := Alternating.payload_limit (n:=n) (d:=d) (by omega)
  have hy := Alternating.payload_limit (n:=n) (d:=d+n) (by omega)
  have hm := Alternating.payload_limit (n:=n) (d:=v+n) (by omega)
  have u : wordSize n d ≤ 2*scale n := by change B n + digitLength n d ≤ _;omega
  have e : pairSize n d = wordSize n d + wordSize n d := rfl
  unfold size wide Complement.inputSize Alternating.post short two
  omega

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Print
section

/-! Binary random access to the remapped query and sorting stages. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

theorem size_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => size (f q) (g q)) :=
  nplus (recordSize_fast.comp hf) (nplus (digitLength_fast hf hg) (digitLength_fast hf hg))

theorem remap_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => remap (f q) (g q)) :=
  BinaryMap.wire_fast (recordSize_fast.comp hf) (size_fast hf hg) (fun {_} h => h)

theorem mask_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => mask (f q) (g q)) :=
  fun {_} h => remap_fast hf hg (Grid.bit_fast hf h)

theorem column_fast (hf : Fast f) (hg : Fast g) (rev : Bool) :
    BinaryBank (fun q => column (f q) (g q) rev) :=
  fun {_} hj {_} hk => remap_fast hf hg (Grid.col_fast hf hg rev hj hk)

theorem zero_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => zero (f q) (g q)) :=
  remap_fast hf hg (recordSize_fast.comp hf)

theorem grid_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => grid (f q) (g q)) := by
  intro j hj
  have r := Grid.circuit_fast hf hg hj
  exact r.fst.pair (r.snd.fst.pair ((remap_fast hf hg r.snd.snd.fst).pair
    (remap_fast hf hg r.snd.snd.snd)))

theorem stop_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => stop (f q) (g q)) :=
  nplus (size_fast hf hg) (Grid.gateCost_fast hf)

theorem lane_fast (hf : Fast f) (rev : Bool) : TableBits (fun q => lane rev (f q)) := by
  intro j hj
  cases rev
  · exact hj
  · exact EffectiveLibraryBinary.nat_sub.comp
      ((EffectiveLibraryBinary.nat_sub.comp (hf.pair (fast_const 1))).pair hj)

theorem head_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => headAt (f q) (g q)) :=
  wordAt_fast (recordSize_fast.comp hf) (index_fast.comp hg)
theorem tail_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => tailAt (f q) (g q)) :=
  wordAt_fast (nplus (recordSize_fast.comp hf) (digitLength_fast hf hg)) (index_fast.comp hg)

theorem read_fast (hf : Fast f) (hg : Fast g) (inv : Bool) :
    BinaryBank (fun q => readAt (f q) (g q) inv) :=
  fun {_} hj => tail_fast hf hg (lane_fast hf inv hj)
theorem pattern_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => pattern (mask (f q) (g q))) :=
  fun {_} hj {_} _ => mask_fast hf hg hj
theorem bill_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => bill (f q) (g q)) :=
  stableCost_fast hf (fast_const 1) (index_fast.comp hg)
theorem start_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => start (f q) (g q)) :=
  nplus (stop_fast hf hg) (bill_fast hf hg)

theorem jobs_fast (hf : Fast f) (hg : Fast g) (inv : Bool) :
    TableRows (fun q => jobs (f q) (g q) inv) :=
  fun {_} h => stableRows_fast (stop_fast hf hg) hf (fast_const 1) (index_fast.comp hg)
    (pattern_fast hf hg) (read_fast hf hg inv) h

theorem shifted_fast (hf : Fast f) (hg : Fast g) (inv : Bool) :
    BinaryBank (fun q => shifted (f q) (g q) inv) :=
  fun {_} hj => stableBank_fast (stop_fast hf hg) hf (fast_const 1) (index_fast.comp hg)
    (pattern_fast hf hg) (read_fast hf hg inv) (lane_fast hf inv hj)

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Wires
section

/-! Uniform generation of the live/dead selectors and their exact concatenation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open _root_.FourierSchur.RecursiveCompiler.Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

theorem fee_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => fee (f q) (g q)) :=
  nprod (nprod (fast_const 4) hg) hf

theorem startY_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => startY (f q) (g q)) :=
  nplus (start_fast hf hg) (fee_fast hf (index_fast.comp hg))
theorem startM_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => startM (f q) (g q)) :=
  nplus (startY_fast hf hg) (fee_fast hf (index_fast.comp (nplus hg hf)))

theorem extend_fast {p₀ : ℕ → ℕ} (hp : Fast p₀) (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Fast l)
    (rev inv : Bool) (hs : BinaryBank S) :
    TableRows (fun q => extend (p₀ q) (f q) (g q) (u q) (l q) rev inv (S q)) := by
  have A : BinaryBank (fun q => expandBank (f q) (g q) (u q) (l q) (S q)) :=
    fun {_} hj => zeroHigh_fast (zero_fast hf hg) hl (hs hj)
  have D : BinaryBank (fun q => blanks (f q) (g q) (u q) inv) := by
    intro j hj
    cases inv
    · exact fixedWord_fast (zero_fast hf hg) (nplus hu hj)
    · exact fixedWord_fast (zero_fast hf hg) (fast_const 0)
  have t : TableBits (fun q => test (f q) (g q) rev) :=
    fun {_} hj => mask_fast hf hg (lane_fast hf rev hj)
  cases rev
  · exact fun {_} hi => mux_fast hp (index_fast.comp (nplus hu hf)) t A D hi
  · exact fun {_} hi => mux_fast hp (index_fast.comp (nplus hu hf)) t D A hi

theorem selectX_fast (hf : Fast f) (hg : Fast g) (rev inv : Bool) :
    TableRows (fun q => selectX (f q) (g q) rev inv) := by
  have t : BinaryBank (fun q => fill (f q) (g q) rev inv) := by
    by_cases e : (rev && inv) = true
    · simp only [fill,e,if_true]; exact shifted_fast hf hg true
    · simp only [fill,if_neg e]; exact fun {_} _ => fixedWord_fast (zero_fast hf hg) (fast_const 0)
  exact fun {_} hi => mux_fast (start_fast hf hg) (index_fast.comp hg) (mask_fast hf hg) (head_fast hf hg) t hi

theorem selectY_fast (hf : Fast f) (hg : Fast g) (rev inv : Bool) :
    TableRows (fun q => selectY (f q) (g q) rev inv) := by
  have t : BinaryBank (fun q => fromY (f q) (g q) rev) := by
    cases rev
    · exact tail_fast hf hg
    · exact shifted_fast hf hg false
  exact fun {_} hi => extend_fast (startY_fast hf hg) hf hg hg (index_fast.comp hg) rev inv t hi

theorem selectM_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) (rev : Bool) :
    TableRows (fun q => selectM (f q) (g q) (u q) rev) :=
  fun {_} hi => extend_fast (startM_fast hf hg) hf hg hu (RowRecursionPrint.bits_fast hf) rev false
    (column_fast hf hg rev) hi

theorem count_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun q => count (f q) (g q) (u q)) :=
  nplus (Grid.gateCost_fast hf) (nplus (bill_fast hf hg) (nplus (fee_fast hf (index_fast.comp hg))
    (nplus (fee_fast hf (index_fast.comp (nplus hg hf)))
      (fee_fast hf (index_fast.comp (nplus hu hf))))))

theorem program_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) (rev inv : Bool) :
    TableRows (fun q => program (f q) (g q) (u q) rev inv) :=
  fun {_} hi => concat_fast (Grid.gateCost_fast hf) (grid_fast hf hg)
    (concat_fast (bill_fast hf hg) (jobs_fast hf hg inv)
      (concat_fast (fee_fast hf (index_fast.comp hg)) (selectX_fast hf hg rev inv)
        (concat_fast (fee_fast hf (index_fast.comp (nplus hg hf)))
          (selectY_fast hf hg rev inv) (selectM_fast hf hg hu rev)))) hi

end FourierSchur.RecursiveCompiler.CutWords

end
end
