import FourierSchur.Recursion.SwapQ

-- Recursive Compiler Swap Core
section

/-! Keep all three spectator blocks contiguous. Only the last
Fourier record is replaced. The arithmetic offset is explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join)
open InteractionLayerNext.Order (wordSize)
open RecursiveTransform.Front (span)

abbrev tall (n d : ℕ) := n*Top.stride n d
abbrev size (n d : ℕ) := wordSize n d + span n d
abbrev full (n d : ℕ) := W n+size n d
def atPacket (p n d : ℕ) := p+wordSize n d+bits n+tall n d

def body (n d : ℕ) (u : Bits (wordSize n d)) (l : Bits (bits n))
    (r : Bits (tall n d)) (q : Bits (W n)) : Bits (size n d) :=
  join u (join l (join r q))

def keep (p n d : ℕ) (A : ℕ → ℕ) :=
  joinAt (wordSize n d) (fun j => p+j)
    (joinAt (bits n) (fun j => p+wordSize n d+j)
      (joinAt (tall n d) (fun j => p+wordSize n d+bits n+j) A))

theorem fits (p n d : ℕ) : atPacket p n d+W n = p+size n d := by
  change p+wordSize n d+bits n+tall n d+W n=p+(wordSize n d+(bits n+(tall n d+W n)))
  omega

theorem keep_safe {A : ℕ → ℕ} (hp : p+size n d ≤ m) (ha : Accepts m (W n) A) :
    Accepts m (size n d) (keep p n d A) := by
  rw [← fits] at hp
  unfold atPacket at hp
  exact join_safe (fun _ hj => by simp only [tall,Top.stride,bits] at *;omega) (join_safe (fun _ hj => by simp only [tall,Top.stride,bits] at *;omega)
    (join_safe (fun _ hj => by simp only [tall,Top.stride,bits] at *;omega) ha))

variable {x : Bits (wordSize n d)} {l : Bits (bits n)} {r : Bits (tall n d)} {q s : Bits (W n)}

theorem body_read (hx : AtBits y p (body n d x l r q)) :
    AtBits y (atPacket p n d) q := (at_join.mp (at_join.mp (at_join.mp hx).2).2).2

theorem kept {A : ℕ → ℕ} (hx : AtBits y p (body n d x l r q)) (ha : Reads y A s) :
    Reads y (keep p n d A) (body n d x l r s) := by
  obtain ⟨e,t⟩ := at_join.mp hx
  obtain ⟨j,g⟩ := at_join.mp t
  exact (reads_at e).joined ((reads_at j).joined ((reads_at (at_join.mp g).1).joined ha))

theorem width_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => wordSize (f q) (g q)) :=
  nplus (bits_fast hf) (nprod hf (RowRecursionPrint.digit_fast hg))
theorem tall_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => tall (f q) (g q)) :=
  nprod hf (Top.stride_fast hf hg)
theorem size_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => size (f q) (g q)) :=
  nplus (width_fast hf hg) (nplus (bits_fast hf) (nplus (tall_fast hf hg) (recordSize_fast.comp hf)))
theorem full_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => full (f q) (g q)) :=
  nplus (recordSize_fast.comp hf) (size_fast hf hg)
theorem atPacket_fast (hu : Fast u) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => atPacket (u q) (f q) (g q)) :=
  nplus (nplus (nplus hu (width_fast hf hg)) (bits_fast hf)) (tall_fast hf hg)

theorem keep_fast {A : ℕ → ℕ → ℕ} (hu : Fast u) (hf : Fast f) (hg : Fast g) (ha : TableBits A) :
    TableBits (fun q => keep (u q) (f q) (g q) (A q)) := by
  have w := width_fast hf hg
  have b := bits_fast hf
  intro i hi
  exact joinAt_fast w (A:=fun q j => u q+j) (fun {_} hj => nplus hu hj)
    (joinAt_fast b (A:=fun q j => u q+wordSize (f q) (g q)+j)
      (fun {_} hj => nplus (nplus hu w) hj)
      (joinAt_fast (tall_fast hf hg) (A:=fun q j => u q+wordSize (f q) (g q)+bits (f q)+j)
        (fun {_} hj => nplus (nplus (nplus hu w) b) hj) ha)) hi

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Body
section

/-! A physical packet at a nonzero offset, with arbitrary contents
in each of the carried registers. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join ket)
open InteractionLayerNext.Order (wordSize)
variable {X : Bits (wordSize n d)} {L : Bits (bits n)} {R : Bits (tall n d)}

def fromC (x : Key n d v) (X : Bits (wordSize n d)) (L : Bits (bits n)) (R : Bits (tall n d)) :=
  join x.1.copyQ (body n d X L R (canonical x))
def toQ (x : Key n d v) (X : Bits (wordSize n d)) (L : Bits (bits n)) (R : Bits (tall n d)) :=
  body n d X L R (original x)

def port (p n d j : ℕ) := atPacket p n d+j
def takeQ (n d j : ℕ) := port 0 n d (qTaps n j)
def readT (n d z j l : ℕ) := port (W n) n d (route n z j l)

theorem port_ready (p n d : ℕ) : Accepts (p+size n d) (W n) (port p n d) :=
  fun _ hj => (Nat.add_lt_add_left hj _).trans_eq (fits p n d)
theorem port_zero (n d : ℕ) : Accepts (size n d) (W n) (port 0 n d) := by
  simpa only [Nat.zero_add] using port_ready 0 n d
theorem takeQ_ready (n d : ℕ) : Accepts (size n d) (W n) (takeQ n d) :=
  fun i hi => port_zero n d _ (Top.q_ready n i hi)
theorem readT_ready (n d : ℕ) (hz : k<4) :
    Available (full n d) n (bits n) (readT n d k) :=
  fun i hi j hj => port_ready (W n) n d _ (Top.route_safe n hz i hi j hj)

theorem takeQ_run (x : Key n d v) (hx : AtBits y 0 (toQ x X L R)) :
    Reads y (takeQ n d) x.1.copyQ := by
  have h : AtBits (y ∘ port 0 n d) 0 (original x) := by
    intro j
    rw [Nat.zero_add]
    exact body_read hx j
  exact copy x h

theorem parts (x : Key n d v) (hx : AtBits y 0 (fromC x X L R)) :
    AtBits y 0 x.1.copyQ ∧ AtBits y (W n) (body n d X L R (canonical x)) := by
  have h := at_join.mp hx
  rwa [Nat.zero_add] at h

theorem track (x : Key n d v) (hx : AtBits y 0 (fromC x X L R)) (z : Fin 4) (j : Fin n) :
    Encodes y (bits n) (readT n d z.val j.val) (field (withC x) j z).val := by
  have h : AtBits (y ∘ port (W n) n d) 0 (canonical x) := by
    intro l
    rw [Nat.zero_add]
    exact body_read (parts x hx).2 l
  exact Top.track (page x x.1.L.C) h z j

theorem port_fast (hu : Fast u) (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => port (u q) (f q) (g q)) :=
  fun {_} hj => nplus (atPacket_fast hu hf hg) hj

theorem takeQ_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => takeQ (f q) (g q)) :=
  fun {_} hj => port_fast (fast_const 0) hf hg (Top.q_fast hf hj)
theorem readT_fast (hf : Fast f) (hg : Fast g) (z : ℕ) :
    BinaryBank (fun q => readT (f q) (g q) z) :=
  fun {_} hi {_} hj => port_fast (recordSize_fast.comp hf) hf hg (Top.route_fast hf z hi hj)

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Load
section

/-! The inverse computes exactly the missing canonical packet from
the observed pair. The Q fanout shares the input of that computation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join ket)
open InteractionLayerNext.Order (wordSize)
variable {X : Bits (wordSize n d)} {L : Bits (bits n)} {R : Bits (tall n d)}

def undoRows (hn : 1≤n) (d : ℕ) := (rebuild hn d).pushRows (size n d) (port 0 n d)
def undoWires (hn : 1≤n) (d : ℕ) := joinAt (W n) (takeQ n d)
  (keep 0 n d ((rebuild hn d).pushOut (size n d) (port 0 n d)))

theorem undo_ready (hn : 1≤n) (d : ℕ) :
    Accepts (size n d+Top.fee n) (full n d) (undoWires hn d) := by
  exact join_safe ((takeQ_ready n d).weaken (Nat.le_add_right _ _))
    (keep_safe (by rw [Nat.zero_add];exact Nat.le_add_right _ _)
      ((rebuild hn d).push_ready (port_zero n d)))

def undo (hn : 1≤n) (d : ℕ) : BinaryMap (size n d) (full n d) :=
  ⟨Top.fee n,undoRows hn d,undoWires hn d,(Frames.pos hn).trans_le (Nat.le_add_right _ _),
    (rebuild hn d).push_safe (port_zero n d),undo_ready hn d⟩

theorem undo_run (hn : 1≤n) (h : n=d*v) (hd : d≤n) (hv : v≤n) (x : Key n d v) :
    ComputesBits (undo hn d) (toQ x X L R) (fromC x X L R) := by
  intro y hx hr
  have u : Reads y (port 0 n d) (original x) := body_read hx
  have b := BinaryMap.push_run (z:=size n d) (rebuild_run hn h hd hv x) u hr
  exact (takeQ_run x hx).joined (kept hx b)

theorem undoRows_fast (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    TableRows (fun q => undoRows (hn q) (g q)) := by
  intro i hi
  exact BinaryMap.pushRows_fast (F:=fun q => rebuild (hn q) (g q))
    (recordSize_fast.comp hf) (size_fast hf hg) (port_fast (fast_const 0) hf hg) (jobs_fast hf hg) hi

theorem undoWires_fast (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    TableBits (fun q => undoWires (hn q) (g q)) := by
  intro i hi
  exact joinAt_fast (recordSize_fast.comp hf) (takeQ_fast hf hg)
    (keep_fast (fast_const 0) hf hg (BinaryMap.pushOut_fast (F:=fun q => rebuild (hn q) (g q))
      (recordSize_fast.comp hf) (size_fast hf hg) (port_fast (fast_const 0) hf hg)
      (result_fast hf))) hi

theorem undo_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    BinaryPrinted (fun q => undo (hn q) (g q)) :=
  ⟨Top.fee_fast hf,fun {_} hi => undoRows_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
      (fun z => hn z.unpair.1) hi,
    fun {_} hi => undoWires_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
      (fun z => hn z.unpair.1) hi⟩

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Send
section

/-! Forward Boolean map. Every output bit is a wire of the input.
The zero NAND cost here does not omit the later reversible copying
and the removal of the source by the inverse map. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join ket)
open InteractionLayerNext.Order (wordSize)
variable {X : Bits (wordSize n d)} {L : Bits (bits n)} {R : Bits (tall n d)}

def splice (n d : ℕ) := taps n (Grid.header n) (readT n d 0) (readT n d 1)
  (route n 2) (route n 3)
def out (n d : ℕ) := keep (W n) n d (splice n d)

theorem out_safe (n d : ℕ) : Accepts (full n d) (size n d) (out n d) := by
  have u : W n ≤ full n d := Nat.le_add_right _ _
  exact keep_safe le_rfl (Top.taps_safe ((Grid.header_ready n).weaken u)
    (readT_ready n d (by decide : 0<4)) (readT_ready n d (by decide : 1<4))
    (lift_bank (Top.route_safe n (by decide : 2<4)) u)
    (lift_bank (Top.route_safe n (by decide : 3<4)) u))

theorem positive (hn : 1≤n) (d : ℕ) : 0<size n d :=
  (Frames.pos hn).trans_le ((Nat.le_add_left _ _).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))

def send (hn : 1≤n) (d : ℕ) : BinaryMap (full n d) (size n d) :=
  ⟨0,fun _ => fixedStep false,out n d,positive hn d,fun _ h => by omega,out_safe n d⟩

theorem send_run (hn : 1≤n) (x : Key n d v) :
    ComputesBits (send hn d) (fromC x X L R) (toQ x X L R) := by
  intro y hx _
  obtain ⟨hq,hb⟩ := parts x hx
  apply kept (A:=splice n d) hb
  refine Top.taps_read (page x x.1.Q) (Grid.header_run x.1 hq) ?_ ?_ ?_ ?_
  · intro j
    erw [(agree x j).1]
    exact track x hx 0 j
  · intro j
    erw [(agree x j).2.1]
    exact track x hx 1 j
  · intro j
    erw [(agree x j).2.2.1]
    exact Grid.field_run x.1 hq j 2
  · intro j
    erw [(agree x j).2.2.2.1]
    exact Grid.field_run x.1 hq j 3

theorem out_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => out (f q) (g q)) :=
  fun {_} hi => keep_fast (recordSize_fast.comp hf) hf hg
    (Top.taps_fast hf (Top.header_fast hf) (readT_fast hf hg 0) (readT_fast hf hg 1)
      (Top.route_fast hf 2) (Top.route_fast hf 3)) hi

theorem send_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    BinaryPrinted (fun q => send (hn q) (g q)) :=
  ⟨fast_const 0,fun {_} _ => fast_fixed (fast_const false),
    fun {_} hi => out_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst) hi⟩

end FourierSchur.RecursiveCompiler.Exchange

end
end
