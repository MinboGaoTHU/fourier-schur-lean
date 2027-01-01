import FourierSchur.Recursion.ReadRows
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Recursion.TopLabel

-- Recursive Compiler Basic Path
section

/-! Feed the original Q fields to the membership and order program
without first materializing a second packet. The virtual relabeling
fixes every computed gate and leaves P readable. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}

def qTaps (n : ℕ) := taps n (Grid.header n) (route n 2) (route n 3) (route n 2) (route n 3)
def wire (n : ℕ) := BinaryMap.wire (W n) (W n) (qTaps n)
def prepare (n d j : ℕ) := BinaryMap.wireStep (W n) (W n) (qTaps n) (Grid.circuit n d j)

theorem q_ready (n : ℕ) : Accepts (W n) (W n) (qTaps n) :=
  taps_safe (Grid.header_ready n) (route_safe n (by decide : 2<4)) (route_safe n (by decide : 3<4))
    (route_safe n (by decide : 2<4)) (route_safe n (by decide : 3<4))

theorem q_run (i : Item n d v) (hx : AtBits y 0 i.input) : Reads y (qTaps n) i.copyQ := by
  let q : GateBounds.Pairs n := ⟨i.l,i.r,i.P,i.Q⟩
  have a := track q hx 2
  have b := track q hx 3
  apply taps_read (q:=⟨i.l,i.r,i.Q,i.Q⟩) (source q hx 0)
  · intro j
    erw [(RectCreate.q_fields i j).1]
    exact a j
  · intro j
    erw [(RectCreate.q_fields i j).2.1]
    exact b j
  · intro j
    erw [(RectCreate.q_fields i j).2.2.1]
    exact a j
  · intro j
    erw [(RectCreate.q_fields i j).2.2.2]
    exact b j

theorem wire_ready (n k : ℕ) : Accepts (W n+k) (W n+k) (wire n) :=
  BinaryMap.wire_safe (q_ready n) k

theorem fixed (h : W n≤k) : wire n k = k := by
  rw [wire,BinaryMap.wire,if_neg (not_lt.mpr h),Nat.add_sub_of_le h]

theorem prepare_safe (n d : ℕ) : Live (W n) (Grid.gateCost n) (prepare n d) := by
  intro j hj hh
  obtain ⟨a,b⟩ := Grid.circuit_safe n d j hj hh
  exact ⟨wire_ready n j _ a,wire_ready n j _ b⟩

theorem prepare_run (i : Item n d v) (hx : AtBits y 0 i.input)
    (hr : Runs (W n) (Grid.gateCost n) (prepare n d) y) :
    AtBits (y ∘ wire n) 0 i.copyQ ∧
    Runs (W n) (Grid.gateCost n) (Grid.circuit n d) (y ∘ wire n) := by
  constructor
  · intro j
    change y (wire n (0+j.val)) = _
    rw [Nat.zero_add,wire,BinaryMap.wire,if_pos j.isLt]
    exact q_run i hx j
  · intro j hj
    rw [Function.comp_apply,fixed (Nat.le_add_right _ _)]
    exact hr j hj

theorem q_fast (hf : Fast f) : TableBits (fun q => qTaps (f q)) :=
  fun {_} hj => taps_fast hf (header_fast hf) (route_fast hf 2) (route_fast hf 3)
    (route_fast hf 2) (route_fast hf 3) hj

theorem wire_fast (hf : Fast f) : TableBits (fun q => wire (f q)) :=
  fun {_} hi => BinaryMap.wire_fast (recordSize_fast.comp hf) (recordSize_fast.comp hf) (q_fast hf) hi

theorem prepare_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => prepare (f q) (g q)) := by
  intro j hj
  have t := Grid.circuit_fast hf hg hj
  exact t.fst.pair (t.snd.fst.pair ((wire_fast hf t.snd.snd.fst).pair (wire_fast hf t.snd.snd.snd)))

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Emit Rows
section

/-! Bank of independent selectors used in both directions. Each gate
is billed once, and the exact same addresses drive the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
variable {x z : DataBank} {c : ℕ → ℕ}
variable {A B : ℕ → DataBank} {R : ℕ → ℕ → ℕ}

def units (n : ℕ) := 4*bits n
def cost (n : ℕ) := units n*n
def atRow (p n j : ℕ) := p+units n*j
def choose (p n : ℕ) (c : ℕ → ℕ) (x z : DataBank) :=
  tile (units n) (fun j => moveRows (atRow p n j) (c j) (x j) (z j))
def picked (p n j : ℕ) := moved (atRow p n j)

theorem choose_safe (hc : Accepts p n c)
    (ha : Available p n (bits n) x) (hb : Available p n (bits n) z) :
    Live p (cost n) (choose p n c x z) := by
  apply tile_safe
  intro j hj
  exact move_safe ((ha j hj).weaken (Nat.le_add_right _ _))
    ((hb j hj).weaken (Nat.le_add_right _ _)) ((hc j hj).trans_le (Nat.le_add_right _ _))

theorem picked_ready (p n : ℕ) : Available (p+cost n) n (bits n) (picked p n) := by
  intro j hj
  refine (moved_before _ _).weaken ?_
  change p+units n*j+units n ≤ p+units n*n
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _

theorem picked_run (h : Runs p (cost n) (choose p n c x z) y) (j : Fin n)
    (ha : Encodes y (bits n) (x j.val) m) (hb : Encodes y (bits n) (z j.val) k) :
    Encodes y (bits n) (picked p n j.val) (if y (c j.val) then m else k) :=
  move_result (tile_run h _ j.isLt) ha hb

theorem units_fast (hf : Fast f) : Fast (fun q => units (f q)) :=
  nprod (fast_const 4) (bits_fast hf)
theorem cost_fast (hf : Fast f) : Fast (fun q => cost (f q)) :=
  nprod (units_fast hf) hf

theorem choose_fast (hu : Fast u) (hf : Fast f) (hc : TableBits R)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    TableRows (fun q => choose (u q) (f q) (R q) (A q) (B q)) := by
  intro i hi
  apply tile_fast (f:=fun q j => moveRows (atRow (u q) (f q) j) (R q j) (A q j) (B q j))
    (units_fast hf) hi
  intro j k hj hk
  exact move_fast (nplus hu (nprod (units_fast hf) hj)) (hc hj) (ha hj) (hb hj) hk

theorem picked_fast (hu : Fast u) (hf : Fast f) :
    BinaryBank (fun q => picked (u q) (f q)) :=
  fun {_} hj {_} hk => moved_fast (nplus hu (nprod (units_fast hf) hj)) hk

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Emit Bits
section

/-! Merge the initial P cells with the complementary coordinates.
Select the two tracks independently with the same live bits. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}

def start (n : ℕ) := W n+Grid.gateCost n
def next (n : ℕ) := start n+cost n
def finish (n : ℕ) := next n+cost n
def flag (n j : ℕ) := wire n (Grid.liveAt n j)
def rowAt (n d j b : ℕ) := wire n (Grid.row n d false j b)
def colAt (n d j b : ℕ) := wire n (Grid.col n d false j b)

def fee (n : ℕ) := Grid.gateCost n+(cost n+cost n)
def emit (n d : ℕ) := concatAt (Grid.gateCost n) (prepare n d)
  (concatAt (cost n)
    (choose (start n) n (flag n) (route n 0) (rowAt n d))
    (choose (next n) n (flag n) (route n 1) (colAt n d)))

theorem room (n : ℕ) : W n+2 ≤ Grid.boundary n ∧ Grid.boundary n ≤ start n ∧ start n≤next n := by
  refine ⟨Nat.le_add_right _ _,?_,Nat.le_add_right _ _⟩
  unfold Grid.boundary Grid.beginAt start Grid.gateCost Grid.fee
  omega

theorem flag_ready (n : ℕ) : Accepts (start n) n (flag n) :=
  fun _ hj => wire_ready n _ _ ((Grid.live_ready hj).trans_le (room n).2.1)

theorem emit_safe (n d : ℕ) : Live (W n) (fee n) (emit n d) := by
  obtain ⟨a,b,c⟩ := room n
  have r : W n≤start n := (Nat.le_add_right _ 2).trans (a.trans b)
  obtain ⟨x,z⟩ := Grid.ranges n d false
  refine concat_safe (prepare_safe n d) (concat_safe ?_ ?_)
  · exact choose_safe (flag_ready n) (lift_bank (route_safe n (by decide : 0<4)) r)
      (fun i hi j hj => wire_ready n _ _ (z i hi j hj))
  · exact choose_safe ((flag_ready n).weaken c) (lift_bank (route_safe n (by decide : 1<4)) (r.trans c))
      (fun i hi j hj => (wire_ready n _ _ (x i hi j hj)).trans_le c)

theorem active (i : Item n d v) (hx : AtBits y 0 i.input)
    (hr : Runs (W n) (Grid.gateCost n) (prepare n d) y) :
    FixedPair y (W n) ∧ ∀ j : Fin n, y (flag n j.val) = decide (j.val < i.l.val) := by
  obtain ⟨u,t⟩ := prepare_run i hx hr
  have l := (concat_run t).1
  have a := firstPair_run (concat_run l).1
  refine ⟨⟨?_,?_⟩,fun j => Grid.live_run i u a (concat_run (concat_run l).2).1 j⟩
  · simpa only [Function.comp_apply,fixed (le_refl (W n))] using a.1
  · simpa only [Function.comp_apply,fixed (Nat.le_add_right (W n) 1)] using a.2

theorem chosen (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v) (hx : AtBits y 0 i.input)
    (hr : Runs (W n) (fee n) (emit n d) y) (j : Fin n) :
    Encodes y (bits n) (picked (start n) n j.val) (field (complete i) j 2).val ∧
    Encodes y (bits n) (picked (next n) n j.val) (field (complete i) j 3).val := by
  obtain ⟨a,b⟩ := concat_run hr
  obtain ⟨s,t⟩ := concat_run b
  obtain ⟨u,z⟩ := prepare_run i hx a
  have q := (active i hx a).2 j
  obtain ⟨r,l⟩ := Grid.coordinates h hd hv i u z false j
  let x : GateBounds.Pairs n := ⟨i.l,i.r,i.P,i.Q⟩
  have f := picked_run s j (track x hx 0 j) (k:=(RectWire.order i j).2.val) l
  have g := picked_run t j (track x hx 1 j) (k:=(RectWire.order i j).1.val) r
  simp only [q,decide_eq_true_eq] at f g
  rw [(tail i j).1,(tail i j).2]
  exact ⟨f,g⟩

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Emit Print
section

/-! The forward rule maps the input Fourier packet to Q and the
entire packed upper label, including the length and sorted contents. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open RecursiveTransform.Front (target span)

abbrev dest (n d : ℕ) := W n+span n d
def out (n d v : ℕ) :=
  joinAt (W n) (qTaps n) (label n d v (picked (start n) n) (picked (next n) n))

theorem out_safe (n d v : ℕ) : Accepts (W n+fee n) (dest n d) (out n d v) := by
  obtain ⟨a,b,c⟩ := room n
  have k : W n+fee n = next n+cost n := by unfold next start fee;omega
  rw [k]
  have h := (a.trans b).trans (c.trans (Nat.le_add_right _ (cost n)))
  exact join_safe ((q_ready n).weaken ((Nat.le_add_right _ 2).trans h))
    (label_safe h d v (lift_bank (picked_ready (start n) n) (Nat.le_add_right _ _))
      (picked_ready _ _))

def forward (n d v : ℕ) : WireRule (W n) (dest n d) (fee n) :=
  ⟨emit n d,out n d v,emit_safe n d,out_safe n d v⟩

def launch (i : Item n d v) := NandCompiler.join i.copyQ (i.first ∘ target n d)

theorem forward_run (h : n=d*v) (hd : d≤n) (hv : v≤n) (i : Item n d v) :
    (forward n d v).Maps i.input (launch i) := by
  intro y hx hr
  have a := (active i hx (concat_run (show Runs (W n) (fee n) (emit n d) y from hr)).1).1
  have b := chosen (h.trans (Nat.mul_comm d v)) hd hv i hx hr
  exact (q_run i hx).joined (label_read h i a (fun j => (b j).1) (fun j => (b j).2))

theorem start_fast (hf : Fast f) : Fast (fun q => start (f q)) :=
  nplus (recordSize_fast.comp hf) (Grid.gateCost_fast hf)
theorem next_fast (hf : Fast f) : Fast (fun q => next (f q)) :=
  nplus (start_fast hf) (cost_fast hf)
theorem fee_fast (hf : Fast f) : Fast (fun q => fee (f q)) :=
  nplus (Grid.gateCost_fast hf) (nplus (cost_fast hf) (cost_fast hf))
theorem dest_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => dest (f q) (g q)) := by
  have w := recordSize_fast.comp hf
  exact nplus w (nplus (bits_fast hf) (nplus (nprod hf (stride_fast hf hg)) w))

theorem flag_fast (hf : Fast f) : TableBits (fun q => flag (f q)) :=
  fun {_} hi => wire_fast hf (Grid.bit_fast hf hi)
theorem rowAt_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => rowAt (f q) (g q)) :=
  fun {_} hi {_} hj => wire_fast hf (Grid.row_fast hf hg false hi hj)
theorem colAt_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => colAt (f q) (g q)) :=
  fun {_} hi {_} hj => wire_fast hf (Grid.col_fast hf hg false hi hj)

theorem emit_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => emit (f q) (g q)) := by
  intro j hj
  exact concat_fast (Grid.gateCost_fast hf) (prepare_fast hf hg)
    (fun {_} hi => concat_fast (cost_fast hf)
      (choose_fast (start_fast hf) hf (flag_fast hf) (route_fast hf 0) (rowAt_fast hf hg))
      (choose_fast (next_fast hf) hf (flag_fast hf) (route_fast hf 1) (colAt_fast hf hg)) hi) hj

theorem out_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    TableBits (fun q => out (f q) (g q) (u q)) :=
  fun {_} hj => joinAt_fast (recordSize_fast.comp hf) (q_fast hf)
    (label_fast hf hg hu (picked_fast (start_fast hf) hf) (picked_fast (next_fast hf) hf)) hj

theorem forward_print (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    WireRule.Printed (fun q => forward (f q) (g q) (u q)) :=
  ⟨fun {_} hj => emit_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst) hj,
    fun {_} hj => out_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
      (hu.comp TMPair.unpair.fst) hj⟩

end FourierSchur.RecursiveCompiler.Top

end
end
