import FourierSchur.AlphabetCircuits.ClockFan

-- Original Alphabet Clock Stamped
section

/-! No command bits are assumed on the data input. The complete selected control
is computed internally, including the empty flag set by the row's own length. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open PulseAddress.Bank (All.Position All.address)
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Active

def stamp (v : Header (ticks c)) (b : Fin g → Planes r (2*c)) (x : Rows g K D r c) :
    Rows g K D r c :=
  fun j => { x j with control := ((decide ((x j).n = 0),v), b j) }

theorem actual (v : Header (ticks c)) (b : Fin g → Planes r (2*c)) (x : Rows g K D r c)
    (j : Fin g) : (stamp v b x j).actual := rfl

theorem same_data (v : Header (ticks c)) (b : Fin g → Planes r (2*c)) (x : Rows g K D r c)
    (N B q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    tailState N B q hu hp (stamp v b x) = tailState N B q hu hp x := rfl

theorem stamped (Z : Request → ℤ) (B q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u)
    (hg : 1 ≤ g) (i : Fin n) (V : Circuit (m+n*span c)) (F : Circuit (N+1))
    (z : Bits (n*span c)) (v : Header c) (b : Fin g → Planes r (2*c))
    (h : read (rows n (span c)) z i = code v)
    (X : Space (m+n*span c)) (x : Space m) (hv : run V X = slot (flat m (n*span c)) z x)
    (y w : Rows g K D r c) (v' : Header (ticks c)) (he : lift v = v') :
    let t := input m n g r c b X
    let C := runAt Z m n g K D u r B q c hg i V F
    let P : Circuit (g*rowSize K D u r B q c N) := batch Z g K D u r B q c F
    ‖run C (attach t (tailState N B q hu hp y)) - attach t (tailState N B q hu hp w)‖ =
      ‖t‖ * ‖run P (rowState N B q hu hp (stamp v' b y)) -
        rowState N B q hu hp (stamp v' b w)‖ := by
  subst v'
  have e := applied Z B q hu hp hg i V F z v b h X x hv
    (stamp (lift v) b y) (stamp (lift v) b w) (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)
  rw [same_data,same_data] at e
  exact e

end Active
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Quarter
section

/-! A quarter-turn on the output of a predicate, followed by its actual adjoint. The only entries introduced are 0, 1 and i. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

open SmallEraseTM
def turnI (i : Fin n) := DyadicFlag.signGate i true Complex.I Complex.norm_I

def localI : UnitaryOn 1 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Bits 1 =>
    if j 0 = true then Control.scalar Complex.I Complex.norm_I else LinearIsometryEquiv.refl ℂ ℂ)

theorem entryI (x y : Bits 1) :
    entry 1 localI x y = if x = y then (if x 0 then Complex.I else 1) else 0 := by
  change (if x 0 = true then Control.scalar Complex.I _ else LinearIsometryEquiv.refl ℂ ℂ)
    ((EuclideanSpace.single y 1 : Space 1) x) = _
  simp only [PiLp.single_apply]
  split_ifs <;> simp [Control.scalar]

theorem printI : Printed localI := by
  apply matrix_printer (fun _ => localI) (Small.of_fast (fast_id (α:=Ix)))
  intro x y
  have h₀ := @printable_exact Ix _ _ Exact.zero
  have h₁ := @printable_exact Ix _ _ Exact.one
  simp only [entryI]
  split
  · split
    · exact ⟨h₀,h₁⟩
    · exact ⟨h₁,h₀⟩
  · exact ⟨h₀,h₀⟩

theorem recordI (i : Fin n) (A : Numerators 1) (h : Accurate localI A p) :
    Describes p (turnI i) (recordOne i.val A) := by
  have hw : TMParse.wire (turnI i) 0 = i.val := by
    change (BinaryQFT.localLayout (BinaryQFT.oneWire i) (.inl 0)).val = _
    rw [BinaryQFT.layout_active]
    rfl
  refine ⟨A,h,?_⟩
  rw [TMMatrix.record_eq (turnI i) A,(TMParse.one_heading (turnI i) rfl).1,hw]
  rfl

theorem uniformI {N : ℕ → ℕ} {i : ∀ t, Fin (N t)} (hn : Fast N)
    (hi : Fast (fun t => (i t).val)) :
    Uniform parameters N (fun t => [turnI (i t)]) := by
  obtain ⟨A,hA,he⟩ := printI
  have hp := fast_id (α:=ℕ × Ix)
  exact uniform_single _ hn (fun x => recordOne (i x.1).val (A x.2))
    (fast_recordOne (hi.comp hp.fst) (hA.comp hp.snd))
    (fun t p => recordI _ (A ⟨p⟩) (he ⟨p⟩))

variable {E : Expr}
def quarter (h : Good n E) := gate h ++ [turnI (targetBit n E.cost)] ++ dagger (gate h)

theorem quarter_bound (h : Good n E) :
    (quarter h).length ≤ 24*E.cost+3 := by
  have := (gate_cost h).2
  rw [quarter,List.length_append,List.length_append,dagger_cost,List.length_singleton]
  omega

theorem quarter_run (h : Good n E) (x : ℕ → Bool) (b : Bits n)
    (hx : ∀ i : Fin n, b i = x i.val) :
    let ψ := ket (join b (zeros (1+scratchSize 0 E.cost)))
    run (quarter h) ψ = (if E.test x then Complex.I else 1) • ψ := by
  intro ψ
  have he := gate_blank h x b hx
  let y := join b (label E.cost (E.test x))
  have hi : y (targetBit n E.cost) = E.test x := by
    have ht : targetBit n E.cost = right n _ (tailBit E.cost) := rfl
    rw [ht]
    unfold y
    rw [join_right,label,Function.update_self]
  have hs : run [turnI (targetBit n E.cost)] (ket y) =
      (if E.test x then Complex.I else 1) • ket y := by
    rw [← hi]
    exact DyadicFlag.sign_on _ true _ _ y
  unfold ψ
  rw [quarter,run_append,run_append,he,hs,map_smul]
  unfold y
  rw [← he,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem quarter_uniform {N : ℕ → ℕ} {F : ℕ → Expr} (hn : Fast N) (hf : Printable F)
    (hp : Printable (fun z : ℕ => F z.unpair.1)) (h : ∀ i, Good (N i) (F i)) :
    Uniform parameters (fun i => flatWidth (N i) 0 (F i).cost) (fun i => quarter (h i)) := by
  obtain ⟨hw,hg,hi⟩ := gate_uniform hn hf hp h
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hg
    (uniformI (i:=fun i => targetBit (N i) (F i).cost) hw (nplus (nplus hn (fast_const 1)) (fast_const 0)))) hi

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Input
section

/-! The selected chronological control is realized for every actual command,
including negative times and disabled digits. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open PulseAddress.Bank
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Active

abbrev extent (m n g K D u r B q c N : ℕ) :=
  Cell.spanAll (offset m n g r c) g K D u r B q c N

def Law (Z : Request → ℤ) (m n g K D u r B q c : ℕ) (F : Circuit (N+1))
    (U : Circuit (extent m n g K D u r B q c N))
    (X : Space (m+n*span c)) (v : Header (DigitalPulse.Edge.ticks c)) : Prop :=
  ∀ (hu : 2*r ≤ u) (hp : 0 < u) (b : Fin g → Planes r (2*c)) (y w : Rows g K D r c),
    let t := input m n g r c b X
    let P : Circuit (g*rowSize K D u r B q c N) := batch Z g K D u r B q c F
    ‖run U (attach t (tailState N B q hu hp y)) - attach t (tailState N B q hu hp w)‖ =
      ‖t‖ * ‖run P (rowState N B q hu hp (stamp v b y)) -
        rowState N B q hu hp (stamp v b w)‖

def long (A C a : ℝ) (dual : Bool) (x : Input) (s : Fin (Tape.index A C a dual x) → ℝ)
    (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :=
  let y := Select.chosenTime A C a dual x t h o
  let q := PulseGrid.traceLabels (All.L (Tape.request x)) dual y i.val
  let z := Select.take A C a dual x t s (All.address h o i)
  header dual q (clockWord (DigitalPulse.Edge.ticks (Tape.depth A a x)) z)

theorem command (Z : Request → ℤ) (K D u r B q : ℕ) (hg : 1 ≤ g)
    {hL : 240 ≤ L} {hj : j ≤ d} {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    {s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ}
    (hv : Fan.delivers A C a dual flip k l hL hj s V)
    (hr : Commands.Records A C a dual (k,l,L,d,j) s)
    (hs : Select.Controls A C a dual (k,l,L,d,j) s)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d)
    (h : Fin (All.digits A C (Tape.request (k,l,L,d,j))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (k,l,L,d,j))))
    (i : Fin (PulseAddress.total (All.L (Tape.request (k,l,L,d,j))))) (F : Circuit (N+1)) :
    let x := (k,l,L,d,j)
    let m := Commands.size A C a dual x
    let n := Tape.index A C a dual x
    let c := Tape.depth A a x
    Law Z m n g K D u r B q c F
      (runAt Z m n g K D u r B q c hg (All.address h o i) V F)
      (Fan.raw A C a dual hj t v) (long A C a dual x s t h o i) := by
  dsimp only
  intro hu hp b y w
  exact stamped (m:=Commands.size A C a dual (k,l,L,d,j))
    (n:=Tape.index A C a dual (k,l,L,d,j)) (c:=Tape.depth A a (k,l,L,d,j))
    Z B q hu hp hg (All.address h o i) V F
    (Port.snapshot A C a dual (k,l,L,d,j) t s)
    (Fan.command A C a dual (k,l,L,d,j) s t h o i) b (Port.header_at hr t h o i)
    (Fan.raw A C a dual hj t v) (Fan.base A C a dual flip hL hj s t v) (hv t v)
    y w (long A C a dual (k,l,L,d,j) s t h o i) (long_clock hs t h o i)

end Active
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Padded
section

/-! Padding addresses in the power-of-two digit register read zero. Reflections and swaps therefore do not leak a successful amplitude into unused letters. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {a y r : ℕ}
def paddedPart (H : Block b p) (i j : ℕ) (z : Bool) : BitVec p :=
  if hi : i < b then
    if hj : j < b then part H ⟨i,hi⟩ ⟨j,hj⟩ z else 0
  else 0

theorem readSample {H : Block b p} (h : packed H x) (r : ℕ) (i j : Fin (addresses b))
    (hy : Reads x y (Nat.clog 2 b) i.val) (ha : Reads x a (Nat.clog 2 b) j.val) (k : Fin p) :
    (fetch b p (Nat.clog 2 b) y a r k.val).test x =
      (paddedPart H i.val j.val (x r)).getLsbD k.val := by
  by_cases hvalid : i.val < b ∧ j.val < b
  · rw [paddedPart,dif_pos hvalid.1,dif_pos hvalid.2]
    exact fetch_test h r (i:=⟨i.val,hvalid.1⟩) (j:=⟨j.val,hvalid.2⟩) hy ha k
  have h0 : paddedPart H i.val j.val (x r) = 0 := by
    unfold paddedPart
    split_ifs <;> first | rfl | contradiction | omega
  rw [h0,show (0 : BitVec p).getLsbD k.val = false by simp,Bool.eq_false_iff,fetch,ne_eq,some_test]
  rintro ⟨u,hu,h₁⟩
  obtain ⟨hu',hs⟩ := Bool.and_eq_true _ _ |>.mp h₁
  have hi := (word_test hy i.isLt (hu.trans_le (address_bound b))).mp hu'
  obtain ⟨w,hw,h₂⟩ := (some_test _ _ _).mp hs
  obtain ⟨hw',_⟩ := Bool.and_eq_true _ _ |>.mp h₂
  have hj := (word_test ha j.isLt (hw.trans_le (address_bound b))).mp hw'
  exact hvalid ⟨hi.trans_lt hu,hj.trans_lt hw⟩

theorem sample_action {H : Block b p} (h : packed H x) (r : ℕ) (i j : Fin (addresses b))
    (hy : Reads x y (Nat.clog 2 b) i.val) (ha : Reads x a (Nat.clog 2 b) j.val)
    {u : Fin (2^p)} (hu : Reads x s p u.val) (hp : 0 < p) :
    let w := paddedPart H i.val j.val (x r)
    (check b p (Nat.clog 2 b) y a r s).test x = passed w u ∧
    (fetch b p (Nat.clog 2 b) y a r (p-1)).test x = w.msb := by
  intro w
  let D := fetch b p (Nat.clog 2 b) y a r
  have hd (t : ℕ) (ht : t < p) : (D t).test x = w.getLsbD t :=
    readSample h r i j hy ha ⟨t,ht⟩
  have he : value D p x = w.toNat :=
    (value_binary (k:=w.toNat) (fun t ht => hd t ht)).trans (Nat.mod_eq_of_lt w.isLt)
  have hm : (D (p-1)).test x = w.msb :=
    (hd _ (by omega)).trans (by rw [BitVec.msb_eq_getLsbD_last])
  refine ⟨?_,hm⟩
  change (xor (less p (bus s) D) (D (p-1))).test x = passed w u
  rw [xor_eq,hm]
  change (decide (value (bus s) p x < value D p x) ^^ w.msb) = _
  rw [bus_value hu u.isLt,he]
  rfl

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Pulse
section

/-! Every tape index reaches an actual row operation at the corresponding
digit, outer occurrence, and Hamiltonian pulse. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open PulseAddress.Bank
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Active

abbrev width (A C a : ℝ) (dual : Bool) (x : Input) (g K D u r B q N : ℕ) :=
  extent (Commands.size A C a dual x) (Tape.index A C a dual x)
    g K D u r B q (Tape.depth A a x) N

def Pulse (Z : Request → ℤ) (A C a : ℝ) (dual flip : Bool) (k l : ℕ)
    (hL : 240 ≤ L) (hj : j ≤ d) (g K D u r B q : ℕ) (F : Circuit (N+1))
    (i : Fin (Tape.index A C a dual (k,l,L,d,j)))
    (V : Circuit (Port.size A C a dual (k,l,L,d,j)))
    (U : Circuit (width A C a dual (k,l,L,d,j) g K D u r B q N)) : Prop :=
  let x := (k,l,L,d,j)
  ∃ s : Fin (Tape.index A C a dual x) → ℝ, Select.Controls A C a dual x s ∧
    Commands.Records A C a dual x s ∧ Fan.delivers A C a dual flip k l hL hj s V ∧
    ∃ h : Fin (All.digits A C (Tape.request x)),
    ∃ o : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)),
    ∃ j₀ : Fin (PulseAddress.total (All.L (Tape.request x))), All.address h o j₀ = i ∧
    ∀ (t : Bits (Timed.clock A C x)) (v : State k l j d),
    Law Z (Commands.size A C a dual x) (Tape.index A C a dual x)
      g K D u r B q (Tape.depth A a x) F U
      (Fan.raw A C a dual hj t v) (long A C a dual x s t h o j₀)

def device (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (x : Input)
    (g K D u r B q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g)
    (i : Fin (Tape.index A C a dual x)) (V : Circuit (Port.size A C a dual x)) :=
  runAt Z (Commands.size A C a dual x) (Tape.index A C a dual x)
    g K D u r B q (Tape.depth A a x) hg i V F

theorem pulse (Z : Request → ℤ) (K D u r B q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g)
    {hL : 240 ≤ L} {hj : j ≤ d} (i : Fin (Tape.index A C a dual (k,l,L,d,j)))
    {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    (hv : Port.Delivers A C a dual flip k l hL hj V) :
    Pulse Z A C a dual flip k l hL hj g K D u r B q F i V
      (device Z A C a dual (k,l,L,d,j) g K D u r B q F hg i V) := by
  obtain ⟨s,hs,hr,h⟩ := Fan.extract hv
  obtain ⟨d₀,o,j₀,rfl⟩ := All.decode (A:=A) (C:=C) (R:=Tape.outer A a) (a:=a)
    (dual:=dual) (x:=Tape.request (k,l,L,d,j)) i
  exact ⟨s,hs,hr,h,d₀,o,j₀,rfl,fun t v =>
    command Z K D u r B q hg h hr hs t v d₀ o j₀ F⟩

def Plays (Z : Request → ℤ) (A C a : ℝ) (dual flip : Bool) (x : Input)
    (hL : 240 ≤ x.2.2.1) (hj : x.2.2.2.2 ≤ x.2.2.2.1)
    (g K D u r B q : ℕ) (F : Circuit (N+1)) (i : Fin (Tape.index A C a dual x))
    (V : Circuit (Port.size A C a dual x)) (U : Circuit (width A C a dual x g K D u r B q N)) : Prop :=
  match x,hL,hj,i,V,U with
  | (k,l,_,_,_),hL,hj,i,V,U => Pulse Z A C a dual flip k l hL hj g K D u r B q F i V U

theorem plays (Z : Request → ℤ) (K D u r B q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g)
    {hL : 240 ≤ x.2.2.1} {hj : x.2.2.2.2 ≤ x.2.2.2.1}
    (i : Fin (Tape.index A C a dual x)) {V : Circuit (Port.size A C a dual x)}
    (hv : Fan.Loaded A C a dual flip x hL hj V) :
    Plays Z A C a dual flip x hL hj g K D u r B q F i V
      (device Z A C a dual x g K D u r B q F hg i V) := by
  rcases x with ⟨k,l,L,d,j⟩
  exact pulse (V:=V) (k:=k) (l:=l) (hL:=hL) (hj:=hj) Z K D u r B q F hg i hv

end Active
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Wide
section

/-! Reusable work qubits for successive quarter phases. All phases act in the same physical ambient width. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Series
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

open NormedSpace (exp)
open ShearGatesTaylor (depth fraction coeff factor series)
open Finset (range)

namespace Tests
variable {s t m : ℕ} {x v : ℕ → Bool}

variable {E F A B D : Expr}

abbrev room (n : ℕ) (E : Expr) := flatWidth n 0 E.cost
abbrev fits (n : ℕ) (E : Expr) : n ≤ room n E := Nat.le_add_right _ _

def raised (h : Good n E) (u : room n E ≤ N) := widen u (quarter h)

theorem raised_run (h : Good n E) (u : room n E ≤ N) (w : n ≤ N)
    (b : Bits n) (hx : ∀ i : Fin n, b i = x i.val) :
    run (raised h u) (ReachPad w (ket b)) =
      (if E.test x then Complex.I else 1) • ReachPad w (ket b) := by
  have hs : ReachPad (fits n E) (ket b) = ket (join b (zeros _)) := by
    rw [ReachPad_add,NandCompiler.clean_ket]
  rw [raised,← ReachPad_comp (fits n E) u,widen_run,hs,quarter_run h x b hx,map_smul]

theorem raised_cost (h : Good n E) (u : room n E ≤ N) :
    (raised h u).length ≤ 24*E.cost+3 := by
  rw [raised,widen_length]
  exact quarter_bound _

def waves (ha : Good n A) (hb : Good n B) (hd : Good n D)
    (ua : room n A ≤ N) (ub : room n B ≤ N) (ud : room n D ≤ N) :=
  raised ha ua ++ raised hb ub ++ raised hd ud ++ raised hd ud

def amplitude (a b d : Bool) :=
  (if a then Complex.I else 1) * (if b then Complex.I else 1) *
    (if d then Complex.I else 1) * (if d then Complex.I else 1)

theorem amplitude_eq (a b d : Bool) :
    amplitude a (a && b) (a && d) = if a then phase b * sign d else 1 := by
  cases a <;> cases b <;> cases d <;> simp [amplitude,phase,sign,Complex.I_mul_I]

theorem waves_run (ha : Good n A) (hb : Good n B) (hd : Good n D)
    (ua : room n A ≤ N) (ub : room n B ≤ N) (ud : room n D ≤ N)
    (w : n ≤ N) (b : Bits n) (hx : ∀ i : Fin n, b i = x i.val) :
    run (waves ha hb hd ua ub ud) (ReachPad w (ket b)) =
      amplitude (A.test x) (B.test x) (D.test x) • ReachPad w (ket b) := by
  simp only [waves,run_append,raised_run _ _ w b hx,map_smul,amplitude,mul_smul]

theorem waves_cost (ha : Good n A) (hb : Good n B) (hd : Good n D)
    (ua : room n A ≤ N) (ub : room n B ≤ N) (ud : room n D ≤ N) :
    (waves ha hb hd ua ub ud).length ≤ 24*(A.cost + B.cost + 2*D.cost)+12 := by
  have h₁ := raised_cost ha ua
  have h₂ := raised_cost hb ub
  have h₃ := raised_cost hd ud
  simp only [waves,List.length_append]
  omega

variable {L W : ℕ → ℕ} {E' A' B' D' : ℕ → Expr}

structure Family (E : ℕ → Expr) : Prop where
  direct : Printable E
  paired : Printable (fun z : ℕ => E z.unpair.1)

theorem uniform_raised (hn : Fast L) (hw : Fast W) (hf : Family E')
    (he : ∀ i, Good (L i) (E' i)) (u : ∀ i, room (L i) (E' i) ≤ W i) :
    Uniform parameters W (fun i => raised (he i) (u i)) :=
  widen_uniform (quarter_uniform hn hf.direct hf.paired he) hw u

theorem uniform_waves (hn : Fast L) (hw : Fast W) (a : Family A') (b : Family B') (d : Family D')
    (ha : ∀ i, Good (L i) (A' i)) (hb : ∀ i, Good (L i) (B' i)) (hd : ∀ i, Good (L i) (D' i))
    (ua : ∀ i, room (L i) (A' i) ≤ W i) (ub : ∀ i, room (L i) (B' i) ≤ W i)
    (ud : ∀ i, room (L i) (D' i) ≤ W i) :
    Uniform parameters W (fun i => waves (ha i) (hb i) (hd i) (ua i) (ub i) (ud i)) := by
  have h := uniform_raised hn hw d hd ud
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (uniform_raised hn hw a ha ua) (uniform_raised hn hw b hb ub)) h) h

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Applied
section

/-! The same queried circuit has the exact typed command semantics, the call trace,
and the adjoint trace. No layout permutation is charged as a free oracle. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift
open Model Control NandCompiler
open BitCircuit (width code)
open DigitalPulse.Edge (ticks)
open PulseCompact (clockWord clock)
open PulseSlot (Header header)
open Port (span)
variable {m n c r κ τ g : ℕ}

open Hot (rows)
open GridTensorCore (read read_at)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open PulseAddress (fdiv fmod)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open SignalCopy (loc_fast)
variable {M G T R I : ℕ → ℕ}

open ShuffleLift (slot slot_ket slot_run)
open SmallEraseTM (uniform_flat)
open Fan (bytes Planes)
open DigitalPulse.Edge.Binary.Order (axes)

open Retained
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

namespace Request
open Fan.Request
open PaddedPhysical (countPower)
open HaarFinalParam (power)

open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open Cell (head restSize execute spanAll)
open DigitalPulse.Arithmetic (Request)
variable {side : Bool} {Z : Request → ℤ}
variable {F : ∀ z, Circuit (M z+1)}

open DigitalPulse.Edge.Guard (Trace inverted)
variable {N : ℕ}

def active (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1))
    (hL : 240 ≤ (Fan.Request.input z).2.2.1)
    (hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1) :=
  Active.Plays Z A C a dual flip (Fan.Request.input z) hL hj
    (slots z) (limit z) (labels side z) (alphabet z) (rank z) (capacity z) (rounds z) F
    (Fan.Request.address A C a dual z) (V (Fan.Request.input z))
    (circuit Z A C a dual side V z F)

theorem applied (Z : Request → ℤ) (side : Bool)
    {V : ∀ x, Circuit (Port.size A C a dual x)} (z : ℕ) (F : Circuit (N+1))
    {hL : 240 ≤ (Fan.Request.input z).2.2.1}
    {hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1}
    (hv : Fan.Loaded A C a dual flip (Fan.Request.input z) hL hj (V (Fan.Request.input z))) :
    active Z A C a dual flip side V z F hL hj :=
  Active.plays Z (limit z) (labels side z) (alphabet z) (rank z) (capacity z)
    (rounds z) F (slots_pos z) (Fan.Request.address A C a dual z) hv

theorem calls (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) :
    Trace F (circuit Z A C a dual side V z F) (slots z*rounds z) :=
  Cell.calls Z (base A C a dual z) (slots z) (limit z) (labels side z) (alphabet z)
    (rank z) (capacity z) (rounds z) (depth A a z) (drive A C a dual V z) F

theorem certified (A C a : ℝ) (dual flip side : Bool)
    (hZ : Fast Z) (hm : Fast M) (hf : Generation.Uniform parameters _ F) :
    ∃ (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      let W := fun z => countWires A C a dual side z (M z)
      let U := fun z => circuit Z A C a dual side V z (F z)
      Fast W ∧ Generation.Uniform parameters W U ∧
      Generation.Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z : ℕ, let x := Fan.Request.input z
      Trace (F z) (U z) (slots z*rounds z) ∧
      Trace (dagger (F z)) (dagger (U z)) (slots z*rounds z) ∧
      (x.1 ≤ limit z → x.2.1 ≤ limit z → (power countPower:ℝ) ≤ a → 1 ≤ x.2.2.2.1 →
        (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
        RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
        ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
        active Z A C a dual flip side V z (F z) hL hj ∧
        (drive A C a dual V z).length + (dagger (drive A C a dual V z)).length ≤
          limit z*P.eval x.2.2.1) := by
  obtain ⟨P,V,hV,_,_,h⟩ := generated A C a dual flip
  obtain ⟨hw,hu,hi⟩ := program side hZ hm hV hf
  refine ⟨polynomial A a P,V,hw,hu,hi,?_⟩
  intro z x
  have ht := calls Z A C a dual side V z (F z)
  refine ⟨ht,inverted ht,?_⟩
  intro hk hl ha hd hD hL hR he hj
  obtain ⟨hs,hp⟩ := h x (limit z) hk hl (Nat.succ_pos _) ha hd hD hL hR he hj
  exact ⟨applied Z side z (F z) hs,budget V z hL hp⟩

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end
