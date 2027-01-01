import Reference.PulseGeneration.PathLabel
import Reference.Recursion.RecursionNodeGlobalCircuit

-- Original Alphabet Source Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lift the physical order past the command prefix. The same address
calculation is used on the reversible sort, every occupied call and
the inverse scatter. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open Window (along shift shift_fast shift_val transport_prefix)
open Tape (attach)
open DigitalPulse.Edge.Guard (Trace)
variable {S : ℕ → ℕ}

def print (s : ℕ) (h : used k m p w ≤ n) (C : Circuit (s+n)) :=
  relabel (along s (wires h)) C

theorem generate (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hn : Fast N)
    (hs : Fast S) (h : ∀ z, used (K z) (M z) (P z) (W z) ≤ N z)
    {C : ∀ z, Circuit (S z+N z)} (hc : Generation.Uniform parameters _ C) :
    Generation.Uniform parameters _ (fun z => print (S z) (h z) (C z)) := by sorry

theorem positioned (B n : ℕ) (q : Requests p m) (x : Source p w k) (z : Space s) :
    PulseRoutePlace.transport (along s (wires (fits k m p w B n))) (Window.input n B q x z) =
      attach z (ket (state B n q x)) := by sorry

theorem price (h : used k m p w ≤ n) (C : Circuit (s+n)) : (print s h C).length = C.length := by sorry

theorem tracked {d l : ℕ} {F : Circuit d} {U : Circuit (s+n)}
    (h : used k m p w ≤ n) (ht : Trace F U l) : Trace F (print s h U) l := by sorry

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Route Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pull the actual inverse fan through the norm. This rewrites the emitted circuit on each source word as a fixed isometry after the tensor product of physical rows. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

def prefixMap (v : Bits s) (e : a = h+n) (g : ℕ) :=
  (transport (Bridge.reshape s (g*h) (g*n))).toLinearIsometry.comp
    ((slot (GridFlagAux.turn (flat s (g*h+g*n))) v).comp
      (transport (Stripe.split g h n e)).toLinearIsometry)

theorem ket_attach (v : Bits s) (y : Space t) : attach (ket v) y = tagged v y := by sorry

theorem pasted (v : Bits s) (e : a = h+n) (b : Bits (g*h)) (x : Space (g*n)) (z : Space (g*a))
    (hz : transport (Stripe.split g h n e) z = tagged b x) :
    attach (slot (flat s (g*h)) b (ket v)) x = prefixMap v e g z := by sorry

theorem emitted (v : Bits s) (e : a = h+n) (V : Circuit (s+g*h)) (U : Circuit (g*a))
    (b : Bits (g*h)) (x : Space (g*n)) (z : Space (g*a)) (p : Space (s+g*h))
    (hv : run V p = slot (flat s (g*h)) b (ket v))
    (hz : transport (Stripe.split g h n e) z = tagged b x) :
    let W := place (flat (s+g*h) (g*n)) V
    let C := Bridge.placed s g h n e V U
    run W (attach p x) = prefixMap v e g z ∧
    run W (run C (attach p x)) = prefixMap v e g (run U z) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Source Letters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Agreement with the actual bijection used by pairEncode. The wire
above the letter index labels the two sets in the alphabet. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

def plain (x : Source p w k) : Bits (raw k p w) := fun i => words (symbol x) i.val

def axis (k p w : ℕ) : Bits (raw k p w) ≃ Source p w k :=
  (read (rows k (p+w+1))).trans
    (Equiv.arrowCongr (Equiv.refl _) (letterIndex (pow_add 2 p w).symm))

theorem at_axis (v : Bits (raw k p w)) (a : Fin k) (j : Fin (p+w+1)) :
    ((axis k p w v) a).val.testBit j.val = v (rows k (p+w+1) ⟨a,j⟩) := by sorry

theorem plain_axis (v : Bits (raw k p w)) : plain (axis k p w v) = v := by sorry

theorem axis_plain (x : Source p w k) : axis k p w (plain x) = x := by sorry

theorem lower_bound (k m p w B n : ℕ) : raw k p w ≤ room k m p w B+n := by sorry

abbrev extra (k m p w B n : ℕ) := room k m p w B+n-raw k p w
def segment (k m p w B n : ℕ) :
    Layout (room k m p w B+n) (raw k p w) (extra k m p w B n) :=
  (flat _ _).trans (finCongr (Nat.add_sub_of_le (lower_bound k m p w B n)))

def remaining (k w B n : ℕ) (q : Requests p m) : Bits (extra k m p w B n) :=
  fun i => if i.val < k then false else words (codeQ q) (i.val-k)

theorem paired (B n : ℕ) (q : Requests p m) (x : Source p w k) :
    state B n q x = pack (segment k m p w B n) (remaining k w B n q) (plain x) := by sorry

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Route View
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expose the physical length and payload in the stable sorter, including all idle wires. Both sides of the error are represented in precisely the same workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

def view (p : ℕ) (e : field k g w b ≤ n) (W : Circuit (s+g*n)) :=
  Window.prepare s (g*n) k g p w (b^2) ++
    place (Window.layout s (g*n) (Window.start_le k g p w (b^2)))
      (relabel (Window.along s (GroupRows.perm g e)) W)

theorem represented (e : field k g w b ≤ n) (W : Circuit (s+g*n))
    (q : Requests p g) (x : Source p w k) (z : Space (s+g*n)) :
    run (place (Window.layout s (g*n) (Window.start_le k g p w (b^2)))
      (relabel (Window.along s (GroupRows.perm g e)) W)) (Window.embed s e q x z) =
      Window.embed s e q x (run W z) := by sorry

theorem through (e : field k g w b ≤ n) (T W : Circuit (s+g*n))
    (q : Requests p g) (x : Source p w k) (z : Space s) (y : Space (g*n))
    (hy : transport (GroupRows.perm g e) y = ket (GroupRows.data b n q x)) :
    let X := Window.input (g*n) (b^2) q x z
    let C := Window.execute k g p w b s n e T
    run (view p e W) X = Window.embed s e q x (run W (attach z y)) ∧
    run (view p e W) (run C X) = Window.embed s e q x (run W (run T (attach z y))) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Source Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A general binary address printer for the X preparation of
known bits, including zero values. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open PulseAddress.Clock (digit circuit)
open SignalCopy (loc loc_fast)
open SmallUniform (bitNot indexed uniform_range)

def step (h : 1 ≤ n) (v : Bits n) (i : ℕ) := digit (loc h i) (v (loc h i))

theorem steps (h : 1 ≤ n) (v : Bits n) :
    (List.range n).flatMap (step h v) = circuit v := by sorry

theorem write (i : Fin n) (b : Bool) :
    digit i b = [bitNot i] ++ PulseAddress.Field.write i (!b) := by sorry

variable {v : ∀ z, Bits (N z)}

theorem loader (hn : Fast N) (h : ∀ z, 1 ≤ N z)
    (hv : Fast (fun z : ℕ => v z.unpair.1 (loc (h z.unpair.1) z.unpair.2))) :
    Generation.Uniform parameters N (fun z => circuit (v z)) := by sorry

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Route Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Store one retained header and arbitrary binary matrices. One fan circuit distributes both to all active groups, without supplying the clock or matrix twice. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

def headers (v : Header (ticks c)) : Bits (1*face c) := bundle (fun _ : Fin 1 => bits v)
def planes (z : Fin g → Planes r (2*c)) := bundle (arrays z)
def label (u : Bits m) (v : Header (ticks c)) (z : Fin g → Planes r (2*c)) : Bits (packet m g r c) :=
  join (join u (headers v)) (planes z)
def start (u : Bits m) (v : Header (ticks c)) (z : Fin g → Planes r (2*c)) :=
  Model.clean (packet m g r c) (g*head r c) (ket (label u v z))

theorem send (u : Bits m) (v : Header (ticks c)) (z : Fin g → Planes r (2*c)) (hg : 1 ≤ g) :
    run (prepare m r c hg) (start u v z) =
      slot (flat (packet m g r c) (g*head r c)) (data v (arrays z)) (ket (label u v z)) := by sorry

def command (v : Header (ticks c)) (z : Fin g → Planes r (2*c)) (i : Fin g) :
    Input r (2*c) (ticks c) := ((false,v),z i)

theorem obeys (b : ℕ) (hk : k ≤ K) (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c))
    (q : Requests p g) (x : Source p w k) :
    Cell.obeys (data v (arrays z)) (GroupRows.line b hk (command v z) q x) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Source Labels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Loading the request field by literal X operations, with all source
and workspace bits restored, including the zero-width source case. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open SmallUniform (widen widen_uniform widen_length widen_run uniform_not bit_fast)
open PulseAddress.Clock (circuit xor_run)
open PulseRoute (allGroups)
open SignalCopy (loc loc_fast)
variable {S : ℕ → ℕ}

def labelAt (k p w i : ℕ) :=
  let u := raw k p w + k
  let j := i-u
  if i < u then false else (j/(p+1)).testBit (j%(p+1))

def labels (k m p w : ℕ) : Bits (used k m p w) := fun i => labelAt k p w i.val

def table (p m : ℕ) (h : m = 2^p) : Requests p m := fun i => some (Fin.cast h i)

theorem literal (k m p w : ℕ) (h : m = 2^p) (i : Fin (used k m p w)) :
    labels k m p w i =
      if i.val < raw k p w+k then false
      else words (codeQ (table p m h)) (i.val-(raw k p w+k)) := by sorry

theorem labels_fast (hk : Fast K) (hp : Fast P) (hw : Fast W) (hn : Fast N) :
    Fast (fun z => labelAt (K z) (P z) (W z) (N z)) := by sorry

theorem used_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => used (K z) (M z) (P z) (W z)) := by sorry

theorem nonempty (k m p w : ℕ) (hm : 1 ≤ m) : 1 ≤ used k m p w := by sorry

theorem known (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (h : ∀ z, 1 ≤ M z) :
    Generation.Uniform parameters _
      (fun z => circuit (labels (K z) (M z) (P z) (W z))) := by sorry

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Route Expose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common isometry exposes every genuine group row before and after the lifted circuit. The starting word and the control packet are independent inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

abbrev frame (k g K w b q c N : ℕ) :=
  rowSize K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c N
abbrev cut (k g K w b q c N : ℕ) :
    frame k g K w b q c N = head (2^w) c + spanAt k g K w b q c N :=
  Cell.cut _ _ _ _ _ _ _ _
def expose (k K p w b q c m N : ℕ) (hg : 1 ≤ g) :=
  view p (enough k g K w b q c N)
    (place (flat (prefixSize m g (2^w) c) (g*spanAt k g K w b q c N)) (prepare m (2^w) c hg))
def source (K b q N : ℕ) (a : Requests p g) (x : Source p w k) (u : Bits m)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) :=
  Window.input (g*spanAt k g K w b q c N) (b^2) a x (start u v z)
def mark (K b q N : ℕ) (a : Requests p g) (x : Source p w k) (u : Bits m)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) :=
  (Window.embed (prefixSize m g (2^w) c) (enough k g K w b q c N) a x).comp
    (prefixMap (label u v z) (cut k g K w b q c N) g)

theorem output (hk : k ≤ K) (hg : 1 ≤ g) (b q : ℕ) (F : Circuit (N+1))
    (a : Requests p g) (ha : PulseRoute.Unique a) (x : Source p w k) (u : Bits m)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) :
    let X := source K b q N a x u v z
    let E := expose k K p w b q c m N hg
    let C := dispatch k K p w b q c m hg F
    let B := batch coeff g K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c F
    let I := mark K b q N a x u v z
    let J := rowState N b q (cap_letters w) (by positivity)
      (GroupRows.line b hk (command v z) a x)
    run E X = I J ∧ run E (run C X) = I (run B J) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Source Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generated dense requests and uncomputation in the enlarged machine. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open SmallUniform (widen widen_uniform widen_length widen_run uniform_not bit_fast)
open PulseAddress.Clock (circuit xor_run)
open PulseRoute (allGroups)
open SignalCopy (loc loc_fast)
variable {S : ℕ → ℕ}

def setup (k m p w B n : ℕ) := widen (fits k m p w B n) (circuit (labels k m p w))

theorem core (h : m = 2^p) (x : Source p w k) :
    run (circuit (labels k m p w)) (ReachPad (raw_lt k m p w) (ket (plain x))) =
      ket (fun i : Fin (used k m p w) => tape (table p m h) x i.val) := by sorry

theorem setup_run (B n : ℕ) (h : m = 2^p) (x : Source p w k) :
    run (setup k m p w B n) (ReachPad (lower_bound k m p w B n) (ket (plain x))) =
      ket (state B n (table p m h) x) := by sorry

theorem setup_cost (k m p w B n : ℕ) :
    (setup k m p w B n).length ≤ 2*used k m p w := by sorry

theorem setup_uniform (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
    (hb : Fast S) (hn : Fast N) (h : ∀ z, 1 ≤ M z) :
    Generation.Uniform parameters _
      (fun z => setup (K z) (M z) (P z) (W z) (S z) (N z)) := by sorry

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Route Inner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Inner products after separating arbitrary idle wires. These identities apply to all linear combinations, with different initial and terminal coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

theorem slot_product (e : Model.Layout n k a) (r s : Bits a) (x y : Space k) :
    ⟪slot e r x,slot e s y⟫_ℂ = if r = s then ⟪x,y⟫_ℂ else 0 := by sorry

theorem tensor_product (v w : Fin g → Space n) :
    ⟪state (Hot.rows g n) v,state (Hot.rows g n) w⟫_ℂ = ∏ i, ⟪v i,w i⟫_ℂ := by sorry

theorem ket_product (x y : Bits n) : ⟪ket x,ket y⟫_ℂ = if x = y then 1 else 0 := by sorry

theorem updated_product (a : Fin g) (v w : Fin g → Bits n) (x y : Space n) :
    ⟪state (Hot.rows g n) (Function.update (fun i => ket (v i)) a x),
      state (Hot.rows g n) (Function.update (fun i => ket (w i)) a y)⟫_ℂ =
      if ∀ i, i ≠ a → v i = w i then ⟪x,y⟫_ℂ else 0 := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Source Shell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conjugation by the request-writing pass. The conjugacy holds on
arbitrary vectors of the entire ambient space. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open SmallUniform (widen widen_uniform widen_length widen_run uniform_not bit_fast)
open PulseAddress.Clock (circuit xor_run)
open PulseRoute (allGroups)
open SignalCopy (loc loc_fast)
variable {S : ℕ → ℕ}

open Window (along)
open Tape (attach)
open DigitalPulse.Edge.Guard (Trace)
variable {R : ℕ → ℕ}

abbrev bank (k m p w B n : ℕ) := room k m p w B+n

def prepare (s k m p w B n : ℕ) := PulseCompact.beside s (setup k m p w B n)

def shell (s k m p w B n : ℕ) (U : Circuit (s+bank k m p w B n)) :=
  let P := prepare s k m p w B n
  P ++ print s (fits k m p w B n) U ++ dagger P

def change (s k m p w B n : ℕ) :=
  (PulseRoutePlace.transport (along s (wires (fits k m p w B n)))).trans
    (run (prepare s k m p w B n)).symm

theorem on_state (h : m = 2^p) (x : Source p w k) (z : Space s) (B n : ℕ) :
    change s k m p w B n (Window.input n B (table p m h) x z) =
      attach z (ReachPad (lower_bound k m p w B n) (ket (plain x))) := by sorry

theorem same_run (U : Circuit (s+bank k m p w B n)) (y : Space (s+bank k m p w B n)) :
    run (shell s k m p w B n U) (change s k m p w B n y) =
      change s k m p w B n (run U y) := by sorry

theorem same_error (U : Circuit (s+bank k m p w B n)) (x y : Space (s+bank k m p w B n)) :
    let C := shell s k m p w B n U
    let f := change s k m p w B n
    ‖run C (f x)-f y‖ = ‖run U x-y‖ ∧ ‖run (dagger C) (f y)-f x‖ = ‖run U x-y‖ := by sorry

theorem shell_price (U : Circuit (s+bank k m p w B n)) :
    (shell s k m p w B n U).length ≤ 4*used k m p w+U.length := by sorry

theorem shell_trace {d l : ℕ} {F : Circuit d} {U : Circuit (s+bank k m p w B n)}
    (ht : Trace F U l) : Trace F (shell s k m p w B n U) l := by sorry

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Route Meta
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equality of the idle bits of the stable sorter agrees exactly with equality of the logical metadata, including spilled letters. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

theorem equal_words {v u : Fin m → Word w}
    (h : ∀ i < m*w, words v i = words u i) : v = u := by sorry

theorem unpack_fixed (B : ℕ) (a : Requests p g) {x y : Source p w k}
    (h : fixed B a x = fixed B a y) :
    PulseRoute.tape a x = PulseRoute.tape a y ∧ spill B a x = spill B a y := by sorry

theorem same_fixed (B : ℕ) (a : Requests p g) (x y : Source p w k) :
    fixed B a x = fixed B a y ↔ (bank B a x).1 = (bank B a y).1 := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Source Shell TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Printing the request-writing pass and both directions of the
complete conjugated gate stream. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Unpack
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open SmallUniform (widen widen_uniform widen_length widen_run uniform_not bit_fast)
open PulseAddress.Clock (circuit xor_run)
open PulseRoute (allGroups)
open SignalCopy (loc loc_fast)
variable {S : ℕ → ℕ}

open Window (along)
open Tape (attach)
open DigitalPulse.Edge.Guard (Trace)
variable {R : ℕ → ℕ}

variable (hs : Fast S) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
variable (hb : Fast R) (hn : Fast N) (h : ∀ z, 1 ≤ M z)
include hs hk hm hp hw hb hn

theorem plain_uniform
    {U : ∀ z, Circuit (S z+bank (K z) (M z) (P z) (W z) (R z) (N z))}
    (hc : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters _
      (fun z => print (S z) (fits (K z) (M z) (P z) (W z) (R z) (N z)) (U z)) := by sorry

include h

theorem shell_uniform
    {U : ∀ z, Circuit (S z+bank (K z) (M z) (P z) (W z) (R z) (N z))}
    (hc : Generation.Uniform parameters _ U) :
    let width := fun z => S z+bank (K z) (M z) (P z) (W z) (R z) (N z)
    let D := fun z => shell (S z) (K z) (M z) (P z) (W z) (R z) (N z) (U z)
    Fast width ∧ Generation.Uniform parameters width D ∧
      Generation.Uniform parameters width (fun z => dagger (D z)) := by sorry

end FourierSchur.OriginalAlphabet.Unpack

end
end

-- Digital Pulse Edge TM Route Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sorter writes precisely the physical port bits. Their relocated states agree with the logical port isometry using all the original scratch positions. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

theorem basic_start (b : ℕ) (x : PulseSlot.Row K d (2^w) (2*c) (ticks c)) :
    (GroupRows.basis b x).start b (cap_letters w) (by positivity) =
      ket (code (PulseSlot.ports (x.src b (cap_letters w) (by positivity)))) := by sorry

def portBits (K b q c N : ℕ) (v : PulseSlot.Port d u r b (2*c) (ticks c)) :
    Bits (rowSize K d u r b q c N) :=
  padInput (fromPort K d u r b q c N) (code v ∘ ports d u r b c)

theorem restored (e : Fin n ≃ Fin m) (h : n ≤ N) (v : Bits m) :
    transport (Binary.Order.extend e.symm h) (ket (padInput h (v ∘ e))) =
      ReachPad (physical_room e.symm h) (ket v) := by sorry

theorem injective (K b q c N : ℕ) :
    Function.Injective (portBits (d:=d) (u:=u) (r:=r) K b q c N) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Source Rack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The dense pulse unit takes a contiguous original-alphabet register
and no external group-label state. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gates tapeWidth)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

abbrev rawSize (A C a : ℝ) (dual side : Bool) (z : ℕ) : ℕ :=
  command A C a dual z + Unpack.bank (population side z) (slots z) (groupBits z)
    (localBits z) ((capacity z)^2) (slots z*block A a side z)

theorem dense (h : 2^(Fan.Request.exponent z) ≤ limit z) :
    slots z = 2^groupBits z := by sorry

def raw (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) : Circuit (rawSize A C a dual side z) :=
  Unpack.shell (command A C a dual z) (population side z) (slots z) (groupBits z) (localBits z)
    ((capacity z)^2) (slots z*block A a side z) (circuit Z A C a dual side V z)

def shift (A C a : ℝ) (dual side : Bool) (z : ℕ) :=
  Unpack.change (command A C a dual z) (population side z) (slots z) (groupBits z) (localBits z)
    ((capacity z)^2) (slots z*block A a side z)

theorem raw_uniform (side : Bool) (hZ : Fast Z)
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V) :
    let W := rawSize A C a dual side
    let U := raw Z A C a dual side V
    Fast W ∧ Generation.Uniform parameters W U ∧
      Generation.Uniform parameters W (fun z => dagger (U z)) := by sorry

theorem raw_cost (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    (raw Z A C a dual side V z).length ≤
      4*Unpack.used (population side z) (slots z) (groupBits z) (localBits z)+
      (circuit Z A C a dual side V z).length := by sorry

theorem raw_trace {n l : ℕ} {T : Circuit n}
    (h : Trace T (circuit Z A C a dual side V z) l) :
    Trace T (raw Z A C a dual side V z) l := by sorry

end FourierSchur.OriginalAlphabet.ClockLift.Rack

end
end

-- Digital Pulse Edge TM Route Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identification of each physical row with its single-command logical signal, count, and padded word. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

def entry (b : ℕ) (a : Requests p g) (x : Source p w k) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (i : Fin g) :
    PulseSlot.Port (2^widthN (k+g)) (2^(w+1)) (2^w) b (2*c) (ticks c) :=
  ((v,z i),(bank (b^2) a x).2 i)

def fields (K b q N : ℕ) (a : Requests p g) (x : Source p w k) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (i : Fin g) :=
  portBits K b q c N (entry b a x v z i)

theorem row_applied (hk : k ≤ K) (b q N : ℕ) (a : Requests p g) (ha : PulseRoute.Unique a)
    (x : Source p w k) (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) (i : Fin g) :
    inputs b q N (cap_letters w) (by positivity) (GroupRows.line b hk (command v z) a x i) =
      ket (fields K b q N a x v z i) := by sorry

theorem rows_applied (hk : k ≤ K) (b q N : ℕ) (a : Requests p g) (ha : PulseRoute.Unique a)
    (x : Source p w k) (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) :
    rowState N b q (cap_letters w) (by positivity) (GroupRows.line b hk (command v z) a x) =
    state (Hot.rows g (frame k g K w b q c N)) (fun i => ket (fields K b q N a x v z i)) := by sorry

theorem fields_iff (K b q N : ℕ) (a : Requests p g) (x y : Source p w k) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (i : Fin g) :
    fields K b q N a x v z i = fields K b q N a y v z i ↔
      (bank (b^2) a x).2 i = (bank (b^2) a y).2 i := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Restoring changed letters after simultaneous row updates. These
definitions describe output amplitudes only. The machine uses the
literal inverse of the two generated sorting passes. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

abbrev Parts (w : ℕ) (l : Fin m → ℕ) := ∀ s, Tableaux.Word (l s) (2*2^w)

def Fits (q : Requests p m) (x : Source p w k) (l : Fin m → ℕ) : Prop :=
  ∀ s, l s = (PulseRoute.length q x s).val

def touches (B : ℕ) (q : Requests p m) (x : Source p w k) (l : Fin m → ℕ)
    (i : Fin k) (s : Fin m) := q s = some (mask x i) ∧ l s ≤ B ∧ (position q x i).val < l s

def out (B : ℕ) (q : Requests p m) (x : Source p w k) (f : Parts w l) : Source p w k :=
  fun i => if h : ∃ s, touches B q x l i s then
    letters (2^w) (mask x i) (f h.choose ⟨(position q x i).val,h.choose_spec.2.2⟩)
    else x i

theorem outer (B : ℕ) (q : Requests p m) (x : Source p w k) (f : Parts w l) :
    mask (out B q x f) = mask x := by sorry

theorem active (hu : Unique q) (f : Parts w l) (i : Fin k) (s : Fin m)
    (h : touches B q x l i s) :
    out B q x f i = letters (2^w) (mask x i) (f s ⟨(position q x i).val,h.2.2⟩) := by sorry

theorem keep (B : ℕ) (hu : Unique q) (hl : Fits q x l) (f : Parts w l) :
    spill B q (out B q x f) = spill B q x := by sorry

theorem fixed (B : ℕ) (hu : Unique q) (hl : Fits q x l) (f : Parts w l) :
    Window.fixed B q (out B q x f) = Window.fixed B q x := by sorry

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Digital Pulse Edge TM Route Mark
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Orthogonality of distinct retained commands or idle metadata holds even for unclean outputs from the physical circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

theorem prepend (x y : Bits s) (e : a = h+n) (V W : Space (g*a)) :
    ⟪prefixMap x e g V,prefixMap y e g W⟫_ℂ = if x = y then ⟪V,W⟫_ℂ else 0 := by sorry

theorem embed_product (e : field k g w b ≤ n) (a : Requests p g) (x y : Source p w k)
    (V W : Space (s+g*n)) :
    ⟪Window.embed s e a x V,Window.embed s e a y W⟫_ℂ =
      if (bank (b^2) a x).1 = (bank (b^2) a y).1 then ⟪V,W⟫_ℂ else 0 := by sorry

theorem read_join {a b : Bits n} {x y : Bits m} (h : join a x = join b y) :
    a = b ∧ x = y := by sorry

theorem planes_equal {x y : Fin g → Planes r (2*c)} (h : planes x = planes y) : x = y := by sorry

theorem label_eq {x y : Bits m} {v v' : Header (ticks c)} {z z' : Fin g → Planes r (2*c)} :
    label x v z = label y v' z' ↔ x = y ∧ v = v' ∧ z = z' := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Restore Letters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All words in a bank may change simultaneously. The length still
selects a genuine original position for each live payload wire. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

theorem lengths (B : ℕ) (q : Requests p m) (x : Source p w k) (f : Parts w l) :
    PulseRoute.length q (out B q x f) = PulseRoute.length q x := by sorry

theorem existsAt (hu : Unique q) (hl : Fits q x l) (s : Fin m) (j : Fin B)
    (h : l s ≤ B ∧ j.val < l s) :
    ∃ i : Fin k, q s = some (mask x i) ∧ (position q x i).val = j.val := by sorry

theorem filled (hu : Unique q) (hl : Fits q x l) (f : Parts w l) (s : Fin m) (j : Fin B)
    (h : l s ≤ B ∧ j.val < l s) :
    (((bank B q (out B q x f)).2 s).2 j).val = (f s ⟨j.val,h.2⟩).val := by sorry

theorem values (hu : Unique q) (hl : Fits q x l) (f : Parts w l) (s : Fin m) (j : Fin B) :
    (((bank B q (out B q x f)).2 s).2 j).val =
      if h : l s ≤ B ∧ j.val < l s then (f s ⟨j.val,h.2⟩).val else 0 := by sorry

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Digital Pulse Edge TM Route Line
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Only the active row may affect the inner product after fixing the spectator label. That label has exactly the same fibers as the mathematical table. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)
abbrev Pair (k l p w : ℕ) := PairWords k l (2^p) (2^w)

theorem mark_product (K b q N : ℕ) (a : Requests p g) (x y : Source p w k) (u u' : Bits m)
    (v v' : Header (ticks c)) (z z' : Fin g → Planes (2^w) (2*c))
    (V W : Space (g * frame k g K w b q c N)) :
    ⟪mark K b q N a x u v z V,mark K b q N a y u' v' z' W⟫_ℂ =
      if (bank (b^2) a x).1 = (bank (b^2) a y).1 then
        if u = u' ∧ v = v' ∧ z = z' then ⟪V,W⟫_ℂ else 0 else 0 := by sorry

def fixedLabel (a : Requests p g) (i : Fin g) (b : ℕ) (x : Pair k l p w) :
    Bits (idleWidth k l p w g b i) := code (x.2,rest a i (b^2) x.1)

theorem fixed_iff (a : Requests p g) (i : Fin g) (b : ℕ) (x y : Pair k l p w) :
    fixedLabel a i b x = fixedLabel a i b y ↔
      (bank (b^2) a x.1).1 = (bank (b^2) a y.1).1 ∧ x.2 = y.2 ∧
        ∀ j, j ≠ i → (bank (b^2) a x.1).2 j = (bank (b^2) a y.1).2 j := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Restore Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coordinate equality on the complete output space, allowing arbitrary
coefficients on the compacted words of each row. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}
abbrev Board (K k m w c : ℕ) := Rows m K (2^PulseRoute.widthN (k+m)) (2^w) c

def counts (v : Board K k m w c) := fun i => (v i).n

def amplitude (b : ℕ) (v : Board K k m w c) (f : Parts w (counts v)) :=
  ∏ i, PulseSlot.branch b (v i).values (v i).label (f i)

theorem assigned (b : ℕ) {v : Board K k m w c} (hu : Unique q) (hl : Fits q x (counts v))
    (f : Parts w (counts v)) (i : Fin m) :
    (((v i).row (f i)).src b (cap_letters w) (by positivity)).2 =
      (bank (b^2) q (out (b^2) q x f)).2 i := by sorry

theorem at_row (v : Board K k m w c) (h : field k m w b ≤ n) (i : Fin m) :
    ReachPad h (rest (v i) b (cap_letters w) (by positivity)) =
      ∑ z : Tableaux.Word (v i).n (2*2^w), PulseSlot.branch b (v i).values (v i).label z •
        ket (PulseSlot.padInput h (bits (w:=w) (b:=b)
          (((v i).row z).src b (cap_letters w) (by positivity)).2)) := by sorry

theorem labels {v : Board K k m w c} (h : field k m w b ≤ n)
    (hu : Unique q) (hl : Fits q x (counts v)) (f : Parts w (counts v)) (i : Fin m) :
    PulseSlot.padInput h (bits (w:=w) (b:=b)
      (((v i).row (f i)).src b (cap_letters w) (by positivity)).2) =
    read (rows m n) (data b n q (out (b^2) q x f) ∘ perm m h) i := by sorry

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Digital Pulse Edge TM Route Updated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The Gram matrix of arbitrary intermediate row states agrees with that of the logical table slice. This includes dirty scratch produced by failed calls. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

def updated (K b q N : ℕ) (a : Requests p g) (i : Fin g) (x : Pair k l p w)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c))
    (X : Space (frame k g K w b q c N)) :=
  mark K b q N a x.1 (BitCircuit.code x.2) v z
    (state (Hot.rows g (frame k g K w b q c N))
      (Function.update (fun j => ket (fields K b q N a x.1 v z j)) i X))

theorem compare_updated (K b q N : ℕ) (a : Requests p g) (i : Fin g) (x y : Pair k l p w)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c))
    (X Y : Space (frame k g K w b q c N)) :
    ⟪updated K b q N a i x v z X,updated K b q N a i y v z Y⟫_ℂ =
      if fixedLabel a i b x = fixedLabel a i b y then ⟪X,Y⟫_ℂ else 0 := by sorry

theorem disjoint (K b q N : ℕ) (a : Requests p g) (x y : Pair k l p w)
    (v : Header (ticks c)) {z z' : Fin g → Planes (2^w) (2*c)} (hn : z ≠ z')
    (X Y : Space (g*frame k g K w b q c N)) :
    ⟪mark K b q N a x.1 (BitCircuit.code x.2) v z X,
      mark K b q N a y.1 (BitCircuit.code y.2) v z' Y⟫_ℂ = 0 := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Restore Expand
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The row product expands exactly in the routed word basis. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

theorem expand_rows {ι : Fin m → Type} [∀ i, Fintype (ι i)]
    (a : ∀ i, ι i → ℂ) (y : ∀ i, ι i → Space n) :
    state (rows m n) (fun i => ∑ j, a i j • y i j) =
      ∑ f : ∀ i, ι i, (∏ i, a i (f i)) • state (rows m n) (fun i => y i (f i)) := by sorry

def product (b : ℕ) (h : field k m w b ≤ n) (v : Board K k m w c) :=
  state (rows m n) (fun i => ReachPad h (rest (v i) b (cap_letters w) (by positivity)))

theorem expansion {v : Board K k m w c} (h : field k m w b ≤ n)
    (hu : Unique q) (hl : Fits q x (counts v)) :
    product b h v =
      ∑ f : Parts w (counts v), amplitude b v f •
        ket (data b n q (out (b^2) q x f) ∘ perm m h) := by sorry

theorem routed {v : Board K k m w c} (h : field k m w b ≤ n)
    (hu : Unique q) (hl : Fits q x (counts v)) :
    PulseRoutePlace.transport (perm m h) (product b h v) =
      ∑ f : Parts w (counts v), amplitude b v f • ket (data b n q (out (b^2) q x f)) := by sorry

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Digital Pulse Edge TM Route Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A norm identity transfers all intermediate coherent row data from the physical sorter to the mathematical slice. No triangle loss over words or coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

theorem norm_of_inner {x : Space n} {y : Space m} (h : ⟪x,x⟫_ℂ = ⟪y,y⟫_ℂ) :
    ‖x‖ = ‖y‖ := by sorry

theorem norm_exchange {I : Type} [Fintype I] (A : I → Space t → Space n)
    (B : I → Space t → Space m) (x y : I → Space t) (f h : I → ℂ)
    (hAB : ∀ i j X Y, ⟪A i X,A j Y⟫_ℂ = ⟪B i X,B j Y⟫_ℂ) :
    ‖(∑ i, f i • A i (x i)) - ∑ i, h i • A i (y i)‖ =
    ‖(∑ i, f i • B i (x i)) - ∑ i, h i • B i (y i)‖ := by sorry

def restoredRow (K k g w b q c N : ℕ) :=
  PulseRoutePlace.transport (Binary.Order.extend
    (ports (2^widthN (k+g)) (2^(w+1)) (2^w) b c).symm
    (fromPort K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c N))

def stack (K b q c N : ℕ) (a : Requests p g) (i : Fin g) (x : Pair k l p w)
    (X : Space (frame k g K w b q c N)) :=
  tagged (fixedLabel a i b x) (restoredRow K k g w b q c N X)

theorem exchange (K b q N : ℕ) (a : Requests p g) (i : Fin g)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c))
    (x y : Pair k l p w → Space (frame k g K w b q c N)) (f h : Pair k l p w → ℂ) :
    ‖(∑ j, f j • updated K b q N a i j v z (x j)) -
      ∑ j, h j • updated K b q N a i j v z (y j)‖ =
    ‖(∑ j, f j • stack K b q c N a i j (x j)) -
      ∑ j, h j • stack K b q c N a i j (y j)‖ := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Restore Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The changed physical source is explicit, with exactly the same
requests, reconstructed overflow letters and clean work registers. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Reassemble
open Model Control NandCompiler
open RoutingRecord (Word)
open PulseSparse (Requests)
open PulseRoute (Source Unique position bank mask packed cells index spill back payload)
open PulseCompact (letters)
open scoped Classical
variable {p k K m w B n b d κ τ : ℕ}
variable {q : Requests p m} {x : Source p w k} {l : Fin m → ℕ}

open PulseSlot (Slice Row cap_letters)
open RowMove.Hold (rest)
open Hot (rows)
open GridTensorCore (state state_at read read_at)
open GroupRows (field perm bits data)
open PulseRoutePlace (transport_ket)
open ClockLift.Cell (Rows tailState)
variable {c j N : ℕ}

open Tape (attach attach_at)
open Window (input prepare embed)
open Retained (front)
variable {s : ℕ}

theorem distribute {ι : Type*} [Fintype ι] (z : Space s) (a : ι → ℂ) (v : ι → Space n) :
    attach z (∑ i, a i • v i) = ∑ i, a i • attach z (v i) := by sorry

def restored (b n : ℕ) (q : Requests p m) (x : Source p w k) (z : Space s)
    (v : Board K k m w c) :=
  ∑ f : Parts w (counts v), amplitude b v f • Window.input (m*n) (b^2) q (out (b^2) q x f) z

theorem forward {v : Board K k m w c} (h : field k m w b ≤ n)
    (hu : Unique q) (hl : Fits q x (counts v)) (z : Space s) :
    run (prepare s (m*n) k m p w (b^2)) (restored b n q x z v) =
      embed s h q x (attach z (product b h v)) := by sorry

theorem between {v y : Board K k m w c} (h : field k m w b ≤ n)
    (hu : Unique q) (hl : Fits q x (counts v)) (hy : Fits q x (counts y))
    (z : Space s) (U : Circuit (s+m*n)) :
    let C := Window.execute k m p w b s n h U
    let a := restored b n q x z v
    let f := restored b n q x z y
    let d := ‖run U (attach z (product b h v))-attach z (product b h y)‖
    ‖run C a - f‖ = d ∧ ‖run (dagger C) f - a‖ = d := by sorry

end FourierSchur.OriginalAlphabet.Reassemble

end
end

-- Digital Pulse Edge TM Route Stack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each ordered physical row performs the correct, densely addressed logical port operation, including all work bits. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open OriginalAlphabet.RowMove.Matrix (row)
def logicalRow (k K g w b q c : ℕ) (F : Circuit (N+1)) :=
  RowMove.Matrix.through coeff K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c F
abbrev fit (k K g w b q c N : ℕ) :
    rowWidth k g b w (2*c) (ticks c) ≤ frame k g K w b q c N :=
  cover K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c N
def physicalRow (k K g w b q c : ℕ) (F : Circuit (N+1)) :=
  row coeff K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c F

theorem tagged_pair {A B : Type} [Encoding A] [Encoding B] (x : A) (y : B) (h : width B ≤ N) :
    tagged (BitCircuit.code x) (ReachPad h (ket (BitCircuit.code y))) =
      ReachPad (Nat.add_le_add_left h (width A)) (ket (BitCircuit.code (x,y))) := by sorry

theorem stacked (K b q N : ℕ) (a : Requests p g) (i : Fin g) (x : Pair k l p w)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) :
    stack K b q c N a i x (ket (fields K b q N a x.1 v z i)) =
      ReachPad (Nat.add_le_add_left (fit k K g w b q c N) (idleWidth k l p w g b i))
        (ket (PulseSlot.tableBits a i b (v,z i) x.1 x.2)) := by sorry

theorem stack_run (K b q c : ℕ) (a : Requests p g) (i : Fin g) (x : Pair k l p w)
    (F : Circuit (N+1)) (X : Space (frame k g K w b q c N)) :
    run (beside (idleWidth k l p w g b i) (logicalRow k K g w b q c F))
      (stack K b q c N a i x X) =
      stack K b q c N a i x (run (physicalRow k K g w b q c F) X) := by sorry

theorem stacked_run (K b q : ℕ) (a : Requests p g) (i : Fin g) (x : Pair k l p w)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) (F : Circuit (N+1)) :
    stack K b q c N a i x (run (physicalRow k K g w b q c F) (ket (fields K b q N a x.1 v z i))) =
      run (beside (idleWidth k l p w g b i) (logicalRow k K g w b q c F))
        (ReachPad (Nat.add_le_add_left (fit k K g w b q c N) (idleWidth k l p w g b i))
          (ket (PulseSlot.tableBits a i b (v,z i) x.1 x.2))) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact norm of one physical row error equals the error of its logical table on arbitrary coherent word amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

abbrev PairAmp (k l p w : ℕ) := Pair k l p w → ℂ
abbrev Line (k g K w b q c N : ℕ) := Circuit (g*frame k g K w b q c N)

def table (K b q N : ℕ) (a : Requests p g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X : PairAmp k l p w) (D : Line k g K w b q c N) :=
  ∑ x, X x • mark K b q N a x.1 (BitCircuit.code x.2) v z
    (run D (state (Hot.rows g (frame k g K w b q c N))
      (fun j => ket (fields K b q N a x.1 v z j))))

def atRow (k K w b q c : ℕ) (i : Fin g) (F : Circuit (N+1)) :=
  place (Hot.bankLayout (Hot.rows g (frame k g K w b q c N)) i)
    (physicalRow k K g w b q c F)

theorem table_before (K b q N : ℕ) (a : Requests p g) (i : Fin g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X : PairAmp k l p w) :
    table K b q N a v z X [] = ∑ x, X x • updated K b q N a i x v z
      (ket (fields K b q N a x.1 v z i)) := by sorry

theorem simple_after (i : Fin g) (v : Fin g → Bits n) (D : Circuit n) :
    run (place (Hot.bankLayout (Hot.rows g n) i) D)
      (state (Hot.rows g n) (fun j => ket (v j))) =
      state (Hot.rows g n) (Function.update (fun j => ket (v j)) i (run D (ket (v i)))) := by sorry

theorem table_after (K b q : ℕ) (a : Requests p g) (i : Fin g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X : PairAmp k l p w) (F : Circuit (N+1)) :
    table K b q N a v z X (atRow k K w b q c i F) =
      ∑ x, X x • updated K b q N a i x v z
        (run (physicalRow k K g w b q c F) (ket (fields K b q N a x.1 v z i))) := by sorry

theorem table_norm (K b q : ℕ) (a : Requests p g) (i : Fin g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X Y : PairAmp k l p w) (F : Circuit (N+1)) :
    ‖table K b q N a v z X (atRow k K w b q c i F) - table K b q N a v z Y []‖ =
      ‖defect (beside (idleWidth k l p w g b i) (logicalRow k K g w b q c F))
        (Nat.add_le_add_left (fit k K g w b q c N) (idleWidth k l p w g b i))
        (PulseSlot.tableState a i b (v,z i) X) (PulseSlot.tableState a i b (v,z i) Y)‖ := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Orthogonal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Different retained coordinate samples stay exactly orthogonal, including every uncomputed scratch term. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

theorem samples_inj :
    Function.Injective (samples (g:=g) (r:=r) (κ:=2*c)) := by sorry

theorem table_orthogonal (K b q N : ℕ) (a : Requests p g)
    (v : Header (ticks c)) (X Y : PairAmp k l p w)
    {z y : Axis g (2^w) → ZMod (2^(2*c))} (hn : z ≠ y)
    (C D : Line k g K w b q c N) :
    ⟪table K b q N a v (samples z) X C,
      table K b q N a v (samples y) Y D⟫_ℂ = 0 := by sorry

theorem pythagoras {I : Type} [Fintype I] (x : I → Space n)
    (hx : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℂ = 0) :
    ‖∑ i, x i‖^2 = ∑ i, ‖x i‖^2 := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every digitized matrix sample contributes its own squared error. The equality is in the full physical norm, for arbitrary pairs of coherent wave packets. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

def grid (K b q N : ℕ) (a : Requests p (2^p)) (v : Header (ticks c))
    (X : GridAmplitudes k l p w (2*c)) (D : Line k (2^p) K w b q c N) :=
  ∑ z, table K b q N a v (samples z) (X z) D

theorem separated (K b q N : ℕ) (a : Requests p (2^p)) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) (C D : Line k (2^p) K w b q c N) :
    ‖grid K b q N a v X C - grid K b q N a v Y D‖^2 =
      ∑ z, ‖table K b q N a v (samples z) (X z) C - table K b q N a v (samples z) (Y z) D‖^2 := by sorry

theorem grid_loss_raw (K b q : ℕ) (i : Word p) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    ‖grid K b q N (allGroups p) v X (atRow k K w b q c i F) -
      grid K b q N (allGroups p) v Y []‖^2 =
    ∑ z, ‖defect (beside (idleWidth k l p w (2^p) b i) (logicalRow k K (2^p) w b q c F))
      (Nat.add_le_add_left (fit k K (2^p) w b q c N) (idleWidth k l p w (2^p) b i))
      (PulseSlot.tableState (allGroups p) i b (v,samples z i) (X z))
      (PulseSlot.tableState (allGroups p) i b (v,samples z i) (Y z))‖^2 := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Suffix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appending the same physical suffix to both applied lists leaves each coherent error unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

theorem table_suffix (K b q N : ℕ) (a : Requests p g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X Y : PairAmp k l p w)
    (C D V : Line k g K w b q c N) :
    ‖table K b q N a v z X (C++V) - table K b q N a v z Y (D++V)‖ =
      ‖table K b q N a v z X C - table K b q N a v z Y D‖ := by sorry

theorem suffix (K b q N : ℕ) (a : Requests p (2^p)) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) (C D V : Line k (2^p) K w b q c N) :
    ‖grid K b q N a v X (C++V) - grid K b q N a v Y (D++V)‖ =
      ‖grid K b q N a v X C - grid K b q N a v Y D‖ := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transfer the physical error to the canonical logical input of each pulse, including the complete coordinate register. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

variable {κ τ M : ℕ}
def logicalLoss (b : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice) (u : BitVec (τ+2))
    (X Y : GridAmplitudes k l p w κ) (e : rowWidth k (2^p) b w κ τ ≤ M) (T : Circuit M) :=
    let f := inputGrid (k:=k) (l:=l) (w:=w) (κ:=κ) (allGroups p) i b i dual y u
    let n := idleWidth k l p w (2^p) b i
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n T)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f X) (f Y)‖

theorem via_table (b : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice)
    (u : BitVec (τ+2)) (X Y : GridAmplitudes k l p w κ)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (T : Circuit M) :
    logicalLoss b i dual y u X Y e T ^2 =
      ∑ z, ‖defect (beside (idleWidth k l p w (2^p) b i) T)
        (Nat.add_le_add_left e (idleWidth k l p w (2^p) b i))
        (PulseSlot.tableState (allGroups p) i b (signals i dual y u z) (X z))
        (PulseSlot.tableState (allGroups p) i b (signals i dual y u z) (Y z))‖^2 := by sorry

theorem convert (b : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice)
    (u : BitVec (τ+2)) (X Y : GridAmplitudes k l p w κ)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (T : Circuit M) (x : ℝ) (hx : 0 ≤ x)
    (h : x^2 =
      ∑ z, ‖defect (beside (idleWidth k l p w (2^p) b i) T)
        (Nat.add_le_add_left e (idleWidth k l p w (2^p) b i))
        (PulseSlot.tableState (allGroups p) i b (PulseSlot.header dual y u,samples z i) (X z))
        (PulseSlot.tableState (allGroups p) i b (PulseSlot.header dual y u,samples z i) (Y z))‖^2) : x = logicalLoss b i dual y u X Y e T := by sorry

theorem grid_loss (K b q : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice) (u : BitVec (ticks c+2)) (X Y : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    ‖grid K b q N (allGroups p) (PulseSlot.header dual y u) X (atRow k K w b q c i F) -
      grid K b q N (allGroups p) (PulseSlot.header dual y u) Y []‖ =
    logicalLoss (M:=rowSize K (2^widthN (k+2^p)) (2^(w+1)) (2^w) b q c N) b i dual y u X Y (fit k K (2^p) w b q c N) (logicalRow k K (2^p) w b q c F) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Any partial execution of the promoted physical batch has the Gram matrix of the corresponding mathematical row product. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open Hot (bankLayout bankLayout_at)

theorem chain_rev (C : Circuit n) (l : List (Fin g)) :
    PulseGrid.chain (fun i => place (bankLayout (Hot.rows g n) i) C) l =
      Hot.batch (Hot.rows g n) (fun _ => C) l.reverse := by sorry

theorem product_eq (C : Circuit n) (v : Fin g → Space n) :
    run (PulseGrid.chain (fun i => place (bankLayout (Hot.rows g n) i) C) Finset.univ.toList)
      (state (Hot.rows g n) v) =
    run (PulseAddress.Bank.bank (fun _ : Fin g => C)) (state (Hot.rows g n) v) := by sorry

def applied (k K g w b q c : ℕ) (F : Circuit (N+1)) :=
  batch coeff g K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c F

theorem all_groups (K b q : ℕ) (v : Header (ticks c)) (X : GridAmplitudes k l p w (2*c))
    (F : Circuit (N+1)) :
    grid K b q N (allGroups p) v X
      (PulseGrid.chain (fun i : Word p => atRow k K w b q c i F) Finset.univ.toList) =
      grid K b q N (allGroups p) v X (applied k K (2^p) w b q c F) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Hybrid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform error over the actual order of the grouped loop. The telescoping sum includes every group and all retained amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

theorem combine {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K b q : ℕ) (v : Header (ticks c)) (F : Circuit (N+1))
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E) (x : E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      let y := groupProduct T l x
      ‖grid K b q N (allGroups p) v (f y) (atRow k K w b q c i F) -
        grid K b q N (allGroups p) v (f (T i y)) []‖ ≤ ε) (is : List (Word p)) :
    ‖grid K b q N (allGroups p) v (f x)
        (PulseGrid.chain (fun i : Word p => atRow k K w b q c i F) is) -
      grid K b q N (allGroups p) v (f (groupProduct T is x)) []‖ ≤ is.length*ε := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Super
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complete sorter and its inverse on coherent data, both orientations. The actual input includes both words and a single shared command with the raw coordinate data. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

abbrev side (l p w : ℕ) := width (Source p w l)
def super (K b q N : ℕ) (v : Header (ticks c)) (X : GridAmplitudes k l p w (2*c)) :=
  ∑ z, ∑ x, X z x •
    source K b q N (allGroups p) x.1 (BitCircuit.code x.2) v (samples z)

theorem scanned (hk : k ≤ K) (b q : ℕ) (hg : 1 ≤ 2^p)
    (v : Header (ticks c)) (X : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    let E := expose k K p w b q c (side l p w) N hg
    let C := dispatch k K p w b q c (side l p w) hg F
    let x := super K b q N v X
    run E x = grid K b q N (allGroups p) v X [] ∧
      run E (run C x) = grid K b q N (allGroups p) v X (applied k K (2^p) w b q c F) := by sorry

theorem measured (hk : k ≤ K) (b q : ℕ) (hg : 1 ≤ 2^p)
    (v : Header (ticks c)) (X Y : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    let C := dispatch k K p w b q c (side l p w) hg F
    let x := super K b q N v X
    let y := super K b q N v Y
    let R := PulseGrid.chain (fun i : Word p => atRow k K w b q c i F) Finset.univ.toList
    let d := ‖grid K b q N (allGroups p) v X R - grid K b q N (allGroups p) v Y []‖
    ‖run C x - y‖ = d ∧ ‖run (dagger C) y - x‖ = d := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Waves
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both choices of the active word map physical slice errors to the same group-cost function used in the paper's good-subspace estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

theorem waveLeft (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ H) (U : Circuit H)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (t : ℝ) (a : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y
    logicalLoss b a dual y (clockWord τ t) (f v) (f (guardedBlock k l op b t a v)) e V =
      PulseCompact.groupCost hr hb h U hg a dual y hk hl t v := by sorry

theorem waveRight (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ H) (U : Circuit H)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (t : ℝ) (a : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y
    logicalLoss b a dual y (clockWord τ t) (f v) (f (guardedBlock k l op b t a v)) e V =
      PulseCompact.groupCost hr hb h U hg a dual y hk hl t v := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All physical rows, including both reversals, contribute their own logical loss. The theorem uses arbitrary amplitudes and a shared retained clock. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

theorem loop_raw {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b q : ℕ) (dual : Bool) (y : PulseChoice)
    (v : BitVec (ticks c+2)) (F : Circuit (N+1))
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E) (x : E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      let z := groupProduct T l x
      logicalLoss (M:=rowSize K (2^widthN (k+2^p)) (2^(w+1)) (2^w) b q c N)
        b i dual y v (f z) (f (T i z)) (fit k K (2^p) w b q c N)
        (logicalRow k K (2^p) w b q c F) ≤ ε) :

    ‖grid K b q N (allGroups p) (PulseSlot.header dual y v) (f x)
        (PulseGrid.chain (fun i : Word p => atRow k K w b q c i F) Finset.univ.toList) -
      grid K b q N (allGroups p) (PulseSlot.header dual y v) (f (groupProduct T Finset.univ.toList x)) []‖ ≤
      ((2^p:ℕ):ℝ)*ε := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All physical rows, including both reversals, contribute their own logical loss. The theorem uses arbitrary amplitudes and a shared retained clock. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

theorem loop {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hk : k ≤ K) (hg : 1 ≤ 2^p) (b q : ℕ) (dual : Bool) (y : PulseChoice)
    (v : BitVec (ticks c+2)) (F : Circuit (N+1))
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E) (x : E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      let z := groupProduct T l x
      logicalLoss (M:=rowSize K (2^widthN (k+2^p)) (2^(w+1)) (2^w) b q c N)
        b i dual y v (f z) (f (T i z)) (fit k K (2^p) w b q c N)
        (logicalRow k K (2^p) w b q c F) ≤ ε) :

    ‖run (dispatch k K p w b q c (side l p w) hg F)
        (super K b q N (PulseSlot.header dual y v) (f x)) -
      super K b q N (PulseSlot.header dual y v) (f (groupProduct T Finset.univ.toList x))‖ ≤ ((2^p:ℕ):ℝ)*ε ∧
    ‖run (dagger (dispatch k K p w b q c (side l p w) hg F))
        (super K b q N (PulseSlot.header dual y v) (f (groupProduct T Finset.univ.toList x))) -
      super K b q N (PulseSlot.header dual y v) (f x)‖ ≤ ((2^p:ℕ):ℝ)*ε := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Rated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform row bound holds on every prefix of the real execution, with no dependence on a chosen basis vector. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

theorem rating (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ H) (U : Circuit H)
    (hu : CellWorks hr hb h U (2^p) q δ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) (a : Word p)
    (as : List (Word p)) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let x := groupProduct (guardedBlock k l op b t) as v
    PulseCompact.groupCost hr hb h U hg a dual y hk hl t x ≤
      rowBound k l hr op q (frac κ τ) t δ v := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complete left-word implementation for the grouped tensor pulse at an arbitrary retained time. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

theorem routeLeft (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b (2*c) (ticks c) ≤ H) (U : Circuit H)
    (hu : CellWorks hr hb h U (2^p) q δ) (hg : 1 ≤ 2^p)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (F : Circuit (N+1))
    (hf : faithful (k:=k) (m:=2^p) (w:=w) hr hb h U
      (fit k K (2^p) w b q c N) (logicalRow k K (2^p) w b q c F))
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    let V := dispatch k K p w b q c (side l p w) hg F
    let E := PulseSlot.header dual y (clockWord (ticks c) t)
    let x := super K b q N E (f v)
    let z := super K b q N E (f (groupedPulse k l op b t v))
    let ε := ((2^p:ℕ):ℝ) * rowBound k l hr op q (frac (2*c) (ticks c)) t δ v
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complete right-word implementation for the grouped tensor pulse at an arbitrary retained time. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

theorem routeRight (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b (2*c) (ticks c) ≤ H) (U : Circuit H)
    (hu : CellWorks hr hb h U (2^p) q δ) (hg : 1 ≤ 2^p)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (F : Circuit (N+1))
    (hf : faithful (k:=l) (m:=2^p) (w:=w) hr hb h U
      (fit l K (2^p) w b q c N) (logicalRow l K (2^p) w b q c F))
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    let V := dispatch l K p w b q c (side k p w) hg F
    let E := PulseSlot.header dual y (clockWord (ticks c) t)
    let x := super K b q N E (f v)
    let z := super K b q N E (f (groupedPulse k l op b t v))
    let ε := ((2^p:ℕ):ℝ) * rowBound k l hr op q (frac (2*c) (ticks c)) t δ v
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Promise
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual two Algorithm 7.2 support conditions remove both error tails. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

theorem promised (hr : 2*r ≤ b) (P : Pulse g r) (q j : ℕ) (t δ : ℝ)
    (v : W k l g r) (hv : Promise k l hr P q j t v) :
    groupedPulse k l P b t v = (P.groupH k l).U t v ∧
    (g:ℝ) * rowBound k l hr P q j t δ v = ‖v‖ * (g*δ) := by sorry

theorem fractionAt (c : ℕ) : frac (2*c) (ticks c) = Deploy.fractionAt c := by sorry

theorem live (p : ℕ) : 1 ≤ 2^p := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Bind Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact left-hand pulse on the two support conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

theorem bindLeft (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : inside K (2^w) b c ≤ extent K (2^w) b q c N)
    (hu : CellWorks hr hb (physical_room (cellOrder K (2^w) b c).symm h)
      (logical (cellOrder K (2^w) b c) h (token coeff K (2^w) b q c F)) (2^p) q δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y) q (Deploy.fractionAt c) t v) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    let V := dispatch k K p w b q c (side l p w) (live p) F
    let E := PulseSlot.header dual y (clockWord (ticks c) t)
    let x := super K b q N E (f v)
    let z := super K b q N E (f ((op.groupH k l).U t v))
    let ε := ‖v‖ * (((2^p:ℕ):ℝ) * δ)
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Bind Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact right-hand pulse on the two support conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

theorem bindRight (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : inside K (2^w) b c ≤ extent K (2^w) b q c N)
    (hu : CellWorks hr hb (physical_room (cellOrder K (2^w) b c).symm h)
      (logical (cellOrder K (2^w) b c) h (token coeff K (2^w) b q c F)) (2^p) q δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y) q (Deploy.fractionAt c) t v) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    let V := dispatch l K p w b q c (side k p w) (live p) F
    let E := PulseSlot.header dual y (clockWord (ticks c) t)
    let x := super K b q N E (f v)
    let z := super K b q N E (f ((op.groupH k l).U t v))
    let ε := ‖v‖ * (((2^p:ℕ):ℝ) * δ)
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Executable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dense routing with a single supplied data block per matrix and the concrete tensor-power machine. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

abbrev extra (hb : 2 ≤ b) (d : ℕ) := Deploy.wires hb d + Deploy.wires hb d
abbrev area (k l K p w q d : ℕ) (hb : 2 ≤ b) :=
  widthAt k (2^p) K p w b q d (side l p w) (extra hb d)
def execute (k l K p w q d : ℕ) (hb : 2 ≤ b) : Circuit (area k l K p w q d hb) :=
  dispatch k K p w b q d (side l p w) (live p) (ctrl hb d)

theorem calls (k l K p w q d : ℕ) (hb : 2 ≤ b) :
    Trace (ctrl hb d) (execute k l K p w q d hb) (2^p*q) := by sorry

theorem side_width (l p w : ℕ) : side l p w = l*(p+w+1) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Actual Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Closing the left pulse over the explicit coefficient and tensor machines. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

theorem executeLeft (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1)
    (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y)
      q (Deploy.fractionAt (Arithmetic.digits A C L)) t v) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) (2*d) ⟨p,rfl⟩ dual y
    let V := execute k l K p w q d hb
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := super K b q (extra hb d) E (f v)
    let z := super K b q (extra hb d) E (f ((op.groupH k l).U t v))
    let ε := ‖v‖ * (((2^p:ℕ):ℝ) * Real.exp (-A*L))
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Actual Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Closing the right pulse over the explicit coefficient and tensor machines. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

theorem executeRight (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1)
    (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y)
      q (Deploy.fractionAt (Arithmetic.digits A C L)) t v) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) (2*d) ⟨p,rfl⟩ dual y
    let V := execute l k K p w q d hb
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := super K b q (extra hb d) E (f v)
    let z := super K b q (extra hb d) E (f ((op.groupH k l).U t v))
    let ε := ‖v‖ * (((2^p:ℕ):ℝ) * Real.exp (-A*L))
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary printer and exact counts of all physical tensor and inverse calls. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

variable {S T J P R B Q D : ℕ → ℕ}
theorem side_fast (hk : Fast S) (hp : Fast P) (hw : Fast R) :
    Fast (fun z => side (S z) (P z) (R z)) := by sorry

theorem generated (hk : Fast S) (hl : Fast T) (hK : Fast J)
    (hp : Fast P) (hw : Fast R) (hg : Fast (fun z => 2^P z)) (hr : Fast (fun z => 2^R z))
    (hB : Fast B) (hb : ∀ z, 2 ≤ B z) (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hd : Fast D) :
    let x := fun z => area (S z) (T z) (J z) (P z) (R z) (Q z) (D z) (hb z)
    let a := fun z => execute (S z) (T z) (J z) (P z) (R z) (Q z) (D z) (hb z)
    Fast x ∧ Uniform parameters x a ∧ Uniform parameters x (fun z => dagger (a z)) := by sorry

theorem counted (k l K p w q d : ℕ) (hb : 2 ≤ b) :
    let V := execute k l K p w q d hb
    let F := Deploy.table hb d
    Trace (dagger F) V (2^p*q) ∧ Trace F (dagger V) (2^p*q) ∧
      Trace (Echo.Local.selected F) V (2^p*q) ∧
      Trace (dagger (Echo.Local.selected F)) (dagger V) (2^p*q) := by sorry

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end
