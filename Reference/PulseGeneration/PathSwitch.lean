import Reference.AlphabetCircuits.ClockStamped
import Reference.AlphabetCircuits.ClockFan
import Reference.AlphabetCircuits.Generators
import Reference.SparsePulses.PlaceProgram

-- Digital Pulse Edge TM Path Switch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Swap an arbitrary pair of data wires under any compiled predicate that is unaffected by this exchange. -/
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

open Echo (changeBits)
def controlled (a b f : Fin N) (hab : a ≠ b) (ha : f ≠ a) (hb : f ≠ b) : Circuit N :=
  [controlNot a b hab] ++ triple f b a hb ha hab.symm ++ [controlNot a b hab]

theorem controlled_run (a b f : Fin N) (hab : a ≠ b) (ha : f ≠ a) (hb : f ≠ b)
    (x : Bits N) :
    run (controlled a b f hab ha hb) (ket x) = ket (changeBits x a b (x f)) := by sorry

theorem controlled_join (a b : Fin n) (f : Fin m) (hab : a ≠ b) (x : Bits n) (y : Bits m) :
    run (controlled (left n m a) (left n m b) (right n m f)
      (fun he => hab (left_inj _ _ he)) (separate _ _ _ _).symm (separate _ _ _ _).symm)
      (ket (join x y)) =
      ket (join (changeBits x a b (y f)) y) := by sorry

def switch (h : Good n E) (a b : Fin n) (hab : a ≠ b) : Circuit (room n E) :=
  gate h ++ controlled (left n _ a) (left n _ b) (right n _ (tailBit E.cost))
    (fun he => hab (left_inj _ _ he)) (separate _ _ _ _).symm (separate _ _ _ _).symm ++ dagger (gate h)

theorem switch_cost (h : Good n E) (a b : Fin n) (hab : a ≠ b) :
    (switch h a b hab).length ≤ 24*E.cost+9 := by sorry

theorem switch_run (h : Good n E) (a b : Fin n) (hab : a ≠ b) (u : Bits n)
    (hx : ∀ i : Fin n, u i = x i.val)
    (hv : ∀ i : Fin n, changeBits u a b (E.test x) i = v i.val) (he : E.test v = E.test x) :
    run (switch h a b hab) (ReachPad (fits n E) (ket u)) =
      ReachPad (fits n E) (ket (changeBits u a b (E.test x))) := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Echo
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The controlled tensor arm is itself compiled. The charged calls below are the
actual backward and selected sublists of the underlying tensor list. -/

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

open DigitalPulse.Edge.Echo.Local (trigger selected)
open DigitalPulse.Edge.Scanned (substitute local_marks)
variable {T₀ : ∀ z, Circuit (M z)}

theorem local_trace (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (T : Circuit N) :
    let U := circuit Z A C a dual side V z (trigger T)
    let n := slots z*rounds z
    Trace (trigger T) U n ∧ Trace (dagger (trigger T)) (dagger U) n ∧
    Trace (dagger T) U n ∧ Trace T (dagger U) n ∧ Trace (selected T) U n ∧
    (trigger T).length ≤ 30*T.length := by sorry

def assembled (A C a : ℝ) (dual flip side : Bool) (Z : Request → ℤ) (T₀ : ∀ z, Circuit (M z)) :=
  ∃ (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
    let W := fun z => countWires A C a dual side z (M z+M z)
    let U := fun z => circuit Z A C a dual side V z (trigger (T₀ z))
    Fast W ∧ Generation.Uniform parameters W U ∧
    Generation.Uniform parameters W (fun z => dagger (U z)) ∧
    ∀ z : ℕ, let x := Fan.Request.input z
    let T := T₀ z
    let n := slots z * rounds z
    Trace (trigger T) (U z) n ∧ Trace (dagger (trigger T)) (dagger (U z)) n ∧
    Trace (dagger T) (U z) n ∧ Trace T (dagger (U z)) n ∧
    Trace (selected T) (U z) n ∧ (trigger T).length ≤ 30*T.length ∧
    (x.1 ≤ limit z → x.2.1 ≤ limit z → (power countPower:ℝ) ≤ a → 1 ≤ x.2.2.2.1 →
      (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
      RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
      ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
      active Z A C a dual flip side V z (trigger T) hL hj ∧
      (drive A C a dual V z).length + (dagger (drive A C a dual V z)).length ≤
        limit z*P.eval x.2.2.1)

theorem assemble (A C a : ℝ) (dual flip side : Bool)
    (hZ : Fast Z) (hm : Fast M) (ht : Generation.Uniform parameters _ T₀) :
    assembled A C a dual flip side Z T₀ := by sorry

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Switch TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Output-sensitive binary generation of every data permutation controlled by a read-only predicate. -/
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

variable {L W : ℕ → ℕ} {F : ℕ → Expr} {a b f : ∀ t, Fin (L t)}

theorem uniform_controlled (hn : Fast L)
    (ha : Fast (fun i => (a i).val)) (hb : Fast (fun i => (b i).val))
    (hf : Fast (fun i => (f i).val)) (hab : ∀ i, a i ≠ b i)
    (ha' : ∀ i, f i ≠ a i) (hb' : ∀ i, f i ≠ b i) :
    Uniform parameters L (fun i => controlled (a i) (b i) (f i) (hab i) (ha' i) (hb' i)) := by sorry

theorem uniform_switch (hn : Fast L) (he : Family F)
    (ha : Fast (fun i => (a i).val)) (hb : Fast (fun i => (b i).val))
    (h : ∀ i, Good (L i) (F i)) (hab : ∀ i, a i ≠ b i) :
    Uniform parameters (fun t => room (L t) (F t))
      (fun t => switch (h t) (a t) (b t) (hab t)) := by sorry

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single generated coefficient function works for *any* supplied tensor
implementation satisfying the analytic accuracy on the indicated input code. -/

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

open DigitalPulse.Edge (fractional coefficient_plan denom)
open DigitalPulse.Arithmetic (work gain bankWord digits)
open DigitalPulse.Edge.Binary.Order (ordered tensor at_request cell)
open DigitalPulse.Edge.Guard (packetBits Solves)
open DigitalPulse.Edge.Echo.Local (trigger)
open RowMove.Matrix (inside extent good)
open PulseSlot (rowAccuracy callFactor)
open scoped Classical
variable {b q : ℕ}

def valid (Z : Request → ℤ) : Prop :=
  ∀ (r q d : ℕ), 0 < r → 0 < q → r ≤ 2^d → q ≤ 2^d →
    |gain r q (2*d) (work d) (bankWord Z (DigitalPulse.Arithmetic.key r q d)).toInt -
      (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹

theorem coefficients : ∃ Z : Request → ℤ, Fast Z ∧ valid Z := by sorry

theorem cell_for {H Y L₀ : ℝ} (hZ : valid Z) (hH : 0 < H) (hY : 2 ≤ Y)
    (hL : 1 ≤ L₀) (hL' : 6*((H+2+4*Y+2)/Real.log 2 + 4) ≤ L₀)
    (g : ℕ) (hK : 0 < K) (hr : 0 < r) (hq : 0 < q)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (hbe : (b:ℝ) ≤ Real.exp (Y*L₀)) (hqe : (q:ℝ) ≤ Real.exp (Y*L₀))
    (he : digits H Y L₀ = c)
    (T : Circuit N) (hw : packetBits b c ≤ N)
    (hT : Solves hb hw T (Real.exp (-(H+1+Y+2)*L₀))) :
    ∃ h : RowMove.Matrix.inside K r b c ≤ RowMove.Matrix.extent K r b q c (N+N),
      good Z (trigger (ordered (tensor b c) hw T)) g hrb hb h (Real.exp (-H*L₀)) := by sorry

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Sample
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Implement the signed matrix sample by the gate list itself. The only surviving work bit records a failed comparison. -/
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

structure Port (n : ℕ) where
  b : ℕ
  p : ℕ
  a : ℕ
  y : ℕ
  z : ℕ
  s : ℕ
  pos : 0 < p
  table : Binary.result b p ≤ n
  xa : a+Nat.clog 2 b ≤ n
  ya : y+Nat.clog 2 b ≤ n
  sel : z < n
  draw : s+p ≤ n

namespace Port
variable (P : Port n)

def test := check P.b P.p (Nat.clog 2 P.b) P.y P.a P.z P.s
def msb := fetch P.b P.p (Nat.clog 2 P.b) P.y P.a P.z (P.p-1)

theorem test_good : Good n P.test := by sorry

theorem sign_good : Good n P.msb := by sorry

abbrev first := const true
abbrev mode := bit P.z

def width := max (max (room n first) (room n P.mode))
  (max (room n P.msb) (room n (neg P.test)))

theorem in₁ : room n first ≤ P.width := by sorry

theorem in₂ : room n P.mode ≤ P.width := by sorry

theorem in₃ : room n P.msb ≤ P.width := by sorry

theorem in₄ : room n (neg P.test) ≤ P.width := by sorry

def program : Circuit P.width :=
  waves (constant true) (atom P.sel) P.sign_good P.in₁ P.in₂ P.in₃ ++
    widen P.in₄ (gate P.test_good.neg)

theorem pad : n ≤ P.width := by sorry

def marked (d : Bits n) (b : Bool) :=
  ReachPad P.in₄ (ket (join d (label (neg P.test).cost b)))

theorem clean (d : Bits n) : P.marked d false = ReachPad P.pad (ket d) := by sorry

theorem action (d : Bits n) (hd : ∀ i : Fin n, d i = x i.val) :
    run P.program (ReachPad P.pad (ket d)) =
      (phase (x P.z) * sign (P.msb.test x)) • P.marked d (!P.test.test x) := by sorry

theorem signed {H : Block P.b P.p} (h : packed H x)
    (i j : Fin (addresses P.b))
    (hy : Reads x P.y (Nat.clog 2 P.b) i.val) (ha : Reads x P.a (Nat.clog 2 P.b) j.val)
    {u : Fin (2^P.p)} (hu : Reads x P.s P.p u.val)
    (d : Bits n) (hd : ∀ t : Fin n, d t = x t.val) :
    let w := paddedPart H i.val j.val (x P.z)
    run P.program (ReachPad P.pad (ket d)) =
      (phase (x P.z) * sign w.msb) • P.marked d (!(passed w u)) := by sorry

end Port

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact agreement with the level, precision, capacity, and repetition count
used by the real-time pulse estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 185000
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

open DigitalPulse.Edge (fractional coefficient_plan denom)
open DigitalPulse.Arithmetic (work gain bankWord digits)
open DigitalPulse.Edge.Binary.Order (ordered tensor at_request cell)
open DigitalPulse.Edge.Guard (packetBits Solves)
open DigitalPulse.Edge.Echo.Local (trigger)
open RowMove.Matrix (inside extent good)
open PulseSlot (rowAccuracy callFactor)
open scoped Classical
variable {b q : ℕ}

def target (A a : ℝ) := PulseAddress.accuracy (Tape.inner A) a
def rate (A a : ℝ) := rowAccuracy a (target A a)
def groups (z : ℕ) := Moments.groupCount (limit z) (Fan.Request.exponent z)

theorem rate_pos (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) : 0 < rate A a := by sorry

theorem digit_count (A a : ℝ) (z : ℕ) :
    digits (rate A a) (callFactor a) (level z) = depth A a z := by sorry

theorem positive_rank (z : ℕ) : 0 < rank z := by sorry

theorem room (z : ℕ) (hL : 240 ≤ level z) : 2*rank z ≤ capacity z := by sorry

theorem two (z : ℕ) (hL : 240 ≤ level z) : 2 ≤ capacity z := by sorry

theorem capacity_le (z : ℕ) (hL : 240 ≤ level z)
    (ha : (power countPower:ℝ) ≤ a) (hD : (dim z:ℝ) ≤ Real.exp (a*level z)) :
    (capacity z:ℝ) ≤ Real.exp (callFactor a*level z) := by sorry

theorem rounds_le (z : ℕ) (hL : 1 ≤ (level z:ℝ)) (ha : (power countPower:ℝ) ≤ a) :
    (rounds z:ℝ) ≤ Real.exp (callFactor a*level z) := by sorry

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Sample TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary TM2 printer, using no unitary advice, for the signed sample and its adjoint at any supplied physical addresses. -/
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

namespace Port
open OriginalAlphabet.Hot.Actual (fast_clog)
variable {L : ℕ → ℕ} {P : ∀ t, Port (L t)}

structure Addresses (P : ∀ t, Port (L t)) : Prop where
  length : Fast L
  b : Fast (fun t => (P t).b)
  p : Fast (fun t => (P t).p)
  a : Fast (fun t => (P t).a)
  y : Fast (fun t => (P t).y)
  z : Fast (fun t => (P t).z)
  s : Fast (fun t => (P t).s)

theorem Addresses.msb (h : Addresses P) : Family (fun t => (P t).msb) := by sorry

theorem Addresses.test (h : Addresses P) : Family (fun t => neg (P t).test) := by sorry

theorem Addresses.fast (h : Addresses P) : Fast (fun t => (P t).width) := by sorry

theorem uniform (h : Addresses P) :
    Uniform parameters (fun t => (P t).width) (fun t => (P t).program) := by sorry

theorem uniform_inverse (h : Addresses P) :
    Uniform parameters (fun t => (P t).width) (fun t => dagger (P t).program) := by sorry

end Port

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Valid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Calibration at precisely the widths and iteration count queried by the
printer, with the logical group count distinguished from the allocated table. -/

set_option autoImplicit false
set_option maxHeartbeats 225000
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

open DigitalPulse.Edge (fractional coefficient_plan denom)
open DigitalPulse.Arithmetic (work gain bankWord digits)
open DigitalPulse.Edge.Binary.Order (ordered tensor at_request cell)
open DigitalPulse.Edge.Guard (packetBits Solves)
open DigitalPulse.Edge.Echo.Local (trigger)
open RowMove.Matrix (inside extent good)
open PulseSlot (rowAccuracy callFactor)
open scoped Classical
variable {b q : ℕ}

def allowance (A a : ℝ) (z : ℕ) :=
  Real.exp (-(rate A a+1+callFactor a+2)*(level z:ℝ))
def error (A a : ℝ) (z : ℕ) := Real.exp (-rate A a*level z)

def accurate (A a : ℝ) (z : ℕ) (hL : 240 ≤ level z) (T : Circuit N) : Prop :=
  ∃ hw : packetBits (capacity z) (depth A a z) ≤ N, ∃ C : Circuit N,
    Solves (two z hL) hw C (allowance A a z) ∧
    ordered (tensor (capacity z) (depth A a z)) hw C = T

def guaranteed (Z : Request → ℤ) (A a : ℝ) (z : ℕ) (hL : 240 ≤ level z) (T : Circuit N) :=
  ∃ h : RowMove.Matrix.inside (limit z) (rank z) (capacity z) (depth A a z) ≤
      RowMove.Matrix.extent (limit z) (rank z) (capacity z) (rounds z) (depth A a z) (N+N),
    good Z (trigger T) (groups z) (room z hL) (two z hL) h (error A a z)

theorem calibrate (hZ : valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (z : ℕ) (H : PulseGrid.evolutionReady a (target A a) (level z))
    (hD : (dim z:ℝ) ≤ Real.exp (a*level z))
    (T : Circuit N) (hT : accurate A a z H.1 T) :
    guaranteed Z A a z H.1 T := by sorry

end Request
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Registers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A contiguous matrix and two little-endian addresses with a fresh real/imaginary coin and uniform signed-word sample. -/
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
variable {n j k : ℕ}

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

namespace Packed
open OriginalAlphabet.Hot.Actual (fast_clog)

abbrev w (b : ℕ) := Nat.clog 2 b
abbrev registers (b p : ℕ) := Binary.result b p + (w b+(w b+(1+p)))

def stage (b p : ℕ) (hp : 0 < p) : Port (registers b p) where
  b := b
  p := p
  a := Binary.result b p
  y := Binary.result b p+w b
  z := Binary.result b p+w b+w b
  s := Binary.result b p+w b+w b+1
  pos := hp
  table := Nat.le_add_right _ _
  xa := by unfold registers w; omega
  ya := by unfold registers w; omega
  sel := by unfold registers; omega
  draw := by unfold registers; omega

def digits (m k : ℕ) : Bits m := fun i => k.testBit i.val
def field (H : Block b p) (j : Fin (addresses b)) (i : Fin (addresses b)) (z : Bool)
    (u : Fin (2^p)) : Bits (registers b p) :=
  join (Binary.matrix H) (join (digits (w b) j.val)
    (join (digits (w b) i.val) (join (fun _ : Fin 1 => z) (digits p u.val))))

def read (s : Bits n) (k : ℕ) := if h : k < n then s ⟨k,h⟩ else false

theorem read_index (s : Bits n) (i : Fin n) : read s i.val = s i := by sorry

theorem read_left (s : Bits n) (u : Bits m) (i : ℕ) (hi : i < n) :
    read (join s u) i = s ⟨i,hi⟩ := by sorry

theorem read_right (s : Bits n) (u : Bits m) (i : ℕ) (hi : i < m) :
    read (join s u) (n+i) = read u i := by sorry

theorem reads (H : Block b p) (j i : Fin (addresses b)) (z : Bool) (u : Fin (2^p)) :
    let x := read (field H j i z u)
    let a := Binary.result b p
    packed H x ∧ Reads x a (w b) j.val ∧ Reads x (a+w b) (w b) i.val ∧
      x (a+w b+w b) = z ∧ Reads x (a+w b+w b+1) p u.val := by sorry

end Packed

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! No branchwise normalization is required by the physical row.
Its starting mass is the norm on the corresponding retained word label. -/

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
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ} {x : Input}

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

theorem mass (x : Slice K D r (2*c) (ticks c)) (hx : x.actual)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ B) (hb : 2 ≤ B) (N q : ℕ) :
    ‖inputs B q N hu hp x‖ = ‖x.target hr hb‖ := by sorry

theorem bound {α : Type} [Fintype α] {f : α → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∑ i, (f i)^2 ≤ δ^2) (i : α) : f i ≤ δ := by sorry

theorem unit [NeZero r] (x : Slice K D r (2*c) (ticks c)) (hx : x.actual)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ B) (hb : 2 ≤ B) (N q : ℕ)
    (h : ∑ i, ‖x.values i‖^2 ≤ 1) : ‖inputs B q N hu hp x‖ ≤ 1 := by sorry

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Sample All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary paired key prints the complete signed-entry sampling circuit for every dimension and word precision, including all padding addresses. -/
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
variable {n j k : ℕ}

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

namespace Packed
open OriginalAlphabet.Hot.Actual (fast_clog)

theorem sampled (hp : 0 < p) (H : Block b p) (j i : Fin (addresses b))
    (z : Bool) (u : Fin (2^p)) :
    let P := stage b p hp
    let d := field H j i z u
    let g := paddedPart H i.val j.val z
    run P.program (ReachPad P.pad (ket d)) =
      (phase z * sign g.msb) • P.marked d (!(passed g u)) := by sorry

variable {B J : ℕ → ℕ}

theorem stage_fast (hb : Fast B) (hp : Fast J) (hj : ∀ t, 0 < J t) :
    Port.Addresses (fun t => stage (B t) (J t) (hj t)) := by sorry

def sample (k : ℕ) := stage (k.unpair.1+2) (k.unpair.2+3) (by omega)
def sampleWidth (k : ℕ) := (sample k).width
def sampler (k : ℕ) : Circuit (sampleWidth k) := (sample k).program

theorem generated :
    Fast sampleWidth ∧ Uniform parameters sampleWidth sampler ∧
    Uniform parameters sampleWidth (fun k => dagger (sampler k)) := by sorry

end Packed

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Loss
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At every nonviolating sample, including empty slices, the emitted row
approximately implements the selected tensor action and bypasses overflow. -/

set_option autoImplicit false
set_option maxHeartbeats 190000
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

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass tensor)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

def evolve (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin p) (t : ℝ) (v : Point p r)
    (x : Slice K D r κ τ) : Slice K D r κ τ :=
  {x with values := if B^2 < x.n then x.values else tensor x.n P a t v *ᵥ x.values}

theorem normed (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin p) (t : ℝ) (v : Point p r)
    (x : Slice K D r κ τ) :
    ∑ i, ‖(evolve B P a t v x).values i‖^2 = ∑ i, ‖x.values i‖^2 := by sorry

theorem actual (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin p) (t : ℝ) (v : Point p r)
    (x : Slice K D r κ τ) (hx : x.actual) : (evolve B P a t v x).actual := by sorry

theorem loss_bound {I J : Type} [Fintype I] [Fintype J] (f l : J → ℂ) (w : I → ℝ)
    (hδ : 0 ≤ δ) (hf : ∑ i, ‖f i‖^2 ≤ 1) (hz : l = 0)
    (h : ∑ i, (w i)^2 ≤ (∑ i, ‖f i‖^2)*δ^2 + 4*(∑ i, ‖l i‖^2)) (i : I) : w i ≤ δ := by sorry

theorem single [NeZero r] {F : Circuit (N+1)} {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    (hw : good Z F p hr hb h δ) (hg : ∃ j : ℕ, p = 2^j) (hδ : 0 ≤ δ)
    (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin p) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (z : Axis p r → ZMod (2^(2*c))) (v : Point p r) (hv : v ∈ box z)
    (hn : n ≤ K) (hd : n < D) (f : Word n (2*r) → ℂ) (i : Option (Word n (2*r)))
    (h₁ : ∑ i, ‖f i‖^2 ≤ 1)
    (he : 0 < n → v ∉ violation hr (chosen r hg dual y) q (frac (2*c) (ticks c)) t a) :
    let R := DigitalPulse.Arithmetic.register a dual y n (clockWord (ticks c) t) z
    let w := if B^2 < n then f else PulseCompact.tensor n (chosen r hg dual y) a t v *ᵥ f
    ‖run (row Z K D u r B q c F) (inputs B q N hu hp (sl hn hd R f i)) -
      inputs B q N hu hp (sl hn hd R w i)‖ ≤ δ := by sorry

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A data word may sit at any offset, with arbitrary earlier registers and later ancillas untouched. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

structure Window (n m : ℕ) where
  a : ℕ
  bound : a + m ≤ n
  pos : 0 < m

namespace Window
variable (W : Window n m)

def atBit (i : Fin m) : Fin n := ⟨W.a+i.val, by have := W.bound; omega⟩

theorem inj : Function.Injective W.atBit := by sorry

def first (t : ℕ) (i : Fin m) := left n (m+t) (W.atBit i)
def second (n t : ℕ) (i : Fin m) := right n (m+t) (left m t i)
theorem apart (t : ℕ) (i j : Fin m) : W.first t i ≠ second n t j := by sorry

structure Bank (W : Window n m) where
  bits : Bits m → Bits n
  data : ∀ u i, bits u (W.atBit i) = u i
  fixed : ∀ u v i, (∀ j, i ≠ W.atBit j) → bits u i = bits v i

namespace Bank
variable {W : Window n m} (C : W.Bank)

theorem bits_inj : Function.Injective C.bits := by sorry

def raw (u v : Bits m) (z : Bits t) := join (C.bits u) (join v z)

theorem raw_left (u v : Bits m) (z : Bits t) (i : Fin m) :
    C.raw u v z (W.first t i) = u i := by sorry

theorem raw_right (u v : Bits m) (z : Bits t) (i : Fin m) :
    C.raw u v z (second n t i) = v i := by sorry

theorem raw_ext {x : Bits (n+(m+t))} (u v : Bits m) (z : Bits t)
    (ha : ∀ i, x (W.first t i) = u i)
    (hb : ∀ i, x (second n t i) = v i)
    (hc : ∀ i, (∀ j, i ≠ W.first t j) → (∀ j, i ≠ second n t j) →
      x i = C.raw (zeros _) (zeros _) z i) :
    x = C.raw u v z := by sorry

end Bank
end Window

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Branch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clock word and sampled data in the row are exactly the encoded values
from the selected physical branch. -/

set_option autoImplicit false
set_option maxHeartbeats 215000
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

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

open Active (stamp)
variable {F : Circuit (N+1)}

def wave (c : ℕ) (dual : Bool) (y : PulseChoice) (t : ℝ) := header dual y (clockWord (ticks c) t)

def observed (a : Fin g → Fin p) (z : Axis p r → ZMod (2^(2*c))) :=
  fun i => samples z (a i)

def update (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin g → Fin p) (t : ℝ) (v : Point p r)
    (x : Rows g K D r c) : Rows g K D r c :=
  fun i => evolve B P (a i) t v (x i)

theorem relabel_input {C : Circuit N} {α : Type} (f : α → Space N)
    {x x' y y' : α} (h : ‖run C (f x) - f y‖ ≤ δ) (hx : x = x') (hy : y = y') :
    ‖run C (f x') - f y'‖ ≤ δ := by sorry

theorem branch [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    (hw : good Z F p hr hb h δ) (hg : ∃ j : ℕ, p = 2^j) (hδ : 0 ≤ δ)
    (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin g → Fin p) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (z : Axis p r → ZMod (2^(2*c))) (v : Point p r) (hv : v ∈ box z)
    (x : Rows g K D r c) (i : Fin g) (h₁ : ∑ j, ‖(x i).values j‖^2 ≤ 1)
    (he : 0 < (x i).n →
      v ∉ violation hr (chosen r hg dual y) q (frac (2*c) (ticks c)) t (a i)) :
    let J := stamp (wave c dual y t) (observed a z)
    let w := update B (chosen r hg dual y) a t v x
    ‖run (row Z K D u r B q c F) (inputs B q N hu hp (J x i)) -
      inputs B q N hu hp (J w i)‖ ≤ δ := by sorry

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Bank Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Any external Boolean test stable under data replacement can control a clean exchange with the freshly drawn address. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

namespace Window.Bank
variable {W : Window n m} (C : W.Bank)

theorem raw_fixed (u v : Bits m) (z : Bits t) (i : Fin (n+(m+t)))
    (ha : ∀ j, i ≠ W.first t j) (hb : ∀ j, i ≠ second n t j) :
    C.raw u v z i = C.raw (zeros _) (zeros _) z i := by sorry

def middle (k : ℕ) (u v : Bits m) (z : Bits t) (f : Bool) :=
  C.raw (partialSwap k u v f) (partialSwap k v u f) z

theorem middle_step (k : ℕ) (hk : k < m) (u v : Bits m) (z : Bits t) (f : Bool) :
    changeBits (C.middle k u v z f) (W.first t (wire W.pos k)) (second n t (wire W.pos k)) f =
      C.middle (k+1) u v z f := by sorry

end Window.Bank

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Groups
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A simultaneous error estimate for all the literal protected rows at the
same signed time, with the spectator labels and overflow branch retained. -/

set_option autoImplicit false
set_option maxHeartbeats 215000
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

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

open Active (stamp)
variable {F : Circuit (N+1)}

theorem simultaneous (Z : Request → ℤ) (B q : ℕ) (F : Circuit (N+1))
    (hu : 2*r ≤ u) (hp : 0 < u) (x y : Rows g K D r c)
    (hx : ∀ i, ‖inputs B q N hu hp (x i)‖ ≤ 1)
    (hy : ∀ i, ‖inputs B q N hu hp (y i)‖ ≤ 1)
    (he : ∀ i, ‖run (row Z K D u r B q c F) (inputs B q N hu hp (x i)) -
       inputs B q N hu hp (y i)‖ ≤ δ) :
    let C : Circuit (g*rowSize K D u r B q c N) := batch Z g K D u r B q c F
    ‖run C (rowState N B q hu hp x) - rowState N B q hu hp y‖ ≤ g*δ := by sorry

theorem ready [NeZero r] (hr : 2*r ≤ B) (hb : 2 ≤ B)
    (hu : 2*r ≤ u) (hp : 0 < u) (N q : ℕ)
    (v : Header (ticks c)) (b : Fin g → Planes r (2*c)) (x : Rows g K D r c)
    (h : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1) (i : Fin g) :
    ‖inputs B q N hu hp (stamp v b x i)‖ ≤ 1 := by sorry

theorem updated (B : ℕ) (P : HaarPulse.Pulse p r) (a : Fin g → Fin p) (t : ℝ) (v : Point p r)
    (x : Rows g K D r c) (h : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1) :
    ∀ i, ∑ j, ‖(update B P a t v x i).values j‖^2 ≤ 1 := by sorry

theorem all [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    (hw : good Z F p hr hb h δ) (hg : ∃ j : ℕ, p = 2^j) (hδ : 0 ≤ δ)
    (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin g → Fin p) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (z : Axis p r → ZMod (2^(2*c))) (v : Point p r) (hv : v ∈ box z)
    (x : Rows g K D r c) (h₁ : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1)
    (he : ∀ i, 0 < (x i).n →
      v ∉ violation hr (chosen r hg dual y) q (frac (2*c) (ticks c)) t (a i)) :
    let J := stamp (wave c dual y t) (observed a z)
    let w := update B (chosen r hg dual y) a t v x
    let C : Circuit (g*rowSize K D u r B q c N) := batch Z g K D u r B q c F
    ‖run C (rowState N B q hu hp (J x)) - rowState N B q hu hp (J w)‖ ≤ g*δ := by sorry

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Bank Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A reversible word exchange shares its scratch across all wires. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

namespace Window.Bank
variable {W : Window n m} (C : W.Bank)

def move (W : Window n m) (h : Good (n+(m+t)) E) (k : ℕ) :=
  switch h (W.first t (wire W.pos k)) (second n t (wire W.pos k)) (W.apart _ _ _)

def exchange (W : Window n m) (h : Good (n+(m+t)) E) :=
  (List.range m).flatMap (move W h)

theorem cost (W : Window n m) (h : Good (n+(m+t)) E) :
    (exchange W h).length ≤ m*(24*E.cost+9) := by sorry

theorem run_exchange (h : Good (n+(m+t)) E) (u v : Bits m) (z : Bits t) (f : Bool)
    (hs : ∀ a b, E.test (read (C.raw a b z)) = f) :
    run (exchange W h) (ReachPad (fits _ E) (ket (C.raw u v z))) =
      ReachPad (fits _ E) (ket (if f then C.raw v u z else C.raw u v z)) := by sorry

end Window.Bank

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error in both directions for the compiled pulse on joint data, including
the literal supplied endpoint register, samples and cleared work regions. -/

set_option autoImplicit false
set_option maxHeartbeats 215000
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

open RowMove.Matrix (rowSize batch)
open DigitalPulse.Arithmetic (Request)
open Tape (attach)
open Cell (Rows tailState rowState)
variable {D N B q u : ℕ} {Z : Request → ℤ}
namespace Loss

open DigitalPulse.Edge (lossPart violation frac)
open RowMove.Matrix (sl inputs row good)
open PulseSlot (Slice)
open PulseCompact (packetPart packet_mass selected_mass)
open DigitalPulse.Arithmetic (register)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open scoped Classical _root_.Matrix
variable {δ t : ℝ} {p : ℕ}

open Active (stamp)
variable {F : Circuit (N+1)}

theorem both (U : Circuit m) (x y : Space m) (v : Space n) (s : ℝ)
    (he : ‖run U x-y‖ = ‖v‖*s) (hs : s ≤ δ) :
    ‖run U x-y‖ ≤ ‖v‖*δ ∧ ‖run (dagger U) y-x‖ ≤ ‖v‖*δ := by sorry

theorem applied [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    (hw : good Z F p hr hb h δ) (hg : ∃ j : ℕ, p = 2^j) (hδ : 0 ≤ δ)
    (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin g → Fin p) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (z : Axis p r → ZMod (2^(2*c))) (v : Point p r) (hv : v ∈ box z)
    (x : Rows g K D r c) (h₁ : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1)
    (he : ∀ i, 0 < (x i).n →
      v ∉ violation hr (chosen r hg dual y) q (frac (2*c) (ticks c)) t (a i))
    {U : Circuit (Active.extent m n g K D u r B q c N)}
    {X : Space (m+n*span c)}
    (hU : Active.Law Z m n g K D u r B q c F U X (wave c dual y t)) :
    let w := update B (chosen r hg dual y) a t v x
    let inp := Active.input m n g r c (observed a z) X
    let s := attach inp (tailState N B q hu hp x)
    let s' := attach inp (tailState N B q hu hp w)
    ‖run U s-s'‖ ≤ ‖inp‖*(g*δ) ∧ ‖run (dagger U) s'-s‖ ≤ ‖inp‖*(g*δ) := by sorry

end Loss
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Bank TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniformity for a bounded loop of controlled swaps uses a single address calculation on a nested binary key. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

def Direct (F : ℕ → Expr) := ∀ {i : ℕ → ℕ}, Fast i → Printable (fun q => F (i q))

namespace Direct
variable {G H : ℕ → Expr} {J : ℕ → ℕ}

theorem family (h : Direct G) : Family G := by sorry

theorem comp (h : Direct G) (hj : Fast J) : Direct (fun q => G (J q)) := by sorry

theorem neg (h : Direct G) : Direct (fun q => Tests.neg (G q)) := by sorry

theorem meet (h : Direct G) (g : Direct H) : Direct (fun q => Tests.meet (G q) (H q)) := by sorry

theorem either (h : Direct G) (g : Direct H) : Direct (fun q => Tests.either (G q) (H q)) := by sorry

theorem atom (h : Fast J) : Direct (fun q => bit (J q)) := by sorry

theorem constant (v : Bool) : Direct (fun _ => const v) := by sorry

end Direct

namespace Window.Bank

theorem floor_cost (W : Window n m) (h : Good (n+(m+t)) E) :
    m ≤ (exchange W h).length := by sorry

variable {L M T : ℕ → ℕ} {U : ∀ q, Window (L q) (M q)} {G : ℕ → Expr}

theorem uniform (hn : Fast L) (hm : Fast M) (ht : Fast T)
    (ha : Fast (fun q => (U q).a)) (hg : Direct G)
    (h : ∀ q, Good (L q+(M q+T q)) (G q)) :
    Uniform parameters (fun q => room (L q+(M q+T q)) (G q))
      (fun q => exchange (U q) (h q)) := by sorry

end Window.Bank

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Chronological visits to the same tape. The time digit is the slowest
counter, followed by the outer factor, repetition, and G.1 pulse. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

def repeats (A a : ℝ) (x : Input) :=
  repetitions (All.L (Tape.request x)) (PulseAddress.accuracy (Tape.inner A) a+1) a

def size (A C a : ℝ) (dual : Bool) (x : Input) :=
  Tape.index A C a dual x * repeats A a x

def lookup (t N j : ℕ) := j / t / N * t + j % t

def atTime (A C a : ℝ) (dual : Bool) (x : Input) (j : ℕ) : Fin (Tape.index A C a dual x) :=
  SignalCopy.loc (Port.positive A C a dual x)
    (lookup (PulseAddress.total (All.L (Tape.request x))) (repeats A a x) j)

def number {d o N t : ℕ} (h : Fin d) (u : Fin o) (n : Fin N) (i : Fin t) :=
  ((h.val*o+u.val)*N+n.val)*t+i.val

theorem number_lt {d o N t : ℕ} (h : Fin d) (u : Fin o) (n : Fin N) (i : Fin t) :
    number h u n i < d*(o*t)*N := by sorry

theorem exact_lookup {d o N t : ℕ} (h : Fin d) (u : Fin o) (n : Fin N) (i : Fin t) :
    lookup t N (number h u n i) = h.val*(o*t)+(u.val*t+i.val) := by sorry

theorem numbered (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (n : Fin (repeats A a x)) (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :
    number h u n i < size A C a dual x ∧
      atTime A C a dual x (number h u n i) = All.address h u i := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Draw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform binary transform on fresh qubits prepares a normalized sum over any bijective decoding of the sample space. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open UniformDigitCoin (join_eq)
namespace Draw

def weight (t : ℕ) := ((Real.sqrt 2:ℂ)^t)⁻¹

theorem weight_sq (t : ℕ) : star (weight t) * weight t = ((2:ℂ)^t)⁻¹ := by sorry

theorem ket_delta (x y : Bits n) :
    ⟪ket x,ket y⟫_ℂ = if x = y then 1 else 0 := by sorry

theorem digits_inj (m : ℕ) :
    Function.Injective (fun x : Fin (2^m) => digits m x.val) := by sorry

def bits (m : ℕ) : Fin (2^m) ≃ Bits m :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨digits_inj m,by simp [Bits]⟩)

def prepare (n t : ℕ) := PulseCompact.beside n (BinaryQFT.transform t)

theorem prepare_cost (n t : ℕ) : (prepare n t).length ≤ t^2+t := by sorry

theorem uniform {L T : ℕ → ℕ} (hn : Fast L) (ht : Fast T) :
    Uniform parameters (fun q => L q+T q) (fun q => prepare (L q) (T q)) := by sorry

theorem prepared {α : Type} [Fintype α] (e : α ≃ Bits t) (a : Bits n) :
    run (prepare n t) (ReachPad (Nat.le_add_right n t) (ket a)) =
      weight t • ∑ i : α, ket (join a (e i)) := by sorry

end Draw

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Visits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reindexing and copying from the same header tape at every execution. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

def steps (A C a : ℝ) (dual : Bool) (z : ℕ) := size A C a dual (Fan.Request.input z)
def readAt (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  atTime A C a dual (Fan.Request.input z.unpair.1) z.unpair.2

theorem repeat_fast (A a : ℝ) : Fast (repeats A a) := by sorry

theorem steps_fast (A C a : ℝ) (dual : Bool) : Fast (steps A C a dual) := by sorry

theorem read_fast (A C a : ℝ) (dual : Bool) :
    Fast (fun z => (readAt A C a dual z).val) := by sorry

def feed (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Port.size A C a dual x))
    (z i : ℕ) : Circuit (Request.total A C a dual z) :=
  board (m:=prefixSize A C a dual z) (depth A a z) (planesPerRow A a z) (slots_pos z)
    (atTime A C a dual (Fan.Request.input z) i) (V (Fan.Request.input z))

theorem feed_uniform (hv : Generation.Uniform GridPrinter.Request.parameters _ V) :
    Generation.Uniform parameters _ (indexed (feed A C a dual V)) := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Project
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact clean projections of genuine reversible gates, valid on every superposition including pre-existing garbage. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open UniformDigitCoin (join_eq)
namespace Draw

def Projects (h : n ≤ N) (U : Circuit N) (f : Bits n → ℂ) :=
  ∀ (x : Bits n) (ψ : Space n), ⟪ReachPad h (ket x),run U (ReachPad h ψ)⟫_ℂ = f x * ψ x

theorem from_kets (h : n ≤ N) (U : Circuit N) (f : Bits n → ℂ)
    (hU : ∀ x y, ⟪ReachPad h (ket x),run U (ReachPad h (ket y))⟫_ℂ =
      if x = y then f y else 0) :
    Projects h U f := by sorry

def mask (E : Expr) (b : Bits n) : ℂ := if E.test (read b) then 0 else 1

theorem mark (h : Good n E) (u : room n E ≤ N) (w : n ≤ N) :
    Projects w (widen u (gate h)) (mask E) := by sorry

theorem spread (ψ : Space n) (a : Bits n) (b : Bits t) :
    run (prepare n t) (ReachPad (Nat.le_add_right n t) ψ) (join a b) =
      weight t * ψ a := by sorry

end Draw

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Printing, tracing and charging every full visit, with the same matrices,
working tape and tensor stream used in each encounter. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Request (capacity_fast labels_fast alphabet_fast rounds_fast rounds_pos)

def step (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) (i : ℕ) :
    Circuit (countWires A C a dual side z N) :=
  Cell.execute Z (base A C a dual z) (slots z) (limit z) (labels side z) (alphabet z)
    (rank z) (capacity z) (Request.rounds z) (depth A a z) (feed A C a dual V z i) F

theorem printed (side : Bool) (hZ : Fast Z) (hm : Fast M)
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V)
    (hf : Generation.Uniform parameters _ F) :
    Generation.Uniform parameters _
      (indexed (fun z => step Z A C a dual side V z (F z))) := by sorry

theorem lower (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) (i : ℕ) :
    1 ≤ (step Z A C a dual side V z F i).length := by sorry

theorem expand_length {w : ℕ} (D : ℕ → Circuit w) (n : ℕ) (h : ∀ i, 1 ≤ (D i).length) :
    n ≤ ((List.range n).flatMap D).length := by sorry

def circuitList (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) :=
  (List.range (steps A C a dual z)).flatMap (step Z A C a dual side V z F)

theorem uniform (side : Bool) (hZ : Fast Z) (hm : Fast M)
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V)
    (hf : Generation.Uniform parameters _ F) :
    let W := fun z => countWires A C a dual side z (M z)
    let U := fun z => circuitList Z A C a dual side V z (F z)
    Fast W ∧ Generation.Uniform parameters W U ∧
      Generation.Uniform parameters W (fun z => dagger (U z)) := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Compress
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preparing fresh draws, marking, reversing the selected exchange and unpreparing gives a coherent arithmetic mean. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open UniformDigitCoin (join_eq)
namespace Draw

def start (h : n+t ≤ N) := widen h (prepare n t)
def finish (h : n+t ≤ N) (A B : Circuit N) :=
  start h ++ A ++ dagger B ++ dagger (start h)

theorem start_run (h : n+t ≤ N) (w : n ≤ N) (ψ : Space n) :
    run (start h) (ReachPad w ψ) =
      ReachPad h (run (prepare n t) (ReachPad (Nat.le_add_right n t) ψ)) := by sorry

theorem adjoint (U : Circuit N) (x y : Space N) :
    ⟪x,run (dagger U) y⟫_ℂ = ⟪run U x,y⟫_ℂ := by sorry

theorem compression {α : Type} [Fintype α] (e : α ≃ Bits t) (h : n+t ≤ N)
    (w : n ≤ N) (A B : Circuit N) (f : Bits (n+t) → ℂ) (hA : Projects h A f)
    (y : Bits n) (a : α → Bits n) (r : α → Bits t)
    (hB : ∀ i, run B (ReachPad h (ket (join y (e i)))) =
      ReachPad h (ket (join (a i) (r i)))) (ψ : Space n) :
    ⟪ReachPad w (ket y),run (finish h A B) (ReachPad w ψ)⟫_ℂ =
      ((2:ℂ)^t)⁻¹ * ∑ i, f (join (a i) (r i)) * ψ (a i) := by sorry

theorem finish_cost (h : n+t ≤ N) (A B : Circuit N) :
    (finish h A B).length ≤ 2*(t^2+t)+A.length+B.length := by sorry

theorem printer {L T W : ℕ → ℕ} {A B : ∀ q, Circuit (W q)}
    (hl : Fast L) (ht : Fast T) (hw : Fast W) (h : ∀ q, L q+T q ≤ W q)
    (ha : Uniform parameters W A) (hb : Uniform parameters W B) :
    Uniform parameters W (fun q => finish (h q) (A q) (B q)) := by sorry

end Draw

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Counts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The multiplicity and price of the emitted guarded tensor invocations. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

theorem trace_range {T : Circuit m} {D : ℕ → Circuit n}
    (h : ∀ i, Trace T (D i) q) (k : ℕ) :
    Trace T ((List.range k).flatMap D) (k*q) := by sorry

theorem fixed (D : ℕ → Circuit n) (k : ℕ) (h : ∀ i, (D i).length = q) :
    ((List.range k).flatMap D).length = k*q := by sorry

def uses (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  steps A C a dual z * (slots z * Request.rounds z)

theorem visits (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) :
    Trace F (circuitList Z A C a dual side V z F) (uses A C a dual z) := by sorry

theorem feed_equal (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Port.size A C a dual x))
    (z i : ℕ) : (feed A C a dual V z i).length = (drive A C a dual V z).length := by sorry

theorem same_size (Z : Request → ℤ) (p g K D u r b q c : ℕ)
    (V W : Circuit (p+g*Cell.head r c)) (F : Circuit (N+1)) (he : V.length = W.length) :
    (Cell.execute Z p g K D u r b q c V F).length =
      (Cell.execute Z p g K D u r b q c W F).length := by sorry

theorem price (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (F : Circuit (N+1)) :
    (circuitList Z A C a dual side V z F).length =
      steps A C a dual z * (circuit Z A C a dual side V z F).length := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A layer samples one signed matrix transition iff its prefix condition holds. Each step uses a fresh sample and a bounded work register. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

theorem Good.weaken (h : Good n E) (w : n ≤ N) : Good N E := by sorry

theorem Good.agree (h : Good n E) (he : ∀ i < n, x i = v i) : E.test x = E.test v := by sorry

theorem Good.append (h : Good n E) (a : Bits n) (d : Bits t) :
    E.test (read (join a d)) = E.test (read a) := by sorry

structure Focus (n b p : ℕ) where
  loc : Window n (w b)
  table : Binary.result b p ≤ n
  pos : 0 < p
  active : Expr
  test : Good n active

namespace Focus
variable (C : Focus n b p)

abbrev sample (b p : ℕ) := w b+(1+p)
abbrev raw (n b p : ℕ) := n+sample b p

def port : Port (raw n b p) where
  b := b
  p := p
  a := C.loc.a
  y := n
  z := n+w b
  s := n+w b+1
  pos := C.pos
  table := C.table.trans (Nat.le_add_right _ _)
  xa := C.loc.bound.trans (Nat.le_add_right _ _)
  ya := by unfold raw sample w; omega
  sel := by unfold raw sample; omega
  draw := by unfold raw sample; omega

def mode := meet C.active C.port.mode
def signed := meet C.active C.port.msb
def reject := meet C.active (neg C.port.test)

theorem ok : Good (raw n b p) C.active := by sorry

theorem mode_ok : Good (raw n b p) C.mode := by sorry

theorem signed_ok : Good (raw n b p) C.signed := by sorry

theorem reject_ok : Good (raw n b p) C.reject := by sorry

def space := 3 + C.active.cost + C.mode.cost + C.signed.cost + C.reject.cost
def width := raw n b p + C.space

theorem first : room (raw n b p) C.active ≤ C.width := by sorry

theorem second : room (raw n b p) C.mode ≤ C.width := by sorry

theorem third : room (raw n b p) C.signed ≤ C.width := by sorry

theorem fourth : room (raw n b p) C.reject ≤ C.width := by sorry

theorem cover : raw n b p ≤ C.width := by sorry

theorem pad : n ≤ C.width := by sorry

def prepare := waves C.ok C.mode_ok C.signed_ok C.first C.second C.third ++
  widen C.fourth (gate C.reject_ok)
def turn := widen C.first (Window.Bank.exchange C.loc C.ok)
def circuit := Draw.finish C.cover C.prepare C.turn

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Selected
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common time table witnesses all visits and all input states.
The selected pulse labels are computed from the actual header address. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

def pick (A C a : ℝ) (dual : Bool) (x : Input) (j : Fin (Tape.index A C a dual x)) :=
  let L := All.L (Tape.request x)
  PulseAddress.choice L (All.slot (Tape.outer A a) a dual (Tape.request x) j.val %
    PulseAddress.total L)

theorem pick_eq (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :
    pick A C a dual x (All.address h u i) =
      PulseAddress.choice (All.L (Tape.request x)) i.val := by sorry

def duration (A C a : ℝ) (dual : Bool) (x : Input) (s : Fin (Tape.index A C a dual x) → ℝ)
    (t : Bits (Timed.clock A C x)) (j : ℕ) :=
  Select.take A C a dual x t s (atTime A C a dual x j)

def label (A C a : ℝ) (dual : Bool) (x : Input) (j : ℕ) :=
  pick A C a dual x (atTime A C a dual x j)

theorem primary (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (n : Fin (repeats A a x)) (i : Fin (PulseAddress.total (All.L (Tape.request x))))
    (s : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x)) :
    label A C a dual x (number h u n i) = PulseAddress.choice (All.L (Tape.request x)) i.val ∧
    duration A C a dual x s t (number h u n i) =
      (if t (Select.pin (Timed.precision A C x) h.val) then s (All.address h u i) else 0) := by sorry

theorem addressed (Z : Request → ℤ) (K D u r B q : ℕ) (hg : 1 ≤ g)
    {hL : 240 ≤ L} {hj : j ≤ d} {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    {s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ}
    (hv : Fan.delivers A C a dual flip k l hL hj s V)
    (hr : Commands.Records A C a dual (k,l,L,d,j) s)
    (hs : Select.Controls A C a dual (k,l,L,d,j) s)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d)
    (i : Fin (Tape.index A C a dual (k,l,L,d,j))) (F : Circuit (N+1)) :
    let x := (k,l,L,d,j)
    let m := Commands.size A C a dual x
    let n := Tape.index A C a dual x
    let c := Tape.depth A a x
    let w := Select.take A C a dual x t s i
    |w| ≤ 1 ∧ Active.Law Z m n g K D u r B q c F
      (Active.runAt Z m n g K D u r B q c hg i V F)
      (Fan.raw A C a dual hj t v) (wave c dual (pick A C a dual x i) w) := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Entry phases, rejection and the reversible exchange have exact clean matrix elements on arbitrary input states. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

def spectrum (d : Bits (raw n b p)) : ℂ :=
  let x := read d
  if C.active.test x then
    phase (x C.port.z) * (if C.port.test.test x then sign (C.port.msb.test x) else 0)
  else 1

theorem project : Projects C.cover C.prepare C.spectrum := by sorry

variable (R : C.loc.Bank)

theorem turn_run (u v : Bits (w b)) (z : Bits (1+p)) (f : Bool)
    (hs : ∀ a, C.active.test (read (R.bits a)) = f) :
    run C.turn (ReachPad C.cover (ket (R.raw u v z))) =
      ReachPad C.cover (ket (if f then R.raw v u z else R.raw u v z)) := by sorry

theorem inactive (u : Bits (w b)) (d : Bits (sample b p))
    (hf : C.active.test (read (R.bits u)) = false) :
    C.spectrum (join (R.bits u) d) = 1 := by sorry

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The data tails evolve under the ordered product, with all scratch and
address registers returned at every step. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

open DigitalPulse.Edge (violation frac)
open RowMove.Matrix (good)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical _root_.Matrix
variable {δ : ℝ}

theorem range_error (M : ℕ → Circuit n) (f : ℕ → Space n) (w : ℝ) (k : ℕ)
    (h : ∀ i < k, ‖run (M i) (f i)-f (i+1)‖ ≤ w) :
    ‖run ((List.range k).flatMap M) (f 0)-f k‖ ≤ (k:ℝ)*w := by sorry

theorem opposite {U : Circuit n} {x y : Space n} (h : ‖run U x-y‖ ≤ δ) :
    ‖run (dagger U) y-x‖ ≤ δ := by sorry

noncomputable def walk (B : ℕ) (hg : ∃ j : ℕ, p = 2^j) (a : Fin g → Fin p) (dual : Bool)
    (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point p r) (x : Rows g K D r c) :
    ℕ → Rows g K D r c
  | 0 => x
  | i+1 => update B (chosen r hg dual (y i)) a (t i) v (walk B hg a dual y t v x i)

theorem mass (B : ℕ) (hg : ∃ j : ℕ, p = 2^j) (a : Fin g → Fin p) (dual : Bool)
    (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point p r) (x : Rows g K D r c)
    (h₁ : ∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1) (k : ℕ) :
    ∀ i, ∑ j, ‖(walk B hg a dual y t v x k i).values j‖^2 ≤ 1 := by sorry

theorem occupied (B : ℕ) (hg : ∃ j : ℕ, p = 2^j) (a : Fin g → Fin p) (dual : Bool)
    (y : ℕ → PulseChoice) (t : ℕ → ℝ) (v : Point p r) (x : Rows g K D r c)
    (i : Fin g) (k : ℕ) : (walk B hg a dual y t v x k i).n = (x i).n := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Draw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The address, real or imaginary component and comparison integer are independent uniform draws. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

abbrev Draws (b p : ℕ) := Fin (addresses b) × Bool × Fin (2^p)
def tail (z : Bool) (r : Fin (2^p)) := join (fun _ : Fin 1 => z) (digits p r.val)
def draw (u : Draws b p) : Bits (sample b p) :=
  join (digits (w b) u.1.val) (tail u.2.1 u.2.2)

theorem injective (b p : ℕ) : Function.Injective (draw (b:=b) (p:=p)) := by sorry

def sampleSpace (b p : ℕ) : Draws b p ≃ Bits (sample b p) :=
  Equiv.ofBijective draw ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective b p,by simp [Bits,sample,addresses,w,pow_add]; exact Fintype.card_fin _⟩)

variable (R : C.loc.Bank)
def base (j : Fin (addresses b)) := R.bits (digits (w b) j.val)
def point (j i : Fin (addresses b)) (z : Bool) (r : Fin (2^p)) :=
  join (C.base R j) (draw (b:=b) (p:=p) (i,z,r))

theorem data (u : Bits (w b)) (t : Bits s) (i : Fin (w b)) :
    read (join (R.bits u) t) (C.loc.a+i.val) = u i := by sorry

theorem ready {H : Block b p} (h : ∀ u, packed H (read (R.bits u)))
    (j i : Fin (addresses b)) (z : Bool) (r : Fin (2^p)) :
    let x := read (C.point R j i z r)
    packed H x ∧ Reads x C.loc.a (w b) j.val ∧ Reads x n (w b) i.val ∧
      x (n+w b) = z ∧ Reads x (n+w b+1) p r.val := by sorry

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Propagate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Deterministic evolution of the printed list on any fixed assigned
groups, including the opposite direction via the literal adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

open DigitalPulse.Edge (violation frac)
open RowMove.Matrix (good)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical _root_.Matrix
variable {δ : ℝ}

def controls (Z : Request → ℤ) (m n g K D u r B q c : ℕ) (F : Circuit (N+1))
    (U : ℕ → Circuit (Active.extent m n g K D u r B q c N))
    (X : Space (m+n*span c)) (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ) :=
  ∀ i, |t i| ≤ 1 ∧ Active.Law Z m n g K D u r B q c F (U i) X (wave c dual (y i) (t i))

def bound (m n g K D u r B q c N : ℕ)
    (U : Circuit (Active.extent m n g K D u r B q c N))
    (X : Space (m+n*span c)) (dual : Bool) (y : ℕ → PulseChoice) (t : ℕ → ℝ)
    (k p : ℕ) (hr : 2*r ≤ B) (δ : ℝ) : Prop :=
  ∀ (hg : ∃ j : ℕ, p = 2^j) (hu : 2*r ≤ u) (hp : 0 < u) (a : Fin g → Fin p)
    (z : Axis p r → ZMod (2^(2*c))) (v : Point p r), v ∈ box z →
    ∀ x : Rows g K D r c, (∀ i, ∑ j, ‖(x i).values j‖^2 ≤ 1) →
    (∀ j < k, ∀ i, 0 < (x i).n →
      v ∉ violation hr (chosen r hg dual (y j)) q (frac (2*c) (ticks c)) (t j) (a i)) →
    let inp := Active.input m n g r c (observed a z) X
    let f := fun i => attach inp (tailState N B q hu hp (walk B hg a dual y t v x i))
    let ε := k*(‖inp‖*(g*δ))
    ‖run U (f 0)-f k‖ ≤ ε ∧ ‖run (dagger U) (f k)-f 0‖ ≤ ε

theorem propagate [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B c ≤ RowMove.Matrix.extent K r B q c N}
    {F : Circuit (N+1)} (hw : good Z F p hr hb h δ) (hδ : 0 ≤ δ)
    {U : ℕ → Circuit (Active.extent m n g K D u r B q c N)}
    {X : Space (m+n*span c)} {y : ℕ → PulseChoice} {t : ℕ → ℝ}
    (hU : controls Z m n g K D u r B q c F U X dual y t) (k : ℕ) :
    bound m n g K D u r B q c N ((List.range k).flatMap U) X dual y t k p hr δ := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Mean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded addresses contribute zero in the active branch, even if the remaining registers are arbitrary. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

variable (R : C.loc.Bank)

def cell (H : Block b p) (i j : Fin (addresses b)) (z : Bool) (r : Fin (2^p)) :=
  phase z * take (paddedPart H i.val j.val z) r

def mean (H : Block b p) (i j : Fin (addresses b)) :=
  ((2:ℂ)^sample b p)⁻¹ * ∑ z : Bool, ∑ r, cell H i j z r

theorem mean_valid (H : Block b p) (i j : Fin b) :
    mean H (address i) (address j) = localMean H i j := by sorry

theorem mean_bad (H : Block b p) (i j : Fin (addresses b)) (hi : ¬ i.val < b ∨ ¬ j.val < b) :
    mean H i j = 0 := by sorry

theorem sum_valid (H : Block b p) (i : Fin b) (g : Fin (addresses b) → ℂ) :
    (∑ j, mean H (address i) j * g j) =
      ∑ j : Fin b, localMean H i j * g (address j) := by sorry

theorem spectrum_active {H : Block b p} (hh : ∀ u, packed H (read (R.bits u)))
    (ha : ∀ u, C.active.test (read (R.bits u)) = true)
    (j i : Fin (addresses b)) (z : Bool) (r : Fin (2^p)) :
    C.spectrum (C.point R j i z r) = cell H i j z r := by sorry

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Sound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The chronological circuit on every actual physical endpoint and every
retained time input. All observations share a single prepared command table. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

open DigitalPulse.Edge (violation frac)
open RowMove.Matrix (good)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical _root_.Matrix
variable {δ : ℝ}

def block (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (x : Input)
    (g K D u r B q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g)
    (V : Circuit (Port.size A C a dual x)) (j : ℕ) :=
  Active.device Z A C a dual x g K D u r B q F hg (atTime A C a dual x j) V

def list (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (x : Input)
    (g K D u r B q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g)
    (V : Circuit (Port.size A C a dual x)) :=
  (List.range (size A C a dual x)).flatMap (block Z A C a dual x g K D u r B q F hg V)

def Sound (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (g K D u r B q p N : ℕ) (hr : 2*r ≤ B) (δ : ℝ)
    (V : Circuit (Port.size A C a dual (k,l,L,d,j)))
    (U : Circuit (Active.width A C a dual (k,l,L,d,j) g K D u r B q N)) : Prop :=
  let x := (k,l,L,d,j)
  ∃ s : Fin (Tape.index A C a dual x) → ℝ,
    Select.Controls A C a dual x s ∧ Commands.Records A C a dual x s ∧
    Fan.delivers A C a dual flip k l hL hj s V ∧
    ∀ (t : Bits (Timed.clock A C x)) (v : State k l j d),
      bound (Commands.size A C a dual x) (Tape.index A C a dual x)
        g K D u r B q (Tape.depth A a x) N U (Fan.raw A C a dual hj t v) dual
        (label A C a dual x) (duration A C a dual x s t) (size A C a dual x) p hr δ

theorem sound [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B (Tape.depth A a (k,l,L,d,j)) ≤
      RowMove.Matrix.extent K r B q (Tape.depth A a (k,l,L,d,j)) N}
    {F : Circuit (N+1)} (hw : good Z F p hr hb h δ) (hδ : 0 ≤ δ)
    (D u : ℕ) (hg : 1 ≤ g) {hL : 240 ≤ L} {hj : j ≤ d}
    {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    (hv : Port.Delivers A C a dual flip k l hL hj V) :
    Sound A C a dual flip k l hL hj g K D u r B q p N hr δ V
      (list Z A C a dual (k,l,L,d,j) g K D u r B q F hg V) := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A clean-output row of the full physical circuit is exactly one row of twice the generator on a selected word, and the identity otherwise. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

variable (R : C.loc.Bank)

theorem off (ha : ∀ u, C.active.test (read (R.bits u)) = false)
    (y : Bits (w b)) (ψ : Space n) :
    ⟪ReachPad C.pad (ket (R.bits y)),run C.circuit (ReachPad C.pad ψ)⟫_ℂ =
      ψ (R.bits y) := by sorry

theorem on {H : Block b p} (hh : ∀ u, packed H (read (R.bits u)))
    (ha : ∀ u, C.active.test (read (R.bits u)) = true)
    (i : Fin (addresses b)) (ψ : Space n) :
    ⟪ReachPad C.pad (ket (C.base R i)),run C.circuit (ReachPad C.pad ψ)⟫_ℂ =
      ∑ j, mean H i j * ψ (C.base R j) := by sorry

theorem valid {H : Block b p} (hh : ∀ u, packed H (read (R.bits u)))
    (ha : ∀ u, C.active.test (read (R.bits u)) = true)
    (i : Fin b) (ψ : Space n) :
    ⟪ReachPad C.pad (ket (C.base R (address i))),run C.circuit (ReachPad C.pad ψ)⟫_ℂ =
      ∑ j : Fin b, layer H i j * ψ (C.base R (address j)) := by sorry

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Played
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual generated series at the dimensions and precision of the
retained query, with the per-call tensor certificate translated once. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Loss (wave observed update)
open Cell (Rows tailState)
open Tape (attach)
variable {s : Fin (Tape.index A C a dual x) → ℝ}

open DigitalPulse.Edge (violation frac)
open RowMove.Matrix (good)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical _root_.Matrix
variable {δ : ℝ}

open DigitalPulse.Edge.Echo.Local (trigger)
open HaarFinalParam (power)

def Checked (A C a : ℝ) (dual flip : Bool) (x : Input) (hL : 240 ≤ x.2.2.1)
    (hj : x.2.2.2.2 ≤ x.2.2.2.1) (g K D u r B q p N : ℕ) (hr : 2*r ≤ B) (δ : ℝ)
    (V : Circuit (Port.size A C a dual x)) (U : Circuit (Active.width A C a dual x g K D u r B q N)) :=
  match x,hL,hj,V,U with
  | (k,l,_,_,_),hL,hj,V,U => Sound A C a dual flip k l hL hj g K D u r B q p N hr δ V U

theorem checked [NeZero r] {hr : 2*r ≤ B} {hb : 2 ≤ B}
    {h : RowMove.Matrix.inside K r B (Tape.depth A a x) ≤
      RowMove.Matrix.extent K r B q (Tape.depth A a x) N}
    {F : Circuit (N+1)} (hw : good Z F p hr hb h δ) (hδ : 0 ≤ δ)
    (D u : ℕ) (hg : 1 ≤ g) {hL : 240 ≤ x.2.2.1} {hj : x.2.2.2.2 ≤ x.2.2.2.1}
    {V : Circuit (Port.size A C a dual x)}
    (hv : Fan.Loaded A C a dual flip x hL hj V) :
    Checked A C a dual flip x hL hj g K D u r B q p N hr δ V
      (list Z A C a dual x g K D u r B q F hg V) := by sorry

def played (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (T : Circuit N)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hL : 240 ≤ (Fan.Request.input z).2.2.1)
    (hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1) :=
  Checked A C a dual flip (Fan.Request.input z) hL hj (slots z) (limit z) (labels side z)
    (alphabet z) (rank z) (capacity z) (Request.rounds z) (Request.groups z) (N+N)
    (Request.room z H.1) (Request.error A a z) (V (Fan.Request.input z))
    (circuitList Z A C a dual side V z (trigger T))

theorem play (side : Bool) (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (z : ℕ) (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (T : Circuit N) (hT : Request.accurate A a z H.1 T)
    {hL : 240 ≤ (Fan.Request.input z).2.2.1}
    {hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1}
    (hv : Fan.Loaded A C a dual flip (Fan.Request.input z) hL hj (V (Fan.Request.input z))) :
    played Z A C a dual flip side V z T H hL hj := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Forward and inverse physical gate lists for the coherent selected matrix transition are uniform on one binary key. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

open OriginalAlphabet.Hot.Actual (fast_clog)
variable {L B P : ℕ → ℕ} {T : ∀ q, Focus (L q) (B q) (P q)}

structure Inputs (T : ∀ q, Focus (L q) (B q) (P q)) : Prop where
  length : Fast L
  dim : Fast B
  precision : Fast P
  offset : Fast (fun q => (T q).loc.a)
  test : Direct (fun q => (T q).active)

theorem Inputs.random (h : Inputs T) : Fast (fun q => sample (B q) (P q)) := by sorry

theorem Inputs.addresses (h : Inputs T) : Port.Addresses (fun q => (T q).port) := by sorry

theorem Inputs.flags (h : Inputs T) :
    Family (fun q => (T q).mode) ∧ Family (fun q => (T q).signed) ∧
    Family (fun q => (T q).reject) := by sorry

theorem Inputs.fast (h : Inputs T) : Fast (fun q => (T q).width) := by sorry

theorem uniform (h : Inputs T) :
    Uniform parameters (fun q => (T q).width) (fun q => (T q).circuit) := by sorry

theorem inverse (h : Inputs T) :
    Uniform parameters (fun q => (T q).width) (fun q => dagger (T q).circuit) := by sorry

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Tariff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed polynomial in the precision bounds the number of printed
visits. All allocated tensor invocations together are linear in K up to
another fixed polynomial, even when most of the slots are empty. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Polynomial (X)
open HaarFinalParam (power degree)
open DigitalPulse.Edge.Echo.Local (trigger selected)
open DigitalPulse.Edge.Scanned (substitute local_marks)

def exponent (A a : ℝ) :=
  countPower+4+PaddedPhysical.smallPower ((PulseAddress.accuracy (Tape.inner A) a+1)+1) (a+1)*4
def tariff (A C a : ℝ) (dual : Bool) : Polynomial ℕ :=
  Polynomial.C ((All.rate A C+3)*(PulseAddress.slope (Tape.inner A) a+2)) *
    X^(All.power (Tape.outer A a) a dual+2) * X^(exponent A a)
def packed (P : Polynomial ℕ) (u v : ℕ) := P*((2+X^u)*(2*X^v))
def totalPoly (A C a : ℝ) (dual : Bool) : Polynomial ℕ :=
  packed (tariff A C a dual) countPower (degree countPower)

theorem tariff_bound (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    steps A C a dual z ≤ (tariff A C a dual).eval (Fan.Request.level z) := by sorry

theorem allocated (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    slots z * (rank z)^2 ≤ (2+Fan.Request.level z^countPower)*limit z := by sorry

theorem bill_calc {t s g r m K : ℕ} (ht : t ≤ s) (hg : g*r^2 ≤ m*K) (q : ℕ) :
    t*(g*q)*r^2 ≤ K*(s*(m*q)) := by sorry

theorem eval_poly (P : Polynomial ℕ) (u v L : ℕ) :
    (packed P u v).eval L = P.eval L*((2+L^u)*(2*L^v)) := by sorry

theorem estimate (A C a : ℝ) (dual : Bool) (L : ℕ) :
    (totalPoly A C a dual).eval L =
      (tariff A C a dual).eval L * ((2+L^countPower)*(2*L^degree countPower)) := by sorry

theorem bill (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    uses A C a dual z * (rank z)^2 ≤ limit z*(totalPoly A C a dual).eval (Fan.Request.level z) := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Focus Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A dimension-only register allowance and gate bound hold uniformly over offsets, previous ancillas and controller values. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Focus
variable (C : Focus n b p)

def reserve (b p e : ℕ) :=
  sample b p + (3 + e + (e+(2+2)) +
    (e+((fetch b p (w b) 0 0 0 0).cost+2)) +
    (e+((check b p (w b) 0 0 0 0).cost+1+2)))

theorem reserve_eq : reserve b p C.active.cost = sample b p + C.space := by sorry

theorem width_eq : C.width = n+reserve b p C.active.cost := by sorry

def charge (b p e : ℕ) :=
  2*(sample b p ^2+sample b p) + 48*reserve b p e + w b*(24*e+9)

theorem cost :
    1 ≤ C.circuit.length ∧ C.circuit.length ≤ charge b p C.active.cost := by sorry

theorem reserve_fast {L B P : ℕ → ℕ} (hb : Fast B) (hp : Fast P) (he : Fast L) :
    Fast (fun q => reserve (B q) (P q) (L q)) := by sorry

end Focus

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Common
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One command implementation and one coefficient machine work for
every parameter, tensor stream, choice of data lane and input state. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Polynomial (X)
open HaarFinalParam (power degree)
open DigitalPulse.Edge.Echo.Local (trigger selected)
open DigitalPulse.Edge.Scanned (substitute local_marks)

variable {T₀ : ∀ z, Circuit (M z)}

def records (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (T : Circuit N) : Prop :=
  let F := trigger T
  let U := circuitList Z A C a dual side V z F
  let n := uses A C a dual z
  Trace F U n ∧ Trace (dagger F) (dagger U) n ∧ Trace (dagger T) U n ∧
  Trace T (dagger U) n ∧ Trace (selected T) U n ∧ F.length ≤ 30*T.length ∧
  U.length = steps A C a dual z * (Request.circuit Z A C a dual side V z F).length

theorem traced (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) (T : Circuit N) :
    records Z A C a dual side V z T := by sorry

def ready (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (P : Polynomial ℕ)
    (z : ℕ) (T : Circuit N) : Prop :=
  let x := Fan.Request.input z
  let L := Fan.Request.level z
  let W := drive A C a dual V z
  records Z A C a dual side V z T ∧
  (x.1 ≤ limit z → x.2.1 ≤ limit z → (power countPower:ℝ) ≤ a → 0 < A → 1 ≤ x.2.2.2.1 →
    (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
    RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
    ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
    uses A C a dual z * (rank z)^2 ≤ limit z * (totalPoly A C a dual).eval L ∧
    steps A C a dual z * (W.length + (dagger W).length) ≤ limit z * P.eval L ∧
    ∀ H : PulseGrid.evolutionReady a (Request.target A a) L,
      Request.accurate A a z H.1 T → played Z A C a dual flip side V z T H hL hj)

theorem scaled {P Q : Polynomial ℕ} {k n m L : ℕ} (h : n ≤ P.eval L)
    (hw : m ≤ k*Q.eval L) : n*m ≤ k*(P*Q).eval L := by sorry

theorem setup (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ (side : Bool) (z N : ℕ) (T : Circuit N), ready Z A C a dual flip side V P z T := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Coins
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed bank of fair coins chooses the depth by its initial run of ones. All heads means rejection. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Coins
variable {d i κ : ℕ}

noncomputable def cut : {d : ℕ} → Bits d → ℕ
  | 0, _ => 0
  | d+1, u => if u 0 then cut (fun i : Fin d => u i.succ)+1 else 0

theorem cut_le (u : Bits d) : cut u ≤ d := by sorry

theorem cut_cons (a : Bool) (u : Bits d) :
    cut (Fin.cons a u : Bits (d+1)) = if a then cut u+1 else 0 := by sorry

theorem before (u : Bits d) (i : Fin d) (h : i.val < cut u) : u i = true := by sorry

theorem terminal (u : Bits d) (h : cut u < d) : u ⟨cut u,h⟩ = false := by sorry

theorem cut_eq (u : Bits d) (i : Fin d) :
    cut u = i.val ↔ (∀ j : Fin d, j.val < i.val → u j = true) ∧ u i = false := by sorry

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Clock Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation from the five fields of the original retained
query alone. The group budget is max(1,k+l), and no chronological index
is supplied by the caller. -/

set_option autoImplicit false
set_option maxHeartbeats 205000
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

namespace Series
open Fan.Request
open Request (capacity alphabet rounds labels base drive circuit countWires)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (indexed uniform_range uniform_reindex)
open PulseAddress.Bank
open PaddedPhysical (countPower repetitions)
open PulseAddress (accuracy)
variable {N B D u q p R₀ : ℕ} {Z : Request → ℤ} {side : Bool}
variable {F : ∀ z, Circuit (M z+1)} {V : ∀ x, Circuit (Port.size A C a dual x)}

open Polynomial (X)
open HaarFinalParam (power degree)
open DigitalPulse.Edge.Echo.Local (trigger selected)
open DigitalPulse.Edge.Scanned (substitute local_marks)

variable {T₀ : ∀ z, Circuit (M z)}

open GridPrinter.Request (parse parse_fast parse_key)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Model.Generation (unsigned)

def issue (x : Input) := ask x (x.1+x.2.1-1) 0

theorem issued (x : Input) :
    Fan.Request.input (issue x) = x ∧ limit (issue x) = max 1 (x.1+x.2.1) ∧
    (issue x).unpair.2 = 0 := by sorry

theorem issue_fast : Fast issue := by sorry

theorem specialize {C : ∀ i, Circuit (M i)} (h : Generation.Uniform parameters M C) :
    Generation.Uniform GridPrinter.Request.parameters (fun x => M (issue x))
      (fun x => C (issue x)) := by sorry

def compiled (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (T : ∀ z, Circuit (M z)) (x : Input) :=
  circuitList Z A C a dual side V (issue x) (trigger (T (issue x)))

theorem machine (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ (side : Bool) (M : ℕ → ℕ) (T : ∀ z, Circuit (M z)),
        Fast M → Generation.Uniform parameters M T →
        let W := fun x => countWires A C a dual side (issue x) (M (issue x)+M (issue x))
        let U := compiled Z A C a dual side V T
        Fast W ∧ Generation.Uniform GridPrinter.Request.parameters W U ∧
        Generation.Uniform GridPrinter.Request.parameters W (fun x => dagger (U x)) ∧
        ∀ x : Input, ready Z A C a dual flip side V P (issue x) (T (issue x)) := by sorry

end Series
end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Path Coins Mean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The stopping-time expectation evaluates the Horner recurrence exactly. A disabled word accepts just the zero-length term. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Coins
variable {d i κ : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def branch (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (d i k : ℕ) : Matrix ι ι ℂ :=
  if k < d ∧ (f = true ∨ k = 0) then halt κ (i+k) • A^k else 0

def avg (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (d i : ℕ) : Matrix ι ι ℂ :=
  ((2:ℂ)^d)⁻¹ • ∑ u : Bits d, branch κ A f d i (cut u)

theorem branch_succ (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (d i k : ℕ) :
    branch κ A f (d+1) i (k+1) =
      if f then A * branch κ A true d (i+1) k else 0 := by sorry

theorem avg_succ (κ : ℕ) (A : Matrix ι ι ℂ) (f : Bool) (d i : ℕ) :
    avg κ A f (d+1) i = (2:ℂ)⁻¹ • (halt κ i • (1 : Matrix ι ι ℂ) +
      if f then A * avg κ A true d (i+1) else 0) := by sorry

theorem enabled (κ : ℕ) (H : Block b p) (d i : ℕ) :
    avg κ (layer H) true d i = kernel κ H d i := by sorry

theorem disabled (κ : ℕ) (A : Matrix ι ι ℂ) (d : ℕ) :
    avg κ A false (d+1) 0 = (2:ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by sorry

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical data rows obtained by the generated sorter, including unused
requests and over-capacity groups. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupRows
open Model NandCompiler
open BitCircuit (code)
open DigitalPulse.Arithmetic (Input)
open RoutingRecord (Word)
open PulseRoute (Source bank widthN packed)
open PulseSlot (Row Slice mark cap_letters cap_count ofPacked)
open PulseSparse (Requests)
open RowMove.Hold (rest tail)
open RowMove.Field (order letters label)
open scoped Classical
variable {p k K w m d r b κ τ : ℕ}

def basis (b : ℕ) (v : Row K d (2^w) κ τ) : Slice K d (2^w) κ τ :=
  ⟨v.n,v.hn,v.hd,v.control,(fun i => if i = v.letters then 1 else 0),mark b v.letters⟩

def bits (a : Fin d × Tableaux.Word (b^2) (2^(w+1))) : Bits (tail d (2^(w+1)) b) :=
  join (code a.1) (code a.2 ∘ RowMove.Field.order (b^2) (2^(w+1)))

theorem basis_rest (b : ℕ) (v : Row K d (2^w) κ τ) :
    rest (basis b v) b (cap_letters w) (by positivity) =
      ket (bits (b:=b) (w:=w) (v.src b (cap_letters w) (by positivity)).2) := by sorry

def assigned (hk : k ≤ K) (R : Input (2^w) κ τ) (q : Requests p m)
    (x : Source p w k) (s : Fin m) : Row K (2^widthN (k+m)) (2^w) κ τ :=
  match q s with
  | none => ⟨0,Nat.zero_le _,(Nat.zero_le k).trans_lt (cap_count k m),Fin.elim0,R⟩
  | some a => ofPacked m hk a R (packed a x)

theorem assigned_src (b : ℕ) (hk : k ≤ K) (R : Input (2^w) κ τ) (q : Requests p m)
    (hq : PulseRoute.Unique q) (x : Source p w k) (s : Fin m) :
    (assigned hk R q x s).src b (cap_letters w) (by positivity) =
      (R,(bank (b^2) q x).2 s) := by sorry

end FourierSchur.OriginalAlphabet.GroupRows

end
end

-- Digital Pulse Edge TM Path Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The controller of stage i tests for at least i+1 leading ones. Cost is independent of the loop counter. -/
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
variable {n j k : ℕ}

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

open Echo (partialSwap changeBits wire)
open Packed (digits read read_index read_left read_right w)

open scoped InnerProductSpace
open Draw (Projects mask)

namespace Coins
variable {d i κ : ℕ}

def leading (s d k : ℕ) :=
  every d fun j => either (const (decide (k ≤ j))) (bit (s+j))

theorem leading_good (hs : s+d ≤ n) (k : ℕ) : Good n (leading s d k) := by sorry

theorem leading_cost (s d k : ℕ) : (leading s d k).cost = 1 + (8+2)*d := by sorry

def Located (x : ℕ → Bool) (s : ℕ) (u : Bits d) :=
  ∀ i : Fin d, x (s+i.val) = u i

theorem leading_ok {u : Bits d} (h : Located x s u) (hk : k ≤ d) :
    (leading s d k).test x = true ↔ k ≤ cut u := by sorry

theorem active_eq {u : Bits d} (h : Located x s u) (hi : i < d) :
    (leading s d (i+1)).test x = decide (i < cut u) := by sorry

variable {S D K : ℕ → ℕ}

theorem leading_fast (hs : Fast S) (hd : Fast D) (hk : Fast K) :
    Direct (fun q => leading (S q) (D q) (K q)) := by sorry

theorem bounded (hd : Small D) (hk : Fast K) (he : ∀ q, K q ≤ D q) : Small K := by sorry

end Coins

end Tests
end FourierSchur.DigitalPulse.Edge.Series

end
end

-- Original Alphabet Group Stripe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Wire identities at the boundary of the two compiled machines. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.GroupRows
open Model NandCompiler
open BitCircuit (code)
open DigitalPulse.Arithmetic (Input)
open RoutingRecord (Word)
open PulseRoute (Source bank widthN packed)
open PulseSlot (Row Slice mark cap_letters cap_count ofPacked)
open PulseSparse (Requests)
open RowMove.Hold (rest tail)
open RowMove.Field (order letters label)
open scoped Classical
variable {p k K w m d r b κ τ : ℕ}

open Control
open Hot (rows)
open GridTensorCore (read read_at state)
open GroupFlat (slots glue lens words value)
open ClockLift (Stripe.split Stripe.merge)
open PulseRoutePlace (transport transport_apply transport_ket)
variable {N i t n a : ℕ}

abbrev count (k m : ℕ) := Nat.clog 2 (2^widthN (k+m))
abbrev digit (w : ℕ) := Nat.clog 2 (2^(w+1))
abbrev field (k m w b : ℕ) := count k m + b^2*digit w

theorem count_eq (k m : ℕ) : count k m = widthN (k+m) := by sorry

theorem digit_eq (w : ℕ) : digit w = w+1 := by sorry

theorem slot_capacity (k m w b : ℕ) :
    m*field k m w b = GroupFlat.packed k m w (b^2) := by sorry

theorem len_at (B : ℕ) (q : Requests p m) (x : Source p w k) (j : Fin m)
    (u : Fin (count k m)) :
    slots B q x (rows m (count k m) ⟨j,u⟩).val =
      code ((bank B q x).2 j).1 u := by sorry

theorem data_at (B : ℕ) (q : Requests p m) (x : Source p w k) (j : Fin m)
    (u : Fin (B*digit w)) :
    slots B q x (m*count k m+(rows m (B*digit w) ⟨j,u⟩).val) =
      (code ((bank B q x).2 j).2 ∘ RowMove.Field.order B (2^(w+1))) u := by sorry

end FourierSchur.OriginalAlphabet.GroupRows

end
end
