import Reference.AlphabetCircuits.Port
import Reference.PulseGeneration.MatrixOutside
import Reference.PulseGeneration.Trace
import Reference.PulseGeneration.GuardBank
import Reference.PulseGeneration.MatrixCell
import Reference.SparsePulses.PlaceProgram
import Reference.AlphabetCircuits.ScheduleCutoff
import Reference.SparsePulses.BridgeTrajectory

-- Original Alphabet Fan Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing the allocation and matrix widths solely from the size request

The encoded upper bound on both word lengths is K−1, so the request is
total even for an all-zero string of parameters. Group allocations use
the exact chronological word length in the sparse regime. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan.Request
open Model Control Retained
open GridPrinter.Request (Input parse key parse_fast parse_key)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open PulseAddress (small_width fast_groups fast_rank)
open Port (span)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ}

def ask (x : Input) (K₀ i : ℕ) := Nat.pair (Nat.pair (key x) K₀) i
def input (z : ℕ) := parse z.unpair.1.unpair.1
def limit (z : ℕ) := z.unpair.1.unpair.2+1
def level (z : ℕ) := All.L (Tape.request (input z))
def dim (z : ℕ) := (input z).2.2.2.1
def exponent (z : ℕ) := bits (level z) countPower (dim z)
def rank (z : ℕ) := Moments.groupSize (limit z) (exponent z)
def slots (z : ℕ) :=
  if limit z < 2^exponent z then PulseAddress.total (level z)*limit z
  else Moments.groupCount (limit z) (exponent z)

theorem asked (x : Input) (K₀ i : ℕ) :
    input (ask x K₀ i) = x ∧ limit (ask x K₀ i) = K₀+1 ∧ (ask x K₀ i).unpair.2 = i := by sorry

theorem slots_pos (z : ℕ) : 1 ≤ slots z := by sorry

theorem input_fast : Fast input := by sorry

theorem limit_fast : Fast limit := by sorry

theorem level_fast : Fast level := by sorry

theorem exponent_small : A2TM.Small exponent := by sorry

theorem rank_fast : Fast rank := by sorry

theorem allocate_fast {K t b : ℕ → ℕ} (hk : Fast K) (ht : Fast t) (hb : A2TM.Small b) :
    Fast (fun z => if K z < 2^b z then t z*K z else Moments.groupCount (K z) (b z)) := by sorry

theorem slots_fast : Fast slots := by sorry

def count (A C a : ℝ) (dual : Bool) (z : ℕ) := Tape.index A C a dual (input z)
def depth (A a : ℝ) (z : ℕ) := Tape.depth A a (input z)
def bitsPerRow (A a : ℝ) (z : ℕ) := span (depth A a z)
def planesPerRow (A a : ℝ) (z : ℕ) := bytes (rank z) (2 * depth A a z)
def prefixSize (A C a : ℝ) (dual : Bool) (z : ℕ) := Commands.size A C a dual (input z)

theorem count_fast (A C a : ℝ) (dual : Bool) : Fast (count A C a dual) := by sorry

theorem depth_fast (A a : ℝ) : Fast (depth A a) := by sorry

theorem bits_fast (A a : ℝ) : Fast (bitsPerRow A a) := by sorry

theorem planes_fast (A a : ℝ) : Fast (planesPerRow A a) := by sorry

theorem prefix_fast (A C a : ℝ) (dual : Bool) : Fast (prefixSize A C a dual) := by sorry

def address (A C a : ℝ) (dual : Bool) (z : ℕ) : Fin (count A C a dual z) :=
  SignalCopy.loc (Port.positive A C a dual (input z)) z.unpair.2

theorem address_fast (A C a : ℝ) (dual : Bool) :
    Fast (fun z => (address A C a dual z).val) := by sorry

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One printer for all physical fan-outs at all requested sizes and addresses -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan.Request
open Model Control Retained
open GridPrinter.Request (Input parse key parse_fast parse_key)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open PulseAddress (small_width fast_groups fast_rank)
open Port (span)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Model.Generation (unsigned)

theorem pull {f₀ : ℕ → Input} (hi : Fast f₀) {w : Input → ℕ} {V : ∀ x, Circuit (w x)}
    (hV : Generation.Uniform GridPrinter.Request.parameters w V) :
    Generation.Uniform parameters (fun z => w (f₀ z)) (fun z => V (f₀ z)) := by sorry

theorem bits_pos (A a : ℝ) (z : ℕ) : 1 ≤ bitsPerRow A a z := by sorry

def width (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  size (prefixSize A C a dual z) (count A C a dual z)
    (slots z) (bitsPerRow A a z) (planesPerRow A a z)

def controller (A C a : ℝ) (dual : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) : Circuit (width A C a dual z) :=
  launch (m:=prefixSize A C a dual z) (planesPerRow A a z) (slots_pos z) (bits_pos A a z)
    (address A C a dual z) (V (input z))

theorem controller_uniform {V : ∀ x, Circuit (Port.size A C a dual x)}
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V) :
    Generation.Uniform parameters _ (controller A C a dual V) := by sorry

theorem controller_length (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    (controller A C a dual V z).length = (V (input z)).length +
      slots z * (bitsPerRow A a z+planesPerRow A a z) := by sorry

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Charging every header and field of every allocated group

The sparse table uses precisely the G.1 word length times K rows. The
dense table uses every group. Neither allocation depends on occupancy. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan.Request
open Model Control Retained
open GridPrinter.Request (Input parse key parse_fast parse_key)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open PulseAddress (small_width fast_groups fast_rank)
open Port (span)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ}

open Polynomial (X)

theorem slot_eq (z : ℕ) :
    slots z = Moments.slots (limit z) (exponent z) (PulseAddress.total (level z)) := by sorry

theorem allocation (K p t : ℕ) :
    Moments.slots K p t * (Moments.groupSize K p)^2 ≤ (2+t)*K := by sorry

theorem raw_price (K p t u : ℕ) :
    Moments.slots K p t * (span u + bytes (Moments.groupSize K p) (2*u)) ≤
      K * ((2+t) * (9*u+6)) := by sorry

def rule (b : ℕ) : Polynomial ℕ :=
  (2 + X^countPower) * (9 * (Polynomial.C b * X) + 6)

theorem eval_rule (b L : ℕ) :
    (rule b).eval L = (2+L^countPower)*(9*(b*L)+6) := by sorry

def costPoly (A a : ℝ) := rule (PulseAddress.slope (Tape.inner A) a)

theorem budget (A a : ℝ) (z : ℕ) (hL : 240 ≤ level z) :
    slots z * (bitsPerRow A a z+planesPerRow A a z) ≤ (limit z)*(costPoly A a).eval (level z) := by sorry

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reading a physical pulse row on arbitrary coherent input and matrix data -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan
open Model Control Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open Port (span)
open Hot (rows)
open GridTensorCore (read)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K g r κ : ℕ}

def raw (A C a : ℝ) (dual : Bool) (hj : j ≤ d)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) :=
  let x := (k,l,L,d,j)
  clean _ (Port.extra A C a dual x) (clean _ (Commands.extra A C a dual x)
    (Select.start A C a dual hj t v))

def base (A C a : ℝ) (dual flip : Bool) (hL : 240 ≤ L) (hj : j ≤ d)
    (s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) :=
  let x := (k,l,L,d,j)
  Commands.endState A C a dual x (Select.output A C a dual flip hL hj s t v)

def delivers (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ)
    (V : Circuit (Port.size A C a dual (k,l,L,d,j))) : Prop :=
  let x := (k,l,L,d,j)
  ∀ (t : Bits (Timed.clock A C x)) (v : State k l j d),
    run V (raw A C a dual hj t v) = Port.destination A C a dual flip hL hj s t v

theorem extract {hL : 240 ≤ L} {hj : j ≤ d} {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    (hv : Port.Delivers A C a dual flip k l hL hj V) :
    let x := (k,l,L,d,j)
    ∃ s : Fin (Tape.index A C a dual x) → ℝ, Select.Controls A C a dual x s ∧
      Commands.Records A C a dual x s ∧ delivers A C a dual flip k l hL hj s V := by sorry

def source (A C a : ℝ) (dual : Bool) (hj : j ≤ d)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) (b : Fin g → Planes r κ) :=
  start g (span (Tape.depth A a (k,l,L,d,j))) (bytes r κ) (planes b) (raw A C a dual hj t v)

def result (A C a : ℝ) (dual flip : Bool) (hL : 240 ≤ L) (hj : j ≤ d)
    (s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ)
    (i : Fin (Tape.index A C a dual (k,l,L,d,j)))
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) (b : Fin g → Planes r κ) :=
  sent (h:=span (Tape.depth A a (k,l,L,d,j))) (g:=g) (r:=bytes r κ)
    (Port.snapshot A C a dual (k,l,L,d,j) t s) (planes b) i (base A C a dual flip hL hj s t v)

def gate (A C a : ℝ) (dual : Bool) (x : Input) (hg : 1 ≤ g) (r κ : ℕ)
    (i : Fin (Tape.index A C a dual x)) (V : Circuit (Port.size A C a dual x)) :=
  launch (m:=Commands.size A C a dual x) (bytes r κ) hg
    (by unfold span; omega : 1 ≤ span (Tape.depth A a x)) i V

theorem gate_run {hL : 240 ≤ L} {hj : j ≤ d} {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    {s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ}
    (hv : delivers A C a dual flip k l hL hj s V) (hg : 1 ≤ g)
    (i : Fin (Tape.index A C a dual (k,l,L,d,j)))
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) (b : Fin g → Planes r κ) :
    run (gate A C a dual (k,l,L,d,j) hg r κ i V) (source A C a dual hj t v b) =
      result A C a dual flip hL hj s i t v b := by sorry

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Fan Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Combined price of input preparation, row dispatch and all matrix fan-outs -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan.Request
open Model Control Retained
open GridPrinter.Request (Input parse key parse_fast parse_key)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open PulseAddress (small_width fast_groups fast_rank)
open Port (span)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ}

theorem level_eq (z : ℕ) (hL : 1 ≤ (input z).2.2.1) : level z = (input z).2.2.1 := by sorry

def polynomial (A a : ℝ) (P : Polynomial ℕ) : Polynomial ℕ :=
  P + 2 * costPoly A a

theorem eval_polynomial (P Q : Polynomial ℕ) (L : ℕ) :
    (P + 2*Q).eval L = P.eval L + 2 * Q.eval L := by sorry

theorem price_sum {K u v w p q : ℕ}
    (h : u+u ≤ K * p) (he : v ≤ K * q) (hw : w = u+v) :
    w+w ≤ K * (p + 2*q) := by sorry

theorem charged {P : Polynomial ℕ} (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ)
    (hL : 240 ≤ (input z).2.2.1)
    (h : (V (input z)).length + (dagger (V (input z))).length ≤
      limit z*P.eval (input z).2.2.1) :
    let W := controller A C a dual V z
    W.length + (dagger W).length ≤ limit z*(polynomial A a P).eval (input z).2.2.1 := by sorry

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Forward and reverse action on a jointly coherent input and grid -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan
open Model Control Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open Port (span)
open Hot (rows)
open GridTensorCore (read)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K g r κ : ℕ}

def Delivered (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (i : Fin (Tape.index A C a dual (k,l,L,d,j))) (g r κ : ℕ)
    (W : Circuit (size (Commands.size A C a dual (k,l,L,d,j))
      (Tape.index A C a dual (k,l,L,d,j)) g (span (Tape.depth A a (k,l,L,d,j))) (bytes r κ))) : Prop :=
  let x := (k,l,L,d,j)
  ∃ s : Fin (Tape.index A C a dual x) → ℝ, Select.Controls A C a dual x s ∧
    Commands.Records A C a dual x s ∧
    ∀ (I : Type) [Fintype I] (t : I → Bits (Timed.clock A C x))
      (v : I → State k l j d) (b : I → Fin g → Planes r κ) (μ : I → ℂ),
      let ψ := ∑ t₀, μ t₀ • source A C a dual hj (t t₀) (v t₀) (b t₀)
      let φ := ∑ t₀, μ t₀ • result A C a dual flip hL hj s i (t t₀) (v t₀) (b t₀)
      run W ψ = φ ∧ run (dagger W) φ = ψ

theorem delivered {hL : 240 ≤ L} {hj : j ≤ d} {V : Circuit (Port.size A C a dual (k,l,L,d,j))}
    (hv : Port.Delivers A C a dual flip k l hL hj V) (hg : 1 ≤ g)
    (i : Fin (Tape.index A C a dual (k,l,L,d,j))) (r κ : ℕ) :
    Delivered A C a dual flip k l hL hj i g r κ (gate A C a dual (k,l,L,d,j) hg r κ i V) := by sorry

def Mapped (A C a : ℝ) (dual flip : Bool) (x : Input)
    (hL : 240 ≤ x.2.2.1) (hj : x.2.2.2.2 ≤ x.2.2.2.1)
    (i : Fin (Tape.index A C a dual x)) (g r κ : ℕ)
    (W : Circuit (size (Commands.size A C a dual x)
      (Tape.index A C a dual x) g (span (Tape.depth A a x)) (bytes r κ))) : Prop :=
  match x, hL, hj, i, W with
  | (k,l,_,_,_), hL, hj, i, W => Delivered A C a dual flip k l hL hj i g r κ W

def Loaded (A C a : ℝ) (dual flip : Bool) (x : Input)
    (hL : 240 ≤ x.2.2.1) (hj : x.2.2.2.2 ≤ x.2.2.2.1)
    (V : Circuit (Port.size A C a dual x)) : Prop :=
  match x, hL, hj, V with
  | (k,l,_,_,_), hL, hj, V => Port.Delivers A C a dual flip k l hL hj V

theorem mapped {x : Input} {hL : 240 ≤ x.2.2.1} {hj : x.2.2.2.2 ≤ x.2.2.2.1}
    {V : Circuit (Port.size A C a dual x)} (hv : Loaded A C a dual flip x hL hj V)
    (hg : 1 ≤ g) (i : Fin (Tape.index A C a dual x)) (r κ : ℕ) :
    Mapped A C a dual flip x hL hj i g r κ (gate A C a dual x hg r κ i V) := by sorry

namespace Request

def Runs (A C a : ℝ) (dual flip : Bool) (z : ℕ)
    (hL : 240 ≤ (input z).2.2.1) (hj : (input z).2.2.2.2 ≤ (input z).2.2.2.1)
    (W : Circuit (width A C a dual z)) : Prop :=
  Mapped A C a dual flip (input z) hL hj
    (address A C a dual z) (slots z) (rank z) (2 * depth A a z) W

theorem runs {V : ∀ x, Circuit (Port.size A C a dual x)} (z : ℕ)
    {hL : 240 ≤ (input z).2.2.1} {hj : (input z).2.2.2.2 ≤ (input z).2.2.2.1}
    (hv : Loaded A C a dual flip (input z) hL hj (V (input z))) :
    Runs A C a dual flip z hL hj (controller A C a dual V z) := by sorry

end Request
end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Fan Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single machine prepares both clocks and the endpoint, writes the commands,
and drives the physical control inputs of all allocated groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan.Request
open Model Control Retained
open GridPrinter.Request (Input parse key parse_fast parse_key)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open PulseAddress (small_width fast_groups fast_rank)
open Port (span)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ}

open HaarFinalParam (power)

theorem at_input (A C a : ℝ) (dual flip : Bool) :
    ∃ (P : Polynomial ℕ) (V : ∀ x, Circuit (Port.size A C a dual x)),
      Generation.Uniform GridPrinter.Request.parameters _ V ∧
      ∀ (x : Input) (K : ℕ), x.1 ≤ K → x.2.1 ≤ K → 1 ≤ K →
        (power countPower:ℝ) ≤ a → 1 ≤ x.2.2.2.1 →
        (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
        RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
        ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1, Loaded A C a dual flip x hL hj (V x) ∧
          (V x).length + (dagger (V x)).length ≤ K * P.eval x.2.2.1 := by sorry

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ (P : Polynomial ℕ) (W : ∀ z, Circuit (width A C a dual z)),
      Generation.Uniform parameters _ W ∧ Generation.Uniform parameters _ (fun z => dagger (W z)) ∧
      ∀ z : ℕ, let x := input z
      x.1 ≤ limit z → x.2.1 ≤ limit z → (power countPower:ℝ) ≤ a → 1 ≤ x.2.2.2.1 →
        (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
        RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
        ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1, Runs A C a dual flip z hL hj (W z) ∧
          (W z).length + (dagger (W z)).length ≤ limit z * P.eval x.2.2.1 := by sorry

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Requests for named chronological entries recover exactly the row and allocation -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan.Request
open Model Control Retained
open GridPrinter.Request (Input parse key parse_fast parse_key)
open PulseAddress.Bank
open GridPrinter (fadd fmul)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open PulseAddress (small_width fast_groups fast_rank)
open Port (span)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K : ℕ}

theorem exact_key (A C a : ℝ) (dual : Bool) (x : Input) (K₀ : ℕ)
    (j : Fin (Tape.index A C a dual x)) :
    let z := ask x K₀ j.val
    input z = x ∧ limit z = K₀+1 ∧ (address A C a dual z).val = j.val := by sorry

theorem extent (A a : ℝ) (x : Input) (hL : 240 ≤ x.2.2.1) (K₀ j : ℕ) :
    let z := ask x K₀ j
    let p := bits x.2.2.1 countPower x.2.2.2.1
    slots z = Moments.slots (K₀+1) p (PulseAddress.total x.2.2.1) ∧
      rank z = Moments.groupSize (K₀+1) p ∧ depth A a z = Tape.depth A a x := by sorry

def chronological (A C a : ℝ) (dual : Bool) (x : Input) (K₀ : ℕ)
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :=
  ask x K₀ (All.address h u i).val

theorem chronological_at {x : Input} (K₀ : ℕ)
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :
    let z := chronological A C a dual x K₀ h u i
    input z = x ∧ limit z = K₀+1 ∧ (address A C a dual z).val = (All.address h u i).val := by sorry

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Payload
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent command selection supplies each exact signal block -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan
open Model Control Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open Port (span)
open Hot (rows)
open GridTensorCore (read)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K g r κ : ℕ}

open PulseSlot (Header Signals)
open BitCircuit (code)
open RoutingRecord (Word)
open PulseCoordinate (Axis)
open ShuffleLift (slot)
variable {x : Input} {p w τ : ℕ}

def block (c : Header τ) (b : Fin g → Planes r κ) : Bits (g*(span τ+bytes r κ)) :=
  (read (rows g (span τ+bytes r κ))).symm (fun i => code (c,b i))

theorem block_at (c : Header τ) (b : Fin g → Planes r κ) (i : Fin g) :
    read (rows g (span τ+bytes r κ)) (block c b) i = code (c,b i) := by sorry

theorem block_dense (dual : Bool) (q : HaarDynamics.PulseChoice) (v : BitVec (τ+2))
    (t : Axis (2^p) (2^w) → ZMod (2^κ)) (i : Word p) :
    read (rows (2^p) (span τ+bytes (2^w) κ)) (block (PulseSlot.header dual q v) (dense t)) i =
      code (PulseSlot.signals i dual q v t) := by sorry

theorem block_occupied (dual : Bool) (q : HaarDynamics.PulseChoice) (v : BitVec (τ+2))
    (z : Fin g → Word (4*κ)) (i : Fin g) (t : PulseSparseSample.Cells p κ) (a₀ : Word p)
    (he : z i = PulseSparseSample.digits t a₀) :
    read (rows g (span τ+bytes 1 κ)) (block (PulseSlot.header dual q v) (sparse z)) i =
      code (PulseSlot.signals (w:=0) a₀ dual q v t) := by sorry

def command (A C a : ℝ) (dual : Bool) (x : Input)
    (s : Fin (Tape.index A C a dual x) → ℝ) (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) : Header (Tape.depth A a x) :=
  let y := Select.chosenTime A C a dual x t h u
  let q := PulseGrid.traceLabels (All.L (Tape.request x)) dual y i.val
  PulseSlot.header dual q (Port.values A C a dual x t s (All.address h u i))

theorem command_at {s : Fin (Tape.index A C a dual x) → ℝ}
    (hr : Commands.Records A C a dual x s) (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x))))
    (b : Fin g → Planes r κ) :
    output (Port.snapshot A C a dual x t s) (planes b) (All.address h u i) =
      block (command A C a dual x s t h u i) b := by sorry

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Fan Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Every in-range bank row names a unique signed digit and physical occurrence -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

variable {A C R a : ℝ} {dual : Bool} {x : ℕ}

abbrev Position (A C R a : ℝ) (dual : Bool) (x : ℕ) :=
  Fin (digits A C x) × Fin (outer R a dual x) × Fin (total (L x))

def index (p : Position A C R a dual x) := address p.1 p.2.1 p.2.2

theorem unique_index : Function.Injective (index (A:=A) (C:=C) (R:=R) (a:=a)
    (dual:=dual) (x:=x)) := by sorry

theorem decode (j : Fin (cells A C R a dual x)) :
    ∃ h : Fin (digits A C x), ∃ u : Fin (outer R a dual x),
    ∃ i : Fin (total (L x)), address h u i = j := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Original Alphabet Fan Staged
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual output has the chronological header and matrix at every group -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan
open Model Control Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open Port (span)
open Hot (rows)
open GridTensorCore (read)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K g r κ : ℕ}

open PulseSlot (Header Signals)
open BitCircuit (code)
open RoutingRecord (Word)
open PulseCoordinate (Axis)
open ShuffleLift (slot)
variable {x : Input} {p w τ : ℕ}

def staged (A C a : ℝ) (dual flip : Bool) (hL : 240 ≤ L) (hj : j ≤ d)
    (s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ)
    (h : Fin (All.digits A C (Tape.request (k,l,L,d,j))))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request (k,l,L,d,j))))
    (i : Fin (PulseAddress.total (All.L (Tape.request (k,l,L,d,j)))))
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) (b : Fin g → Planes r κ) :=
  let x := (k,l,L,d,j)
  let z := Port.snapshot A C a dual x t s
  let p := held (h:=span (Tape.depth A a x)) (g:=g) (r:=bytes r κ)
    z (planes b) (base A C a dual flip hL hj s t v)
  let m := body (Commands.size A C a dual x) (Tape.index A C a dual x)
    g (span (Tape.depth A a x)) (bytes r κ)
  slot (flat m (g*(span (Tape.depth A a x)+bytes r κ)))
    (block (command A C a dual x s t h u i) b) p

theorem staged_eq {hL : 240 ≤ L} {hj : j ≤ d}
    {s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ}
    (hr : Commands.Records A C a dual (k,l,L,d,j) s)
    (h : Fin (All.digits A C (Tape.request (k,l,L,d,j))))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request (k,l,L,d,j))))
    (i : Fin (PulseAddress.total (All.L (Tape.request (k,l,L,d,j)))))
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) (b : Fin g → Planes r κ) :
    result A C a dual flip hL hj s (All.address h u i) t v b =
      staged A C a dual flip hL hj s h u i t v b := by sorry

def Routed (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (q : Fin (Tape.index A C a dual (k,l,L,d,j))) (g r κ : ℕ)
    (W : Circuit (size (Commands.size A C a dual (k,l,L,d,j))
      (Tape.index A C a dual (k,l,L,d,j)) g (span (Tape.depth A a (k,l,L,d,j))) (bytes r κ))) : Prop :=
  let x := (k,l,L,d,j)
  ∃ h : Fin (All.digits A C (Tape.request x)),
  ∃ u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)),
  ∃ i : Fin (PulseAddress.total (All.L (Tape.request x))), All.address h u i = q ∧
  ∃ s : Fin (Tape.index A C a dual x) → ℝ, Select.Controls A C a dual x s ∧
    Commands.Records A C a dual x s ∧
    ∀ (I : Type) [Fintype I] (t : I → Bits (Timed.clock A C x))
      (v : I → State k l j d) (b : I → Fin g → Planes r κ) (μ : I → ℂ),
      let ψ := ∑ t₀, μ t₀ • source A C a dual hj (t t₀) (v t₀) (b t₀)
      let φ := ∑ t₀, μ t₀ • staged A C a dual flip hL hj s h u i (t t₀) (v t₀) (b t₀)
      run W ψ = φ ∧ run (dagger W) φ = ψ

theorem routed {hL : 240 ≤ L} {hj : j ≤ d}
    {q : Fin (Tape.index A C a dual (k,l,L,d,j))}
    {W : Circuit (size (Commands.size A C a dual (k,l,L,d,j))
      (Tape.index A C a dual (k,l,L,d,j)) g (span (Tape.depth A a (k,l,L,d,j))) (bytes r κ))}
    (hv : Delivered A C a dual flip k l hL hj q g r κ W) :
    Routed A C a dual flip k l hL hj q g r κ W := by sorry

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Fan Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single machine generates the complete front end and all physical group signals -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Fan
open Model Control Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open Port (span)
open Hot (rows)
open GridTensorCore (read)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j K g r κ : ℕ}

open PulseSlot (Header Signals)
open BitCircuit (code)
open RoutingRecord (Word)
open PulseCoordinate (Axis)
open ShuffleLift (slot)
variable {x : Input} {p w τ : ℕ}

def Printed (A C a : ℝ) (dual flip : Bool) (x : Input)
    (hL : 240 ≤ x.2.2.1) (hj : x.2.2.2.2 ≤ x.2.2.2.1)
    (i : Fin (Tape.index A C a dual x)) (g r κ : ℕ)
    (W : Circuit (size (Commands.size A C a dual x)
      (Tape.index A C a dual x) g (span (Tape.depth A a x)) (bytes r κ))) : Prop :=
  match x, hL, hj, i, W with
  | (k,l,_,_,_), hL, hj, i, W => Routed A C a dual flip k l hL hj i g r κ W

theorem printed {hL : 240 ≤ x.2.2.1} {hj : x.2.2.2.2 ≤ x.2.2.2.1}
    {i : Fin (Tape.index A C a dual x)}
    {W : Circuit (size (Commands.size A C a dual x)
      (Tape.index A C a dual x) g (span (Tape.depth A a x)) (bytes r κ))}
    (hv : Mapped A C a dual flip x hL hj i g r κ W) :
    Printed A C a dual flip x hL hj i g r κ W := by sorry

namespace Request
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open SmallEraseTM (parameters)

def Physical (A C a : ℝ) (dual flip : Bool) (z : ℕ)
    (hL : 240 ≤ (input z).2.2.1) (hj : (input z).2.2.2.2 ≤ (input z).2.2.2.1)
    (W : Circuit (width A C a dual z)) : Prop :=
  Printed A C a dual flip (input z) hL hj
    (address A C a dual z) (slots z) (rank z) (2 * depth A a z) W

theorem physical (A C a : ℝ) (dual flip : Bool) :
    ∃ (P : Polynomial ℕ) (W : ∀ z, Circuit (width A C a dual z)),
      Generation.Uniform parameters _ W ∧ Generation.Uniform parameters _ (fun z => dagger (W z)) ∧
      ∀ z : ℕ, let x := input z
      x.1 ≤ limit z → x.2.1 ≤ limit z → (power countPower:ℝ) ≤ a → 1 ≤ x.2.2.2.1 →
        (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
        RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
        ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1, Physical A C a dual flip z hL hj (W z) ∧
          (W z).length + (dagger (W z)).length ≤ limit z * P.eval x.2.2.1 := by sorry

end Request
end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Row Process
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single packet call between the generated compaction and restoration circuits -/
set_option autoImplicit false
set_option maxHeartbeats 350000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
namespace Process

abbrev size (K d u r b κ τ N : ℕ) :=
  max (Loader.size K d u r b κ τ) (width (Input r κ τ)+N)

def circuit (K d u r b κ τ : ℕ) (V : Circuit N) : Circuit (size K d u r b κ τ N) :=
  Around.circuit (Loader.circuit K d u r b κ τ) (beside (width (Input r κ τ)) V)

theorem fits (K d u r b κ τ N : ℕ) : pre d u r b κ τ ≤ size K d u r b κ τ N := by sorry

theorem length (K d u r b κ τ : ℕ) (V : Circuit N) :
    (circuit K d u r b κ τ V).length ≤ PulseSlot.fullPrice K d u r b κ τ + V.length := by sorry

theorem faithful (V : Circuit N) (h : packet K r b κ τ ≤ N) (e : Axes r κ)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r κ τ) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) :
    ‖defect (circuit K d u r b κ τ V) ((Loader.input K d u r b κ τ).trans
      (le_max_left (Loader.size K d u r b κ τ) (width (Input r κ τ)+N)))
        (portState d u b τ e (x.start b hu hp)) (portState d u b τ e (y.start b hu hp))‖ =
      ‖defect V h
        (packetState K b (controlOrder τ e) (x.target hr hb))
        (packetState K b (controlOrder τ e) (y.target hr hb))‖ := by sorry

variable {L D U R B P T W : ℕ → ℕ} {V : ∀ z, Circuit (W z)}

theorem uniform (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) (hw : Fast W) (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters _
      (fun z => circuit (L z) (D z) (U z) (R z) (B z) (P z) (T z) (V z)) := by sorry

end Process
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Guarded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The controlled tensor calls survive inside the generated ordered row -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge.Guard (Trace device span room machine)
open SmallCycleControl (Digit off)
open PulseSlot (branch)
open PulseSparsePlace (Controls)
namespace Guarded
variable {H q : ℕ}

abbrev rowsize (K d u r b κ τ a H N : ℕ) :=
  Process.size K d u r b κ τ (room (K+b^2) (span a H N))

def circuit (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Circuit (rowsize K d u r b κ τ a H N) :=
  Process.circuit K d u r b κ τ (device K b a q P F)

theorem trace (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Trace F (circuit K d u r b κ τ a q P F) q := by sorry

theorem length (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (circuit K d u r b κ τ a q P F).length =
      2*(Loader.circuit K d u r b κ τ).length +
        2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*P.length + q*F.length := by sorry

theorem cost (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (circuit K d u r b κ τ a q P F).length ≤ PulseSlot.fullPrice K d u r b κ τ +
        2*SmallCycleControl.price (K+b^2) + 2*P.length + q*F.length := by sorry

abbrev loadSize (r b κ τ : ℕ) := (shape 1 1 1 r b κ τ).load

theorem fit (K : ℕ) (h : loadSize r b κ τ ≤ span a H N) :
    packet K r b κ τ ≤ room (K+b^2) (span a H N) := by sorry

def data (x : Slice K d r κ τ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :=
  ∑ i, branch b x.values x.label i • ket (code ((x.row i).load hr hb))

def digit (b : ℕ) (x : Slice K d r κ τ) : Digit (K+b^2) :=
  ⟨x.n,by have h := x.hn; omega⟩

theorem target (x : Slice K d r κ τ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    x.target hr hb = tagged (off (digit b x)) (data x hr hb) := by sorry

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Guard Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reduction of the generated row defect to the actual q-fold machine or the overflow identity -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge.Guard (Trace device span room machine)
open SmallCycleControl (Digit off)
open PulseSlot (branch)
open PulseSparsePlace (Controls)
namespace Guarded
variable {H q : ℕ}

def payload (x : Slice K d r κ τ) (e : Axes r κ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    Space (loadSize r b κ τ) :=
  PulseRoutePlace.transport (loadOrder (K:=K) (d:=1) (u:=1) b (controlOrder τ e)).symm
    (data x hr hb)

theorem packed (x : Slice K d r κ τ) (e : Axes r κ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    packetState K b (controlOrder τ e) (x.target hr hb) =
      tagged (off (digit b x)) (payload x e hr hb) := by sorry

variable {C : Circuit N} {F : Circuit (N+1)}

theorem packet_error (hK : 0 < K) (q : ℕ) (P : Circuit H)
    (h : loadSize r b κ τ ≤ span a H N) (hf : Controls C F)
    (e : Axes r κ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (x y : Slice K d r κ τ) (hn : x.n = y.n) :
    let v := payload x e hr hb
    let w := payload y e hr hb
    ‖defect (device K b a q P F) (fit K h)
        (packetState K b (controlOrder τ e) (x.target hr hb))
        (packetState K b (controlOrder τ e) (y.target hr hb))‖ =
      if x.n ≤ b^2 then ‖defect (machine a q P C) h v w‖ else ‖v-w‖ := by sorry

theorem row_error (hK : 0 < K) (q : ℕ) (P : Circuit H)
    (h : loadSize r b κ τ ≤ span a H N) (hf : Controls C F)
    (e : Axes r κ) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r κ τ) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) (hn : x.n = y.n) :
    let v := payload x e hr hb
    let w := payload y e hr hb
    ‖defect (circuit K d u r b κ τ a q P F)
      ((Loader.input K d u r b κ τ).trans
        (le_max_left (Loader.size K d u r b κ τ)
          (width (Input r κ τ)+room (K+b^2) (span a H N))))
      (portState d u b τ e (x.start b hu hp)) (portState d u b τ e (y.start b hu hp))‖ =
      if x.n ≤ b^2 then ‖defect (machine a q P C) h v w‖ else ‖v-w‖ := by sorry

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Guard TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One uniform printer for comparison, matrix computation, q calls and restoration -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge.Guard (Trace device span room machine)
open SmallCycleControl (Digit off)
open PulseSlot (branch)
open PulseSparsePlace (Controls)
namespace Guarded
variable {H q : ℕ}
variable {L D U R B A T W J Q G I : ℕ → ℕ} {P : ∀ z, Circuit (W z)}
  {F : ∀ z, Circuit (J z+1)}

theorem width_fast (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast I) (hτ : Fast T) (hw : Fast W) :
    Fast (fun z => Process.size (L z) (D z) (U z) (R z) (B z) (I z) (T z) (W z)) := by sorry

theorem uniform (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast I) (hτ : Fast T) (ha : Fast A) (hw : Fast W) (hj : Fast J)
    (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hp : Generation.Uniform parameters W P)
    (hf : Generation.Uniform parameters _ F) :
    let m := fun z => rowsize (L z) (D z) (U z) (R z) (B z) (I z) (T z) (A z) (W z) (J z)
    let Z := fun z => circuit (L z) (D z) (U z) (R z) (B z) (I z) (T z)
      (A z) (Q z) (P z) (F z)
    Fast m ∧ Generation.Uniform parameters m Z ∧
      Generation.Uniform parameters m (fun z => dagger (Z z)) := by sorry

theorem positive (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    0 < (circuit K d u r b κ τ a q P F).length := by sorry

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Hold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Protecting all matrix and clock inputs while preserving the exact row error -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open ShuffleLift (slot slot_ket slot_run)

namespace Hold

theorem read (h : m+n ≤ M) (z : Bits m) (b : Bits n) :
    PulseSlot.padInput h (join z b) ∘ Fin.castLE ((Nat.le_add_right m n).trans h) = z := by sorry

theorem record (hm : 1 ≤ m) (h : m+n ≤ M) (z : Bits m) (v : Space n) :
    run (SignalCopy.program hm ((Nat.le_add_right m n).trans h))
      (clean M m (ReachPad h (tagged z v))) =
        slot (flat M m) z (ReachPad h (tagged z v)) := by sorry

theorem error (hm : 1 ≤ m) (h : m+n ≤ M) (z : Bits m) (v w : Space n) (V : Circuit M) :
    ‖defect (SignalCopy.protect hm ((Nat.le_add_right m n).trans h) V)
      (h.trans (Nat.le_add_right M m)) (tagged z v) (tagged z w)‖ =
      ‖defect V h (tagged z v) (tagged z w)‖ := by sorry

end Hold
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Label
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Identifying the complete physical label of a slice -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open PulseSlot (branch)
open FourierSchur.OriginalAlphabet.Empty (front)
namespace Hold

def label (e : Axes r κ) (R : Input r κ τ) : Bits (front r κ τ) :=
  join (code R.1.2) (code R.2 ∘ e)

abbrev tail (d u b : ℕ) := Nat.clog 2 d + b^2*Nat.clog 2 u

def rest (x : Slice K d r κ τ) (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) : Space (tail d u b) :=
  ∑ i, branch b x.values x.label i • ket
    (join (code (⟨x.n,x.hd⟩ : Fin d))
      (code ((x.row i).digits b hu hp) ∘ Field.order (b^2) u))

theorem row (x : Row K d r κ τ) (e : Axes r κ)
    (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    portState d u b τ e (ket (code (PulseSlot.ports (x.src b hu hp)))) =
      tagged (label e x.control) (ket (join (code (⟨x.n,x.hd⟩ : Fin d))
        (code (x.digits b hu hp) ∘ Field.order (b^2) u))) := by sorry

theorem start (x : Slice K d r κ τ) (e : Axes r κ) (b : ℕ)
    (hu : 2*r ≤ u) (hp : 0 < u) :
    portState d u b τ e (x.start b hu hp) =
      tagged (label e x.control) (rest x b hu hp) := by sorry

theorem positive (r κ τ : ℕ) : 1 ≤ front r κ τ := by sorry

theorem preserved (h : pre d u r b κ τ ≤ M) (V : Circuit M) (e : Axes r κ)
    (hu : 2*r ≤ u) (hp : 0 < u) (x y : Slice K d r κ τ) (he : x.control = y.control) :
    let s := front r κ τ
    let U := SignalCopy.protect (positive r κ τ) ((Nat.le_add_right s (tail d u b)).trans h) V
    let v := portState d u b τ e (x.start b hu hp)
    let w := portState d u b τ e (y.start b hu hp)
    ‖defect U (h.trans (Nat.le_add_right M s)) v w‖ = ‖defect V h v w‖ := by sorry

end Hold
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Secure
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Generated signal protection around the same literal guarded call list -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge.Guard (Trace device span room machine)
open SmallCycleControl (Digit off)
open PulseSlot (branch)
open PulseSparsePlace (Controls)
namespace Guarded
variable {H q : ℕ}
variable {L D U R B A T W J Q G I : ℕ → ℕ} {P : ∀ z, Circuit (W z)}
  {F : ∀ z, Circuit (J z+1)}
open FourierSchur.OriginalAlphabet.Empty (front)
open Hold (tail)

abbrev secureSize (K d u r b κ τ a H N : ℕ) :=
  rowsize K d u r b κ τ a H N + front r κ τ

abbrev inlet (K d u r b κ τ a H N : ℕ) :
    pre d u r b κ τ ≤ rowsize K d u r b κ τ a H N :=
  (Loader.input K d u r b κ τ).trans
    (le_max_left (Loader.size K d u r b κ τ)
      (width (Input r κ τ)+room (K+b^2) (span a H N)))

theorem space (K d u r b κ τ a H N : ℕ) :
    front r κ τ ≤ rowsize K d u r b κ τ a H N := by sorry

def secure (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Circuit (secureSize K d u r b κ τ a H N) :=
  SignalCopy.protect (Hold.positive r κ τ) (space K d u r b κ τ a H N)
    (circuit K d u r b κ τ a q P F)

theorem protected_row (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    PulseSlot.protectedRow (Fin.castLE (space K d u r b κ τ a H N))
      (circuit K d u r b κ τ a q P F) (secure K d u r b κ τ a q P F) := by sorry

theorem secure_length (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (secure K d u r b κ τ a q P F).length =
      (circuit K d u r b κ τ a q P F).length + 2*front r κ τ := by sorry

theorem secure_calls (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Trace F (secure K d u r b κ τ a q P F) q := by sorry

theorem generated (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast I) (hτ : Fast T) (ha : Fast A) (hw : Fast W) (hj : Fast J)
    (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hp : Generation.Uniform parameters W P)
    (hf : Generation.Uniform parameters _ F) :
    let m := fun z => secureSize (L z) (D z) (U z) (R z) (B z) (I z) (T z) (A z) (W z) (J z)
    let Z := fun z => secure (L z) (D z) (U z) (R z) (B z) (I z) (T z)
      (A z) (Q z) (P z) (F z)
    Fast m ∧ Generation.Uniform parameters m Z ∧
      Generation.Uniform parameters m (fun z => dagger (Z z)) := by sorry

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical tensor product of protected rows, with literal call counting -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge.Guard (Trace device span room machine)
open SmallCycleControl (Digit off)
open PulseSlot (branch)
open PulseSparsePlace (Controls)
namespace Guarded
variable {H q : ℕ}
variable {L D U R B A T W J Q G I : ℕ → ℕ} {P : ∀ z, Circuit (W z)}
  {F : ∀ z, Circuit (J z+1)}
open FourierSchur.OriginalAlphabet.Empty (front)
open Hold (tail)
open GridTensorCore (state)
open Hot (rows)

theorem bank_calls {V : Circuit m} {C : Circuit n} (h : Trace C V q) (g : ℕ) :
    Trace C (PulseAddress.Bank.bank (fun _ : Fin g => V)) (g*q) := by sorry

def grouped (g K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :=
  PulseAddress.Bank.bank (fun _ : Fin g => secure K d u r b κ τ a q P F)

theorem calls (g K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Trace F (grouped g K d u r b κ τ a q P F) (g*q) := by sorry

theorem total_length (g K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (grouped g K d u r b κ τ a q P F).length =
      g*(2*(Loader.circuit K d u r b κ τ).length +
      2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length + 2*P.length +
      2*front r κ τ) + (g*q)*F.length := by sorry

theorem run_groups (g K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1))
    (x : Fin g → Space (secureSize K d u r b κ τ a H N)) :
    run (grouped g K d u r b κ τ a q P F) (state (rows g _) x) =
      state (rows g _) (fun i => run (secure K d u r b κ τ a q P F) (x i)) := by sorry

theorem groups_uniform (hg : Fast G) (hg₁ : ∀ z, 1 ≤ G z)
    (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast I) (hτ : Fast T) (ha : Fast A) (hw : Fast W) (hj : Fast J)
    (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hp : Generation.Uniform parameters W P)
    (hf : Generation.Uniform parameters _ F) :
    let m := fun z => G z*secureSize (L z) (D z) (U z) (R z) (B z) (I z) (T z) (A z) (W z) (J z)
    let Z := fun z => grouped (G z) (L z) (D z) (U z) (R z) (B z) (I z) (T z)
      (A z) (Q z) (P z) (F z)
    Fast m ∧ Generation.Uniform parameters m Z ∧
      Generation.Uniform parameters m (fun z => dagger (Z z)) := by sorry

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Protected Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The signal copy and every work qubit are included in the measured defect -/
set_option autoImplicit false
set_option maxHeartbeats 620000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge.Guard (Trace device span room machine)
open SmallCycleControl (Digit off)
open PulseSlot (branch)
open PulseSparsePlace (Controls)
namespace Guarded
variable {H q : ℕ}
variable {L D U R B A T W J Q G I : ℕ → ℕ} {P : ∀ z, Circuit (W z)}
  {F : ∀ z, Circuit (J z+1)}
open FourierSchur.OriginalAlphabet.Empty (front)
open Hold (tail)

theorem preserved (h : pre d u r b κ τ ≤ M) (hs : front r κ τ ≤ M)
    (V : Circuit M) (e : Axes r κ) (hu : 2*r ≤ u) (hp : 0 < u)
    (x y : Slice K d r κ τ) (he : x.control = y.control) :
    let v := portState d u b τ e (x.start b hu hp)
    let w := portState d u b τ e (y.start b hu hp)
    ‖defect (SignalCopy.protect (Hold.positive r κ τ) hs V)
      (h.trans (Nat.le_add_right _ _)) v w‖ = ‖defect V h v w‖ := by sorry

abbrev start (K d u r b κ τ a H N : ℕ) :
    pre d u r b κ τ ≤ secureSize K d u r b κ τ a H N :=
  (inlet K d u r b κ τ a H N).trans (Nat.le_add_right _ _)

def state (a H N : ℕ) (e : Axes r κ) (hu : 2*r ≤ u) (hp : 0 < u)
    (b : ℕ) (x : Slice K d r κ τ) :=
  ReachPad (start K d u r b κ τ a H N) (portState d u b τ e (x.start b hu hp))

variable {C : Circuit N} {F₀ : Circuit (N+1)}

theorem combine_err (h : pre d u r b κ τ ≤ M) (hs : front r κ τ ≤ M)
    (V : Circuit M) (e : Axes r κ) (hu : 2*r ≤ u) (hp : 0 < u)
    (x y : Slice K d r κ τ) (he : x.control = y.control) (t : ℝ)
    (hV : ‖defect V h (portState d u b τ e (x.start b hu hp))
      (portState d u b τ e (y.start b hu hp))‖ = t) :
    ‖run (SignalCopy.protect (Hold.positive r κ τ) hs V)
      (ReachPad (h.trans (Nat.le_add_right M _)) (portState d u b τ e (x.start b hu hp))) -
        ReachPad (h.trans (Nat.le_add_right M (front r κ τ)))
          (portState d u b τ e (y.start b hu hp))‖ = t := by sorry

theorem error (hK : 0 < K) (q : ℕ) (P₀ : Circuit H)
    (h : loadSize r b κ τ ≤ span a H N) (hf : Controls C F₀)
    (e : Axes r κ) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r κ τ) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) (hn : x.n = y.n) :
    let v := payload x e hr hb
    let w := payload y e hr hb
    ‖run (secure K d u r b κ τ a q P₀ F₀) (state a H N e hu hp b x) -
      state a H N e hu hp b y‖ =
      if x.n ≤ b^2 then ‖defect (machine a q P₀ C) h v w‖ else ‖v-w‖ := by sorry

theorem norm (a H N : ℕ) (e : Axes r κ) (hu : 2*r ≤ u) (hp : 0 < u)
    (b : ℕ) (x : Slice K d r κ τ) :
    ‖state a H N e hu hp b x‖ = ‖x.start b hu hp‖ := by sorry

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The consecutive packet agrees exactly with the physical integer matrix machine -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}

theorem cast_combine {i j m n : ℕ} (e : Fin i ≃ Fin j) (f : Fin m ≃ Fin n)
    (he : ∀ x, (e x).val = x.val) (hf : ∀ x, (f x).val = x.val) :
    ∀ x, (combine e f x).val = x.val := by sorry

theorem match_pad {j : ℕ} (e : Fin m ≃ Fin n) (f : Fin n ≃ Fin j) (g : Fin m ≃ Fin j)
    (he : ∀ x, (e x).val = x.val) (h : e.trans f = g) (hm : m ≤ N) (hn : n ≤ N)
    (v : Space j) :
    ReachPad hm (PulseRoutePlace.transport g.symm v) =
      ReachPad hn (PulseRoutePlace.transport f.symm v) := by sorry

def addresses (K r b c : ℕ) :=
  enclosing K b (bodyOrder r (2*c) (ticks c) b)

theorem position (K r b c : ℕ) : ∀ x, (addresses K r b c x).val = x.val := by sorry

theorem agree (K r b c : ℕ) :
    (addresses K r b c).trans
      (packetOrder K b (controlOrder (ticks c) (axes r (2*c)))) = cellOrder K r b c := by sorry

theorem room {m n : ℕ} (e : Fin m ≃ Fin n) (h : m ≤ N) : n ≤ N := by sorry

theorem aligned (K r b c : ℕ) (h : _ ≤ N)
    (v : Space (PulseCompact.totalWidth K r b (2*c) (ticks c))) :
    ReachPad h (PulseRoutePlace.transport (cellOrder K r b c).symm v) =
      ReachPad (room (addresses K r b c) h)
        (packetState K b (controlOrder (ticks c) (axes r (2*c))) v) := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Matrix TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The integer matrix loader inside every controlled row and every physical group -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span room)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}

def store (r b q c : ℕ) := (DigitalPulse.Edge.Binary.Requests.shape (index r b q c)).total

theorem index_fast (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hc : Fast T) :
    Fast (fun z => index (R z) (B z) (Q z) (T z)) := by sorry

theorem store_fast (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hc : Fast T) :
    Fast (fun z => store (R z) (B z) (Q z) (T z)) := by sorry

theorem loader_uniform (hZ : Fast Z) (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hc : Fast T) :
    Generation.Uniform parameters _ (fun z => loader Z (index (R z) (B z) (Q z) (T z))) := by sorry

theorem ticks_fast (hc : Fast T) : Fast (fun z => ticks (T z)) := by sorry

theorem count_fast (hr : Fast R) (hc : Fast T) :
    Fast (fun z => inletCount (R z) (T z)) := by sorry

abbrev rowSize (K d u r b q c N : ℕ) :=
  Guarded.secureSize K d u r b (2*c) (ticks c) (inletCount r c) (store r b q c) N

def row (Z : Request → ℤ) (K d u r b q c : ℕ) (F : Circuit (N+1)) : Circuit (rowSize K d u r b q c N) :=
  Guarded.secure K d u r b (2*c) (ticks c) (inletCount r c) q (loader Z (index r b q c)) F

def batch (Z : Request → ℤ) (g K d u r b q c : ℕ) (F : Circuit (N+1)) :=
  Guarded.grouped g K d u r b (2*c) (ticks c) (inletCount r c) q (loader Z (index r b q c)) F

theorem generated (hZ : Fast Z) (hg : Fast G) (hg₁ : ∀ z, 1 ≤ G z)
    (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hc : Fast T) (hj : Fast J) (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z)
    (hf : Generation.Uniform parameters _ F) :
    let m := fun z => G z * rowSize (L z) (D z) (U z) (R z) (B z) (Q z) (T z) (J z)
    let V := fun z => batch Z (G z) (L z) (D z) (U z) (R z) (B z) (Q z) (T z) (F z)
    Fast m ∧ Generation.Uniform parameters m V ∧
      Generation.Uniform parameters m (fun z => dagger (V z)) := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Matrix Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preservation of every matrix-cell defect through physical packet and row wiring -/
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}

abbrev inside (K r b c : ℕ) := registers (K+b^2) + DigitalPulse.Edge.Binary.Order.packet r b c

theorem convert (V : Circuit N) (e : Fin m ≃ Fin n) (h : m ≤ N) (k : p ≤ N)
    (x y : Space n) (v w : Space p)
    (hv : ReachPad h (PulseRoutePlace.transport e.symm x) = ReachPad k v)
    (hw : ReachPad h (PulseRoutePlace.transport e.symm y) = ReachPad k w) :
    ‖defect V k v w‖ = ‖defect (logical e h V) (physical_room e.symm h) x y‖ := by sorry

theorem error_at (V : Circuit N) (h : inside K r b c ≤ N)
    (x y : Space (PulseCompact.totalWidth K r b (2*c) (ticks c))) :
    let e := cellOrder K r b c
    let J := packetState K b (controlOrder (ticks c) (axes r (2*c)))
    ‖defect V (room (addresses K r b c) h) (J x) (J y)‖ =
      ‖defect (logical e h V) (physical_room e.symm h) x y‖ := by sorry

theorem process_error (V : Circuit N) (h : inside K r b c ≤ N)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r (2*c) (ticks c)) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) :
    let e := cellOrder K r b c
    let J := portState d u b (ticks c) (axes r (2*c))
    ‖defect (Process.circuit K d u r b (2*c) (ticks c) V)
      ((Loader.input K d u r b (2*c) (ticks c)).trans
        (le_max_left (Loader.size K d u r b (2*c) (ticks c))
          (width (Input r (2*c) (ticks c))+N)))
      (J (x.start b hu hp)) (J (y.start b hu hp))‖ =
      ‖defect (logical e h V) (physical_room e.symm h) (x.target hr hb) (y.target hr hb)‖ := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Loaded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The very same generated matrix-row circuit, with protected parameter registers,
has exactly the coherent error of the interpreted pulse cell. -/

set_option autoImplicit false
set_option maxHeartbeats 145000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}

theorem combineDevice (q a : ℕ) (P₀ : Circuit H) (F₀ : Circuit (N+1))
    (e : Axes r κ) (x y : Slice K d r κ τ) (he : x.control = y.control)
    (hu : 2*r ≤ u) (hp : 0 < u) (t : ℝ)
    (hw : ‖defect (Guarded.circuit K d u r b κ τ a q P₀ F₀)
      ((Loader.input K d u r b κ τ).trans
        (le_max_left (Loader.size K d u r b κ τ)
          (width (Input r κ τ) + DigitalPulse.Edge.Guard.room (K+b^2) (span a H N))))
      (portState d u b τ e (x.start b hu hp)) (portState d u b τ e (y.start b hu hp))‖ = t) :
    ‖run (Guarded.secure K d u r b κ τ a q P₀ F₀) (Guarded.state a H N e hu hp b x) -
      Guarded.state a H N e hu hp b y‖ =
      t := by sorry

theorem secure_error (q a : ℕ) (P₀ : Circuit H) (F₀ : Circuit (N+1))
    (h : inside K r b c ≤ DigitalPulse.Edge.Guard.room (K+b^2) (span a H N))
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r (2*c) (ticks c)) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) :
    let V := device K b a q P₀ F₀
    let e := cellOrder K r b c
    ‖run (Guarded.secure K d u r b (2*c) (ticks c) a q P₀ F₀) (Guarded.state a H N (axes r (2*c)) hu hp b x) -
      Guarded.state a H N (axes r (2*c)) hu hp b y‖ =
      ‖defect (logical e h V) (physical_room e.symm h) (x.target hr hb) (y.target hr hb)‖ := by sorry

abbrev extent (K r b q c N : ℕ) :=
  DigitalPulse.Edge.Guard.room (K+b^2) (span (inletCount r c) (store r b q c) N)

def token (Z : Request → ℤ) (K r b q c : ℕ) (F : Circuit (N+1)) :
    Circuit (extent K r b q c N) :=
  device K b (inletCount r c) q (loader Z (index r b q c)) F

def inputs (b q N : ℕ) (hu : 2*r ≤ u) (hp : 0 < u)
    (x : Slice K d r (2*c) (ticks c)) : Space (rowSize K d u r b q c N) :=
  Guarded.state (inletCount r c) (store r b q c) N (axes r (2*c)) hu hp b x

theorem loaded (Z : Request → ℤ) (F : Circuit (N+1)) (h : inside K r b c ≤ extent K r b q c N)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r (2*c) (ticks c)) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) :
    let e := cellOrder K r b c
    let V := logical e h (token Z K r b q c F)
    ‖run (row Z K d u r b q c F) (inputs b q N hu hp x) - inputs b q N hu hp y‖ =
      ‖defect V (physical_room e.symm h) (x.target hr hb) (y.target hr hb)‖ := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Faithful
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Relating the physical protected row to the routing table on every coherent slice. -/

set_option autoImplicit false
set_option maxHeartbeats 215000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}

abbrev fromPort (K d u r b q c N : ℕ) :
    pre d u r b (2*c) (ticks c) ≤ rowSize K d u r b q c N :=
  Guarded.start K d u r b (2*c) (ticks c) (inletCount r c) (store r b q c) N

def ports (d u r b c : ℕ) := portOrder d u b (ticks c) (axes r (2*c))

def through (Z : Request → ℤ) (K d u r b q c : ℕ) (F : Circuit (N+1)) :=
  logical (ports d u r b c) (fromPort K d u r b q c N) (row Z K d u r b q c F)

theorem pair_error (C : Circuit N) (e : Fin m ≃ Fin n) (h : m ≤ N)
    (x y : Space n) (v w : Space N)
    (hv : v = ReachPad h (PulseRoutePlace.transport e.symm x))
    (hw : w = ReachPad h (PulseRoutePlace.transport e.symm y)) :
    ‖defect (logical e h C) (physical_room e.symm h) x y‖ = ‖run C v - w‖ := by sorry

theorem input_eq (N b q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u)
    (x : Slice K d r (2*c) (ticks c)) :
    inputs b q N hu hp x =
      ReachPad (fromPort K d u r b q c N)
        (PulseRoutePlace.transport (ports d u r b c).symm (x.start b hu hp)) := by sorry

theorem route (Z : Request → ℤ) (F : Circuit (N+1)) (h : inside K r b c ≤ extent K r b q c N)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r (2*c) (ticks c)) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) :
    ‖defect (logical (ports d u r b c) (fromPort K d u r b q c N)
        (row Z K d u r b q c F))
      (physical_room (ports d u r b c).symm (fromPort K d u r b q c N))
      (x.start b hu hp) (y.start b hu hp)‖ =
      ‖defect (logical (cellOrder K r b c) h (token Z K r b q c F))
        (physical_room (cellOrder K r b c).symm h) (x.target hr hb) (y.target hr hb)‖ := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Roll
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact evaluation of the loss estimate on the generated, protected rows. -/

set_option autoImplicit false
set_option maxHeartbeats 235000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}
open DigitalPulse.Edge (CellWorks timed_packet_error frac lossPart)
open DigitalPulse.Arithmetic (register)
open DigitalPulse HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open PulseCompact
open scoped Classical _root_.Matrix
variable {δ t : ℝ}

def sl (hn : n ≤ K) (hd : n < d) (R : Input r κ τ)
    (v : Word n (2*r) → ℂ) (i : Option (Word n (2*r))) : Slice K d r κ τ :=
  ⟨n,hn,hd,R,v,i⟩

theorem collect {α : Type} [Fintype α] (C : Circuit N) (h h' : m ≤ N) (v w v' w' : α → Space m)
    (hv : v = v') (hw : w = w') (x : α → Space p)
    (y : α → Space p)
    (he : ∀ i, ‖x i - y i‖ = ‖defect C h (v i) (w i)‖) {s : ℝ}
    (ht : ∑ i, ‖defect C h' (v' i) (w' i)‖^2 ≤ s) :
    ∑ i, ‖x i - y i‖^2 ≤ s := by sorry

def good (Z : Request → ℤ) (F : Circuit (N+1)) (g : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (h : inside K r b c ≤ extent K r b q c N) (δ : ℝ) :=
  let e := cellOrder K r b c
  CellWorks hr hb (physical_room e.symm h) (logical e h (token Z K r b q c F)) g q δ

theorem transfer [NeZero r] {F₀ : Circuit (N+1)}
    {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : inside K r b c ≤ extent K r b q c N}
    (hw : good Z F₀ g hr hb h δ) (hg : ∃ j : ℕ, g = 2^j)
    (hu : 2*r ≤ u) (hp : 0 < u) (hn : n ≤ K) (hd : n < d)
    (a : Fin g) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^(2*c))) (p : Point g r) (hz : p ∈ box z)
    (v w : Word n (2*r) → ℂ)
    (he : w = if b^2 < n then v else tensor n (chosen r hg dual y) a t p *ᵥ v) :
    let R := DigitalPulse.Arithmetic.register a dual y n (clockWord (ticks c) t) z
    let I := fun v i => inputs b q N hu hp (sl hn hd R v i)
    let l := lossPart hr (chosen r hg dual y) q (frac (2*c) (ticks c)) t a p v
    ∑ i, ‖run (row Z K d u r b q c F₀) (I v i) - I w i‖^2 ≤
      (∑ i, ‖v i‖^2) * δ^2 + 4*(∑ i, ‖l i‖^2) := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact routing-table predicate for the concrete protected row. -/

set_option autoImplicit false
set_option maxHeartbeats 238000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}

open PulseRoute (widthN)
open PulseSlot (faithful)
variable {k w : ℕ}

theorem identical (C : Circuit M) (V : Circuit N) (h h' : m ≤ M) (s s' : n ≤ N)
    (x y : Space m) (v w : Space n)
    (he : ‖defect C h x y‖ = ‖defect V s v w‖) :
    ‖defect C h' x y‖ = ‖defect V s' v w‖ := by sorry

theorem slot_eq (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h₀ : PulseCompact.totalWidth K (2^w) b κ τ ≤ N)
    (s : PulseSlot.rowWidth k m b w κ τ ≤ M) (C : Circuit N) (V : Circuit M)
    (h : ∀ (hu : 2*2^w ≤ 2^(w+1)) (hp : 0 < 2^(w+1))
      (x y : Slice K (2^widthN (k+m)) (2^w) κ τ), x.actual → y.actual →
      x.control = y.control →
      ‖defect V s (x.start b hu hp) (y.start b hu hp)‖ =
        ‖defect C h₀ (x.target hr hb) (y.target hr hb)‖) :
    faithful (k:=k) (m:=m) (w:=w) hr hb h₀ C s V := by sorry

theorem slot (Z : Request → ℤ) (F : Circuit (N+1))
    (h : inside K (2^w) b c ≤ extent K (2^w) b q c N)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (k m : ℕ)
    (h₀ : PulseCompact.totalWidth K (2^w) b (2*c) (ticks c) ≤ extent K (2^w) b q c N)
    (s : PulseSlot.rowWidth k m b w (2*c) (ticks c) ≤
      rowSize K (2^widthN (k+m)) (2^(w+1)) (2^w) b q c N) :
    faithful (k:=k) (m:=m) (w:=w) hr hb h₀
      (logical (cellOrder K (2^w) b c) h (token Z K (2^w) b q c F))
      s (through Z K (2^widthN (k+m)) (2^(w+1)) (2^w) b q c F) := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error and its reverse on all rows in one application of the matrix printer. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}
open GridTensorCore (state)
open Hot (rows)
variable {δ : ℝ}

theorem copied (V : Circuit M) (x y : Fin g → Space M)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (he : ∀ i, ‖run V (x i) - y i‖ ≤ δ) :
    let v := state (rows g _) x
    let w := state (rows g _) y
    let C := PulseAddress.Bank.bank (fun _ : Fin g => V)
    ‖run C v - w‖ ≤ g*δ ∧ ‖run (dagger C) w - v‖ ≤ g*δ := by sorry

theorem all_rows (Z : Request → ℤ) (F : Circuit (N+1))
    (x y : Fin g → Space (rowSize K d u r b q c N))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (he : ∀ i, ‖run (row Z K d u r b q c F) (x i) - y i‖ ≤ δ) :
    let v := state (rows g _) x
    let w := state (rows g _) y
    let C : Circuit (g * rowSize K d u r b q c N) := batch Z g K d u r b q c F
    ‖run C v - w‖ ≤ g*δ ∧ ‖run (dagger C) w - v‖ ≤ g*δ := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Isolated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A copied physical row cannot change the matrix and command signals on clean work. -/

set_option autoImplicit false
set_option maxHeartbeats 370000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}
open PulseSparseBridge (coeff entry defect_square)
open PulseSlot (protectedRow noCross)
open BitCircuit (Encoding)
open scoped Classical InnerProductSpace

theorem re_part (C : Circuit M) (e : Fin m ≃ Fin n) (h : m ≤ M) (s : n ≤ M)
    (v w : Space n) :
    (coeff s (logical e h C) v w).re =
      (coeff h C (PulseRoutePlace.transport e.symm v)
        (PulseRoutePlace.transport e.symm w)).re := by sorry

theorem coeff_change (C : Circuit M) (e : Fin m ≃ Fin n) (h : m ≤ M) (s : n ≤ M)
    (v w : Space n) :
    coeff s (logical e h C) v w =
      coeff h C (PulseRoutePlace.transport e.symm v)
        (PulseRoutePlace.transport e.symm w) := by sorry

theorem disjoint (h : m+n ≤ M) (V : Circuit M) (W : Circuit (M+m))
    (hw : protectedRow (Fin.castLE ((Nat.le_add_right m n).trans h)) V W)
    {v w : Bits m} (hne : v ≠ w) (i j : Bits n) :
    coeff (h.trans (Nat.le_add_right M m)) W (ket (join v i)) (ket (join w j)) = 0 := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Solves
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The spare contributes only the original tensor error. There is no measurement or promise about the non-vacuum contents of the spare. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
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

open PulseCompact (beside)
open Guard (widthAt Solves)

theorem spare_error (C : Circuit N) (x : Space N) :
    ‖run (beside N C) (Model.clean N N x) - Model.clean N N x‖ =
      ‖x‖ * ‖run C (ket (zeros N)) - ket (zeros N)‖ := by sorry

theorem twin_error {C : Circuit N} {x y : Space N} (hx : ‖x‖ = 1)
    (he : ‖run C x - y‖ ≤ δ) (hv : ‖run (dagger C) (ket (zeros N)) - ket (zeros N)‖ ≤ δ) :
    ‖run (twin C) (Model.clean N N x) - Model.clean N N y‖ ≤ 2*δ := by sorry

theorem solves {C : Circuit N} {hb : 2 ≤ b} {h : widthAt b j ≤ N}
    (hc : Solves hb h C δ) :
    Solves hb (h.trans (Nat.le_add_right N N)) (twin C) (2*δ) := by sorry

theorem positive (hb : 2 ≤ b) (h : widthAt b j ≤ N) : 0 < N := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Row Cross
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! No off-diagonal clean matrix entries survive in the logical row coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 370000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}
open PulseSparseBridge (coeff entry defect_square)
open PulseSlot (protectedRow noCross)
open BitCircuit (Encoding)
open scoped Classical InnerProductSpace

variable {S R' : Type} [Encoding S] [Encoding R']

theorem permutation (e : Fin m ≃ Fin (width S)) {x y : S} (hne : x ≠ y) :
    code x ∘ e ≠ code y ∘ e := by sorry

theorem separate (e : Fin m ≃ Fin (width S)) (f : Fin n ≃ Fin (width R'))
    (h : m+n ≤ M) (V : Circuit M) (W : Circuit (M+m))
    (hw : protectedRow (Fin.castLE ((Nat.le_add_right m n).trans h)) V W)
    (s : width (S × R') ≤ M+m) :
    noCross s (logical (combine e f) (h.trans (Nat.le_add_right M m)) W) := by sorry

open PulseSlot (Port Signals)

theorem separated (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1))
    (e : Axes r κ)
    (s : width (Port d u r b κ τ) ≤ Guarded.secureSize K d u r b κ τ a H N) :
    noCross s (logical (portOrder d u b τ e) (Guarded.start K d u r b κ τ a H N)
      (Guarded.secure K d u r b κ τ a q P F)) := by sorry

theorem isolated (Z : Request → ℤ) (F : Circuit (N+1)) (K d u r b q c : ℕ)
    (s : width (Port d u r b (2*c) (ticks c)) ≤ rowSize K d u r b q c N) :
    noCross s (through Z K d u r b q c F) := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Transposition
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Local conditional exchanges avoid any gate charge proportional to unused wires. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

namespace Local
open PulseCompact (beside)
open PulseRoutePlace (transport transport_apply transport_ket extend_relabel)

def swap (i : Fin n) : Equiv.Perm (Fin (n+n)) := Equiv.swap (left n n i) (right n n i)

theorem swap_bits (i : Fin n) (x : Bits (n+n)) (v : Bits 1) :
    changeBits (join x v) (first i) (second i) (join x v (flag n)) =
      join (if v 0 then x ∘ (swap i).symm else x) v := by sorry

theorem swap_split (i : Fin n) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (row i) ψ) v =
      if v 0 then transport (swap i) (split (flat (n+n) 1) ψ v)
      else split (flat (n+n) 1) ψ v := by sorry

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Row Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Per row, q actual controlled calls and the full forward and reverse loading costs. -/

set_option autoImplicit false
set_option maxHeartbeats 370000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}
open PulseSparseBridge (coeff entry defect_square)
open PulseSlot (protectedRow noCross)
open BitCircuit (Encoding)
open scoped Classical InnerProductSpace

open DigitalPulse.Edge (rowCharge)
open DigitalPulse.Edge.Binary.Order (ordered_length physical)
open DigitalPulse.Edge.Guard (inverted)
open FourierSchur.OriginalAlphabet.Empty (front)
open PulseRoute (widthN)
variable {k w : ℕ} {cost δ ε : ℝ}

theorem cover (K d u r b q c N : ℕ) :
    width (PulseSlot.Port d u r b (2*c) (ticks c)) ≤ rowSize K d u r b q c N := by sorry

theorem trace (Z : Request → ℤ) (K d u r b q c : ℕ) (F : Circuit (N+1)) :
    Trace F (through Z K d u r b q c F) q := by sorry

theorem count (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (Guarded.secure K d u r b κ τ a q P F).length ≤
      PulseSlot.fullPrice K d u r b κ τ + (device K b a q P F).length + 2*front r κ τ := by sorry

def fee (K d u r b q c : ℕ) (cost : ℝ) :=
  PulseSlot.fullPrice K d u r b (2*c) (ticks c) + ⌈rowCharge K r b q c cost⌉₊ +
    2*front r (2*c) (ticks c)

theorem bound (Z : Request → ℤ) (d u : ℕ) (F : Circuit (N+1))
    (hc : ((token Z K r b q c F).length:ℝ) ≤ rowCharge K r b q c cost) :
    (through Z K d u r b q c F).length ≤ fee K d u r b q c cost := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Pins
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sweep just the active wires of each gate. Reversing the sweep implements the inverse coordinate permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

namespace Local
open PulseCompact (beside)
open PulseRoutePlace (transport transport_apply transport_ket extend_relabel)

noncomputable def route : List (Fin n) → Equiv.Perm (Fin (n+n))
  | [] => Equiv.refl _
  | i :: xs => (swap i).trans (route xs)

theorem route_snoc (xs : List (Fin n)) (i : Fin n) :
    route (xs ++ [i]) = (route xs).trans (swap i) := by sorry

theorem route_inv (xs : List (Fin n)) : route xs.reverse = (route xs).symm := by sorry

theorem untouched (xs : List (Fin n)) (i : Fin n) (h : i ∉ xs) :
    route xs (left n n i) = left n n i := by sorry

theorem touched (xs : List (Fin n)) (i : Fin n) (hx : xs.Nodup) (h : i ∈ xs) :
    route xs (right n n i) = left n n i := by sorry

def pins (g : Gate n) := List.ofFn fun i => g.wires (.inl i)

theorem pins_nodup (g : Gate n) : (pins g).Nodup := by sorry

theorem hit (g : Gate n) (j : Fin g.active) :
    route (pins g) (right n n (g.wires (.inl j))) = left n n (g.wires (.inl j)) := by sorry

theorem router (xs : List (Fin n)) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (xs.flatMap row) ψ) v =
      if v 0 then transport (route xs) (split (flat (n+n) 1) ψ v)
      else split (flat (n+n) 1) ψ v := by sorry

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Row Instance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Attaching the selected tensor and arithmetic list to *every* packed table size.
The same arithmetic plan, F and workspace serve every population and table length. -/

set_option autoImplicit false
set_option maxHeartbeats 370000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}
open PulseSparseBridge (coeff entry defect_square)
open PulseSlot (protectedRow noCross)
open BitCircuit (Encoding)
open scoped Classical InnerProductSpace

open DigitalPulse.Edge (rowCharge)
open DigitalPulse.Edge.Binary.Order (ordered_length physical)
open DigitalPulse.Edge.Guard (inverted)
open FourierSchur.OriginalAlphabet.Empty (front)
open PulseRoute (widthN)
variable {k w : ℕ} {cost δ ε : ℝ}

def installed (Z : Request → ℤ) (K g q c : ℕ)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (cost ε : ℝ) : Prop :=
  ∃ N, ∃ F : Circuit (N+1), ∃ h : inside K (2^w) b c ≤ extent K (2^w) b q c N,
    good Z F g hr hb h ε ∧ (F.length:ℝ) ≤ 22*cost ∧
    ∀ k m : ℕ,
    let d := 2^widthN (k+m)
    let u := 2^(w+1)
    let S := cover K d u (2^w) b q c N
    let V := through Z K d u (2^w) b q c F
    let U := logical (cellOrder K (2^w) b c) h (token Z K (2^w) b q c F)
    let B := batch Z g K d u (2^w) b q c F
    PulseSlot.faithful (k:=k) (m:=m) (w:=w) hr hb
        (physical_room (cellOrder K (2^w) b c).symm h) U S V ∧
      noCross S V ∧ V.length ≤ fee K d u (2^w) b q c cost ∧
      Trace F V q ∧ Trace (dagger F) (dagger V) q ∧
      Trace F B (g*q) ∧ Trace (dagger F) (dagger B) (g*q)

theorem install {hr : 2*(2^w) ≤ b} {hb : 2 ≤ b}
    (hp : physical Z K g q c hr hb cost δ ε) :
    installed Z K g q c hr hb cost ε := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply a one- or two-wire step on the selected bank without approximating or controlling its local matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

namespace Local
open PulseCompact (beside)
open PulseRoutePlace (transport transport_apply transport_ket extend_relabel)

def insert (g : Gate n) : Circuit (n+n+1) :=
  (pins g).reverse.flatMap row ++ place (flat (n+n) 1) (beside n [g]) ++ (pins g).flatMap row

theorem length_rows (xs : List (Fin n)) : (xs.flatMap row).length = 7*xs.length := by sorry

theorem length_insert (g : Gate n) : (insert g).length = 14*g.active+1 := by sorry

theorem relocated (g : Gate n) (ψ : Space (n+n)) :
    transport (route (pins g)) (run (beside n [g]) (transport (route (pins g)).symm ψ)) =
      run (place (flat n n) [g]) ψ := by sorry

theorem insertion (g : Gate n) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (insert g) ψ) v =
      if v 0 then run (place (flat n n) [g]) (split (flat (n+n) 1) ψ v)
      else run (beside n [g]) (split (flat (n+n) 1) ψ v) := by sorry

def selected (C : Circuit n) : Circuit (n+n+1) := C.flatMap insert

theorem selected_bound (C : Circuit n) :
    15*C.length ≤ (selected C).length ∧ (selected C).length ≤ 29*C.length := by sorry

theorem selection (C : Circuit n) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (selected C) ψ) v =
      if v 0 then run (place (flat n n) C) (split (flat (n+n) 1) ψ v)
      else run (beside n C) (split (flat (n+n) 1) ψ v) := by sorry

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Row Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single arithmetic evaluator supplies the signed matrix words in all of the rows.
The tensor list selected in the analytic existence result is still an instance witness. -/

set_option autoImplicit false
set_option maxHeartbeats 370000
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
open BitCircuit (width code)
open PulseSlot (Slice Row Raw Out Load)
open DigitalPulse.Arithmetic (Input)
open PulseRoutePlace (transport_ket)
open Tableaux (Word)
variable {m n p a d u r b K τ κ : ℕ}
open SmallUniform (widen widen_length widen_run widen_uniform)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
variable {N M : ℕ}
open DigitalPulse.Edge (ticks)
open DigitalPulse.Edge.Binary.Order (bodyOrder payloadOrder row_agrees axes cellOrder
  combine_trans logical interpreted physical_room enclosing)
open SmallCycleControl (registers)
open PulseRoutePlace (transport)
namespace Matrix
variable {g q c : ℕ}
open DigitalPulse.Edge.Binary.Requests (index loader)
open DigitalPulse.Edge.Binary.Order (inletCount)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Guard (Trace device span)
variable {Z : Request → ℤ} {H : ℕ}
variable {L D U R B J T Q G : ℕ → ℕ} {F : ∀ z, Circuit (J z+1)}
open PulseSparseBridge (coeff entry defect_square)
open PulseSlot (protectedRow noCross)
open BitCircuit (Encoding)
open scoped Classical InnerProductSpace

open DigitalPulse.Edge (rowCharge)
open DigitalPulse.Edge.Binary.Order (ordered_length physical)
open DigitalPulse.Edge.Guard (inverted)
open FourierSchur.OriginalAlphabet.Empty (front)
open PulseRoute (widthN)
variable {k w : ℕ} {cost δ ε : ℝ}

open DigitalPulse (directCharge)
open DigitalPulse.Arithmetic (digits)
open DigitalPulse.Edge.Binary.Requests (shape)

theorem rows_for_cells {σ A C : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hC : 2 ≤ C) :
    ∃ Z : Request → ℤ, Fast Z ∧
      Generation.Uniform parameters (fun i => (DigitalPulse.Edge.Binary.Requests.shape i).total) (loader Z) ∧
      Generation.Uniform parameters (fun i => (DigitalPulse.Edge.Binary.Requests.shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g w b q : ℕ) (L : ℝ) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b),
      0 < K → 0 < q → 1 ≤ L → 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (C*L) → (q:ℝ) ≤ Real.exp (C*L) →
      installed Z K g q (digits A C L) hr hb (directCharge F B s E b σ A C L)
        (Real.exp (-A*L)) := by sorry

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Trigger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At most thirty primitive gates per source gate, including reset, with exact control on the doubled workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

namespace Local
open PulseCompact (beside)
open PulseRoutePlace (transport transport_apply transport_ket extend_relabel)

def trigger (C : Circuit n) : Circuit (n+n+1) :=
  place (flat (n+n) 1) (beside n (dagger C)) ++ selected C

theorem trigger_bound (C : Circuit n) :
    16*C.length ≤ (trigger C).length ∧ (trigger C).length ≤ 30*C.length := by sorry

theorem trigger_cost (C : Circuit n) : (trigger C).length ≤ 15*(twin C).length := by sorry

theorem controls (C : Circuit n) : PulseSparsePlace.Controls (twin C) (trigger C) := by sorry

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The short signed clock can enter the longer pulse cell exactly.
Its sign and all fractional digits move up by c+4 places, with zero low bits. -/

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

def scale (v : BitVec (c+2)) : BitVec (ticks c+2) :=
  BitVec.ofInt _ (v.toInt * (2:ℤ)^(c+4))

theorem exact (c : ℕ) (t : ℝ) :
    scale (clockWord c t) = clockWord (ticks c) (clock c t) := by sorry

theorem shifted (v : BitVec (c+2)) :
    scale v = v.signExtend (ticks c+2) <<< (c+4) := by sorry

def high (i : Fin (c+2)) : Fin (ticks c+2) := ⟨c+4+i.val,by unfold ticks; omega⟩

theorem retained (v : BitVec (c+2)) (i : Fin (c+2)) :
    code (scale v) (high i) = code v i := by sorry

theorem low (v : BitVec (c+2)) (i : Fin (ticks c+2)) (hi : i.val < c+4) :
    code (scale v) i = false := by sorry

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two-qubit records of the individual conditional move, including both square roots of the controlled NOT. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

namespace Local
open PulseCompact (beside)
open PulseRoutePlace (transport transport_apply transport_ket extend_relabel)

open Computability EffectiveLibraryTime Toffoli SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry large fast_raw)
open TMAdjoint (packet rows code_rows)
open OriginalAlphabet
open SKInput (Slot)
variable {p : ℕ}

structure Tables where
  X : Ix → Numerators 2
  Y : Ix → Numerators 2
  Z : Ix → Numerators 2
  fx : Fast X
  fy : Fast Y
  fz : Fast Z
  ax : ∀ q, Accurate (perm cx) (X q) q.val
  ay : ∀ q, Accurate rootX (Y q) q.val
  az : ∀ q, Accurate rootXBack (Z q) q.val

theorem tables : Nonempty Tables := by sorry

def rowTape (T : Tables) (n i : ℕ) (p : Ix) : Tape :=
  let a := recordTwo i (n+i) (T.X p)
  let b := recordTwo (n+n) (n+i) (T.X p)
  a ++ (recordTwo (n+i) i (T.Y p) ++
    (b ++ (recordTwo (n+i) i (T.Z p) ++ (b ++ recordTwo (n+n) i (T.Y p))))) ++ a

theorem rowTape_fast (T : Tables) {α : Type} [EffectiveLibraryBits.Data α] {W I : α → ℕ} {P : α → Ix}
    (hw : Fast W) (hi : Fast I) (hp : Fast P) :
    Fast (fun z => rowTape T (W z) (I z) (P z)) := by sorry

theorem rowTape_correct (T : Tables) (i : Fin n) (p : Ix) :
    SmallEraseTM.Stream p.val (row i) (rowTape T n i.val p) := by sorry

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The source address for every output bit of a lifted physical signal. -/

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

def lift (v : Header c) : Header (ticks c) :=
  (v.1,v.2.1,v.2.2.1,v.2.2.2.1,scale v.2.2.2.2)

theorem header_clock (z : Bool) (y : HaarDynamics.PulseChoice) (c : ℕ) (t : ℝ) :
    lift (header z y (clockWord c t)) = header z y (clockWord (ticks c) (clock c t)) := by sorry

def address (c r i : ℕ) := if i < 4 then i else if i < c+8 then span c+r else i-(c+4)

def wire (c r : ℕ) (i : Fin (span (ticks c)+r)) : Fin (span c+r+1) :=
  ⟨address c r i.val,by have hi := i.isLt; unfold span ticks at hi; unfold address span; split_ifs <;> omega⟩

theorem same (i : Fin (span (ticks c)+r)) (j : Fin (span c+r))
    (h : (i.val < 4 ∧ i.val = j.val) ∨ (4 ≤ j.val ∧ i.val = c+4+j.val)) :
    wire c r i = left _ 1 j := by sorry

theorem zero (i : Fin (span (ticks c)+r)) (h : 4 ≤ i.val) (hi : i.val < c+8) :
    wire c r i = right _ _ 0 := by sorry

def pin (c : ℕ) (i : Fin (c+2)) : Fin (span c) :=
  right _ _ (right _ _ (right _ _ (right _ _ i)))

theorem pin_at (i : Fin (c+2)) : (pin c i).val = 4+i.val := by sorry

theorem time (v : Header c) (i : Fin (c+2)) :
    code v (pin c i) = code v.2.2.2.2 i := by sorry

def bits (v : Header c) : Bits (span c) := code v

theorem sample (v : Header c) (i : Fin (c+2)) :
    bits v (pin c i) = code v.2.2.2.2 i := by sorry

theorem clock_bit (v : Header c) (b : Bits r) (i : Fin (ticks c+2)) :
    join (join (bits v) b) (zeros 1) (wire c r (left _ _ (pin (ticks c) i))) =
      code (scale v.2.2.2.2) i := by sorry

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Records
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transform a single source record using only the arity, the active addresses, the current precision and the width header. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

namespace Local
open PulseCompact (beside)
open PulseRoutePlace (transport transport_apply transport_ket extend_relabel)

open Computability EffectiveLibraryTime Toffoli SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry large fast_raw)
open TMAdjoint (packet rows code_rows)
open OriginalAlphabet
open SKInput (Slot)
variable {p : ℕ}

def spareTape (n : ℕ) (e : Entry) := Rewire.gateTape Nat.add (n,e)

def script (T : Tables) (z : (ℕ × Ix) × Entry) : Tape :=
  let n := z.1.1
  let a := rowTape T n (TMParse.wire z.2.g 0) z.1.2
  let b := rowTape T n (TMParse.wire z.2.g 1) z.1.2
  let c := spareTape n z.2
  if large z.2 then (b ++ a) ++ c ++ (a ++ b) else a ++ c ++ a

theorem fast_script (T : Tables) : Fast (script T) := by sorry

theorem spare_correct (s : Slot n) (p : ℕ) :
    SmallEraseTM.Stream p (place (flat (n+n) 1) (beside n [s.g]))
      (spareTape n (TMAdjoint.packet s p)) := by sorry

theorem script_correct (T : Tables) (s : Slot n) (p : ℕ) :
    SmallEraseTM.Stream p (insert s.g) (script T ((n,⟨p⟩),TMAdjoint.packet s p)) := by sorry

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Send
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One generated bit address reads the same command bit, its signed clock,
or a single zero scratch bit, without altering any sample digit. -/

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

theorem bits_eq (x y z s : Bool) (t : BitVec (c+2)) :
    bits (x,y,z,s,t) =
      join (code x) (join (code y) (join (code z) (join (code s) (code t)))) := by sorry

theorem read_header (v : Header c) (b : Bits r) :
    (join (join (bits v) b) (zeros 1)) ∘ wire c r ∘ left (span (ticks c)) r = bits (lift v) := by sorry

theorem read_row (v : Header c) (b : Bits r) :
    (join (join (bits v) b) (zeros 1)) ∘ wire c r = join (bits (lift v)) b := by sorry

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Stream
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compile the entire controlled selection from the given printer, with an output-sensitive TM2 running time. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

namespace Local
open PulseCompact (beside)
open PulseRoutePlace (transport transport_apply transport_ket extend_relabel)

open Computability EffectiveLibraryTime Toffoli SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry large fast_raw)
open TMAdjoint (packet rows code_rows)
open OriginalAlphabet
open SKInput (Slot)
variable {p : ℕ}

theorem all_scripts (T : Tables) (L : List (Slot n)) (p : ℕ) :
    SmallEraseTM.Stream p (selected (L.map Slot.g))
      ((TMAdjoint.rows L p).2.vals.flatMap fun e => script T ((n,⟨p⟩),e)) := by sorry

variable {N : ℕ → ℕ} {C : ∀ q, Circuit (N q)}
open EffectiveLibraryInteger (tuple)

theorem uniform_selected (h : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q+1) (fun q => selected (C q)) := by sorry

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Group
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common scratch zero fills every low digit in every group. -/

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

abbrev carry (m g n : ℕ) := (m+g*n)+1

def pick (m n : ℕ) (j : Fin g) (i : Fin (n+1)) : Fin (carry m g n) :=
  Sum.elim (fun a => left _ _ (right m _ (rows g n ⟨j,a⟩))) (right _ _)
    ((finSumFinEquiv : Fin n ⊕ Fin 1 ≃ _).symm i)

theorem pick_eq (x : Bits m) (v : Bits (g*n)) (j : Fin g) :
    (join (join x v) (zeros 1)) ∘ pick m n j = join (read (rows g n) v j) (zeros 1) := by sorry

def route (m g c r : ℕ) (i : Fin (g*(span (ticks c)+r))) :
    Fin (carry m g (span c+r)) :=
  let b := (rows g (span (ticks c)+r)).symm i
  pick m (span c+r) b.1 (wire c r b.2)

theorem route_at (m c r : ℕ) (j : Fin g) (i : Fin (span (ticks c)+r)) :
    route m g c r (rows g (span (ticks c)+r) ⟨j,i⟩) = pick m (span c+r) j (wire c r i) := by sorry

def data (v : Header c) (b : Fin g → Bits r) :=
  (read (rows g (span c+r))).symm (fun j => join (bits v) (b j))

theorem data_at (v : Header c) (b : Fin g → Bits r) (j : Fin g) :
    read (rows g (span c+r)) (data v b) j = join (bits v) (b j) := by sorry

theorem group_eq (x : Bits m) (v : Header c) (b : Fin g → Bits r) :
    (join (join x (data v b)) (zeros 1)) ∘ route m g c r = data (lift v) b := by sorry

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Compiler
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read even the number of wires from the supplied circuit printer. No separate width computation is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

namespace Local
open PulseCompact (beside)
open PulseRoutePlace (transport transport_apply transport_ket extend_relabel)

open Computability EffectiveLibraryTime Toffoli SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry large fast_raw)
open TMAdjoint (packet rows code_rows)
open OriginalAlphabet
open SKInput (Slot)
variable {p : ℕ}

variable {N : ℕ → ℕ} {C : ∀ q, Circuit (N q)}

theorem on_spare (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q + N q) (fun q => beside (N q) (C q)) := by sorry

theorem on_data (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q + N q) (fun q => place (flat (N q) (N q)) (C q)) := by sorry

theorem add_flag (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+1) (fun q => place (flat (N q) 1) (C q)) := by sorry

theorem uniform_twin (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q) (fun q => twin (C q)) := by sorry

theorem uniform_trigger (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q+1) (fun q => trigger (C q)) := by sorry

theorem compiler (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q) (fun q => twin (C q)) ∧
    Uniform parameters (fun q => N q+N q+1) (fun q => trigger (C q)) ∧
    Uniform parameters (fun q => N q+N q+1) (fun q => dagger (trigger (C q))) ∧
    ∀ q, PulseSparsePlace.Controls (twin (C q)) (trigger (C q)) ∧
      (twin (C q)).length = 2*(C q).length ∧
      (trigger (C q)).length ≤ 30*(C q).length := by sorry

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Route TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary address computation for the clock-extension CNOTs. -/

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

def offset (m g n j i : ℕ) := if i < n then m+(i+n*j) else m+g*n

theorem pick_val (m n : ℕ) (j : Fin g) (i : Fin (n+1)) :
    (pick m n j i).val = offset m g n j.val i.val := by sorry

def position (m g c r i : ℕ) :=
  let n := span (ticks c)+r
  offset m g (span c+r) (i/n) (address c r (i%n))

theorem position_eq (m c r : ℕ) (i : Fin (g*(span (ticks c)+r))) :
    (route m g c r i).val = position m g c r i.val := by sorry

theorem span_long (hc : Fast T) : Fast (fun z => span (ticks (T z))) := by sorry

theorem fast_position (hm : Fast M) (hg : Fast G) (hc : Fast T) (hr : Fast R) (hi : Fast I) :
    Fast (fun z => position (M z) (G z) (T z) (R z) (I z)) := by sorry

theorem positive (hg : 1 ≤ g) (c r : ℕ) : 1 ≤ g*(span (ticks c)+r) := by sorry

def extend (m c r : ℕ) (hg : 1 ≤ g) := Port.program (positive hg c r) (route m g c r)

theorem uniform (hm : Fast M) (hg : Fast G) (hc : Fast T) (hr : Fast R)
    (hg₁ : ∀ z, 1 ≤ G z) :
    Generation.Uniform parameters
      (fun z => carry (M z) (G z) (span (T z)+R z)+G z*(span (ticks (T z))+R z))
      (fun z => extend (M z) (T z) (R z) (hg₁ z)) := by sorry

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The virtual change of basis labels the physical tensor words. Ordering and its inverse cancel at the level of literal gate lists. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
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

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

theorem inverse_order (e : Fin m ≃ Fin n) (h : m ≤ N) (C : Circuit N) :
    ordered e (physical_room e.symm h) (logical e h C) = C := by sorry

theorem inverse_logical (e : Fin m ≃ Fin n) (h : n ≤ N) (C : Circuit N) :
    logical e (physical_room e h) (ordered e h C) = C := by sorry

theorem transport_zero (e : Fin m ≃ Fin n) :
    transport e (ket (zeros m)) = ket (zeros n) := by sorry

theorem physical_restores {C : Circuit N} {hb : 2 ≤ b} {h : m ≤ N}
    {e : Fin m ≃ Fin (widthAt b j)}
    (hc : Solves hb (physical_room e.symm h) (logical e h C) δ) :
    ‖run (dagger C) (ket (zeros N)) - ket (zeros N)‖ ≤ δ := by sorry

theorem physical_solves {C : Circuit N} {hb : 2 ≤ b} {h : m ≤ N}
    {e : Fin m ≃ Fin (widthAt b j)}
    (hc : Solves hb (physical_room e.symm h) (logical e h C) δ) :
    let ht := h.trans (Nat.le_add_right N N)
    Solves hb (physical_room e.symm ht) (logical e ht (twin C)) (2*δ) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Launch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extend any existing header printer by a single shared zero wire and a CNOT layer. -/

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

abbrev size (m g c r : ℕ) := carry m g (span c+r)+g*(span (ticks c)+r)

def launch (c r : ℕ) (hg : 1 ≤ g) (V : Circuit (m+g*(span c+r))) : Circuit (size m g c r) :=
  place (flat (carry m g (span c+r)) (g*(span (ticks c)+r))) (place (flat _ 1) V) ++
    extend m c r hg

def start (g c r : ℕ) (v : Space (m+g*(span c+r))) : Space (size m g c r) :=
  clean _ (g*(span (ticks c)+r)) (clean _ 1 v)

def retainedData (v : Header c) (b : Fin g → Bits r) (x : Space m) :=
  clean _ 1 (slot (flat m (g*(span c+r))) (data v b) x)

def sent (v : Header c) (b : Fin g → Bits r) (x : Space m) :=
  slot (flat (carry m g (span c+r)) (g*(span (ticks c)+r))) (data (lift v) b) (retainedData v b x)

theorem send (hg : 1 ≤ g) (v : Header c) (b : Fin g → Bits r) (x : Space m) :
    run (extend m c r hg) (clean _ (g*(span (ticks c)+r)) (retainedData v b x)) = sent v b x := by sorry

theorem action (hg : 1 ≤ g) (V : Circuit (m+g*(span c+r))) (v : Header c) (b : Fin g → Bits r)
    (x : Space (m+g*(span c+r))) (y : Space m)
    (hv : run V x = slot (flat m (g*(span c+r))) (data v b) y) :
    run (launch c r hg V) (start g c r x) = sent v b y := by sorry

theorem length (hg : 1 ≤ g) (V : Circuit (m+g*(span c+r))) :
    (launch c r hg V).length = V.length + g*(span (ticks c)+r) := by sorry

theorem launch_uniform (hm : Fast M) (hg : Fast G) (hc : Fast T) (hr : Fast R)
    (hg₁ : ∀ z, 1 ≤ G z)
    {V : ∀ z, Circuit (M z+G z*(span (T z)+R z))} (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters (fun z => size (M z) (G z) (T z) (R z))
      (fun z => launch (T z) (R z) (hg₁ z) (V z)) := by sorry

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The matrix loader and the elementary controlled tensor script are the actual constituent lists of each cell. The higher-accuracy source call pays for restoring its spare. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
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

open Binary.Order (ordered logical physical_room ordered_length interpreted)
open PulseRoutePlace (transport defect_norm)
open PulseCompact (defect)
open Guard (Solves widthAt)
variable {m : ℕ}

open Binary.Order (cellOrder tensor inletCount at_request cell)
open Binary.Requests (loader shape index)
open Arithmetic (digits work stageLoad)
open Guard (Trace device)
open Local (trigger)
variable {K q g r d : ℕ}

theorem slack_two {A c L : ℝ} (hL : 1 ≤ L) :
    2 * Real.exp (-(A+1+c+2)*L) ≤ Real.exp (-(A+c+2)*L) := by sorry

theorem double {C : Circuit N} {hb : 2 ≤ b} {h : widthAt b j ≤ N} {ε : ℝ}
    (e : Fin m ≃ Fin (widthAt b j)) (hc : Solves hb h C δ) (he : 2*δ ≤ ε) :
    let T := ordered e h C
    let hw := (physical_room e h).trans (Nat.le_add_right N N)
    let Y := logical e hw (twin T)
    Solves hb (physical_room e.symm hw) Y ε ∧
    PulseSparsePlace.Controls (ordered e (physical_room e.symm hw) Y) (trigger T) := by sorry

def realized (Z : Arithmetic.Request → ℤ) (K g q d : ℕ) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (cost δ ε : ℝ) : Prop :=
  ∃ N, ∃ hw : Guard.packetBits b d ≤ N, ∃ C : Circuit N,
    let P := loader Z (index r b q d)
    let T := ordered (tensor b d) hw C
    let F := trigger T
    let U := Guard.device K b (inletCount r d) q P F
    let e := cellOrder K r b d
    P.length ≤ stageLoad r b (2*d) (ticks d) (Arithmetic.work d) ∧
    (C.length:ℝ) ≤ cost ∧ Solves hb hw C δ ∧
    PulseSparsePlace.Controls (twin T) F ∧ F.length ≤ 30*C.length ∧
    U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length + 2*P.length + q*F.length ∧
    Trace F U q ∧ Trace (dagger F) (dagger U) q ∧
    ∃ h, Trace F (logical e h U) q ∧
      CellWorks hrb hb (physical_room e.symm h) (logical e h U) g q ε

theorem cells {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q : ℕ) (L : ℝ) (hrb : 2*r ≤ b) (hb : 2 ≤ b),
      0 < K → 0 < r → 0 < q → 1 ≤ L → 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := digits A c L
      realized Z K g q d hrb hb (directCharge F B s E b σ (A+1) c L)
        (Real.exp (-(A+1+c+2)*L)) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Edge.Echo

end
end
