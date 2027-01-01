import Reference.PulseCircuits.QueryReceipt
import Reference.PulseCircuits.Run
import Reference.AlphabetCircuits.Port
import Reference.Interactions.ShareNarrow
import Reference.PulseCircuits.RestrictFlip
import Reference.AlphabetCircuits.ScheduleTM
import Reference.AlphabetCircuits.ActiveKeysPaidLeft
import Reference.PulseCircuits.VacuaPrintDesignPrice
import Reference.PulseGeneration.PathLabel
import Reference.PulseCircuits.VacuaSockets
import Reference.PulseCircuits.PhysicalGuard
import Reference.PulseCircuits.VacuaPrintRequest
import Reference.PulseCircuits.VacuaPrintBudget
import Reference.AlphabetCircuits.ActiveKeysPulse

-- Pulse Slot Wire Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The very gate list emitted by driver_uniform inherits its resource transcript and coherent error from its two indexed rows. No change of gate order intervenes. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {U : Bool → ℕ → ℕ}
variable {V : ∀ i z, ℕ → Circuit (dataWidth (J z) (P z) (W z)+U i z)}
variable {levels : ℕ → ℕ}

theorem driver_valid (hb : ∀ z, I z ≤ timePrecision (levels z) A C) (hk : ∀ z, 0 < J z)
    (hj : ∀ z, T z ≤ 2^P z*2^W z) (z : ℕ)
    (hd : D ≤ 2^P z*2^W z) (hc : Restrict.Fits (P z) (W z) (J z) (T z) D)
    (ht : allSizes A C ≤ levels z) (hl : I z < timePrecision (levels z) A C)
    (hn : dataWidth (J z) (P z) (W z) ≤ bound (J z) (levels z) A C)
    (hv : ∀ i, valid (u:=U i z) (b:=timePrecision (levels z) A C) Z
      (Visit.controls (J z) (levels z) D-1)
      (count (J z) (levels z) D A C i) (bound (J z) (levels z) A C)
      (hj z) hd hc i (Real.exp (-(A+1+1)*levels z)) (fun j => V i z j.val)) :
    inOrder Z (driver (U:=U) (I:=I) (J:=J) (T:=T) (P:=P) (W:=W)
      (H:=fun z => timePrecision (levels z) A C) hb hk hj V z) (I z) (J z) D (T z) (levels z) A C := by sorry

theorem driver_price (hb : ∀ z, I z ≤ H z) (hk : ∀ z, 0 < J z)
    (hj : ∀ z, T z ≤ 2^P z*2^W z) (z : ℕ) :
    (driver (U:=U) hb hk hj V z).length =
      (combined (S:=U) hb (fun z => positive (hk z) (P z) (W z)) V z).length := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Ticks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact two's-complement dyadic times. The sign digit in a retained word has weight -1 and occupies all high bits of the physical register. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open ElementaryFixed (W val)
open OriginalAlphabet.Retained (weight weight_bound)
open SmallUniform (bitNot uniform_not uniform_range indexed)
variable {BB II : ℕ → ℕ} {Sgn : ℕ → Bool}

def tickStart (p b i : ℕ) := p - (b - i)
def tickNeg (rev : Bool) (b i : ℕ) := rev ^^ decide (b < i)
def tickValue (rev : Bool) (p b i : ℕ) : ℤ :=
  if tickNeg rev b i then -(2:ℤ)^tickStart p b i else (2:ℤ)^tickStart p b i
def tickWord (rev : Bool) (p b i : ℕ) : Bits (2*p+4) :=
  code (BitVec.ofInt (2*p+4) (tickValue rev p b i))
def timeWord (p b i : ℕ) := tickWord false p b i

theorem tickValue_div (rev : Bool) (h : b ≤ p) (i : Fin (b+2)) :
    (tickValue rev p b i.val:ℝ)/2^p =
      if rev then -weight b i else weight b i := by sorry

theorem duration_tick (rev : Bool) (h : b ≤ p) (i : Fin (b+2)) :
    Signed.duration p (tickWord rev p b i.val) =
      if rev then -weight b i else weight b i := by sorry

theorem duration_weight (h : b ≤ p) (i : Fin (b+2)) :
    Signed.duration p (timeWord p b i.val) = weight b i := by sorry

theorem duration_reverse (h : b ≤ p) (i : Fin (b+2)) :
    Signed.duration p (tickWord true p b i.val) = -weight b i := by sorry

theorem duration_allowed (rev : Bool) (h : b ≤ p) (i : Fin (b+2)) :
    |Signed.duration p (tickWord rev p b i.val)| ≤ 1 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Reader
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Native binary requests for both signs of a pulse. The request only carries the public problem key and the alphabet size. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open PulseGrid
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open WithBank (aim aim_le)
open Visit.Printer (upper upper_fast)
open QueryPulseThreshold (callBits)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open SmallUniform (indexed)
open GridPrinter.Request (key parse_key)

def height (z : ℕ) := All.L z.unpair.1
def ambient (z : ℕ) := All.d z.unpair.1
def sites (z : ℕ) := max 1 (upper z.unpair.1)
def cutoff (z : ℕ) := min (ambient z) z.unpair.2
def low (z : ℕ) := Moments.groupBits (sites z) (field z.unpair.1)
def high (z : ℕ) := field z.unpair.1 - low z

def budget (A : ℝ) (r : ℕ) := aim (requested (A+4) r) (growth 1)
def precision (A : ℝ) (r z : ℕ) := callBits (height z) (A+4+6) 1 r
def supplyBits (A : ℝ) (r z : ℕ) := timePrecision (height z) (budget A r) 1

theorem height_fast : Fast height := by sorry

theorem ambient_fast : Fast ambient := by sorry

theorem fastMax (hi : Fast I) (hj : Fast J) : Fast (fun z => max (I z) (J z)) := by sorry

theorem fastMin (hi : Fast I) (hj : Fast J) : Fast (fun z => min (I z) (J z)) := by sorry

theorem sites_fast : Fast sites := by sorry

theorem cutoff_fast : Fast cutoff := by sorry

theorem low_fast : Fast low := by sorry

theorem high_fast : Fast high := by sorry

theorem precision_fast (A : ℝ) (r : ℕ) : Fast (precision A r) := by sorry

theorem supplyBits_fast (A : ℝ) (r : ℕ) : Fast (supplyBits A r) := by sorry

theorem sites_pos (z : ℕ) : 0 < sites z := by sorry

theorem ambient_fits (z : ℕ) : ambient z ≤ 2^high z*2^low z := by sorry

theorem cutoff_fits (z : ℕ) : cutoff z ≤ 2^high z*2^low z := by sorry

theorem precision_lt (hA : 0 ≤ A) (r z : ℕ) : precision A r z < supplyBits A r z := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Duration
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bitwise access to the dyadic register. Exactly one contiguous interval of output bits is set for each request. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open ElementaryFixed (W val)
open OriginalAlphabet.Retained (weight weight_bound)
open SmallUniform (bitNot uniform_not uniform_range indexed)
variable {BB II : ℕ → ℕ} {Sgn : ℕ → Bool}

def tickCount (rev : Bool) (p b i : ℕ) :=
  if tickNeg rev b i then 2*p+4-tickStart p b i else 1
def tickAt (p b i n : ℕ) : Fin (2*p+4) :=
  ⟨min (2*p+3) (tickStart p b i+n),by omega⟩

theorem tickCount_limit (rev : Bool) (p b i : ℕ) :
    1 ≤ tickCount rev p b i ∧ tickStart p b i + tickCount rev p b i ≤ 2*p+4 := by sorry

theorem tickAt_eq {rev : Bool} {i : ℕ} (hn : n < tickCount rev p b i) :
    (tickAt p b i n).val = tickStart p b i+n := by sorry

theorem ofInt_twoPow (w k : ℕ) : BitVec.ofInt w ((2:ℤ)^k) = BitVec.twoPow w k := by sorry

theorem tickWord_access (rev : Bool) (p b i : ℕ) (k : Fin (2*p+4)) :
    tickWord rev p b i k = true ↔
      tickStart p b i ≤ k.val ∧ k.val < tickStart p b i + tickCount rev p b i := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Interface
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Instantiate the driver with the actual binary grid address, table size, cutoff and signed query precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open PulseGrid
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open WithBank (aim aim_le)
open Visit.Printer (upper upper_fast)
open QueryPulseThreshold (callBits)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open SmallUniform (indexed)
open GridPrinter.Request (key parse_key)

variable {U : Bool → ℕ → ℕ}
def output (hA : 0 ≤ A) (r : ℕ)
    (V : ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (low z)+U i z)) (z : ℕ) :
    Circuit (sizeAt (precision A r z) (sites z) (high z) (low z) (fun i => U i z)) :=
  driver (I:=precision A r) (H:=supplyBits A r) (J:=sites) (T:=cutoff) (P:=high) (W:=low)
    (U:=U) (fun z => (precision_lt hA r z).le) sites_pos cutoff_fits V z

theorem output_uniform (hA : 0 ≤ A) (r : ℕ)
    (V : ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (low z)+U i z))
    (hu : ∀ i, Fast (U i))
    (hv : ∀ i, Generation.Uniform parameters _ (indexed (V i))) :
    Generation.Uniform parameters _ (output (U:=U) hA r V) ∧
    Generation.Uniform parameters _ (fun z => dagger (output (U:=U) hA r V z)) := by sorry

theorem unpack_key (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D) :
    let z := Nat.pair (key (0,0,K,D,L-1)) j
    height z = L ∧ ambient z = D ∧ sites z = K ∧ cutoff z = j := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Contiguous bitNot gates write the exact dyadic time and erase it without scratch, on every computational basis vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open ElementaryFixed (W val)
open OriginalAlphabet.Retained (weight weight_bound)
open SmallUniform (bitNot uniform_not uniform_range indexed)
variable {BB II : ℕ → ℕ} {Sgn : ℕ → Bool}

def tickStep (p b i n : ℕ) : Circuit (2*p+4) := [bitNot (tickAt p b i n)]
def tickLoad (rev : Bool) (p b i : ℕ) : Circuit (2*p+4) :=
  (List.range (tickCount rev p b i)).flatMap (tickStep p b i)
def timeLoad (p b i : ℕ) := tickLoad false p b i

theorem tickLoad_map (rev : Bool) (p b i : ℕ) :
    tickLoad rev p b i =
      ((List.range (tickCount rev p b i)).map (tickAt p b i)).map bitNot := by sorry

theorem tick_length (rev : Bool) (p b i : ℕ) :
    (tickLoad rev p b i).length = tickCount rev p b i := by sorry

theorem load_length (p b i : ℕ) : (timeLoad p b i).length ≤ 2*p+4 := by sorry

theorem tick_nodup (rev : Bool) (p b i : ℕ) :
    ((List.range (tickCount rev p b i)).map (tickAt p b i)).Nodup := by sorry

theorem tick_mem (rev : Bool) (p b i : ℕ) (k : Fin (2*p+4)) :
    k ∈ (List.range (tickCount rev p b i)).map (tickAt p b i) ↔ tickWord rev p b i k = true := by sorry

theorem tick_xor (rev : Bool) (p b i : ℕ) (x : Bits (2*p+4)) :
    run (tickLoad rev p b i) (ket x) = ket (fun k => x k ^^ tickWord rev p b i k) := by sorry

theorem tick_run (rev : Bool) (p b i : ℕ) :
    run (tickLoad rev p b i) (ket (zeros _)) = ket (tickWord rev p b i) := by sorry

theorem load_run (p b i : ℕ) :
    run (timeLoad p b i) (ket (zeros _)) = ket (timeWord p b i) := by sorry

theorem tick_erase (rev : Bool) (p b i : ℕ) :
    run (dagger (tickLoad rev p b i)) (ket (tickWord rev p b i)) = ket (zeros _) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Tick TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary computation of precision, source address, sign, emission count and addresses, with no supplied clock data. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open ElementaryFixed (W val)
open OriginalAlphabet.Retained (weight weight_bound)
open SmallUniform (bitNot uniform_not uniform_range indexed)
variable {BB II : ℕ → ℕ} {Sgn : ℕ → Bool}

theorem tickStart_fast (hp : Fast P) (hb : Fast BB) (hi : Fast II) :
    Fast (fun z => tickStart (P z) (BB z) (II z)) := by sorry

theorem tickNeg_fast (hr : Fast Sgn) (hb : Fast BB) (hi : Fast II) :
    Fast (fun z => tickNeg (Sgn z) (BB z) (II z)) := by sorry

theorem tickWidth_fast (hp : Fast P) : Fast (fun z => 2*P z+4) := by sorry

theorem tickCount_fast (hr : Fast Sgn) (hp : Fast P) (hb : Fast BB) (hi : Fast II) :
    Fast (fun z => tickCount (Sgn z) (P z) (BB z) (II z)) := by sorry

theorem tickAt_fast (hp : Fast P) (hb : Fast BB) (hi : Fast II) (hj : Fast J) :
    Fast (fun z => (tickAt (P z) (BB z) (II z) (J z)).val) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Access
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One generating machine on binary requests, ranging over exactly the gates printed, also for the negative time. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open ElementaryFixed (W val)
open OriginalAlphabet.Retained (weight weight_bound)
open SmallUniform (bitNot uniform_not uniform_range indexed)
variable {BB II : ℕ → ℕ} {Sgn : ℕ → Bool}

theorem tick_uniform (hr : Fast Sgn) (hp : Fast P) (hb : Fast BB) (hi : Fast II) :
    Generation.Uniform parameters _ (fun z => tickLoad (Sgn z) (P z) (BB z) (II z)) := by sorry

theorem load_uniform (hp : Fast P) (hb : Fast BB) (hi : Fast II) :
    Generation.Uniform parameters _ (fun z => timeLoad (P z) (BB z) (II z)) := by sorry

theorem erase_uniform (hp : Fast P) (hb : Fast BB) (hi : Fast II) :
    Generation.Uniform parameters _ (fun z => dagger (timeLoad (P z) (BB z) (II z))) := by sorry

theorem indexed_load (hp : Fast P) (hb : Fast BB) :
    Generation.Uniform parameters _ (indexed (fun z => timeLoad (P z) (BB z))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Angles
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Access to any output digit from binary inputs. The two uses of the sign bit and the physical angle employ the same convention. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open ElementaryFixed (W val)
open OriginalAlphabet.Retained (weight weight_bound)
open SmallUniform (bitNot uniform_not uniform_range indexed)
variable {BB II : ℕ → ℕ} {Sgn : ℕ → Bool}

def tickRead (rev : Bool) (p b i k : ℕ) :=
  decide (tickStart p b i ≤ k) && decide (k < tickStart p b i + tickCount rev p b i)

theorem tickRead_eq (rev : Bool) (p b i : ℕ) (k : Fin (2*p+4)) :
    tickRead rev p b i k.val = tickWord rev p b i k := by sorry

theorem tickRead_fast (hr : Fast Sgn) (hp : Fast P) (hb : Fast BB) (hi : Fast II) (hj : Fast J) :
    Fast (fun z => tickRead (Sgn z) (P z) (BB z) (II z) (J z)) := by sorry

theorem angle_tick (rev : Bool) (h : b ≤ p) (i : Fin (b+2)) :
    Control.angle (Signed.weights p) (tickWord rev p b i.val ∘ Signed.addresses p)
      (List.finRange (p+1+2)) = if rev then -weight b i else weight b i := by sorry

theorem duration_lift (h : b ≤ q) (hp : q ≤ p) (i : Fin (b+1+2)) :
    Signed.duration p (timeWord p q (liftDigit h i).val) = Signed.weights b i := by sorry

theorem tick_reversed (h : b ≤ p) (i : Fin (b+2)) (dual : Bool)
    (x : Restrict.Raw m w K j D) :
    Restrict.act dual (Signed.duration p (tickWord true p b i.val))
      (Restrict.act dual (Signed.duration p (timeWord p b i.val)) x) = x := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Timer Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit two-way cost of table formation. Each signed schedule is written once and used repeatedly. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control Retained
open GridPrinter.Request (Input parameters)
open ShuffleLift (slot slot_run slot_ket)
open NandCompiler (ket zeros join clean_ket)
open PulseAddress.Bank
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open scoped Classical
variable {A C a : ℝ} {dual : Bool} {n p m : ℕ}
variable {Q : Tape.Loader A C a dual}

open PaddedPhysical (countPower)
open HaarFinalParam (power)

theorem read_cost (x : Input) (hv : Tape.Runs A C a dual x (Q x)) :
    (timeRead A C a dual Q x).length + (dagger (timeRead A C a dual Q x)).length ≤
      Select.budget A C a dual false x := by sorry

theorem timer_cost {k l d j K L : ℕ}
    (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L))
    (hL : 240 ≤ L) (hR : RationalPair.library.constant ≤ L) (ht : 80*(a+1)+1 ≤ L)
    (hv : Tape.Runs A C a dual (k,l,L,d,j) (Q (k,l,L,d,j))) :
    let V := clockCircuit A C a dual Q (k,l,L,d,j)
    V.length + (dagger V).length ≤ K * ((2:Polynomial ℕ)*Commands.polynomial A C a dual).eval L := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Embedding a printed clock circuit in the actual retained command tape.
The three empty suffixes use the same bracketing as the loader. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation Control
open NandCompiler (join ket zeros)
open GridFlagAux (pack_turn place_ket turn)
open SmallEraseTM (parameters uniform_flat)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet OriginalAlphabet.Retained
open OriginalAlphabet.GridPrinter.Request (Input)
open OriginalAlphabet.Fan.Request (input input_fast)
open OriginalAlphabet.ActiveKeys (clockReady spectator)
open PulseCompact (beside)
variable {A C : ℝ} {n : ℕ}
attribute [local irreducible] Nat.unpair

theorem clock_right (s : ℕ) {V : Circuit n} {t : Bits n}
    (hv : run V (ket (zeros n)) = ket t) :
    run (place (flat n s) V) (ket (zeros (n+s))) = ket (join t (zeros s)) := by sorry

theorem clock_left (s : ℕ) {V : Circuit n} {t : Bits n}
    (hv : run V (ket (zeros n)) = ket t) :
    run (beside s V) (ket (zeros (s+n))) = ket (join (zeros s) t) := by sorry

def clockTape (A C a : ℝ) (dual : Bool) (x : Input) (V : Circuit (Timed.clock A C x)) :
    Circuit (Commands.size A C a dual x) :=
  let n := Tape.work A C a dual x
  place (flat _ (Commands.extra A C a dual x))
    (place (flat _ n) (place (flat _ (Opening.width a x + n)) V))

theorem clockTape_length (A C a : ℝ) (dual : Bool) (x : Input) (V : Circuit (Timed.clock A C x)) :
    (clockTape A C a dual x V).length = V.length := by sorry

theorem clockTape_action (a : ℝ) (dual : Bool) (x : Input)
    {V : Circuit (Timed.clock A C x)} {t : Bits (Timed.clock A C x)}
    (hv : run V (ket (zeros _)) = ket t) :
    run (clockTape A C a dual x V) (ket (zeros _)) = ket (clockReady A C a dual x t) := by sorry

theorem clockTape_uniform (a : ℝ) (dual : Bool) {X : ℕ → Input} (hX : Fast X)
    {V : ∀ i, Circuit (Timed.clock A C (X i))} (hv : Uniform parameters _ V) :
    Uniform parameters _ (fun i => clockTape A C a dual (X i) (V i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route Loader
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical flag tester and local loading workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open BitCircuit (width)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge.Binary.Order (inletCount)
open OriginalAlphabet.RowMove.Matrix (rowSize store)
variable {d u : ℕ}

open OriginalAlphabet.RowMove (Shape shape)
open OriginalAlphabet.Empty (front)

namespace RowRoom
variable (h : RowRoom K d u r b c R)
include h

theorem empty_bound :
    OriginalAlphabet.Empty.size d u r b (2*c) (ticks c) ≤ 18*(b^2*R) := by sorry

theorem shape_bound :
    (shape K d u r b (2*c) (ticks c)).wires ≤ 50*(b^2*R) := by sorry

theorem loader_bound :
    OriginalAlphabet.RowMove.Loader.size K d u r b (2*c) (ticks c) ≤ 50*(b^2*R) := by sorry

end RowRoom

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route Store
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound the actual multiplier buffer selected by the binary shape parser.
The repetition count affects the digits, without replicating this buffer. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open BitCircuit (width)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge.Binary.Order (inletCount)
open OriginalAlphabet.RowMove.Matrix (rowSize store)
variable {d u : ℕ}

open DigitalPulse.Edge.Binary (Shape result)
open DigitalPulse.Edge.Binary.Requests (parse index)
open DigitalPulse.Arithmetic (work)

namespace RowRoom
variable (h : RowRoom K d u r b c R)
include h

theorem store_width (hq : 0 < q) :
    store r b q c =
      inletCount r c + 2*(b*b)*(work c + ticks c + 3) +
      (Nat.clog 2 (b^2+1)+b^2*Nat.clog 2 b) +
      9 + (work c + 3) + 7*(work c + ticks c + 3) + 1 := by sorry

theorem store_bound (hq : 0 < q) : store r b q c ≤ 150*(b^2*R) := by sorry

theorem row_bound (hq : 0 < q) (N : ℕ) :
    rowSize K d u r b q c N ≤ N + 200*(b^2*R) := by sorry

end RowRoom

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound the registers of the two-direction matrix device and the physical
sorting banks, with the same parameters on every allocated row. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open BitCircuit (width)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge.Binary.Order (inletCount)
open OriginalAlphabet.RowMove.Matrix (rowSize store)
variable {d u : ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (width_mono)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (wires)
open DigitalPulse.Edge.Dispatch (spanAt)
open OriginalAlphabet.ActiveKeys (space)

def deviceFee {X : Type} [CommSemiring X] (R : X) := 2000000000000*R^3

theorem device_cost (hb : 2 ≤ b) (hc : 0 < c) (hd : b ≤ 2^c) (hr : c ≤ R) :
    DigitalPulse.Edge.Series.Tests.Factors.Deploy.wires hb c + DigitalPulse.Edge.Series.Tests.Factors.Deploy.wires hb c ≤ b^2*deviceFee R := by sorry

theorem local_room (hg : 0 < g) (hb : 2*2^w ≤ b)
    (h : widthN (K+g*b^2) ≤ R) (hw : w+1 ≤ R) (hc : 0 < c) (ht : ticks c ≤ R) :
    RowRoom K (2^widthN (K+g)) (2^(w+1)) (2^w) b c R := by sorry

def spaceFee {X : Type} [CommSemiring X] (R : X) :=
  routerFee R + (deviceFee R + 200*R)

theorem spaceFee_eval (P : Polynomial ℕ) (L : ℕ) :
    (spaceFee P).eval L = spaceFee (P.eval L) := by sorry

theorem space_bound (hK : 0 < K) (hg : 0 < g) (hb : 2*2^w ≤ b) (hq : 0 < q)
    (h : widthN (K+g*b^2) ≤ R) (hp : p+2 ≤ R) (hw : w+1 ≤ R)
    (hc : 0 < c) (ht : ticks c ≤ R) (hN : N ≤ b^2*deviceFee R) :
    space K g p w b q c N ≤ (K+g*b^2)*spaceFee R := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Parity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The outer conjugation acts physically on the original masked word before any seed is prepared. Every unused wire, including the clock, is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

def rawWidth (z : ℕ) := dataSize (Fan.Request.limit z) (Fan.Request.limit z) (digits (groupBits z) (localBits z))

theorem wordRoom (z : ℕ) :
    rawWidth z ≤ Masked.total (Fan.Request.limit z) (groupBits z) (localBits z) := by sorry

def onWords (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (F : Circuit (rawWidth z)) : Circuit (widthPlus A C a dual M z w) :=
  extendCircuit (extra A C a dual M z w)
    (extendCircuit (blank_room A C a dual M z)
      (place (flat (Masked.total (Fan.Request.limit z) (groupBits z) (localBits z)) (spectator A C a dual M z))
        (extendCircuit (wordRoom z) F)))

theorem onWords_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (F : Circuit (rawWidth z)) : (onWords A C a dual M z w F).length = F.length := by sorry

theorem masked_action {K p r : ℕ} (hj : j ≤ 2^p*2^r) (L : Frame p r K k) (R : Frame p r K l)
    (v : States k l (2^p) (2^r)) :
    let D := Masked.loaded K p r
    let h : dataSize K K (digits p r) ≤ Masked.total K p r := Nat.le_add_right _ ((K+K)*1)
    run (extendCircuit h (PulseSlot.Variable.Physical.phase p r K j)) (D (registerPair L R v)) =
      D (registerPair L R (parity k l (2^p*2^r) (inside hj) v)) := by sorry

theorem onWords_action (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (v : States k l (2^groupBits z) (2^localBits z)) :
    let B := fresh A C a dual M z w t L R
    run (onWords A C a dual M z w (PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j)) (B v) =
      B (parity k l (dimension z) (inside hj) v) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Body
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Endpoint preparation, the retained clock, and the signed real-time block share a single error estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

theorem relax_three {s : ℝ} {L : ℕ} (hL : 240 ≤ L) :
    Real.exp (-s*L) + Real.exp (-s*L) + Real.exp (-s*L) ≤ Real.exp (-(s-1)*L) := by sorry

theorem pulseBody_bound (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a dual M z w))
    (hv : Cap A C a dual M z w V t he L R dist u) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let Y := VacuumGrid.target k l (2^groupBits z) (2^localBits z) dual y
    let B := fresh A C a dual M z w t L R
    ‖run (pulseBody A C a dual M Q z w V h.val o.val) (B x) - B (Y x)‖ ≤
      Real.exp (-(Request.target A a-1)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Route Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary request bounds for every physical address. The alphabet and
capacity can both grow exponentially in the request level. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

theorem magnitude (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    Request.limit z ≤ 2^depth A a z ∧ OriginalAlphabet.ClockLift.Request.capacity z ≤ 2^depth A a z := by sorry

def addressDepth (A a : ℝ) (z : ℕ) :=
  depth A a z + Request.level z * countPower + designCoefficient a * Request.level z

theorem slots_le (hL : 240 ≤ Request.level z)
    (ha : (power countPower:ℝ) ≤ a)
    (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hk : Request.limit z ≤ 2^depth A a z) :
    Request.slots z ≤ 2^addressDepth A a z := by sorry

def registerRule (A a : ℝ) : Polynomial ℕ :=
  4 * (Polynomial.C (slope (OriginalAlphabet.Tape.inner A) a) * X +
    X * Polynomial.C countPower + Polynomial.C (designCoefficient a) * X + 1)

theorem register_eval (A a : ℝ) (z : ℕ) :
    (registerRule A a).eval (Request.level z) = 4 * (addressDepth A a z + 1) := by sorry

theorem addresses_le (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    let R₀ := 4*(addressDepth A a z + 1)
    widthN (Request.limit z + Request.slots z*(OriginalAlphabet.ClockLift.Request.capacity z)^2) ≤ R₀ ∧
    groupBits z+2 ≤ R₀ ∧ localBits z+1 ≤ R₀ ∧ ticks (depth A a z) ≤ R₀ ∧
    workspace A a z ≤ (OriginalAlphabet.ClockLift.Request.capacity z)^2*deviceFee R₀ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Parity Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The parity column is printed using the binary cutoff and the actual letter layout. Its switch depends on the outer instruction number. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

def fieldAt (z j : ℕ) : Threshold.Parity.Input :=
  (Fan.Request.limit z,Fan.Request.limit z,digits (groupBits z) (localBits z),
    PulseSlot.Variable.Physical.limit (groupBits z) (localBits z) j)

theorem size_binary : Fast dimension := by sorry

theorem fields_binary (hz : Fast Z) (hj : Fast J) :
    Fast (fun i => Threshold.Parity.key (fieldAt (Z i) (J i))) := by sorry

theorem raw_fast : Fast rawWidth := by sorry

theorem field_uniform (hz : Fast Z) (hj : Fast J) :
    Uniform parameters (fun i => rawWidth (Z i))
      (fun i => PulseSlot.Variable.Physical.phase (groupBits (Z i)) (localBits (Z i))
        (Fan.Request.limit (Z i)) (J i)) := by sorry

theorem onWords_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) (hz : Fast Z)
    {F : ∀ i, Circuit (rawWidth (Z i))} (hf : Uniform parameters _ F) :
    Uniform parameters (fun i => widthPlus A C a dual M (Z i) (W (Z i)))
      (fun i => onWords A C a dual M (Z i) (W (Z i)) (F i)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Route Volume
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Summation over all allocated rows, including inactive sparse keys.
The address, sorter and local price depend only on the fixed exponents
and the request level. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

open OriginalAlphabet.Fan.Request (slot_eq allocation slots_pos)
open OriginalAlphabet.ActiveKeys (space)

def volumeTerm (p t : ℕ) : Polynomial ℕ :=
  1 + (2 + X^p) * (2 * X^t)^2

theorem volumeTerm_eval (p t L : ℕ) :
    (volumeTerm p t).eval L = 1 + (2 + L^p) * (2 * L^t)^2 := by sorry

abbrev volumeRule := volumeTerm countPower (degree countPower)

theorem volume_eval (L : ℕ) :
    volumeRule.eval L = 1 + (2 + L^countPower) * (2 * L^(degree countPower))^2 := by sorry

theorem squares (s g y : ℕ) : g*(2*s*y)^2 = g*s^2*(2*y)^2 := by sorry

theorem volume_ineq {s g r L : ℕ} (h : g*r^2 ≤ (2+s)*K) (hs : s ≤ L^countPower) :
    K + g * (2*r*L^(degree countPower))^2 ≤ K * volumeRule.eval L := by sorry

theorem volume_bound (hL : 240 ≤ Request.level z) :
    Request.limit z + Request.slots z * (OriginalAlphabet.ClockLift.Request.capacity z)^2 ≤
      Request.limit z * volumeRule.eval (Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary clock supplier for the full request family. The cost, forward read, control action and inverse all come from one loader. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open Fan.Request (depth)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector)
open Print (memory)
open Interlock.Packet (ClockInput)
open DigitalPulse.Edge.Dispatch.Coordinate (planeWidth)
open Fan (bytes)
open Port (span)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
variable {A C u : ℝ} {dual : Bool} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)}
variable {z k l : ℕ}

attribute [local irreducible] Nat.unpair

def Provides (Q : Tape.Loader A C u dual) (z : ℕ) :=
  ∃ θ : Interlock.Packet.Times A C u dual (Fan.Request.input z),
    ActiveKeys.Supplied Q z θ ∧
    Commands.Records A C u dual (Fan.Request.input z) θ ∧
    OriginalAlphabet.Select.Controls A C u dual (Fan.Request.input z) θ

theorem provides {Q : Tape.Loader A C u dual}
    (h : Tape.Runs A C u dual (Fan.Request.input z) (Q (Fan.Request.input z))) :
    Provides Q z := by sorry

theorem supplier (A C u : ℝ) (dual : Bool) :
    ∃ Q : Tape.Loader A C u dual, Uniform GridPrinter.Request.parameters _ Q ∧
      ∀ z, 240 ≤ (Fan.Request.input z).2.2.1 → 1 ≤ Fan.Request.dim z →
        Provides Q z ∧
        Tape.Runs A C u dual (Fan.Request.input z) (Q (Fan.Request.input z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit debit for the correlated key, the full Gaussian plane and both gate directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open Fan.Request (depth)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector)
open Print (memory)
open Interlock.Packet (ClockInput)
open DigitalPulse.Edge.Dispatch.Coordinate (planeWidth)
open Fan (bytes)
open Port (span)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
variable {A C u : ℝ} {dual : Bool} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)}
variable {z k l : ℕ}

open HaarFinalParam (bits cut)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open ActiveKeys (dimension clockReady)

attribute [local irreducible] Nat.unpair
variable {P : Polynomial ℕ}

theorem gate_count (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (z : ℕ) :
    (entrance A C u dual hu T Z z).length =
      (Print.sampler A C u dual hu z).length + (Print.gaussian A u T Z z).length := by sorry

def price (A u : ℝ) (P : Polynomial ℕ) :=
  Print.samplerRule u + Print.overhead A u P

theorem add_budget {e f g h i j : ℕ} (hu : e+f+f ≤ i) (hv : g+h+h ≤ j) :
    e+g+(f+h)+(f+h) ≤ i+j := by sorry

attribute [local irreducible] Print.samplerRule Print.overhead Print.seedRule Fan.Request.limit Fan.Request.level

theorem two_costs {p n d m j : ℕ} {P Q : Polynomial ℕ}
    (U : Circuit p) (V : Circuit n) (W : Circuit d)
    (h : W.length = U.length + V.length)
    (x y : ℕ)
    (hu : x + U.length + (dagger U).length ≤ m * P.eval j)
    (hv : y + V.length + (dagger V).length ≤ m * Q.eval j) :
    x+y+W.length+(dagger W).length ≤ m * (P + Q).eval j := by sorry

theorem paid (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (ha : (HaarFinalParam.power countPower:ℝ) ≤ u)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (u*Fan.Request.level z))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let V := entrance A C u dual hu T Z z
    Masked.total (Fan.Request.limit z) (groupBits z) (localBits z) + memory u z +
        Print.width A u T z + V.length + (dagger V).length ≤
      Fan.Request.limit z * (price A u P).eval (Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Original Alphabet Active Keys Switched
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each occurrence of the serial outer formula chooses an exact threshold conjugation, with both conjugating lists generated from the same index. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

def switch (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w j : ℕ) (s : Bool) :
    Circuit (widthPlus A C a dual M z w) :=
  if s then onWords A C a dual M z w
    (PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j) else []

def flipped (dual : Bool) (z o : ℕ) :=
  if dual then PulseAddress.Outer.switch (Fan.Request.level z) o else false

def switched (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z w j : ℕ)
    (V : Circuit (widthPlus A C a dual M z w)) (h o : ℕ) :=
  Interlock.close (switch A C a dual M z w j (flipped dual z o))
    (pulseBody A C a dual M Q z w V h o)

theorem switch_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W)
    (hj : Fast J) (hz : Fast Z) (ho : Fast O) :
    Uniform parameters (fun i => widthPlus A C a dual M (Z i) (W (Z i)))
      (fun i => switch A C a dual M (Z i) (W (Z i)) (J (Z i)) (flipped dual (Z i) (O i))) := by sorry

theorem switched_uniform (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hv : Uniform parameters _ V)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => widthPlus A C a dual M (Z i) (W (Z i)))
      (fun i => switched A C a dual M Q (Z i) (W (Z i)) (J (Z i)) (V (Z i)) (H i) (O i)) := by sorry

theorem closed_norm {n : ℕ} (F U : Circuit n) (x y : Space n) :
    ‖run (Interlock.close F U) x-y‖ = ‖run U (run F x)-run F y‖ := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Route Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Allocate all routing memory and all numerical devices at once. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

open OriginalAlphabet.Fan.Request (slots_pos)
open OriginalAlphabet.ActiveKeys (space)

abbrev workWidth (A a : ℝ) (z : ℕ) :=
  space (Request.limit z) (Request.slots z) (groupBits z) (localBits z)
    (OriginalAlphabet.ClockLift.Request.capacity z) (rounds z) (depth A a z) (workspace A a z)

abbrev workRule (A a : ℝ) : Polynomial ℕ := volumeRule * spaceFee (registerRule A a)

attribute [local irreducible] volumeTerm spaceFee registerRule

theorem product_fee {s W V x : ℕ} (L : ℕ) (P Q : Polynomial ℕ)
    (hs : s ≤ V * spaceFee x) (hV : V ≤ W*P.eval L) (hx : Q.eval L = x) :
    s ≤ W*(P * spaceFee Q).eval L := by sorry

theorem work_budget (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    workWidth A a z ≤ Request.limit z * (volumeRule * spaceFee (registerRule A a)).eval (Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Reflection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A switch lifts the conjugated pulse to the masked letter basis. This statement works for arbitrary retained clock and seed wires. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open HaarPair (PairSpace)

theorem reflected_error {s n : ℕ} (hj : j ≤ s) (f : Bool) (y δ : ℝ)
    (F U : Circuit n) (B : PairSpace k l s → Space n)
    (hf : ∀ x, run F (B x) = if f then B (parity k l s (inside hj) x) else B x)
    (hu : ∀ x, ‖x‖ = 1 → SetZero x →
      ‖run U (B x) - B (QueryPrecision.evolution (blockHamiltonian k l s true) s y x)‖ ≤ δ)
    (x : PairSpace k l s) (hn : ‖x‖ = 1) (hx : SetZero x) :
    ‖run (Interlock.close F U) (B x) -
      B ((pulseFlow k l hj).P (PulseAddress.Outer.label f) y x)‖ ≤ δ := by sorry

theorem idle_state {n : ℕ} (x : Space n) : run [] x = x := by sorry

theorem switch_fresh (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (f : Bool) (x : States k l (2^groupBits z) (2^localBits z)) :
    let B := fresh A C a dual M z w t L R
    run (switch A C a dual M z w j f) (B x) =
      if f then B (parity k l (dimension z) (inside hj) x) else B x := by sorry

def selected (A C : ℝ) (x : Input) (t : ClockInput A C x)
    (h : Fin (All.digits A C (Tape.request x))) :=
  if t (Select.pin (Timed.precision A C x) h.val) then All.inputTime h else 0

theorem angle_true (t : ClockInput A C (Fan.Request.input z))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a true (Tape.request (Fan.Request.input z)))) :
    Select.chosenTime A C a true (Fan.Request.input z) t h o =
      PulseAddress.Outer.time (Fan.Request.level z) (Tape.outer A a+1) (a+1)
        (selected A C (Fan.Request.input z) t h) o.val := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full physical tape, including the two clean scratch banks, matrix devices
and the correlated sampler, with both endpoint traversals of the gates. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

open Model
open OriginalAlphabet.ActiveKeys (widthPlus)
attribute [local irreducible] volumeTerm spaceFee registerRule topRule overhead

theorem add_costs {m n p q s t v : ℕ} (K L : ℕ) (P Q R : Polynomial ℕ)
    (h₁ : m+s+s ≤ K*P.eval L) (h₂ : n ≤ K*Q.eval L)
    (h₃ : p + q + t + t ≤ K*R.eval L) (h₄ : v = m+n+q) :
    v + (s+t) + (s+t) ≤ K * (P+Q+R).eval L := by sorry

theorem tape_width (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    widthPlus A C a dual (memory a) z (extra A a T z) =
      topWidth A C a dual z + workWidth A a z + extra A a T z := by sorry

theorem total_budget (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a)
    {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
    (hA : 0 < A) (hu : (power countPower:ℝ) ≤ a) (z : ℕ)
    (hk : (input z).1 ≤ Request.limit z) (hl : (input z).2.1 ≤ Request.limit z)
    (hL : 240 ≤ Request.level z) (hd : 1 ≤ Request.dim z)
    (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let V := (sampler A C a dual ha z).length + (gaussian A a T Z z).length
    widthPlus A C a dual (memory a) z (extra A a T z) + V + V ≤
      Request.limit z * (topRule A C a dual + (volumeRule * spaceFee (registerRule A a)) +
      overhead A a P).eval (Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact price of the two coherent fan-outs and the marked gates, including the
instruction prefix that remains live throughout the routed cell. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

open Model Control NandCompiler
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch.Coordinate.Inline
open OriginalAlphabet
open OriginalAlphabet.Port (span)
open HaarDynamics (PulseChoice)
variable {n m : ℕ}

theorem fan_length (m r c : ℕ) (hg : 1 ≤ g) (i : Fin n) :
    (Coherent.fan m r c hg i).length =
      g*(span c+bytes r (2*c)) + g*(span (ticks c)+bytes r (2*c)) := by sorry

theorem stage_length (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : Fin n) (F : Circuit (N+1)) :
    (Coherent.stage K K (p+1) w b q c (Coherent.fan m (2^w) c hg i) F).length =
      2*(g*(span c + bytes (2^w) (2*c))) + Dispatch.charge K g K (p+1) w b q c +
        g*q*F.length := by sorry

theorem route_length (side : Bool) (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : Fin n)
    (F : Circuit (N+1)) :
    (ActiveKeys.route side K p w m b q c hg i F).length ≤
      4*Unpack.used K g (p+1) w + (2*(g*(span c + bytes (2^w) (2*c))) +
        Dispatch.charge K g K (p+1) w b q c + g*q*F.length) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Branch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Single contraction command on the actual design-and-vacuum loader, with correct time and control polarity for both values of the retained bit. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

theorem branch {F : Tape.Loader A C a true} {θ' : Times A C a true (Fan.Request.input z)}
    (hQ : Supplied F z θ')
    (hr : Commands.Records A C a true (Fan.Request.input z) θ')
    (hs : Select.Controls A C a true (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a true (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a true M z w))
    (hv : Cap A C a true M z w V t he L R dist u)
    (hj : j ≤ dimension z) :
    let r := selected A C (Fan.Request.input z) t h
    let y := PulseAddress.Outer.time (Fan.Request.level z) (Tape.outer A a+1) (a+1) r o.val
    let b := PulseAddress.Outer.label (PulseAddress.Outer.switch (Fan.Request.level z) o.val)
    let B := fresh A C a true M z w t L R
    ‖run (switched A C a true M F z w j V h.val o.val) (B x) -
      B ((pulseFlow k l hj).P b y x)‖ ≤
      Real.exp (-(Request.target A a-1)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniformly bound the entire allocated stack and the cost of both passes over the design and vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open Fan.Request (depth)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector)
open Print (memory)
open Interlock.Packet (ClockInput)
open DigitalPulse.Edge.Dispatch.Coordinate (planeWidth)
open Fan (bytes)
open Port (span)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
variable {A C u : ℝ} {dual : Bool} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)}
variable {z k l : ℕ}

open HaarFinalParam (bits cut)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open ActiveKeys (dimension clockReady)

attribute [local irreducible] Nat.unpair Print.topRule Print.overhead
theorem stack (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u)
    {P : Polynomial ℕ} (hA : 0 < A) (ha : (HaarFinalParam.power countPower:ℝ) ≤ u) (z : ℕ)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (u*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (u*Fan.Request.level z))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let V := entrance A C u dual hu T Z z
    allowance A C u dual T z + V.length + (dagger V).length ≤
      Fan.Request.limit z * (Print.topRule A C u dual +
        Print.volumeRule * Print.spaceFee (Print.registerRule A u) +
        Print.overhead A u P).eval (Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Print Gate Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the ordinary gates separately from the repeated cell calls. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

open Model Control NandCompiler
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch.Coordinate.Inline
open OriginalAlphabet
open OriginalAlphabet.Port (span)
open HaarDynamics (PulseChoice)
variable {n m : ℕ}

theorem fan_price (hb : 0 < b) (hr : 2^w ≤ b) (ht : ticks c ≤ R) :
    g*(span c + bytes (2^w) (2*c)) ≤ (K+g*b^2)*Rates.signals R := by sorry

theorem route_budget (side : Bool) (m : ℕ) (hg : 1 ≤ g) (i : Fin n) (F : Circuit (N+1))
    (hr : 2*2^w ≤ b) (hq : 0 < q) (hc : 0 < c) (h : widthN (K+g*b^2) ≤ R)
    (hp : p+2 ≤ R) (hw : w+1 ≤ R) (ht : ticks c ≤ R) :
    (ActiveKeys.route side K p w m b q c hg i F).length ≤
      (K+g*b^2) * (4*(2*R) + 2*Rates.signals R + Rates.routing R) + g*q*F.length := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Contraction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concatenating the physical lists in printed order yields the chronological pulse word, including the powers of the outer formula. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open HaarPair (PairSpace)
open PulseAddress.Outer (length time)

theorem pulse_serial {s n : ℕ} (hj : j ≤ s) (f : ℕ → Bool) (y : ℕ → ℝ)
    (U : ℕ → Circuit n) (B : PairSpace k l s → Space n) (δ : ℝ) (u : List ℕ)
    (hu : ∀ i ∈ u, ∀ x, ‖x‖ = 1 → SetZero x →
      ‖run (U i) (B x) - B ((pulseFlow k l hj).P (PulseAddress.Outer.label (f i)) (y i) x)‖ ≤ δ)
    (x : PairSpace k l s) (hn : ‖x‖ = 1) (hx : SetZero x) :
    ‖run (u.flatMap U) (B x) - B (Duhamel.evolve (pulseFlow k l hj) (transcript f y u) 1 x)‖ ≤
      u.length * δ := by sorry

theorem pulse_range {s n : ℕ} (hj : j ≤ s) (L : ℕ) (P b r : ℝ)
    (U : ℕ → Circuit n) (B : PairSpace k l s → Space n) (δ : ℝ)
    (hu : ∀ i < length L P b, ∀ x, ‖x‖ = 1 → SetZero x →
      ‖run (U i) (B x) - B ((pulseFlow k l hj).P (PulseAddress.Outer.label
        (PulseAddress.Outer.switch L i)) (time L P b r i) x)‖ ≤ δ)
    (x : PairSpace k l s) (hn : ‖x‖ = 1) (hx : SetZero x) :
    ‖run ((List.range (length L P b)).flatMap U) (B x) -
      B (Duhamel.evolve (pulseFlow k l hj) (sequence L P b r) 1 x)‖ ≤
      (sequence L P b r).length * δ := by sorry

def digit (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z w j : ℕ)
    (V : Circuit (widthPlus A C a dual M z w)) (h : ℕ) :=
  (List.range (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))).flatMap
    (switched A C a dual M Q z w j V h)

theorem contraction {F : Tape.Loader A C a true} {θ' : Times A C a true (Fan.Request.input z)}
    (hQ : Supplied F z θ')
    (hr : Commands.Records A C a true (Fan.Request.input z) θ')
    (hs : Select.Controls A C a true (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a true M z w))
    (hv : Cap A C a true M z w V t he L R dist u)
    (hj : j ≤ dimension z) :
    let r := selected A C (Fan.Request.input z) t h
    let p := sequence (Fan.Request.level z) (Tape.outer A a+1) (a+1) r
    let B := fresh A C a true M z w t L R
    ‖run (digit A C a true M F z w j V h.val) (B x) -
      B (Duhamel.evolve (pulseFlow k l hj) p 1 x)‖ ≤
      p.length * Real.exp (-(Request.target A a-1)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Gate Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both changes of basis and their inverses are included in the ordinary price. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

open Model Control NandCompiler
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch.Coordinate.Inline
open OriginalAlphabet
open OriginalAlphabet.Port (span)
open HaarDynamics (PulseChoice)
variable {n m : ℕ}

def gateFee {X : Type} [CommSemiring X] (R : X) :=
  2*(4*(R^2+3*R+2)) + (2*(R+20) + (4*(2*R) + 2*Rates.signals R + Rates.routing R))

theorem gateFee_eval (P : Polynomial ℕ) (L : ℕ) : (gateFee P).eval L = gateFee (P.eval L) := by sorry

theorem rotate_price (w m n g b q c N : ℕ) (u : PulseChoice) (hp : p+2 ≤ R) :
    (ActiveKeys.rotate K p w m n g b q c N u).length ≤ (K+g*b^2)*(R+20) := by sorry

theorem shift_price (K p m n g q N : ℕ) (u v : Bool) (hr : 2^w ≤ b) (ht : ticks c ≤ R) :
    (ActiveKeys.shift K p w m n g b q c N u v).length ≤ (K+g*b^2)*(4*(R^2+3*R+2)) := by sorry

theorem step_price (m : ℕ) (hg : 1 ≤ g) (i : Fin n) (u : PulseChoice) (F : Circuit (N+1))
    (hr : 2*2^w ≤ b) (hq : 0 < q) (hc : 0 < c) (h : widthN (K+g*b^2) ≤ R)
    (hp : p+2 ≤ R) (hw : w+1 ≤ R) (ht : ticks c ≤ R) :
    (ActiveKeys.step K p w m b q c hg i u F).length ≤
      (K+g*b^2) * gateFee R + g*q*F.length := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Digit Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The nest of two address loops has a uniform binary generator. Positivity is proved for all machine inputs including the smallest encodings. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

theorem segment_min (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) :
    1 ≤ (segment A C a dual M z h o).length := by sorry

theorem switched_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) (h o : ℕ) :
    let f := switch A C a dual M z w j (flipped dual z o)
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    let u := segment A C a dual (prefixSize A C a dual) z h o
    (switched A C a dual M Q z w j V h o).length =
      f.length + (V.length + (p.length + u.length + p.length) + V.length) + f.length := by sorry

theorem switched_min (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) (h o : ℕ) :
    1 ≤ (switched A C a dual M Q z w j V h o).length := by sorry

theorem digit_uniform (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hv : Uniform parameters _ V)
    (hz : Fast Z) (hh : Fast H) :
    Uniform parameters (fun i => widthPlus A C a dual M (Z i) (W (Z i)))
      (fun i => digit A C a dual M Q (Z i) (W (Z i)) (J (Z i)) (V (Z i)) (H i)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Channel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical initial state is an isometry. The selected real time is the signed clock weight with the exact dimension rescaling. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

theorem register_distance {p r K : ℕ} (L : Frame p r K k) (R : Frame p r K l)
    (x y : States k l (2^p) (2^r)) : ‖registerPair L R x-registerPair L R y‖ = ‖x-y‖ := by sorry

theorem dist_map {n b : ℕ} (U : Space n →ₗᵢ[ℂ] Space b) (x y : Space n) :
    ‖U x-U y‖ = ‖x-y‖ := by sorry

theorem fresh_dist (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (x y : States k l (2^groupBits z) (2^localBits z)) :
    ‖fresh A C a dual M z w t L R x - fresh A C a dual M z w t L R y‖ = ‖x-y‖ := by sorry

def angleAt (A C : ℝ) (x : Input) (t : ClockInput A C x)
    (h : Fin (All.digits A C (Tape.request x))) :=
  if t (Select.pin (Timed.precision A C x) h.val) then weights (All.p A C (Tape.request x)) h else 0

theorem angleAt_le (A C : ℝ) (x : Input) (t : ClockInput A C x)
    (h : Fin (All.digits A C (Tape.request x))) : |angleAt A C x t h| ≤ 1 := by sorry

theorem selected_eq (A C : ℝ) (z : ℕ) (t : ClockInput A C (Fan.Request.input z))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z)))) :
    selected A C (Fan.Request.input z) t h =
      angleAt A C (Fan.Request.input z) t h * (dimension z:ℝ) / Fan.Request.dim z := by sorry

theorem target_eq (A a : ℝ) : Request.target A a - 1 = Tape.outer A a + 1 + 1 := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Gate Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One actual command pays a fixed polynomial per occupied slot and one
copy of the exact trigger price for each call in its trace. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

open Model Control NandCompiler
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch.Coordinate.Inline
open OriginalAlphabet
open OriginalAlphabet.Port (span)
open HaarDynamics (PulseChoice)
variable {n m : ℕ}

open DigitalPulse.Edge.Echo.Local (trigger)
open OriginalAlphabet.Fan.Request (slots_pos)

attribute [local irreducible] volumeTerm registerRule gateFee

theorem product_gate {s W V x f : ℕ} (L : ℕ) (P Q : Polynomial ℕ)
    (hs : s ≤ V * gateFee x + f) (hV : V ≤ W*P.eval L) (hx : Q.eval L = x) :
    s ≤ W*(P * gateFee Q).eval L + f := by sorry

theorem unit_budget (C : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    (ActiveKeys.unit A C a dual M z i).length ≤
      Request.limit z * (volumeRule * gateFee (registerRule A a)).eval (Request.level z) +
      (Request.slots z * ClockLift.Request.rounds z) * (trigger (ClockLift.Device.gates A a z)).length := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Digital
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete nested schedule is generated by one Turing machine on binary parameters, with no supplied per-instance gate list. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

def digital (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) :=
  (List.range (All.digits A C (Tape.request (Fan.Request.input z)))).flatMap
    (digit A C a dual M Q z w j V)

theorem digit_min (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) (h : ℕ) :
    1 ≤ (digit A C a dual M Q z w j V h).length := by sorry

theorem digital_uniform (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hv : Uniform parameters _ V) :
    let U := fun z => digital A C a dual M Q z (W z) (J z) (V z)
    let N := fun z => widthPlus A C a dual M z (W z)
    Fast N ∧ Uniform parameters N U ∧ Uniform parameters N (fun z => dagger (U z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Accumulate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The retained signed weights add in order while the input clock stays fixed. Every intermediate state is again an original-alphabet state. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

open Retained (State evolution evolution_norm evolution_zero evolution_add)

theorem accumulate {n d : ℕ} {ι : Type} (dual : Bool)
    (U : ι → Circuit n) (B : State k l j d → Space n) (y : ι → ℝ) (δ : ℝ)
    (hu : ∀ i x, ‖x‖ = 1 → ‖run (U i) (B x) - B (evolution k l j d dual (y i) x)‖ ≤ δ)
    (u : List ι) (x : State k l j d) (hn : ‖x‖ = 1) :
    ‖run (u.flatMap U) (B x) - B (evolution k l j d dual (u.map y).sum x)‖ ≤ u.length*δ := by sorry

theorem accumulate_range {n d m : ℕ} (dual : Bool)
    (U : ℕ → Circuit n) (B : State k l j d → Space n) (y : Fin m → ℝ) (δ : ℝ)
    (hu : ∀ i x, ‖x‖ = 1 → ‖run (U i.val) (B x) - B (evolution k l j d dual (y i) x)‖ ≤ δ)
    (x : State k l j d) (hn : ‖x‖ = 1) :
    ‖run ((List.range m).flatMap U) (B x) - B (evolution k l j d dual (∑ i, y i) x)‖ ≤ m*δ := by sorry

theorem read_angles (A C : ℝ) (ρ : Input) (hL : 1 ≤ ρ.2.2.1) (t : ClockInput A C ρ) :
    ∑ i, angleAt A C ρ t i = PulseSlot.Signed.decode (Timed.precision A C ρ) t := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Restricted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual contraction approximates the restricted generator. Both errors are paid, including the deterministic product-formula error. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

theorem restricted_cost {n s L d : ℕ} (hj : j ≤ s) (P : ℝ)
    (hL : 240 ≤ L) (hd : 1 ≤ d) (hs : s = 2^bits L countPower d)
    (hs' : (s:ℝ) ≤ Real.exp ((a+1)*L)) (hn : (2*OriginalAlphabet.bill P a)^2 ≤ L)
    (y : ℝ) (hy : |y| ≤ (s:ℝ)/d)
    (U : Circuit n) (B : PairSpace k l s → Space n)
    (hB : ∀ x y, ‖B x-B y‖ = ‖x-y‖)
    (x : PairSpace k l s) (hx : ‖x‖ = 1)
    (hu : let p := sequence L (P+1) (a+1) y
          ‖run U (B x) - B (Duhamel.evolve (pulseFlow k l hj) p 1 x)‖ ≤
            p.length * Real.exp (-(P+1+1)*L)) :
    ‖run U (B x) - B (QueryPrecision.evolution (restricted k l hj true) s y x)‖ ≤
      Real.exp (-P*L) := by sorry

theorem true_digit {F : Tape.Loader A C a true} {θ' : Times A C a true (Fan.Request.input z)}
    (hQ : Supplied F z θ')
    (hr : Commands.Records A C a true (Fan.Request.input z) θ')
    (hs : Select.Controls A C a true (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a true M z w))
    (hv : Cap A C a true M z w V t he L R dist u)
    (hj : j ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let y := selected A C (Fan.Request.input z) t h
    let B := fresh A C a true M z w t L R
    ‖run (digit A C a true M F z w j V h.val) (B x) -
      B (QueryPrecision.evolution (restricted k l hj true) (dimension z:ℕ) y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The swap case uses one generated command with the same rescaling as the retained clock. Its outer switch is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

theorem straight {n : ℕ} (U : Circuit n) :
    Interlock.close [] U = U := by sorry

theorem digit_false (A C a : ℝ) (M : ℕ → ℕ) (F : Tape.Loader A C a false)
    (z w j : ℕ) (V : Circuit (widthPlus A C a false M z w)) (h : ℕ) :
    digit A C a false M F z w j V h = pulseBody A C a false M F z w V h 0 := by sorry

theorem relax_two (P : ℝ) (n : ℕ) :
    Real.exp (-(P+1+1)*n) ≤ Real.exp (-P*n) := by sorry

theorem false_digit {F : Tape.Loader A C a false} {θ' : Times A C a false (Fan.Request.input z)}
    (hQ : Supplied F z θ')
    (hr : Commands.Records A C a false (Fan.Request.input z) θ')
    (hs : Select.Controls A C a false (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a false M z w))
    (hv : Cap A C a false M z w V t he L R dist u)
    (hj : j ≤ dimension z) :
    let y := selected A C (Fan.Request.input z) t h
    let B := fresh A C a false M z w t L R
    ‖run (digit A C a false M F z w j V h.val) (B x) -
      B (QueryPrecision.evolution (restricted k l hj false) (dimension z:ℕ) y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Counters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Tensor invocations and gate counts in both directions of the digital schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open DigitalPulse.Edge.Guard (both_sides charged)

def callsPerSegment (A a : ℝ) (z : ℕ) :=
  Series.repeats A a (Fan.Request.input z) *
    (PulseAddress.total (Fan.Request.level z) * (slots z * Request.rounds z))

def invocations (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  All.digits A C (Tape.request (Fan.Request.input z)) *
    (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)) * callsPerSegment A a z)

theorem turned_trace (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) (h o : ℕ) :
    Trace (trigger (gates A a z)) (switched A C a dual M Q z w j V h o)
      (callsPerSegment A a z) := by sorry

theorem digital_trace (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) :
    let D := digital A C a dual M Q z w j V
    let T := trigger (gates A a z)
    let n := invocations A C a dual z
    Trace T D n ∧ Trace (dagger T) (dagger D) n := by sorry

private theorem move_pair (m b c d : ℕ) :
    m+(b+(c+d+c)+b)+m = 2*m + 2*b + 2*c + d := by ring

theorem switched_count (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) (h o : ℕ) :
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    let u := segment A C a dual (prefixSize A C a dual) z h o
    let f := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    (switched A C a dual M Q z w j V h o).length =
      2*(if flipped dual z o then f.length else 0) + 2*V.length + 2*p.length + u.length := by sorry

theorem printed_size {n : ℕ} (D : ℕ → Circuit n) (s : ℕ) :
    ((List.range s).flatMap D).length = ∑ i ∈ Finset.range s, (D i).length := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Digit Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A signed bit of the retained clock is implemented by a single generated list, for both the swap and the averaged contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

open Retained (State evolution evolution_norm evolution_zero evolution_add)

theorem digit_step (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a dual M z w))
    (hv : Cap A C a dual M z w V t he L R dist u)
    (hj : j ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let y := selected A C (Fan.Request.input z) t h
    let B := fresh A C a dual M z w t L R
    ‖run (digit A C a dual M Q z w j V h.val) (B x) -
      B (QueryPrecision.evolution (restricted k l hj dual) (dimension z:ℕ) y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

def encoded (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x : State k l j (Fan.Request.dim z)) :=
  fresh A C a dual M z w t L R (pad k l (inside hj) hw x)

theorem counts (ha : (power countPower:ℝ) ≤ a) (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) (hj : j ≤ Fan.Request.dim z)
    (L : Sector z k) (R : Sector z l) (v : State k l j (Fan.Request.dim z)) (hn : ‖v‖ = 1) :
    k ≤ dimension z * 2^localBits z ∧ l ≤ dimension z * 2^localBits z := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact length of the nested signed-time list including setup, cleanup and all parity controls. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open DigitalPulse.Edge.Guard (both_sides charged)

theorem digital_count (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) :
    let x := Fan.Request.input z
    let p := clockCircuit A C a dual Q x
    let b := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    let H := All.digits A C (Tape.request x)
    let O := All.outer (Tape.outer A a) a dual (Tape.request x)
    (digital A C a dual M Q z w j V).length =
      ∑ h ∈ Finset.range H, ∑ o ∈ Finset.range O,
        (2*(if flipped dual z o then b.length else 0) + 2*V.length + 2*p.length +
        Series.repeats A a x * ∑ i ∈ Finset.range (PulseAddress.total (Fan.Request.level z)),
          (unit A C a dual (prefixSize A C a dual) z (base A a dual z h o+i)).length) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Encoded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Returning to the original alphabet with no residual angles or power-of-two enlargement in the target. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

open Retained (State evolution evolution_norm evolution_zero evolution_add)

theorem change_target {E : Type} {n : ℕ} {δ : ℝ} (B : E → Space n) (u : Space n)
    {x y : E} (he : x = y) (h : ‖u-B x‖ ≤ δ) : ‖u-B y‖ ≤ δ := by sorry

theorem encoded_digit (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : State k l j (Fan.Request.dim z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hn : ‖x‖ = 1)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a dual M z w))
    (hv : Cap A C a dual M z w V t he L R dist u)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let B := encoded A C a dual M z w t L R (hj.trans hw) hw
    let y := angleAt A C (Fan.Request.input z) t h
    ‖run (digit A C a dual M Q z w j V h.val) (B x) -
      B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printed command list acts at the physical signed duration. The total error includes the binary sum and both product formulas. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

open Retained (State evolution evolution_norm evolution_zero evolution_add)

open PulseSlot.Signed (duration)

theorem request_level (ρ : Input) (hL : 240 ≤ All.L (Tape.request ρ)) :
    1 ≤ ρ.2.2.1 ∧ All.L (Tape.request ρ) = ρ.2.2.1 := by sorry

theorem digital_loss (A C a : ℝ) (ρ : Input)
    (hL : 240 ≤ All.L (Tape.request ρ)) (hp : coefficient A C+1 ≤ All.L (Tape.request ρ)) :
    (All.digits A C (Tape.request ρ):ℝ) *
      Real.exp (-(Tape.outer A a)*All.L (Tape.request ρ)) ≤ Real.exp (-A*All.L (Tape.request ρ)) := by sorry

theorem digital_unit (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : State k l j (Fan.Request.dim z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hn : ‖x‖ = 1)
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a dual M z w))
    (hv : Cap A C a dual M z w V t he L R dist u)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encoded A C a dual M z w t L R (hj.trans hw) hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    ‖run (digital A C a dual M Q z w j V) (B x) -
      B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤ Real.exp (-A*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
