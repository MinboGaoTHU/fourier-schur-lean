import FourierSchur.PulseCircuits.QueryReceipt
import FourierSchur.PulseCircuits.Run
import FourierSchur.AlphabetCircuits.Port
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.PulseCircuits.RestrictFlip
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.AlphabetCircuits.ActiveKeysPaidLeft
import FourierSchur.PulseCircuits.VacuaPrintDesignPrice
import FourierSchur.PulseGeneration.PathLabel
import FourierSchur.PulseCircuits.VacuaSockets
import FourierSchur.PulseCircuits.PhysicalGuard
import FourierSchur.PulseCircuits.VacuaPrintRequest
import FourierSchur.PulseCircuits.VacuaPrintBudget
import FourierSchur.AlphabetCircuits.ActiveKeysPulse

-- Pulse Slot Wire Rows
section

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
      (H:=fun z => timePrecision (levels z) A C) hb hk hj V z) (I z) (J z) D (T z) (levels z) A C := by
  unfold driver combined sizeAt
  refine Wire.convert (U:=fun i => U i z)
    (F:=Query.combine (hb z) (positive (hk z) (P z) (W z)) (fun i => U i z)
       (fun i j => V i z j.val))
    (hj z) (Nat.add_sub_of_le (bits_fit (hj z))).symm ?_
  exact Query.check (U:=fun i => U i z) (V:=fun i j => V i z j.val)
    (h:=hj z) (hw:=hd) (hc:=hc) (L:=levels z) (A:=A) (C:=C) (Z:=Z)
    hl (hk z) ht hn hv

theorem driver_price (hb : ∀ z, I z ≤ H z) (hk : ∀ z, 0 < J z)
    (hj : ∀ z, T z ≤ 2^P z*2^W z) (z : ℕ) :
    (driver (U:=U) hb hk hj V z).length =
      (combined (S:=U) hb (fun z => positive (hk z) (P z) (W z)) V z).length :=
  relabel_length _ _

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Ticks
section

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
      if rev then -weight b i else weight b i := by
  cases i using Fin.addCases (m:=b+1) (n:=1) with
  | left j =>
    have ht : tickStart p b j.val + b = j.val + p := by unfold tickStart; omega
    have he : (2:ℝ)^tickStart p b j.val / 2^p = (2:ℝ)^j.val / 2^b := by
      rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add,ht]
    rw [weight,Fin.append_left]
    cases rev <;> simp [tickValue,tickNeg,show ¬b < j.val by omega,neg_div,he]
  | right j =>
    rw [weight,Fin.append_right]
    have ht : tickStart p b (b+1) = p := by unfold tickStart; omega
    cases rev <;> simp [tickValue,tickNeg,ht]

theorem duration_tick (rev : Bool) (h : b ≤ p) (i : Fin (b+2)) :
    Signed.duration p (tickWord rev p b i.val) =
      if rev then -weight b i else weight b i := by
  have he := tickValue_div rev h i
  rw [tickWord,Signed.duration_code,ElementaryFixed.val_int]
  · exact he
  rw [he]
  have hp : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  have hh := (weight_bound b i).trans (show 1 ≤ (4:ℝ)*2^p by linarith)
  cases rev <;> simpa using hh

theorem duration_weight (h : b ≤ p) (i : Fin (b+2)) :
    Signed.duration p (timeWord p b i.val) = weight b i :=
  duration_tick false h i

theorem duration_reverse (h : b ≤ p) (i : Fin (b+2)) :
    Signed.duration p (tickWord true p b i.val) = -weight b i :=
  duration_tick true h i

theorem duration_allowed (rev : Bool) (h : b ≤ p) (i : Fin (b+2)) :
    |Signed.duration p (tickWord rev p b i.val)| ≤ 1 := by
  rw [duration_tick rev h]
  cases rev <;> simpa using weight_bound b i

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Reader
section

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

theorem height_fast : Fast height := All.L_fast.comp TMPair.unpair.fst
theorem ambient_fast : Fast ambient :=
  (show Fast All.d from GridPrinter.Request.parse_fast.snd.snd.snd.fst).comp TMPair.unpair.fst
theorem fastMax (hi : Fast I) (hj : Fast J) : Fast (fun z => max (I z) (J z)) := by
  simp only [max_def]
  exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (hi.pair hj)) hj hi
theorem fastMin (hi : Fast I) (hj : Fast J) : Fast (fun z => min (I z) (J z)) := by
  exact SmallUniform.min_fast.comp (hi.pair hj)
theorem sites_fast : Fast sites := fastMax (fast_const 1) (upper_fast.comp TMPair.unpair.fst)
theorem cutoff_fast : Fast cutoff := fastMin ambient_fast TMPair.unpair.snd
theorem low_fast : Fast low := by
  have h := small_field.binary.comp TMPair.unpair.fst
  exact fastMin h (RawShuffle.difference (Hot.Actual.fast_clog.comp sites_fast) h)
theorem high_fast : Fast high := RawShuffle.difference
  (small_field.binary.comp TMPair.unpair.fst) low_fast
theorem precision_fast (A : ℝ) (r : ℕ) : Fast (precision A r) := by
  unfold precision callBits QueryPulseThreshold.bits QueryPrecision.bits
  exact fmul (fast_const _) height_fast
theorem supplyBits_fast (A : ℝ) (r : ℕ) : Fast (supplyBits A r) := by
  unfold supplyBits timePrecision QueryPrecision.bits
  exact fmul (fast_const _) height_fast

theorem sites_pos (z : ℕ) : 0 < sites z := le_max_left 1 _
theorem ambient_fits (z : ℕ) : ambient z ≤ 2^high z*2^low z :=
  width_le (K:=sites z) (L:=height z) (d:=ambient z) rfl rfl
theorem cutoff_fits (z : ℕ) : cutoff z ≤ 2^high z*2^low z :=
  (min_le_left _ _).trans (ambient_fits z)
theorem precision_lt (hA : 0 ≤ A) (r z : ℕ) : precision A r z < supplyBits A r z :=
  Query.table_room (by linarith : 0 ≤ A+4) (le_refl 1)
    (show 1 ≤ height z from Nat.succ_pos _) (aim_le (requested (A+4) r) (growth 1))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Duration
section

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
    1 ≤ tickCount rev p b i ∧ tickStart p b i + tickCount rev p b i ≤ 2*p+4 := by
  unfold tickCount tickStart
  split <;> omega
theorem tickAt_eq {rev : Bool} {i : ℕ} (hn : n < tickCount rev p b i) :
    (tickAt p b i n).val = tickStart p b i+n := by
  have h := (tickCount_limit rev p b i).2
  exact min_eq_right (by omega)

theorem ofInt_twoPow (w k : ℕ) : BitVec.ofInt w ((2:ℤ)^k) = BitVec.twoPow w k := by
  rw [← show ((2^k:ℕ):ℤ) = 2^k by push_cast; rfl,BitVec.ofInt_natCast]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,BitVec.toNat_twoPow])

theorem tickWord_access (rev : Bool) (p b i : ℕ) (k : Fin (2*p+4)) :
    tickWord rev p b i k = true ↔
      tickStart p b i ≤ k.val ∧ k.val < tickStart p b i + tickCount rev p b i := by
  have ht : tickStart p b i ≤ p := Nat.sub_le _ _
  have hk := k.isLt
  change (BitVec.ofInt (2*p+4) (tickValue rev p b i)).getLsbD k.val = true ↔ _
  unfold tickValue tickCount
  split
  · rw [BitVec.ofInt_neg,ofInt_twoPow,BitVec.twoPow_eq,← BitVec.shiftLeft_neg,
      BitVec.neg_one_eq_allOnes,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_allOnes]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  · rw [ofInt_twoPow,BitVec.getLsbD_twoPow]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Interface
section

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
    Generation.Uniform parameters _ (fun z => dagger (output (U:=U) hA r V z)) :=
  driver_uniform (U:=U) (V:=V) (precision_fast A r) sites_fast high_fast low_fast cutoff_fast
    (supplyBits_fast A r) hu (fun z => (precision_lt hA r z).le) sites_pos cutoff_fits hv

theorem unpack_key (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D) :
    let z := Nat.pair (key (0,0,K,D,L-1)) j
    height z = L ∧ ambient z = D ∧ sites z = K ∧ cutoff z = j := by
  intro z
  obtain ⟨eK,eD,eL⟩ := request hL K D
  simp only [z,height,sites,cutoff,ambient,Nat.unpair_pair,eK,eD,eL,
    max_eq_right (show 1 ≤ K from hk),min_eq_right hj,and_self]

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Load
section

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
      ((List.range (tickCount rev p b i)).map (tickAt p b i)).map bitNot := by
  rw [List.map_map]
  unfold tickLoad tickStep
  generalize List.range _ = l
  induction l <;> simp_all [Function.comp_def]

theorem tick_length (rev : Bool) (p b i : ℕ) :
    (tickLoad rev p b i).length = tickCount rev p b i := by
  rw [tickLoad_map,List.length_map,List.length_map,List.length_range]
theorem load_length (p b i : ℕ) : (timeLoad p b i).length ≤ 2*p+4 := by
  rw [timeLoad,tick_length]
  exact (Nat.le_add_left _ _).trans (tickCount_limit false p b i).2

theorem tick_nodup (rev : Bool) (p b i : ℕ) :
    ((List.range (tickCount rev p b i)).map (tickAt p b i)).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro m hm n hn he
  have h := congrArg Fin.val he
  rw [tickAt_eq (List.mem_range.mp hm),tickAt_eq (List.mem_range.mp hn)] at h
  exact Nat.add_left_cancel h

theorem tick_mem (rev : Bool) (p b i : ℕ) (k : Fin (2*p+4)) :
    k ∈ (List.range (tickCount rev p b i)).map (tickAt p b i) ↔ tickWord rev p b i k = true := by
  rw [List.mem_map,tickWord_access]
  simp only [List.mem_range]
  constructor
  · rintro ⟨n,hn,rfl⟩
    rw [tickAt_eq hn]
    omega
  · rintro ⟨ha,hb⟩
    have hn : k.val - tickStart p b i < tickCount rev p b i := by omega
    refine ⟨_,hn,Fin.ext ?_⟩
    rw [tickAt_eq hn,Nat.add_sub_of_le ha]

theorem tick_xor (rev : Bool) (p b i : ℕ) (x : Bits (2*p+4)) :
    run (tickLoad rev p b i) (ket x) = ket (fun k => x k ^^ tickWord rev p b i k) := by
  rw [tickLoad_map,DigitalPulse.Edge.Binary.xor_action_aux _ (tick_nodup rev p b i)]
  apply congrArg ket
  funext k
  simp only [tick_mem]
  cases tickWord rev p b i k <;> simp

theorem tick_run (rev : Bool) (p b i : ℕ) :
    run (tickLoad rev p b i) (ket (zeros _)) = ket (tickWord rev p b i) := by
  rw [tick_xor]
  simp [zeros]

theorem load_run (p b i : ℕ) :
    run (timeLoad p b i) (ket (zeros _)) = ket (timeWord p b i) := tick_run false p b i

theorem tick_erase (rev : Bool) (p b i : ℕ) :
    run (dagger (tickLoad rev p b i)) (ket (tickWord rev p b i)) = ket (zeros _) := by
  rw [← tick_run,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Tick TM
section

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
    Fast (fun z => tickStart (P z) (BB z) (II z)) :=
  RawShuffle.difference hp (RawShuffle.difference hb hi)

theorem tickNeg_fast (hr : Fast Sgn) (hb : Fast BB) (hi : Fast II) :
    Fast (fun z => tickNeg (Sgn z) (BB z) (II z)) := by
  let neg := fun z => decide (BB z < II z)
  have hn : Fast neg := nat_lt.comp (hb.pair hi)
  have e : (fun z => tickNeg (Sgn z) (BB z) (II z)) = fun z =>
      if Sgn z then !(neg z) else neg z := by
    funext z
    unfold tickNeg
    cases Sgn z <;> cases h : decide (BB z < II z) <;> simp [neg,h]
  rw [e]
  exact hr.branch (PulseAddress.flip_fast hn) hn

theorem tickWidth_fast (hp : Fast P) : Fast (fun z => 2*P z+4) :=
  fadd (fmul (fast_const 2) hp) (fast_const 4)

theorem tickCount_fast (hr : Fast Sgn) (hp : Fast P) (hb : Fast BB) (hi : Fast II) :
    Fast (fun z => tickCount (Sgn z) (P z) (BB z) (II z)) :=
  (tickNeg_fast hr hb hi).branch
    (RawShuffle.difference (tickWidth_fast hp) (tickStart_fast hp hb hi)) (fast_const 1)

theorem tickAt_fast (hp : Fast P) (hb : Fast BB) (hi : Fast II) (hj : Fast J) :
    Fast (fun z => (tickAt (P z) (BB z) (II z) (J z)).val) := by
  have hm := fadd (fmul (fast_const 2) hp) (fast_const 3)
  exact SmallUniform.fast_two (f:=min) SmallUniform.min_fast hm (fadd (tickStart_fast hp hb hi) hj)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Access
section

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
    Generation.Uniform parameters _ (fun z => tickLoad (Sgn z) (P z) (BB z) (II z)) := by
  refine uniform_range (w:=fun z => 2*P z+4)
    (fun z => tickStep (P z) (BB z) (II z)) (tickWidth_fast hp)
    (tickCount_fast hr hp hb hi) ?_ ?_
  · intro z
    exact (tick_length (Sgn z) (P z) (BB z) (II z)).symm.le
  · exact uniform_not (i:=fun z => tickAt (P z.unpair.1) (BB z.unpair.1)
        (II z.unpair.1) z.unpair.2) ((tickWidth_fast hp).comp TMPair.unpair.fst)
      (tickAt_fast (hp.comp TMPair.unpair.fst) (hb.comp TMPair.unpair.fst)
        (hi.comp TMPair.unpair.fst) TMPair.unpair.snd)

theorem load_uniform (hp : Fast P) (hb : Fast BB) (hi : Fast II) :
    Generation.Uniform parameters _ (fun z => timeLoad (P z) (BB z) (II z)) :=
  tick_uniform (fast_const false) hp hb hi

theorem erase_uniform (hp : Fast P) (hb : Fast BB) (hi : Fast II) :
    Generation.Uniform parameters _ (fun z => dagger (timeLoad (P z) (BB z) (II z))) :=
  TMAdjoint.uniform_dagger (load_uniform hp hb hi)

theorem indexed_load (hp : Fast P) (hb : Fast BB) :
    Generation.Uniform parameters _ (indexed (fun z => timeLoad (P z) (BB z))) :=
  load_uniform (hp.comp TMPair.unpair.fst) (hb.comp TMPair.unpair.fst) TMPair.unpair.snd

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Angles
section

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
    tickRead rev p b i k.val = tickWord rev p b i k := by
  apply Bool.eq_iff_iff.mpr
  simp only [tickRead,Bool.and_eq_true,decide_eq_true_eq,tickWord_access]

theorem tickRead_fast (hr : Fast Sgn) (hp : Fast P) (hb : Fast BB) (hi : Fast II) (hj : Fast J) :
    Fast (fun z => tickRead (Sgn z) (P z) (BB z) (II z) (J z)) := by
  have hs := tickStart_fast hp hb hi
  have hl := EffectiveLibraryBinary.nat_le.comp (hs.pair hj)
  have hu := nat_lt.comp (hj.pair (fadd hs (tickCount_fast hr hp hb hi)))
  have e (x y : Bool) : (x && y) = if x then y else false := by cases x <;> rfl
  simp only [tickRead,e]
  exact hl.branch hu (fast_const false)

theorem angle_tick (rev : Bool) (h : b ≤ p) (i : Fin (b+2)) :
    Control.angle (Signed.weights p) (tickWord rev p b i.val ∘ Signed.addresses p)
      (List.finRange (p+1+2)) = if rev then -weight b i else weight b i := by
  exact (Fin.sum_univ_def _).symm.trans
    ((Signed.decoded _ (duration_allowed rev h i)).trans (duration_tick rev h i))

theorem duration_lift (h : b ≤ q) (hp : q ≤ p) (i : Fin (b+1+2)) :
    Signed.duration p (timeWord p q (liftDigit h i).val) = Signed.weights b i :=
  (duration_weight hp _).trans (digit_weight h i)

theorem tick_reversed (h : b ≤ p) (i : Fin (b+2)) (dual : Bool)
    (x : Restrict.Raw m w K j D) :
    Restrict.act dual (Signed.duration p (tickWord true p b i.val))
      (Restrict.act dual (Signed.duration p (timeWord p b i.val)) x) = x := by
  rw [duration_reverse h,duration_weight h,← Restrict.act_add,neg_add_cancel,Restrict.act_zero]

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Timer Price
section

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
      Select.budget A C a dual false x := by
  have hq : (Q x).length + (dagger (Q x)).length ≤ 4*Tape.price A C a dual x := hv.1
  rw [dagger_cost] at hq
  erw [dagger_cost,Select.budget,Tape.budget,timeRead,List.length_append,Timed.extend,
    PulseGrid.extend_length,timeBanks,Tape.cost,List.length_nil,Select.gates_length]
  omega

theorem timer_cost {k l d j K L : ℕ}
    (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L))
    (hL : 240 ≤ L) (hR : RationalPair.library.constant ≤ L) (ht : 80*(a+1)+1 ≤ L)
    (hv : Tape.Runs A C a dual (k,l,L,d,j) (Q (k,l,L,d,j))) :
    let V := clockCircuit A C a dual Q (k,l,L,d,j)
    V.length + (dagger V).length ≤ K * ((2:Polynomial ℕ)*Commands.polynomial A C a dual).eval L :=
  Port.stream_bound (A:=A) (C:=C) (dual:=dual) (a:=a)
    (Commands.combine A C a dual (timeRead A C a dual Q)) hK hL hd
    ((Commands.final_cost (timeRead A C a dual Q) _ (read_cost _ hv)).trans
      (Commands.bound A C dual false j hk hl hK ha hd hD hL hR ht))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Clock
section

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
    run (place (flat n s) V) (ket (zeros (n+s))) = ket (join t (zeros s)) := by
  rw [← FlagFourier.join_zero]
  exact place_ket (flat n s) (zeros s) _ _ V hv

theorem clock_left (s : ℕ) {V : Circuit n} {t : Bits n}
    (hv : run V (ket (zeros n)) = ket t) :
    run (beside s V) (ket (zeros (s+n))) = ket (join (zeros s) t) := by
  have h := place_ket (turn (flat s n)) (zeros s) _ _ V hv
  rw [pack_turn,pack_turn] at h
  rw [← FlagFourier.join_zero]
  exact h

def clockTape (A C a : ℝ) (dual : Bool) (x : Input) (V : Circuit (Timed.clock A C x)) :
    Circuit (Commands.size A C a dual x) :=
  let n := Tape.work A C a dual x
  place (flat _ (Commands.extra A C a dual x))
    (place (flat _ n) (place (flat _ (Opening.width a x + n)) V))

theorem clockTape_length (A C a : ℝ) (dual : Bool) (x : Input) (V : Circuit (Timed.clock A C x)) :
    (clockTape A C a dual x V).length = V.length := by
  dsimp only [clockTape]
  erw [place_length,place_length,place_length]

theorem clockTape_action (a : ℝ) (dual : Bool) (x : Input)
    {V : Circuit (Timed.clock A C x)} {t : Bits (Timed.clock A C x)}
    (hv : run V (ket (zeros _)) = ket t) :
    run (clockTape A C a dual x V) (ket (zeros _)) = ket (clockReady A C a dual x t) := by
  dsimp only [clockReady]
  erw [FlagFourier.join_zero]
  exact clock_right (Commands.extra A C a dual x)
    (clock_right (Tape.work A C a dual x)
      (clock_right (Opening.width a x + Tape.work A C a dual x) hv))

theorem clockTape_uniform (a : ℝ) (dual : Bool) {X : ℕ → Input} (hX : Fast X)
    {V : ∀ i, Circuit (Timed.clock A C (X i))} (hv : Uniform parameters _ V) :
    Uniform parameters _ (fun i => clockTape A C a dual (X i) (V i)) := by
  have h₁ := uniform_flat hv (fun i => Opening.width a (X i) + Tape.work A C a dual (X i))
    ((Select.width_fast A C a dual).comp hX)
  have h₂ := uniform_flat h₁ (fun i => Tape.work A C a dual (X i))
    ((Commands.dynamic_fast A C a dual).comp hX)
  exact uniform_flat h₂ (fun i => Commands.extra A C a dual (X i))
    ((Port.cmd_fast A C a dual).comp hX)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route Loader
section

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
    OriginalAlphabet.Empty.size d u r b (2*c) (ticks c) ≤ 18*(b^2*R) := by
  have he : OriginalAlphabet.Empty.back b u = b^2*Nat.clog 2 u := by
    unfold OriginalAlphabet.Empty.back Tableaux.Word
    rw [BitCircuit.width_function,Fintype.card_fin,PulseGrid.fin_charge_width]
  rw [OriginalAlphabet.Empty.size_eq,OriginalAlphabet.Empty.space,OriginalAlphabet.Empty.total,
    OriginalAlphabet.Empty.room,OriginalAlphabet.Empty.nbits,he]
  have := h.board.2
  have := h.label.trans h.register_le
  have := Nat.mul_le_mul_left (b^2) h.letter
  have := h.register_pos
  omega

theorem shape_bound :
    (shape K d u r b (2*c) (ticks c)).wires ≤ 50*(b^2*R) := by
  simp only [Shape.wires,Shape.memory,Shape.out,Shape.raw,Shape.load,shape,
    OriginalAlphabet.RowMove.bank,OriginalAlphabet.RowMove.inputs,SmallUniform.testWidth]
  have := h.board.1
  have := h.label.trans h.register_le
  have := h.load_bits.trans h.register_le
  have := h.count.trans h.register_le
  have := Nat.mul_le_mul_left (b^2) h.digit_bits
  have := Nat.mul_le_mul_left (b^2) h.letter
  have := h.register_pos
  omega

theorem loader_bound :
    OriginalAlphabet.RowMove.Loader.size K d u r b (2*c) (ticks c) ≤ 50*(b^2*R) :=
  max_le (h.empty_bound.trans (Nat.mul_le_mul_right _ (by decide))) h.shape_bound

end RowRoom

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route Store
section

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
      9 + (work c + 3) + 7*(work c + ticks c + 3) + 1 := by
  obtain ⟨hr,hb,_,hc,ha,hk⟩ := parse h.pos h.large hq h.precision
  simp only [store,Shape.total,Shape.origin,Shape.scratch,Shape.start,
    DigitalPulse.Edge.Binary.Requests.shape,hr,hb,hc,ha,hk,
    DigitalPulse.Arithmetic.extent,DigitalPulse.Arithmetic.key,Nat.unpair_pair,
    PulseGrid.input_width,DigitalPulse.Edge.Binary.result,inletCount]

theorem store_bound (hq : 0 < q) : store r b q c ≤ 150*(b^2*R) := by
  have hc := h.clock
  have hh : work c + ticks c + 3 ≤ 6*R := by unfold work ticks; unfold ticks at hc; omega
  have hu : work c + ticks c + 3 ≤ 6*(b^2*R) :=
    hh.trans (Nat.mul_le_mul_left _ h.register_le)
  have hm : 2*(b*b)*(work c + ticks c + 3) ≤ 12*(b^2*R) :=
    (Nat.mul_le_mul_left _ hh).trans_eq (by ring)
  have := h.load_bits.trans h.register_le
  have := Nat.mul_le_mul_left (b^2) h.digit_bits
  have := h.inlet
  have := h.register_pos
  rw [h.store_width hq]
  omega

theorem row_bound (hq : 0 < q) (N : ℕ) :
    rowSize K d u r b q c N ≤ N + 200*(b^2*R) := by
  have := h.board.1
  have := h.board.2
  have := h.inlet
  have := h.flag
  have := h.loader_bound
  have := h.store_bound hq
  unfold rowSize OriginalAlphabet.RowMove.Guarded.secureSize
    OriginalAlphabet.RowMove.Guarded.rowsize OriginalAlphabet.RowMove.Process.size
    DigitalPulse.Edge.Guard.room DigitalPulse.Edge.Guard.span
  omega

end RowRoom

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route Space
section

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
    DigitalPulse.Edge.Series.Tests.Factors.Deploy.wires hb c + DigitalPulse.Edge.Series.Tests.Factors.Deploy.wires hb c ≤ b^2*deviceFee R := by
  have h : DigitalPulse.Edge.Series.Tests.Factors.Deploy.wires hb c ≤ 1000000000000*b^2*c^3 :=
    (Nat.le_add_left _ _).trans (DigitalPulse.Edge.Series.Tests.Factors.Deploy.Bill.per hb hc hd)
  refine (Nat.add_le_add h h).trans ?_
  rw [show 1000000000000*b^2*c^3 + 1000000000000*b^2*c^3 =
    b^2*(2000000000000*c^3) by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 3))

theorem local_room (hg : 0 < g) (hb : 2*2^w ≤ b)
    (h : widthN (K+g*b^2) ≤ R) (hw : w+1 ≤ R) (hc : 0 < c) (ht : ticks c ≤ R) :
    RowRoom K (2^widthN (K+g)) (2^(w+1)) (2^w) b c R := by
  have hb₀ : 0 < b := (by positivity : 0 < 2*2^w).trans_le hb
  refine ⟨by positivity,hb,hc,ht,?_,?_,?_⟩
  · exact (width_mono (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hg) K)).trans h
  · rw [Nat.clog_pow _ _ (by decide)]
    exact (width_mono (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos hb₀ _)) K)).trans h
  · rw [Nat.clog_pow _ _ (by decide)]
    exact hw

def spaceFee {X : Type} [CommSemiring X] (R : X) :=
  routerFee R + (deviceFee R + 200*R)

theorem spaceFee_eval (P : Polynomial ℕ) (L : ℕ) :
    (spaceFee P).eval L = spaceFee (P.eval L) := by
  simp only [spaceFee,deviceFee,eval_add,eval_mul,eval_pow,eval_ofNat,routerFee_eval]

theorem space_bound (hK : 0 < K) (hg : 0 < g) (hb : 2*2^w ≤ b) (hq : 0 < q)
    (h : widthN (K+g*b^2) ≤ R) (hp : p+2 ≤ R) (hw : w+1 ≤ R)
    (hc : 0 < c) (ht : ticks c ≤ R) (hN : N ≤ b^2*deviceFee R) :
    space K g p w b q c N ≤ (K+g*b^2)*spaceFee R := by
  have hb₀ : 0 < b := (by positivity : 0 < 2*2^w).trans_le hb
  have hs := (local_room hg hb h hw hc ht).row_bound hq N
  have hr : spanAt K g K w b q c N ≤ b^2*(deviceFee R + 200*R) := by
    refine ((Nat.sub_le _ _).trans hs).trans ?_
    rw [Nat.mul_add, Nat.mul_left_comm (b^2) 200]
    exact Nat.add_le_add_right hN _
  unfold space OriginalAlphabet.Unpack.bank spaceFee
  rw [Nat.mul_add (K+g*b^2),Nat.add_mul K _ (deviceFee R + 200*R), Nat.mul_assoc g (b^2)]
  exact Nat.add_le_add (room_bound hK hb₀ h hp hw)
    ((Nat.mul_le_mul_left _ hr).trans (Nat.le_add_left _ _))

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Parity
section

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
    rawWidth z ≤ Masked.total (Fan.Request.limit z) (groupBits z) (localBits z) :=
  Nat.le_add_right _ ((Fan.Request.limit z+Fan.Request.limit z)*1)

def onWords (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (F : Circuit (rawWidth z)) : Circuit (widthPlus A C a dual M z w) :=
  extendCircuit (extra A C a dual M z w)
    (extendCircuit (blank_room A C a dual M z)
      (place (flat (Masked.total (Fan.Request.limit z) (groupBits z) (localBits z)) (spectator A C a dual M z))
        (extendCircuit (wordRoom z) F)))

theorem onWords_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (F : Circuit (rawWidth z)) : (onWords A C a dual M z w F).length = F.length := by
  rw [onWords,extend_length,extend_length,place_length,extend_length]

theorem masked_action {K p r : ℕ} (hj : j ≤ 2^p*2^r) (L : Frame p r K k) (R : Frame p r K l)
    (v : States k l (2^p) (2^r)) :
    let D := Masked.loaded K p r
    let h : dataSize K K (digits p r) ≤ Masked.total K p r := Nat.le_add_right _ ((K+K)*1)
    run (extendCircuit h (PulseSlot.Variable.Physical.phase p r K j)) (D (registerPair L R v)) =
      D (registerPair L R (parity k l (2^p*2^r) (inside hj) v)) := by
  intro D h
  unfold D Masked.loaded
  rw [← ReachPad_add]
  let W := PulseRoutePlace.transport (wires K p r).symm
  change run (extendCircuit h (PulseSlot.Variable.Physical.phase p r K j))
    (ReachPad h (W (registerPair L R v))) =
      ReachPad h (W (registerPair L R (parity k l (2^p*2^r) (inside hj) v)))
  rw [extend_action]
  exact congrArg (ReachPad h) (phase_frame hj L R v)

theorem onWords_action (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (v : States k l (2^groupBits z) (2^localBits z)) :
    let B := fresh A C a dual M z w t L R
    run (onWords A C a dual M z w (PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j)) (B v) =
      B (parity k l (dimension z) (inside hj) v) := by
  intro B
  unfold onWords B fresh bare
  rw [extend_action,extend_action]
  refine congrArg (ReachPad _) ?_
  refine congrArg (ReachPad _) ?_
  refine Eq.trans (ShuffleLift.slot_run (flat (Masked.total (Fan.Request.limit z) (groupBits z)
    (localBits z)) (spectator A C a dual M z)) _ _ _) ?_
  refine congrArg (ShuffleLift.slot _ _) ?_
  have hh := masked_action (K:=Fan.Request.limit z) (p:=groupBits z) (r:=localBits z) hj L R v
  dsimp only at hh
  exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Body
section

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
    Real.exp (-s*L) + Real.exp (-s*L) + Real.exp (-s*L) ≤ Real.exp (-(s-1)*L) := by
  rw [show -(s-1)*L = (-s)*L+L by ring,Real.exp_add]
  have hh := Real.add_one_le_exp (L:ℝ)
  have h' : 3 ≤ Real.exp (L:ℝ) := le_trans (by have h : (240:ℝ) ≤ L := (by exact_mod_cast hL); linarith) hh
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left h' (Real.exp_pos (-s*L)).le)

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
      Real.exp (-(Request.target A a-1)*Fan.Request.level z) := by
  intro y Y B
  have hr' := cap_price (z:=z) he ha hA H.1 hD
  have hs' := clocked_bound (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist x hd hk hl hn hx h o u hu
  let J := fun v => ∑ j : Fin dist.n, inlet A C a dual M z t he (u j) L R dist v j
  let δ := Real.exp (-(Request.target A a)*Fan.Request.level z)
  have hcap (v : States k l (2^groupBits z) (2^localBits z)) (hn' : ‖v‖ = 1) :
      ‖run V (B v) - ReachPad (extra A C a dual M z w) (J v)‖ ≤ δ :=
    by
      have hh := hv v
      rw [hn',mul_one] at hh
      unfold B J δ
      with_reducible exact hh.trans hr'
  have hy : ‖Y x‖ = 1 := (VacuumGrid.target_norm dual y x).trans hn
  unfold B fresh pulseBody
  refine le_trans ?_ (relax_three H.1)
  with_reducible refine (two_caps (extra A C a dual M z w) V (clocked A C a dual M Q z h.val o.val)
    (bare A C a dual M z t L R x) (bare A C a dual M z t L R (Y x)) (J x) (J (Y x)) ?_ ?_ ?_)
  · unfold B fresh at hcap
    with_reducible exact hcap x hn
  · unfold B fresh at hcap
    with_reducible exact hcap (Y x) hy
  unfold J Y VacuumGrid.target y
  with_reducible exact hs'

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Route Request
section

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
    Request.limit z ≤ 2^depth A a z ∧ OriginalAlphabet.ClockLift.Request.capacity z ≤ 2^depth A a z := by
  have hl : 1 ≤ (Request.level z:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 240).trans hL)
  have ht := (DigitalPulse.Arithmetic.bits_control (rate_pos ha hA) (PulseSlot.callFactor_two ha) hl).2.1
  rw [digit_count A a z] at ht
  have hi : a ≤ PulseSlot.callFactor a := by
    unfold PulseSlot.callFactor
    linarith [Nat.cast_nonneg (α:=ℝ) (degree countPower)]
  have hk := hK.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (Request.level z))))
  have hb := capacity_le z hL ha hD
  constructor
  · exact_mod_cast hk.trans ht
  · exact_mod_cast hb.trans ht

def addressDepth (A a : ℝ) (z : ℕ) :=
  depth A a z + Request.level z * countPower + designCoefficient a * Request.level z

theorem slots_le (hL : 240 ≤ Request.level z)
    (ha : (power countPower:ℝ) ≤ a)
    (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hk : Request.limit z ≤ 2^depth A a z) :
    Request.slots z ≤ 2^addressDepth A a z := by
  have he : Request.exponent z ≤ designCoefficient a * Request.level z := word_bound hL ha hD
  unfold Request.slots addressDepth
  split
  · have ht := (PaddedPhysical.schedule_budget hL false 0).1
    rw [OriginalAlphabet.PulseAddress.count] at ht
    have hc : Request.level z ^ countPower ≤ 2^(Request.level z * countPower) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    rw [Nat.mul_comm _ (Request.limit z)]
    refine (Nat.mul_le_mul hk (ht.trans hc)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  · unfold Moments.groupCount
    exact Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans
      (he.trans (Nat.le_add_left _ _)))

def registerRule (A a : ℝ) : Polynomial ℕ :=
  4 * (Polynomial.C (slope (OriginalAlphabet.Tape.inner A) a) * X +
    X * Polynomial.C countPower + Polynomial.C (designCoefficient a) * X + 1)

theorem register_eval (A a : ℝ) (z : ℕ) :
    (registerRule A a).eval (Request.level z) = 4 * (addressDepth A a z + 1) := by
  simp only [registerRule,addressDepth,eval_add,eval_mul,eval_ofNat,eval_C,eval_X,eval_one]
  rfl

theorem addresses_le (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    let R₀ := 4*(addressDepth A a z + 1)
    widthN (Request.limit z + Request.slots z*(OriginalAlphabet.ClockLift.Request.capacity z)^2) ≤ R₀ ∧
    groupBits z+2 ≤ R₀ ∧ localBits z+1 ≤ R₀ ∧ ticks (depth A a z) ≤ R₀ ∧
    workspace A a z ≤ (OriginalAlphabet.ClockLift.Request.capacity z)^2*deviceFee R₀ := by
  intro R₀
  obtain ⟨hk,hb⟩ := magnitude hA ha hL hD hK
  have hd : depth A a z ≤ addressDepth A a z :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have ht := word_bound hL ha hD
  rw [bit_sum z] at ht
  have hm := device_cost (cap z) (precision_positive A a z) hb (R:=R₀) (by unfold R₀; omega)
  have hi : groupBits z + localBits z ≤ addressDepth A a z :=
    ht.trans (Nat.le_add_left _ _)
  refine ⟨addresses (hk.trans hp) (slots_le hL ha hD hk) (hb.trans hp),?_,?_,?_,hm⟩ <;>
    simp only [R₀,ticks] <;> omega

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Parity Uniform
section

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

theorem size_binary : Fast dimension := by
  rw [show dimension = fun z => 2^Fan.Request.exponent z from funext dimension_eq]
  exact WalkPrinter.power_fast (fast_const 2) exponent_small

theorem fields_binary (hz : Fast Z) (hj : Fast J) :
    Fast (fun i => Threshold.Parity.key (fieldAt (Z i) (J i))) :=
  pair_nat (pair_nat (limit_fast.comp hz) (limit_fast.comp hz))
    (pair_nat ((fadd (fadd Rack.group_fast Rack.local_fast) (fast_const 1)).comp hz)
      (fadd (fmul (fast_const 2) (size_binary.comp hz)) hj))

theorem raw_fast : Fast rawWidth :=
  fmul (fadd limit_fast limit_fast)
    (fadd (fadd (fadd Rack.group_fast Rack.local_fast) (fast_const 1)) (fast_const 1))

theorem field_uniform (hz : Fast Z) (hj : Fast J) :
    Uniform parameters (fun i => rawWidth (Z i))
      (fun i => PulseSlot.Variable.Physical.phase (groupBits (Z i)) (localBits (Z i))
        (Fan.Request.limit (Z i)) (J i)) := by
  let d := fun i => fieldAt (Z i) (J i)
  let f := fun s => unsigned (Threshold.Parity.key (d (TMParse.number s))) ++ TMParse.rest s
  have hf : Poly f := cat
    (fast_unsigned.comp ((fields_binary hz hj).comp TMParse.number_fast)) TMParse.rest_fast
  refine uniform_pullback Threshold.Parity.uniform d parameters f hf ?_
  intro x r
  unfold f Threshold.Parity.parameters
  rw [SmallEraseTM.query_eq,TMParse.number_unsigned,TMParse.rest_unsigned,Retained.Printer.request]
  rfl

theorem onWords_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) (hz : Fast Z)
    {F : ∀ i, Circuit (rawWidth (Z i))} (hf : Uniform parameters _ F) :
    Uniform parameters (fun i => widthPlus A C a dual M (Z i) (W (Z i)))
      (fun i => onWords A C a dual M (Z i) (W (Z i)) (F i)) := by
  have hi := (initial_fast limit_fast Rack.group_fast Rack.local_fast).comp hz
  have h₁ := PulseSlot.Variable.Physical.extend_uniform hi (fun i => wordRoom (Z i)) hf
  have hu := spectator_fast A C a dual hm
  have h₂ := SmallEraseTM.uniform_flat h₁ (fun i => spectator A C a dual M (Z i))
    (fadd hi (hu.comp hz))
  have h₃ := PulseSlot.Variable.Physical.extend_uniform ((extent_fast A C a dual hu).comp hz)
    (fun i => blank_room A C a dual M (Z i)) h₂
  exact PulseSlot.Variable.Physical.extend_uniform ((widthPlus_fast A C a dual hm hw).comp hz)
    (fun i => extra A C a dual M (Z i) (W (Z i))) h₃

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Route Volume
section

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
    (volumeTerm p t).eval L = 1 + (2 + L^p) * (2 * L^t)^2 := by
  simp only [volumeTerm,eval_one,eval_add,eval_mul,eval_ofNat,eval_X,eval_pow]

abbrev volumeRule := volumeTerm countPower (degree countPower)

theorem volume_eval (L : ℕ) :
    volumeRule.eval L = 1 + (2 + L^countPower) * (2 * L^(degree countPower))^2 :=
  volumeTerm_eval countPower (degree countPower) L

theorem squares (s g y : ℕ) : g*(2*s*y)^2 = g*s^2*(2*y)^2 := by ring

theorem volume_ineq {s g r L : ℕ} (h : g*r^2 ≤ (2+s)*K) (hs : s ≤ L^countPower) :
    K + g * (2*r*L^(degree countPower))^2 ≤ K * volumeRule.eval L := by
  rw [volume_eval,Nat.mul_add,Nat.mul_one]
  refine Nat.add_le_add_left ?_ K
  calc
    _ = g*r^2 * (2 * L^(degree countPower))^2 := squares r g _
    _ ≤ ((2+L^countPower)*K) * (2 * L^(degree countPower))^2 :=
      Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hs _)))
    _ = _ := by rw [Nat.mul_comm _ K, Nat.mul_assoc]

theorem volume_bound (hL : 240 ≤ Request.level z) :
    Request.limit z + Request.slots z * (OriginalAlphabet.ClockLift.Request.capacity z)^2 ≤
      Request.limit z * volumeRule.eval (Request.level z) := by
  have ht := (PaddedPhysical.schedule_budget hL false 0).1
  rw [OriginalAlphabet.PulseAddress.count] at ht
  have h : Request.slots z * (rank z)^2 ≤
      (2+OriginalAlphabet.PulseAddress.total (Request.level z))*Request.limit z := by
    rw [slot_eq]
    exact allocation _ _ _
  exact volume_ineq h ht

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Tape
section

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
    Provides Q z := by
  obtain ⟨θ,hθ,hf,_⟩ := h.2
  have hs := OriginalAlphabet.Select.controls (x:=Fan.Request.input z)
    (A:=A) (C:=C) (a:=u) (dual:=dual) hθ
  exact ⟨θ,hf,Commands.records hs,hs⟩

theorem supplier (A C u : ℝ) (dual : Bool) :
    ∃ Q : Tape.Loader A C u dual, Uniform GridPrinter.Request.parameters _ Q ∧
      ∀ z, 240 ≤ (Fan.Request.input z).2.2.1 → 1 ≤ Fan.Request.dim z →
        Provides Q z ∧
        Tape.Runs A C u dual (Fan.Request.input z) (Q (Fan.Request.input z)) := by
  obtain ⟨Q,hq,h⟩ := Tape.loaded A C u dual
  exact ⟨Q,hq,fun z hL hd => ⟨provides (h _ hL hd), h _ hL hd⟩⟩

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Budget
section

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
      (Print.sampler A C u dual hu z).length + (Print.gaussian A u T Z z).length :=
  joint_length _ _ _ _

def price (A u : ℝ) (P : Polynomial ℕ) :=
  Print.samplerRule u + Print.overhead A u P

theorem add_budget {e f g h i j : ℕ} (hu : e+f+f ≤ i) (hv : g+h+h ≤ j) :
    e+g+(f+h)+(f+h) ≤ i+j := by omega

attribute [local irreducible] Print.samplerRule Print.overhead Print.seedRule Fan.Request.limit Fan.Request.level

theorem two_costs {p n d m j : ℕ} {P Q : Polynomial ℕ}
    (U : Circuit p) (V : Circuit n) (W : Circuit d)
    (h : W.length = U.length + V.length)
    (x y : ℕ)
    (hu : x + U.length + (dagger U).length ≤ m * P.eval j)
    (hv : y + V.length + (dagger V).length ≤ m * Q.eval j) :
    x+y+W.length+(dagger W).length ≤ m * (P + Q).eval j := by
  rw [dagger_cost,h,Polynomial.eval_add,Nat.mul_add]
  rw [dagger_cost] at hu hv
  exact add_budget hu hv

theorem paid (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (ha : (HaarFinalParam.power countPower:ℝ) ≤ u)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (u*Fan.Request.level z))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let V := entrance A C u dual hu T Z z
    Masked.total (Fan.Request.limit z) (groupBits z) (localBits z) + memory u z +
        Print.width A u T z + V.length + (dagger V).length ≤
      Fan.Request.limit z * (price A u P).eval (Fan.Request.level z) := by
  intro V
  have hs := Print.sampler_budget A C u dual hu z hL ha hd
  have hg := Print.budget A u hb z hL
  exact two_costs _ _ V (gate_count (Z:=Z) A C u dual hu z) _ _ hs hg

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Original Alphabet Active Keys Switched
section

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
      (fun i => switch A C a dual M (Z i) (W (Z i)) (J (Z i)) (flipped dual (Z i) (O i))) := by
  have hf : Fast (fun i => flipped dual (Z i) (O i)) := by
    cases dual
    · exact fast_const false
    exact PulseAddress.Outer.fast_switch (Fan.Request.level_fast.comp hz) ho
  have ht := onWords_uniform A C a dual hm hw hz (field_uniform hz (hj.comp hz))
  exact PulseAddress.guard_uniform hf ((widthPlus_fast A C a dual hm hw).comp hz) ht

theorem switched_uniform (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hv : Uniform parameters _ V)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => widthPlus A C a dual M (Z i) (W (Z i)))
      (fun i => switched A C a dual M Q (Z i) (W (Z i)) (J (Z i)) (V (Z i)) (H i) (O i)) :=
  uniform_close (switch_uniform A C a dual hm hw hj hz ho)
    (pulseBody_uniform hm hw hq hv hz hh ho)

theorem closed_norm {n : ℕ} (F U : Circuit n) (x y : Space n) :
    ‖run (Interlock.close F U) x-y‖ = ‖run U (run F x)-run F y‖ := by
  rw [Interlock.close,run_append,run_append,run_dagger,
    ← LinearIsometryEquiv.norm_map (run F) (_-_),map_sub,LinearIsometryEquiv.apply_symm_apply]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Route Budget
section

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
    s ≤ W*(P * spaceFee Q).eval L := by
  rw [eval_mul,spaceFee_eval,hx,← Nat.mul_assoc]
  exact hs.trans (Nat.mul_le_mul_right _ hV)

theorem work_budget (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    workWidth A a z ≤ Request.limit z * (volumeRule * spaceFee (registerRule A a)).eval (Request.level z) := by
  obtain ⟨h,hp,hw,ht,hN⟩ := addresses_le hA ha hL hD hK
  have hb : 2*2^localBits z ≤ OriginalAlphabet.ClockLift.Request.capacity z :=
    OriginalAlphabet.ClockLift.Request.room z hL
  have hs := space_bound (K:=Request.limit z) (p:=groupBits z) (w:=localBits z) (Nat.succ_pos _) (slots_pos z) hb
    (rounds_pos z) h hp hw (precision_positive A a z) ht hN
  exact product_fee (Request.level z) volumeRule (registerRule A a) hs
    (volume_bound hL) (register_eval A a z)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Reflection
section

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
      B ((pulseFlow k l hj).P (PulseAddress.Outer.label f) y x)‖ ≤ δ := by
  rw [closed_norm,hf,hf,pulse_actual]
  cases f
  · rw [if_pos (show PulseAddress.Outer.label false = 0 from rfl)]
    exact hu x hn hx
  rw [if_neg (show PulseAddress.Outer.label true ≠ 0 by decide),if_pos rfl,if_pos rfl,parity_squared]
  exact hu _ ((ContinuousLinearMap.norm_map_of_mem_unitary
    (parity_unitary k l s (inside hj)) x).trans hn) (parity_zero hj x hx)

theorem idle_state {n : ℕ} (x : Space n) : run [] x = x := rfl

theorem switch_fresh (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (f : Bool) (x : States k l (2^groupBits z) (2^localBits z)) :
    let B := fresh A C a dual M z w t L R
    run (switch A C a dual M z w j f) (B x) =
      if f then B (parity k l (dimension z) (inside hj) x) else B x := by
  intro B
  cases f
  · rw [switch,if_neg (by decide : false ≠ true),if_neg (by decide : false ≠ true),idle_state]
  rw [switch,if_pos rfl,if_pos rfl]
  unfold B
  with_reducible exact onWords_action (z:=z) A C a dual M w t L R hj x

def selected (A C : ℝ) (x : Input) (t : ClockInput A C x)
    (h : Fin (All.digits A C (Tape.request x))) :=
  if t (Select.pin (Timed.precision A C x) h.val) then All.inputTime h else 0

theorem angle_true (t : ClockInput A C (Fan.Request.input z))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a true (Tape.request (Fan.Request.input z)))) :
    Select.chosenTime A C a true (Fan.Request.input z) t h o =
      PulseAddress.Outer.time (Fan.Request.level z) (Tape.outer A a+1) (a+1)
        (selected A C (Fan.Request.input z) t h) o.val := by
  unfold Select.chosenTime All.angle selected
  split
  · rfl
  simp [PulseAddress.Outer.time]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Total
section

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
    v + (s+t) + (s+t) ≤ K * (P+Q+R).eval L := by
  rw [eval_add,eval_add,Nat.mul_add,Nat.mul_add]
  omega

theorem tape_width (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    widthPlus A C a dual (memory a) z (extra A a T z) =
      topWidth A C a dual z + workWidth A a z + extra A a T z := rfl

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
      overhead A a P).eval (Request.level z) := by
  have h₁ := top_budget A C a dual ha z hk hl hL hu hd hD
  have h₂ := work_budget hA hu hL hD hK
  have h₃ := budget A a hb z hL
  rw [dagger_cost] at h₁
  rw [dagger_cost] at h₃
  unfold width at h₃
  exact add_costs _ _ _ _ _ h₁ h₂ h₃ (tape_width A C a dual T z)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Gate
section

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
      g*(span c+bytes r (2*c)) + g*(span (ticks c)+bytes r (2*c)) := by
  rw [Coherent.fan, ClockLift.board, ClockLift.length, OriginalAlphabet.Fan.cost,
    List.length_nil, Nat.zero_add]

theorem stage_length (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : Fin n) (F : Circuit (N+1)) :
    (Coherent.stage K K (p+1) w b q c (Coherent.fan m (2^w) c hg i) F).length =
      2*(g*(span c + bytes (2^w) (2*c))) + Dispatch.charge K g K (p+1) w b q c +
        g*q*F.length := by
  unfold Coherent.stage Dispatch.charge
  rw [OriginalAlphabet.Window.count_gates,ClockLift.Cell.price,fan_length]
  simp only [Dispatch.face, Nat.add_assoc]
  omega

theorem route_length (side : Bool) (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : Fin n)
    (F : Circuit (N+1)) :
    (ActiveKeys.route side K p w m b q c hg i F).length ≤
      4*Unpack.used K g (p+1) w + (2*(g*(span c + bytes (2^w) (2*c))) +
        Dispatch.charge K g K (p+1) w b q c + g*q*F.length) := by
  rw [ActiveKeys.route, PulseRoutePlace.relabel_length, ActiveKeys.stream]
  refine (ActiveKeys.shell_price _).trans_eq ?_
  rw [stage_length]

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Branch
section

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
      Real.exp (-(Request.target A a-1)*Fan.Request.level z) := by
  intro r y b B
  unfold switched b
  refine reflected_error hj (PulseAddress.Outer.switch (Fan.Request.level z) o.val) y _
    _ _ B ?_ ?_ x hn hx
  · intro v
    unfold flipped B
    rw [if_pos rfl]
    with_reducible exact switch_fresh (z:=z) A C a true M w t L R hj _ v
  · intro v hn' hx'
    have hh := pulseBody_bound (M:=M) (z:=z) (θ:=θ') hQ hr hs t he L R ha hA H hD hD₁ hC
      dist v hd hk hl hn' hx' h o u hu V hv
    dsimp only [VacuumGrid.target] at hh
    rw [angle_true] at hh
    unfold y r B
    with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Space
section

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
        Print.overhead A u P).eval (Fan.Request.level z) := by
  intro V
  dsimp only [V]
  rw [dagger_cost,gate_count]
  exact Print.total_budget A C u dual hu hA ha z hk hl hL hd hD hK hb

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Print Gate Route
section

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
    g*(span c + bytes (2^w) (2*c)) ≤ (K+g*b^2)*Rates.signals R := by
  have hs : span c ≤ Dispatch.face c := by unfold Dispatch.face span ticks; omega
  refine (Nat.mul_le_mul_left g ((Nat.add_le_add_right hs _).trans
    (Rates.face_le hb hr ht))).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem route_budget (side : Bool) (m : ℕ) (hg : 1 ≤ g) (i : Fin n) (F : Circuit (N+1))
    (hr : 2*2^w ≤ b) (hq : 0 < q) (hc : 0 < c) (h : widthN (K+g*b^2) ≤ R)
    (hp : p+2 ≤ R) (hw : w+1 ≤ R) (ht : ticks c ≤ R) :
    (ActiveKeys.route side K p w m b q c hg i F).length ≤
      (K+g*b^2) * (4*(2*R) + 2*Rates.signals R + Rates.routing R) + g*q*F.length := by
  have hr' : 2^w ≤ b := by omega
  have hb : 0 < b := lt_of_lt_of_le (pow_pos (by decide : 0 < (2:ℕ)) w) hr'
  have hK := (Rates.width_mono (Nat.add_le_add_left (Nat.le_mul_of_pos_left (b^2) hg) K)).trans h
  have h₀ := (Rates.portions K g (b^2) (pow_pos hb 2) h (p:=p+1) hp hw).2
  have h₁ := fan_price (g:=g) (K:=K) hb hr' ht
  have h₂ := (Dispatch.Ma.routeBounded K g K (p+1) hr hq hc).trans
    (Rates.route hg hb hr' hK h hp hw ht)
  refine (route_length side K p w m b q c hg i F).trans ?_
  refine (Nat.add_le_add (Nat.mul_le_mul_left 4 h₀)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 h₁) h₂) _)).trans_eq ?_
  ring

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Contraction
section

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
      u.length * δ := by
  induction u generalizing x with
  | nil =>
    change ‖run [] (B x) - B x‖ ≤ _
    simp only [idle_state,sub_self,norm_zero,List.length_nil,Nat.cast_zero,zero_mul,le_refl]
  | cons i u ih =>
    let b := PulseAddress.Outer.label (f i)
    let v := (pulseFlow k l hj).P b (y i) x
    have he := ih (fun j hj => hu j (List.mem_cons_of_mem i hj)) v
      (((pulseFlow k l _).norm b (y i) x).trans hn) (pulse_zero hj b (y i) x hx)
    rw [transcript,List.map_cons,Duhamel.evolve,Module.End.mul_apply,mul_one,
      List.flatMap_cons,run_append,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (run (u.flatMap U) (B v)) _).trans
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add (hu i List.mem_cons_self x hn hx) he

theorem pulse_range {s n : ℕ} (hj : j ≤ s) (L : ℕ) (P b r : ℝ)
    (U : ℕ → Circuit n) (B : PairSpace k l s → Space n) (δ : ℝ)
    (hu : ∀ i < length L P b, ∀ x, ‖x‖ = 1 → SetZero x →
      ‖run (U i) (B x) - B ((pulseFlow k l hj).P (PulseAddress.Outer.label
        (PulseAddress.Outer.switch L i)) (time L P b r i) x)‖ ≤ δ)
    (x : PairSpace k l s) (hn : ‖x‖ = 1) (hx : SetZero x) :
    ‖run ((List.range (length L P b)).flatMap U) (B x) -
      B (Duhamel.evolve (pulseFlow k l hj) (sequence L P b r) 1 x)‖ ≤
      (sequence L P b r).length * δ := by
  have h := pulse_serial hj (PulseAddress.Outer.switch L) (time L P b r) U B δ
    (List.range (length L P b)) (fun i hi => hu i (List.mem_range.mp hi)) x hn hx
  rw [transcript_eq,List.length_range] at h
  rwa [PulseAddress.Outer.length_eq]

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
      p.length * Real.exp (-(Request.target A a-1)*Fan.Request.level z) := by
  intro r p B
  unfold p digit All.outer
  rw [if_pos rfl]
  unfold Fan.Request.level
  with_reducible refine (pulse_range hj _ _ _ _ _ B _ ?_ x hn hx)
  intro i hi v hn' hx'
  have ho : i < All.outer (Tape.outer A a) a true (Tape.request (Fan.Request.input z)) := hi
  have hb := branch (M:=M) (z:=z) (θ':=θ') hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hk hl hn' hx' h ⟨i,ho⟩ u hu V hv hj
  dsimp only at hb
  unfold B r
  unfold Fan.Request.level at hb
  with_reducible exact hb

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Gate Step
section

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

theorem gateFee_eval (P : Polynomial ℕ) (L : ℕ) : (gateFee P).eval L = gateFee (P.eval L) := by
  unfold gateFee Rates.routing Rates.scratchRate Rates.signals Rates.localCost Rates.indexRate
    Rates.lookup Rates.scan Rates.sorter PulseGrid.loadAllowance PulseGrid.wordAllowance
    PulseGrid.shiftAllowance
  simp [Rates.signals]

theorem rotate_price (w m n g b q c N : ℕ) (u : PulseChoice) (hp : p+2 ≤ R) :
    (ActiveKeys.rotate K p w m n g b q c N u).length ≤ (K+g*b^2)*(R+20) := by
  rw [ActiveKeys.rotate_length]
  have hu : Masked.cost p u.2.1 ≤ R+14 := by unfold Masked.cost; split <;> omega
  calc
    _ ≤ K*(R+14) + (K+K)*3 := Nat.add_le_add_right (Nat.mul_le_mul_left K hu) _
    _ = K*(R+20) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem shift_price (K p m n g q N : ℕ) (u v : Bool) (hr : 2^w ≤ b) (ht : ticks c ≤ R) :
    (ActiveKeys.shift K p w m n g b q c N u v).length ≤ (K+g*b^2)*(4*(R^2+3*R+2)) := by
  rw [ActiveKeys.shift,Dispatch.Coordinate.lift,place_length,← Nat.mul_assoc]
  have h₀ : 2*c ≤ R := by unfold ticks at ht; omega
  have hs : (2*c)^2+3*(2*c)+2 ≤ R^2+3*R+2 := by gcongr
  exact (Dispatch.Coordinate.installed_cost _ _ _ _ _ _ _).trans
    (Nat.mul_le_mul (Rates.modes hr) hs)

theorem step_price (m : ℕ) (hg : 1 ≤ g) (i : Fin n) (u : PulseChoice) (F : Circuit (N+1))
    (hr : 2*2^w ≤ b) (hq : 0 < q) (hc : 0 < c) (h : widthN (K+g*b^2) ≤ R)
    (hp : p+2 ≤ R) (hw : w+1 ≤ R) (ht : ticks c ≤ R) :
    (ActiveKeys.step K p w m b q c hg i u F).length ≤
      (K+g*b^2) * gateFee R + g*q*F.length := by
  have hs := shift_price K p m n g q N false u.2.2.1 (show 2^w ≤ b by omega) ht
  have ht' := rotate_price (K:=K) w m n g b q c N u hp
  have hu := route_budget u.1 m hg i F hr hq hc h hp hw ht
  simp only [ActiveKeys.step, ActiveKeys.pulse, Interlock.close, List.length_append, dagger_cost]
  refine (Nat.add_le_add (Nat.add_le_add hs
    (Nat.add_le_add (Nat.add_le_add ht' hu) ht')) hs).trans_eq ?_
  unfold gateFee
  ring

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Digit Uniform
section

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
    1 ≤ (segment A C a dual M z h o).length := by
  have hl : 0 < Fan.Request.level z := Nat.succ_pos _
  have hr : 1 ≤ Series.repeats A a (Fan.Request.input z) := pow_pos hl _
  have hs : 1 ≤ (slice A C a dual M z h o).length :=
    Nat.le_trans (PulseAddress.Bank.total_pos (L:=Fan.Request.level z) hl)
      (Series.expand_length (fun i => unit A C a dual M z (base A a dual z h o+i)) _
        (fun i => unit_length A C a dual M z (base A a dual z h o+i)))
  exact Nat.le_trans hr (Series.expand_length (fun _ => slice A C a dual M z h o) _ (fun _ => hs))

theorem switched_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) (h o : ℕ) :
    let f := switch A C a dual M z w j (flipped dual z o)
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    let u := segment A C a dual (prefixSize A C a dual) z h o
    (switched A C a dual M Q z w j V h o).length =
      f.length + (V.length + (p.length + u.length + p.length) + V.length) + f.length := by
  unfold switched pulseBody clocked equipped
  refine Interlock.close_length _ _ rfl ?_
  refine Interlock.close_length _ _ rfl ?_
  rw [extend_length]
  exact Interlock.close_length _ _ (load_length _ _ _ _ _ _ _ _ _ _ _ _) (place_length _ _)

theorem switched_min (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) (h o : ℕ) :
    1 ≤ (switched A C a dual M Q z w j V h o).length := by
  rw [switched_length]
  exact Nat.le_trans (segment_min A C a dual (prefixSize A C a dual) z h o)
    ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))))))

theorem digit_uniform (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hv : Uniform parameters _ V)
    (hz : Fast Z) (hh : Fast H) :
    Uniform parameters (fun i => widthPlus A C a dual M (Z i) (W (Z i)))
      (fun i => digit A C a dual M Q (Z i) (W (Z i)) (J (Z i)) (V (Z i)) (H i)) :=
  uniform_range
    (fun i => switched A C a dual M Q (Z i) (W (Z i)) (J (Z i)) (V (Z i)) (H i))
    ((widthPlus_fast A C a dual hm hw).comp hz) ((outer_fast A a dual).comp hz)
    (fun i => Series.expand_length _ _
      (switched_min A C a dual M Q (Z i) (W (Z i)) (J (Z i)) (V (Z i)) (H i)))
    (switched_uniform hm hw hj hq hv (hz.comp TMPair.unpair.fst) (hh.comp TMPair.unpair.fst)
      TMPair.unpair.snd)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Channel
section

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
    (x y : States k l (2^p) (2^r)) : ‖registerPair L R x-registerPair L R y‖ = ‖x-y‖ := by
  change ‖padData L R x-padData L R y‖ = _
  rw [← map_sub,LinearIsometry.norm_map]

theorem dist_map {n b : ℕ} (U : Space n →ₗᵢ[ℂ] Space b) (x y : Space n) :
    ‖U x-U y‖ = ‖x-y‖ := by rw [← map_sub,LinearIsometry.norm_map]

theorem fresh_dist (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (x y : States k l (2^groupBits z) (2^localBits z)) :
    ‖fresh A C a dual M z w t L R x - fresh A C a dual M z w t L R y‖ = ‖x-y‖ := by
  unfold fresh bare
  rw [← map_sub,LinearIsometry.norm_map,← map_sub,LinearIsometry.norm_map]
  refine Eq.trans (dist_map (ShuffleLift.slot (flat
    (Masked.total (Fan.Request.limit z) (groupBits z) (localBits z)) (spectator A C a dual M z))
    (join (zeros (M z)) (clockReady A C a dual (Fan.Request.input z) t))) _ _) ?_
  exact (dist_map (Masked.loaded _ _ _) _ _).trans (register_distance L R x y)

def angleAt (A C : ℝ) (x : Input) (t : ClockInput A C x)
    (h : Fin (All.digits A C (Tape.request x))) :=
  if t (Select.pin (Timed.precision A C x) h.val) then weights (All.p A C (Tape.request x)) h else 0

theorem angleAt_le (A C : ℝ) (x : Input) (t : ClockInput A C x)
    (h : Fin (All.digits A C (Tape.request x))) : |angleAt A C x t h| ≤ 1 := by
  unfold angleAt
  split
  · exact bounded _ _
  norm_num

theorem selected_eq (A C : ℝ) (z : ℕ) (t : ClockInput A C (Fan.Request.input z))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z)))) :
    selected A C (Fan.Request.input z) t h =
      angleAt A C (Fan.Request.input z) t h * (dimension z:ℝ) / Fan.Request.dim z := by
  rw [dimension_eq,selected,angleAt,All.inputTime,requested_dim]
  split
  · rfl
  rw [zero_mul,zero_div]

theorem target_eq (A a : ℝ) : Request.target A a - 1 = Tape.outer A a + 1 + 1 := by
  change PulseAddress.accuracy (Tape.inner A) a - 1 = _
  rw [← (Tape.accurate A a).2]
  ring

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Print Gate Budget
section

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
    s ≤ W*(P * gateFee Q).eval L + f := by
  rw [eval_mul,gateFee_eval,hx,← Nat.mul_assoc]
  exact hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hV) _)

theorem unit_budget (C : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    (ActiveKeys.unit A C a dual M z i).length ≤
      Request.limit z * (volumeRule * gateFee (registerRule A a)).eval (Request.level z) +
      (Request.slots z * ClockLift.Request.rounds z) * (trigger (ClockLift.Device.gates A a z)).length := by
  obtain ⟨h,hp,hw,ht,_⟩ := addresses_le hA ha hL hD hK
  have hb : 2*2^localBits z ≤ OriginalAlphabet.ClockLift.Request.capacity z :=
    OriginalAlphabet.ClockLift.Request.room z hL
  have hs := step_price (p:=groupBits z) (M z) (slots_pos z)
    (ClockLift.Series.atTime A C a dual (Request.input z) i)
    (ClockLift.Series.label A C a dual (Request.input z) i) (trigger (ClockLift.Device.gates A a z))
    hb (ClockLift.Request.rounds_pos z) (precision_positive A a z) h hp hw ht
  exact product_gate (Request.level z) volumeRule (registerRule A a) hs
    (volume_bound hL) (register_eval A a z)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Original Alphabet Active Keys Digital
section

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
    1 ≤ (digit A C a dual M Q z w j V h).length := by
  have ho := All.stride_pos (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))
  rw [All.stride_eq] at ho
  have hh := Nat.pos_of_mul_pos_right ho
  exact Nat.le_trans hh (Series.expand_length _ _ (switched_min A C a dual M Q z w j V h))

theorem digital_uniform (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hv : Uniform parameters _ V) :
    let U := fun z => digital A C a dual M Q z (W z) (J z) (V z)
    let N := fun z => widthPlus A C a dual M z (W z)
    Fast N ∧ Uniform parameters N U ∧ Uniform parameters N (fun z => dagger (U z)) := by
  intro U N
  have hn := widthPlus_fast A C a dual hm hw
  have hU := uniform_range
    (fun z => digit A C a dual M Q z (W z) (J z) (V z)) hn
    ((All.digits_fast A C).comp (Tape.request_fast.comp input_fast))
    (fun z => Series.expand_length _ _ (digit_min A C a dual M Q z (W z) (J z) (V z)))
    (digit_uniform hm hw hj hq hv TMPair.unpair.fst TMPair.unpair.snd)
  exact ⟨hn,hU,TMAdjoint.uniform_dagger hU⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Accumulate
section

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
    ‖run (u.flatMap U) (B x) - B (evolution k l j d dual (u.map y).sum x)‖ ≤ u.length*δ := by
  induction u generalizing x with
  | nil => simp only [List.flatMap_nil,List.map_nil,List.sum_nil,OriginalAlphabet.Retained.evolution_zero,idle_state,
      sub_self,norm_zero,List.length_nil,Nat.cast_zero,zero_mul,le_refl]
  | cons i u ih =>
    let v := evolution k l j d dual (y i) x
    have he := ih v ((evolution_norm dual _ x).trans hn)
    rw [List.map_cons,List.sum_cons,add_comm (y i),OriginalAlphabet.Retained.evolution_add,List.flatMap_cons,run_append]
    conv_rhs => rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (run (u.flatMap U) (B v)) _).trans
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add (hu i x hn) he

theorem accumulate_range {n d m : ℕ} (dual : Bool)
    (U : ℕ → Circuit n) (B : State k l j d → Space n) (y : Fin m → ℝ) (δ : ℝ)
    (hu : ∀ i x, ‖x‖ = 1 → ‖run (U i.val) (B x) - B (evolution k l j d dual (y i) x)‖ ≤ δ)
    (x : State k l j d) (hn : ‖x‖ = 1) :
    ‖run ((List.range m).flatMap U) (B x) - B (evolution k l j d dual (∑ i, y i) x)‖ ≤ m*δ := by
  have h := accumulate dual (fun i : Fin m => U i.val) B y δ hu (List.finRange m) x hn
  have hr : (List.finRange m).map Fin.val = List.range m := by apply List.ext_getElem <;> simp
  rw [← hr,List.flatMap_map,Fin.sum_univ_def]
  rw [List.length_finRange] at h
  exact h

theorem read_angles (A C : ℝ) (ρ : Input) (hL : 1 ≤ ρ.2.2.1) (t : ClockInput A C ρ) :
    ∑ i, angleAt A C ρ t i = PulseSlot.Signed.decode (Timed.precision A C ρ) t := by
  have hp : All.p A C (Tape.request ρ) = Timed.precision A C ρ := Tape.sync A C hL
  unfold angleAt All.digits
  rw [hp]
  simp only [Select.pin_eq,PulseSlot.Signed.decode]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Restricted
section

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
      Real.exp (-P*L) := by
  obtain ⟨hm,_,hb⟩ := contraction_program hj hL hd hs hs' hy (bill_exponent hn) x hx
  let p := sequence L (P+1) (a+1) y
  apply (norm_sub_le_norm_sub_add_norm_sub _ (B (Duhamel.evolve (pulseFlow k l hj) p 1 x)) _).trans
  rw [hB]
  exact (add_le_add hu hb).trans (error_sum hL hn hm)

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
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by
  intro y B
  have hs' : (dimension z:ℝ) ≤ Real.exp ((a+1)*Fan.Request.level z) := by
    rw [dimension_eq]
    exact (HaarFinalParam.padded_size H.1 ha hD).2.2
  have hy : |y| ≤ (dimension z:ℝ)/Fan.Request.dim z := by
    rw [show y = _ from selected_eq A C z t h]
    exact PaddedTime.rescale (angleAt_le A C (Fan.Request.input z) t h) _ _
  have heq : dimension z = 2^bits (Fan.Request.level z) countPower (Fan.Request.dim z) :=
    dimension_eq z
  have hL : 240 ≤ Fan.Request.level z := H.1
  with_reducible refine (restricted_cost (s:=dimension z) (k:=k) (l:=l) (a:=a)
    hj (Tape.outer A a) hL hD₁ heq hs' hb y hy
    (digit A C a true M F z w j V h.val) B ?_ x hn ?_)
  · unfold B
    with_reducible exact fresh_dist (z:=z) A C a true M w t L R
  have hh := contraction (M:=M) (z:=z) (θ':=θ') hQ hr hs t he L R ha hA H hD hD₁ hC
    dist x hd hk hl hn hx h u hu V hv hj
  rw [target_eq] at hh
  unfold y B
  with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Swap
section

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
    Interlock.close [] U = U := by
  rw [Interlock.close,List.nil_append,show dagger ([] : Circuit n) = [] from rfl,
    List.append_nil]

theorem digit_false (A C a : ℝ) (M : ℕ → ℕ) (F : Tape.Loader A C a false)
    (z w j : ℕ) (V : Circuit (widthPlus A C a false M z w)) (h : ℕ) :
    digit A C a false M F z w j V h = pulseBody A C a false M F z w V h 0 := by
  rw [digit,All.outer,if_neg (by decide : false ≠ true),show List.range 1 = [0] from rfl,
    List.flatMap_singleton,switched,switch,flipped,if_neg (by decide : false ≠ true),
    if_neg (by decide : false ≠ true),straight]

theorem relax_two (P : ℝ) (n : ℕ) :
    Real.exp (-(P+1+1)*n) ≤ Real.exp (-P*n) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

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
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by
  intro y B
  let o : Fin (All.outer (Tape.outer A a) a false (Tape.request (Fan.Request.input z))) :=
    ⟨0, Nat.zero_lt_one⟩
  have hh := pulseBody_bound (M:=M) (z:=z) (θ:=θ') hQ hr hs t he L R ha hA H hD hD₁ hC
    dist x hd hk hl hn hx h o u hu V hv
  have heq : Select.chosenTime A C a false (Fan.Request.input z) t h o = y := by
    unfold y selected Select.chosenTime All.angle
    rw [if_neg (by decide : false ≠ true)]
  dsimp only [VacuumGrid.target] at hh
  rw [target_eq,heq] at hh
  rw [digit_false,restricted,if_neg (by decide : false ≠ true)]
  unfold B
  refine le_trans ?_ (relax_two (Tape.outer A a) (Fan.Request.level z))
  with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Counters
section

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
      (callsPerSegment A a z) := by
  unfold switched pulseBody clocked equipped Interlock.close extendCircuit
  exact both_sides _ (both_sides _ (.atWires _ (both_sides _ (.atWires _
    (segment_trace A C a dual (prefixSize A C a dual) z h o)))))

theorem digital_trace (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) :
    let D := digital A C a dual M Q z w j V
    let T := trigger (gates A a z)
    let n := invocations A C a dual z
    Trace T D n ∧ Trace (dagger T) (dagger D) n := by
  intro D T n
  have hh : Trace T D n :=
    Series.trace_range (D:=digit A C a dual M Q z w j V)
      (fun h => Series.trace_range (D:=switched A C a dual M Q z w j V h)
        (turned_trace A C a dual M Q z w j V h) _) _
  exact ⟨hh,inverted hh⟩

private theorem move_pair (m b c d : ℕ) :
    m+(b+(c+d+c)+b)+m = 2*m + 2*b + 2*c + d := by ring

theorem switched_count (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) (h o : ℕ) :
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    let u := segment A C a dual (prefixSize A C a dual) z h o
    let f := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    (switched A C a dual M Q z w j V h o).length =
      2*(if flipped dual z o then f.length else 0) + 2*V.length + 2*p.length + u.length := by
  intro p u f
  rw [switched_length,switch]
  unfold p u
  split
  · rw [onWords_length A C a dual M z w f]
    exact move_pair f.length V.length p.length u.length
  rw [List.length_nil]
  ring

theorem printed_size {n : ℕ} (D : ℕ → Circuit n) (s : ℕ) :
    ((List.range s).flatMap D).length = ∑ i ∈ Finset.range s, (D i).length := by
  induction s with
  | zero => simp
  | succ s ih => rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.length_append,ih,Finset.sum_range_succ]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Digit Step
section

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
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by
  cases dual
  · with_reducible exact (false_digit (M:=M) (z:=z) (θ':=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
      dist x hd hk hl hn hx h u hu V hv hj)
  · with_reducible exact (true_digit (M:=M) (z:=z) (θ':=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
      dist x hd hk hl hn hx h u hu V hv hj hb)

def encoded (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x : State k l j (Fan.Request.dim z)) :=
  fresh A C a dual M z w t L R (pad k l (inside hj) hw x)

theorem counts (ha : (power countPower:ℝ) ≤ a) (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) (hj : j ≤ Fan.Request.dim z)
    (L : Sector z k) (R : Sector z l) (v : State k l j (Fan.Request.dim z)) (hn : ‖v‖ = 1) :
    k ≤ dimension z * 2^localBits z ∧ l ≤ dimension z * 2^localBits z := by
  have h := (chosen_regime (K:=Fan.Request.limit z) hL ha hD
    (rfl : 2^groupBits z = Moments.groupCount (Fan.Request.limit z) (Fan.Request.exponent z))
    (rfl : 2^localBits z = Moments.groupSize (Fan.Request.limit z) (Fan.Request.exponent z))).2.2
  have hs := lengths v (by intro e; rw [e,norm_zero] at hn; exact zero_ne_one hn)
  exact ⟨h _ _ hj L.le hs.1,h _ _ hj R.le hs.2⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Count
section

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
          (unit A C a dual (prefixSize A C a dual) z (base A a dual z h o+i)).length) := by
  intro x p b H O
  rw [digital,printed_size]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [digit,printed_size]
  refine Finset.sum_congr rfl ?_
  intro o _
  rw [switched_count,segment,printed_size,Finset.sum_const,Finset.card_range,smul_eq_mul,
    slice,printed_size]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Encoded
section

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
    {x y : E} (he : x = y) (h : ‖u-B x‖ ≤ δ) : ‖u-B y‖ ≤ δ :=
  he ▸ h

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
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by
  intro B y
  let i := hj.trans hw
  let v := pad k l (inside i) hw x
  have hv' : ‖v‖ = 1 := (pad_norm (inside i) hw x).trans hn
  have hx : SetZero v := pad_setZero i hw x
  obtain ⟨hk,hl⟩ := counts (z:=z) ha H.1 hD hj L R x hn
  have hh := digit_step (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hk hl hv' hx h u hu V hv i hb
  dsimp only at hh
  rw [selected_eq] at hh
  have heq := exact_evolution i hw (hD₁.trans hw) dual (Fan.Request.dim z) y x
  unfold v at hh
  unfold B encoded OriginalAlphabet.Retained.evolution
  let D := fresh A C a dual M z w t L R
  have hg := change_target D (run (digit A C a dual M Q z w j V h.val) (D (pad k l (inside i) hw x)))
    heq (δ:=Real.exp (-(Tape.outer A a)*Fan.Request.level z))
    (by unfold D y; with_reducible exact hh)
  unfold D i at hg
  with_reducible exact hg

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Decode
section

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
    1 ≤ ρ.2.2.1 ∧ All.L (Tape.request ρ) = ρ.2.2.1 := by
  rcases ρ with ⟨k,l,L,d,j⟩
  simp only [All.L,All.off,Tape.request,GridPrinter.Request.parse_key] at *
  omega

theorem digital_loss (A C a : ℝ) (ρ : Input)
    (hL : 240 ≤ All.L (Tape.request ρ)) (hp : coefficient A C+1 ≤ All.L (Tape.request ρ)) :
    (All.digits A C (Tape.request ρ):ℝ) *
      Real.exp (-(Tape.outer A a)*All.L (Tape.request ρ)) ≤ Real.exp (-A*All.L (Tape.request ρ)) := by
  obtain ⟨h₁,hh⟩ := request_level ρ hL
  rw [hh] at hp hL ⊢
  have hpi := Timed.precision_le (x:=ρ) h₁ hp
  have hd : All.digits A C (Tape.request ρ) = Timed.precision A C ρ + 3 :=
    congrArg (fun n => n+1+2) (Tape.sync A C h₁)
  rw [hd]
  refine le_trans ?_ (PulseSlot.Signed.digits hL hpi A)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Tape.accurate A a).1)
      (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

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
      B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤ Real.exp (-A*Fan.Request.level z) := by
  intro B y
  have hh := (request_level (Fan.Request.input z) H.1).1
  have hd' := digital_loss A C a (Fan.Request.input z) H.1 hp
  have heq := read_angles A C (Fan.Request.input z) hh t
  rw [PulseSlot.Signed.decoded _ ht] at heq
  unfold y digital
  rw [← heq]
  refine le_trans ?_ hd'
  with_reducible refine (accumulate_range dual (digit A C a dual M Q z w j V)
    B (angleAt A C (Fan.Request.input z) t) _ ?_ x hn)
  intro h v hn'
  have ha' := encoded_digit (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hn' h u hu V hv hj hw hb
  unfold B
  unfold Fan.Request.level at ha'
  with_reducible exact ha'

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
