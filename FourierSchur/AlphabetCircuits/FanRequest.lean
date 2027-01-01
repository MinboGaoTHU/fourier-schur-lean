import FourierSchur.AlphabetCircuits.Port
import FourierSchur.PulseGeneration.MatrixOutside
import FourierSchur.PulseGeneration.Trace
import FourierSchur.PulseGeneration.GuardBank
import FourierSchur.PulseGeneration.MatrixCell
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.AlphabetCircuits.ScheduleCutoff
import FourierSchur.SparsePulses.BridgeTrajectory

-- Original Alphabet Fan Request
section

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
    input (ask x K₀ i) = x ∧ limit (ask x K₀ i) = K₀+1 ∧ (ask x K₀ i).unpair.2 = i := by
  simp only [ask,input,limit,Nat.unpair_pair,parse_key,and_self]

theorem slots_pos (z : ℕ) : 1 ≤ slots z := by
  unfold slots
  split
  · exact Nat.mul_pos (total_pos (Nat.succ_pos _)) (Nat.succ_pos _)
  unfold Moments.groupCount
  exact Nat.one_le_pow _ _ (by decide)

theorem input_fast : Fast input :=
  parse_fast.comp (TMPair.unpair.comp TMPair.unpair.fst).fst

theorem limit_fast : Fast limit :=
  fadd (TMPair.unpair.comp TMPair.unpair.fst).snd (fast_const 1)

theorem level_fast : Fast level := All.L_fast.comp (Tape.request_fast.comp input_fast)

theorem exponent_small : A2TM.Small exponent :=
  small_width level_fast input_fast.snd.snd.snd.fst

theorem rank_fast : Fast rank := fast_rank limit_fast exponent_small

theorem allocate_fast {K t b : ℕ → ℕ} (hk : Fast K) (ht : Fast t) (hb : A2TM.Small b) :
    Fast (fun z => if K z < 2^b z then t z*K z else Moments.groupCount (K z) (b z)) := by
  have h := WalkPrinter.power_fast (fast_const 2) hb
  exact A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (hk.pair h))
    (fmul ht hk) (fast_groups hk hb)

theorem slots_fast : Fast slots :=
  allocate_fast limit_fast (PulseAddress.fast_total.comp level_fast) exponent_small

def count (A C a : ℝ) (dual : Bool) (z : ℕ) := Tape.index A C a dual (input z)
def depth (A a : ℝ) (z : ℕ) := Tape.depth A a (input z)
def bitsPerRow (A a : ℝ) (z : ℕ) := span (depth A a z)
def planesPerRow (A a : ℝ) (z : ℕ) := bytes (rank z) (2 * depth A a z)
def prefixSize (A C a : ℝ) (dual : Bool) (z : ℕ) := Commands.size A C a dual (input z)

theorem count_fast (A C a : ℝ) (dual : Bool) : Fast (count A C a dual) :=
  (Port.index_fast A C a dual).comp input_fast
theorem depth_fast (A a : ℝ) : Fast (depth A a) := (Select.depth_fast A a).comp input_fast
theorem bits_fast (A a : ℝ) : Fast (bitsPerRow A a) := Port.span_fast (depth_fast A a)
theorem planes_fast (A a : ℝ) : Fast (planesPerRow A a) := by
  unfold planesPerRow
  simp only [bytes_eq,sq]
  exact fmul (fast_const 4) (fmul (fmul rank_fast rank_fast) (fmul (fast_const 2) (depth_fast A a)))
theorem prefix_fast (A C a : ℝ) (dual : Bool) : Fast (prefixSize A C a dual) :=
  (Port.cmd_fast A C a dual).comp input_fast

def address (A C a : ℝ) (dual : Bool) (z : ℕ) : Fin (count A C a dual z) :=
  SignalCopy.loc (Port.positive A C a dual (input z)) z.unpair.2

theorem address_fast (A C a : ℝ) (dual : Bool) :
    Fast (fun z => (address A C a dual z).val) := by
  have h := RawShuffle.difference (count_fast A C a dual) (fast_const 1)
  change Fast (fun z : ℕ => min z.unpair.2 (count A C a dual z-1))
  simp only [min_def]
  exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (TMPair.unpair.snd.pair h))
    TMPair.unpair.snd h

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Printer
section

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
    Generation.Uniform parameters (fun z => w (f₀ z)) (fun z => V (f₀ z)) := by
  let f := fun s => unsigned (key (f₀ (TMParse.number s))) ++ TMParse.rest s
  have hf : Poly f := cat (fast_unsigned.comp (PulseAddress.Binary.key_fast.comp
    (hi.comp TMParse.number_fast))) TMParse.rest_fast
  refine uniform_pullback hV f₀ parameters f hf ?_
  intro z p
  unfold f GridPrinter.Request.parameters
  rw [SmallEraseTM.query_eq,TMParse.number_unsigned,TMParse.rest_unsigned,Printer.request]
  rfl

theorem bits_pos (A a : ℝ) (z : ℕ) : 1 ≤ bitsPerRow A a z := by
  unfold bitsPerRow span
  omega

def width (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  size (prefixSize A C a dual z) (count A C a dual z)
    (slots z) (bitsPerRow A a z) (planesPerRow A a z)

def controller (A C a : ℝ) (dual : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) : Circuit (width A C a dual z) :=
  launch (m:=prefixSize A C a dual z) (planesPerRow A a z) (slots_pos z) (bits_pos A a z)
    (address A C a dual z) (V (input z))

theorem controller_uniform {V : ∀ x, Circuit (Port.size A C a dual x)}
    (hv : Generation.Uniform GridPrinter.Request.parameters _ V) :
    Generation.Uniform parameters _ (controller A C a dual V) := by
  exact launch_uniform slots_pos (bits_pos A a) (address A C a dual)
    (prefix_fast A C a dual) (count_fast A C a dual) slots_fast (bits_fast A a)
    (planes_fast A a) (address_fast A C a dual) (V:=fun z => V (input z)) (pull input_fast hv)

theorem controller_length (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    (controller A C a dual V z).length = (V (input z)).length +
      slots z * (bitsPerRow A a z+planesPerRow A a z) :=
  cost (m:=prefixSize A C a dual z) (planesPerRow A a z) (slots_pos z)
    (bits_pos A a z) (address A C a dual z) (V (input z))

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Bound
section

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
    slots z = Moments.slots (limit z) (exponent z) (PulseAddress.total (level z)) := by
  rw [slots,Moments.slots]
  by_cases h : limit z < 2^exponent z
  · rw [if_pos h,if_neg (not_le.mpr h)]
  rw [if_neg h,if_pos (le_of_not_gt h)]

theorem allocation (K p t : ℕ) :
    Moments.slots K p t * (Moments.groupSize K p)^2 ≤ (2+t)*K := by
  rw [Moments.slots]
  split
  next h =>
    rw [sq,← mul_assoc,Moments.group_partition]
    exact (Moments.dense_capacity h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  next h =>
    rw [Moments.sparse_group_size (le_of_not_ge h),one_pow,mul_one]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem raw_price (K p t u : ℕ) :
    Moments.slots K p t * (span u + bytes (Moments.groupSize K p) (2*u)) ≤
      K * ((2+t) * (9*u+6)) := by
  let r := Moments.groupSize K p
  let s := Moments.slots K p t
  have hr : 0 < r := Nat.one_le_pow _ _ (by decide)
  have hs : span u ≤ r^2*(u+6) := by
    rw [show span u = u+6 by unfold span; omega]
    exact Nat.le_mul_of_pos_left _ (pow_pos hr _)
  rw [bytes_eq]
  change s * (span u + 4*(r^2*(2*u))) ≤ _
  calc
      _ ≤ s * (r^2*(u+6) + 4*(r^2*(2*u))) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hs _)
      _ = s * r^2 * (9*u+6) := by ring
      _ ≤ (2+t)*K * (9*u+6) := Nat.mul_le_mul_right _ (allocation K p t)
      _ = _ := by ring

def rule (b : ℕ) : Polynomial ℕ :=
  (2 + X^countPower) * (9 * (Polynomial.C b * X) + 6)

theorem eval_rule (b L : ℕ) :
    (rule b).eval L = (2+L^countPower)*(9*(b*L)+6) := by
  simp only [rule,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_ofNat]

def costPoly (A a : ℝ) := rule (PulseAddress.slope (Tape.inner A) a)

theorem budget (A a : ℝ) (z : ℕ) (hL : 240 ≤ level z) :
    slots z * (bitsPerRow A a z+planesPerRow A a z) ≤ (limit z)*(costPoly A a).eval (level z) := by
  have hs := (PaddedPhysical.schedule_budget hL false 0).1
  rw [PulseAddress.count] at hs
  rw [bitsPerRow,planesPerRow,rank,slot_eq,costPoly,eval_rule]
  exact (raw_price _ _ _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_left hs 2)))

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Word
section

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
      Commands.Records A C a dual x s ∧ delivers A C a dual flip k l hL hj s V := by
  obtain ⟨s,hs,hr,h⟩ := hv
  refine ⟨s,hs,hr,fun t v => ?_⟩
  have hx := (h Unit (fun _ => t) (fun _ => v) (fun _ => 1)).1
  simp only [Fintype.sum_unique,one_smul] at hx
  exact hx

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
      result A C a dual flip hL hj s i t v b := by
  let x := (k,l,L,d,j)
  exact launched hg (by unfold span; omega : 1 ≤ span (Tape.depth A a x)) i V
    (Port.snapshot A C a dual x t s) (planes b) (raw A C a dual hj t v)
    (base A C a dual flip hL hj s t v) (hv t v)

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Fan Price
section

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

theorem level_eq (z : ℕ) (hL : 1 ≤ (input z).2.2.1) : level z = (input z).2.2.1 := by
  unfold level
  generalize input z = x at *
  rcases x with ⟨k,l,L,d,j⟩
  exact Tape.level (k:=k) (l:=l) (d:=d) (j:=j) hL

def polynomial (A a : ℝ) (P : Polynomial ℕ) : Polynomial ℕ :=
  P + 2 * costPoly A a

theorem eval_polynomial (P Q : Polynomial ℕ) (L : ℕ) :
    (P + 2*Q).eval L = P.eval L + 2 * Q.eval L := by
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]

theorem price_sum {K u v w p q : ℕ}
    (h : u+u ≤ K * p) (he : v ≤ K * q) (hw : w = u+v) :
    w+w ≤ K * (p + 2*q) := by
  rw [Nat.mul_add, Nat.mul_left_comm K 2]
  omega

theorem charged {P : Polynomial ℕ} (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ)
    (hL : 240 ≤ (input z).2.2.1)
    (h : (V (input z)).length + (dagger (V (input z))).length ≤
      limit z*P.eval (input z).2.2.1) :
    let W := controller A C a dual V z
    W.length + (dagger W).length ≤ limit z*(polynomial A a P).eval (input z).2.2.1 := by
  dsimp only
  have hl := level_eq z ((by decide : 1 ≤ 240).trans hL)
  have hh := budget A a z (hl.symm ▸ hL)
  rw [hl] at hh
  rw [dagger_cost] at h ⊢
  unfold polynomial
  rw [eval_polynomial]
  have h₀ := controller_length (A:=A) (C:=C) (a:=a) (dual:=dual) V z
  have e := price_sum h hh h₀
  exact e

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Run
section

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
    Delivered A C a dual flip k l hL hj i g r κ (gate A C a dual (k,l,L,d,j) hg r κ i V) := by
  obtain ⟨s,hs,hr,h⟩ := extract hv
  refine ⟨s,hs,hr,?_⟩
  intro I inst t v b μ ψ φ
  exact Select.linear (gate A C a dual (k,l,L,d,j) hg r κ i V)
    (fun u => source A C a dual hj (t u) (v u) (b u))
    (fun u => result A C a dual flip hL hj s i (t u) (v u) (b u))
    μ (fun u => gate_run h hg i (t u) (v u) (b u))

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
    Mapped A C a dual flip x hL hj i g r κ (gate A C a dual x hg r κ i V) := by
  rcases x with ⟨k,l,L,d,j⟩
  exact delivered (V:=V) (k:=k) (l:=l) (hL:=hL) (hj:=hj) hv hg i r κ

namespace Request

def Runs (A C a : ℝ) (dual flip : Bool) (z : ℕ)
    (hL : 240 ≤ (input z).2.2.1) (hj : (input z).2.2.2.2 ≤ (input z).2.2.2.1)
    (W : Circuit (width A C a dual z)) : Prop :=
  Mapped A C a dual flip (input z) hL hj
    (address A C a dual z) (slots z) (rank z) (2 * depth A a z) W

theorem runs {V : ∀ x, Circuit (Port.size A C a dual x)} (z : ℕ)
    {hL : 240 ≤ (input z).2.2.1} {hj : (input z).2.2.2.2 ≤ (input z).2.2.2.1}
    (hv : Loaded A C a dual flip (input z) hL hj (V (input z))) :
    Runs A C a dual flip z hL hj (controller A C a dual V z) :=
  mapped hv (slots_pos z) (address A C a dual z) (rank z) (2 * depth A a z)

end Request
end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Fan Result
section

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
          (V x).length + (dagger (V x)).length ≤ K * P.eval x.2.2.1 := by
  obtain ⟨V,hV,_,hv⟩ := Port.generated A C a dual flip
  refine ⟨?_,V,hV,?_⟩
  · exact 2 * Commands.polynomial A C a dual
  rintro ⟨k,l,L,d,j⟩ K
  exact hv k l L d j K

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ (P : Polynomial ℕ) (W : ∀ z, Circuit (width A C a dual z)),
      Generation.Uniform parameters _ W ∧ Generation.Uniform parameters _ (fun z => dagger (W z)) ∧
      ∀ z : ℕ, let x := input z
      x.1 ≤ limit z → x.2.1 ≤ limit z → (power countPower:ℝ) ≤ a → 1 ≤ x.2.2.2.1 →
        (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
        RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
        ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1, Runs A C a dual flip z hL hj (W z) ∧
          (W z).length + (dagger (W z)).length ≤ limit z * P.eval x.2.2.1 := by
  obtain ⟨P,V,hV,hv⟩ := at_input A C a dual flip
  have h := controller_uniform (A:=A) (C:=C) (a:=a) (dual:=dual) (V:=V) hV
  refine ⟨polynomial A a P,_,h,TMAdjoint.uniform_dagger h,?_⟩
  intro z x hk hl ha hd hD hL hR ht hj
  obtain ⟨h₁,h₂⟩ := hv x (limit z) hk hl (Nat.succ_pos _) ha hd hD hL hR ht hj
  exact ⟨runs (V:=V) z h₁,charged (A:=A) (C:=C) (a:=a) (dual:=dual) V z hL h₂⟩

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Index
section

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
    input z = x ∧ limit z = K₀+1 ∧ (address A C a dual z).val = j.val := by
  intro z
  obtain ⟨h,hk,hj⟩ := asked x K₀ j.val
  refine ⟨h,hk,?_⟩
  change min z.unpair.2 (Tape.index A C a dual (input z)-1) = j.val
  rw [show input z = x from h,show z.unpair.2 = j.val from hj,min_eq_left]
  omega

theorem extent (A a : ℝ) (x : Input) (hL : 240 ≤ x.2.2.1) (K₀ j : ℕ) :
    let z := ask x K₀ j
    let p := bits x.2.2.1 countPower x.2.2.2.1
    slots z = Moments.slots (K₀+1) p (PulseAddress.total x.2.2.1) ∧
      rank z = Moments.groupSize (K₀+1) p ∧ depth A a z = Tape.depth A a x := by
  intro z p
  have h : input z = x := (asked x K₀ j).1
  have hk : limit z = K₀+1 := (asked x K₀ j).2.1
  have hl : level z = x.2.2.1 := by
    rw [level_eq, h]
    rw [h]
    omega
  simp only [slot_eq,exponent,rank,dim,depth,h,hl,hk,p,and_self]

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
    input z = x ∧ limit z = K₀+1 ∧ (address A C a dual z).val = (All.address h u i).val :=
  exact_key A C a dual x K₀ (All.address h u i)

end FourierSchur.OriginalAlphabet.Fan.Request

end
end

-- Original Alphabet Fan Payload
section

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
    read (rows g (span τ+bytes r κ)) (block c b) i = code (c,b i) := by
  rw [block,Equiv.apply_symm_apply]

theorem block_dense (dual : Bool) (q : HaarDynamics.PulseChoice) (v : BitVec (τ+2))
    (t : Axis (2^p) (2^w) → ZMod (2^κ)) (i : Word p) :
    read (rows (2^p) (span τ+bytes (2^w) κ)) (block (PulseSlot.header dual q v) (dense t)) i =
      code (PulseSlot.signals i dual q v t) :=
  block_at _ _ _

theorem block_occupied (dual : Bool) (q : HaarDynamics.PulseChoice) (v : BitVec (τ+2))
    (z : Fin g → Word (4*κ)) (i : Fin g) (t : PulseSparseSample.Cells p κ) (a₀ : Word p)
    (he : z i = PulseSparseSample.digits t a₀) :
    read (rows g (span τ+bytes 1 κ)) (block (PulseSlot.header dual q v) (sparse z)) i =
      code (PulseSlot.signals (w:=0) a₀ dual q v t) := by
  rw [block_at,← PulseSparseSample.digits_signal,← he]
  rfl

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
      block (command A C a dual x s t h u i) b := by
  apply (read (rows g (span (Tape.depth A a x)+bytes r κ))).injective
  funext m
  rw [block_at]
  exact signal _ _ _ _ (Port.header_at hr t h u i) m

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Fan Decode
section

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
    (dual:=dual) (x:=x)) := by
  rintro ⟨h,u,i⟩ ⟨h',u',i'⟩ he
  change address h u i = address h' u' i' at he
  obtain ⟨hh,hq⟩ := unpack h u i
  obtain ⟨hh',hq'⟩ := unpack h' u' i'
  rw [he,hh'] at hh
  rw [he,hq'] at hq
  have hd := congrArg (fun j => j/total (L x)) hq
  rw [block_div _ i'.isLt,block_div _ i.isLt] at hd
  have hr := congrArg (fun j => j%total (L x)) hq
  rw [Nat.mul_add_mod_of_lt i'.isLt,Nat.mul_add_mod_of_lt i.isLt] at hr
  exact Prod.ext (Fin.ext hh.symm) (Prod.ext (Fin.ext hd.symm) (Fin.ext hr.symm))

theorem decode (j : Fin (cells A C R a dual x)) :
    ∃ h : Fin (digits A C x), ∃ u : Fin (outer R a dual x),
    ∃ i : Fin (total (L x)), address h u i = j := by
  have h : Function.Bijective (index (A:=A) (C:=C) (R:=R) (a:=a)
      (dual:=dual) (x:=x)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨unique_index,?_⟩
    simp only [Position,Fintype.card_prod,Fintype.card_fin,cells,stride_eq]
  obtain ⟨⟨h,u,i⟩,e⟩ := h.2 j
  exact ⟨h,u,i,e⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Original Alphabet Fan Staged
section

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
      staged A C a dual flip hL hj s h u i t v b := by
  unfold result sent staged
  rw [command_at hr t h u i b]
  rfl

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
    Routed A C a dual flip k l hL hj q g r κ W := by
  obtain ⟨h,u,i,he⟩ := All.decode (A:=A) (C:=C) (R:=Tape.outer A a) (a:=a)
    (dual:=dual) (x:=Tape.request (k,l,L,d,j)) q
  obtain ⟨s,hs,hr,hw⟩ := hv
  refine ⟨h,u,i,he,s,hs,hr,?_⟩
  intro I inst t v b μ
  have e := hw I t v b μ
  rw [← he] at e
  simp only [staged_eq hr] at e
  exact e

end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Fan Physical
section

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
    Printed A C a dual flip x hL hj i g r κ W := by
  rcases x with ⟨k,l,L,d,j⟩
  exact routed (k:=k) (l:=l) (hL:=hL) (hj:=hj) (q:=i) (W:=W)
    (g:=g) (r:=r) (κ:=κ) (A:=A) (C:=C) (a:=a) (dual:=dual) (flip:=flip) hv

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
          (W z).length + (dagger (W z)).length ≤ limit z * P.eval x.2.2.1 := by
  obtain ⟨P,W,h,g,v⟩ := generated A C a dual flip
  refine ⟨P,W,h,g,?_⟩
  intro z x hk hl ha hd hD hL hR ht hj
  obtain ⟨h₁,h₂⟩ := v z hk hl ha hd hD hL hR ht hj
  exact ⟨printed (x:=input z) (A:=A) (C:=C) (a:=a) (dual:=dual) (flip:=flip)
    (hL:=hL) (hj:=hj) (g:=slots z) (r:=rank z) (κ:=2 * depth A a z)
    (i:=address A C a dual z) (W:=W z) h₁,h₂⟩

end Request
end FourierSchur.OriginalAlphabet.Fan

end
end

-- Original Alphabet Row Process
section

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

theorem fits (K d u r b κ τ N : ℕ) : pre d u r b κ τ ≤ size K d u r b κ τ N :=
  (Loader.input K d u r b κ τ).trans (le_max_left _ _)

theorem length (K d u r b κ τ : ℕ) (V : Circuit N) :
    (circuit K d u r b κ τ V).length ≤ PulseSlot.fullPrice K d u r b κ τ + V.length := by
  rw [circuit,Around.length,beside,place_length]
  have h := Loader.cost K d u r b κ τ
  rw [dagger_cost] at h
  omega

theorem faithful (V : Circuit N) (h : packet K r b κ τ ≤ N) (e : Axes r κ)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r κ τ) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) :
    ‖defect (circuit K d u r b κ τ V) ((Loader.input K d u r b κ τ).trans
      (le_max_left (Loader.size K d u r b κ τ) (width (Input r κ τ)+N)))
        (portState d u b τ e (x.start b hu hp)) (portState d u b τ e (y.start b hu hp))‖ =
      ‖defect V h
        (packetState K b (controlOrder τ e) (x.target hr hb))
        (packetState K b (controlOrder τ e) (y.target hr hb))‖ := by
  have g := Around.exact (Loader.circuit K d u r b κ τ) (beside (width (Input r κ τ)) V)
    (Loader.input K d u r b κ τ) (Loader.output K d u r b κ τ)
    (Nat.add_le_add_left h _) _ _ _ _ (Loader.action x hx e hu hp hr hb)
    (Loader.action y hy e hu hp hr hb)
  rw [packet_eq,packet_eq,he] at g
  have hl := packet_defect V h (code y.control ∘ controlOrder τ e)
    (packetState K b (controlOrder τ e) (x.target hr hb))
    (packetState K b (controlOrder τ e) (y.target hr hb))
  have hg := g.trans hl
  unfold circuit size
  exact hg

variable {L D U R B P T W : ℕ → ℕ} {V : ∀ z, Circuit (W z)}

theorem uniform (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast P) (hτ : Fast T) (hw : Fast W) (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters _
      (fun z => circuit (L z) (D z) (U z) (R z) (B z) (P z) (T z) (V z)) := by
  have hm := Loader.size_fast hk hd hu hr hb hκ hτ
  have hn := packet_width hr hκ hτ
  exact Around.uniform hm (fadd hn hw) (Loader.uniform hk hd hu hr hb hκ hτ)
    (beside_uniform hn hw hv)

end Process
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Guarded
section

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
    Trace F (circuit K d u r b κ τ a q P F) q := by
  open DigitalPulse.Edge.Guard in
  exact both_sides _ (shifted (Trace.atWires _ (device_calls K b a q P F)) _)

theorem length (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (circuit K d u r b κ τ a q P F).length =
      2*(Loader.circuit K d u r b κ τ).length +
        2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*P.length + q*F.length := by
  rw [circuit,Process.circuit,Around.length,beside,place_length,
    DigitalPulse.Edge.Guard.device_length]
  omega

theorem cost (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (circuit K d u r b κ τ a q P F).length ≤ PulseSlot.fullPrice K d u r b κ τ +
        2*SmallCycleControl.price (K+b^2) + 2*P.length + q*F.length := by
  have h := Loader.cost K d u r b κ τ
  rw [dagger_cost] at h
  have hg := (SmallUniform.compareDigit_bounds (K+b^2) (b^2+1)).2.1
  rw [length]
  omega

abbrev loadSize (r b κ τ : ℕ) := (shape 1 1 1 r b κ τ).load

theorem fit (K : ℕ) (h : loadSize r b κ τ ≤ span a H N) :
    packet K r b κ τ ≤ room (K+b^2) (span a H N) :=
  DigitalPulse.Edge.Guard.port K b h

def data (x : Slice K d r κ τ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :=
  ∑ i, branch b x.values x.label i • ket (code ((x.row i).load hr hb))

def digit (b : ℕ) (x : Slice K d r κ τ) : Digit (K+b^2) :=
  ⟨x.n,by have h := x.hn; omega⟩

theorem target (x : Slice K d r κ τ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    x.target hr hb = tagged (off (digit b x)) (data x hr hb) := by
  apply (ShuffleLift.slot (turn (flat (width (Input r κ τ)) (PulseCompact.totalWidth K r b κ τ)))
    (code x.control)).injective
  change tagged (code x.control) _ = tagged (code x.control) _
  rw [← expansion]
  simp only [data,tagged,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z => branch b x.values x.label i • z)
  change ket _ = tagged _ (tagged _ (ket _))
  rw [tagged_ket,tagged_ket,Row.dst,GridFlagAux.code_pair,GridFlagAux.code_pair]
  rfl

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Guard Run
section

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
      tagged (off (digit b x)) (payload x e hr hb) := by
  rw [target]
  exact tagged_order (Equiv.refl _) (loadOrder (K:=K) (d:=1) (u:=1) b (controlOrder τ e)) _ _

variable {C : Circuit N} {F : Circuit (N+1)}

theorem packet_error (hK : 0 < K) (q : ℕ) (P : Circuit H)
    (h : loadSize r b κ τ ≤ span a H N) (hf : Controls C F)
    (e : Axes r κ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (x y : Slice K d r κ τ) (hn : x.n = y.n) :
    let v := payload x e hr hb
    let w := payload y e hr hb
    ‖defect (device K b a q P F) (fit K h)
        (packetState K b (controlOrder τ e) (x.target hr hb))
        (packetState K b (controlOrder τ e) (y.target hr hb))‖ =
      if x.n ≤ b^2 then ‖defect (machine a q P C) h v w‖ else ‖v-w‖ := by
  intro v w
  have hd : digit b y = digit b x := Fin.ext hn.symm
  rw [packed,packed,hd]
  exact DigitalPulse.Edge.Guard.device_error hK b a q P h hf (digit b x) v w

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
      if x.n ≤ b^2 then ‖defect (machine a q P C) h v w‖ else ‖v-w‖ := by
  intro v w
  have g := Process.faithful (device K b a q P F) (fit K h) e hu hp hr hb x y hx hy he
  have j := packet_error hK q P h hf e hr hb x y hn
  unfold circuit rowsize
  exact g.trans j

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Guard TM
section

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
    Fast (fun z => Process.size (L z) (D z) (U z) (R z) (B z) (I z) (T z) (W z)) := by
  have h := Loader.size_fast hk hd hu hr hb hκ hτ
  have g := fadd (packet_width hr hκ hτ) hw
  unfold Process.size
  simp only [max_def]
  exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (h.pair g)) g h

theorem uniform (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast I) (hτ : Fast T) (ha : Fast A) (hw : Fast W) (hj : Fast J)
    (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hp : Generation.Uniform parameters W P)
    (hf : Generation.Uniform parameters _ F) :
    let m := fun z => rowsize (L z) (D z) (U z) (R z) (B z) (I z) (T z) (A z) (W z) (J z)
    let Z := fun z => circuit (L z) (D z) (U z) (R z) (B z) (I z) (T z)
      (A z) (Q z) (P z) (F z)
    Fast m ∧ Generation.Uniform parameters m Z ∧
      Generation.Uniform parameters m (fun z => dagger (Z z)) := by
  obtain ⟨hs,hv,_⟩ := DigitalPulse.Edge.Guard.device_uniform hk hb ha hw hj hq hq₁ hp hf
  have h := Process.uniform hk hd hu hr hb hκ hτ hs hv
  exact ⟨width_fast hk hd hu hr hb hκ hτ hs,h,TMAdjoint.uniform_dagger h⟩

theorem positive (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    0 < (circuit K d u r b κ τ a q P F).length := by
  have h := (SmallUniform.compareDigit_bounds (K+b^2) (b^2+1)).2.2
  rw [length]
  omega

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Hold
section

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
    PulseSlot.padInput h (join z b) ∘ Fin.castLE ((Nat.le_add_right m n).trans h) = z := by
  funext i
  have hi : (Fin.castLE ((Nat.le_add_right m n).trans h) i).val < m+n :=
    i.isLt.trans_le (Nat.le_add_right m n)
  rw [Function.comp_apply,PulseSlot.padInput,dif_pos hi]
  exact join_left z b i

theorem record (hm : 1 ≤ m) (h : m+n ≤ M) (z : Bits m) (v : Space n) :
    run (SignalCopy.program hm ((Nat.le_add_right m n).trans h))
      (clean M m (ReachPad h (tagged z v))) =
        slot (flat M m) z (ReachPad h (tagged z v)) := by
  rw [← NandCompiler.expand v]
  simp only [tagged,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun y => v i • y) ?_
  have e := tagged_ket z i
  unfold tagged at e
  rw [e,ReachPad_ket,clean_ket,SignalCopy.action,slot_ket]
  exact congrArg (fun t => ket (join (PulseSlot.padInput h (join z i)) t)) (read h z i)

theorem error (hm : 1 ≤ m) (h : m+n ≤ M) (z : Bits m) (v w : Space n) (V : Circuit M) :
    ‖defect (SignalCopy.protect hm ((Nat.le_add_right m n).trans h) V)
      (h.trans (Nat.le_add_right M m)) (tagged z v) (tagged z w)‖ =
      ‖defect V h (tagged z v) (tagged z w)‖ := by
  let P := SignalCopy.program hm ((Nat.le_add_right m n).trans h)
  rw [defect,SignalCopy.protect,run_append,run_append,run_dagger,
    ← ReachPad_comp h (Nat.le_add_right M m),← ReachPad_comp h (Nat.le_add_right M m) (tagged z w),
    ReachPad_add,← LinearIsometryEquiv.norm_map (run P) (_ - _),map_sub]
  dsimp only [P]
  rw [LinearIsometryEquiv.apply_symm_apply,record,record,slot_run,← map_sub,LinearIsometry.norm_map]
  rfl

end Hold
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Label
section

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
        (code (x.digits b hu hp) ∘ Field.order (b^2) u))) := by
  rw [portState,transport_ket,Equiv.symm_symm,tagged_ket]
  erw [PulseSlot.ports,Row.src,portOrder,pair_order,pair_order,pair_order]
  rfl

theorem start (x : Slice K d r κ τ) (e : Axes r κ) (b : ℕ)
    (hu : 2*r ≤ u) (hp : 0 < u) :
    portState d u b τ e (x.start b hu hp) =
      tagged (label e x.control) (rest x b hu hp) := by
  simp only [Slice.start,rest,tagged,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun v => branch b x.values x.label i • v)
    (row (x.row i) e b hu hp)

theorem positive (r κ τ : ℕ) : 1 ≤ front r κ τ := by rw [front,PulseGrid.signal_width]; omega

theorem preserved (h : pre d u r b κ τ ≤ M) (V : Circuit M) (e : Axes r κ)
    (hu : 2*r ≤ u) (hp : 0 < u) (x y : Slice K d r κ τ) (he : x.control = y.control) :
    let s := front r κ τ
    let U := SignalCopy.protect (positive r κ τ) ((Nat.le_add_right s (tail d u b)).trans h) V
    let v := portState d u b τ e (x.start b hu hp)
    let w := portState d u b τ e (y.start b hu hp)
    ‖defect U (h.trans (Nat.le_add_right M s)) v w‖ = ‖defect V h v w‖ := by
  dsimp only
  rw [start,start,he]
  exact error (positive r κ τ) h _ _ _ _

end Hold
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Secure
section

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
    front r κ τ ≤ rowsize K d u r b κ τ a H N :=
  (Nat.le_add_right (front r κ τ) (tail d u b)).trans (inlet _ _ _ _ _ _ _ _ _ _)

def secure (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Circuit (secureSize K d u r b κ τ a H N) :=
  SignalCopy.protect (Hold.positive r κ τ) (space K d u r b κ τ a H N)
    (circuit K d u r b κ τ a q P F)

theorem protected_row (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    PulseSlot.protectedRow (Fin.castLE (space K d u r b κ τ a H N))
      (circuit K d u r b κ τ a q P F) (secure K d u r b κ τ a q P F) :=
  SignalCopy.exact_protection _ _ _

theorem secure_length (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (secure K d u r b κ τ a q P F).length =
      (circuit K d u r b κ τ a q P F).length + 2*front r κ τ :=
  SignalCopy.protect_length _ _ _

theorem secure_calls (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Trace F (secure K d u r b κ τ a q P F) q :=
  DigitalPulse.Edge.Guard.both_sides _
    (Trace.atWires _ (trace K d u r b κ τ a q P F))

theorem generated (hk : Fast L) (hd : Fast (fun z => Nat.clog 2 (D z)))
    (hu : Fast (fun z => Nat.clog 2 (U z))) (hr : Fast R) (hb : Fast B)
    (hκ : Fast I) (hτ : Fast T) (ha : Fast A) (hw : Fast W) (hj : Fast J)
    (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hp : Generation.Uniform parameters W P)
    (hf : Generation.Uniform parameters _ F) :
    let m := fun z => secureSize (L z) (D z) (U z) (R z) (B z) (I z) (T z) (A z) (W z) (J z)
    let Z := fun z => secure (L z) (D z) (U z) (R z) (B z) (I z) (T z)
      (A z) (Q z) (P z) (F z)
    Fast m ∧ Generation.Uniform parameters m Z ∧
      Generation.Uniform parameters m (fun z => dagger (Z z)) := by
  obtain ⟨hm,hv,_⟩ := uniform hk hd hu hr hb hκ hτ ha hw hj hq hq₁ hp hf
  have hs : Fast (fun z => front (R z) (I z) (T z)) := by
    simp only [front,PulseGrid.signal_width,sq]
    exact fadd (fadd hτ (fast_const 6)) (fmul (fast_const 4) (fmul (fmul hr hr) hκ))
  have h := SignalCopy.protect_uniform (fun z => Hold.positive (R z) (I z) (T z))
    (fun z => space (L z) (D z) (U z) (R z) (B z) (I z) (T z) (A z) (W z) (J z))
    hs hm hv
  exact ⟨fadd hm hs,h,TMAdjoint.uniform_dagger h⟩

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Batch
section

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
    Trace C (PulseAddress.Bank.bank (fun _ : Fin g => V)) (g*q) := by
  have hl (l : List (Fin g)) :
      Trace C (Hot.batch (rows g m) (fun _ => V) l) (l.length*q) := by
    induction l with
    | nil => rw [List.length_nil,Nat.zero_mul]; exact .empty
    | cons i l ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      change Trace C (place (Hot.bankLayout _ i) V ++ Hot.batch _ _ l) _
      exact Trace.join (Trace.atWires _ h) ih
  simpa only [List.length_finRange,PulseAddress.Bank.bank] using hl (List.finRange g)

def grouped (g K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :=
  PulseAddress.Bank.bank (fun _ : Fin g => secure K d u r b κ τ a q P F)

theorem calls (g K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Trace F (grouped g K d u r b κ τ a q P F) (g*q) :=
  bank_calls (secure_calls _ _ _ _ _ _ _ _ _ _ _) g

theorem total_length (g K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (grouped g K d u r b κ τ a q P F).length =
      g*(2*(Loader.circuit K d u r b κ τ).length +
      2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length + 2*P.length +
      2*front r κ τ) + (g*q)*F.length := by
  let V := secure K d u r b κ τ a q P F
  have h := PulseAddress.Bank.length_bank (fun _ : Fin g => V)
    (l:=V.length) (u:=V.length) (fun _ => ⟨le_rfl,le_rfl⟩)
  rw [grouped,Nat.le_antisymm h.2 h.1]
  unfold V
  rw [secure_length,length]
  ring

theorem run_groups (g K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1))
    (x : Fin g → Space (secureSize K d u r b κ τ a H N)) :
    run (grouped g K d u r b κ τ a q P F) (state (rows g _) x) =
      state (rows g _) (fun i => run (secure K d u r b κ τ a q P F) (x i)) :=
  PulseAddress.Bank.run_bank _ _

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
      Generation.Uniform parameters m (fun z => dagger (Z z)) := by
  obtain ⟨hm,hv,_⟩ := generated hk hd hu hr hb hκ hτ ha hw hj hq hq₁ hp hf
  have hi := SmallUniform.uniform_reindex hv TMPair.unpair.fst
  have h := PulseAddress.Bank.uniform
    (D:=fun z _ => secure (L z) (D z) (U z) (R z) (B z) (I z) (T z)
      (A z) (Q z) (P z) (F z)) hg₁ hg hm hi (by
        intro z i
        rw [secure_length]
        exact Nat.add_pos_left (positive _ _ _ _ _ _ _ _ _ _ _) _)
  exact ⟨fmul hg hm,h,TMAdjoint.uniform_dagger h⟩

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Protected Error
section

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
      (h.trans (Nat.le_add_right _ _)) v w‖ = ‖defect V h v w‖ :=
  Hold.preserved h V e hu hp x y he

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
          (portState d u b τ e (y.start b hu hp))‖ = t :=
  (preserved h hs V e hu hp x y he).trans hV

theorem error (hK : 0 < K) (q : ℕ) (P₀ : Circuit H)
    (h : loadSize r b κ τ ≤ span a H N) (hf : Controls C F₀)
    (e : Axes r κ) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r κ τ) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) (hn : x.n = y.n) :
    let v := payload x e hr hb
    let w := payload y e hr hb
    ‖run (secure K d u r b κ τ a q P₀ F₀) (state a H N e hu hp b x) -
      state a H N e hu hp b y‖ =
      if x.n ≤ b^2 then ‖defect (machine a q P₀ C) h v w‖ else ‖v-w‖ := by

  intro v w
  unfold state start secure inlet secureSize
  exact combine_err (M:=rowsize K d u r b κ τ a H N)
    ((Loader.input K d u r b κ τ).trans
      (le_max_left (Loader.size K d u r b κ τ)
        (width (Input r κ τ)+room (K+b^2) (span a H N))))
    (space K d u r b κ τ a H N)
    (circuit K d u r b κ τ a q P₀ F₀) e hu hp x y he _
    (row_error hK q P₀ h hf e hu hp hr hb x y hx hy he hn)

theorem norm (a H N : ℕ) (e : Axes r κ) (hu : 2*r ≤ u) (hp : 0 < u)
    (b : ℕ) (x : Slice K d r κ τ) :
    ‖state a H N e hu hp b x‖ = ‖x.start b hu hp‖ := by
  rw [state,LinearIsometry.norm_map,LinearIsometryEquiv.norm_map]

end Guarded
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Cell
section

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
    ∀ x, (combine e f x).val = x.val := by
  have hi : i = j := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst j
  have hm : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr f
  subst n
  intro x
  obtain ⟨a,rfl⟩ := (flat i m).surjective x
  cases a with
  | inl a =>
    have h : combine e f (left i m a) = left i m (e a) := by
      rw [combine,left,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    exact (congrArg Fin.val h).trans (he a)
  | inr a =>
    have h : combine e f (right i m a) = right i m (f a) := by
      rw [combine,right,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    exact (congrArg Fin.val h).trans (congrArg (i+·) (hf a))

theorem match_pad {j : ℕ} (e : Fin m ≃ Fin n) (f : Fin n ≃ Fin j) (g : Fin m ≃ Fin j)
    (he : ∀ x, (e x).val = x.val) (h : e.trans f = g) (hm : m ≤ N) (hn : n ≤ N)
    (v : Space j) :
    ReachPad hm (PulseRoutePlace.transport g.symm v) =
      ReachPad hn (PulseRoutePlace.transport f.symm v) := by
  have hi : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst n
  have he₀ : e = Equiv.refl _ := Equiv.ext (fun x => Fin.ext (he x))
  subst e g
  rfl

def addresses (K r b c : ℕ) :=
  enclosing K b (bodyOrder r (2*c) (ticks c) b)

theorem position (K r b c : ℕ) : ∀ x, (addresses K r b c x).val = x.val :=
  cast_combine _ _ (fun _ => rfl) (cast_combine _ _ (fun _ => rfl) (fun _ => rfl))

theorem agree (K r b c : ℕ) :
    (addresses K r b c).trans
      (packetOrder K b (controlOrder (ticks c) (axes r (2*c)))) = cellOrder K r b c := by
  unfold addresses packetOrder cellOrder enclosing
  erw [combine_trans]
  have h := row_agrees r (2*c) (ticks c) b
  erw [h]
  rfl

theorem room {m n : ℕ} (e : Fin m ≃ Fin n) (h : m ≤ N) : n ≤ N :=
  physical_room e.symm h

theorem aligned (K r b c : ℕ) (h : _ ≤ N)
    (v : Space (PulseCompact.totalWidth K r b (2*c) (ticks c))) :
    ReachPad h (PulseRoutePlace.transport (cellOrder K r b c).symm v) =
      ReachPad (room (addresses K r b c) h)
        (packetState K b (controlOrder (ticks c) (axes r (2*c))) v) :=
  match_pad (addresses K r b c) _ _ (position K r b c) (agree K r b c) _ _ _

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Matrix TM
section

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
    Fast (fun z => index (R z) (B z) (Q z) (T z)) := by
  have h := TMPair.pair.comp ((nat_sub.comp (hr.pair (fast_const 1))).pair
    (nat_sub.comp (hq.pair (fast_const 1))))
  have k := TMPair.pair.comp (h.pair hc)
  exact TMPair.pair.comp (k.pair (nat_sub.comp (hb.pair (fmul (fast_const 2) hr))))

theorem store_fast (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hc : Fast T) :
    Fast (fun z => store (R z) (B z) (Q z) (T z)) :=
  DigitalPulse.Edge.Binary.Requests.sizes.total.comp (index_fast hr hb hq hc)

theorem loader_uniform (hZ : Fast Z) (hr : Fast R) (hb : Fast B) (hq : Fast Q) (hc : Fast T) :
    Generation.Uniform parameters _ (fun z => loader Z (index (R z) (B z) (Q z) (T z))) :=
  SmallUniform.uniform_reindex (DigitalPulse.Edge.Binary.Requests.uniform hZ) (index_fast hr hb hq hc)

theorem ticks_fast (hc : Fast T) : Fast (fun z => ticks (T z)) :=
  fadd (fmul (fast_const 2) hc) (fast_const 4)

theorem count_fast (hr : Fast R) (hc : Fast T) :
    Fast (fun z => inletCount (R z) (T z)) :=
  fadd (fadd (fast_const 5) (fadd (ticks_fast hc) (fast_const 2)))
    (fmul (fmul (fast_const 2) (fmul (fast_const 2) (fmul hr hr))) (fmul (fast_const 2) hc))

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
      Generation.Uniform parameters m (fun z => dagger (V z)) :=
  Guarded.groups_uniform hg hg₁ hk hd hu hr hb (fmul (fast_const 2) hc) (ticks_fast hc)
    (count_fast hr hc) (store_fast hr hb hq hc) hj hq hq₁ (loader_uniform hZ hr hb hq hc) hf

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Matrix Error
section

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
    ‖defect V k v w‖ = ‖defect (logical e h V) (physical_room e.symm h) x y‖ := by
  rw [interpreted]
  unfold defect
  rw [hv,hw]

theorem error_at (V : Circuit N) (h : inside K r b c ≤ N)
    (x y : Space (PulseCompact.totalWidth K r b (2*c) (ticks c))) :
    let e := cellOrder K r b c
    let J := packetState K b (controlOrder (ticks c) (axes r (2*c)))
    ‖defect V (room (addresses K r b c) h) (J x) (J y)‖ =
      ‖defect (logical e h V) (physical_room e.symm h) x y‖ := by
  exact convert V (cellOrder K r b c) h (room (addresses K r b c) h) x y _ _
    (aligned K r b c h x) (aligned K r b c h y)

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
      ‖defect (logical e h V) (physical_room e.symm h) (x.target hr hb) (y.target hr hb)‖ := by
  have g := Process.faithful V (room (addresses K r b c) h)
    (axes r (2*c)) hu hp hr hb x y hx hy he
  have j := error_at V h (x.target hr hb) (y.target hr hb)
  exact g.trans j

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Loaded
section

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
      t := by
  unfold Guarded.state Guarded.start Guarded.secure Guarded.inlet Guarded.secureSize
  exact Guarded.combine_err (M:=Guarded.rowsize K d u r b κ τ a H N)
    ((Loader.input K d u r b κ τ).trans
      (le_max_left (Loader.size K d u r b κ τ)
        (width (Input r κ τ) + DigitalPulse.Edge.Guard.room (K+b^2) (span a H N))))
    (Guarded.space K d u r b κ τ a H N)
    (Guarded.circuit K d u r b κ τ a q P₀ F₀) e hu hp x y he _
    hw

theorem secure_error (q a : ℕ) (P₀ : Circuit H) (F₀ : Circuit (N+1))
    (h : inside K r b c ≤ DigitalPulse.Edge.Guard.room (K+b^2) (span a H N))
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r (2*c) (ticks c)) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) :
    let V := device K b a q P₀ F₀
    let e := cellOrder K r b c
    ‖run (Guarded.secure K d u r b (2*c) (ticks c) a q P₀ F₀) (Guarded.state a H N (axes r (2*c)) hu hp b x) -
      Guarded.state a H N (axes r (2*c)) hu hp b y‖ =
      ‖defect (logical e h V) (physical_room e.symm h) (x.target hr hb) (y.target hr hb)‖ := by
  refine combineDevice q a P₀ F₀ (axes r (2*c)) x y he hu hp _ ?_
  unfold Guarded.circuit Guarded.rowsize
  exact process_error (device K b a q P₀ F₀) h hu hp hr hb x y hx hy he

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
      ‖defect V (physical_room e.symm h) (x.target hr hb) (y.target hr hb)‖ :=
  by
  unfold row inputs token extent rowSize store
  exact secure_error q (inletCount r c) (loader Z (index r b q c)) F h hu hp hr hb x y hx hy he

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Faithful
section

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
    ‖defect (logical e h C) (physical_room e.symm h) x y‖ = ‖run C v - w‖ := by
  rw [interpreted,hv,hw]
  rfl

theorem input_eq (N b q : ℕ) (hu : 2*r ≤ u) (hp : 0 < u)
    (x : Slice K d r (2*c) (ticks c)) :
    inputs b q N hu hp x =
      ReachPad (fromPort K d u r b q c N)
        (PulseRoutePlace.transport (ports d u r b c).symm (x.start b hu hp)) := by
  unfold inputs fromPort Guarded.state ports portState rowSize
  rfl

theorem route (Z : Request → ℤ) (F : Circuit (N+1)) (h : inside K r b c ≤ extent K r b q c N)
    (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (x y : Slice K d r (2*c) (ticks c)) (hx : x.actual) (hy : y.actual)
    (he : x.control = y.control) :
    ‖defect (logical (ports d u r b c) (fromPort K d u r b q c N)
        (row Z K d u r b q c F))
      (physical_room (ports d u r b c).symm (fromPort K d u r b q c N))
      (x.start b hu hp) (y.start b hu hp)‖ =
      ‖defect (logical (cellOrder K r b c) h (token Z K r b q c F))
        (physical_room (cellOrder K r b c).symm h) (x.target hr hb) (y.target hr hb)‖ := by
  have g := pair_error (row Z K d u r b q c F) (ports d u r b c)
    (fromPort K d u r b q c N) (x.start b hu hp) (y.start b hu hp)
    (inputs b q N hu hp x) (inputs b q N hu hp y)
    (input_eq N b q hu hp x) (input_eq N b q hu hp y)
  have j := loaded Z F h hu hp hr hb x y hx hy he
  dsimp only at j
  exact g.trans j

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Roll
section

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
    ∑ i, ‖x i - y i‖^2 ≤ s := by
  have hh : h = h' := rfl
  subst h' v' w'
  simpa only [he] using ht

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
      (∑ i, ‖v i‖^2) * δ^2 + 4*(∑ i, ‖l i‖^2) := by
  intro R I l
  let V := logical (cellOrder K r b c) h (token Z K r b q c F₀)
  let P := fun v i => (sl hn hd R v i).target hr hb
  have hh := physical_room (cellOrder K r b c).symm h
  refine collect V (physical_room (cellOrder K r b c).symm h) hh (P v) (P w)
    (packetPart hr hb hn R v) (packetPart hr hb hn R w) rfl rfl
    (fun i => run (row Z K d u r b q c F₀) (I v i)) (I w)
    ?_ ?_
  · intro i
    dsimp only [I,P,V]
    have fix := loaded Z F₀ h hu hp hr hb (sl hn hd R v i) (sl hn hd R w i) rfl rfl rfl
    dsimp only at fix
    exact fix
  · have fix := timed_packet_error (h:=hh) hw hg a dual y hn ht z p hz v w he
    dsimp only [V,R,l]
    dsimp only [totalWidth,payloadWidth] at fix
    unfold DigitalPulse.Edge.Binary.Order.letters at fix ⊢
    exact fix

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Slot
section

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
    ‖defect C h' x y‖ = ‖defect V s' v w‖ := he

theorem slot_eq (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h₀ : PulseCompact.totalWidth K (2^w) b κ τ ≤ N)
    (s : PulseSlot.rowWidth k m b w κ τ ≤ M) (C : Circuit N) (V : Circuit M)
    (h : ∀ (hu : 2*2^w ≤ 2^(w+1)) (hp : 0 < 2^(w+1))
      (x y : Slice K (2^widthN (k+m)) (2^w) κ τ), x.actual → y.actual →
      x.control = y.control →
      ‖defect V s (x.start b hu hp) (y.start b hu hp)‖ =
        ‖defect C h₀ (x.target hr hb) (y.target hr hb)‖) :
    faithful (k:=k) (m:=m) (w:=w) hr hb h₀ C s V :=
  h (PulseSlot.cap_letters w) (by positivity)

theorem slot (Z : Request → ℤ) (F : Circuit (N+1))
    (h : inside K (2^w) b c ≤ extent K (2^w) b q c N)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (k m : ℕ)
    (h₀ : PulseCompact.totalWidth K (2^w) b (2*c) (ticks c) ≤ extent K (2^w) b q c N)
    (s : PulseSlot.rowWidth k m b w (2*c) (ticks c) ≤
      rowSize K (2^widthN (k+m)) (2^(w+1)) (2^w) b q c N) :
    faithful (k:=k) (m:=m) (w:=w) hr hb h₀
      (logical (cellOrder K (2^w) b c) h (token Z K (2^w) b q c F))
      s (through Z K (2^widthN (k+m)) (2^(w+1)) (2^w) b q c F) := by
  refine slot_eq hr hb h₀ s _ _ ?_
  intro hu hp x y hx hy he
  have g := route Z F h hu hp hr hb x y hx hy he
  have j := identical
    (logical (ports (2^widthN (k+m)) (2^(w+1)) (2^w) b c)
      (fromPort K (2^widthN (k+m)) (2^(w+1)) (2^w) b q c N)
      (row Z K (2^widthN (k+m)) (2^(w+1)) (2^w) b q c F))
    (logical (cellOrder K (2^w) b c) h (token Z K (2^w) b q c F))
    (physical_room (ports (2^widthN (k+m)) (2^(w+1)) (2^w) b c).symm
      (fromPort K (2^widthN (k+m)) (2^(w+1)) (2^w) b q c N))
    s (physical_room (cellOrder K (2^w) b c).symm h) h₀ _ _ _ _ g
  unfold through PulseSlot.rowWidth PulseCompact.totalWidth PulseCompact.payloadWidth
  unfold DigitalPulse.Edge.Binary.Order.letters at j ⊢
  exact j

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Product
section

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
    ‖run C v - w‖ ≤ g*δ ∧ ‖run (dagger C) w - v‖ ≤ g*δ := by
  intro v w C
  have h : ‖run C v - w‖ ≤ g*δ := by
    dsimp only [C,v,w]
    rw [PulseAddress.Bank.run_bank]
    exact DigitalPulse.Edge.Guard.telescope _ _
      (fun i => (LinearIsometryEquiv.norm_map _ _).le.trans (hx i)) hy he
  refine ⟨h,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run C),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

theorem all_rows (Z : Request → ℤ) (F : Circuit (N+1))
    (x y : Fin g → Space (rowSize K d u r b q c N))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (he : ∀ i, ‖run (row Z K d u r b q c F) (x i) - y i‖ ≤ δ) :
    let v := state (rows g _) x
    let w := state (rows g _) y
    let C : Circuit (g * rowSize K d u r b q c N) := batch Z g K d u r b q c F
    ‖run C v - w‖ ≤ g*δ ∧ ‖run (dagger C) w - v‖ ≤ g*δ := by
  have h := copied (row Z K d u r b q c F) x y hx hy he
  unfold batch Guarded.grouped rowSize store
  unfold row rowSize store at h
  exact h

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Original Alphabet Row Isolated
section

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
        (PulseRoutePlace.transport e.symm w)).re := by
  let f := PulseRoutePlace.transport e.symm
  have hx := defect_square s (logical e h C) v w
  have hy := defect_square h C (f v) (f w)
  rw [show s = physical_room e.symm h from rfl,interpreted] at hx
  unfold f at hy
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at hy
  rw [show s = physical_room e.symm h from rfl]
  linarith only [hx,hy]

theorem coeff_change (C : Circuit M) (e : Fin m ≃ Fin n) (h : m ≤ M) (s : n ≤ M)
    (v w : Space n) :
    coeff s (logical e h C) v w =
      coeff h C (PulseRoutePlace.transport e.symm v)
        (PulseRoutePlace.transport e.symm w) := by
  apply Complex.ext (re_part C e h s v w)
  rw [← PulseSparseBridge.coeff_im,← PulseSparseBridge.coeff_im,← map_smul]
  exact re_part C e h s v _

theorem disjoint (h : m+n ≤ M) (V : Circuit M) (W : Circuit (M+m))
    (hw : protectedRow (Fin.castLE ((Nat.le_add_right m n).trans h)) V W)
    {v w : Bits m} (hne : v ≠ w) (i j : Bits n) :
    coeff (h.trans (Nat.le_add_right M m)) W (ket (join v i)) (ket (join w j)) = 0 := by
  unfold coeff
  rw [← ReachPad_comp h (Nat.le_add_right M m) (ket (join w j)),
    ← ReachPad_comp h (Nat.le_add_right M m) (ket (join v i)),ReachPad_add,
    ReachPad_ket,ReachPad_ket,clean_ket,clean_ket]
  have he := hw (PulseSlot.padInput h (join v i)) (PulseSlot.padInput h (join w j))
  rw [Hold.read,Hold.read,if_neg (Ne.symm hne)] at he
  exact he

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Solves
section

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
      ‖x‖ * ‖run C (ket (zeros N)) - ket (zeros N)‖ := by
  have he : Model.clean N N x = CountVacuum.tensor x (ket (zeros N)) :=
    CountVacuum.supply x ([] : Circuit N)
  change ‖run (CountErase.high N C) _ - _‖ = _
  rw [CountVacuum.supply,he]
  exact CountVacuum.vacuum_norm _ _ _

theorem twin_error {C : Circuit N} {x y : Space N} (hx : ‖x‖ = 1)
    (he : ‖run C x - y‖ ≤ δ) (hv : ‖run (dagger C) (ket (zeros N)) - ket (zeros N)‖ ≤ δ) :
    ‖run (twin C) (Model.clean N N x) - Model.clean N N y‖ ≤ 2*δ := by
  rw [twin,run_append,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run (place (flat N N) C) (Model.clean N N x)) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map,spare_error,hx,one_mul]
  refine add_le_add hv ?_
  have he' : run (place (flat N N) C) (Model.clean N N x) = Model.clean N N (run C x) :=
    CountLayout.active (flat N N) C x
  rw [he',← map_sub,LinearIsometry.norm_map]
  exact he

theorem solves {C : Circuit N} {hb : 2 ≤ b} {h : widthAt b j ≤ N}
    (hc : Solves hb h C δ) :
    Solves hb (h.trans (Nat.le_add_right N N)) (twin C) (2*δ) := by
  intro x
  have hx := (TensorCall.exact_norm hb x).1
  have he := twin_error ((LinearIsometry.norm_map (ReachPad h) _).trans hx) (hc x) (restores hc)
  rw [← ReachPad_add N,ReachPad_comp,ReachPad_comp] at he
  exact he

theorem positive (hb : 2 ≤ b) (h : widthAt b j ≤ N) : 0 < N := by
  refine lt_of_lt_of_le ?_ h
  have hbs : 0 < b := by omega
  have h₁ : 0 < width (Block b (j+3)) := by
    simp only [Block,ModularProduct.Inputs,ModularProduct.Words,BitCircuit.width_product,
      BitCircuit.width_function,BitCircuit.width_bitvec,Fintype.card_fin]
    positivity
  exact h₁.trans_le (Nat.le_add_right _ _)

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Row Cross
section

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
    code x ∘ e ≠ code y ∘ e := by
  intro he
  exact hne (Encoding.inj (funext (fun i => by
    simpa only [Function.comp_apply,e.apply_symm_apply] using congrFun he (e.symm i))))

theorem separate (e : Fin m ≃ Fin (width S)) (f : Fin n ≃ Fin (width R'))
    (h : m+n ≤ M) (V : Circuit M) (W : Circuit (M+m))
    (hw : protectedRow (Fin.castLE ((Nat.le_add_right m n).trans h)) V W)
    (s : width (S × R') ≤ M+m) :
    noCross s (logical (combine e f) (h.trans (Nat.le_add_right M m)) W) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ hne
  unfold entry
  erw [coeff_change W (combine e f) (h.trans (Nat.le_add_right M m)) s,
    transport_ket,transport_ket,Equiv.symm_symm,pair_order,pair_order]
  exact disjoint h V W hw (permutation e hne) _ _

open PulseSlot (Port Signals)

theorem separated (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1))
    (e : Axes r κ)
    (s : width (Port d u r b κ τ) ≤ Guarded.secureSize K d u r b κ τ a H N) :
    noCross s (logical (portOrder d u b τ e) (Guarded.start K d u r b κ τ a H N)
      (Guarded.secure K d u r b κ τ a q P F)) := by
  have g := separate (S:=Signals r κ τ) (R':=Fin d × Word (b^2) u)
    (combine (Equiv.refl _) e) (combine (Equiv.refl _) (Field.order (b^2) u))
    (Guarded.inlet K d u r b κ τ a H N)
    (Guarded.circuit K d u r b κ τ a q P F) (Guarded.secure K d u r b κ τ a q P F)
    (Guarded.protected_row K d u r b κ τ a q P F) s
  unfold portOrder Guarded.start Guarded.secureSize
  exact g

theorem isolated (Z : Request → ℤ) (F : Circuit (N+1)) (K d u r b q c : ℕ)
    (s : width (Port d u r b (2*c) (ticks c)) ≤ rowSize K d u r b q c N) :
    noCross s (through Z K d u r b q c F) := by
  unfold through ports fromPort row rowSize store
  exact separated K d u r b (2*c) (ticks c) (inletCount r c) q
    (loader Z (index r b q c)) F (axes r (2*c)) s

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Transposition
section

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
      join (if v 0 then x ∘ (swap i).symm else x) v := by
  rw [flag,join_right]
  by_cases hf : v 0 = true
  · rw [changeBits,if_pos hf,if_pos hf]
    apply bits_ext
    · intro j
      by_cases hi : j = left n n i
      · subst j
        change Function.update _ (second i) _ (first i) = _
        rw [Function.update_of_ne (apart i),Function.update_self,second,join_left,join_left,
          Function.comp_apply,swap,Equiv.symm_swap,Equiv.swap_apply_left]
      by_cases hj : j = right n n i
      · subst j
        change Function.update _ (second i) _ (second i) = _
        rw [Function.update_self,first,join_left,join_left,Function.comp_apply,swap,
          Equiv.symm_swap,Equiv.swap_apply_right]
      have ha : left (n+n) 1 j ≠ first i := fun e => hi (left_inj _ _ e)
      have hb : left (n+n) 1 j ≠ second i := fun e => hj (left_inj _ _ e)
      rw [Function.update_of_ne hb,Function.update_of_ne ha,join_left,join_left,
        Function.comp_apply,swap,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne hi hj]
    · intro j
      rw [first,second,Function.update_of_ne (separate _ _ (right n n i) j).symm,
        Function.update_of_ne (separate _ _ (left n n i) j).symm,join_right,join_right]
  · rw [changeBits,if_neg hf,if_neg hf]

theorem swap_split (i : Fin n) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (row i) ψ) v =
      if v 0 then transport (swap i) (split (flat (n+n) 1) ψ v)
      else split (flat (n+n) 1) ψ v := by
  rw [← NandCompiler.expand ψ]
  by_cases hv : v 0 = true <;> simp only [hv,↓reduceIte,map_sum,map_smul,WithLp.ofLp_sum,
    Finset.sum_apply,PiLp.smul_apply] <;>
    refine Finset.sum_congr rfl fun j _ => ?_ <;>
    obtain ⟨u,x,rfl⟩ := pack_surj (flat (n+n) 1) j
  · change _ • split _ (run (row i) (ket (join x u))) v = _
    rw [row_run,swap_bits]
    unfold join
    change _ • split _ (ket (Control.pack (flat (n+n) 1) u _)) v = _
    rw [split_ket,split_ket]
    by_cases h : v = u
    · subst u; simp [hv,transport_ket]
    · simp [h]
  · change _ • split _ (run (row i) (ket (join x u))) v = _
    rw [row_run,swap_bits]
    change _ • split _ (ket (Control.pack (flat (n+n) 1) u _)) v = _
    rw [split_ket,split_ket]
    by_cases h : v = u
    · subst u; simp [hv]
    · simp [h]

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Row Charge
section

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
    width (PulseSlot.Port d u r b (2*c) (ticks c)) ≤ rowSize K d u r b q c N :=
  physical_room (ports d u r b c).symm (fromPort K d u r b q c N)

theorem trace (Z : Request → ℤ) (K d u r b q c : ℕ) (F : Circuit (N+1)) :
    Trace F (through Z K d u r b q c F) q :=
  Trace.permute _ (Guarded.secure_calls K d u r b (2*c) (ticks c)
    (inletCount r c) q (loader Z (index r b q c)) F)

theorem count (K d u r b κ τ a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (Guarded.secure K d u r b κ τ a q P F).length ≤
      PulseSlot.fullPrice K d u r b κ τ + (device K b a q P F).length + 2*front r κ τ := by
  have h := Loader.cost K d u r b κ τ
  rw [dagger_cost] at h
  rw [Guarded.secure_length,Guarded.length,DigitalPulse.Edge.Guard.device_length]
  omega

def fee (K d u r b q c : ℕ) (cost : ℝ) :=
  PulseSlot.fullPrice K d u r b (2*c) (ticks c) + ⌈rowCharge K r b q c cost⌉₊ +
    2*front r (2*c) (ticks c)

theorem bound (Z : Request → ℤ) (d u : ℕ) (F : Circuit (N+1))
    (hc : ((token Z K r b q c F).length:ℝ) ≤ rowCharge K r b q c cost) :
    (through Z K d u r b q c F).length ≤ fee K d u r b q c cost := by
  have h := Nat.ceil_le_ceil hc
  rw [Nat.ceil_natCast] at h
  unfold through logical fee
  rw [ordered_length]
  exact (count K d u r b (2*c) (ticks c) (inletCount r c) q (loader Z (index r b q c)) F).trans
    (Nat.add_le_add_right (Nat.add_le_add_left h _) _)

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Pins
section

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
    route (xs ++ [i]) = (route xs).trans (swap i) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.cons_append,route,route,ih]
    rfl

theorem route_inv (xs : List (Fin n)) : route xs.reverse = (route xs).symm := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.reverse_cons,route_snoc,ih,route,Equiv.symm_trans,swap,Equiv.symm_swap]

theorem untouched (xs : List (Fin n)) (i : Fin n) (h : i ∉ xs) :
    route xs (left n n i) = left n n i := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.mem_cons,not_or] at h
    rw [route,Equiv.trans_apply,swap,
      Equiv.swap_apply_of_ne_of_ne (show left n n i ≠ left n n j from fun e => h.1 (left_inj n n e)) (separate _ _ i j),ih h.2]

theorem touched (xs : List (Fin n)) (i : Fin n) (hx : xs.Nodup) (h : i ∈ xs) :
    route xs (right n n i) = left n n i := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    rw [List.nodup_cons] at hx
    rw [route,Equiv.trans_apply,swap]
    by_cases he : i = j
    · subst j
      rw [Equiv.swap_apply_right,untouched _ _ hx.1]
    rw [Equiv.swap_apply_of_ne_of_ne (separate _ _ j i).symm (show right n n i ≠ right n n j from fun e => he (right_inj n n e))]
    exact ih hx.2 ((List.mem_cons.mp h).resolve_left he)

def pins (g : Gate n) := List.ofFn fun i => g.wires (.inl i)

theorem pins_nodup (g : Gate n) : (pins g).Nodup :=
  List.nodup_ofFn_ofInjective (fun _ _ h => Sum.inl.inj (g.wires.injective h))

theorem hit (g : Gate n) (j : Fin g.active) :
    route (pins g) (right n n (g.wires (.inl j))) = left n n (g.wires (.inl j)) :=
  touched _ _ (pins_nodup g) (List.mem_ofFn.mpr ⟨j,rfl⟩)

theorem router (xs : List (Fin n)) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (xs.flatMap row) ψ) v =
      if v 0 then transport (route xs) (split (flat (n+n) 1) ψ v)
      else split (flat (n+n) 1) ψ v := by
  induction xs generalizing ψ with
  | nil =>
    cases v 0 <;> rfl
  | cons j xs ih =>
    rw [List.flatMap_cons,run_append,ih,swap_split]
    cases v 0 <;> rfl

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Row Instance
section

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
    installed Z K g q c hr hb cost ε := by
  obtain ⟨N,C,F,hw,_,hc,_,_,_,hf,_,ht,_,_,h,_,he⟩ := hp
  have hcost : (F.length:ℝ) ≤ 22 * cost := by
    have hfc : (F.length:ℝ) ≤ 22 * C.length := by exact_mod_cast hf
    exact hfc.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  refine ⟨N,F,h,he,hcost,?_⟩
  intro k m d u S V U B
  have hv := trace Z K d u (2^w) b q c F
  have hx := Guarded.calls g K d u (2^w) b (2*c) (ticks c) (inletCount (2^w) c) q
    (loader Z (index (2^w) b q c)) F
  exact ⟨slot Z F h hr hb k m _ S,isolated Z F K d u (2^w) b q c S,
    bound Z d u F ht,hv,inverted hv,hx,inverted hx⟩

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Gate
section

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

theorem length_rows (xs : List (Fin n)) : (xs.flatMap row).length = 7*xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,List.length_cons,List.length_append,ih,Nat.mul_succ,add_comm]
    rfl

theorem length_insert (g : Gate n) : (insert g).length = 14*g.active+1 := by
  simp only [insert,List.length_append,length_rows,List.length_reverse,place_length,
    beside,pins,List.length_ofFn,List.length_singleton]
  omega

theorem relocated (g : Gate n) (ψ : Space (n+n)) :
    transport (route (pins g)) (run (beside n [g]) (transport (route (pins g)).symm ψ)) =
      run (place (flat n n) [g]) ψ := by
  let e := route (pins g)
  let L := nest (turn (flat n n)) g.wires
  let R := nest (flat n n) g.wires
  have he : ∀ i, L.trans e (.inl i) = R (.inl i) := fun i => hit g i
  have hi : transport e (transport e.symm ψ) = ψ := by
    apply PiLp.ext
    intro x
    rw [transport_apply,transport_apply,show (x ∘ e) ∘ e.symm = x from by funext i; simp]
  change transport e (Model.extend L g.U (transport e.symm ψ)) = Model.extend R g.U ψ
  rw [← extend_relabel,hi,Model.extend_eq_of_active he]

theorem insertion (g : Gate n) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (insert g) ψ) v =
      if v 0 then run (place (flat n n) [g]) (split (flat (n+n) 1) ψ v)
      else run (beside n [g]) (split (flat (n+n) 1) ψ v) := by
  rw [insert,run_append,run_append,router,place_run,router,route_inv]
  cases v 0
  · rfl
  · exact relocated g _

def selected (C : Circuit n) : Circuit (n+n+1) := C.flatMap insert

theorem selected_bound (C : Circuit n) :
    15*C.length ≤ (selected C).length ∧ (selected C).length ≤ 29*C.length := by
  unfold selected
  induction C with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons g C ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append,length_insert]
    rcases g.arity with ha|ha <;> omega

theorem selection (C : Circuit n) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (selected C) ψ) v =
      if v 0 then run (place (flat n n) C) (split (flat (n+n) 1) ψ v)
      else run (beside n C) (split (flat (n+n) 1) ψ v) := by
  induction C generalizing ψ with
  | nil => cases v 0 <;> rfl
  | cons g C ih =>
    rw [show selected (g :: C) = insert g ++ selected C by rfl,run_append,ih,insertion]
    cases v 0 <;> rfl

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Row Plan
section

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
        (Real.exp (-A*L)) := by
  obtain ⟨Z,hZ,hp,hi,F,B,s,E,hF,hB,h⟩ :=
    DigitalPulse.Edge.Binary.Order.algorithm_cells hσ hA hC
  refine ⟨Z,hZ,hp,hi,F,B,s,E,hF,hB,?_⟩
  intro K g w b q L hr hb hK hq hL hL' he hq'
  exact install (h K g (2^w) b q L hr hb hK (by positivity) hq hL hL' he hq')

end Matrix
end FourierSchur.OriginalAlphabet.RowMove

end
end

-- Digital Pulse Edge TM Echo Trigger
section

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
    16*C.length ≤ (trigger C).length ∧ (trigger C).length ≤ 30*C.length := by
  rw [trigger,List.length_append,place_length,beside,place_length,dagger_cost]
  have h := selected_bound C
  omega

theorem trigger_cost (C : Circuit n) : (trigger C).length ≤ 15*(twin C).length := by
  rw [twin_length]
  exact (trigger_bound C).2.trans_eq (by ring)

theorem controls (C : Circuit n) : PulseSparsePlace.Controls (twin C) (trigger C) := by
  intro ψ v
  rw [trigger,run_append,selection,place_run,twin,run_append]
  by_cases hv : v 0 = true
  · rw [if_pos hv,if_pos hv]
  · rw [if_neg hv,if_neg hv]
    apply (split (turn (flat n n))).injective
    apply PiLp.ext
    intro x
    rw [beside,beside,place_run,place_run,run_dagger,LinearIsometryEquiv.apply_symm_apply]

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Lift
section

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
    scale (clockWord c t) = clockWord (ticks c) (clock c t) := by
  have h : clock c t * 2^ticks c =
      ((clockWord c t).toInt * (2:ℤ)^(c+4) : ℤ) := by
    rw [ticks,show 2*c+4 = c+(c+4) by omega,pow_add,clock]
    push_cast
    field_simp
  unfold clockWord at h ⊢
  rw [h,Int.floor_intCast]
  rfl

theorem shifted (v : BitVec (c+2)) :
    scale v = v.signExtend (ticks c+2) <<< (c+4) := by
  have hp : BitVec.ofInt (ticks c+2) ((2:ℤ)^(c+4)) = BitVec.twoPow (ticks c+2) (c+4) := by
    rw [← Nat.cast_ofNat (R:=ℤ) (n:=2),← Nat.cast_pow,BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_twoPow]
  have he : BitVec.ofInt (ticks c+2) v.toInt = v.signExtend (ticks c+2) := by
    rw [← BitVec.toInt_signExtend_of_le (x:=v) (v:=ticks c+2) (by unfold ticks; omega)]
    exact BitVec.ofInt_toInt
  rw [scale,BitVec.ofInt_mul,hp,he,BitVec.mul_twoPow_eq_shiftLeft]

def high (i : Fin (c+2)) : Fin (ticks c+2) := ⟨c+4+i.val,by unfold ticks; omega⟩

theorem retained (v : BitVec (c+2)) (i : Fin (c+2)) :
    code (scale v) (high i) = code v i := by
  change (scale v).getLsbD (c+4+i.val) = v.getLsbD i.val
  rw [shifted,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend]
  simp [ticks,i.isLt,show c+4+i.val < 2*c+4+2 by omega,show i.val < 2*c+4+2 by omega]

theorem low (v : BitVec (c+2)) (i : Fin (ticks c+2)) (hi : i.val < c+4) :
    code (scale v) i = false := by
  change (scale v).getLsbD i.val = false
  rw [shifted,BitVec.getLsbD_shiftLeft]
  simp [hi]

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Tape
section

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

theorem tables : Nonempty Tables := by
  obtain ⟨X,fx,ax⟩ := print_perm cx
  obtain ⟨Y,fy,ay⟩ := print_rootX
  obtain ⟨Z,fz,az⟩ := print_rootXBack
  exact ⟨X,Y,Z,fx,fy,fz,ax,ay,az⟩

def rowTape (T : Tables) (n i : ℕ) (p : Ix) : Tape :=
  let a := recordTwo i (n+i) (T.X p)
  let b := recordTwo (n+n) (n+i) (T.X p)
  a ++ (recordTwo (n+i) i (T.Y p) ++
    (b ++ (recordTwo (n+i) i (T.Z p) ++ (b ++ recordTwo (n+n) i (T.Y p))))) ++ a

theorem rowTape_fast (T : Tables) {α : Type} [EffectiveLibraryBits.Data α] {W I : α → ℕ} {P : α → Ix}
    (hw : Fast W) (hi : Fast I) (hp : Fast P) :
    Fast (fun z => rowTape T (W z) (I z) (P z)) := by
  have hs := nat_add.comp (hw.pair hi)
  have hf := nat_add.comp (hw.pair hw)
  have ha := fast_recordTwo hi hs (T.fx.comp hp)
  have hb := fast_recordTwo hf hs (T.fx.comp hp)
  exact cat (cat ha (cat (fast_recordTwo hs hi (T.fy.comp hp))
    (cat hb (cat (fast_recordTwo hs hi (T.fz.comp hp))
      (cat hb (fast_recordTwo hf hi (T.fy.comp hp))))))) ha

theorem rowTape_correct (T : Tables) (i : Fin n) (p : Ix) :
    SmallEraseTM.Stream p.val (row i) (rowTape T n i.val p) := by
  have ha := Stream.single (describe_two _ _ (apart i) _ _ (T.ax p))
  have hb := Stream.single (describe_two _ _ (flag_second i) _ _ (T.ax p))
  have hc := Stream.single (describe_two _ _ (apart i).symm _ _ (T.ay p))
  have hd := Stream.single (describe_two _ _ (apart i).symm _ _ (T.az p))
  have he := Stream.single (describe_two _ _ (flag_first i) _ _ (T.ay p))
  exact (ha.append (hc.append (hb.append (hd.append (hb.append he))))).append ha

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Wire
section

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
    lift (header z y (clockWord c t)) = header z y (clockWord (ticks c) (clock c t)) := by
  unfold header lift
  rw [exact]

def address (c r i : ℕ) := if i < 4 then i else if i < c+8 then span c+r else i-(c+4)

def wire (c r : ℕ) (i : Fin (span (ticks c)+r)) : Fin (span c+r+1) :=
  ⟨address c r i.val,by have hi := i.isLt; unfold span ticks at hi; unfold address span; split_ifs <;> omega⟩

theorem same (i : Fin (span (ticks c)+r)) (j : Fin (span c+r))
    (h : (i.val < 4 ∧ i.val = j.val) ∨ (4 ≤ j.val ∧ i.val = c+4+j.val)) :
    wire c r i = left _ 1 j := by
  apply Fin.ext
  change address c r i.val = j.val
  unfold address
  split_ifs <;> omega

theorem zero (i : Fin (span (ticks c)+r)) (h : 4 ≤ i.val) (hi : i.val < c+8) :
    wire c r i = right _ _ 0 := by
  apply Fin.ext
  change address c r i.val = span c+r+0
  unfold address
  split_ifs <;> omega

def pin (c : ℕ) (i : Fin (c+2)) : Fin (span c) :=
  right _ _ (right _ _ (right _ _ (right _ _ i)))

theorem pin_at (i : Fin (c+2)) : (pin c i).val = 4+i.val := by
  change 1+(1+(1+(1+i.val))) = _
  omega

theorem time (v : Header c) (i : Fin (c+2)) :
    code v (pin c i) = code v.2.2.2.2 i := by
  rcases v with ⟨x,y,z,s,t⟩
  simp only [GridFlagAux.code_pair]
  change join (code x) (join (code y) (join (code z) (join (code s) (code t)))) (pin c i) = _
  erw [pin,join_right,join_right,join_right,join_right]

def bits (v : Header c) : Bits (span c) := code v

theorem sample (v : Header c) (i : Fin (c+2)) :
    bits v (pin c i) = code v.2.2.2.2 i := time v i

theorem clock_bit (v : Header c) (b : Bits r) (i : Fin (ticks c+2)) :
    join (join (bits v) b) (zeros 1) (wire c r (left _ _ (pin (ticks c) i))) =
      code (scale v.2.2.2.2) i := by
  by_cases h : i.val < c+4
  · have he : (left _ r (pin (ticks c) i)).val = 4+i.val := pin_at _
    rw [zero _ (by omega) (by omega),join_right,low _ _ h]
    rfl
  let j : Fin (c+2) := ⟨i.val-(c+4),by have ht := i.isLt; unfold ticks at ht; omega⟩
  have he : i = high j := Fin.ext (by dsimp only [high,j]; omega)
  rw [he]
  have hl : (left _ r (pin (ticks c) (high j))).val = 4+(c+4+j.val) := pin_at _
  have hr : (left _ r (pin c j)).val = 4+j.val := pin_at _
  rw [same _ (left _ r (pin c j)) (Or.inr (by omega)),join_left,join_left,sample,retained]

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Records
section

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

theorem fast_script (T : Tables) : Fast (script T) := by
  have hi := fast_id (α:=(ℕ × Ix) × Entry)
  have he := fast_raw.comp hi.snd
  have ha := rowTape_fast T hi.fst.fst he.snd.fst hi.fst.snd
  have hb := rowTape_fast T hi.fst.fst he.snd.snd.fst hi.fst.snd
  have hc := (Rewire.fast_gate (addr:=Nat.add) nat_add).comp (hi.fst.fst.pair hi.snd)
  exact he.fst.branch (cat (cat (cat hb ha) hc) (cat ha hb)) (cat (cat ha hc) ha)

theorem spare_correct (s : Slot n) (p : ℕ) :
    SmallEraseTM.Stream p (place (flat (n+n) 1) (beside n [s.g]))
      (spareTape n (TMAdjoint.packet s p)) := by
  let g := placeGate (flat (n+n) 1) (placeGate (turn (flat n n)) s.g)
  apply SmallEraseTM.Stream.single (g:=g)
  refine ⟨s.read p,s.acc p,?_⟩
  refine Eq.trans ?_ (TMMatrix.record_eq g (s.read p)).symm
  rcases s with ⟨⟨k,h,a,w,U⟩,r,hr⟩
  rcases h with rfl|rfl
  · rw [(TMParse.one_heading g rfl).1]
    rfl
  · rw [TMParse.two_heading g rfl]
    rfl

theorem script_correct (T : Tables) (s : Slot n) (p : ℕ) :
    SmallEraseTM.Stream p (insert s.g) (script T ((n,⟨p⟩),TMAdjoint.packet s p)) := by
  have hc := spare_correct s p
  rcases s with ⟨⟨k,h,a,w,U⟩,r,hr⟩
  rcases h with rfl|rfl
  · have ha := rowTape_correct T (w (.inl 0)) ⟨p⟩
    exact (ha.append hc).append ha
  · have ha := rowTape_correct T (w (.inl 0)) ⟨p⟩
    have hb := rowTape_correct T (w (.inl 1)) ⟨p⟩
    exact ((hb.append ha).append hc).append (ha.append hb)

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Send
section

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
      join (code x) (join (code y) (join (code z) (join (code s) (code t)))) := by
  simp only [bits,GridFlagAux.code_pair]
  rfl

theorem read_header (v : Header c) (b : Bits r) :
    (join (join (bits v) b) (zeros 1)) ∘ wire c r ∘ left (span (ticks c)) r = bits (lift v) := by
  have hx := clock_bit v b
  rcases v with ⟨x,y,z,s,t⟩
  simp only [lift,bits_eq]
  apply Port.head_bit
  · simp only [Function.comp_apply]
    erw [same _ (left (span c) r (left _ _ 0)) (Or.inl ⟨by change 0 < 4; decide,rfl⟩),
      join_left,join_left,join_left]
    rfl
  apply Port.head_bit
  · simp only [Function.comp_apply]
    erw [same _ (left (span c) r (right _ _ (left _ _ 0))) (Or.inl ⟨by change 1 < 4; decide,rfl⟩),
      join_left,join_left,join_right,join_left]
    rfl
  apply Port.head_bit
  · simp only [Function.comp_apply]
    erw [same _ (left (span c) r (right _ _ (right _ _ (left _ _ 0)))) (Or.inl ⟨by change 2 < 4; decide,rfl⟩),
      join_left,join_left,join_right,join_right,join_left]
    rfl
  apply Port.head_bit
  · simp only [Function.comp_apply]
    erw [same _ (left (span c) r (right _ _ (right _ _ (right _ _ (left _ _ 0))))) (Or.inl ⟨by change 3 < 4; decide,rfl⟩),
      join_left,join_left,join_right,join_right,join_right,join_left]
    rfl
  funext i
  rw [bits_eq] at hx
  exact hx i

theorem read_row (v : Header c) (b : Bits r) :
    (join (join (bits v) b) (zeros 1)) ∘ wire c r = join (bits (lift v)) b := by
  apply bits_ext
  · intro i
    rw [join_left]
    exact congrFun (read_header v b) i
  intro i
  have h : (right (span (ticks c)) r i).val = span (ticks c)+i.val := rfl
  have g : (right (span c) r i).val = span c+i.val := rfl
  have he := same (right (span (ticks c)) r i) (right (span c) r i)
    (Or.inr (by unfold span ticks at *; omega))
  rw [Function.comp_apply,he,join_left,join_right,join_right]

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Stream
section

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
      ((TMAdjoint.rows L p).2.vals.flatMap fun e => script T ((n,⟨p⟩),e)) := by
  induction L with
  | nil => exact Stream.empty _ _
  | cons s L ih => exact (script_correct T s p).append ih

variable {N : ℕ → ℕ} {C : ∀ q, Circuit (N q)}
open EffectiveLibraryInteger (tuple)

theorem uniform_selected (h : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q+1) (fun q => selected (C q)) := by
  obtain ⟨T⟩ := tables
  obtain ⟨L,hL,hW⟩ := SKInput.input C h
  have ht := TMParse.split_writes (N:=fun t : ℕ × ℕ => N t.1) (fun t => L t.1) Prod.snd hW
  have hr : Writes (charge parameters C) (query parameters)
      (fun t => code (TMAdjoint.rows (L t.1) t.2)) :=
    TMList.writes_congr ht (fun _ => TMAdjoint.code_rows _ _)
  have hb := (fast_id (α:=ℕ × TMList.Rows Entry)).snd.apply
    (u:=fun t : ℕ × ℕ => TMAdjoint.rows (L t.1) t.2) hr
  have hn := Rewire.width_writes h
  have hp := (fast_id (α:=Ix × Ix)).snd.apply (u:=SmallEraseTM.input) (parse C)
  have hnp := tuple (f:=fun t : ℕ × ℕ => N t.1) (g:=fun t => Ix.mk t.2) hn hp
  have he := (TMList.fast_emit (fast_script T)).apply
    (u:=fun t : ℕ × ℕ => ((N t.1,Ix.mk t.2),(TMAdjoint.rows (L t.1) t.2).2)) (tuple hnp hb)
  have hi := fast_id (α:=ℕ)
  have hs : Fast (fun n : ℕ => n+n+1) :=
    nat_add.comp ((nat_add.comp (hi.pair hi)).pair (fast_const 1))
  have hw := (fast_unsigned.comp hs).apply (u:=fun t : ℕ × ℕ => N t.1) hn
  apply (uniform_iff _ _).mpr
  refine ⟨_,(hw.append he).reindex id Polynomial.X ?_,?_⟩
  · intro t
    have hh := (selected_bound (C t.1)).1
    simp only [id,Polynomial.eval_X,charge]
    omega
  intro t
  obtain ⟨ts,hd,ht⟩ := all_scripts T (L t.1) t.2
  rw [hL] at hd
  exact ⟨ts,hd,congrArg (fun u => unsigned (N t.1+N t.1+1) ++ u) ht⟩

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Group
section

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
    (join (join x v) (zeros 1)) ∘ pick m n j = join (read (rows g n) v j) (zeros 1) := by
  apply bits_ext
  · intro i
    rw [Function.comp_apply,pick,left,Equiv.symm_apply_apply,Sum.elim_inl]
    erw [join_left,join_right,join_left,read_at]
  · intro i
    rw [Function.comp_apply,pick,right,Equiv.symm_apply_apply,Sum.elim_inr]
    erw [join_right,join_right]

def route (m g c r : ℕ) (i : Fin (g*(span (ticks c)+r))) :
    Fin (carry m g (span c+r)) :=
  let b := (rows g (span (ticks c)+r)).symm i
  pick m (span c+r) b.1 (wire c r b.2)

theorem route_at (m c r : ℕ) (j : Fin g) (i : Fin (span (ticks c)+r)) :
    route m g c r (rows g (span (ticks c)+r) ⟨j,i⟩) = pick m (span c+r) j (wire c r i) := by
  simp only [route,Equiv.symm_apply_apply]

def data (v : Header c) (b : Fin g → Bits r) :=
  (read (rows g (span c+r))).symm (fun j => join (bits v) (b j))

theorem data_at (v : Header c) (b : Fin g → Bits r) (j : Fin g) :
    read (rows g (span c+r)) (data v b) j = join (bits v) (b j) := by
  rw [data,Equiv.apply_symm_apply]

theorem group_eq (x : Bits m) (v : Header c) (b : Fin g → Bits r) :
    (join (join x (data v b)) (zeros 1)) ∘ route m g c r = data (lift v) b := by
  apply (read (rows g (span (ticks c)+r))).injective
  funext j
  rw [data_at,← read_row]
  funext i
  rw [read_at,Function.comp_apply,route_at,Function.comp_apply,← data_at v b j]
  exact congrFun (pick_eq x (data v b) j) _

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Compiler
section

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
    Uniform parameters (fun q => N q + N q) (fun q => beside (N q) (C q)) := by
  have hi := fast_id (α:=ℕ)
  exact Rewire.uniform hc (fun q => turn (flat (N q) (N q))) N (Rewire.width_writes hc)
    (fun n => n+n) (nat_add.comp (hi.pair hi)) (fun _ => rfl)
    Nat.add nat_add (fun _ _ => rfl)

theorem on_data (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q + N q) (fun q => place (flat (N q) (N q)) (C q)) := by
  have hi := fast_id (α:=ℕ)
  exact Rewire.uniform hc (fun q => flat (N q) (N q)) N (Rewire.width_writes hc)
    (fun n => n+n) (nat_add.comp (hi.pair hi)) (fun _ => rfl)
    (fun _ i => i) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl)

theorem add_flag (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+1) (fun q => place (flat (N q) 1) (C q)) :=
  Rewire.uniform hc (fun q => flat (N q) 1) N (Rewire.width_writes hc)
    (fun n => n+1) (nat_add.comp ((fast_id (α:=ℕ)).pair (fast_const 1))) (fun _ => rfl)
    (fun _ i => i) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl)

theorem uniform_twin (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q) (fun q => twin (C q)) :=
  TMAdjoint.uniform_append (on_spare (TMAdjoint.uniform_dagger hc)) (on_data hc)

theorem uniform_trigger (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q+1) (fun q => trigger (C q)) :=
  TMAdjoint.uniform_append (add_flag (on_spare (TMAdjoint.uniform_dagger hc)))
    (uniform_selected hc)

theorem compiler (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q) (fun q => twin (C q)) ∧
    Uniform parameters (fun q => N q+N q+1) (fun q => trigger (C q)) ∧
    Uniform parameters (fun q => N q+N q+1) (fun q => dagger (trigger (C q))) ∧
    ∀ q, PulseSparsePlace.Controls (twin (C q)) (trigger (C q)) ∧
      (twin (C q)).length = 2*(C q).length ∧
      (trigger (C q)).length ≤ 30*(C q).length :=
  ⟨uniform_twin hc,uniform_trigger hc,TMAdjoint.uniform_dagger (uniform_trigger hc),
    fun q => ⟨controls _,twin_length _,(trigger_bound _).2⟩⟩

end Local
end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Route TM
section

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
    (pick m n j i).val = offset m g n j.val i.val := by
  obtain ⟨t,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ _).surjective i
  cases t with
  | inl a =>
    change (pick m n j (left n 1 a)).val = offset m g n j.val a.val
    rw [offset,if_pos a.isLt,pick,left,Equiv.symm_apply_apply]
    rfl
  | inr a =>
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    change (pick m n j (right n 1 0)).val = offset m g n j.val (n+0)
    rw [offset,if_neg (by omega),pick,right,Equiv.symm_apply_apply]
    rfl

def position (m g c r i : ℕ) :=
  let n := span (ticks c)+r
  offset m g (span c+r) (i/n) (address c r (i%n))

theorem position_eq (m c r : ℕ) (i : Fin (g*(span (ticks c)+r))) :
    (route m g c r i).val = position m g c r i.val := by
  obtain ⟨⟨j,t⟩,rfl⟩ := (rows g (span (ticks c)+r)).surjective i
  have hm : (rows g (span (ticks c)+r) ⟨j,t⟩).val % (span (ticks c)+r) = t.val := by
    change (t.val+(span (ticks c)+r)*j.val) % (span (ticks c)+r) = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt]
  rw [route_at,pick_val,position,Select.rows_div,hm]
  rfl

theorem span_long (hc : Fast T) : Fast (fun z => span (ticks (T z))) :=
  Port.span_fast (RowMove.Matrix.ticks_fast hc)

theorem fast_position (hm : Fast M) (hg : Fast G) (hc : Fast T) (hr : Fast R) (hi : Fast I) :
    Fast (fun z => position (M z) (G z) (T z) (R z) (I z)) := by
  have ha := fadd (Port.span_fast hc) hr
  have hl := fadd (span_long hc) hr
  have ht := fmod hi hl
  have hb := A2TM.choose (nat_lt.comp (ht.pair (fast_const 4))) ht
    (A2TM.choose (nat_lt.comp (ht.pair (fadd hc (fast_const 8)))) ha
      (RawShuffle.difference ht (fadd hc (fast_const 4))))
  exact A2TM.choose (nat_lt.comp (hb.pair ha)) (fadd hm (fadd hb (fmul ha (fdiv hi hl))))
    (fadd hm (fmul hg ha))

theorem positive (hg : 1 ≤ g) (c r : ℕ) : 1 ≤ g*(span (ticks c)+r) :=
  Nat.mul_pos hg (by unfold span; omega)

def extend (m c r : ℕ) (hg : 1 ≤ g) := Port.program (positive hg c r) (route m g c r)

theorem uniform (hm : Fast M) (hg : Fast G) (hc : Fast T) (hr : Fast R)
    (hg₁ : ∀ z, 1 ≤ G z) :
    Generation.Uniform parameters
      (fun z => carry (M z) (G z) (span (T z)+R z)+G z*(span (ticks (T z))+R z))
      (fun z => extend (M z) (T z) (R z) (hg₁ z)) := by
  have hs := fun z => positive (hg₁ z) (T z) (R z)
  have hn := fmul hg (fadd (span_long hc) hr)
  have hw := fadd (fadd hm (fmul hg (fadd (Port.span_fast hc) hr))) (fast_const 1)
  refine Port.uniform (r:=fun z => route (M z) (G z) (T z) (R z)) hs hn hw ?_
  unfold Select.addr
  simp only [position_eq]
  have h := TMPair.unpair.fst
  exact fast_position (hm.comp h) (hg.comp h) (hc.comp h) (hr.comp h) (loc_fast hs hn)

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Order
section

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
    ordered e (physical_room e.symm h) (logical e h C) = C := by
  have he : m = n := by simpa using Fintype.card_congr e
  subst m
  have hx : Binary.Order.extend e.symm h = (Binary.Order.extend e h).symm := by
    apply Equiv.ext
    intro j
    rfl
  unfold logical ordered PulseRoutePlace.relabel
  rw [hx,List.map_map]
  have hi (f : Equiv.Perm (Fin N)) :
      PulseRoutePlace.onGate f ∘ PulseRoutePlace.onGate f.symm = id := by
    funext g
    rcases g with ⟨k,hk,a,w,U⟩
    change Gate.mk k hk a ((w.trans f.symm).trans f) U = Gate.mk k hk a w U
    have hw : (w.trans f.symm).trans f = w := by ext i; simp
    rw [hw]
  rw [hi,List.map_id]

theorem inverse_logical (e : Fin m ≃ Fin n) (h : n ≤ N) (C : Circuit N) :
    logical e (physical_room e h) (ordered e h C) = C := inverse_order e.symm h C

theorem transport_zero (e : Fin m ≃ Fin n) :
    transport e (ket (zeros m)) = ket (zeros n) := PulseRoutePlace.transport_ket _ _

theorem physical_restores {C : Circuit N} {hb : 2 ≤ b} {h : m ≤ N}
    {e : Fin m ≃ Fin (widthAt b j)}
    (hc : Solves hb (physical_room e.symm h) (logical e h C) δ) :
    ‖run (dagger C) (ket (zeros N)) - ket (zeros N)‖ ≤ δ := by
  obtain ⟨x,hx,hy⟩ := vacuum_io hb (b^2) (j+3) j
  have ht := (interpreted e h C (exactInput hb x) (exactOutput hb x)).symm.trans_le (hc x)
  rw [hx,hy,transport_zero,defect,pad_zero] at ht
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run C),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact ht

theorem physical_solves {C : Circuit N} {hb : 2 ≤ b} {h : m ≤ N}
    {e : Fin m ≃ Fin (widthAt b j)}
    (hc : Solves hb (physical_room e.symm h) (logical e h C) δ) :
    let ht := h.trans (Nat.le_add_right N N)
    Solves hb (physical_room e.symm ht) (logical e ht (twin C)) (2*δ) := by
  intro ht x
  refine (interpreted e ht (twin C) (exactInput hb x) (exactOutput hb x)).trans_le ?_
  have he := (interpreted e h C (exactInput hb x) (exactOutput hb x)).symm.trans_le (hc x)
  have hx : ‖ReachPad h (transport e.symm (exactInput hb x))‖ = 1 := by
    rw [LinearIsometry.norm_map,LinearIsometryEquiv.norm_map,(TensorCall.exact_norm hb x).1]
  unfold defect at he
  have ht' := twin_error hx he (physical_restores hc)
  rw [← ReachPad_add N,ReachPad_comp,ReachPad_comp] at ht'
  exact ht'

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Original Alphabet Clock Launch
section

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
    run (extend m c r hg) (clean _ (g*(span (ticks c)+r)) (retainedData v b x)) = sent v b x := by
  have he (w : Bits m) : run (extend m c r hg)
      (clean _ (g*(span (ticks c)+r)) (retainedData v b (ket w))) = sent v b (ket w) := by
    rw [sent,retainedData,slot_ket,clean_ket,clean_ket]
    erw [extend,Port.action,group_eq w v b,slot_ket]
    rfl
  rw [← NandCompiler.expand x]
  simp only [sent,retainedData,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun y => x i • y) (he i)

theorem action (hg : 1 ≤ g) (V : Circuit (m+g*(span c+r))) (v : Header c) (b : Fin g → Bits r)
    (x : Space (m+g*(span c+r))) (y : Space m)
    (hv : run V x = slot (flat m (g*(span c+r))) (data v b) y) :
    run (launch c r hg V) (start g c r x) = sent v b y := by
  rw [launch,start,run_append,Fan.first,Fan.first,hv]
  exact send hg v b y

theorem length (hg : 1 ≤ g) (V : Circuit (m+g*(span c+r))) :
    (launch c r hg V).length = V.length + g*(span (ticks c)+r) := by
  rw [launch,List.length_append,place_length,place_length,extend,Port.length]

theorem launch_uniform (hm : Fast M) (hg : Fast G) (hc : Fast T) (hr : Fast R)
    (hg₁ : ∀ z, 1 ≤ G z)
    {V : ∀ z, Circuit (M z+G z*(span (T z)+R z))} (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters (fun z => size (M z) (G z) (T z) (R z))
      (fun z => launch (T z) (R z) (hg₁ z) (V z)) := by
  have h₁ := fadd (fadd hm (fmul hg (fadd (Port.span_fast hc) hr))) (fast_const 1)
  have h₂ := fadd h₁ (fmul hg (fadd (span_long hc) hr))
  have h := uniform_flat hv (fun _ => 1) h₁
  exact TMAdjoint.uniform_append (uniform_flat h _ h₂) (uniform hm hg hc hr hg₁)

end FourierSchur.OriginalAlphabet.ClockLift

end
end

-- Digital Pulse Edge TM Echo Cells
section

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
    2 * Real.exp (-(A+1+c+2)*L) ≤ Real.exp (-(A+c+2)*L) := by
  have he : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ Real.exp L * Real.exp (-(A+1+c+2)*L) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem double {C : Circuit N} {hb : 2 ≤ b} {h : widthAt b j ≤ N} {ε : ℝ}
    (e : Fin m ≃ Fin (widthAt b j)) (hc : Solves hb h C δ) (he : 2*δ ≤ ε) :
    let T := ordered e h C
    let hw := (physical_room e h).trans (Nat.le_add_right N N)
    let Y := logical e hw (twin T)
    Solves hb (physical_room e.symm hw) Y ε ∧
    PulseSparsePlace.Controls (ordered e (physical_room e.symm hw) Y) (trigger T) := by
  intro T hw Y
  have hc' : Solves hb (physical_room e.symm (physical_room e h))
      (logical e (physical_room e h) T) δ := by
    unfold T
    rw [inverse_logical]
    exact hc
  constructor
  · exact fun x => (physical_solves hc' x).trans he
  · unfold Y
    rw [inverse_order]
    exact Local.controls T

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
        (Real.exp (-(A+1+c+2)*L)) (Real.exp (-A*L)) := by
  obtain ⟨Z,hZ,_,_,hg⟩ := coefficient_plan
  obtain ⟨F,B,s,E,hF,hB,h⟩ :=
    direct_accepts hσ (by linarith : 0 < A+1) (by linarith : 0 < c)
  refine ⟨Z,hZ,Binary.Requests.uniform hZ,Binary.Requests.inverse hZ,F,B,s,E,hF,hB,?_⟩
  intro K g r b q L hrb hb hK hr hq hL hL' he hq' d
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hu : 0 < (A+2+4*c+2)/Real.log 2 := by positivity
  obtain ⟨hd,hrd,hbd,hqd,hm,hδ⟩ := fractional hA hc hL (by linarith) hrb hb hq he hq'
  have hz := hg r q d hr hq hrd hqd
  obtain ⟨N,hw,_,C,hc',hc₀⟩ := h b (Arithmetic.work d+ticks d) L hb hL he
    (clock_bound_width hA hc hL hL')
  have hs : Solves hb hw C (Real.exp (-(A+1+c+2)*L)) := fun x => (hc₀ x).1
  let T := ordered (tensor b d) hw C
  obtain ⟨hu',hf⟩ := double (tensor b d) hs (slack_two hL)
  obtain ⟨hp,hp'⟩ := at_request Z hr hrb hq hd
  obtain ⟨hpad,hcell⟩ := cell g hK hr hq hd hrb hb hbd hm hz hp hu' hf (Real.exp_pos _).le hδ
  have ht := Guard.device_calls K b (inletCount r d) q (loader Z (index r b q d)) (trigger T)
  have hcst := (Local.trigger_bound T).2
  unfold T at hcst
  rw [ordered_length] at hcst
  exact ⟨N,hw,C,hp',hc',hs,Local.controls T,hcst,Guard.device_length _ _ _ _ _ _,
    ht,Guard.inverted ht,hpad,Trace.permute _ ht,hcell⟩

end FourierSchur.DigitalPulse.Edge.Echo

end
end
