import FourierSchur.Recursion.MateOrder

-- Recursive Compiler Mate Parts
section

/-! A single generated Boolean function for both sides of the bijection. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

abbrev count (n d v : ℕ) := work n d v + fillCost n d v
def core (n d v : ℕ) := concatAt (work n d v) (scan n d v) (plug n d v)
def columns (n d v : ℕ) := placeBank (bits (d+n)) (result n d v)
def wires (n d v : ℕ) := joinAt (digitLength n (d+n))
  (interleave (bits (d+n)) (result n d v)) (interleave (bits (v+n)) (columns n d v))

theorem space_pos (hn : 2≤n) (d v : ℕ) : 0 < inputSize n d v :=
  (cosetDigit_pos hn (d:=d+n) (by omega)).trans_le (Nat.le_add_right _ _)

theorem core_safe (n d v : ℕ) : Live (inputSize n d v) (count n d v) (core n d v) := by
  apply concat_safe (scan_safe n d v)
  rw [last]
  exact plug_safe n d v

theorem wires_ready (n d v : ℕ) :
    Accepts (inputSize n d v + count n d v) (inputSize n d v) (wires n d v) := by
  rw [count,← Nat.add_assoc,last]
  have u := ready_result n d v
  exact join_safe (interleave_safe (fun j hj => (split_safe (u j hj)).1))
    (interleave_safe (fun j hj => (split_safe (u j hj)).2))

def exchange (hn : 2≤n) (d v : ℕ) : BinaryMap (inputSize n d v) (inputSize n d v) :=
  ⟨count n d v,core n d v,wires n d v,space_pos hn d v,core_safe n d v,wires_ready n d v⟩

theorem exchange_run (hn : 2≤n) (h : n=v*d) (p : Partition s r) :
    ComputesBits (exchange hn d v) (input r) (input s) := by
  intro y hx e
  obtain ⟨a,b⟩ := concat_run e
  rw [last] at b
  have u := plugged (scanned h p hx a) b
  have g (i : Fin n) := split_value (LabelRank.letter (values s i)).isLt (u i)
  have hr : storesLetters y (result n d v) (values s) := fun i => (g i).1
  have hc : storesLetters y (columns n d v) (Alternating.column s) := fun i => (g i).2
  exact (digitLetters_write hr).joined (digitLetters_write hc)

def switch (hn : 2≤n) (d v : ℕ) : Box :=
  ⟨bridgeRoom (exchange hn d v) (exchange hn d v),codec (exchange hn d v) (exchange hn d v)⟩

theorem fits (hn : 2≤n) (d v : ℕ) : inputSize n d v ≤ (switch hn d v).1 :=
  (Nat.le_add_right _ _).trans (bridgeSpan (exchange hn d v) (exchange hn d v))

theorem switch_run (hn : 2≤n) (h : n=v*d) (p : Partition s r) :
    run (switch hn d v).2 (ReachPad (fits hn d v) (ket (input r))) =
      ReachPad (fits hn d v) (ket (input s)) :=
  codec_run (exchange_run hn h p) (exchange_run hn h p.flip)

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Taps
section

/-! Convert the original-position field of a stable sort into the
same Fourier packet used in the sign computation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

theorem packet_pos (hn : 2≤n) : 0 < W n := by
  change 0 < (n*4+1)*Nat.clog 2 (n+1)
  exact Nat.mul_pos (by omega) (Nat.clog_pos (by decide) (by omega))

def permutation (hn : 2≤n) (d v : ℕ) : BinaryMap (inputSize n d v) (W n) where
  count := work n d v + 2
  rows := concatAt (work n d v) (scan n d v) firstPair
  out := Alternating.send n (finish n d v) (indices n d v)
  pos := packet_pos hn
  safe := concat_safe (scan_safe n d v) (firstPair_safe _)
  ready := by
    rw [← Nat.add_assoc,last]
    exact Alternating.send_safe (ranges n d v).2.1

theorem permutation_run (hn : 2≤n) (h : n=v*d) (p : Partition s r) :
    ComputesBits (permutation hn d v) (input r) (Alternating.packet n (order h p)) := by
  intro y hx e
  obtain ⟨u,w⟩ := concat_run e
  rw [last] at w
  exact Alternating.send_run (firstPair_run w) (scanned h p hx u).at_index

open RectRegisters (Item)
open RectMiddle (cfg)

def standardTags (n d : ℕ) :=
  placeBank (Grid.span n) (Grid.output n d false)

theorem standard_safe (n d : ℕ) :
    Available (W n+Grid.gateCost n) n (B n) (standardTags n d) := by
  have g := (stable_ranges (stable_before (Grid.sources (n:=n) le_rfl d false))).2.1
  apply lift_bank g
  unfold Grid.cursor Grid.gateCost Grid.price
  have he : W n = RectRegisters.W n := rfl
  omega

theorem standard_at (i : Item n d v) :
    line (standard (cfg i)) = RectWire.order i :=
  (RectWire.order_eq i).symm

theorem tags (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (Grid.gateCost n) (Grid.circuit n d) y)
    (j : Fin n) :
    Encodes y (B n) (standardTags n d j.val) (order h (standard (cfg i)) j).val := by
  obtain ⟨a,b⟩ := concat_run e
  obtain ⟨g,r⟩ := concat_run b
  obtain ⟨u,_⟩ := concat_run r
  have hz := firstPair_run (concat_run a).1
  have b : RecordInputs y (Grid.dataset h hd hv false i) (Grid.flags n false) (Grid.payload n d) := by
    intro l
    let z := RectWire.wide hd hv (Grid.cell h l)
    have z' := Grid.singleton_bit (y:=y) (Grid.flags n false l.val 0)
    rw [Grid.flags_run h hd hv i hx a g false l] at z'
    exact ⟨z',join_value (Grid.fits z.1) (fixedWord_run hz z.1.val (B n))
      (fixedWord_run hz z.2.val (B n))⟩
  obtain ⟨σ,_,v',ho,ht⟩ := stable_output b u
  have t := congrFun (Grid.recover h hd hv false i σ ho ht) j
  have eq : order h (standard (cfg i)) j = σ j := by
    apply (Grid.cell h).injective
    rw [locate,standard_at]
    exact t.symm
  rw [eq]
  exact (v' j).2.1

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Emit
section

/-! Binary random access to the canonical sign packet and the
dictionary used to look up arbitrary occupied cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}

def canonical (hn : 2≤n) (d : ℕ) : BinaryMap (W n) (W n) where
  count := Grid.gateCost n + 2
  rows := concatAt (Grid.gateCost n) (Grid.circuit n d) firstPair
  out := Alternating.send n (W n+Grid.gateCost n) (standardTags n d)
  pos := packet_pos hn
  safe := concat_safe (Grid.circuit_safe n d) (firstPair_safe _)
  ready := by
    rw [← Nat.add_assoc]
    exact Alternating.send_safe (standard_safe n d)

theorem canonical_run (hn : 2≤n) (h : n=v*d) (hd : d≤n) (hv : v≤n)
    (i : RectRegisters.Item n d v) : ComputesBits (canonical hn d) i.copyQ
      (Alternating.packet n (order h (standard (RectMiddle.cfg i)))) := by
  intro y hx e
  obtain ⟨u,w⟩ := concat_run e
  exact Alternating.send_run (firstPair_run w) (tags h hd hv i hx u)

theorem canonical_print (hf : Fast f) (hg : Fast g) (hn : ∀ i, 2≤f i) :
    BinaryPrinted (fun j => canonical (hn j) (g j)) := by
  have a := hf.comp TMPair.unpair.fst
  have b := hg.comp TMPair.unpair.fst
  exact ⟨nplus (Grid.gateCost_fast hf) (fast_const 2),
    concat_fast (Grid.gateCost_fast a) (Grid.circuit_fast a b) firstPair_fast,
    Alternating.send_fast a (nplus (recordSize_fast.comp a) (Grid.gateCost_fast a))
      (placeBank_fast (Grid.span_fast a) (Grid.col_fast a b false))⟩

theorem width_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => keyWidth (f j) (g j) (u j)) :=
  Alternating.span_fast (nplus hg hf) (nplus hu hf)
theorem size_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => inputSize (f j) (g j) (u j)) :=
  Alternating.post_fast hf (nplus hg hf) (nplus hu hf)
theorem probe_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => probe (f j) (g j) (u j)) := by
  intro i hi j hj
  have hw := size_fast hf hg hu
  exact joinAt_fast (index_fast.comp (nplus hg hf))
    (fixedWord_fast hw (TMDiv.nat_mod.comp (hi.pair hg)))
    (fixedWord_fast hw (TMDiv.nat_div.comp (hi.pair hg))) hj
theorem fee_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => fee (f j) (g j) (u j)) :=
  GroupQuery.fee_fast hf hf (width_fast hf hg hu) (fast_const 0)
theorem begin_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => beginAt (f j) (g j) (u j)) :=
  nplus (size_fast hf hg hu) (fast_const 2)
theorem cursor_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => cursor (f j) (g j) (u j)) :=
  nplus (begin_fast hf hg hu) (fee_fast hf hg hu)
theorem price_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => price (f j) (g j) (u j)) :=
  stableCost_fast hf (fast_const 1) (width_fast hf hg hu)
theorem finish_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => finish (f j) (g j) (u j)) :=
  nplus (cursor_fast hf hg hu) (price_fast hf hg hu)

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Wires
section

/-! Uniform generation of the common scan, its retained sorting indices
and the selector for padding the complement. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}

theorem work_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => work (f j) (g j) (u j)) :=
  nplus (nplus (fast_const 2) (fee_fast hf hg hu)) (price_fast hf hg hu)
theorem flags_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => flags (f j) (g j) (u j)) :=
  fun {_} hi {_} _ => GroupQuery.hit_fast (begin_fast hf hg hu) hf hf
    (width_fast hf hg hu) (fast_const 0) hi
theorem scan_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    TableRows (fun j => scan (f j) (g j) (u j)) := by
  have b : BinaryBank (fun _ : ℕ => Grid.blank) := fun {_} _ {_} _ => fast_const 0
  have m : TableRows (fun j => ask (f j) (g j) (u j)) :=
    fun {_} hi => GroupQuery.records_fast (begin_fast hf hg hu) hf hf
      (width_fast hf hg hu) (fast_const 0)
      (Alternating.label_fast hf (nplus hg hf) (nplus hu hf)) b (probe_fast hf hg hu) hi
  exact fun {_} hi => concat_fast (nplus (fast_const 2) (fee_fast hf hg hu))
    (concat_fast (fast_const 2) firstPair_fast m)
    (stableRows_fast (cursor_fast hf hg hu) hf (fast_const 1)
      (width_fast hf hg hu) (flags_fast hf hg hu) (probe_fast hf hg hu)) hi

theorem bank_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => bank (f j) (g j) (u j)) :=
  stableBank_fast (cursor_fast hf hg hu) hf (fast_const 1)
    (width_fast hf hg hu) (flags_fast hf hg hu) (probe_fast hf hg hu)
theorem skip_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    TableBits (fun j => skip (f j) (g j) (u j)) :=
  fun {_} hi => keyBank_fast (width_fast hf hg hu) hf (bank_fast hf hg hu) hi (fast_const 0)
theorem stride_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => stride (f j) (g j) (u j)) :=
  nprod (fast_const 4) (width_fast hf hg hu)
theorem filler_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => filler (f j) (g j) (u j)) :=
  fun {_} hi {_} hj => joinAt_fast (index_fast.comp (nplus hg hf))
    (fixedWord_fast (size_fast hf hg hu) (nplus hg hi))
    (fixedWord_fast (size_fast hf hg hu) (nplus hu hi)) hj
theorem plug_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    TableRows (fun j => plug (f j) (g j) (u j)) := by
  intro i hi
  apply tile_fast (f:=fun q j => moveRows (start (f q) (g q) (u q) j)
    (skip (f q) (g q) (u q) j) (filler (f q) (g q) (u q) j)
    (bank (f q) (g q) (u q) j)) (stride_fast hf hg hu) hi
  intro j k hj hk
  exact move_fast (nplus (finish_fast hf hg hu) (nprod (stride_fast hf hg hu) hj))
    (skip_fast hf hg hu hj) (filler_fast hf hg hu hj) (bank_fast hf hg hu hj) hk

theorem result_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => result (f j) (g j) (u j)) :=
  fun {_} hi {_} hj => moved_fast
    (nplus (finish_fast hf hg hu) (nprod (stride_fast hf hg hu) hi)) hj

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Print
section

/-! The same binary parameters print all the forward and reverse gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}

theorem exchange_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    BinaryPrinted (fun j => exchange (hn j) (g j) (u j)) := by
  have a := hf.comp TMPair.unpair.fst
  have b := hg.comp TMPair.unpair.fst
  have e := hu.comp TMPair.unpair.fst
  have t := index_fast.comp (nplus b a)
  have r : BinaryBank _ := result_fast a b e
  exact ⟨nplus (work_fast hf hg hu) (nprod (stride_fast hf hg hu) hf),
    concat_fast (work_fast a b e) (scan_fast a b e) (plug_fast a b e),
    joinAt_fast (digitLength_fast a (nplus b a)) (interleave_fast t r)
      (interleave_fast (index_fast.comp (nplus e a)) (placeBank_fast t r))⟩

theorem permutation_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    BinaryPrinted (fun j => permutation (hn j) (g j) (u j)) := by
  have a := hf.comp TMPair.unpair.fst
  have b := hg.comp TMPair.unpair.fst
  have e := hu.comp TMPair.unpair.fst
  exact ⟨nplus (work_fast hf hg hu) (fast_const 2),
    concat_fast (work_fast a b e) (scan_fast a b e) firstPair_fast,
    Alternating.send_fast a (finish_fast a b e)
      (placeBank_fast (width_fast a b e) (bank_fast a b e))⟩

theorem switch_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun j => switch (hn j) (g j) (u j)) := by
  have w := size_fast hf hg hu
  have p := exchange_print hf hg hu hn
  have z := codec_print w w p p
  exact ⟨bridgeRoom_fast w w p p,z,TMAdjoint.uniform_dagger z⟩

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Cost
section

/-! Explicit charge for dictionary, sort, fillers, and both copies
of the computation in the clean implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
open Grid (scale)

theorem size_bound (hd : d≤n) (hv : v≤n) : inputSize n d v ≤ 2*scale n := by
  have a := Alternating.payload_limit (n:=n) (d:=d+n) (by omega)
  have b := Alternating.payload_limit (n:=n) (d:=v+n) (by omega)
  unfold inputSize post
  omega
theorem width_bound (hd : d≤n) (hv : v≤n) : keyWidth n d v ≤ 2*(B n+1) := by
  have a := Alternating.digit_limit (n:=n) (d:=d+n) (by omega)
  have b := Alternating.digit_limit (n:=n) (d:=v+n) (by omega)
  unfold keyWidth span
  omega

theorem work_bound (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    work n d v ≤ 1102*scale n := by
  have t := width_bound hd hv
  have a : joinMass (n+n) (keyWidth n d v) 0 ≤ 8*scale n := by
    change (n+n)*(keyWidth n d v+0+B (n+n)+1)*B (n+n)^2 ≤ _
    have w : B (n+n) ≤ B n+1 := Grid.twice n
    calc
      _ ≤ (n+n)*(4*(B n+1))*(B n+1)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left w _)
      _ = _ := by change _ = 8*(n*(B n+1)^3); ring
  have b : joinMass n 1 (keyWidth n d v) ≤ 4*scale n := by
    change n*(1+keyWidth n d v+B n+1)*B n^2 ≤ _
    calc
      _ ≤ n*(4*(B n+1))*(B n+1)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = _ := by change _ = 4*(n*(B n+1)^3); ring
  have e := (answerCost_bound (show 2≤n+n by omega) (keyWidth n d v) 0).trans
    (Nat.mul_le_mul_left 125 a)
  have f := (stableCost_bound hn 1 (keyWidth n d v)).trans (Nat.mul_le_mul_left 25 b)
  have g := (Grid.basics n).1
  unfold work price fee GroupQuery.fee
  omega

theorem count_bound (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    count n d v ≤ 1110*scale n := by
  have t := width_bound hd hv
  have f : fillCost n d v ≤ 8*scale n := by
    rw [fillCost,Nat.mul_comm]
    change n*stride n d v ≤ 8*(n*(B n+1)^3)
    rw [Nat.mul_left_comm 8]
    exact Nat.mul_le_mul_left _ ((show stride n d v ≤ 8*(B n+1) by unfold stride;omega).trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))
  have := work_bound hn hd hv
  unfold count
  omega

theorem switch_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    (switch hn d v).1 + (switch hn d v).2.length ≤ 29000*scale n := by
  have a := (Grid.basics n).1
  have c := count_bound hn hd hv
  have b := size_bound hd hv
  have e : (switch hn d v).2.length ≤
      12*(count n d v+count n d v)+inputSize n d v+2*inputSize n d v :=
    codec_fee (exchange hn d v) (exchange hn d v)
  change inputSize n d v + inputSize n d v + count n d v + count n d v + 3 +
    (switch hn d v).2.length ≤ _
  omega

end FourierSchur.RecursiveCompiler.Complement

end
end
