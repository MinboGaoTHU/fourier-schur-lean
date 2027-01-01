import FourierSchur.Uniformity.PositiveDrive
import FourierSchur.MatrixMultiplication.Bill
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Uniformity.PositiveLoad
import FourierSchur.Uniformity.PositiveOracleStable
import FourierSchur.Uniformity.PositiveReindex
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Uniformity.RefineLookup

-- Main Count Sort TM
section

/-! # Uniform binary printers for both directions of the mode permutation -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Route
open NandCompiler (zeros)
variable {u : ℕ → Bool} {x : Labels m} {y : Fin m → BitVec n}

theorem src_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => src (f q) (g q)) := nplus (nprod hf hg) (nprod hf (bits_compute hf).binary)

theorem body_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => body (f q) (g q) (h q)) :=
  nplus (nplus (nprod hf hg) hh) (nprod hf (bits_compute hf).binary)

theorem part_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => part (f q) (g q) (h q)) :=
  nplus (body_fast hf hg hh) (nprod hf (bits_compute hf).binary)

theorem dst_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => dst (f q) (g q) (h q)) :=
  nplus (part_fast hf hg hh) (nprod hf (bits_small.binary.comp hf))

theorem forward_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hm : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => forward (hm q) (g q) (h q)) := by
  have hu := TMPair.unpair.fst
  have ha := hf.comp hu
  have hb := hg.comp hu
  have hc := hh.comp hu
  have hw := (bits_compute ha).binary
  have hs := src_fast ha hb
  have hz := nprod ha hb
  have hx : BinaryBank (fun z : ℕ => inputX (f z.unpair.1) (g z.unpair.1)) :=
    fun {_} hi => wordAt_fast hz hw hi
  have hy : BinaryBank (fun z : ℕ => inputY (g z.unpair.1)) :=
    fun {_} hi => wordAt_fast (fast_const 0) hb hi

  have hd : BinaryBank (fun z : ℕ => sortedData (f z.unpair.1) (g z.unpair.1)) :=
    fun {_} hi => stableBank_fast hs ha hw hb hx hy hi
  have he : TableBits (fun z : ℕ => fun _ => src (f z.unpair.1) (g z.unpair.1)) :=
    fun {_} _ => hs
  have hp : TableBits (fun z : ℕ => fun i => f z.unpair.1*g z.unpair.1+i) :=
    fun {_} hi => nplus hz hi
  refine ⟨stableCost_fast hf (bits_compute hf).binary hg,?_,?_⟩
  · exact fun {_} hi => stableRows_fast hs ha hw hb hx hy hi
  · have hdata : TableBits _ := interleave_fast hb hd
    have hsorted : TableBits _ := interleave_fast hw (keyBank_fast hb ha hd)
    have hmeta : TableBits _ := interleave_fast (bits_small.binary.comp ha) (placeBank_fast hb hd)
    have hfirst : TableBits _ := joinAt_fast (B:=fun z _ => src (f z.unpair.1) (g z.unpair.1)) hz hdata he
    have hsecond : TableBits _ := joinAt_fast (nplus hz hc) hfirst hsorted
    have hthird : TableBits _ := joinAt_fast (body_fast ha hb hc) hsecond hp
    have hlast : TableBits _ := joinAt_fast (part_fast ha hb hc) hthird hmeta
    exact fun {_} hi => hlast hi

theorem backward_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hm : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => backward (hm q) (g q) (h q)) := by
  have hu := TMPair.unpair.fst
  have ha := hf.comp hu
  have hb := hg.comp hu
  have hc := hh.comp hu
  have hw := bits_small.binary.comp ha
  have hs := dst_fast ha hb hc
  have hx : BinaryBank (fun z : ℕ => wordAt (part (f z.unpair.1) (g z.unpair.1)
      (h z.unpair.1)) (ix (f z.unpair.1))) :=
    fun {_} hi => wordAt_fast (part_fast ha hb hc) hw hi

  have hy : BinaryBank (fun z : ℕ => inputY (g z.unpair.1)) :=
    fun {_} hi => wordAt_fast (fast_const 0) hb hi
  have hd : BinaryBank (fun z : ℕ => restored (f z.unpair.1) (g z.unpair.1) (h z.unpair.1)) :=
    fun {_} hi => stableBank_fast hs ha hw hb hx hy hi
  have hp : TableBits (fun z : ℕ => fun i => body (f z.unpair.1) (g z.unpair.1)
      (h z.unpair.1) + i) := fun {_} hi => nplus (body_fast ha hb hc) hi
  refine ⟨stableCost_fast hf (bits_small.binary.comp hf) hg,?_,?_⟩
  · exact fun {_} hi => stableRows_fast hs ha hw hb hx hy hi
  · exact fun {_} hi => joinAt_fast (nprod ha hb) (interleave_fast hb hd) hp hi

end Route

end FourierSchur.MainCount

end
end

-- Main Grover Stitch TM
section

/-! # Uniform generation on the final shared width -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place)
variable {x : ℕ → ℕ}

theorem stitch_print (hn : Fast f) (ht : Fast g) (hb : Fast h) (ha : Fast l) (hr : Fast e)
    (hw : Fast s) (hp : Fast j)
    {A : ∀ i, Circuit (f i+g i+(h i+l i))} {T : ∀ i, Circuit (h i+l i+x i)}
    {C : ∀ i, Circuit (f i)} (hA : Uniform parameters _ A) (hT : Uniform parameters _ T)
    (hC : Uniform parameters _ C) (hm : ∀ i, 0<g i) (hz : ∀ i, f i+g i+6≤e i)
    (hu : ∀ i, x i≤e i) (he : ∀ i, f i+g i+e i+l i=f i+s i) :
    Uniform parameters (fun i => f i+s i+h i)
      (fun i => stitch (A i) (T i) (C i) (hm i) (hz i) (hu i) (he i) (j i)) := by
  have hN := nplus hn ht
  have hB := nplus hb ha
  have hD := queue_print hB hN hr hT hu
  have hG := iter_print hn hN hB hr hp hA (fun i => Nat.lt_add_of_pos_right (hm i)) hz
  have hQ := TMAdjoint.uniform_append (TMAdjoint.uniform_append hD hG)
    (TMAdjoint.uniform_dagger hD)
  exact TMAdjoint.uniform_append (align_print he (desk_print (nplus hN hr) hb ha hQ))
    (flat_print (flat_print hC hn hw) (nplus hn hw) hb)

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Tape
section

/-! # Chronological left corrections and amplitudes at each occupied prefix -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

def psTrack (T : psBand m r w) (k : ℕ) (z : Bits m) (l : ℕ) : Bits (pmWidth r w) :=
  if l≤k then pmBits (psLeft T z l) else zeros _

def psTape (T : psBand m r w) (k e : ℕ) (z : Bits m) :=
  psRecords (psTrack T k z) (psSite T) z e

def psAmplitude (T : psBand m r w) (L : ℕ) (a b : Fin r) (z : Bits m) (i : Fin m) : Bool → ℂ :=
  psAmp (psCurrent T i L a b (psLeft T z i.val))

def psWave (T : psBand m r w) (L : ℕ) (a b : Fin r) (e k : ℕ) :=
  ∑ z : Bits k, COneTree.branch (psAmplitude T L a b) k z • ket (psTape T k e (extend z))

theorem psBits_zero (r w : ℕ) :
    pmBits (CTwoBase.zero (Fin r) w) = zeros (pmWidth r w) := by
  change SchurCode.pack (fun _ : Fin r => SchurCode.pack
    (fun _ : Fin r => code (0 : BitVec (2*w+4)))) = zeros _
  funext i
  obtain ⟨⟨a,i⟩,rfl⟩ := (finProdFinEquiv : Fin r × Fin (r*(2*w+4)) ≃ Fin (r*(r*(2*w+4)))).surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := (finProdFinEquiv : Fin r × Fin (2*w+4) ≃ Fin (r*(2*w+4))).surjective i

  rw [SchurCode.pack_bit,SchurCode.pack_bit]
  change (0 : BitVec (2*w+4)).getLsbD j.val = false
  simp

theorem psTape_zero (T : psBand m r w) (z : Bits m) (e : ℕ) :
    psTape T 0 e z = psRackBits (pmWidth r w) e (psSite T) z := by
  have h : psTrack T 0 z = fun _ => zeros _ := by
    funext l
    cases l <;> simp [psTrack,psLeft,psBits_zero]
  rw [psTape,h]
  rfl

theorem psWave_zero (T : psBand m r w) (L : ℕ) (a b : Fin r) (e : ℕ) :
    psWave T L a b e 0 = ket (psRackBits (pmWidth r w) e (psSite T) (zeros m)) := by
  simp only [psWave,Fintype.sum_unique,extend_empty,psTape_zero,COneTree.branch,one_smul]

theorem psLeft_previous (T : psBand m r w) (z : Bits m) (i : Fin m) (f : Bool)
    (hk : k≤ i.val) :
    psLeft T (Function.update z i f) k = psLeft T z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : k<m := by omega
    have hne : (⟨k,he⟩:Fin m) ≠ i := by intro h; have hh := congrArg Fin.val h; simp only at hh; omega
    simp only [psLeft,dif_pos he,ih (by omega),Function.update_of_ne hne]

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Wrap
section

/-! # Regrouping clean scratch without moving the retained register -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open TMAdjoint (uniform_append uniform_dagger)
open Control GridFlagAux CountErase CountPhase
open ExactThree (zeroBits ket_norm)
open BinaryQFT (number label transform)
variable {a b κ : ℕ} {f g r s : Circuit n} {δ : ℝ}
variable {B W K : ℕ → ℕ} {F G : ∀ q, Circuit (W q)} {J : ∀ q, Fin (B q)}

theorem mdBranch_zero (v : Space n) : branch (zeroBits 0) v = v := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,branch_ket]
  apply Finset.sum_congr rfl
  intro x _
  have h : join x (zeroBits 0) = x := by
    funext i
    exact join_left x (zeroBits 0) i
  rw [h]

theorem mdTransport (e : n+3=N) (c : Circuit (n+3+b)) (i : Bits b) (v : Space n)
    (h : ‖run c (branch i (clean n 3 v)) - branch (zeroBits b) (clean n 3 v)‖ ≤ δ)
    (hl : n≤N) :
    ‖run (cast (congrArg Circuit (congrArg (· + b) e)) c) (branch i (ReachPad hl v)) -
      branch (zeroBits b) (ReachPad hl v)‖ ≤ δ := by
  subst N
  rw [ReachPad_add]
  exact h

def mdWrap (c : Circuit (n+a+3+b)) : Circuit (n+(a+3)+b) :=
  cast (congrArg Circuit (congrArg (· + b) (Nat.add_assoc n a 3))) c

theorem mdWrap_run (c : Circuit (n+a+3+b)) (i : Bits b) (v : Space n)
    (h : ‖run c (branch i (clean (n+a) 3 (clean n a v))) -
      branch (zeroBits b) (clean (n+a) 3 (clean n a v))‖ ≤ δ) :
    ‖run (mdWrap (n:=n) (a:=a) c) (branch i (clean n (a+3) v)) -
      branch (zeroBits b) (clean n (a+3) v)‖ ≤ δ := by
  have ht := mdTransport (Nat.add_assoc n a 3) c i (clean n a v) h (by omega)
  rw [← ReachPad_add,ReachPad_comp,ReachPad_add] at ht
  exact ht

theorem mdWrap_length (c : Circuit (n+a+3+b)) : (mdWrap (n:=n) (a:=a) c).length = c.length := by
  have he {m N : ℕ} (u : m=N) (d : Circuit m) :
      (cast (congrArg Circuit u) d).length = d.length := by subst N; rfl
  exact he (congrArg (· + b) (Nat.add_assoc n a 3)) c

theorem mdWrap_print {A : ℕ → ℕ} {C : ∀ q, Circuit (W q+A q+3+B q)}
    (h : Uniform parameters (fun q => W q+A q+3+B q) C) :
    Uniform parameters (fun q => W q+(A q+3)+B q)
      (fun q => mdWrap (n:=W q) (a:=A q) (C q)) := by
  have he {V U : ℕ → ℕ} (e : ∀ q, V q=U q) {D : ∀ q, Circuit (V q)}
      (hD : Uniform parameters V D) :
      Uniform parameters U (fun q => cast (congrArg Circuit (e q)) (D q)) := by
    obtain rfl := funext e
    exact hD
  exact he (fun q => congrArg (· + B q) (Nat.add_assoc (W q) (A q) 3)) h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append
section

/-! # Reversible extension of the keys by one sorted column of bits -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (join)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (Packed Tableau)
open RefineCode (Sites Keys order)
open RefineKeys (append)
open PSOrder (readsKey readsFlag flagFits readsJoint readsPack packAt)
open scoped Classical
variable {n d h m N : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}
variable {f g e : ℕ → ℕ}

open PSAppend (restore extract restore_run extract_run restore_print extract_print)

def psAppend (n d h : ℕ) (c : Bool) (hn : 2≤n) :
    BinaryMap (psSpan n d h+n) (psSpan n d (h+1)) :=
  (PSAppend.zip n d h hn).comp
    ((BinaryMap.fst (psSpan_pos hn d h) n).pair
      ((restore n d h hn).comp ((psOrder n d h c hn).pair
        (BinaryMap.snd (psSpan n d h) (by omega : 0<n)))))

def psUnappend (n d h : ℕ) (c : Bool) (hn : 2≤n) :
    BinaryMap (psSpan n d (h+1)) (psSpan n d h+n) :=
  ((BinaryMap.fst (psSpan_pos hn d h) n).pair
    ((extract n d h hn).comp (psOrder n d h c hn))).comp (PSAppend.unzip n d h hn)

theorem psAppend_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (psAppend n d h c hn)
      (join (psSource J K) (Z ∘ order (psOrderSites c J) K)) (psSource J (append K Z)) := by
  let W := Z ∘ order (psOrderSites c J) K
  exact (PSAppend.zip_run hn J K Z).comp
    ((ComputesBits.fst (psSpan_pos hn d h) (psSource J K) W).pair
      ((restore_run hn c J K Z W).comp ((psOrder_run hn c J K W).pair
        (ComputesBits.snd (by omega) (psSource J K) W))))

theorem psUnappend_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (psUnappend n d h c hn)
      (psSource J (append K Z)) (join (psSource J K) (Z ∘ order (psOrderSites c J) K)) :=
  ((ComputesBits.fst (psSpan_pos hn d h) (psSource J K) Z).pair
    ((extract_run hn c J K Z).comp (psOrder_run hn c J K Z))).comp
      (PSAppend.unzip_run hn J K Z)

theorem psAppend_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psAppend (f q) (g q) (e q) c (hn q)) := by
  have hs := psSpan_fast hf hg he
  have ht := PSOrder.input_fast hf hg he
  have hw := PSAppend.order_span_fast hf hg he
  have hp := BinaryPrinted.fst (fun q => psSpan_pos (hn q) (g q) (e q)) f
  have hz := BinaryPrinted.snd hs (fun q => by have := hn q; omega : ∀ q, 0<f q)
  have hr := (restore_print hf hg he hn).comp
    ((psOrder_print hf hg he c hn).pair hz ht hw) ht (nplus hw hf)
  exact (PSAppend.zip_print hf hg he hn).comp (hp.pair hr ht hs) ht ht

theorem psUnappend_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psUnappend (f q) (g q) (e q) c (hn q)) := by
  have hs := psSpan_fast hf hg he
  have ht := PSOrder.input_fast hf hg he
  have hw := PSAppend.order_span_fast hf hg he
  have hp := BinaryPrinted.fst (fun q => psSpan_pos (hn q) (g q) (e q)) f
  have hz := (extract_print hf hg he hn).comp (psOrder_print hf hg he c hn) ht hw
  exact (hp.pair hz ht hs).comp (PSAppend.unzip_print hf hg he hn)
    (psSpan_fast hf hg (nplus he (fast_const 1))) ht

theorem psAppend_bound (hn : 2≤n) (d h : ℕ) (c : Bool) :
    (psAppend n d h c hn).count ≤ 75*joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by
  have hb : bits (n+1) ≤ bits n + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have hp : n ≤ 2^bits n := Nat.le_pow_clog (by decide) _
    omega
  have hm : joinMass n (bits (n+1)) 1 ≤ joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by
    have hp : 0 < bits n := Nat.clog_pos (by decide) hn
    unfold joinMass psKeyWidth psBlockWidth psPayloadWidth
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have ha := psOrder_bound hn d h c
  have hs := (stableCost_bound hn (bits (n+1)) 1).trans (Nat.mul_le_mul_left 25 hm)
  change 0 + ((psOrder n d h c hn).count + 0 + stableCost n (bits (n+1)) 1) + 0 ≤ _
  omega

theorem psUnappend_bound (hn : 2≤n) (d h : ℕ) (c : Bool) :
    (psUnappend n d h c hn).count ≤ 50*joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by
  change 0 + (0 + ((psOrder n d h c hn).count + 0)) ≤ _
  simpa only [Nat.zero_add,Nat.add_zero] using psOrder_bound hn d h c

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Ticks
section

/-! # A uniform two-operation circuit for the two shifted coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

def tick (n d h L : ℕ) (b : Bool) : BinaryMap (psOrderWidth n d h) (L+2) where
  count := 2+exprFee (L+2) (shift b)
  rows := concatAt 2 firstPair
    (exprRows (psOrderWidth n d h) (L+2) (env n d h) (psOrderWidth n d h+2) (shift b))
  out := exprPort (psOrderWidth n d h) (L+2) (env n d h) (psOrderWidth n d h+2) (shift b)
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (expr_safe _ (Nat.succ_pos _) le_rfl (env_safe _ _ _ _))
  ready := by
    rw [← Nat.add_assoc]
    exact expr_before _ le_rfl (env_safe _ _ _ _)

theorem tick_run (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (L : ℕ) (i : Fin n) (b : Bool) :
    ComputesBits (tick n d h L b) (psOrderEntry c J K Z i)
      (code ((CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L i).1 b)) := by
  intro v hx hr
  obtain ⟨hz,hu⟩ := concat_run hr
  have he := expr_run (shift b) (Nat.succ_pos _) (firstPair_run hz)
    (env_read c i hx (firstPair_run hz) L) hu
  rw [shift_eval] at he
  simp only [CBuildLists.encoded,RefineLists.coord]
  exact stores_code.mp he

theorem env_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (r : Arg) :
    TableBits (fun q => env (f q) (g q) (e q) r) := by
  have hw := psOrderWidth_fast hf hg he
  intro i hi
  cases r
  · exact fixedWord_fast hw hf hi
  · exact zeroHigh_fast hw (index_fast.comp hf)
      (beyond_fast (fast_const 1) literalTable) hi
  · exact zeroHigh_fast hw (index_fast.comp hf) (keyAt_fast hf literalTable) hi

theorem tick_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a) (b : Bool) :
    BinaryPrinted (fun q => tick (f q) (g q) (e q) (a q) b) := by
  have h₁ := hf.comp TMPair.unpair.fst
  have h₂ := hg.comp TMPair.unpair.fst
  have h₃ := he.comp TMPair.unpair.fst
  have hp := psOrderWidth_fast h₁ h₂ h₃
  have hs := nplus hp (fast_const 2)
  have hw := PS.tick_fast (ha.comp TMPair.unpair.fst)
  exact ⟨nplus (fast_const 2) (exprFee_fast (shift b) (PS.tick_fast ha)),
    concat_fast (fast_const 2) firstPair_fast
      (exprRows_fast (shift b) hs hp hw (env_fast h₁ h₂ h₃)),
    exprPort_fast (shift b) hs hp hw (env_fast h₁ h₂ h₃)⟩

theorem tick_bound (n d h L : ℕ) (b : Bool) :
    (tick n d h L b).count ≤ 2+48*(L+3)^2 := by
  have he := expr_bound (shift b) (L+2)
  rw [show exprCap (shift b) = 48 by cases b <;> rfl] at he
  exact Nat.add_le_add_left he 2

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Sort
section

/-! # Uniform reversible sorter on complete refinement keys -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open NandCompiler (join ket zeros)
open GridFlagAux Control ShuffleLift
open SmallCycleControl (bits)
open LabelConversion (Tableau)
open Tableaux (SYT)
open RefineCode (Keys sites consecutive)
open RefineKeys (weight)
open scoped Classical InnerProductSpace
variable {n d h m N w a b : ℕ} {δ ε : ℝ}
variable {f g e l t : ℕ → ℕ}

variable {L : ℕ}

def psSortMass (n d L : ℕ) := n*(bits n + bits d + 4*L + 1)*bits n^2

def psSortRoom (n d L : ℕ) :=
  psSpan n d (4*L) + psSortedWidth n d (4*L) + 203*psSortMass n d L + 3

theorem psSortRoom_fit (n d L : ℕ) :
    psSpan n d (4*L) + n*bits n ≤ psSortRoom n d L := by
  change psSortedWidth n d (4*L) ≤ _
  unfold psSortRoom
  omega

theorem psSort_counts (hn : 2≤n) (hd : 2≤d) (L : ℕ) :
    (psSort (4*L) hn hd).count + (psUnsort (4*L) hn hd).count ≤ 203*psSortMass n d L := by
  refine (Nat.add_le_add (psSort_size (4*L) hn hd) (psUnsort_size (4*L) hn hd)).trans_eq ?_
  unfold psSortMass
  ring

theorem psSort_bridge (hn : 2≤n) (hd : 2≤d) (L : ℕ) :
    bridgeRoom (psSort (4*L) hn hd) (psUnsort (4*L) hn hd) ≤ psSortRoom n d L := by
  unfold bridgeRoom psSortRoom
  have hc := psSort_counts hn hd L
  omega

theorem psSortRoom_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psSortRoom (f q) (g q) (e q)) := by
  have hn := bits_small.binary.comp hf
  have hd := bits_small.binary.comp hg
  have hh := nprod (fast_const 4) he
  have hm := nprod (nprod hf (nplus (nplus (nplus hn hd) hh) (fast_const 1))) (nprod hn hn)
  have hr : Fast (fun q => psSortMass (f q) (g q) (e q)) := by
    unfold psSortMass
    simp only [sq]
    exact hm
  exact nplus (nplus (nplus (psSpan_fast hf hg hh) (psSortedWidth_fast hf hg hh))
    (nprod (fast_const 203) hr)) (fast_const 3)

def psSortCodec (hn : 2≤n) (hd : 2≤d) (L : ℕ) (hN : psSortRoom n d L ≤ N) : Circuit N :=
  widen ((psSort_bridge hn hd L).trans hN) (codec _ _)

theorem psSortCodec_run (hn : 2≤n) (hd : 2≤d) (L : ℕ) (hN : psSortRoom n d L ≤ N) :
    psSortExact n d (4*L) (psSortCodec hn hd L hN) :=
  fun J K => psCodec_run ((psSort_bridge hn hd L).trans hN)
    (psSort_run (4*L) hn hd J K) (psUnsort_run (4*L) hn hd J K)

theorem psSortCodec_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hN : ∀ q, psSortRoom (f q) (g q) (e q) ≤ l q) :
    Uniform parameters l (fun q => psSortCodec (hn q) (hd q) (e q) (hN q)) := by
  have hh := nprod (fast_const 4) he
  exact widen_uniform (codec_print (psSpan_fast hf hg hh) (psSortedWidth_fast hf hg hh)
    (psSort_print hf hg hh hn hd) (psUnsort_print hf hg hh hn hd)) hl
      (fun q => (psSort_bridge (hn q) (hd q) (e q)).trans (hN q))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Decode
section

/-! # Complete inverse refinement decoder on all Schur labels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

theorem rfInitial (J : Tableau n d) (T : SYT J.1) :
    rfPrefixBits J 0 T = join (decodeData J) (zeros (n*bits n)) := by
  unfold rfPrefixBits
  apply congrArg (join (decodeData J))
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (bits n) ≃ Fin (n*bits n)).surjective i
  have h : rfHistory 0 T a.val=0 := by simp [rfHistory]
  have he := SchurCode.pack_bit (fun j : Fin n =>
    BitCircuit.code (BitVec.ofNat (bits n) (rfHistory 0 T j.val))) a b
  apply he.trans
  rw [h]
  change (0:ℕ).testBit b.val=false
  simp

def rfDecode (n d q : ℕ) :=
  rfDecoder (rfRoom_fit n d (rfBudget n q)) (rfPrepare n d (rfBudget n q))

abbrev rfDecodeWidth (n d q : ℕ) := rfDecoderWidth n d (rfRoom n d (rfBudget n q))

theorem rfDecode_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    ∃ R : BlockFlow (rfDecodeWidth n d q), R.Implements (rfDecode n d q) (1/(q:ℝ)) ∧
      JoinerColumns n d R := by
  let p := rfBudget n q
  obtain ⟨R,hr,hs⟩ := rfPrepare_action n d p
  apply rfDecoder_action (rfRoom_fit n d p) hn hd (hr.mono (rfError_bound n hq))
  intro J
  have he := hs J.2
  unfold rfPath at he
  rw [rfInitial] at he
  exact he

theorem rfDecodeWidth_fast (hn : Fast n') (hd : Fast d') (hq : Fast t') :
    Fast (fun i => rfDecodeWidth (n' i) (d' i) (t' i)) :=
  rfDecoderWidth_fast hn hd (rfRoom_fast hn hd (rfBudget_fast hn hq))

theorem rfDecode_print (hn : Fast n') (hd : Fast d') (hq : Fast t')
    (hn' : ∀ i,2≤n' i) (hd' : ∀ i,2≤d' i) :
    Uniform parameters (fun i => rfDecodeWidth (n' i) (d' i) (t' i))
      (fun i => rfDecode (n' i) (d' i) (t' i)) :=
  rfDecoder_print hn hd (rfRoom_fast hn hd (rfBudget_fast hn hq))
    (fun _ => rfRoom_fit _ _ _) hn' hd'
    (rfPrepare_print hn hd (rfBudget_fast hn hq) (fun i => lt_of_lt_of_le (by decide) (hn' i)))
end FourierSchur.SmallUniform

end
end

-- Main Count Circuit
section

/-! # Permutation circuit on the common register and sorted sector -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Route
open NandCompiler (zeros)
variable {u : ℕ → Bool} {x : Labels m} {y : Fin m → BitVec n}

abbrev extra (m n : ℕ) := stableCost m (bits m) n + stableCost m (ix m) n + 3
abbrev room (m n t : ℕ) := src m n + dst m n t + extra m n

theorem fit (hm : 2 ≤ m) (n t : ℕ) :
    bridgeRoom (forward hm n t) (backward hm n t) ≤ room m n t := by
  unfold bridgeRoom room extra
  change src m n + dst m n t + stableCost m (bits m) n + stableCost m (ix m) n + 3 ≤ _
  omega

def circuit (hm : 2 ≤ m) (n t : ℕ) :=
  widen (fit hm n t) (codec (forward hm n t) (backward hm n t))

theorem fitLeft (m n t : ℕ) : src m n ≤ room m n t := by unfold room; omega
theorem fitRight (m n t : ℕ) : dst m n t ≤ room m n t := by unfold room; omega

theorem act (hm : 2 ≤ m) (t : ℕ) (x : Labels m) (y : Fin m → BitVec n) :
    Model.run (circuit hm n t) (ReachPad (fitLeft m n t) (ket (source x y))) =
      ReachPad (fitRight m n t) (ket (dest t x y)) := by
  have hl := (Nat.le_add_right ..).trans (bridgeSpan (forward hm n t) (backward hm n t))
  have hr := (Nat.le_add_left ..).trans (bridgeSpan (forward hm n t) (backward hm n t))
  rw [circuit,← ReachPad_comp hl (fit hm n t), widen_run,codec_run (forward_run hm t x y)
    (backward_run hm t x y),ReachPad_comp]

abbrev spectator (m n t : ℕ) := m*bits m + m*ix m + (room m n t - dst m n t)

def layout (m n t : ℕ) : Model.Layout (room m n t) (body m n t) (spectator m n t) :=
  nest (widenLayout (fitRight m n t))
    (nest (flat (part m n t) (m*ix m)) (flat (body m n t) (m*bits m)))

def key (n t : ℕ) (x : Labels m) : Bits (spectator m n t) :=
  pack (flat (m*bits m + m*ix m) (room m n t - dst m n t)) (zeros _)
    (pack (flat (m*bits m) (m*ix m)) (imageBits (ix m) (Tuple.sort x)) (label x))

theorem key_inj (n t : ℕ) : Function.Injective (key (m:=m) n t) := by
  intro x y he
  unfold key at he
  have h := (pack_eq _ _ _ _ _).mp ((pack_eq _ _ _ _ _).mp he).2
  exact label_inj h.2

theorem pad_pack (h : n ≤ N) (x : Bits n) :
    ReachPad h (ket x) = ket (pack (widenLayout h) (zeros _) x) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  have hh (b : ℕ) (he : n+b = n+a) :
      ReachPad h (ket x) =
        ket (pack ((flat n b).trans (finCongr he)) (zeros _) x) := by
    obtain rfl := Nat.add_left_cancel he
    rw [ReachPad_add,NandCompiler.clean_ket]
    rfl
  exact hh _ _

open LinearOccupationTransport (sector sector_ket)

theorem action (hm : 2≤m) (t : ℕ) (x : Labels m) (y : Fin m → BitVec n) :
    Model.run (circuit hm n t)
      (LinearOccupationTransport.src (dst m n t) (extra m n) (label x) (ket (data y))) =
        sector (layout m n t) (key n t x)
          (branch (label (sorted x)) (clean (m*n) t (ket (data (y ∘ Tuple.sort x))))) := by
  have hh : LinearOccupationTransport.src (dst m n t) (extra m n) (label x) (ket (data y)) =
      ReachPad (fitLeft m n t) (ket (source x y)) := by
    rw [← ReachPad_comp (Nat.le_add_right (src m n) (dst m n t))
      (Nat.le_add_right _ (extra m n)),ReachPad_add,ReachPad_add,LinearOccupationTransport.src,
      branch_ket]
    rfl
  rw [hh,act,pad_pack,NandCompiler.clean_ket,branch_ket,sector_ket,layout,key,pack_nest,
    pack_nest]
  rfl

end Route

end FourierSchur.MainCount

end
end

-- Main Grover Work
section

/-! # A shared polynomial workspace independent of label length -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place pack)
open GridFlagAux (scratch bitvec)
open ElementaryFixed (C cv)
open LinearOccupationDAG (Aux)
open LinearOccupationOracle (precision evaluator accuracy)
open LinearOccupationRetained (tableBits)
open OccupationPreparation (family Fits)
open OccupationSigned (signedFamily)
open MainConstant (mgTableWork mgTable)
open MainCount (mgInit)
open LinearOccupationSampling (count)
variable {κ : ℕ}

abbrev planeSize (κ : ℕ) := 2*κ+2*κ

def resultSize (κ : ℕ) := width (C (precision κ))

theorem resultSize_eq (κ : ℕ) :
    resultSize κ = (2*precision κ+4)+(2*precision κ+4) := rfl

theorem tableBits_eq (κ : ℕ) : tableBits κ = 2*precision κ+4+resultSize κ := rfl

theorem addr_pos (κ b : ℕ) : 0<b+tableBits κ := by rw [tableBits_eq]; omega

abbrev work (κ b : ℕ) := b+tableBits κ +
  scratch (resultSize κ) ((mgEval κ b).count+3) (mgDyadWork (precision κ))

def cap (κ : ℕ) := κ+1+tableBits κ +
  scratch (resultSize κ) (mgEvalFee κ+3) (mgDyadWork (precision κ))

def reserve (κ : ℕ) := cap κ + (planeSize κ + cap κ + 6) + mgTableWork κ (κ+1)
def share (κ b : ℕ) := reserve κ - work κ b

theorem work_le (κ b : ℕ) (h : b≤κ+1) : work κ b ≤ cap κ := by
  rw [work,cap,mgEval_count _ _ h]
  exact Nat.add_le_add (Nat.add_le_add h le_rfl) le_rfl

theorem work_pos (κ b : ℕ) : 0<work κ b :=
  Nat.add_pos_left (addr_pos κ b) _

theorem share_signal (h : b≤κ+1) : planeSize κ+work κ b+6 ≤ share κ b := by
  unfold share reserve
  have := work_le κ b h
  omega

theorem share_table (h : b≤κ+1) : mgTableWork κ b ≤ share κ b := by
  unfold share reserve
  have := work_le κ b h
  have := MainConstant.mgTableWork_le κ b h
  omega

theorem share_eq (h : b≤κ+1) :
    planeSize κ+work κ b+share κ b+tableBits κ = planeSize κ+(reserve κ+tableBits κ) := by
  unfold share reserve
  have := work_le κ b h
  omega

def core (κ b : ℕ) : Circuit (planeSize κ+work κ b+(b+tableBits κ)) :=
  place (flat (planeSize κ+work κ b) (b+tableBits κ))
    (place (flat (planeSize κ) (work κ b)) (mgInit κ b)) ++
  signal (n:=planeSize κ) (m:=resultSize κ) (u:=(mgEval κ b).count+3)
    (q:=mgDyadWork (precision κ)) (addr_pos κ b) (binary (mgEval κ b)) (mgDyad (precision κ))

def prep (κ b : ℕ) (h : b≤κ+1) : Circuit (planeSize κ+(reserve κ+tableBits κ)+b) :=
  stitch (core κ b) (mgTable κ b) (mgFlip (2*κ)) (work_pos κ b)
    (share_signal h) (share_table h) (share_eq h) (LinearOccupationSampling.count κ b)

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Oracle Sweep
section

/-! # Transporting the exact two sweeps to the explicitly indexed lanes -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
open Model (Bits)
open CBuildLists (Context)
open CBuildBase (Lane)
open CTwoSystem (precision)
open CTwoBase (diag side pos select corr guess)
open CBuildBand (u v)
variable {m n L r w k : ℕ}

def positiveA (L : ℕ) : Fin (positiveLanes L) := (positiveLaneEnum L).symm (u false)
def positiveB (L : ℕ) : Fin (positiveLanes L) := (positiveLaneEnum L).symm v

def positiveBandKernel (L : ℕ) :=
  positiveReindex (positiveLaneEnum L) (precision L)

namespace PositiveFixed

theorem pull_diag (x : Fin m → Context L) (i : Fin m) (q : Option Bool) :
    positivePull (positiveLaneEnum L) (diag (pack x) i q) = diag (positiveBandData x) i q := by
  rcases q with _|(_|_) <;> rfl

theorem pull_side (x : Fin m → Context L) (d : Bool) (i : Fin m) :
    positivePull (positiveLaneEnum L) (side (pack x) d i) = side (positiveBandData x) d i := by
  cases d <;> rfl

theorem pull_run (x : Fin m → Context L) (z : Bits m) (d : Bool) (k : ℕ) :
    positivePull (positiveLaneEnum L) (CTwoBase.run (positiveBandKernel L) (pack x) z d k) =
      CTwoBase.run (CTwoRound.kernel (Fin (positiveLanes L)) (precision L)) (positiveBandData x) z d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [CTwoBase.run,CTwoBase.run]
    by_cases h : k+1 < m
    · simp only [dif_pos h]
      unfold positiveBandKernel at ih ⊢
      rw [positiveReindex_product,ih,pull_diag,pull_side,pull_side]
      rfl
    · rw [dif_neg h,dif_neg h]
      rfl

theorem pull_corr (x : Fin m → Context L) (z : Bits m) (d : Bool) (i : Fin m) :
    positivePull (positiveLaneEnum L) (corr (positiveBandKernel L) (pack x) z d i) =
      corr (CTwoRound.kernel (Fin (positiveLanes L)) (precision L)) (positiveBandData x) z d i :=
  pull_run x z d (pos d i).val

end PositiveFixed

theorem positiveRun_left (T : psBand m r w) (z : Bits m) (hk : k < m) :
    CTwoBase.run (CTwoRound.kernel (Fin r) w) T z false k = psLeft T z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht : k < m := by omega
    rw [CTwoBase.run,psLeft,dif_pos hk,dif_pos ht]
    simp only [pos,select,Bool.false_eq_true,↓reduceIte,Bool.not_false,ih ht,psAdvance,
      psAhead,dif_pos hk]
    rfl

theorem positiveCorr_right (T : psBand m r w) (z : Bits m) (i : Fin m) :
    corr (CTwoRound.kernel (Fin r) w) T z true i = psRight T i := by
  have h (k : ℕ) : CTwoBase.run (CTwoRound.kernel (Fin r) w) T z true k =
      CTwoBase.run (CTwoRound.kernel (Fin r) w) T (NandCompiler.zeros m) true k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [CTwoBase.run,CTwoBase.run,ih]
      simp only [select,↓reduceIte]
  exact h _

theorem positiveGuess_eq (x : Fin m → Context L) (z : Bits m) (Q : ℕ) (i : Fin m) :
    guess (positiveBandKernel L) (PositiveFixed.pack x) z Q (u false) v i =
      psCurrent (positiveBandData x) i Q (positiveA L) (positiveB L) (psLeft (positiveBandData x) z i.val) := by
  have h := positiveReindex_finish (positiveLaneEnum L) Q (positiveA L) (positiveB L)
    (diag (PositiveFixed.pack x) i none)
    (corr (positiveBandKernel L) (PositiveFixed.pack x) z false i)
    (corr (positiveBandKernel L) (PositiveFixed.pack x) z true i)
  have he : (positiveLaneEnum L) (positiveA L) = u false := Equiv.apply_symm_apply _ _
  have hf : (positiveLaneEnum L) (positiveB L) = v := Equiv.apply_symm_apply _ _
  rw [he,hf,PositiveFixed.pull_diag,PositiveFixed.pull_corr,PositiveFixed.pull_corr,
    positiveCorr_right] at h
  have hl : corr (CTwoRound.kernel (Fin (positiveLanes L)) (precision L)) (positiveBandData x) z false i =
      psLeft (positiveBandData x) z i.val := positiveRun_left _ _ i.isLt
  rw [hl] at h
  exact h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Wave
section

/-! # Coherent left-to-right matrix evolution on all occupied prefixes -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
abbrev psStepSize (r w e : ℕ) :=
  psStride (pmWidth r w) (psSiteWidth r w) e + pmWidth r w

abbrev psVolume (m r w e : ℕ) := psRack m (pmWidth r w) (psSiteWidth r w) e

theorem psTrack_here (T : psBand m r w) (k : ℕ) (z : Bits m) :
    psTrack T k z k=pmBits (psLeft T z k) := if_pos le_rfl

theorem psTrack_blank (T : psBand m r w) (k : ℕ) (z : Bits m) :
    psTrack T k z (k+1)=zeros _ := if_neg (Nat.lt_succ_self k).not_ge

theorem psTrack_next (T : psBand m r w) (i : Fin m) (z : Bits m) :
    psTrack T (i.val+1) z (i.val+1) =
      pmBits (psAdvance T i (psLeft T z i.val) (z i)) := by
  rw [psTrack_here,psLeft,dif_pos i.isLt]

theorem psTrack_preserved (T : psBand m r w) (i : Fin m) (z : Bits m) (f : Bool)
    (l : ℕ) (hl : l≠i.val+1) :
    psTrack T i.val z l = psTrack T (i.val+1) (Function.update z i f) l := by
  by_cases h : l≤ i.val
  · rw [psTrack,psTrack,if_pos h,if_pos (by omega),psLeft_previous _ _ _ _ h]
  rw [psTrack,psTrack,if_neg h,if_neg (by omega)]

theorem psLift_one (hg : (psAdvanceMap hr w).count+3≤e)
    (i : Fin m) (T : psBand m r w) (z : Bits m) :
    run (psLoadAt hg i) (ket (psTape T i.val e z)) = ket (psTape T (i.val+1) e z) := by
  apply psLoadAt_run hg i z (psTrack_blank ..)
  · intro l hl
    simpa using psTrack_preserved T i z (z i) l hl
  rw [psTrack_here,psTrack_next]
  exact psAdvanceMap_run hr _ _ _ _

theorem psWave_bit (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) (i : Fin m) :
    ∃ R : BlockFlow (psVolume m r w e),
    R.Implements (psDriveAt hf hg i) ((2:ℝ)^p)⁻¹ ∧
    ∀ (T : psBand m r w) (x : Bits i.val),
    R.step (ket (psTape T i.val e (extend x))) (∑ f : Bool,
      psAmplitude T L a₀ b₀ (extend x) i f •
        ket (psTape T (i.val+1) e (extend (snoc i.val (x,f))))) := by
  obtain ⟨R,hR,h⟩ := psDriveAt_ok hf hg i
  refine ⟨R,hR,?_⟩
  intro T x
  let z : Bits m := extend x
  simp only [extend_snoc _ _ i.isLt]
  apply h _ (psSite T) z (psCurrent T i L a₀ b₀ (psLeft T z i.val))
    (fun f => psTrack T (i.val+1) (Function.update z i f)) (fun f => Function.update z i f)
    (psTrack_blank ..) (extend_last x i.isLt) (psTrack_preserved T i z)
    (fun f j hj => (Function.update_of_ne hj f z).symm) (fun f => Function.update_self _ _ _)
  · rw [psTrack_here]
    exact psCurrentMap_run _ _ _ _ _ _
  intro f

  rw [psTrack_here,psTrack_next,psLeft_previous _ _ _ _ le_rfl,Function.update_self]
  exact psAdvanceMap_run hr _ _ _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Codec
section

/-! # Clean reversible circuit and explicit resource bounds for a refinement column -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (join)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (Packed Tableau)
open RefineCode (Sites Keys order)
open RefineKeys (append)
open PSOrder (readsKey readsFlag flagFits readsJoint readsPack packAt)
open scoped Classical
variable {n d h m N : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}
variable {f g e : ℕ → ℕ}

open GridFlagAux Control ShuffleLift SmallEraseTM

def psAppendRoom (n d h : ℕ) := 129 * joinMass n (psKeyWidth n d h) (psPayloadWidth n)

theorem psAppend_width (hn : 2≤n) (d h : ℕ) :
    psSpan n d h+n ≤ joinMass n (psKeyWidth n d h) (psPayloadWidth n) ∧
    psSpan n d (h+1) ≤ joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by
  have hu := (joinMass_basic hn (psKeyWidth n d h) (psPayloadWidth n)).2.2
  have hd : psSpan n d h+n = psSpan n d (h+1) := by
    unfold psSpan
    rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
  rw [hd,and_self]
  apply le_trans _ hu
  unfold psSpan compactCellsSize gridRecordWidth psKeyWidth psBlockWidth psPayloadWidth
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem psAppend_fit (hn : 2≤n) (d h : ℕ) (c : Bool) :
    bridgeRoom (psAppend n d h c hn) (psUnappend n d h c hn) ≤ psAppendRoom n d h := by
  obtain ⟨ha,hb⟩ := psAppend_width hn d h
  have hu := (joinMass_basic hn (psKeyWidth n d h) (psPayloadWidth n)).1
  have hf := psAppend_bound hn d h c
  have hg := psUnappend_bound hn d h c
  unfold bridgeRoom psAppendRoom
  omega

def psAppendCodec (n d h : ℕ) (c : Bool) (hn : 2≤n) (hN : psAppendRoom n d h ≤ N) : Circuit N :=
  widen ((psAppend_fit hn d h c).trans hN) (codec _ _)

theorem psAppendCodec_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (hN : psAppendRoom n d h ≤ N) :
    run (psAppendCodec n d h c hn hN)
      (basisPad N (join (psSource J K) (Z ∘ order (psOrderSites c J) K))) =
    basisPad N (psSource J (append K Z)) :=
  psCodec_run ((psAppend_fit hn d h c).trans hN) (psAppend_run hn c J K Z)
    (psUnappend_run hn c J K Z)

theorem psAppendCodec_print {l : ℕ → ℕ} (hf : Fast f) (hg : Fast g) (he : Fast e) (hl : Fast l)
    (c : Bool) (hn : ∀ q, 2≤f q) (hN : ∀ q, psAppendRoom (f q) (g q) (e q) ≤ l q) :
    Uniform parameters l (fun q => psAppendCodec (f q) (g q) (e q) c (hn q) (hN q)) :=
  widen_uniform (codec_print (PSOrder.input_fast hf hg he) (psSpan_fast hf hg (nplus he (fast_const 1)))
    (psAppend_print hf hg he c hn) (psUnappend_print hf hg he c hn)) hl
    (fun q => (psAppend_fit (hn q) (g q) (e q) c).trans (hN q))

theorem psAppendCodec_cost (hn : 2≤n) (d h : ℕ) (c : Bool) (hN : psAppendRoom n d h ≤ N) :
    (psAppendCodec n d h c hn hN).length ≤ 1503*joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by
  rw [psAppendCodec,widen_length]
  refine (codec_fee _ _).trans ?_
  obtain ⟨ha,hb⟩ := psAppend_width hn d h
  have hf := psAppend_bound hn d h c
  have hg := psUnappend_bound hn d h c
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Equal
section

/-! # Comparing the symbol and key across adjacent sorted records -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

theorem block_eq (P : Sites n d) (K : Keys n h) (i j : Fin n) :
    (blockKey P K i).val = (blockKey P K j).val ↔
    (P.letter i,K i) = (P.letter j,K j) := by
  constructor
  · intro he
    rcases lt_trichotomy (P.letter i) (P.letter j) with h|h|h
    · exact ((field_lt (K i).isLt (x:=(P.letter i).val) (x':=(P.letter j).val)
        (y':=(K j).val) (Or.inl h)).ne he).elim
    · change field _ (P.letter i).val (K i).val = field _ (P.letter j).val (K j).val at he
      rw [h] at he
      exact Prod.ext h (Fin.ext (Nat.add_right_cancel he))
    · exact ((field_lt (K j).isLt (x:=(P.letter j).val) (x':=(P.letter i).val)
        (y':=(K i).val) (Or.inl h)).ne he.symm).elim
  · intro he
    exact congrArg (fun t : Fin d × Fin (2^h) => field h t.1.val t.2.val) he

abbrev pairWidth (n d h : ℕ) := psOrderWidth n d h+psOrderWidth n d h

def equal (n d h : ℕ) (active : Bool) : BinaryMap (pairWidth n d h) 1 where
  count := 2+exactCost (psBlockWidth d h)
  rows := concatAt 2 firstPair (exactRows (pairWidth n d h+2) (psBlockWidth d h)
    (blockAt n id) (blockAt n (fun i => psOrderWidth n d h+i)) (bitAddr (pairWidth n d h) active))
  out := fun _ => exactAddr (pairWidth n d h+2) (psBlockWidth d h)
  pos := Nat.succ_pos _
  safe := by
    have he : psOrderWidth n d h ≤ pairWidth n d h + 2 :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact concat_safe (firstPair_safe _)
      (exact_safe ((blockAt_safe (seq_safe (psOrderWidth n d h))).weaken he)
        ((blockAt_safe (seq_at (psOrderWidth n d h) (psOrderWidth n d h))).weaken
          (Nat.le_add_right _ _)) (by unfold bitAddr; split <;> omega))
  ready := by
    rw [← Nat.add_assoc]
    exact fun _ _ => exact_before _ _

theorem equal_run (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (L : ℕ) (i j : Fin n) (active : Bool) :
    ComputesBits (equal n d h active) (join (psOrderEntry c J K Z i) (psOrderEntry c J K Z j))
      (positiveBool (active && decide ((RefineInput.sorted (psOrderSites c J) K L i).1 =
        (RefineInput.sorted (psOrderSites c J) K L j).1))) := by
  intro v hx hr
  obtain ⟨hz,hu⟩ := concat_run hr
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  have ht := exact_result hu (readBlock c i (reads_seq ha)) (readBlock c j (reads_at hb))
    (blockKey _ _ _).isLt (blockKey _ _ _).isLt
  rw [bitAddr_run (firstPair_run hz)] at ht
  simp only [block_eq] at ht
  exact fun _ => ht

end PSOrder

end FourierSchur.SmallUniform

end
end
