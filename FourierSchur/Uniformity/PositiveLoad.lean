import FourierSchur.CircuitAssembly.CountControl
import FourierSchur.Uniformity.RefineLookup
import FourierSchur.Uniformity.PositiveScanIter
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.MatrixMultiplication.Restore
import FourierSchur.CircuitAssembly.CountRates
import FourierSchur.CircuitAssembly.Dyadic
import FourierSchur.CircuitAssembly.ConstantFactor
import FourierSchur.Uniformity.CosetBack
import FourierSchur.Uniformity.RefineSlotCircuit
set_option Elab.async true

-- Small Uniform Chronology Positive Load
section

/-! # Write the next left state past the local work bits -/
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

variable {N' : ℕ → ℕ} {F : BinaryMap n a} {x : Bits n} {y : Bits a}

theorem psMap_emit (h : n+a+F.count+3≤N) (hf : ComputesBits F x y) :
    run (mapEmit F h) (basisPad N x) = basisPad N (join x y) := by
  have hi : n≤N := by omega
  have ho : n+a≤N := by omega
  rw [basisPad_eq hi,basisPad_eq ho]
  exact transfer_clean (window_transfer (bridgeSlot F h) F.safe F.ready hf) (by omega) hi ho

def psLoad (h : F.count+3≤e) : Circuit (n+e+a) :=
  mapEmit F (by omega) ++ dagger (widen (by omega : n+(e+a)≤n+e+a) (carry n (shift e a)))

theorem psLoad_run (h : F.count+3≤e) (hf : ComputesBits F x y) :
    run (psLoad h) (basisPad (n+e+a) x) = ket (join (join x (zeros e)) y) := by
  have he : 0<e := by omega
  have hy := shift_run he (ket y)
  rw [slot_ket,pack_turn] at hy
  change run (shift e a) (ket (join (zeros e) y)) = _ at hy
  have heq (u : Bits (n+e+a)) : ket u = basisPad (n+e+a) u := by
    rw [basisPad_eq le_rfl,ReachPad_self]
  rw [psLoad,run_append,psMap_emit _ hf,run_dagger,LinearIsometryEquiv.symm_apply_eq,
    heq (join _ _),basisPad_assoc]
  symm
  apply carryWiden_run _ _ _ _ _ le_rfl (by omega)
  rw [ReachPad_self]
  exact hy

theorem psLoad_cost (h : F.count+3≤e) :
    0<(psLoad h).length ∧ (psLoad h).length ≤ 12*F.count+2*a := by
  have he : 0<e := by omega
  have hw : n+a+F.count+3≤n+e+a := by omega
  have hi := F.pos
  have hc := window_cost (bridgeSlot F hw) F.safe F.ready
  rw [psLoad,List.length_append,mapEmit,dagger_cost,widen_length,carry,place_length,
    shift,pull_length he]
  omega

theorem psLoad_print {G : ∀ q, BinaryMap (n' q) (a' q)}
    (hn : Fast n') (ha : Fast a') (he : Fast e') (hf : BinaryPrinted G)
    (h : ∀ q, (G q).count+3≤e' q) :
    Uniform parameters (fun q => n' q+e' q+a' q) (fun q => psLoad (h q)) := by
  have hw := nplus (nplus hn he) ha
  have hx := uniform_shift he ha (fun q => by have := h q; omega)
  exact TMAdjoint.uniform_append (mapEmit_print hn ha hw hf (fun q => by have := h q; omega))
    (TMAdjoint.uniform_dagger (widen_uniform (carry_uniform hx hn) hw (fun _ => by omega)))

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Range
section

/-! # One circuit per bit of the quantum count register -/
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

def mdStep (f : Circuit n) (C : Fin b → Circuit n) (j : ℕ) : Circuit (n+3+b) :=
  if h : 0<b then mdDigit (positiveClamp h j) f (C (positiveClamp h j)) else []

theorem mdStep_eq (f : Circuit n) (C : Fin b → Circuit n) (j : Fin b) :
    mdStep f C j.val = mdDigit j f (C j) := by
  have h : 0<b := Nat.zero_lt_of_lt j.isLt
  rw [mdStep,dif_pos h,positiveClamp_eq]

def mdRange (f : Circuit n) (C : Fin b → Circuit n) :=
  rowRange (mdStep f C) b

theorem mdRange_fee (f : Circuit n) (C : Fin b → Circuit n) (h : ∀ j, (C j).length ≤ k) :
    (mdRange f C).length ≤ b*(2*f.length + 29*k + 4) := by
  apply rowRange_fee _ b le_rfl
  intro j
  rw [mdStep_eq]
  have := (mdDigit_fee j f (C j)).2
  have := h j
  omega

theorem mdRange_print {C : ∀ q, Fin (B q) → Circuit (W q)}
    (hw : Fast W) (hb : Fast B) (hp : ∀ q, 0<B q) (hf : Uniform parameters W F)
    (hc : ∀ {L : ℕ → ℕ} (_ : Fast L) {I : ∀ q, Fin (B (L q))},
      Fast (fun q => (I q).val) →
        Uniform parameters (fun q => W (L q)) (fun q => C (L q) (I q))) :
    Uniform parameters (fun q => W q+3+B q) (fun q => mdRange (F q) (C q)) := by
  let D := fun q => mdStep (F q) (C q)
  refine uniform_range D (nplus (nplus hw (fast_const 3)) hb) hb ?_ ?_
  · intro q
    apply row_length_lower (D q)
    intro j
    unfold D mdStep
    rw [dif_pos (hp q)]
    exact (mdDigit_fee ..).1
  have hl := TMPair.unpair.fst
  let I := fun q : ℕ => positiveClamp (hp q.unpair.1) q.unpair.2
  have hi : Fast (fun q => (I q).val) :=
    min_binary TMPair.unpair.snd (nat_sub.comp ((hb.comp hl).pair (fast_const 1)))
  have he : indexed D = fun q : ℕ => mdDigit (I q) (F q.unpair.1) (C q.unpair.1 (I q)) := by
    funext q
    unfold indexed D mdStep
    rw [dif_pos (hp q.unpair.1)]
  rw [he]
  exact mdDigit_print (hw.comp hl) (hb.comp hl) hi (uniform_reindex hf hl) (hc hl hi)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail
section

/-! # Algorithm 4.2. Prepare, sort, and unprepare with a single copy of each circuit -/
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

abbrev psTailRoom (N n : ℕ) := N+1+n*bits n

def psTailTarget (N : ℕ) (J : Tableau n d) : Space N :=
  ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) • basisPad N (rfPrefixBits J n T)

namespace PSTail

theorem keys_fit (hN : psSpan n d h + n*bits n ≤ N) : psSpan n d h < N+1 :=
  Nat.lt_succ_of_le ((Nat.le_add_right ..).trans hN)

theorem data_fit (hN : psSpan n d h + n*bits n ≤ N) : compactCellsSize n d < N+1 :=
  lt_of_le_of_lt (Nat.le_add_right ..) (keys_fit hN)

theorem room_fit (N n : ℕ) : N ≤ psTailRoom N n := (Nat.le_succ N).trans (Nat.le_add_right ..)

end PSTail

def psTail (n d h : ℕ) (hN : psSpan n d h + n*bits n ≤ N)
    (P A Q : Circuit N) : Circuit (psTailRoom N n) :=
  widen (PSTail.room_fit N n) (P++A) ++
  (dagger (PSTail.dock (PSTail.keys_fit hN) (n*bits n)) ++
    place (flat (N+1) (n*bits n)) (dagger (widen (Nat.le_succ N) Q))) ++
  PSTail.dock (PSTail.data_fit hN) (n*bits n)

theorem psTail_run {P A Q : Circuit N} (L : ℕ)
    (hN : psSpan n d (4*L) + n*bits n ≤ N)
    (hp : psKeysClose n d (4*L) false P δ) (ha : psSortExact n d (4*L) A)
    (hq : psKeysClose n d (4*L) true Q δ) (J : Tableau n d) :
    ‖run (psTail n d (4*L) hN P A Q) (basisPad (psTailRoom N n) (decodeData J)) -
      psTailTarget (psTailRoom N n) J‖ ≤ 2*δ + (n:ℝ)/((2:ℝ)^L)^2 := by
  have hn := PSTail.room_fit N n
  have hs := PSTail.prepare_sort hN hn hp ha J
  have hx : ‖PSTail.sorted (psTailRoom N n) (4*L) J - PSTail.reference (psTailRoom N n) (4*L) J‖ ≤
      (n:ℝ)/((2:ℝ)^L)^2 := psMatch_distance J L (hN.trans hn)
  have he := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hs hx)
  have hr := PSTail.erase_reference (PSTail.keys_fit hN) ((Nat.le_add_right ..).trans hN)
    (Nat.le_succ N) hq J
  have hu := PSTail.next_step he hr
  rw [psTail,run_append,run_append,psTailTarget,← PSTail.frame_dock J (PSTail.data_fit hN),
    ← map_sub,LinearIsometryEquiv.norm_map]
  exact hu.trans_eq (by ring)

theorem psTail_cost (hN : psSpan n d h + n*bits n ≤ N) (P A Q : Circuit N) :
    (psTail n d h hN P A Q).length = P.length + A.length + Q.length + 2*(n*bits n) := by
  simp only [psTail,List.length_append,dagger_cost,widen_length,place_length,PSTail.dock_length]
  omega

theorem psTailRoom_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => psTailRoom (l q) (f q)) :=
  nplus (nplus hl (fast_const 1)) (nprod hf (bits_small.binary.comp hf))

theorem psTail_print {P A Q : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (he : Fast e) (hl : Fast l)
    (hN : ∀ q, psSpan (f q) (g q) (e q) + f q*bits (f q) ≤ l q)
    (hp : Uniform parameters l P) (ha : Uniform parameters l A) (hq : Uniform parameters l Q) :
    Uniform parameters (fun q => psTailRoom (l q) (f q))
      (fun q => psTail (f q) (g q) (e q) (hN q) (P q) (A q) (Q q)) := by
  have hm := nplus hl (fast_const 1)
  have hw := nprod hf (bits_small.binary.comp hf)
  have hd := compactCellsSize_fast hf hg
  have hs := nplus hd (nprod hf he)
  have hu := PSTail.dock_print hs hm hw (fun q => PSTail.keys_fit (hN q))
  have hv := PSTail.dock_print hd hm hw (fun q => PSTail.data_fit (hN q))
  have hr := PSTail.flat_print hw hm
    (TMAdjoint.uniform_dagger (widen_uniform hq hm (fun q => Nat.le_succ (l q))))
  have hx := widen_uniform (TMAdjoint.uniform_append hp ha)
    (psTailRoom_fast hl hf) (fun q => PSTail.room_fit (l q) (f q))
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append hx (TMAdjoint.uniform_append (TMAdjoint.uniform_dagger hu) hr)) hv

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Ports
section

/-! # Routing the key, column, row and optional payload bit in both branches -/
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

def col (n d h : ℕ) (c : Bool) (i : ℕ) :=
  if c then fixedWord (input n d h) i else beyond (bits n) (records n d i)
def row (n d h : ℕ) (c : Bool) (i : ℕ) :=
  if c then fixedWord (input n d h) 0 else records n d i
def letter (n d h : ℕ) (c : Bool) :=
  if c then bank n d h else sym n d

def keyPorts (n d h : ℕ) (c : Bool) (i : ℕ) :=
  joinAt (bits n) (col n d h c i)
    (joinAt h (wordAt (compactCellsSize n d) h i) (letter n d h c i))
def payPorts (n d h : ℕ) (c : Bool) (i : ℕ) :=
  joinAt 1 (fun _ => psSpan n d h+i) (row n d h c i)

theorem ports_safe (n d h : ℕ) (c : Bool) :
    ReadyRows (temp n d h) (psKeyWidth n d h) (psPayloadWidth n) n
      (keyPorts n d h c) (payPorts n d h c) := by
  have hw : input n d h ≤ temp n d h := Nat.le_add_right _ _
  have hc (i : ℕ) (hi : i<n) := split_safe (w:=bits n) (d:=bits n)
    (split_safe (w:=bits n+bits n) (d:=bits d) (record_safe n d h i hi)).1
  constructor
  · intro i hi
    apply join_safe _ (join_safe ((wordAt_before (compactCellsSize n d) n h i hi).weaken
      ((Nat.le_add_right (psSpan n d h) n).trans hw)) _)
    · cases c
      · exact (hc i hi).2.weaken hw
      · exact (fixedWord_safe _ _ _).weaken (letters_le _ _ _)
    · cases c
      · exact ((sym_safe n d h).1 i hi).weaken hw
      · exact bank_safe n d h i hi
  · intro i hi
    apply join_safe (fun _ _ => (Nat.add_lt_add_left hi (psSpan n d h)).trans_le hw)
    cases c
    · exact (hc i hi).1.weaken hw
    · exact (fixedWord_safe _ _ _).weaken (letters_le _ _ _)

theorem ports_read (c : Bool) (hx : AtBits v 0 (args J K Z))
    (hu : Runs (input n d h) (lettersCost n d) (lettersRows n d h) v) :
    RecordInputs v (jobs c J K Z) (keyPorts n d h c) (payPorts n d h c) := by
  obtain ⟨hz,hs⟩ := bank_read hx hu
  intro i
  have hc := read_parts (read_parts (cells_read hx i)).1
  have hh := (at_join.mp (at_join.mp hx).1).2
  rw [Nat.zero_add] at hh
  have hk := (readsKey (K i)).mp (packed_at (P:=Packed.mk (fun i => BitVec.ofFin (K i))) hh i)
  have hb : Reads v (fun _ => psSpan n d h+i.val) (positiveBool (Z i)) := by
    have h₁ := (at_join.mp hx).2
    rw [Nat.zero_add] at h₁
    exact fun _ => h₁ i
  constructor
  · apply join_value (decodeCoord_fits _) _ (join_value (K i).isLt hk _)
    · cases c
      · exact (reads_word (fin_numbered _)).mp hc.2
      · exact fixedWord_run hz _ _
    · cases c
      · exact (reads_word (fin_numbered _)).mp (read_parts (cells_read hx i)).2
      · exact hs i
  · apply join_value (flagFits _) ((readsFlag _).mp hb)
    cases c
    · exact (reads_word (fin_numbered _)).mp hc.1
    · exact fixedWord_run hz _ _

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Zip TM
section

/-! # Binary address generators for the low-bit projections -/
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

namespace PSAppend

theorem zipOut_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    TableBits (fun q => zipOut (f q) (g q) (e q)) := by
  have ha := compactCellsSize_fast hf hg
  apply joinAt_fast ha (fun {_} hi => hi)
  apply interleave_fast (nplus he (fast_const 1))
  intro i hi
  exact joinAt_fast (A:=fun q _ => psSpan (f q) (g q) (e q) + i q) (fast_const 1) (fun {_} _ => nplus (span_fast hf hg he) hi)
    (wordAt_fast ha he hi)

theorem unzipOut_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    TableBits (fun q => unzipOut (f q) (g q) (e q)) := by
  have ha := compactCellsSize_fast hf hg
  have hu : BinaryBank (fun q => unRow (f q) (g q) (e q)) := wordAt_fast ha (nplus he (fast_const 1))
  unfold unzipOut
  apply joinAt_fast (span_fast hf hg he)
  · apply joinAt_fast ha (fun {_} hi => hi)
    apply interleave_fast he
    intro i hi
    exact fun {_} hj => beyond_fast (fast_const 1) (hu hi) hj
  · exact fun {_} hi => hu hi (fast_const 0)

theorem zip_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => zip (f q) (g q) (e q) (hn q)) := by
  have hu := TMPair.unpair.fst
  exact ⟨fast_const 0,firstPair_fast,zipOut_fast (hf.comp hu) (hg.comp hu) (he.comp hu)⟩

theorem unzip_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => unzip (f q) (g q) (e q) (hn q)) := by
  have hu := TMPair.unpair.fst
  exact ⟨fast_const 0,firstPair_fast,unzipOut_fast (hf.comp hu) (hg.comp hu) (he.comp hu)⟩

end PSAppend
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Source
section

/-! # Each spectator word determines a unique valid quantum control -/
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

def rfSource (d : ℕ) (l : Fin n) (x : Bits (rfPrefixSpan n d)) (V : ℕ → ℕ) :=
   ∃ (J : Tableau n d) (T : SYT J.1), Refines J.2 T ∧
     rfPrefixBits J l.val T=x ∧ rfTape (pool J.2 T l)=V

theorem rfSource_valid {x : Bits (rfPrefixSpan n d)} (h : rfSource d l x V) :
    StripColumn n (bits n) V := by
  obtain ⟨J,T,ht,_,rfl⟩ := h
  exact rfPool_column ht l

theorem rfSource_output {x : Bits (rfPrefixSpan n d)} (h : rfSource d l x V)
    (hw : 0<w) :
    ComputesBits (stripLookup n d w l.val (Nat.zero_lt_of_lt l.isLt) hw) x (rfWord n w V) := by
  obtain ⟨J,T,ht,rfl,rfl⟩ := h
  exact stripLookup_eval _ hw J T l ht le_rfl

theorem rfPrecision_fit (n p : ℕ) : 2*n<2^rfPrecision (bits n) p := by
  have h := rfWidth_fit (prefix_digits n) (rfGuard (bits n) p) p
  exact lt_trans (Nat.lt_succ_self _) (h.short.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

theorem rfSource_unique {x : Bits (rfPrefixSpan n d)}
    (h : rfSource d l x V) (h' : rfSource d l x X) : V=X := by
  let w := rfPrecision (bits n) 0
  have hw := rfPrecision_pos (bits n) 0
  have he := rfPrecision_fit n 0
  let F := stripLookup n d w l.val (Nat.zero_lt_of_lt l.isLt) hw
  obtain ⟨hx,hr⟩ := sampleTape_run x F.safe
  have ho : rfWord n w V = rfWord n w X := by
    funext i
    exact (rfSource_output h hw _ hx hr i).symm.trans (rfSource_output h' hw _ hx hr i)
  unfold rfWord at ho
  have hv := rfSource_valid h
  have hx' := rfSource_valid h'
  funext i
  by_cases hi : i<n
  · have hq := congrArg BitVec.toNat (congrFun
      (Packed.mk.inj (BitCircuit.Encoding.inj ho)) ⟨i,hi⟩)
    change BitVec.toNat (BitVec.ofNat w (V i))=BitVec.toNat (BitVec.ofNat w (X i)) at hq
    rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((hv.small _ hi).trans_lt he),
      Nat.mod_eq_of_lt ((hx'.small _ hi).trans_lt he)] at hq
  rw [hv.outside i (by omega),hx'.outside i (by omega)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Restore
section

/-! # Scattering sorted keys along their visible permutation -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open NandCompiler (zeros)
open SchurCode (pack)
open SmallCycleControl (bits)
open RefineCode (Keys)
open LabelConversion (Packed Tableau)
variable {n m d h t w r k a b : ℕ} {J : Tableau n d} {K : Keys n h}
variable {σ : Equiv.Perm (Fin n)} {Z : Bits n} {v : ℕ → Bool}
variable {D : DataBank} {n' d' h' : ℕ → ℕ}

abbrev psSortedWidth (n d h : ℕ) := psSpan n d h + n*bits n

theorem psSortedWidth_fast (hn : Fast n') (hd : Fast d') (hh : Fast h') :
    Fast (fun q => psSortedWidth (n' q) (d' q) (h' q)) :=
  nplus (nplus (compactCellsSize_fast hn hd) (nprod hn hh))
    (nprod hn (bits_small.binary.comp hn))

theorem psPermutation_image (σ : Equiv.Perm (Fin n)) :
    psPermutation σ = imageBits (bits n) σ := by
  unfold psPermutation rfWord imageBits imageStore
  apply congrArg (fun x : Fin n → BitVec (bits n) => code (Packed.mk x))
  funext i
  simp only [dif_pos i.isLt]

namespace PositiveRoute

def records (σ : Equiv.Perm (Fin n)) (K : Keys n h) :
    RoutingRecord.Data (bits n) h n :=
  fun i => (⟨(σ i).val,(σ i).isLt.trans (prefix_digits n)⟩,K (σ i))

def permBank (n d h : ℕ) := wordAt (psSpan n d h) (bits n)
def keyBank (n d h : ℕ) := wordAt (compactCellsSize n d) h

theorem restore_ready (n d h : ℕ) :
    ReadyRows (psSortedWidth n d h) (bits n) h n (permBank n d h) (keyBank n d h) :=
  ⟨wordAt_before (psSpan n d h) n (bits n),fun i hi =>
    (wordAt_before (compactCellsSize n d) n h i hi).weaken (Nat.le_add_right ..)⟩

theorem restore_read {J : Tableau n d} {K : Keys n h}
    (hx : AtBits v 0 (psSorted J K)) :
    RecordInputs v (records (RefineCode.order (RefineCode.sites J) K) K) (permBank n d h)
      (keyBank n d h) := by
  unfold psSorted at hx
  dsimp only at hx
  obtain ⟨hu,hσ⟩ := at_join.mp hx
  obtain ⟨_,hk⟩ := at_join.mp hu
  rw [Nat.zero_add,psPermutation_image] at hσ
  rw [Nat.zero_add] at hk
  intro i
  refine ⟨imageRead hσ i,?_⟩
  exact (PSOrder.readsKey _).mp (PSOrder.packAt (x:=fun j => code (BitVec.ofFin
    (K (RefineCode.order (RefineCode.sites J) K j)))) hk i)

theorem restore_order {K : Keys n h} {τ : Equiv.Perm (Fin n)}
    (ho : ∀ i j, i≤j → (records σ K (τ i)).1 ≤ (records σ K (τ j)).1) (i : Fin n) :
    σ (τ i) = i := by
  have hp : Monotone (σ ∘ τ) := fun _ _ hij => ho _ _ hij
  have hq : Monotone (σ ∘ σ.symm) :=
    fun i j hij => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hij
  exact (congrFun (Tuple.unique_monotone hp hq) i).trans (σ.apply_symm_apply i)

def restored (n d h : ℕ) :=
  stableBank (psSortedWidth n d h) n (bits n) h (permBank n d h) (keyBank n d h)

theorem restored_ready (n d h : ℕ) :
    Available (psSortedWidth n d h+stableCost n (bits n) h) n h (restored n d h) :=
  fun i hi j hj => stable_before (restore_ready n d h) i hi j
    (hj.trans_le ((Nat.le_add_right ..).trans (Nat.le_succ _)))

theorem restored_read (hx : AtBits v 0 (psSorted J K))
    (hu : Runs (psSortedWidth n d h) (stableCost n (bits n) h)
      (stableRows (psSortedWidth n d h) n (bits n) h (permBank n d h) (keyBank n d h)) v) :
    Reads v (interleave h (restored n d h)) (psKeys K) := by
  obtain ⟨τ,_,hv,ho,_⟩ := stable_output (restore_read hx) hu
  apply PSOrder.readsPack (x:=fun i => code (BitVec.ofFin (K i)))
  intro i
  apply (PSOrder.readsKey _).mpr
  have ht := (hv i).1
  simp only [records,restore_order ho] at ht
  exact ht

end PositiveRoute

end FourierSchur.SmallUniform

end
end

-- Main Grover Emit
section

/-! # The deterministic binary evaluator inside the quantum signal -/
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

open Control (place place_length)
open GridFlagAux (scratch)
open ElementaryFixed (C cv)

def output (F : BinaryMap n m) (x : Bits n) : Bits m :=
  fun i => sampleTape x F.rows F.count (F.out i.val)

theorem output_eq {F : BinaryMap n m} {x : Bits n} {y : Bits m}
    (h : ComputesBits F x y) : output F x = y := by
  obtain ⟨hx,hr⟩ := sampleTape_run x F.safe
  exact funext (h _ hx hr)

theorem output_computes (F : BinaryMap n m) (x : Bits n) : ComputesBits F x (output F x) :=
  fun _ hx hr j => sampleTape_eq x F.safe hx hr _ (F.ready _ j.isLt)

def binary (F : BinaryMap n m) : Circuit (n+m+(F.count+3)) :=
  mapEmit F le_rfl

theorem binary_run (F : BinaryMap n m) (x : Bits n) :
    run (binary F) (ket (join (join x (zeros m)) (zeros (F.count+3)))) =
      ket (join (join x (output F x)) (zeros (F.count+3))) := by
  have hv := psMap_emit (N:=n+m+(F.count+3)) le_rfl (output_computes F x)
  have hn := Nat.le_add_right (n+m) (F.count+3)
  rw [basisPad_eq ((Nat.le_add_right n m).trans hn),basisPad_eq hn,
    ← ReachPad_comp (Nat.le_add_right n m) hn,ReachPad_add,ReachPad_add,
    NandCompiler.clean_ket,NandCompiler.clean_ket,NandCompiler.clean_ket] at hv
  exact hv

theorem binary_length (F : BinaryMap n m) : (binary F).length ≤ 12*F.count+m :=
  (window_cost (bridgeSlot F le_rfl) F.safe F.ready).2

theorem binary_print {F : ∀ i, BinaryMap (f i) (g i)} (hf : Fast f) (hg : Fast g)
    (hF : BinaryPrinted F) :
    Uniform parameters (fun i => f i+g i+((F i).count+3)) (fun i => binary (F i)) :=
  mapEmit_print hf hg (nplus (nplus hf hg) (nplus hF.count (fast_const 3))) hF (fun _ => le_rfl)

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Slice
section

/-! # Transport a quantum column through any contiguous part of a larger register -/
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

def psSlice (h : t+n≤N) := nest (widenLayout h) (turn (flat t n))

theorem psActive (h : t+n≤N) (j : Fin n) :
    (psSlice h (.inl j)).val = t+j.val := rfl

theorem psPassive (h : t+n≤N) (i : Fin (t+(N-(t+n)))) :
    (psSlice h (.inr i)).val<t ∨ t+n≤(psSlice h (.inr i)).val := by
  by_contra! hne
  let k := psSlice h (.inr i)
  have h₁ : t≤k.val := hne.1
  have h₂ : k.val<t+n := hne.2
  let j : Fin n := ⟨k.val-t,by omega⟩
  have hk : psSlice h (.inl j) = psSlice h (.inr i) := by
    apply Fin.ext
    rw [psActive]
    exact Nat.add_sub_of_le h₁
  cases (psSlice h).injective hk

theorem psSlice_print {N' : ℕ → ℕ} {C : ∀ q, Circuit (n' q)} (hc : Uniform parameters n' C)
    (hu : Fast t') (hw : Fast N') (h : ∀ q, t' q+n' q≤N' q) :
    Uniform parameters N' (fun q => place (psSlice (h q)) (C q)) := by
  have hx := hw.apply (u:=Prod.fst) (binary_k C)
  have hy := TMPlaceCore.fast_unsigned.apply (u:=fun q : ℕ × ℕ => N' q.1) hx
  exact uniform_place hc (fun q => psSlice (h q)) t' Nat.add nat_add (fun _ _ => rfl)
    hy (hu.apply (u:=Prod.fst) (binary_k C))

def psIdle (h : t+n≤N) (x : Bits N) : Bits (t+(N-(t+n))) := fun i => x (psSlice h (.inr i))

theorem psSlot {x y : Bits N} {u : Bits n} (h : t+n≤N)
    (he : AtBits (observe y) t u) (hs : Keeps t n (observe x) (observe y)) :
    slot (psSlice h) (psIdle h x) (ket u) = ket y := by
  rw [slot_ket]
  apply congrArg ket
  funext i
  obtain ⟨j,rfl⟩ := (psSlice h).surjective i
  cases j with
  | inl i =>
    rw [pack_left]
    exact (he i).symm.trans (observe_at y (psSlice h (.inl i)))
  | inr i =>
    rw [pack_right]
    let j := psSlice h (.inr i)
    exact (observe_at x j).symm.trans ((hs _ (psPassive h i)).symm.trans (observe_at y j))

theorem psSlot_self {x : Bits N} {u : Bits n} (h : t+n≤N) (he : AtBits (observe x) t u) :
    slot (psSlice h) (psIdle h x) (ket u) = ket x :=
  psSlot h he (fun _ _ => rfl)

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Accum
section

/-! # Accumulation on all count sectors, including zero count bits -/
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

def mdBits (b m : ℕ) := (Finset.univ : Finset (Fin b)).filter (fun j => j.val<m)

theorem mdBits_end (b : ℕ) : mdBits b b = Finset.univ :=
  Finset.filter_true_of_mem (fun i _ => i.isLt)

theorem mdBits_next (h : m<b) :
    mdBits b (m+1) = insert ⟨m,h⟩ (mdBits b m) := by
  ext i
  simp [mdBits,Fin.ext_iff]
  omega

theorem mdAccum (v : Bits b → Space n) (hδ : 0≤δ)
    {C : Fin b → Circuit n} (hq : ∀ j, quiet (C j))
    (h : ∀ j i, ‖run (f ++ C j ++ dagger f) (v i) - root j ^ number i • v i‖ ≤ δ)
    (m : ℕ) (hm : m≤b) :
    ∃ R : Bits b → UnitaryOn n,
      (∀ t w, run (rowRange (mdStep f C) m) (branch t (clean n 3 w)) =
        branch t (clean n 3 (R t w))) ∧
      ∀ i t, ‖R t (v i) - letters t (mdBits b m) ^ number i • v i‖ ≤ (m:ℝ)*δ := by
  induction m with
  | zero =>
    refine ⟨fun _ => LinearIsometryEquiv.refl ℂ _,fun _ _ => rfl,?_⟩
    simp [letters,mdBits]
  | succ m ih =>
    obtain ⟨R,hr,he⟩ := ih (by omega)
    let j : Fin b := ⟨m,hm⟩
    let u := f ++ C j ++ dagger f
    let W := fun t : Bits b => if t j then (R t).trans (run u) else R t
    refine ⟨W,?_,?_⟩
    · intro t w
      rw [rowRange,List.range_succ,List.flatMap_append,List.flatMap_singleton,← rowRange,
        run_append,hr,show m=j.val from rfl,mdStep_eq,mdDigit_run j (hq j)]
      unfold W
      split <;> rfl
    intro i t
    let s := mdBits b m
    have hj : j ∉ s := by simp [j,s,mdBits]
    have hw : letters t (mdBits b (m+1)) = (if t j then root j else 1)*letters t s := by
      rw [mdBits_next hm]
      exact Finset.prod_insert hj
    rw [hw,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    by_cases ht : t j = true
    · rw [if_pos ht,mul_comm (root j),mul_pow,← smul_smul]
      change ‖(if t j then (R t).trans (run u) else R t) (v i) - _‖ ≤ _
      rw [if_pos ht,LinearIsometryEquiv.trans_apply]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (run u (letters t s ^ number i • v i)) _).trans
        (add_le_add ?_ ?_)
      · rw [← map_sub,LinearIsometryEquiv.norm_map]
        exact he i t
      · rw [map_smul,← smul_sub,norm_smul,norm_pow,letters_norm,one_pow,one_mul]
        exact h j i
    · simp only [W,if_neg ht,one_mul]
      exact (he i t).trans (le_add_of_nonneg_right hδ)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Copy
section

/-! # Retaining a copy of the common data prefix during a columnwise approximation -/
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

namespace PSTail

abbrev copyRoom (m a : ℕ) := m+(m+a)+3

def copyMap (hm : 0<m) (ha : a≤m) : BinaryMap m (m+a) :=
  BinaryMap.wiring (Nat.add_pos_left hm a) (joinAt m id id)
    (join_safe (seq_safe m) (fun _ hi => hi.trans_le ha))

def copy (hm : 0<m) (ha : a≤m) : Circuit (copyRoom m a) :=
  codec (copyMap hm ha) (BinaryMap.fst hm a)

theorem copyMap_run (hm : 0<m) (ha : a≤m) {x : Bits m} {z : Bits a}
    (he : ∀ i : Fin a, x (Fin.castLE ha i) = z i) :
    ComputesBits (copyMap hm ha) x (join x z) := by
  intro v hv _
  exact (reads_seq hv).joined (fun i => (reads_seq hv (Fin.castLE ha i)).trans (he i))

theorem active_fit (m a : ℕ) : m+a ≤ copyRoom m a :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem copy_run (hm : 0<m) (ha : a≤m) {x : Bits n} {z : Bits a}
    (hn : n≤m) (he : ∀ i : Fin a, Reach.zeroFill m x (Fin.castLE ha i) = z i) :
    run (copy hm ha) (basisPad (copyRoom m a) x) =
      ReachPad (active_fit m a) (slot (flat m a) z (basisPad m x)) := by
  have ht : m ≤ copyRoom m a := (Nat.le_add_right ..).trans (active_fit m a)
  rw [← pad_more hn ht]
  unfold basisPad
  rw [slot_ket]
  exact codec_run (copyMap_run hm ha he) (ComputesBits.fst hm _ _)

theorem copy_head (hm : 0<m) (ha : a≤m) (z : Bits a) :
    run (copy hm ha) (basisPad (copyRoom m a) z) =
      ReachPad (active_fit m a) (slot (flat m a) z (basisPad m z)) :=
  copy_run hm ha ha (fun i => dif_pos i.isLt)

theorem copy_joint (hm : 0<m) (ha : a≤m) (z : Bits a) (y : Bits w) (hw : a+w≤m) :
    run (copy hm ha) (basisPad (copyRoom m a) (join z y)) =
      ReachPad (active_fit m a) (slot (flat m a) z (basisPad m (join z y))) := by
  apply copy_run hm ha hw
  intro i
  have hi : (Fin.castLE ha i).val < a+w := i.isLt.trans_le (Nat.le_add_right ..)
  rw [Reach.zeroFill,dif_pos hi]
  exact NandCompiler.join_left z y i

theorem copy_cost (hm : 0<m) (ha : a≤m) : (copy hm ha).length ≤ m + 2*(m+a) := by
  have h := codec_fee (copyMap hm ha) (BinaryMap.fst hm a)
  change _ ≤ 12*(0+0)+m+2*(m+a) at h
  exact (h.trans_eq (by omega))

theorem copy_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (ha : ∀ q, g q≤f q) :
    Uniform parameters (fun q => copyRoom (f q) (g q)) (fun q => copy (hm q) (ha q)) := by
  have hF : BinaryPrinted (fun q => copyMap (hm q) (ha q)) :=
    ⟨fast_const 0,firstPair_fast,fun {_} hi =>
      joinAt_fast (hf.comp TMPair.unpair.fst) literalTable literalTable hi⟩
  exact codec_print hf (nplus hf hg) hF (BinaryPrinted.fst hm g)

end PSTail
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Circuit
section

/-! # The addressed order circuit with and without an incoming payload -/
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

theorem psSpan_pos (hn : 2≤n) (d h : ℕ) : 0<psSpan n d h :=
  Nat.add_pos_left (Nat.mul_pos (by omega : 0<n)
    (Nat.add_pos_left (Nat.add_pos_left
      (show 0<bits n from Nat.clog_pos (by decide) hn) _) _)) _

theorem psOrderWidth_pos (n d h : ℕ) : 0<psOrderWidth n d h :=
  Nat.add_pos_left (Nat.add_pos_left (by decide : 0<1) _) _

namespace PSOrder

abbrev orderCost (n d h : ℕ) := stableCost n (psKeyWidth n d h) (psPayloadWidth n)

def orderRows (n d h : ℕ) (c : Bool) :=
  stableRows (temp n d h) n (psKeyWidth n d h) (psPayloadWidth n)
    (keyPorts n d h c) (payPorts n d h c)

def orderBank (n d h : ℕ) (c : Bool) :=
  stableBank (temp n d h) n (psKeyWidth n d h) (psPayloadWidth n)
    (keyPorts n d h c) (payPorts n d h c)

theorem orderReady (n d h : ℕ) (c : Bool) :
    Available (input n d h+(lettersCost n d+orderCost n d h)) n (psOrderWidth n d h)
      (orderBank n d h c) := by
  rw [← Nat.add_assoc]
  exact fun i hi => (split_safe (w:=psOrderWidth n d h) (d:=1)
    (stable_before (ports_safe n d h c) i hi)).1

end PSOrder

open PSOrder

def psOrder (n d h : ℕ) (c : Bool) (hn : 2≤n) :
    BinaryMap (psSpan n d h+n) (n*psOrderWidth n d h) where
  count := lettersCost n d + orderCost n d h
  rows := concatAt (lettersCost n d) (lettersRows n d h) (orderRows n d h c)
  out := interleave (psOrderWidth n d h) (orderBank n d h c)
  pos := Nat.mul_pos (by omega) (psOrderWidth_pos _ _ _)
  safe := concat_safe (stable_safe (sym_safe n d h)) (stable_safe (ports_safe n d h c))
  ready := interleave_safe (orderReady n d h c)

theorem psOrder_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (psOrder n d h c hn) (join (psSource J K) Z) (psOrderBits c J K Z) := by
  intro v hx hu
  obtain ⟨hl,hb⟩ := concat_run hu
  obtain ⟨σ,_,ht,ho,_⟩ := stable_output (ports_read c hx hl) hb
  rw [sorted c J K Z ho] at ht
  exact entryRead c J K Z ht

def psZeroOrder (n d h : ℕ) (c : Bool) (hn : 2≤n) :=
  (psOrder n d h c hn).comp ((positiveId (psSpan_pos hn d h)).pair
    (positiveZeros (psSpan n d h) (by omega : 0<n)))

theorem psZeroOrder_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) :
    ComputesBits (psZeroOrder n d h c hn) (psSource J K)
      (psOrderBits c J K (fun _ => false)) :=
  (psOrder_run hn c J K _).comp ((positiveId_run _ _).pair (positiveZeros_run _ _ (fun _ => rfl)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Scatter
section

/-! # Coherent loading of the true row-major cell indices -/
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

abbrev rfWork (n p : ℕ) := rfPrecision (bits n) p
abbrev rfSpanWord (n p : ℕ) := n*rfWork n p + bits n

def rfState (n p : ℕ) (V : ℕ → ℕ) (i : ℕ) : Bits (rfSpanWord n p) :=
  let z := BitCircuit.code (BitVec.ofNat (bits n) i)
  join (n:=n*rfWork n p) (m:=bits n) (rfWord n (rfWork n p) V) z

theorem rfPoint_eq (n p N : ℕ) (V : ℕ → ℕ) (i : Fin (2^bits n)) :
    rfPoint n (bits n) p N V i=basisPad N (rfState n p V i.val) := by
  have h : BitVec.ofFin i = BitVec.ofNat (bits n) i.val :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt i.isLt).symm
  rw [rfPoint,sampleTag,h]
  rfl

theorem rfGoal_eq (p N : ℕ) (A : Finset (Cell μ)) :
    rfGoal n (bits n) p N (rfTape A) =
    ∑ c ∈ A, (rfAmp (rfTape A) n (rfIndex c):ℂ) • basisPad N (rfState n p (rfTape A) (rfIndex c)) := by
  let f := fun j => (rfAmp (rfTape A) n j:ℂ) • basisPad N (rfState n p (rfTape A) j)
  have hs : A.image rfIndex ⊆ Finset.range (2^bits n) := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr ((rfIndex_lt e).trans (prefix_digits n))
  simp only [rfGoal,rfPoint_eq]
  rw [Fin.sum_univ_eq_sum_range f,← Finset.sum_subset hs
    (show ∀ i∈Finset.range (2^bits n),i∉A.image rfIndex → f i=0 by
      intro i _ hi
      have he := not_ne_iff.mp (mt (rfTape_nonzero _ _).mp hi)
      simp [f,he,rfAmp,rfProb]),Finset.sum_image rfIndex_injective.injOn]

def rfSlice (n d p : ℕ) := rfPrefixSpan n d + rfChannelRoom n (bits n) p

def rfLocated (n d p N : ℕ) (x : Bits (rfPrefixSpan n d)) (V : ℕ → ℕ) (i : ℕ) :=
  basisPad N (join x (rfState n p V i))

def rfScatter (n d p N : ℕ) (R : BlockFlow N) (l : Fin n) : Prop :=
  ∀ {μ : Shape n} (G : SSYT μ d) (T : SYT μ), Refines G T →
    let x := rfPrefixBits ⟨μ,G⟩ l.val T
    let V := rfTape (pool G T l)
    R.step (rfLocated n d p N x V 0)
      (∑ c∈pool G T l,(rfAmp V n (rfIndex c):ℂ) • rfLocated n d p N x V (rfIndex c))

def rfApply (n d p : ℕ) : Circuit (rfSlice n d p) :=
   carry (rfPrefixSpan n d) (rfChannel n (bits n) p)

theorem rfApply_run (d p : ℕ) (l : Fin n) :
    ∃ R : BlockFlow (rfSlice n d p), R.Implements (rfApply n d p) (rfError (bits n) p) ∧
      rfScatter n d p _ R l := by
  obtain ⟨R,hr,hs⟩ := rfSector p (rfSource d l)
    (fun _ _ h => rfSource_valid h) (fun _ _ _ h h' => rfSource_unique h h')
  let e := turn (flat (rfPrefixSpan n d) (rfChannelRoom n (bits n) p))
  refine ⟨_,BlockFlow.parallel_ok hr (rfError_pos _ _).le e,?_⟩
  intro μ G T ht x V
  have hy := BlockFlow.parallel_step e x (hs x V ⟨⟨μ,G⟩,T,ht,rfl,rfl⟩)
  rw [rfPoint_eq,rfGoal_eq] at hy
  simp only [e,map_sum,map_smul,BlockFlow.slot_pad] at hy
  exact hy
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Unsort
section

/-! # Uniform stable restoration from the sorted-key register -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open NandCompiler (zeros)
open SchurCode (pack)
open SmallCycleControl (bits)
open RefineCode (Keys)
open LabelConversion (Packed Tableau)
variable {n m d h t w r k a b : ℕ} {J : Tableau n d} {K : Keys n h}
variable {σ : Equiv.Perm (Fin n)} {Z : Bits n} {v : ℕ → Bool}
variable {D : DataBank} {n' d' h' : ℕ → ℕ}

open PositiveRoute (permBank restored restored_ready restored_read restore_ready)

def psUnsort (h : ℕ) (hn : 2≤n) (hd : 2≤d) : BinaryMap (psSortedWidth n d h) (psSpan n d h) where
  count := stableCost n (bits n) h
  rows := stableRows (psSortedWidth n d h) n (bits n) h (permBank n d h) (PositiveRoute.keyBank n d h)
  out := joinAt (compactCellsSize n d) id (interleave h (restored n d h))
  pos := Nat.add_pos_left (compactCellsPos hn hd) _
  safe := stable_safe (restore_ready n d h)
  ready := join_safe ((seq_safe _).weaken
    (((Nat.le_add_right (compactCellsSize n d) (n*h)).trans (Nat.le_add_right ..)).trans
      (Nat.le_add_right ..))) (interleave_safe (restored_ready n d h))

theorem psUnsort_run (h : ℕ) (hn : 2≤n) (hd : 2≤d) (J : Tableau n d) (K : Keys n h) :
    ComputesBits (psUnsort h hn hd) (psSorted J K) (join (decodeData J) (psKeys K)) := by
  intro v hx hs
  have hv := restored_read hx hs
  have hu := (at_join.mp (at_join.mp hx).1).1
  exact (reads_seq hu).joined hv

theorem psUnsort_count (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psUnsort h hn hd).count = stableCost n (bits n) h := rfl

theorem psUnsort_bound (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psUnsort h hn hd).count ≤ 25 * joinMass n (bits n) h :=
  stableCost_bound hn _ _

theorem psUnsort_print (hf : Fast n') (hg : Fast d') (hh : Fast h')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => psUnsort (h' q) (hn q) (hd q)) := by
  have hw := bits_small.binary.comp hf
  have hu := TMPair.unpair.fst
  have ha := hf.comp hu
  have hb := hh.comp hu
  have hc := (compactCellsSize_fast hf hg).comp hu
  have hk := nplus hc (nprod ha hb)
  have hv := hw.comp hu
  have hz := (psSortedWidth_fast hf hg hh).comp hu
  have hp : BinaryBank (fun q : ℕ => permBank (n' q.unpair.1) (d' q.unpair.1) (h' q.unpair.1)) :=
    fun {_} hi => wordAt_fast hk hv hi
  have hq : BinaryBank (fun q : ℕ => PositiveRoute.keyBank (n' q.unpair.1) (d' q.unpair.1) (h' q.unpair.1)) :=
    fun {_} hi => wordAt_fast hc hb hi
  have hi : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  have hs : BinaryBank (fun q : ℕ => restored (n' q.unpair.1) (d' q.unpair.1) (h' q.unpair.1)) :=
    fun {_} hj => stableBank_fast hz ha hv hb hp hq hj
  refine ⟨stableCost_fast hf hw hh,?_,?_⟩
  · intro i hi'
    exact stableRows_fast hz ha hv hb hp hq hi'
  · intro i hi'
    exact joinAt_fast hc hi (interleave_fast hb hs) hi'

end FourierSchur.SmallUniform

end
end

-- Main Grover Queue
section

/-! # A table query sharing the amplification workspace -/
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

open Control (place place_length promote pack)
open ShuffleLift (slot slot_ket slot_run)

def bank (N r a : ℕ) : Model.Layout (N+r+a) (a+r) N :=
  promote (turn (flat (N+r) a)) (turn (flat N r))

theorem bank_pack (x : Bits N) (y : Bits r) (i : Bits a) :
    pack (bank N r a) x (join i y) = join (join x y) i := by
  change pack (bank N r a) x (pack (flat a r) y i) = _
  rw [bank,Control.pack_promote,pack_turn,pack_turn]
  rfl

theorem bank_address (N r a : ℕ) (j : Fin (a+r)) :
    (bank N r a (.inl j)).val = if j.val<a then N+r+j.val else N+(j.val-a) := by
  unfold bank
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [show i.castAdd r = left _ _ i from rfl,promote_left,
      if_pos (show (left a r i).val<a from i.isLt)]
    rfl
  · rw [show Fin.natAdd a i = right _ _ i from rfl,promote_right,
      if_neg (show ¬(right a r i).val<a from Nat.not_lt.mpr (Nat.le_add_right _ _))]
    change N+i.val=N+(a+i.val-a)
    omega

def queue (T : Circuit (a+u)) (N : ℕ) (h : u≤r) : Circuit (N+r+a) :=
  place (bank N r a) (widen (Nat.add_le_add_left h a) T)

theorem queue_length (T : Circuit (a+u)) (N : ℕ) (h : u≤r) :
    (queue T N h).length = T.length := by
  rw [queue,place_length,widen_length]

theorem queue_run (T : Circuit (a+u)) (h : u≤r) (i j : Bits a)
    (hT : run T (ket (join i (zeros u))) = ket (join j (zeros u))) (v : Space N) :
    run (queue T N h) (branch i (clean N r v)) = branch j (clean N r v) := by
  have he : run (widen (Nat.add_le_add_left h a) T) (ket (join i (zeros r))) =
      ket (join j (zeros r)) := by
    rw [← NandCompiler.clean_ket,← NandCompiler.clean_ket,← ReachPad_add] at hT ⊢
    rw [← ReachPad_comp (Nat.le_add_right a u) (Nat.add_le_add_left h a),
      widen_run,hT,ReachPad_comp]
  have hx (x : Bits N) : run (queue T N h) (ket (join (join x (zeros r)) i)) =
      ket (join (join x (zeros r)) j) := by
    rw [← bank_pack,← bank_pack,← slot_ket,← slot_ket,queue,slot_run,he]
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,NandCompiler.clean_ket,branch_ket,hx]

theorem queue_print {T : ∀ i, Circuit (f i+g i)} (ha : Fast f) (hN : Fast h) (hr : Fast l)
    (hT : Uniform parameters _ T) (hu : ∀ i, g i≤l i) :
    Uniform parameters (fun i => h i+l i+f i) (fun i => queue (T i) (h i) (hu i)) := by
  refine place_print (widen_uniform hT (nplus ha hr) (fun i => Nat.add_le_add_left (hu i) _))
    _ (nplus (nplus hN hr) ha)
    (fun i j => if j<f i then h i+l i+j else h i+(j-f i)) ?_
    (fun i => bank_address _ _ _)
  intro v j hv hj
  exact A2TM.choose (p:=fun i => j i<f (v i))
    (nat_lt.comp (hj.pair (ha.comp hv))) (nplus ((nplus hN hr).comp hv) hj)
    (nplus (hN.comp hv) (nat_sub.comp (hj.pair (ha.comp hv))))

end FourierSchur.SmallUniform.MainGrover

end
end
