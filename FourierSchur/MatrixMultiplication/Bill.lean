import FourierSchur.Uniformity.RefineSlotPrefix
import FourierSchur.Uniformity.PositiveScanIter
import FourierSchur.Uniformity.RefineSlotCircuit
import FourierSchur.Uniformity.StageIOBounds
import FourierSchur.Uniformity.PositiveElementaryArgsPorts
import FourierSchur.MatrixMultiplication.Cost

-- Main Shear Bill
section

/-! # Gate count of the padded matrix multiplier -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

def layer (d m w k : ℕ) := (linearFee d w*m + 4*(m*w))*k

theorem passes_count (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ) (hw : 0<w) :
    (passes hR hv a b c k hw).count =
      2*layer (v^2) (R^k) w k + (atom .times hw).count*(R^k) + layer R (R^k) w k := by
  have hm := lanes hR k
  change (0+(stack hm hw (down hR a k) k).count + (0+(stack hm hw (down hR b k) k).count) +
    (atom .times hw).count*(R^k)) + (stack hm hw (up hv c k) k).count = _
  simp only [stack_count,Fintype.card_prod,Fintype.card_fin,layer,pow_two]
  ring

theorem scaled_count (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ)
    (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    (scaledMap hR hv a b c k hn hp hw).count =
      4*(R^k) + (2*layer (v^2) (R^k) w k + (atom .times hw).count*(R^k) +
        layer R (R^k) w k) := by
  rw [← passes_count hR hv a b c k hw]
  change (0+2*(R^k)+(0+2*(R^k)))+(passes hR hv a b c k hw).count = _
  ring

theorem restore_count (D : Divisor d) (k : ℕ) (hp : 0<p) :
    (restore D k hp).count = 2 + (atom .times (work_pos d k hp)).count := by
  change 2+0+_+0 = _
  rw [Nat.add_zero,Nat.add_zero]

theorem layer_mono (hd : d≤R) (m w k : ℕ) : layer d m w k ≤ layer R m w k := by
  unfold layer linearFee
  gcongr

theorem charge (h : n^2≤M) (hr : v^2≤R) (hm : t≤26*(w+1)^2) (k : ℕ) :
    4*M + (2*layer (v^2) M w k + t*M + layer R M w k) + (2+t)*n*n ≤
      M * (1000*(R+1)*(w+1)^2*(k+1)) := by
  rw [Nat.mul_assoc (2+t),← pow_two]
  calc
    _ ≤ 4*M+(2*layer R M w k + (26*(w+1)^2)*M + layer R M w k) +
        (2+26*(w+1)^2)*M := by gcongr; exact layer_mono hr _ _ _
    _ ≤ _ := by
      unfold layer linearFee
      ring_nf
      omega

theorem Scheme.charge (S : Scheme) (hn : 0<n) (hp : 0<p) :
    (S.low hn hp).count ≤ S.volume n *
      (1000*(S.R+1)*(S.width n p+1)^2*(S.depth n+1)) := by
  let hw := work_pos S.d (S.depth n) hp
  change (scaledMap S.hR S.hv S.a S.b S.c (S.depth n) hn hp hw).count +
    (restore S.D (S.depth n) hp).count*n*n ≤ _
  rw [scaled_count,restore_count]
  exact MainShear.charge (S.fits n) S.capacity (atom_bound .times hw) (S.depth n)

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Cursor TM
section

/-! # Printing the traversal cursor independently of the number of sites -/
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
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

namespace PS

open CFourKernel (rank)
open CBuildScan (position)
theorem input_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => widthIn (f q) (g q)) := nprod hf (raw_fast hg)

theorem stateIn_print (hf : Fast f) : BinaryPrinted (fun q => stateIn (f q)) :=
  (BinaryPrinted.snd (site_fast hf) (fun _ => state_pos _)).comp
    (BinaryPrinted.fst (fun _ => frame_pos _) _) (half_fast hf) (frame_fast hf)

theorem rank_fast (hf : Fast f) (hg : Fast g) (b : Bool) :
    Fast (fun q => if b then g q else f q-1-g q) := by
  cases b
  · exact nat_sub.comp ((nat_sub.comp (hf.pair (fast_const 1))).pair hg)
  exact hg

theorem position_fast (hf : Fast f) (hi : Fast h) (hm : ∀ q, 0<f q) (b : Bool) :
    Fast (fun q => (CBuildScan.position b (positiveClamp (hm q) (h q))).val) := by
  have hc := min_binary hi (nat_sub.comp (hf.pair (fast_const 1)))
  cases b
  · exact rank_fast hf hc false
  exact hc

theorem cursor_print (hf : Fast f) (hg : Fast g) (hi : Fast h) (hm : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => cursor (hm q) (g q) b (h q)) := by
  have hu := input_fast hf hg
  exact (BinaryPrinted.entry (fun _ => raw_pos _) (raw_fast hg) (position_fast hf hi hm b)).comp
    (BinaryPrinted.fst (fun q => Nat.mul_pos (hm q) (raw_pos _)) _)
    (nplus hu (half_fast hg)) hu

theorem iteration_print (hf : Fast f) (hg : Fast g) (hi : Fast h) (hm : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => iteration (hm q) (g q) b (h q)) := by
  have hu := input_fast hf hg
  have ha := half_fast hg
  have hs := nplus hu ha
  have hc := cursor_print hf hg hi hm b
  have hr := raw_fast hg
  have ht := (stateIn_print hg).comp (BinaryPrinted.snd hu (fun _ => half_pos _)) hs ha
  exact (advance_print hg).comp (((localFlag_print hg b).comp hc hs hr).pair
    (((localSite_print hg b).comp hc hs hr).pair ht hs (site_fast hg)) hs (fast_const 1))
    hs (nplus (fast_const 1) (frame_fast hg))

theorem rate_fast (hf : Fast f) (b : Bool) : Fast (fun q => rate (f q) b) := by
  have ht := (iteration_print (fast_const 1) hf (fast_const 0) (fun _ => Nat.succ_pos _) b).count
  simpa only [iteration_count] using ht

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward
section

/-! # Actual backwards matrix sweep, with one program per site and no recomputation -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

open CTwoBase (diag side)
variable {Q : psBand m r w} {j₀ : Fin m} {V : psM r w} {b₀ : Bool}

def psBackwardMap (hm : 0<m) (hr : 0<r) (w : ℕ) :
    BinaryMap (m*psDataWidth r w) (m*psSiteWidth r w) where
  count := 2+psBackFee m r w
  rows := concatAt 2 firstPair (psBackRows m r w)
  out := interleave (psSiteWidth r w) (psBackOut m r w)
  pos := Nat.mul_pos hm ((pmWidth_pos hr w).trans_le (Nat.le_add_right ..))
  safe := concat_safe (firstPair_safe _) (psBackRows_safe _ _ _)
  ready := by
    rw [← Nat.add_assoc]
    exact interleave_safe (psBackOut_safe _ _ _)

theorem psBackwardMap_run (hm : 0<m) (hr : 0<r) (Q : psBand m r w) :
    ComputesBits (psBackwardMap hm hr w) (psDeck Q) (psSites Q) := by
  intro v hv hh
  obtain ⟨ha,hb⟩ := concat_run hh
  exact psPack (psBackOut_read hr hv (firstPair_run ha) hb)

theorem psBackwardMap_print (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hm : ∀ q, 0<l q) (hr : ∀ q, 0<f q) :
    BinaryPrinted (fun q => psBackwardMap (hm q) (hr q) (e q)) := by
  have ha := hl.comp TMPair.unpair.fst
  have ht := hf.comp TMPair.unpair.fst
  have hw := he.comp TMPair.unpair.fst
  refine ⟨nplus (fast_const 2) (psBackFee_fast hl hf he),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast (psBackRows_fast ha ht hw) hi
  · intro i hi
    exact interleave_fast (psSiteWidth_fast ht hw) (psBackOut_fast ha ht hw) hi

theorem psBackwardMap_bound (hm : 0<m) (hr : 0<r) (w : ℕ) :
    (psBackwardMap hm hr w).count ≤ 170000000*m*(r+w+1)^8 := by
  have hp : 2+pmCFee r w ≤ 170000000*(r+w+1)^8 := pmProduct_bound hr w
  have ha := Nat.mul_le_mul_right m hp
  have hb := Nat.mul_le_mul_left (pmCFee r w) (Nat.sub_le m 1)
  rw [Nat.add_mul,Nat.mul_right_comm 170000000] at ha
  change 2+pmCFee r w*(m-1) ≤ _
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Plan
section

/-! # Two comparison matrices and one output pass -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

variable {H L R C : DataBank}

def stripFirst (z : ℕ) (H : DataBank) (j i : ℕ) :=
  rfFields (H i) (fixedWord z j) (fixedWord z j)

def stripSecond (U L : DataBank) (j i : ℕ) := rfFields (U i) (L i) (L j)

def stripThird (z n : ℕ) (U V R C : DataBank) (j : ℕ) :=
  stripFields (U j) (V j) (R j) (C j) (fixedWord z n)

def stripMidBase (N n w : ℕ) := N+stripMatrixFee n w stripHit
def stripFinal (N n w : ℕ) := stripMidBase N n w+stripMatrixFee n w stripEarlier
def stripUsedBank (N z n w : ℕ) := stripMatrixPort N z n w stripHit
def stripLessBank (N z n w : ℕ) := stripMatrixPort (stripMidBase N n w) z n w stripEarlier
def stripLast (N z n w : ℕ) (R C : DataBank) :=
  stripThird z n (stripUsedBank N z n w) (stripLessBank N z n w) R C

def stripPlanFee (n w : ℕ) :=
  stripMatrixFee n w stripHit + (stripMatrixFee n w stripEarlier + eUnit w stripWrite*n)

def stripPlan (N z n w : ℕ) (H L R C : DataBank) :=
  concatAt (stripMatrixFee n w stripHit) (stripMatrixRows N z n w stripHit (stripFirst z H))
    (concatAt (stripMatrixFee n w stripEarlier)
      (stripMatrixRows (stripMidBase N n w) z n w stripEarlier
        (stripSecond (stripUsedBank N z n w) L))
      (eRows (stripFinal N n w) z w stripWrite (stripLast N z n w R C)))

def stripPlanOut (N z n w s : ℕ) (R C : DataBank) :=
  interleave s (eItem (stripFinal N n w) z w stripWrite (stripLast N z n w R C))

theorem stripPlan_bounds (N n w : ℕ) : N≤stripMidBase N n w ∧ stripMidBase N n w≤stripFinal N n w :=
  ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem stripLast_before (hz : z+2≤N) (hr : Available N n w R) (hc : Available N n w C) :
    ∀ i<n, ∀ x, Accepts (stripFinal N n w) w (stripLast N z n w R C i x) := by
  obtain ⟨ha,hb⟩ := stripPlan_bounds N n w
  intro i hi x
  cases x
  · exact (stripMatrix_before hz n w stripHit i hi).weaken hb
  · exact stripMatrix_before (hz.trans ha) n w stripEarlier i hi
  · exact (hr i hi).weaken (ha.trans hb)
  · exact (hc i hi).weaken (ha.trans hb)
  exact (fixedWord_safe _ _ _).weaken (hz.trans (ha.trans hb))

theorem stripPlan_before (hz : z+2≤N) (hs : s≤w)
    (hr : Available N n w R) (hc : Available N n w C) :
    Accepts (N+stripPlanFee n w) (n*s) (stripPlanOut N z n w s R C) := by
  obtain ⟨ha,hb⟩ := stripPlan_bounds N n w
  have he : N+stripPlanFee n w=stripFinal N n w+eUnit w stripWrite*n := by
    simp only [stripPlanFee,stripFinal,stripMidBase,Nat.add_assoc]
  rw [he]
  exact interleave_safe (fun j hj i hi => eItem_before stripWrite (hz.trans (ha.trans hb))
    (stripLast_before hz hr hc) hj i (hi.trans_le hs))

theorem stripPlan_safe (hz : z+2≤N) (hw : 0<w) (hh : Available N n w H)
    (hl : Available N n w L) (hr : Available N n w R) (hc : Available N n w C) :
    Live N (stripPlanFee n w) (stripPlan N z n w H L R C) := by
  obtain ⟨ha,hb⟩ := stripPlan_bounds N n w
  apply concat_safe
  · apply stripMatrix_safe hz hw
    intro j _ i hi x
    cases x
    · exact hh i hi
    · exact (fixedWord_safe _ _ _).weaken hz
    exact (fixedWord_safe _ _ _).weaken hz
  apply concat_safe
  · apply stripMatrix_safe (hz.trans ha) hw
    intro j hj i hi x
    cases x
    · exact stripMatrix_before hz n w stripHit i hi
    · exact (hl i hi).weaken ha
    exact (hl j hj).weaken ha
  exact eRows_safe stripWrite (hz.trans (ha.trans hb)) hw (stripLast_before hz hr hc)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal
section

/-! # Near-linear gate and width bounds for terminal refinement conversion -/
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open RoutingRecord (Word)
open LabelConversion (Updates Queries Packed Tableau)
open BitCircuit (width code)
open NandCompiler (ket join zeros)
open Tableaux (Shape SSYT SYT Cell)
open SchurCode (rowMajor)
open scoped Classical
variable {n m N k t u w z i j d a b c : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S R : ℕ → DataBank}

theorem rtBits_le (n : ℕ) : SmallValid.bits n ≤ bits n :=
  Nat.clog_mono_right 2 (Nat.le_succ n)

theorem rtCost_le (hn : 0<n) (hd : bits n+1≤w)
    (ha : a+b≤bits n+rawStride n) :
    rtCost n a b ≤ 1302*n*w^3 := by
  have hp : n+1 ≤ 2^bits n := Nat.le_pow_clog (by decide) _
  have hc : SmallValid.bits (n+n+1) ≤ bits n+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have hw : 0<w := by omega
  have hv : 0<n*w^3 := by positivity
  have ht := rtBits_le n
  unfold rawStride at ha
  have he : ledgerExactSize n n a b ≤ 1300*(n*w^3) := by
    apply (ledgerExact_bound (m:=n) (k:=n) (by omega) a b).trans
    unfold joinMass
    calc
      _ ≤ 130*((n+n)*(5*w)*w^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
          (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by ring
  rw [rtCost,Nat.mul_assoc]
  omega

theorem rtLen_le (hn : 0<n) (hd : bits d+bits n+1≤w) (ha : a≤2*w) :
    rtLen (compactCellsSize n d) n a ≤ 5*n*w^3 := by
  have hw : 0<w := by omega
  have hv : 0<n*w^3 := by positivity
  have hh := rtBits_le n
  have he := rtBits_le d
  have hq : w≤w^3 := Nat.le_self_pow (by decide) _
  have hu : gridRecordWidth n d ≤ 2*w^3 := by unfold gridRecordWidth;omega
  have hx := Nat.mul_le_mul_left n hu
  have hy := Nat.mul_le_mul_left n (show a≤2*w^3 by omega)
  rw [Nat.mul_left_comm] at hx hy
  rw [rtLen,compactCellsSize,Nat.mul_assoc]
  omega

theorem rfTerminal_bound (hn : 0<n) (d : ℕ) :
    (rfTerminal n d).length ≤ 32000*n*(bits d+bits n+1)^3 ∧
    rfTerminalWidth n d ≤ 32000*n*(bits d+bits n+1)^3 := by
  let w := bits d+bits n+1
  have hs : bits n+1 ≤ w := by unfold w; omega
  have hc : rawStride n≤2*w := by unfold rawStride; have := rtBits_le n;omega
  have hl : rtFirst n d ≤ 5*n*w^3 := rtLen_le hn le_rfl (by omega)
  have hm : rtLast n d ≤ 5*n*w^3 := rtLen_le hn le_rfl hc
  have h₁ := rtCost_le (a:=bits n) (b:=rawStride n) hn hs le_rfl
  have h₂ := rtCost_le (a:=rawStride n) (b:=bits n) hn hs (by omega)
  have ht : (rfTerminal n d).length ≤ 12*(rtCost n (bits n) (rawStride n)+
      rtCost n (rawStride n) (bits n)) + rtFirst n d + 2*rtLast n d :=
    codec_fee (rtForward n d) (rtInverse n d)
  have hv : 0<n*w^3 := by unfold w;positivity
  simp only [Nat.mul_assoc] at hl hm h₁ h₂ ⊢
  constructor
  · exact ht.trans (by change _ ≤ 32000*(n*w^3);omega)
  · change rfTerminalWidth n d ≤ 32000*(n*w^3)
    unfold rfTerminalWidth
    omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Channel
section

/-! # Uniform generation including all reflections and amplification rounds -/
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

def rfLoad (n a p : ℕ) := sampleWidth (rfControl n a p) a p
def rfSampleRoom (n a p : ℕ) :=
  rfLoad n a p + (2+(2+rfTestPrice n (rfPrecision a p)+3)) + rfLoad n a p
def rfSignalRoom (n a p : ℕ) := rfSampleRoom n a p + (2*a+1)
abbrev rfTagWidth (n a p : ℕ) := rfControl n a p + a
def rfChannelRoom (n a p : ℕ) :=
  rfSignalRoom n a p + (1+vacuumWork (rfTagWidth n a p) (rfSignalRoom n a p))

theorem rfKickBound (n a p : ℕ) :
    kickRoom (rfTest n a p) ≤ rfSampleRoom n a p := Nat.le_add_right _ _

theorem rfMirrorBound (n a p : ℕ) :
    mirrorBound (rfControl n a p) a p (rfSampleRoom n a p) := by
  change rfLoad n a p + rfLoad n a p + 2 < rfSampleRoom n a p
  unfold rfSampleRoom
  omega

theorem rfTagBound (n a p : ℕ) : rfTagWidth n a p < rfSignalRoom n a p := by
  have h := draw_room (rfMirrorBound n a p)
  unfold rfSignalRoom rfTagWidth
  unfold sampleWidth at h
  omega

theorem rfChannelTag (n a p : ℕ) : rfTagWidth n a p ≤ rfChannelRoom n a p :=
  (rfTagBound _ _ _).le.trans (Nat.le_add_right _ _)

def rfSignal (n a p : ℕ) : Circuit (rfSignalRoom n a p) :=
  rfCalibrated (rfKickBound n a p) (rfMirrorBound _ _ _)

def rfChannel (n a p : ℕ) : Circuit (rfChannelRoom n a p) :=
  let t := vacuumTest (rfTagBound n a p)
  boost (rfSignal n a p) t t (2^a)

theorem rfSampleRoom_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfSampleRoom (n' q) (a' q) (p' q)) := by
  have hs := sampleWidth_fast (rfControl_fast hn ha hp) ha hp
  have he := rfPrecision_fast ha hp
  have hm := nplus (rfMeterFee_fast hn he) (exprFee_fast rfFlag he)
  exact nplus (nplus hs (nplus (fast_const 2) (nplus
    (nplus (fast_const 2) hm) (fast_const 3)))) hs

theorem rfSignalRoom_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfSignalRoom (n' q) (a' q) (p' q)) :=
  nplus (rfSampleRoom_fast hn ha hp) (nplus (nprod (fast_const 2) ha) (fast_const 1))

theorem rfTagWidth_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfTagWidth (n' q) (a' q) (p' q)) := nplus (rfControl_fast hn ha hp) ha

theorem rfChannelRoom_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfChannelRoom (n' q) (a' q) (p' q)) := by
  have hs := rfSignalRoom_fast hn ha hp
  exact nplus hs (nplus (fast_const 1) (vacuumWork_fast (rfTagWidth_fast hn ha hp) hs))

theorem rfSignal_print (hn : Fast n') (ha : Small a') (hp : Fast p') :
    Uniform parameters (fun q => rfSignalRoom (n' q) (a' q) (p' q))
      (fun q => rfSignal (n' q) (a' q) (p' q)) := by
  have hs := rfSampleRoom_fast hn ha.binary hp
  have hu := rfSignalRoom_fast hn ha.binary hp
  have hv := rfControl_fast hn ha.binary hp
  have hk := kick_print (sampleWidth_fast hv ha.binary hp) (rfTest_print hn ha.binary hp)
  have hc := widen_uniform hk hs (fun q => rfKickBound _ _ _)
  have hm := mirrorPair_print hv ha.binary hp hs (fun _ => rfMirrorBound _ _ _)
  have ht := widen_uniform (draw_print hv ha.binary hp) hs
    (fun _ => draw_room (rfMirrorBound _ _ _))
  have hy := TMAdjoint.uniform_append (TMAdjoint.uniform_append ht (TMAdjoint.uniform_append hc hm))
    (TMAdjoint.uniform_dagger ht)
  exact TMAdjoint.uniform_append (widen_uniform hy hu (fun _ => Nat.le_add_right _ _))
    (carry_uniform (attenuate_print ((Small.const 2).mul ha)) hs)

theorem rfChannel_print (hn : Fast n') (ha : Small a') (hp : Fast p') :
    Uniform parameters (fun q => rfChannelRoom (n' q) (a' q) (p' q))
      (fun q => rfChannel (n' q) (a' q) (p' q)) := by
  have hs := rfSignalRoom_fast hn ha.binary hp
  have ht := rfTagWidth_fast hn ha.binary hp
  have hv := vacuum_print ht hs (fun _ => rfTagBound _ _ _)
  exact uniform_boost hs (vacuumWork_fast ht hs) (rfSignal_print hn ha hp) hv hv
    (drawPower_fast ha) (fun q => Nat.one_le_pow (a' q) 2 (by decide))
end FourierSchur.SmallUniform

end
end

-- Main Bundle Pair
section

/-! # Parallel symbol pairing on arbitrary nonempty lengths -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

def mbJoined (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) : Bits (mbOutput l a) :=
  code (Packed.mk (TensorBundle.put u y))

def mbJoinAt (hl : 0<l) (ha : 2≤a) (i : ℕ) :=
  let left := (positiveAt (mbLetter_pos ha) hl i).comp
    (BinaryMap.fst (Nat.mul_pos hl (mbLetter_pos ha)) (digitLength l (a+1)))
  let right := (positiveAt (mbTag_pos ha) hl i).comp
    (BinaryMap.snd (digitLength l a) (Nat.mul_pos hl (mbTag_pos ha)))
  (mbJoin ha).comp (left.pair right)

def mbLetterAt (hl : 0<l) (ha : 2≤a) (i : ℕ) :=
  (mbLetter ha).comp (positiveAt (mbSymbol_pos ha) hl i)
def mbTagAt (hl : 0<l) (ha : 2≤a) (i : ℕ) :=
  (mbTag ha).comp (positiveAt (mbSymbol_pos ha) hl i)

theorem mbJoinAt_count (hl : 0<l) (ha : 2≤a) (i : ℕ) :
    (mbJoinAt hl ha i).count≤(mbJoin ha).count := by
  change 0+0+ (0+0) + (mbJoin ha).count ≤ _
  simp

theorem mbLetterAt_count (hl : 0<l) (ha : 2≤a) (i : ℕ) :
    (mbLetterAt hl ha i).count≤(mbLetter ha).count :=
  (Nat.zero_add _).le

theorem mbTagAt_count (hl : 0<l) (ha : 2≤a) (i : ℕ) :
    (mbTagAt hl ha i).count≤(mbTag ha).count :=
  (Nat.zero_add _).le

def mbZip (hl : 0<l) (ha : 2≤a) : BinaryMap (mbInput l a) (mbOutput l a) :=
  BinaryMap.tab (mbJoinAt hl ha) (mbJoin ha).count (mbJoinAt_count hl ha) hl
def mbUnzip (hl : 0<l) (ha : 2≤a) : BinaryMap (mbOutput l a) (mbInput l a) :=
  (BinaryMap.tab (mbLetterAt hl ha) (mbLetter ha).count (mbLetterAt_count hl ha) hl).pair
    (BinaryMap.tab (mbTagAt hl ha) (mbTag ha).count (mbTagAt_count hl ha) hl)

theorem mbZip_run (hl : 0<l) (ha : 2≤a)
    (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) :
    ComputesBits (mbZip hl ha) (mbRow y u) (mbJoined y u) := by
  refine ComputesBits.tab (Z:=fun i : Fin l => code (finProdFinEquiv (u i,y i)))
    (mbJoinAt_count hl ha) hl ?_
  intro i
  have hx := ComputesBits.fst (Nat.mul_pos hl (mbLetter_pos ha)) (code (Packed.mk y)) (code (Packed.mk u))
  have hy := ComputesBits.snd (Nat.mul_pos hl (mbTag_pos ha)) (code (Packed.mk y)) (code (Packed.mk u))
  exact (mbJoin_run ha (u i) (y i)).comp
    (((positiveAt_run (mbLetter_pos ha) hl i (fun j => code (y j))).comp hx).pair
      ((positiveAt_run (mbTag_pos ha) hl i (fun j => code (u j))).comp hy))

theorem mbUnzip_run (hl : 0<l) (ha : 2≤a)
    (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) :
    ComputesBits (mbUnzip hl ha) (mbJoined y u) (mbRow y u) := by
  have h (i : Fin l) := positiveAt_run (mbSymbol_pos ha) hl i
    (fun j => code (finProdFinEquiv (u j,y j)))
  exact (ComputesBits.tab (Z:=fun i => code (y i)) (mbLetterAt_count hl ha) hl
    (fun i => (mbLetter_run ha (u i) (y i)).comp (h i))).pair
    (ComputesBits.tab (Z:=fun i => code (u i)) (mbTagAt_count hl ha) hl
      (fun i => (mbTag_run ha (u i) (y i)).comp (h i)))

end FourierSchur.SmallUniform

end
end

-- Main Shear End Printed
section

/-! # One binary generator for encoding, application, and adjoint decoding -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform
open MainShear (Family)
open MainHorner (room program)
open ShearGatesDecode (sandwich)
variable {τ : ℝ} {f u e l b : ℕ → ℕ}

theorem sweep_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) (hb : Fast b)
    {J : ∀ z, Circuit (SumWidth (f z) (e z) (b z))}
    (hj : Uniform parameters (fun z => SumWidth (f z) (e z) (b z)) J) :
    Uniform parameters (fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => sweep F (hn z) (h₁ z) (hk z) (l z) (J z)) := by
  have hw := width_fast hf hp.binary hκ.binary hb
  have hx := extra_fast F hf hp hκ hd hn h₁ hk
  have hc := uniform_flat hj (fun z => controlWidth (f z) (u z)) hw
  have ht := uniform_flat hc (fun z => extra F (hn z) (h₁ z) (hk z) (l z)) (nplus hw hx)
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append ht (gate_print F hf hp hκ hd hn h₁ hk hb))
    (TMAdjoint.uniform_dagger ht)

end FourierSchur.MainShearEnd

end
end

-- Main Shear Family
section

/-! # Uniform multiplication over binary words for every exponent strictly above omega -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

abbrev clock (n p : ℕ) := p+Nat.clog 2 n+1

theorem Scheme.rate (S : Scheme) (hn : 0<n) (hp : 0<p) :
    (S.low hn hp).count ≤ S.volume n *
      ((1000*(S.R+1)*(S.d+1)^2)*(clock n p)^6) := by
  have ht : S.depth n ≤ Nat.clog 2 n := Nat.clog_anti_left (by decide) S.rad
  have hw : S.width n p +1 ≤ (S.d+1)*clock n p := by
    unfold width work clock
    nlinarith [Nat.mul_le_mul_left S.d ht]
  have hk : S.depth n +1 ≤ clock n p := by unfold clock; omega
  apply (S.charge hn hp).trans
  calc
    _ ≤ S.volume n * (1000*(S.R+1)*((S.d+1)*clock n p)^2*clock n p) := by gcongr
    _ = S.volume n * (1000*(S.R+1)*(S.d+1)^2*(clock n p)^3) := by ring
    _ ≤ _ := by
      have h : 1≤clock n p := Nat.succ_pos _
      gcongr
      decide

theorem arithmetic_zero (v R k : ℕ) :
    Rank.arithmetic v R 0 k = R^k := by
  induction k with
  | zero => simp [Rank.arithmetic]
  | succ k ih => rw [Rank.arithmetic,ih,Nat.zero_mul,Nat.add_zero,pow_succ']

theorem uniform_product (hτ : Rank.omega < τ) : Nonempty (Family τ) := by
  obtain ⟨v,R,hv,alg,_,hc⟩ := Rank.arithmetic_bound hτ
  obtain ⟨d,hd,a,b,c,hi⟩ := Rank.integer_identity alg
  obtain ⟨D⟩ := divisor_exists hd
  let S : Scheme := ⟨v,R,d,hv,Rank.square_le_rank alg,D,a,b,c,hi⟩
  obtain ⟨K,hK,hR⟩ := hc 0
  let H : ℕ := 1000*(S.R+1)*(S.d+1)^2
  have hH : 0<H := by unfold H; positivity
  refine ⟨⟨S.low,S.run,S.print,K*(H:ℝ),by positivity,?_⟩⟩
  intro n p hn hp
  have hu : (S.volume n:ℝ) ≤ K*(n:ℝ)^τ := by
    have h := hR n hn
    rw [arithmetic_zero] at h
    exact h
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (S.rate hn hp)
  change ((S.low hn hp).count:ℝ) ≤ (↑(S.volume n * (H * clock n p^6):ℕ):ℝ) at hh
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow (clock n p)] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right hu (show 0≤(H:ℝ)*(clock n p:ℝ)^6 by positivity)).trans ?_)
  simp only [clock,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Sweep
section

/-! # One shared fold with all intermediate records retained in site order -/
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
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

namespace PS

def seed (m L : ℕ) := positiveZeros (widthIn m L) (half_pos L)
def walk (hm : 0<m) (L : ℕ) (b : Bool) :=
  (seed m L).fold (iteration hm L b) (rate L b) m (fun i => (iteration_count hm L b i).le)
def stage (m : ℕ) (b : Bool) (i : ℕ) := (if b then i else m-1-i)+1
def stageBank (m L : ℕ) (b : Bool) (i : ℕ) := (seed m L).foldOut (rate L b) (stage m b i)
def sweepFee (m L : ℕ) (b : Bool) := 2+BinaryMap.foldFee (rate L b) (positiveHalfWidth L)*m

theorem stage_at (b : Bool) (i : Fin m) :
    stage m b i.val = CFourKernel.rank b i+1 := rfl

theorem stage_before (b : Bool) (hi : i<m) : stage m b i ≤ m := by
  unfold stage
  split <;> omega

theorem stageBank_ready (m L : ℕ) (b : Bool) :
    Available (widthIn m L+sweepFee m L b) m (positiveHalfWidth L) (stageBank m L b) := by
  intro i hi
  rw [sweepFee,← Nat.add_assoc]
  exact ((seed m L).foldOut_ready (rate L b) (stage m b i)).weaken
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (stage_before b hi)) _)

def sweep (hm : 0<m) (L : ℕ) (b : Bool) : BinaryMap (widthIn m L) (m*positiveHalfWidth L) where
  count := sweepFee m L b
  rows := (walk hm L b).rows
  out := interleave (positiveHalfWidth L) (stageBank m L b)
  pos := Nat.mul_pos hm (half_pos L)
  safe := (walk hm L b).safe
  ready := interleave_safe (stageBank_ready _ _ _)

def sweepBits (x : RawInput m L) (b : Bool) :=
  pack (fun i => positiveHalfBits (positiveContexts x i b))

theorem sweep_run (hm : 0<m) (x : RawInput m L) (b : Bool) :
    ComputesBits (sweep hm L b) (positiveInputBits x) (sweepBits x b) := by
  intro v hx hr
  have h₀ : ComputesBits (seed m L) (positiveInputBits x) (positiveHalfBits (positiveHistory x b 0)) :=
    positiveZeros_run _ _ (zeroHalf L)
  have hh := BinaryMap.fold_run (P:=seed m L) (D:=iteration hm L b)
    (u:=fun j => positiveHalfBits (positiveHistory x b j)) (t:=m)
    (fun i => (iteration_count hm L b i).le) h₀ (fun _ hi => iteration_run hm x b hi) hx hr
  intro i
  obtain ⟨⟨j,a⟩,rfl⟩ := (finProdFinEquiv : Fin m × Fin (positiveHalfWidth L) ≃ Fin _).surjective i
  change v (interleave (positiveHalfWidth L) (stageBank m L b)
    (a.val+positiveHalfWidth L*j.val)) = _
  rw [Nat.add_comm,interleave_position _ _ _ a.isLt,sweepBits,SchurCode.pack_bit]
  exact hh (stage m b j.val) (stage_before b j.isLt) a

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Run
section

/-! # Reading the remaining strip from either physical prefix -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

variable {H L R C : DataBank} {A D : ℕ → ℕ}

theorem stripFirst_run (hz : FixedPair v z) (hw : 0<w) (hn : n<2^(w-1))
    (hx : ∀ i<n, stripPast n k X i ≤ n)
    (hh : stripStores v n w H (stripPast n k X))
    (hr : Runs N (stripMatrixFee n w stripHit)
      (stripMatrixRows N z n w stripHit (stripFirst z H)) v) :
    stripStores v n w (stripUsedBank N z n w) (stripUsed n k X) := by
  refine stripMatrix_run (P:=fun j i => stripPast n k X i = j)
    (H:=fun j i => rfInputs (stripPast n k X i) j j w) hz hw ?_ ?_ hr
  · intro j _ i hi x
    cases x
    · exact hh i hi
    · exact const_stores hz _ _
    exact const_stores hz _ _
  exact fun _ hj i hi => stripHit_val hw ((hx i hi).trans_lt hn) (hj.trans hn)

theorem stripSecond_run (hz : FixedPair v z) (hw : 0<w) (hn : n<2^(w-1))
    (ha : ∀ i<n, A i ≤ n) (hd : ∀ i<n, D i < 2^(w-1))
    (hu : stripStores v n w (stripUsedBank N z n w) A) (hl : stripStores v n w L D)
    (hr : Runs (stripMidBase N n w) (stripMatrixFee n w stripEarlier)
      (stripMatrixRows (stripMidBase N n w) z n w stripEarlier
        (stripSecond (stripUsedBank N z n w) L)) v) :
    stripStores v n w (stripLessBank N z n w) (stripLess n A D) := by
  refine stripMatrix_run (P:=fun j i => A i=0 ∧ D i<D j)
    (H:=fun j i => rfInputs (A i) (D i) (D j) w) hz hw ?_ ?_ hr
  · intro j hj i hi x
    cases x
    · exact hu i hi
    · exact hl i hi
    exact hl j hj
  exact fun j hj i hi => stripEarlier_val hw ((ha i hi).trans_lt hn) (hd i hi) (hd j hj)

theorem stripPlan_run (hT : Refines G T) (ht : l.val ≤ t) (hz : FixedPair v z) (hw : 0<w)
    (hn : n<2^(w-1)) (hd : d<2^(w-1)) (hs : s≤w)
    (hh : stripStores v n w H (stripPast n l.val (rfHistory t T)))
    (hl : stripStores v n w L (stripDigit G))
    (hr : stripStores v n w R (stripRow μ)) (hc : stripStores v n w C (stripCol μ))
    (hu : Runs N (stripPlanFee n w) (stripPlan N z n w H L R C) v) :
    Reads v (stripPlanOut N z n w s R C) (rfWord n s (rfTape (StripLaw.pool G T l))) := by
  obtain ⟨h₁,h₂⟩ := concat_run hu
  obtain ⟨h₃,h₄⟩ := concat_run h₂
  let M := stripMarks T l.val t
  let Q := stripLess n M (stripDigit G)
  have hm (i : ℕ) (_ : i<n) : M i≤n := stripCount_bound _ _
  have hq (i : ℕ) : Q i≤n := stripCount_bound _ _
  have ha := stripFirst_run hz hw hn (fun i _ => stripPast_small T l.val t i) hh h₁
  have hb := stripSecond_run hz hw hn hm (fun i hi => (stripDigit_small G hi).trans hd) ha hl h₃
  have he : ∀ j<n, ∀ x, Stores v (stripLast N z n w R C j x)
      (stripInputs n w M Q (stripRow μ) (stripCol μ) j x) := by
    intro j hj x
    cases x
    · exact ha j hj
    · exact hb j hj
    · exact hr j hj
    · exact hc j hj
    exact const_stores hz _ _
  have hv := (eRows_run (Z:=stripValue n M Q (stripRow μ) (stripCol μ)) stripWrite hz hw he
    (fun i hi => stripWrite_val hw ((hm i hi).trans_lt hn) ((hq i).trans_lt hn) n) h₄).1
  apply reads_packed (x:=Packed.mk (fun i : Fin n =>
    BitVec.ofNat s (rfTape (StripLaw.pool G T l) i.val)))
  intro i
  have hy := hv i.val i.isLt
  rw [stripValue_tape hT ht i.isLt,BitVec.ofInt_natCast] at hy
  apply stores_code.mp
  intro j hj
  refine (hy j (hj.trans_le hs)).trans ?_
  simp only [BitVec.getLsbD_ofNat,decide_eq_true hj,decide_eq_true (hj.trans_le hs)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap Flow
section

/-! # Carrying the preparation with coherent spectator registers and the same error -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open SmallCycleControl (bits)
open LabelConversion (Tableau tableau)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open Tableaux (SchurLabel Shape SSYT SYT Refines)
open scoped Classical
variable {n m N k t u w d a b : ℕ}
variable {R : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {l f g : ℕ → ℕ}

theorem rfBeside_ok (hc : R.Implements C η) (a : ℕ) :
    (R.beside a).Implements (carry a C) η := by
  by_cases he : 0≤η
  · exact hc.beside he a
  have hneg : η<0 := lt_of_not_ge he
  intro x y h
  have hz : x=0 := by
    apply (split (turn (flat a N))).injective
    rw [map_zero]
    apply PiLp.ext
    intro i
    have hp := (norm_nonneg _).trans (hc _ _ (h i))
    exact norm_le_zero_iff.mp (le_of_not_gt (fun ht =>
      (mul_neg_of_neg_of_pos hneg ht).not_ge hp))
  have hy : y=0 := norm_eq_zero.mp (((R.beside a).norm h).trans (by rw [hz,norm_zero]))
  simp [hz,hy]

variable {α : Type} [Fintype α]

theorem rfLiftBeside {x : Bits m} {y : α → Bits m} (p : Bits a) (f : α → ℂ)
    (hn : m≤N) (hw : a+N≤w)
    (h : R.step (basisPad N x) (∑ i, f i • basisPad N (y i))) :
    ((R.beside a).lift hw).step (basisPad w (join p x))
      (∑ i, f i • basisPad w (join p (y i))) := by
  have hr := BlockFlow.lift_step hw (BlockFlow.beside_step p h)
  have hk : a+m ≤ a+N := Nat.add_le_add_left hn a
  simp only [map_sum,map_smul,BlockFlow.slot_pad,basisPad_eq hk,ReachPad_comp] at hr
  simp only [basisPad_eq (hk.trans hw)]
  exact hr

theorem rfCarry_run {x : Bits m} {y : Bits k} (p : Bits a)
    (hx : m≤N) (hy : k≤N) (hw : a+N≤w)
    (h : run C (basisPad N x) = basisPad N y) :
    run (widen hw (carry a C)) (basisPad w (join p x)) = basisPad w (join p y) := by
  rw [basisPad_eq hx,basisPad_eq hy] at h
  exact carryWiden_run C hw x y p hx hy h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Expect
section

/-! # The signed threshold average has only one nonzero column -/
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

theorem rfWeight_sum (hv : StripColumn n a V) (i j : Fin (2^a)) (p : ℕ) :
    ∑ t : Fin (2^p), ∑ f : Bool, rfWeight (rfKey n a p V) j i t f =
      if j=0 then (rfMean V n a p i.val : ℂ) * ((2:ℂ)^p*2) else 0 := by
  let P := radicalTest (rfNum V n (V i.val) (rfGuard a p))
    (rfDen V n (rfGuard a p)) (2^p)
  have hs (t : Fin (2^p)) :
      ∑ f : Bool, rfWeight (rfKey n a p V) j i t f =
        if j=0 then ((if P t.val then 1 else 0 : ℝ):ℂ)*2 else 0 := by
    simp only [Fintype.sum_bool,rfWeight,rfPhase_exact hv,rfBit,rfAccepted]
    by_cases hj : j=0
    · subst j
      by_cases h : P t.val <;> simp [boolPhase,show radicalTest _ _ _ _ = P t.val from rfl,h] <;> ring
    · have he : j.val≠0 := fun he => hj (Fin.ext he)
      simp [he,boolPhase,hj]
  simp only [hs]
  split
  · simp only [← Finset.sum_mul,← Complex.ofReal_sum]
    rw [Fin.sum_univ_eq_sum_range (fun x => if P x then (1:ℝ) else 0)]
    simp only [rfMean,radicalAverage,Complex.ofReal_div,Complex.ofReal_pow, Complex.ofReal_ofNat,
      Nat.cast_pow,Nat.cast_ofNat,P]
    field_simp
  · simp
end FourierSchur.SmallUniform

end
end

-- Main Bundle Pair Print
section

/-! # Uniform production of all paired symbols in parallel -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

theorem mbJoinAt_print (hf : Fast f) (hg : Fast g) (hk : Fast h)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbJoinAt (hl i) (ha i) (h i)) := by
  have hn := digitLength_fast hf hg
  have hd := digitLength_fast hf (nplus hg (fast_const 1))
  have hw := mbInput_fast hf hg
  have hx := index_fast.comp hg
  have hy := bits_small.binary.comp hg
  have h₁ (i) := mbLetter_pos (ha i)
  have h₂ (i) := mbTag_pos (ha i)
  have h₃ := (positiveAt_print hf hx hk h₁ hl).comp
    (BinaryPrinted.fst (fun i => Nat.mul_pos (hl i) (h₁ i))
      (fun i => digitLength (f i) (g i+1))) hw hn
  have h₄ := (positiveAt_print hf hy hk h₂ hl).comp
    (BinaryPrinted.snd hn (fun i => Nat.mul_pos (hl i) (h₂ i))) hw hd
  exact (mbJoin_print hg ha).comp (h₃.pair h₄ hw hx) hw (nplus hx hy)

theorem mbZip_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbZip (hl i) (ha i)) :=
  BinaryPrinted.tab (D:=fun i => mbJoinAt (hl i) (ha i)) (mbInput_fast hf hg) (index_fast.comp (mbPair_fast hg))
    (mbJoin_print hg ha).count hf (fun i => mbJoinAt_count (hl i) (ha i)) hl
    (mbJoinAt_print (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
      TMPair.unpair.snd (fun i => hl i.unpair.1) (fun i => ha i.unpair.1))

theorem mbUnzip_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbUnzip (hl i) (ha i)) := by
  have hw := mbOutput_fast hf hg
  have h₁ := hf.comp TMPair.unpair.fst
  have h₂ := hg.comp TMPair.unpair.fst
  have h₃ (i : ℕ) := ha i.unpair.1
  have h₄ := index_fast.comp (mbPair_fast h₂)
  have h₅ := positiveAt_print h₁ h₄ TMPair.unpair.snd
    (fun i => mbSymbol_pos (h₃ i)) (fun i => hl i.unpair.1)
  have hv := hw.comp TMPair.unpair.fst
  have hx := BinaryPrinted.tab (D:=fun i => mbLetterAt (hl i) (ha i)) hw
    (index_fast.comp hg) (mbLetter_print hg ha).count hf
    (fun i => mbLetterAt_count (hl i) (ha i)) hl
    ((mbLetter_print h₂ h₃).comp h₅ hv h₄)
  have hy := BinaryPrinted.tab (D:=fun i => mbTagAt (hl i) (ha i)) hw
    (bits_small.binary.comp hg) (mbTag_print hg ha).count hf
    (fun i => mbTagAt_count (hl i) (ha i)) hl
    ((mbTag_print h₂ h₃).comp h₅ hv h₄)
  exact hx.pair hy hw (digitLength_fast hf hg)

end FourierSchur.SmallUniform

end
end

-- Main Readout Ports
section

/-! The scalar register is exactly the one by one complex shear register. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainReadout
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open scoped Classical
variable {q b n w k m : ℕ}
variable {f g l : ℕ → ℕ}
open MainHorner
open NandCompiler (join ket)
open BitCircuit (code)
open CountGate (lift expand)
open ShearGatesWords (Block)
open MainShear (table)

theorem pair_pos (h : 0<q) : 0<q+q := Nat.add_pos_left h _
theorem data_pos (h : 0<q) : 0<CountGate.size q := pair_pos (pair_pos h)
theorem q_fast (hf : Fast f) : Fast (fun i => CountGate.size (f i)) :=
  nplus (nplus hf hf) (nplus hf hf)

def singleton (h : 0<q) : BinaryMap q (MainShear.span 1 q) :=
  grid (by decide : 0<1) (fun _ _ => positiveId h) 0 (fun _ _ => le_rfl)
def inlet (h : 0<q) := duo h h (singleton h) (singleton h)
def liftMap (h : 0<q) := duo (pair_pos h) (pair_pos h) (inlet h) (inlet h)
def outlet (h : 0<q) :=
  duo (sp (by decide : 0<1) h) (sp (by decide : 0<1) h) (cell h 0 0) (cell h 0 0)
def dropMap (h : 0<q) := duo (sz (by decide : 0<1) h) (sz (by decide : 0<1) h) (outlet h) (outlet h)

theorem singleton_run (h : 0<q) (x : BitVec q) :
    ComputesBits (singleton h) (code x) (table (n:=1) (fun _ _ => x)) := by
  apply grid_run
  exact fun _ _ => positiveId_run h _

theorem inlet_run (h : 0<q) (x : CountGate.Word q) :
    ComputesBits (inlet h) (code x) (block (lift q x)) := by
  rw [show code x = join (code x.1) (code x.2) from pair_join ..]
  exact duo_run h h (singleton_run h x.1) (singleton_run h x.2)

theorem outlet_run (h : 0<q) (x : Block 1 q) :
    ComputesBits (outlet h) (block x) (code ((lift q).symm x)) := by
  change ComputesBits _ _ (code (x.1 0 0,x.2 0 0))
  rw [pair_join]
  exact duo_run _ _ (cell_run h 0 0 x.1) (cell_run h 0 0 x.2)

theorem lift_run (h : 0<q) (x : CountGate.Data q) :
    ComputesBits (liftMap h) (code x) (join (block (expand q x).1) (block (expand q x).2)) := by
  rw [show code x = join (code x.1) (code x.2) from pair_join ..]
  exact duo_run _ _ (inlet_run h x.1) (inlet_run h x.2)

theorem drop_run (h : 0<q) (x : ShearGatesPhysical.Plane 1 q) :
    ComputesBits (dropMap h) (join (block x.1) (block x.2)) (code ((expand q).symm x)) := by
  change ComputesBits _ _ (code ((lift q).symm x.1,(lift q).symm x.2))
  rw [pair_join]
  exact duo_run _ _ (outlet_run h x.1) (outlet_run h x.2)

end FourierSchur.MainReadout

end
end
