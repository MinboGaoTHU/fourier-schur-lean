import FourierSchur.Uniformity.PositiveScanSweepTM
import FourierSchur.CircuitPrimitives.PermutationNetworkPair
import FourierSchur.Uniformity.CosetMiddleCircuit
import FourierSchur.Uniformity.PositiveMatrixSign
import FourierSchur.Uniformity.PositiveMatchNorm
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Uniformity.StageIOBounds
import FourierSchur.Uniformity.PositiveOracleStable
import FourierSchur.Uniformity.CosetBack
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.CircuitAssembly.StablePrint

-- Small Uniform Chronology Refinement Amplify
section

/-! # Norm-one target and quantitative error of the full physical amplification -/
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

def rfError (a p : ℕ) : ℝ := 8*(2:ℝ)^a * ((2:ℝ)^a * (2*((2:ℝ)^p)⁻¹))
theorem rfError_pos (a p : ℕ) : 0<rfError a p := by unfold rfError;positivity

theorem rfGoal_grow (hs : rfTagWidth n a p ≤ N) (t : ℕ) (V : ℕ → ℕ) :
    rfGoal n a p (N+t) V = clean N t (rfGoal n a p N V) := by
  rw [rfGoal,rfGoal,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (fun z => (rfAmp V n i.val:ℂ) • z) (basisPad_grow hs _ t)

theorem rfAmplified (hv : StripColumn n a V) (p : ℕ) :
    ‖run (rfChannel n a p) (rfPoint n a p _ V 0) - rfGoal n a p _ V‖ ≤ rfError a p := by
  have hk := rfTagBound n a p
  have hz : tagProject (rfTagWidth n a p) (rfSignalRoom n a p) (rfPoint n a p _ V 0) =
      rfPoint n a p _ V 0 := tagProject_fixed _ _
  have hy : tagProject (rfTagWidth n a p) (rfSignalRoom n a p) (rfGoal n a p _ V) =
      rfGoal n a p _ V := by
    unfold rfTagWidth rfGoal rfPoint
    simp only [map_sum,map_smul,tagProject_fixed]
  have hr := projection_boost (t:=2^a) hk (rfSignal n a p)
    (Nat.one_le_pow a 2 (by decide)) hz hy (rfForward_error hv p) (rfReturn_error hv p)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hr
  unfold rfChannelRoom
  rw [rfGoal_grow hk.le]
  unfold rfPoint sampleTag
  rw [basisPad_grow hk.le]
  exact hr

theorem rfGoal_norm (hv : StripColumn n a V) (hp : rfTagWidth n a p ≤ N) :
    ‖rfGoal n a p N V‖ = 1 := by
  have h : ⟪rfGoal n a p N V,rfGoal n a p N V⟫_ℂ = 1 := by
    simp only [rfGoal,rfPoint,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
      sampleTag_delta hp,Complex.conj_ofReal,true_and,mul_ite,mul_one,mul_zero]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,← sq,
      ← Complex.ofReal_pow,← Complex.ofReal_sum,hv.unit,Complex.ofReal_one]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),h,RCLike.one_re,one_pow]
end FourierSchur.SmallUniform

end
end

-- Main Bundle Header
section

/-! # Exact routing with an untouched header of arbitrary binary width -/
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

def mbWith (b : ℕ) (hl : 0<l) (ha : 2≤a) : Circuit (b+mbRouteWidth l a) :=
  widen le_rfl (carry b (mbRoute hl ha))

theorem mbWith_print (hb : Fast h) (hf : Fast f) (hg : Fast g)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => h i + mbRouteWidth (f i) (g i))
      (fun i => mbWith (h i) (hl i) (ha i)) :=
  widen_uniform (carry_uniform (mbRoute_print hf hg hl ha) hb)
    (nplus hb (mbRouteWidth_fast hf hg)) (fun _ => le_rfl)

theorem mbWith_length (b : ℕ) (hl : 0<l) (ha : 2≤a) :
    (mbWith b hl ha).length = (mbRoute hl ha).length := by
  rw [mbWith,widen_length,carry,place_length]

theorem mbWith_run (hl : 0<l) (ha : 2≤a) (x : Bits b)
    (y : TensorBundle.Data l a) (w : TensorBundle.RowWord l a) :
    run (mbWith b hl ha) (basisPad _ (join x (join (code (Packed.mk y)) (code (Packed.mk w))))) =
      basisPad _ (join x (code (Packed.mk (TensorBundle.scatter y w)))) := by
  have h₁ := (Nat.le_add_right ..).trans (mbRoute_fit l a)
  have h₂ := (Nat.le_add_left ..).trans (mbRoute_fit l a)
  have hr := mbRoute_run hl ha y w
  rw [basisPad_eq h₁,basisPad_eq h₂] at hr
  exact carryWiden_run (mbRoute hl ha) le_rfl _ _ x h₁ h₂ hr

end FourierSchur.SmallUniform

end
end

-- Main Readout Pass TM
section

/-! The dyadic words and both arithmetic passes use one common binary printer. -/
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

theorem budget_fast (hf : Small f) : Fast (fun i => budget (f i)) := by
  have hs := span_small hf
  have h := backend.print (fast_const 1) hs (fun _ => by decide) (fun i => span_pos (f i))
  have h' := nprod (fast_const 30) (npow (nplus hs.binary (fast_const 1)) 2)
  exact nplus (fast_const 4) (nprod (fast_const 54) (nplus
    (nprod (nprod h' (fast_const 1)) (fast_const 1)) h.count))

theorem attach_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq : ∀ i, 0<f i) :
    WordPrinted (fun i => attach (hq i) (j i)) :=
  ((partMap_print hf hg hj false).pair (partMap_print hf hg hj true)).pair (lift_print hf.binary hq)

theorem detach_print (hf : Small f) (hq : ∀ i, 0<f i) :
    WordPrinted (fun i => detach (hq i)) :=
  (drop_print hf.binary hq).comp (WordPrinted.snd (zf (fast_const 1) (span_small hf).binary)
    (pf (fast_const 1) hf.binary) (fun i => pl (by decide : 0<1) (hq i)))

theorem maps_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq : ∀ i, 0<f i) (rev : Bool) :
    WordPrinted (fun i => maps (hq i) (j i) rev) := by
  have ha := attach_print hf hg hj hq
  have hz := detach_print hf hq
  cases rev
  · have h := pushMap_print backend (fast_const 1) (span_small hf) hf.binary hf.binary
      (fun _ => by decide) (fun i => span_pos (f i)) hq (fun i => room (f i))
    exact hz.comp (((h false).comp ((h true).comp (h false))).comp ha)
  · have h := pullMap_print backend (fast_const 1) (span_small hf) hf.binary hf.binary
      (fun _ => by decide) (fun i => span_pos (f i)) hq (fun i => room (f i))
    exact hz.comp (((h false).comp ((h true).comp (h false))).comp ha)

theorem pass_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq : ∀ i, 0<f i) (rev : Bool) :
    BinaryPrinted (fun i => pass (hq i) (j i) rev) :=
  (maps_print hf hg hj hq rev).printed.pad (budget_fast hf) (fun i => maps_bound (hq i) (j i) rev)

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Scan Budget
section

/-! # Factoring the gate count into a linear pass and a polynomial site cost -/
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

def model {R : Type} [CommSemiring R] (l E : R) : R :=
  let P := 500*l^2+2
  let D := 100*l+1
  let S := (l+1)*3+1
  let M := l+2+D*P
  let A := 1+M
  let H := M+S*A+S*S
  let T := (2+(2+(4*P+(1+9*P))*(P+1)+4*P)*D)*D
  let R₀ := E+6+(2+(1+9*P)*D+4*A)
  let C := 4+(R₀+4*A)*S
  let F := (2+(2+C)+4*A)*S
  let G := (2+(2+4)+4*A)*S
  T+(F+E*S+(G+2)+4*H)+4*H

theorem tickRate (L : ℕ) :
    (site L).count =
      (2+(2+mulFee (positivePowerWidth L)+4*positivePowerWidth L)*positiveDegrees L)*
        positiveDegrees L := by
  change 0+siteRate L*positiveDegrees L = _
  rw [Nat.zero_add]
  rfl

theorem rate_eq (L : ℕ) (b : Bool) : rate L b = (site L).count+(advance L).count := by
  cases b <;> change 0+0+(0+(0+0+(site L).count)+0)+(advance L).count = _ <;>
    simp only [zero_add,add_zero]

theorem fee_eq (L : ℕ) (b : Bool) :
    BinaryMap.foldFee (rate L b) (positiveHalfWidth L) = model L (positiveCellFee L true) := by
  rw [BinaryMap.foldFee,rate_eq,tickRate,advance_count,state_count,state_count,
    if_pos rfl,if_neg Bool.false_ne_true,collect_count,empty_count,roll_fee,plusAll_count,
    routeAll_count,BinaryMap.foldFee]
  rfl

theorem fee_bound (L : ℕ) (b : Bool) :
    BinaryMap.foldFee (rate L b) (positiveHalfWidth L) ≤ model L (positiveCellBound L) := by
  have he : positiveCellFee L true ≤ positiveCellBound L := positiveCellTile_bound L
  rw [fee_eq]
  unfold model
  dsimp only
  gcongr

theorem zip_count (hm : 0<m) (L : ℕ) : (zip hm L).count=0 := by
  change 0*m=0
  exact Nat.zero_mul _

theorem scan_count (hm : 0<m) (L : ℕ) :
    (positiveScan m L hm).count ≤ m*(4+2*model L (positiveCellBound L)) := by
  rw [positiveScan,count_comp,count_pair,zip_count,Nat.add_zero]
  have he (b : Bool) : (sweep hm L b).count ≤ m*(2+model L (positiveCellBound L)) := by
    change 2+BinaryMap.foldFee (rate L b) (positiveHalfWidth L)*m ≤ _
    rw [Nat.mul_comm m,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hm) (Nat.mul_le_mul_right _ (fee_bound L b))
  exact (Nat.add_le_add (he false) (he true)).trans_eq (by ring)

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Print
section

/-! # Definition 2.1 binary printer for the prefix-to-strip NAND map -/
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

theorem stripLookupRows_fast (hn : Fast f) (hd : Fast g) (hw : Fast e) (hk : Fast h) :
    TableRows (fun q => stripLookupRows (f q) (g q) (e q) (h q)) := by
  intro i hi
  have hz := rfPrefixSpan_fast hn hd
  exact concat_fast (fast_const 2) firstPair_fast
    (stripPlan_fast (nplus hz (fast_const 2)) hz hn (stripWork_fast hn hd hw)
      (stripPrior_fast hn hd hk) (stripDigits_fast hn hd) (stripRows_fast hn hd)
      (stripCols_fast hn hd)) hi

theorem stripLookupOut_fast (hn : Fast f) (hd : Fast g) (hw : Fast e) :
    TableBits (fun q => stripLookupOut (f q) (g q) (e q)) := by
  have hz := rfPrefixSpan_fast hn hd
  intro i hi
  exact stripPlanOut_fast (nplus hz (fast_const 2)) hz hn (stripWork_fast hn hd hw)
    hw (stripRows_fast hn hd) (stripCols_fast hn hd) hi

theorem stripLookup_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hi : Fast h)
    (hn : ∀ q, 0<f q) (hw : ∀ q, 0<e q) :
    BinaryPrinted (fun q => stripLookup (f q) (g q) (e q) (h q) (hn q) (hw q)) :=
  ⟨stripLookupFee_fast hf hg he,stripLookupRows_fast (hf.comp TMPair.unpair.fst)
    (hg.comp TMPair.unpair.fst) (he.comp TMPair.unpair.fst) (hi.comp TMPair.unpair.fst),
    stripLookupOut_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
      (he.comp TMPair.unpair.fst)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap
section

/-! # Explicit overhead of retained-label decoding with clean work registers -/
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

theorem rfDecoder_length (hn : rfPrefixSpan n d ≤ N) (C : Circuit N) :
    (rfDecoder hn C).length =
      (decodeBack n d).length + C.length + ((rfTerminal n d).length + (decodeFront n d).length) := by
  simp only [rfDecoder,rfWrapInitial,rfWrapFinal,List.length_append,widen_length,
    SchurControl.carry,place_length,dagger_cost]

theorem rfDecoder_bound (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d) (C : Circuit N) :
    (rfDecoder hn C).length ≤ C.length + 34000*n*(bits d+bits n+1)^3 ∧
    rfDecoderWidth n d N ≤ N + 34000*n*(bits d+bits n+1)^3 := by
  obtain ⟨ha,hb⟩ := decodeBack_bound hn₂ hd₂
  obtain ⟨hc,he⟩ := decodeFront_bound hn₂ hd₂
  obtain ⟨ht,hu⟩ := rfTerminal_bound (show 0<n by omega) d
  have hp : pathSpan n ≤ decodeBackWidth n d :=
    (Nat.le_add_right ..).trans (decodeBackOut n d)
  have hv : n*(bits d+bits n+1)*(bits n+1)^2 ≤ n*(bits d+bits n+1)^3 := by
    rw [pow_succ _ 2,Nat.mul_comm (_^2),← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  rw [rfDecoder_length]
  unfold rfDecoderWidth
  simp only [Nat.mul_assoc] at ha hb hc he ht hu hv ⊢
  omega

theorem rfDecoder_reverse_bound (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d)
    (C : Circuit N) :
    (dagger (rfDecoder hn C)).length ≤ C.length + 34000*n*(bits d+bits n+1)^3 := by
  rw [dagger_cost]
  exact (rfDecoder_bound hn hn₂ hd₂ C).1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Axis
section

/-! # A coherent column in each orthogonal spectator sector -/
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

namespace BlockFlow
variable {x y : Space N} {C : Circuit N}

def axis (hx : ‖x‖=1) (hy : ‖y‖=1) : BlockFlow N where
  step u v := ∃ z : ℂ, u=z • x ∧ v=z • y
  zero := ⟨0,(zero_smul ℂ _).symm,(zero_smul ℂ _).symm⟩
  add := by
    rintro _ _ _ _ ⟨s,rfl,rfl⟩ ⟨t,rfl,rfl⟩
    exact ⟨s+t,(add_smul _ _ _).symm,(add_smul _ _ _).symm⟩
  scale := by
    rintro s _ _ ⟨t,rfl,rfl⟩
    exact ⟨s*t,smul_smul _ _ _,smul_smul _ _ _⟩
  norm := by
    rintro _ _ ⟨s,rfl,rfl⟩
    rw [norm_smul,hy,norm_smul,hx]

theorem axis_step (hx : ‖x‖=1) (hy : ‖y‖=1) : (axis hx hy).step x y :=
  ⟨1,(one_smul ℂ _).symm,(one_smul ℂ _).symm⟩

theorem axis_ok (hx : ‖x‖=1) (hy : ‖y‖=1) (hc : ‖run C x-y‖≤δ) :
    (axis hx hy).Implements C δ := by
  rintro _ _ ⟨s,rfl,rfl⟩
  rw [map_smul,← smul_sub,norm_smul,norm_smul,hx,mul_one,mul_comm δ]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

end BlockFlow

theorem rfAxis (hv : StripColumn n a V) (p : ℕ) :
    ∃ R : BlockFlow (rfChannelRoom n a p), R.Implements (rfChannel n a p) (rfError a p) ∧
    R.step (rfPoint n a p _ V 0) (rfGoal n a p _ V) := by
  have hx : ‖rfPoint n a p (rfChannelRoom n a p) V 0‖=1 := sampleTag_norm _ _
  have hy := rfGoal_norm hv (rfChannelTag n a p)
  exact ⟨_,BlockFlow.axis_ok hx hy (rfAmplified hv p),BlockFlow.axis_step hx hy⟩

theorem rfSector (p : ℕ) (P : Bits b → (ℕ → ℕ) → Prop) (h : ∀ x V, P x V → StripColumn n a V)
    (hu : ∀ x V W, P x V → P x W → V=W) :
    ∃ R : Bits b → BlockFlow (rfChannelRoom n a p),
      (∀ x, (R x).Implements (rfChannel n a p) (rfError a p)) ∧
      ∀ x V, P x V → (R x).step (rfPoint n a p _ V 0) (rfGoal n a p _ V) := by
  suffices ∀ x, ∃ A : BlockFlow (rfChannelRoom n a p),
      A.Implements (rfChannel n a p) (rfError a p) ∧
      ∀ V, P x V → A.step (rfPoint n a p _ V 0) (rfGoal n a p _ V) by
    choose A ha hv using this
    exact ⟨A,ha,hv⟩
  intro x
  by_cases hx : ∃ V, P x V
  · obtain ⟨V,hv⟩ := hx
    obtain ⟨R,hr,hs⟩ := rfAxis (h x V hv) p
    exact ⟨R,hr,fun W hw => hu x V W hv hw ▸ hs⟩
  exact ⟨_,(BlockFlow.strict_ok _).mono (rfError_pos a p).le,
    fun V hv => (hx ⟨V,hv⟩).elim⟩
end FourierSchur.SmallUniform

end
end

-- Main Bundle Log
section

/-! # Bit lengths and a uniform cubic bound for the stable routing passes -/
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

theorem mbBits_tag (a : ℕ) : bits (a+1) ≤ bits a + 1 := SmallRows.digits_le a

theorem mbBits_pair (a : ℕ) : bits ((a+1)*a) ≤ 2*(bits a + 1) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul ((Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (mbBits_tag a)))
    ((Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

theorem mbBits_length (h : l≤a^2) : bits (l+1) ≤ 2*(bits a + 1) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  rw [two_mul,pow_add]
  have ha : a+1≤2^(bits a + 1) :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (mbBits_tag a))
  exact le_trans (by nlinarith) (Nat.mul_le_mul ha ha)

theorem mbWidth_bound (a : ℕ) : mbWidth a+1 ≤ 8*(bits a+1) := by
  have h := mbBits_tag a
  unfold mbWidth mbShift
  omega

theorem mbSquare (a : ℕ) : (mbWidth a+1)^2 ≤ 64*(bits a+1)^3 := by
  refine (Nat.pow_le_pow_left (mbWidth_bound a) 2).trans ?_
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) (by decide))

theorem mbStable_bound (hl : 0<l) (h : l≤a^2) (hc : c≤2*(bits a+1)) (hd : d≤bits a+1) :
    stableCost l c d ≤ 600*l*(bits a+1)^3 := by
  by_cases hh : 2≤l
  · have hy := mbBits_length h
    have hx : c+d+bits (l+1)+1 ≤ 6*(bits a+1) := by omega
    have hu := Nat.mul_le_mul (Nat.mul_le_mul_left l hx) (Nat.pow_le_pow_left hy 2)
    exact (stableCost_bound hh c d).trans ((Nat.mul_le_mul_left 25 hu).trans_eq (by ring))
  · have he : l=1 := by omega
    subst l
    have hz : bits 1 = 0 := by decide
    rw [stableCost,sortSteps,hz,mul_zero,mul_zero,add_zero]
    have hu : 1 ≤ (bits a+1)^3 := Nat.one_le_pow _ _ (by omega)
    omega

theorem mbLetter_bound (a : ℕ) :
    mbJoinFee a + mbLetterFee a + mbTagFee a ≤ 10000*(bits a+1)^3 := by
  have hb (op) := (wordOp_fee op (mbWidth a)).trans (Nat.mul_le_mul_left 24 (mbSquare a))
  have ht := hb .times
  have hd := hb .diff
  have hp := hb .plus
  have hu : 1 ≤ (bits a+1)^3 := Nat.one_le_pow _ _ (by omega)
  unfold mbJoinFee mbLetterFee mbTagFee
  dsimp
  omega

end FourierSchur.SmallUniform

end
end

-- Main Readout Layout
section

/-! The physical readout layout has the same active prefix as the clean codec. -/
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

open NandCompiler (ket zeros quantum)
open CountLayout (append embed)
open Control (flat pack_left pack_right)
theorem left_address (n k b : ℕ) (i : Fin (n+k)) :
    ((CountLayout.append n k b) (Sum.inl i)).val = i.val := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin k ≃ _).surjective i
  cases i <;> simp only [CountLayout.append,Control.promote,flat,Equiv.trans_apply,
    Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply] <;> rfl

theorem right_address (n k b : ℕ) (i : Fin b) :
    ((CountLayout.append n k b) (Sum.inr i)).val = n+(k+i.val) := by rfl

theorem ket_prefix (h : n+k ≤ n+(k+b)) (x : Bits (n+k)) :
    embed (CountLayout.append n k b) (ket x) = ReachPad h (ket x) := by
  let e := CountLayout.append n k b
  have he : embed e (ket x) = ket (Control.pack e (zeros b) x) := by
    apply (split e).injective
    apply PiLp.ext
    intro t
    rw [CountLayout.block, GridFlagAux.split_ket]
    rfl
  rw [he,ReachPad_ket]
  congr 1
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl j =>
    rw [pack_left]
    simp only [e,left_address,dif_pos j.isLt]
  | inr j =>
    rw [pack_right]
    simp only [e,right_address,dif_neg (by omega : ¬n+(k+j.val) < n+k)]
    rfl

theorem cast_run {N W : ℕ} {n : ℕ} (e : N=W) (C : Circuit N) (hn : n≤N) (hw : n≤W)
    {x y : Space n} (hc : run C (ReachPad hn x) = ReachPad hn y) :
    run (cast (congrArg Circuit e) C) (ReachPad hw x) = ReachPad hw y := by
  subst W
  exact hc

theorem routed {N : ℕ} (e : N=n+(k+b)) (C : Circuit N) (hn : n+k≤N)
    (p : Equiv.Perm (Bits (n+k)))
    (h : ∀ x, run C (ReachPad hn (ket x)) = ReachPad hn (ket (p x))) :
    ∀ v, run (cast (congrArg Circuit e) C) (embed (CountLayout.append n k b) v) =
      embed (CountLayout.append n k b) (quantum p v) := by
  intro v
  rw [← NandCompiler.expand v,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_smul,NandCompiler.quantum_ket,ket_prefix (by omega : n+k ≤ n+(k+b))]
  exact congrArg (fun z => v x • z) (cast_run e C hn _ (h x))

theorem cast_print {U : ∀ i, Circuit (f i)} (h : Uniform parameters f U)
    (e : ∀ i, f i = g i) :
    Uniform parameters g (fun i => cast (congrArg Circuit (e i)) (U i)) := by
  obtain rfl := funext e
  exact h

theorem cast_quiet (e : n=m) {C : Circuit n} (h : quiet C) :
    quiet (cast (congrArg Circuit e) C) := by subst m; exact h
theorem cast_length (e : n=m) (C : Circuit n) :
    (cast (congrArg Circuit e) C).length = C.length := by subst m; rfl

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Scan
section

/-! # Uniform linear scans for the positive-transform generator -/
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
variable {f g e h a b c : ℕ → ℕ}  {B : ℕ → ℕ → ℕ}

open Polynomial

def positiveScanCost : Polynomial ℕ :=
  let E := 2+C (exprCap positiveHotExpr+10)*(X+7)^2*((X+1)*3+1)
  4+2*PS.model X E

theorem positiveScanCost_eval (L : ℕ) :
    positiveScanCost.eval L = 4+2*PS.model L (positiveCellBound L) := by
  simp [positiveScanCost,PS.model,positiveCellBound,positiveCodes]

theorem positiveScan_bound (hm : 0<m) (L : ℕ) :
    (positiveScan m L hm).count ≤ m*positiveScanCost.eval L := by
  rw [positiveScanCost_eval]
  exact PS.scan_count hm L

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Bound
section

/-! # Quadratic cost in both the number of cells and the working word width -/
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

def stripLookupCost := 2810

theorem stripPlan_bound (hn : 0<n) (hw : 0<w) :
    2+stripPlanFee n w ≤ stripLookupCost*n^2*w^2 := by
  have hu : (w+1)^2 ≤ 4*w^2 :=
    (Nat.pow_le_pow_left (show w+1≤2*w by omega) 2).trans_eq (by ring)
  have hh : eUnit w stripHit ≤ 130*(4*w^2) :=
    (eUnit_bound stripHit w).trans (Nat.mul_le_mul_left _ hu)
  have he : eUnit w stripEarlier ≤ 178*(4*w^2) :=
    (eUnit_bound stripEarlier w).trans (Nat.mul_le_mul_left _ hu)
  have hf : eUnit w stripWrite ≤ 394*(4*w^2) :=
    (eUnit_bound stripWrite w).trans (Nat.mul_le_mul_left _ hu)
  have h₁ := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hh)
  have h₂ := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n he)
  have h₃ := Nat.mul_le_mul_right n (hf.trans (Nat.le_mul_of_pos_right _ hn))
  have h₄ : 2 ≤ 2*n^2*w^2 :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0<n^2)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  exact (Nat.add_le_add h₄ (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃))).trans_eq
    (by unfold stripLookupCost;ring)

theorem stripLookup_bound (hn : 0<n) (d w : ℕ) :
    stripLookupFee n d w ≤ stripLookupCost*n^2*(bits d+bits n+w+1)^2 :=
  stripPlan_bound hn (stripWork_pos _ _ _)

theorem stripLookup_count (hn : 0<n) (hw : 0<w) (d k : ℕ) :
    (stripLookup n d w k hn hw).count = stripLookupFee n d w := rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Decoder Cost Terminal
section

/-! # Linear dependence on alphabet bit length in the terminal decoder -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open SmallCycleControl (bits)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}

theorem pdKernel_price (n d : ℕ) :
    n*(bits n+1)^3 ≤ packetInScale n d := by
  rw [show (bits n+1)^3 = (bits n+1)*(bits n+1)^2 by ring,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem pdTerminal_kernel (hn : 0<n) (d : ℕ) (ha : a+b≤bits n+rawStride n) :
    rtCost n a b ≤ 1302*packetInScale n d := by
  apply (rtCost_le hn (le_refl _) ha).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (pdKernel_price n d)

theorem pdTerminal_registers (hn : 0<n) (d : ℕ) :
    rtFirst n d ≤ 7*packetInScale n d ∧ rtLast n d ≤ 6*packetInScale n d := by
  obtain ⟨hp,_,_,hc,_⟩ := packetInHardware n d
  change compactCellsSize n d + pathSpan n ≤ 5*packetInScale n d at hc
  have hh := (Nat.mul_le_mul_left n (show bits n ≤ bits d+bits n+1 by omega)).trans
    (packetInScale_base n d)
  unfold rtFirst rtLast rtLen
  unfold pathSpan at hc
  omega

theorem rfTerminal_sharp (hn : 0<n) (d : ℕ) :
    rfTerminalWidth n d + (rfTerminal n d).length ≤ 34000*packetInScale n d := by
  obtain ⟨hl,hm⟩ := pdTerminal_registers hn d
  have h₁ := pdTerminal_kernel (a:=bits n) (b:=rawStride n) hn d le_rfl
  have h₂ := pdTerminal_kernel (a:=rawStride n) (b:=bits n) hn d (by omega)
  have hh := (packetInHardware n d).1
  have ht : (rfTerminal n d).length ≤ 12*(rtCost n (bits n) (rawStride n)+
      rtCost n (rawStride n) (bits n)) + rtFirst n d + 2*rtLast n d :=
    codec_fee (rtForward n d) (rtInverse n d)
  refine (Nat.add_le_add_left ht (rfTerminalWidth n d)).trans ?_
  unfold rfTerminalWidth
  omega

theorem rfDecoder_packet (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d) (C : Circuit N) :
    rfDecoderWidth n d N + (rfDecoder hn C).length ≤ N+C.length + 36000*packetInScale n d := by
  obtain ⟨ha,hb⟩ := decodeBack_sharp hn₂ hd₂
  obtain ⟨hc,he⟩ := decodeFront_sharp hn₂ hd₂
  have ht := rfTerminal_sharp (show 0<n by omega) d
  have hp : pathSpan n ≤ decodeBackWidth n d :=
    (Nat.le_add_right ..).trans (decodeBackOut n d)
  rw [rfDecoder_length,rfDecoderWidth]
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Pickup
section

/-! # Clean interfaces before and after a binary-addressed coin -/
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

def psNot : BinaryMap 1 1 where
  count := 1
  rows := fun _ => nand 0 0
  out := fun _ => 1
  pos := by decide
  safe := fun i _ _ => ⟨by change 0<1+i;omega,by change 0<1+i;omega⟩
  ready := fun _ _ => Nat.lt_succ_self 1

theorem psNot_print : BinaryPrinted (fun _ : ℕ => psNot) :=
  ⟨fast_const 1,fun {_} _ => fast_nand (fast_const 0) (fast_const 0),fun {_} _ => fast_const 1⟩

abbrev psFlag (f : Bool) : Bits 1 := fun _ => f

theorem psNot_run (f : Bool) : ComputesBits psNot (psFlag f) (psFlag (!f)) := by
  intro v hv hs i
  have he : v 0 = f := hv 0
  change v 1 = !f
  simpa only [psNot,nand,valueAt,Bool.false_eq_true,ite_false,he,Bool.and_self] using hs 0 (by decide)

def psSame (hn : 0<n) : BinaryMap n n := BinaryMap.wiring hn id (fun _ hi => hi)

theorem psSame_print (hn : ∀ q, 0<n' q) :
    BinaryPrinted (fun q => psSame (hn q)) :=
  BinaryPrinted.wiring hn (fun _ _ hi => hi) (fun {_} hi => hi)

theorem psSame_run (hn : 0<n) (x : Bits n) : ComputesBits (psSame hn) x x :=
  ComputesBits.wiring hn _ (fun _ => rfl)

def psPre (hn : 0<n) (F : BinaryMap n w) := (psSame hn).pair F

def psPost (hn : 0<n) (F : BinaryMap n w) :=
  (BinaryMap.fst hn 1).pair
    ((F.comp (BinaryMap.fst hn 1)).pair (psNot.comp (BinaryMap.snd n Nat.one_pos)))

def psReverse (hn : 0<n) (w : ℕ) :=
  (BinaryMap.fst hn (w+1)).pair
    (psNot.comp ((BinaryMap.snd w Nat.one_pos).comp (BinaryMap.snd n (Nat.succ_pos w))))

variable {F : BinaryMap n w} {x : Bits n} {y : BitVec w}

theorem psPost_run (hn : 0<n) (h : ComputesBits F x (code y)) (f : Bool) :
    ComputesBits (psPost hn F) (join x (psFlag f)) (join x (pcLabel y (!f))) :=
  (ComputesBits.fst hn x (psFlag f)).pair
    ((h.comp (ComputesBits.fst hn x (psFlag f))).pair
      ((psNot_run f).comp (ComputesBits.snd Nat.one_pos x (psFlag f))))

theorem psReverse_run (hn : 0<n) (x : Bits n) (y : BitVec w) (f : Bool) :
    ComputesBits (psReverse hn w) (join x (pcLabel y (!f))) (join x (psFlag f)) := by
  have he := (psNot_run (!f)).comp ((ComputesBits.snd Nat.one_pos (code y) (psFlag (!f))).comp
    (ComputesBits.snd (Nat.succ_pos w) x (pcLabel y (!f))))
  rw [Bool.not_not] at he
  exact (ComputesBits.fst hn _ _).pair he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Price
section

/-! # Per-query workspace accounting, linear in the tableau length -/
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

def rfPriceConstant := ((exprCap rfLook+10) + ((exprCap rfPop+10)+rfUnitCost)) + exprCap rfFlag
def rfScale (n a p : ℕ) := n*(rfPrecision a p+1)^4

theorem rfPrice_bound (hn : 0<n) (w : ℕ) :
    rfTestPrice n w ≤ rfPriceConstant*(n*(w+1)^4) := by
  have hx : (w+1)^2≤(w+1)^4 := Nat.pow_le_pow_right (Nat.succ_pos w) (by decide)
  have ht (p : WordExpr RfArg) : eUnit w p*n ≤ (exprCap p+10)*(n*(w+1)^4) := by
    rw [Nat.mul_comm n,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((eUnit_bound p w).trans (Nat.mul_le_mul_left _ hx))
  have he : rfUnit w*n ≤ rfUnitCost*(n*(w+1)^4) := by
    rw [Nat.mul_comm n,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (rfUnit_bound w)
  have hf := (expr_bound rfFlag w).trans (Nat.mul_le_mul_left _ (hx.trans
    (Nat.le_mul_of_pos_left _ hn)))
  unfold rfPriceConstant
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul ((exprCap rfPop)+10)]
  exact Nat.add_le_add (Nat.add_le_add (ht rfLook) (Nat.add_le_add (ht rfPop) he)) hf

theorem rfScale_bounds (hn : 0<n) (a p : ℕ) :
    1 ≤ rfScale n a p ∧ a ≤ rfScale n a p ∧
      (drawWidth a p)^2 + drawWidth a p ≤ 6*rfScale n a p ∧
      rfLoad n a p ≤ 4*rfScale n a p := by
  let w := rfPrecision a p
  have ha : a≤w := (rfWidth_large a (rfGuard a p) p).2.1
  have hp : p≤w := (rfWidth_large a (rfGuard a p) p).2.2.1
  have hm : w+1 ≤ (w+1)^4 := Nat.le_self_pow (by decide) _
  have hw : (w+1)^4 ≤ rfScale n a p := Nat.le_mul_of_pos_left _ hn
  have hx : rfControl n a p ≤ rfScale n a p :=
    Nat.mul_le_mul_left _ ((Nat.le_succ w).trans hm)
  have hs : drawWidth a p ≤ 2*(w+1) := by unfold drawWidth;omega
  have ht : (drawWidth a p)^2 ≤ 4*rfScale n a p := by
    apply (Nat.pow_le_pow_left hs 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (Nat.succ_pos w) (by decide : 2≤4)).trans hw)
  unfold rfLoad sampleWidth
  omega

theorem rfSignalRoom_cost (hn : 0<n) (a p : ℕ) :
    rfSignalRoom n a p ≤ (rfPriceConstant+40)*rfScale n a p := by
  obtain ⟨h₁,h₂,_,h₄⟩ := rfScale_bounds hn a p
  have he : rfTestPrice n (rfPrecision a p) ≤ rfPriceConstant*rfScale n a p :=
    rfPrice_bound hn _
  unfold rfSignalRoom rfSampleRoom
  rw [Nat.add_mul]
  omega
end FourierSchur.SmallUniform

end
end

-- Main Bundle Bound
section

/-! # Joint wire and gate bounds for the complete routing stage -/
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

theorem mbPass_bound (hl : 0<l) (h : l≤a^2) :
    mbForwardFee l a + mbBackwardFee l a ≤ 11800*l*(bits a+1)^3 := by
  have hx : bits (a+1) ≤ 2*(bits a+1) := (mbBits_tag a).trans (by omega)
  have h₁ := mbStable_bound hl h hx (Nat.zero_le _)
  have h₂ := mbStable_bound hl h (mbBits_length h) (Nat.le_succ _)
  have h₃ := mbStable_bound hl h hx (Nat.le_succ _)
  have h₄ := Nat.mul_le_mul_right l (mbLetter_bound a)
  rw [Nat.add_mul, Nat.add_mul] at h₄
  have ht : 10000*(bits a+1)^3*l + 3*(600*l*(bits a+1)^3) = 11800*l*(bits a+1)^3 := by ring
  unfold mbForwardFee mbBackwardFee mbScatterCost mbPass mbRecoverCost
  omega

theorem mbSizes (l a : ℕ) :
    mbInput l a + mbOutput l a ≤ 4*l*(bits a+1)^3 := by
  have hx : bits a + bits (a+1) + bits ((a+1)*a) ≤ 4*(bits a+1) := by
    have ht := mbBits_tag a
    have hp := mbBits_pair a
    omega
  have hy : bits a+1 ≤ (bits a+1)^3 := le_self_pow₀ (by omega) (by decide)
  unfold mbInput mbOutput digitLength
  rw [← Nat.mul_add,← Nat.mul_add]
  exact (Nat.mul_le_mul_left _ (hx.trans (Nat.mul_le_mul_left _ hy))).trans_eq (by ring)

theorem mbRoute_tight (hl : 0<l) (ha : 2≤a) (h : l≤a^2) :
    mbRouteWidth l a + (mbRoute hl ha).length ≤ 160000*l*(bits a+1)^3 := by
  have hp := mbPass_bound hl h
  have hs := mbSizes l a
  have hc : (mbRoute hl ha).length ≤
      12*(mbForwardFee l a + mbBackwardFee l a) + mbInput l a + 2*mbOutput l a :=
    codec_fee (mbForward hl ha) (mbBackward hl ha)
  rw [Nat.mul_assoc] at hp hs ⊢
  have ht : 0<l*(bits a+1)^3 := by positivity
  have hh : mbRouteWidth l a = mbInput l a + mbOutput l a + mbForwardFee l a + mbBackwardFee l a + 3 := rfl
  omega

theorem mbRoute_bound (hl : 0<l) (ha : 2≤a) (h : l≤a^2) :
    mbRouteWidth l a + (mbRoute hl ha).length ≤ 22000000*l*(bits a+1)^3 :=
  (mbRoute_tight hl ha h).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem mbWith_bound (b : ℕ) (hl : 0<l) (ha : 2≤a) (h : l≤a^2) :
    b + mbRouteWidth l a + (mbWith b hl ha).length ≤ b + 160000*l*(bits a+1)^3 := by
  rw [mbWith_length,Nat.add_assoc]
  exact Nat.add_le_add_left (mbRoute_tight hl ha h) _

end FourierSchur.SmallUniform

end
end

-- Main Readout Execute
section

/-! Uniform, reversible implementation of the single-coordinate count phase. -/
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

open CountGate (perm)
open NandCompiler (ket quantum)
def aux (q : ℕ) := CountGate.size q + budget q + budget q + 3
abbrev total (q : ℕ) := q+q+(q+q+aux q)
def raw (h : 0<q) (j : Fin b) := codec (pass h j false) (pass h j true)
theorem align (h : 0<q) (j : Fin b) :
    bridgeRoom (pass h j false) (pass h j true) = total q := by
  change CountGate.size q + CountGate.size q + budget q + budget q + 3 = _
  unfold total aux CountGate.size
  omega

def execute (q : ℕ) (j : Fin b) : Circuit (total q) :=
  if h : 0<q then cast (congrArg Circuit (align h j)) (raw h j) else []

theorem raw_run (h : 0<q) (j : Fin b)
    (hw : CountGate.size q ≤ bridgeRoom (pass h j false) (pass h j true))
    (x : Bits (CountGate.size q)) :
    run (raw h j) (ReachPad hw (ket x)) = ReachPad hw (ket (perm (rounded q j) q x)) := by
  have hr := reverse h j (perm (rounded q j) q x)
  rw [Equiv.symm_apply_apply] at hr
  exact codec_run (forward h j x) hr

theorem execute_run (q : ℕ) (hq : 1 ≤ q) (j : Fin b) :
    let U := quantum (perm (rounded q j) q)
    let e := CountLayout.append (q+q) (q+q) (aux q)
    ∀ v, run (execute q j) (CountLayout.embed e v) = CountLayout.embed e (U v) := by
  intro U e
  rw [execute,dif_pos (show 0<q from hq)]
  have hw := (Nat.le_add_right ..).trans (bridgeSpan (pass hq j false) (pass hq j true))
  exact routed (n:=q+q) (k:=q+q) (b:=aux q) (align hq j) (raw hq j) hw (perm (rounded q j) q) (raw_run hq j hw)

theorem execute_quiet (q : ℕ) (j : Fin b) : quiet (execute q j) := by
  rw [execute]
  split
  · rename_i hq
    apply cast_quiet (align hq j)
    unfold raw codec mapEmit
    apply quiet_bridge <;> apply quiet_window
  · simp [quiet]

theorem aux_fast (hf : Small f) : Fast (fun i => aux (f i)) :=
  nplus (nplus (nplus (q_fast hf.binary) (budget_fast hf)) (budget_fast hf)) (fast_const 3)

theorem execute_print (hq : Small f) (hb : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq' : ∀ i, 1≤f i) :
    Uniform parameters (fun i => total (f i)) (fun i => execute (f i) (j i)) := by
  have hw := q_fast hq.binary
  have he : (fun i => execute (f i) (j i)) =
      fun i => cast (congrArg Circuit (align (hq' i) (j i))) (raw (hq' i) (j i)) := by
    funext i
    rw [execute,dif_pos (show 0<f i from hq' i)]
  rw [he]
  exact cast_print (codec_print hw hw (pass_print hq hb hj hq' false) (pass_print hq hb hj hq' true))
    (fun i => align (hq' i) (j i))

theorem execute_reverse_print (hq : Small f) (hb : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq' : ∀ i, 1≤f i) :
    Uniform parameters (fun i => total (f i)) (fun i => dagger (execute (f i) (j i))) :=
  TMAdjoint.uniform_dagger (execute_print hq hb hj hq')

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Oracle Loaded
section

/-! # Decoding and stability of the individually addressed slot scan -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
namespace PositiveLoaded
open PositiveFixed (pack weights home_eq upper_eq lower_eq)

open COneLaw CBuildBase CBuildLists CBuildBand
open CBuildBlank
open CBuild (band_ext change_bounds)
open Finset Interpolation
variable {m n L : ℕ} (s : Lists m n)

def slice (L : ℕ) (b : Fin s.count) (j : Fin (s.len b)) : Context L :=
  positiveContexts (CBuildLists.encoded s L) (s.ix ⟨b,j⟩)

def systems (hN : 32*n ≤ 2^L) : Bands s (Lane L) :=
  fun b => band (sites s hN b) (weights (slice s L b))

theorem decoded (hN : 32*n ≤ 2^L) :
    CTwoBase.band (pack (positiveContexts (CBuildLists.encoded s L))) = fuse s (systems s hN) := by
  apply band_ext
  · intro i q
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [pack,CTwoPack.diag,fuse_diag]
    rcases q with _|(_|_) <;>
      first | exact home_eq (y := slice s L b) (positiveScan_valid s hN b) j none
            | exact home_eq (y := slice s L b) (positiveScan_valid s hN b) j (some false)
            | exact home_eq (y := slice s L b) (positiveScan_valid s hN b) j (some true)
  · intro i
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [pack,CTwoPack.lo,fuse_lo]
    exact lower_eq (y := slice s L b) (positiveScan_valid s hN b) j
  · intro i
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [pack,CTwoPack.hi,fuse_hi]
    exact upper_eq (y := slice s L b) (positiveScan_valid s hN b) j

theorem list_valid (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CBuildModel.Valid (sites s hN b) (weights (slice s L b)) :=
  PositiveFixed.valid _ _ (positiveScan_valid s hN b)

theorem list_bounds (hN : 32*n ≤ 2^L) (b : Fin s.count) (p : Bits (s.len b))
    (U J : Finset (Fin (s.len b))) (hJ : CFourRoute.Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (systems s hN b) p U J) (CTwoSystem.scale L) :=
  change_bounds (CBuildBand.bounds _ _ J p U (list_valid s hN b) hJ)

theorem list_stable (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CTwoSystem.Stable (systems s hN b) L :=
  by
    constructor
    intro p U J h
    have hh := list_bounds s hN b p U J h
    exact ⟨hh.1,pointwise hh.2.1,pointwise hh.2.2⟩

theorem list_accurate (hN : 32*n ≤ 2^L) (b : Fin s.count)
    (p : Bits (s.len b)) (i : Fin (s.len b)) :
    |CTwoSystem.output (systems s hN b) p i (u false) v -
      estimate (s.nodes b) ((2^L:ℕ):ℝ) p (Ioi i) i| ≤ 1/((2^L:ℕ):ℝ)^20 := by
  push_cast
  have hi := CBuildOutput.accuracy _ _ (list_valid s hN b) p i
  have he := Subsingleton.elim (fun a b : Lane L => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (Lane L))
  rw [he] at hi
  exact hi

theorem correct (hN : 32*n ≤ 2^L) :
    let A := CTwoBase.band (pack (positiveContexts (CBuildLists.encoded s L)))
    CTwoSystem.Stable A L ∧ ∀ p i,
      |CTwoSystem.output A p i (u false) v - COneLaw.cond s (2^L) p i| ≤ 1/(2^L:ℝ)^20 := by
  have h := precision_preserved s (systems s hN) (list_stable s hN) hN
    (u false) v (list_accurate s hN)
  push_cast at h
  rw [decoded s hN]
  exact h

theorem interval (hN : 32*n ≤ 2^L) (p : Bits m) (U J : Finset (Fin m))
    (hJ : CFourRoute.Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (CTwoBase.band (pack (positiveContexts (CBuildLists.encoded s L)))) p U J)
      (CTwoSystem.scale L) := by
  rw [decoded s hN]
  exact full_bounds s _ (by unfold CTwoSystem.scale; positivity) (list_bounds s hN) p U J hJ

end PositiveLoaded

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Types
section

/-! # Common input and addressed data layout for the two refinement sorts -/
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

def psOrderSites (c : Bool) (J : Tableau n d) : Sites n d :=
  if c then RefineCode.consecutive J else RefineCode.sites J

def psRow (c : Bool) (J : Tableau n d) (i : Fin n) : Fin n :=
  if c then ⟨0,Nat.zero_lt_of_lt i.isLt⟩ else (RefineCode.data J i).1.1

theorem psOrderSites_pos (c : Bool) (J : Tableau n d) (i : Fin n) :
    (psOrderSites c J).pos i = (↑((psOrderSites c J).col i).val : ℤ)-(psRow c J i).val := by
  cases c
  · rfl
  · simp [psOrderSites,psRow,RefineCode.consecutive]

abbrev psSpan (n d h : ℕ) := compactCellsSize n d + n*h
def psSource (J : Tableau n d) (K : Keys n h) := join (decodeData J) (psKeys K)
abbrev psBlockWidth (d h : ℕ) := h+bits d
abbrev psKeyWidth (n d h : ℕ) := bits n+psBlockWidth d h
abbrev psPayloadWidth (n : ℕ) := 1+bits n
abbrev psOrderWidth (n d h : ℕ) := packedSize (psKeyWidth n d h) (psPayloadWidth n) n

def psOrderEntry (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) (i : Fin n) :
    Bits (psOrderWidth n d h) :=
  let P := psOrderSites c J
  let j := RefineCode.order P K i
  join (join (positiveBool (Z j)) (code (psRow c J j)))
    (join (code (BitVec.ofNat (bits (n+1)) j.val))
      (join (code (P.col j)) (join (code (BitVec.ofFin (K j))) (code (P.letter j)))))

def psOrderBits (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :=
  pack (psOrderEntry c J K Z)

end FourierSchur.SmallUniform

end
end
