import FourierSchur.Interactions.CollectiveSimulation
import FourierSchur.ExteriorPowers.ExteriorDualWoven
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.AlphabetCircuits.Port
import FourierSchur.PulseCircuits.VacuaPrint
import FourierSchur.SparsePulses.Resources
import FourierSchur.ExteriorPowers.ExteriorDualRow
import FourierSchur.PulseGeneration.Trace
import FourierSchur.AlphabetCircuits.ActiveKeysJoint

-- Exterior Join Joint
section

/-! Joint words as actual states, from the compact layout to the standard 7.1 call. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}

def compact (q : W p) (v : HaarPair.Joint k l j) : Space (short p k l j) :=
  ∑ i : Word k j × Word l j, v i • ket (raw q i.1 i.2)

def key (K : ℕ) (hb : 0<b) (q : W p) (i : Word k b × Word l b) :=
  nativeCode (ctrl K k l q) (double K hb i.1 i.2)

theorem key_inj (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (q : W p) :
    Function.Injective (key (k:=k) (l:=l) K hb q) := by
  rintro ⟨u,w⟩ ⟨y,z⟩ e
  change nativeCode (ctrl K k l q) (double K hb u w) =
    nativeCode (ctrl K k l q) (double K hb y z) at e
  rw [← dictionary_read,← dictionary_read] at e
  have he : code (ctrl K k l q,double K hb u w) = code (ctrl K k l q,double K hb y z) :=
    (dictionary p K b).surjective.injective_comp_right e
  have hh := (Prod.mk.inj (BitCircuit.Encoding.inj he)).2
  apply Prod.ext
  · funext i
    have h := congrFun hh ((Fin.castLE hk i).castAdd K)
    simp only [double,Fin.append_left,ExteriorMask.extend,Fin.val_castLE,i.isLt,dif_pos] at h
    exact h
  funext i
  have h := congrFun hh (Fin.natAdd K (Fin.castLE hl i))
  simp only [double,Fin.append_right,ExteriorMask.extend,Fin.val_castLE,i.isLt,dif_pos] at h
  exact h

def tablet (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (q : W p) :
    HaarPair.Joint k l b →ₗᵢ[ℂ] Space (nativeWidth p K b) where
  toFun v := ∑ i, v i • ket (key K hb q i)
  map_add' v w := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum]
  norm_map' v := ShuffleLift.norm_basis _ (key_inj hk hl hb q) (fun i => v i)

def prepared (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (q : W p) :
    HaarPair.Joint k l b →ₗᵢ[ℂ] Space (wide p K b) :=
  (attach (code q) (mask K k)).comp (tablet hk hl hb q)

theorem prepared_read (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (q : W p)
    (v : HaarPair.Joint k l b) :
    prepared hk hl hb q v = ∑ i, v i • ket (active K hb q i.1 i.2) := by
  change tagged (join (code q) (mask K k)) (∑ i, v i • ket (key K hb q i)) = _
  unfold tagged
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun z => v i • z) ?_
  exact tagged_ket _ _

theorem prepared_pad (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (h : j ≤ b) (q : W p)
    (v : HaarPair.Joint k l j) :
    prepared hk hl hb q (padJoint k l (Fin.castLEEmb h) v) =
      ∑ i, v i • ket (toCall K hb h q i.1 i.2) := by
  rw [prepared_read]
  symm
  let e := Fin.castLEEmb h
  refine Fintype.sum_of_injective _ (pairWords k l e).injective _ _ ?_ ?_
  · intro i hi
    rw [padJoint_out e v i hi,zero_smul]
  rintro ⟨x,y⟩
  change v (x,y) • _ = padJoint k l e v (OriginalAlphabet.word k e x,OriginalAlphabet.word l e y) • _
  rw [padJoint_read]
  rfl

theorem transfer_joint (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (h : j ≤ b)
    (q : W p) (v : HaarPair.Joint k l j) :
    run (transfer p hk hl h) (ReachPad (by unfold transferWidth;omega) (compact q v)) =
      ReachPad (by unfold transferWidth;omega)
        (prepared hk hl hb q (padJoint k l (Fin.castLEEmb h) v)) := by
  rw [prepared_pad]
  simp only [compact,map_sum,map_smul,transfer_run hk hl hb h]

theorem compact_long (f : ExteriorDual.Vector k r) (q : W p) :
    compact q (woven k r f) =
      ∑ w : ExteriorDual.Letters k r,
        tagged (join (code q) (code (digitInput w))) (longSlice f w) := by
  rw [compact,Fintype.sum_prod_type]
  simp only [longSlice,tagged,map_sum,map_smul]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ =>
    congrArg (fun z => woven k r f (w,i) • z) ?_
  exact (tagged_ket _ _).symm

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Double
section

/-! Duplicate the retained left mask. Its factor of two exactly cancels
the normalization of the two-letter primitive. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}

def double (c : Controls p 1) : Controls p 4 :=
  (c.1,c.2.1,(fun i => if i.val < 2 then c.2.2.1 0 else false),
    (fun i => if i.val = 0 then c.2.2.2 0 else false))

theorem double_inj : Function.Injective (double (p:=p)) := by
  intro c d h
  have hx : c.2.2.1 0 = d.2.2.1 0 := congrArg (fun x => x.2.2.1 0) h
  have hy : c.2.2.2 0 = d.2.2.2 0 := congrArg (fun x => x.2.2.2 0) h
  exact Prod.ext (congrArg (fun x : Controls p 4 => x.1) h) (Prod.ext (congrArg (fun x : Controls p 4 => x.2.1) h)
    (Prod.ext (funext (fun i => by rw [Subsingleton.elim i 0,hx]))
      (funext (fun i => by rw [Subsingleton.elim i 0,hy]))))

theorem left_card (c : Controls p 1) :
    (left (double c)).card = 2*(left c).card := by
  rw [left,left,Finset.card_image_of_injective _ (Fin.castAdd_injective _ _),
    Finset.card_image_of_injective _ (Fin.castAdd_injective _ _)]
  simp [Finset.card_filter,double,Fin.sum_univ_succ,-Finset.sum_boole]
  split <;> decide

theorem right_card (c : Controls p 1) :
    (right (double c)).card = (right c).card := by
  rw [right,right,Finset.card_image_of_injective _ (Fin.natAdd_injective _ _),
    Finset.card_image_of_injective _ (Fin.natAdd_injective _ _)]
  simp [Finset.card_filter,double,Fin.sum_univ_succ,-Finset.sum_boole]

theorem fits_small {b : ℕ} {s : Finset (Fin n)} (h : s.card ≤ b)
    (v : EuclideanSpace ℂ (Word n j)) : fits b s v := by
  intro z
  apply (SiteWidth.width_iff _ _).mpr
  intro U y i hi
  have ht : SiteWidth.count y i ≤ s.card :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  exact (hi.not_ge (ht.trans h)).elim

theorem double_fits (c : Controls p 1) (v : Words 4 2) :
    fits 2 (left (double c)) v ∧ fits 2 (right (double c)) v := by
  obtain ⟨_,h₁,h₂⟩ := QueryPhysical.masks c
  exact ⟨fits_small (by rw [left_card]; omega) v,fits_small (by rw [right_card]; omega) v⟩

theorem factor_double (c : Controls p 1) (t : ℝ) :
    factor 2 (left (double c)).card (right (double c)).card t =
      factor 1 (left c).card (right c).card t := by
  rw [left_card,right_card]
  unfold factor
  congr 1
  push_cast
  ring

end FourierSchur.MainSwap.One

end
end

-- Exterior Mask Supply Paid
section

/-! Real implementation of the H⁺ calls. Retain the complete invoice and the expanded lengths on the same physical circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified
open Model (Circuit dagger)
open EffectiveLibraryBits (Fast)
open OriginalAlphabet.GridPrinter (fmul)
open ExteriorJoin (SwapAction)
variable {c T s e : ℕ}

open PulseSlot.Variable.Physical.Digit (recorded)

theorem relax {F : Circuit n} {δ ε : ℝ} (h : SwapAction F p K b δ) (he : δ ≤ ε) :
    SwapAction F p K b ε := by
  obtain ⟨w,h⟩ := h
  exact ⟨w,fun v t hv hc ht => (h v t hv hc ht).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

def Paid (G R : Polynomial ℕ) (s b T : ℕ) (U : Σ n, Circuit n) : Prop :=
  let d := scale 4*(s*T)
  let z := request d (b^2) b b
  recorded (pool 1 10 growthRate (b^2) b d) U.2 (bitsAt 1 10 d) (b^2) b b
      (G.eval d) (precisionAt 1 10 d) (callsAt 1 10 growthRate z) ∧
    U.1 + U.2.length + (dagger U.2).length ≤ b^2 * (b^3 * (G+2*(G+G*R)).eval d)

theorem supply_paid :
    ∃ (c s e : ℕ) (V : Family) (G R : Polynomial ℕ), 32 ≤ c ∧ 1 ≤ s ∧
      (∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) ∧
      ∀ b T : ℕ, 0 < b → 0 < T → (b:ℝ) ≤ Real.exp (2*T) →
        (V b T).1 ≤ b^2*(s*T)^e ∧
        SwapAction (V b T).2 (c*T) (b^2) b (Real.exp (-(T:ℝ))) ∧
        Paid G R s b T (V b T) := by
  obtain ⟨U,G,R,L₀,e,hU,_,h⟩ := proposition_7_1.{0} 1 4 10 zero_lt_one
    (a:=growthRate) le_rfl growth_one
  let s := max 32 (max L₀ (floorLevel 1 10 growthRate))
  have hs : 32 ≤ s := le_max_left _ _
  have h₀ : L₀ ≤ s := (le_max_left ..).trans (le_max_right ..)
  have hf : floorLevel 1 10 growthRate ≤ s := (le_max_right ..).trans (le_max_right ..)
  have h₁ : 1 ≤ s := le_trans (by decide) hs
  refine ⟨_,s,e,device U s,G,R,clock_slope hs,h₁,device_print hU.generated s,?_⟩
  intro b T hb ht he
  have hl : L₀ ≤ s*T := h₀.trans (Nat.le_mul_of_pos_right s ht)
  obtain ⟨h₂,h₃⟩ := exponent_mono he h₁
  obtain ⟨hbits,hg,hrec,hr⟩ := h (s*T) (b^2) b b hl (by positivity) hb le_rfl h₂ h₃
  refine ⟨hrec.2.1.trans (Nat.mul_le_mul_left _ hg),?_,
    hrec,device_expanded hU hs hf hb ht he⟩
  rw [Nat.mul_assoc,← hbits]
  apply relax (real_swap hr)
  rw [neg_one_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr (Nat.le_mul_of_pos_left T h₁)))

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Address TM
section

/-! Binary wire arithmetic on all expanded rows. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open EffectiveLibraryBinary (nat_sub nat_eq)
variable {W O Z M : ℕ → ℕ}

def addr (o R w z : ℕ) :=
  if z%(w+1) = 0 then o + z/(w+1)
  else R + ((z%(w+1)-1) + w*(z/(w+1)))

theorem live_addr (h : o+m ≤ R) (i : Fin (m*(w+1))) :
    (live h w i).val = addr o R w i.val := by
  let a := i.divNat
  let b := i.modNat
  have he : (live h w i).val = (rowWire h a b).val := rfl
  rw [he,addr]
  change (rowWire h a b).val = if b.val = 0 then o+a.val else R+((b.val-1) + w*a.val)
  generalize b = j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    rw [row_next,Fin.val_succ,if_neg (Nat.succ_ne_zero j.val)]
    simp only [Fin.val_natAdd]
    change R+(j.val+w*a.val) = _
    simp

theorem addr_fast (ho : Fast O) (hz : Fast Z) (hw : Fast W) :
    Fast (fun u : ℕ × ℕ => addr (O u.1) (Z u.1) (W u.1) u.2) := by
  have hi := fast_id (α:=ℕ×ℕ)
  have a := fadd (hw.comp hi.fst) (fast_const 1)
  have l := TMDiv.nat_div.comp (hi.snd.pair a)
  have j := TMDiv.nat_mod.comp (hi.snd.pair a)
  exact A2TM.choose (p:=fun u : ℕ×ℕ => u.2%(W u.1+1)=0)
    (nat_eq.comp (j.pair (fast_const 0))) (fadd (ho.comp hi.fst) l)
    (fadd (hz.comp hi.fst) (fadd (nat_sub.comp (j.pair (fast_const 1))) (fmul (hw.comp hi.fst) l)))

def sweep (h : o+m ≤ R) (V : Circuit (w+1)) : Circuit (R+m*w) :=
  place (localLayout (live h w)) (bank (fun _ : Fin m => V))

theorem sweep_uniform (ho : Fast O) (hz : Fast Z) (hw : Fast W) (hm : Fast M)
    (hp : ∀ z, 0 < M z) (h : ∀ z, O z + M z ≤ Z z)
    {V : ∀ z, Circuit (W z+1)}
    (hv : Uniform parameters _ V) (hl : ∀ z, 0 < (V z).length) :
    Uniform parameters (fun z => Z z + M z * W z) (fun z => sweep (h z) (V z)) := by
  have hb := PulseAddress.Bank.uniform (D:=fun z _ => V z) hp hm
    (fadd hw (fast_const 1)) (SmallUniform.uniform_reindex hv TMPair.unpair.fst)
    (fun z _ => hl z)
  exact Rewire.uniform (M:=fun z => Z z + M z*W z) hb
    (fun z => localLayout (live (h z) (W z))) id (SmallUniform.binary_k _) _
    (fadd hz (fmul hm hw)) (fun _ => rfl) (fun z => addr (O z) (Z z) (W z))
    (addr_fast ho hz hw) (fun z i => by rw [layout_active,live_addr]; rfl)

theorem sweep_length (h : o+m ≤ R) (V : Circuit (w+1)) :
    (sweep h V).length = m*V.length := by
  rw [sweep,place_length]
  have e := length_bank (fun _ : Fin m => V) (l:=V.length) (u:=V.length)
    (fun _ => ⟨le_rfl,le_rfl⟩)
  exact Nat.le_antisymm e.2 e.1

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Directory
section

/-! The reversible sorted directory in the one-mode special case.
The nonzero payload is a single occupied set-0 mode. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open Directory (prefixSize size imageBits exposed)
open GroupFlat (glue words)
open SmallUniform (flatWidth scratchSize)

abbrev headEnd (m K p : ℕ) := prefixSize K p + size m p 1 + 1
def offset (m K p : ℕ) := headEnd m K p + m*(p+1)
abbrev directoryBits (m K p : ℕ) := Directory.room m K p 1

theorem fits_payload (m K p : ℕ) : offset m K p + m ≤ directoryBits m K p := by
  unfold directoryBits offset headEnd Directory.room GroupFlat.width flatWidth scratchSize Directory.size
  simp only [mul_one]
  omega

def endBits (a : Frame p 1 m K) :=
  GroupFlat.state (prefixSize K p) (size m p 1) (Directory.work m K p 1)
    (words (PulseSparse.codeQ a.q)) (fun _ => false) (exposed a)

def payload (a : Frame p 1 m K) (i : Fin m) : Bool :=
  ((opened a).2.1 i).2.val.testBit 0

theorem end_payload (a : Frame p 1 m K) (i : Fin m) (j : Fin (directoryBits m K p))
    (hj : j.val = offset m K p + i.val) : endBits a j = payload a i := by
  have hs : m*(p+1)+i.val < size m p 1 := by unfold Directory.size; simp
  rw [endBits,GroupFlat.state,GroupFlat.cell,hj,offset,headEnd,if_neg (by omega),
    GroupFlat.get,Nat.add_assoc,Nat.add_sub_cancel_left,if_pos hs,
    exposed,imageBits,glue,if_neg (by omega),Nat.add_sub_cancel_left,glue,
    if_pos (by simp)]
  have he := GroupFlat.value (fun u => ((opened a).2.1 u).2) i (by decide : 0 < 1)
  simpa only [one_mul,add_zero,payload] using he

def aligned (a b : Frame p 1 m K) : Prop :=
  a.q = b.q ∧ blocked a = blocked b ∧
  (fun j => ((opened a).2.1 j).1) = (fun j => ((opened b).2.1 j).1)

theorem end_stable {a b : Frame p 1 m K} (hab : aligned a b) (j : Fin (directoryBits m K p))
    (hj : ∀ i : Fin m, j.val ≠ offset m K p + i.val) : endBits a j = endBits b j := by
  obtain ⟨hq,hb,hk⟩ := hab
  simp only [endBits,GroupFlat.state,GroupFlat.cell,hq]
  split
  · rfl
  simp only [GroupFlat.get,exposed,imageBits,glue,hb,hk]
  split
  · split
    · rfl
    split
    · exfalso
      unfold offset headEnd at hj
      apply hj ⟨j.val - (prefixSize K p + size m p 1 + 1) - m*(p+1),by omega⟩
      simp only
      omega
    · rfl
  · rfl

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Gate
section

/-! A retained call in the presence of an unmodified time and occupancy prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}

def called (p K : ℕ) (U : Circuit N) : Circuit (headBits p K + N) := carry (headBits p K) U

def tailMap (hN : nativeWidth p K b ≤ N) (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b)
    (q : W p) : HaarPair.Joint k l b →ₗᵢ[ℂ] Space N :=
  (ReachPad hN).comp (tablet hk hl hb q)

def board (hN : nativeWidth p K b ≤ N) (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b)
    (q : W p) : HaarPair.Joint k l b →ₗᵢ[ℂ] Space (headBits p K + N) :=
  (attach (code q) (mask K k)).comp (tailMap hN hk hl hb q)

theorem prepared_board (hN : nativeWidth p K b ≤ N) (hk : k ≤ K) (hl : l ≤ K)
    (hb : 0<b) (q : W p) (x : HaarPair.Joint k l b) :
    ReachPad (Nat.add_le_add_left hN (headBits p K)) (prepared hk hl hb q x) =
      board hN hk hl hb q x :=
  OriginalAlphabet.ClockLift.Stripe.pad hN (join (code q) (mask K k)) (tablet hk hl hb q x)

theorem tail_error (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (ht : |t| ≤ 1) (x : HaarPair.Space k l b b) :
    ‖run U (tailMap hN hk hl hb (quant p t) x.val) -
        tailMap hN hk hl hb (quant p t) (evolution k l b b false t x).val‖ ≤ ε * ‖x‖ := by
  obtain ⟨v,hv,hc,hn,hi,ho⟩ := ExteriorMask.real_slot hk hl hb ht (quant p t) rfl x
  have err := hU.choose_spec v t hv (fun c h => by rw [hc c h]; exact ⟨rfl,rfl⟩) ht
  rw [PulseCompact.defect,hn,hi,ho] at err
  exact err

theorem called_error (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (ht : |t| ≤ 1) (x : HaarPair.Space k l b b) :
    ‖run (called p K U) (board hN hk hl hb (quant p t) x.val) -
        board hN hk hl hb (quant p t) (evolution k l b b false t x).val‖ ≤ ε * ‖x‖ := by
  let T := tailMap hN hk hl hb (quant p t)
  let A : Space N →ₗᵢ[ℂ] Space (headBits p K + N) :=
    attach (code (quant p t)) (mask K k)
  change ‖run (called p K U) (A (T x.val)) - A (T (evolution k l b b false t x).val)‖ ≤ _
  have H (v : Space N) : run (called p K U) (A v) = A (run U v) :=
    ShuffleLift.slot_run _ _ _ _
  rw [H,← map_sub,LinearIsometry.norm_map]
  exact tail_error hU hN hk hl hb ht x

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Read
section

/-! Direct readout of the physical control and letter bit layout. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields mask_read field_read)
open BitCircuit (code)
open Reach (leading)
open NandCompiler (join_left join_right)
open OriginalAlphabet.Hot (rows)

def fetch (x : Bits n) (i : ℕ) : Bool := if h : i < n then x ⟨i,h⟩ else false

theorem fetch_fin (x : Bits n) (i : Fin n) : fetch x i.val = x i := dif_pos i.isLt

theorem fetch_join (x : Bits n) (y : Bits m) (i : ℕ) :
    fetch (join x y) i = if i < n then fetch x i else fetch y (i-n) := by
  by_cases h : i < n
  · rw [if_pos h,fetch,fetch,dif_pos h,dif_pos (by omega : i < n+m)]
    exact join_left x y ⟨i,h⟩
  rw [if_neg h,fetch,fetch]
  by_cases h' : i < n+m
  · rw [dif_pos h',dif_pos (by omega : i-n < m)]
    have he : (⟨i,h'⟩ : Fin (n+m)) = NandCompiler.right n m ⟨i-n,by omega⟩ :=
      Fin.ext (by change i = n + (i-n); omega)
    rw [he,join_right]
  rw [dif_neg h',dif_neg (by omega : ¬ i-n < m)]

theorem mask_fin (z : Controls p K) (i : Fin (K+K)) :
    fetch (masksAt z) i.val = join z.2.2.1 z.2.2.2 i := by
  have h := congrFun (mask_read z i) (0:Fin 1)
  rw [GridTensorCore.read_at] at h
  have h' : i.val < (K+K)*1 := by omega
  rw [fetch,dif_pos h']
  refine Eq.trans (congrArg (masksAt z) ?_) h
  apply Fin.ext
  change i.val = 0 + 1 * i.val
  omega

theorem mask_fetch (z : Controls p K) (i : ℕ) :
    fetch (masksAt z) i = if i < K then fetch z.2.2.1 i else fetch z.2.2.2 (i-K) := by
  rw [← fetch_join]
  by_cases h : i < K+K
  · rw [mask_fin z ⟨i,h⟩,fetch,dif_pos h]
  rw [fetch,fetch,dif_neg h,dif_neg (by omega : ¬ i < (K+K)*1)]

theorem fetch_blank (K : ℕ) (a : Fin j) (ha : a.val = 0) (i : ℕ) :
    fetch (fields (K:=K) (monoWord (K+K) a)) i = false := by
  unfold fetch
  split
  · rename_i hi
    obtain ⟨⟨r,s⟩,h⟩ := (rows (K+K) (Nat.clog 2 j)).surjective ⟨i,hi⟩
    rw [← h,← GridTensorCore.read_at (rows (K+K) (Nat.clog 2 j)) (fields (K:=K) (monoWord (K+K) a)) r s,field_read]
    rw [PulseSlot.Variable.Physical.Query.Wire.digit]
    change Nat.testBit a.val s.val = false
    simp [ha]
  rfl

end FourierSchur.MainSwap.One

end
end

-- Main Swap Scatter
section

/-! Three CNOTs move a right mask to a blank target and duplicate the left mask. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}

def scatter {a b d : Fin N} (hab : a ≠ b) (hbd : b ≠ d) : Circuit N :=
  [controlNot b d hbd] ++ [controlNot d b hbd.symm] ++ [controlNot a b hab]

theorem scatter_run {a b d : Fin N} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (x : Bits N) (hd : x d = false) :
    run (scatter hab hbd) (ket x) =
      ket (Function.update (Function.update x d (x b)) b (x a)) := by
  rw [scatter,run_append,run_append,controlledNot_run,controlledNot_run,controlledNot_run]
  simp [hd,hbd,had,hab]

theorem scatter_uniform {W : ℕ → ℕ} {a b d : ∀ z, Fin (W z)}
    (hW : Fast W) (ha : Fast (fun z => (a z).val)) (hb : Fast (fun z => (b z).val))
    (hd : Fast (fun z => (d z).val)) (hab : ∀ z, a z ≠ b z) (hbd : ∀ z, b z ≠ d z) :
    Generation.Uniform parameters W (fun z => scatter (hab z) (hbd z)) := by
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (DigitalPulse.Edge.Binary.cnot_uniform hW hb hd hbd)
    (DigitalPulse.Edge.Binary.cnot_uniform hW hd hb (fun z => (hbd z).symm)))
    (DigitalPulse.Edge.Binary.cnot_uniform hW ha hb hab)

end FourierSchur.MainSwap.One

end
end

-- Main Swap Sections
section

/-! Embed coherent superpositions of all the retained-length controls;
the scalar pulse commutes with the embedding. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}

def val (v : Sections p 1 1) (c : Controls p 1) := v c (monoWord 2 0)

theorem recover (v : Sections p 1 1) (c : Controls p 1) :
    v c = val v c • mono 2 (0 : Fin 1) := by
  apply PiLp.ext
  intro x
  have h := Subsingleton.elim x (monoWord 2 (0:Fin 1))
  rw [PiLp.smul_apply,mono_apply,if_pos h,h,smul_eq_mul,mul_one]
  rfl

def lift (v : Sections p 1 1) : Sections p 4 2 :=
  Function.extend double (fun c => val v c • mono 8 (0:Fin 2)) 0

theorem lift_at (v : Sections p 1 1) (c : Controls p 1) :
    lift v (double c) = val v c • mono 8 (0:Fin 2) :=
  double_inj.extend_apply _ _ _

theorem lift_off (v : Sections p 1 1) {d : Controls p 4} (hd : d ∉ Set.range double) :
    lift v d = 0 := by
  unfold lift Function.extend
  rw [dif_neg (show ¬ ∃ a, double a = d from hd)]
  rfl

theorem inherited (v : Sections p 1 1) {d : Controls p 4} (hd : lift v d ≠ 0) :
    ∃ c, double c = d ∧ v c ≠ 0 := by
  by_cases h : d ∈ Set.range double
  · obtain ⟨c,rfl⟩ := h
    refine ⟨c,rfl,fun hz => hd ?_⟩
    rw [lift_at,val,hz,PiLp.zero_apply,zero_smul]
  exact (hd (lift_off v h)).elim

theorem legal {v : Sections p 1 1} (hv : Supported 1 v) : Supported 2 (lift v) := by
  intro d h
  obtain ⟨c,rfl,hc⟩ := inherited v h
  exact ⟨(hv c hc).1,double_fits c _⟩

theorem amplitude {v : Sections p 1 1} (t : ℝ) (h : ∀ c, v c ≠ 0 → c.2.1 = false)
    (c : Controls p 1) :
    val (pulse 1 (fun _ => t) v) c =
      val v c * factor 1 (left c).card (right c).card t := by
  by_cases hz : v c = 0
  · simp [val,pulse,hz]
  have hi := dwell_exp (QueryPhysical.masks c).1 (0:Fin 1) 1 t
  simp only [val,pulse,h c hz,Nat.cast_one]
  conv_lhs => rw [recover v c,map_smul,hi]
  rw [PiLp.smul_apply,PiLp.smul_apply,mono_apply,if_pos rfl,smul_eq_mul,
    smul_eq_mul,mul_one]
  rfl

theorem commute {v : Sections p 1 1} (t : ℝ) (h : ∀ c, v c ≠ 0 → c.2.1 = false) :
    pulse 2 (fun _ => t) (lift v) = lift (pulse 1 (fun _ => t) v) := by
  funext d
  by_cases hd : d ∈ Set.range double
  · obtain ⟨c,rfl⟩ := hd
    simp only [pulse,lift_at]
    by_cases hz : v c = 0
    · simp [val,pulse,hz]
    have hi := dwell_exp (QueryPhysical.masks (double c)).1 (0:Fin 2) 2 t
    rw [show (double c).2.1 = false from h c hz,Nat.cast_ofNat,map_smul,hi,
      factor_double,smul_smul]
    exact congrArg (· • mono 8 (0:Fin 2)) (amplitude t h c).symm
  rw [pulse,lift_off _ hd,lift_off _ hd,map_zero]

end FourierSchur.MainSwap.One

end
end

-- Exterior Mask Supply
section

/-! The same native H⁺ implementation supplies all binary dimension and precision families. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified
open Model (Circuit dagger)
open EffectiveLibraryBits (Fast)
open OriginalAlphabet.GridPrinter (fmul)
open ExteriorJoin (SwapAction)
variable {c T s e : ℕ}

theorem supply :
    ∃ (c s e : ℕ) (V : ℕ → ℕ → Σ n, Circuit n), 32 ≤ c ∧ 1 ≤ s ∧
      (∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) ∧
      ∀ b T : ℕ, 0 < b → 0 < T → (b:ℝ) ≤ Real.exp (2*T) →
        (V b T).1 ≤ b^2*(s*T)^e ∧
        SwapAction (V b T).2 (c*T) (b^2) b (Real.exp (-(T:ℝ))) := by
  obtain ⟨c,s,e,V,_,_,hc,hs,hg,h⟩ := supply_paid
  refine ⟨c,s,e,V,hc,hs,hg,?_⟩
  intro b T hb ht he
  obtain ⟨hw,hv,_⟩ := h b T hb ht he
  exact ⟨hw,hv⟩

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Payload
section

/-! Decompose the expanded storage into active rows and untouched bits.
The untouched bits depend only on the address frame and overflow flag. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right)
open Control (pack_left pack_right)

def layer (m K p w : ℕ) := localLayout (live (fits_payload m K p) w)
abbrev span (m K p w : ℕ) := directoryBits m K p + m*w

def active (a : Frame p 1 m K) (X : Fin m → Bits w) (i : Fin m) : Bits (w+1) :=
  Fin.cons (payload a i) (X i)

def linearize (X : Fin m → Bits w) : Bits (m*w) :=
  (GridTensorCore.read (Hot.rows m w)).symm X

theorem linearize_read (X : Fin m → Bits w) (i : Fin m) (j : Fin w) :
    linearize X (finProdFinEquiv (i,j)) = X i j := by
  have h := congrFun (congrFun ((GridTensorCore.read (Hot.rows m w)).apply_symm_apply X) i) j
  rw [read_at] at h
  exact h

def record (a : Frame p 1 m K) (X : Fin m → Bits w) : Bits (span m K p w) :=
  join (endBits a) (linearize X)

theorem record_active (a : Frame p 1 m K) (X : Fin m → Bits w) (j : Fin (m*(w+1))) :
    record a X (layer m K p w (.inl j)) = linearize (active a X) j := by
  obtain ⟨⟨i,c⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [linearize_read,layer,layout_active,live_at,record]
  cases c using Fin.cases with
  | zero =>
    let b : Fin (directoryBits m K p) :=
      ⟨offset m K p + i.val,by have h := fits_payload m K p; omega⟩
    rw [show rowWire (w:=w) (fits_payload m K p) i 0 = left _ (m*w) b from Fin.ext rfl,
      join_left,end_payload a i _ (show b.val = _ from rfl)]
    rfl
  | succ j =>
    rw [show rowWire (fits_payload m K p) i j.succ =
      right (directoryBits m K p) (m*w) (finProdFinEquiv (i,j)) from rfl,join_right,linearize_read]
    rfl

abbrev residualBits (m K p w : ℕ) := BinaryQFT.auxCount (live (fits_payload m K p) w)
def spectator (a : Frame p 1 m K) (w : ℕ) : Bits (residualBits m K p w) :=
  fun j => record a (fun _ => zeros w) (layer m K p w (.inr j))

theorem no_overlap (j : Fin (residualBits m K p w)) (i : Fin m) (c : Fin (w+1)) :
    layer m K p w (.inr j) ≠ rowWire (fits_payload m K p) i c := by
  rw [← live_at,← layout_active]
  intro e
  cases (layer m K p w).injective e

theorem record_spectator {a b : Frame p 1 m K} (hab : aligned a b) (X : Fin m → Bits w)
    (j : Fin (residualBits m K p w)) :
    record a X (layer m K p w (.inr j)) = spectator b w j := by
  unfold spectator record
  obtain ⟨u,hu⟩ := (finSumFinEquiv : Fin (directoryBits m K p) ⊕ Fin (m*w) ≃ _).surjective
    (layer m K p w (.inr j))
  rw [← hu]
  cases u with
  | inl q =>
    change join _ _ (left _ _ q) = join _ _ (left _ _ q)
    rw [join_left,join_left]
    refine end_stable hab q fun i he => no_overlap j i 0 ?_
    rw [← hu]
    exact Fin.ext he
  | inr q =>
    obtain ⟨⟨i,c⟩,rfl⟩ := finProdFinEquiv.surjective q
    exact (no_overlap j i c.succ hu.symm).elim

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Chain
section

/-! The complete b/r-fold call on the retained clock, including its scalar correction. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open PulseSlot.Variable.Physical.Vacua.Print (marked marked_run marked_cost marked_uniform)
open ExteriorDual (alphabet target forSwap dualInput forSwap_norm dualInput_norm
  same_norm same_precision same_swap)

def repeatGate (p K m : ℕ) (dual : Bool) (U : Circuit N) : Circuit (headBits p K+N) :=
  if dual then stepCircuit p K m N (marked (called p K U))
  else chain m (marked (called p K U))

theorem mask_count (hk : k ≤ K) : occupiedCount (mask K k) = k := by
  have he : (Finset.univ.filter fun i => mask K k i = true) =
      Finset.univ.image (Fin.castLE hk) := by
    ext i
    simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and,
      decide_eq_true_eq,Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,rfl⟩
    rintro ⟨j,rfl⟩
    exact j.isLt
  rw [occupiedCount,he,Finset.card_image_of_injective _ (Fin.castLE_injective _),
    Finset.card_univ,Fintype.card_fin]

def adjust (dual : Bool) (f : ExteriorDual.Vector k r) :=
  if dual then unstar f else f

def embed (h : r+r ≤ b) (dual : Bool) (f : ExteriorDual.Vector k r) :=
  padJoint k (r*r) (alphabet h) (woven k r (adjust dual f))

theorem repeated_sum (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : r*r ≤ K) (hb : 0<b) (ht : |t| ≤ 1)
    (m : ℕ) (x : HaarPair.Space k (r*r) b b) :
    let v := fun i => board hN hk hl hb (quant p t) (unscaled k b r i t x).val
    ∑ i ∈ Finset.range m, ‖run (marked (called p K U)) (v i) - v (i+1)‖ ≤
      m * ε * ‖x‖ := by
  intro v
  calc
    _ ≤ ∑ _i ∈ Finset.range m, ε * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      have he := called_error hU hN hk hl hb ht (unscaled k b r i t x)
      rw [same_norm] at he
      unfold v
      rw [marked_run,unscaled,unscaled,Function.iterate_succ_apply']
      exact he
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]

theorem repeated_swap (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : r*r ≤ K) (hb : 0<b) (ht : |t| ≤ 1)
    (h : r+r ≤ b) (hr : 0<r) (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    {f : ExteriorDual.Vector k r} (hf : supported f) (hd : dataWidth D f) :
    ‖run (repeatGate p K m false U) (board hN hk hl hb (quant p t) (embed h false f)) -
      board hN hk hl hb (quant p t) (embed h false (pulse k r false t f))‖ ≤
      m * ε * ‖f‖ := by
  have he := (chain_error m (marked (called p K U))
    (fun i => board hN hk hl hb (quant p t)
      (unscaled k b r i t (forSwap h hw hD hf hd)).val)).trans
      (repeated_sum hU hN hk hl hb ht m (forSwap h hw hD hf hd))
  rw [same_swap h hr hw hD hm,forSwap_norm] at he
  exact he

def tariff (p k m : ℕ) (ε : ℝ) := (m:ℝ) * ε + ((2:ℝ)^p)⁻¹ * k

theorem repeated_error (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : r*r ≤ K) (hb : 0<b) (ht : |t| ≤ 1)
    (h : r+r ≤ b) (hr : 0<r) (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    {f : ExteriorDual.Vector k r} (hf : supported f) (hd : dataWidth D f) (dual : Bool) :
    ‖run (repeatGate p K m dual U) (board hN hk hl hb (quant p t) (embed h dual f)) -
      board hN hk hl hb (quant p t) (embed h dual (pulse k r dual t f))‖ ≤
      tariff p k m ε * ‖f‖ := by
  rw [tariff,add_mul]
  cases dual
  · exact (repeated_swap hU hN hk hl hb ht h hr hw hD hm hf hd).trans
      (le_add_of_nonneg_right (by positivity))
  let T := tailMap hN hk hl hb (quant p t)
  let x := dualInput h hw hD hf hd
  let y := target h (pulse k r true t f)
  let v := fun i => T (unscaled k b r i t x).val
  have he := step_error (code (quant p t)) (mask K k) m (marked (called p K U)) v (T y)
  rw [mask_count hk] at he
  refine he.trans (add_le_add ?_ ?_)
  · have es := repeated_sum hU hN hk hl hb ht m x
    rw [show ‖x‖ = ‖f‖ from dualInput_norm _ _ _ _ _] at es
    exact es
  unfold v
  rw [← map_smul,← map_sub,LinearIsometry.norm_map]
  exact same_precision h hr hw hD hm hf hd p ht

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Header
section

/-! Native wire equations, including the polarity and the full signed clock. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields mask_read field_read)
open BitCircuit (code)
open Reach (leading)
open NandCompiler (join_left join_right)
open OriginalAlphabet.Hot (rows)

def heading (z : Controls p K) (i : ℕ) : Bool :=
  if i < 2*p+4 then fetch (code z.1) i else z.2.1

def offset (p : ℕ) := 2*p+5

theorem fetch_mono (z : Controls p K) (a : Fin j) (ha : a.val = 0) (i : ℕ) :
    fetch (nativeCode z (monoWord _ a)) i =
      if i < offset p then heading z i else fetch (masksAt z) (i-offset p) := by
  erw [nativeCode,fetch_join,fetch_blank _ _ ha,fetch_join,fetch_join]
  unfold heading offset
  change (if i < 2*p+4+(1+(K+K)*1) then
      (if i < 2*p+4 then fetch (code z.1) i
       else if i-(2*p+4) < 1 then fetch (code z.2.1) (i-(2*p+4))
          else fetch (masksAt z) (i-(2*p+4)-1)) else false) = _
  by_cases ht : i < 2*p+4
  · rw [if_pos (by omega),if_pos ht,if_pos (by omega),if_pos ht]
  by_cases hs : i = 2*p+4
  · subst i
    rw [if_pos (by omega),if_neg ht,if_pos (by omega),if_pos (by omega),if_neg ht,
      Nat.sub_self]
    rfl
  rw [if_neg ht,if_neg (by omega : ¬ i-(2*p+4) < 1),
    if_neg (by omega : ¬ i < 2*p+5)]
  split
  · rw [show i-(2*p+4)-1 = i-(2*p+5) by omega]
  · rw [fetch,dif_neg (by omega)]

def smallBits (N : ℕ) (c : Controls p 1) :=
  leading N (nativeCode c (monoWord _ (0:Fin 1)))

def bigBits (N : ℕ) (c : Controls p 1) :=
  leading N (nativeCode (double c) (monoWord _ (0:Fin 2)))

theorem smallAt (c : Controls p 1) (i : Fin N) :
    smallBits N c i =
      if i.val < offset p then heading c i.val
      else if i.val = offset p then c.2.2.1 0
      else if i.val = offset p + 1 then c.2.2.2 0 else false := by
  change fetch (nativeCode c (monoWord _ (0:Fin 1))) i.val = _
  rw [fetch_mono _ _ rfl,mask_fetch]
  unfold fetch
  split_ifs <;> first | rfl | omega | (simp only [Subsingleton.elim (α:=Fin 1) _ 0])

theorem bigAt (c : Controls p 1) (i : Fin N) :
    bigBits N c i =
      if i.val < offset p then heading c i.val
      else if i.val = offset p ∨ i.val = offset p + 1 then c.2.2.1 0
      else if i.val = offset p + 4 then c.2.2.2 0 else false := by
  change fetch (nativeCode (double c) (monoWord _ (0:Fin 2))) i.val = _
  rw [fetch_mono _ _ rfl,mask_fetch]
  unfold fetch double
  dsimp only
  split_ifs <;> first | rfl | omega

end FourierSchur.MainSwap.One

end
end

-- Main Swap Expand
section

/-! Expansion of both physical states over the original coherent controls. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}

theorem native_one (v : Sections p 1 1) :
    nativeState v =
      ∑ c : Controls p 1, val v c • ket (nativeCode c (monoWord _ (0:Fin 1))) := by
  rw [nativeState,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_unique]
  rfl

theorem native_two (v : Sections p 1 1) :
    nativeState (lift v) =
      ∑ c : Controls p 1, val v c • ket (nativeCode (double c) (monoWord _ (0:Fin 2))) := by
  rw [nativeState,Fintype.sum_prod_type]
  symm
  refine Fintype.sum_of_injective double double_inj _ _ ?_ ?_
  · intro d hd
    apply Finset.sum_eq_zero
    intro x _
    rw [lift_off _ hd,PiLp.zero_apply,zero_smul]
  intro c
  rw [Finset.sum_eq_single (monoWord _ (0:Fin 2))]
  · rw [lift_at,PiLp.smul_apply,mono_apply,if_pos rfl,smul_eq_mul,mul_one]
  · intro x _ hx
    rw [lift_at,PiLp.smul_apply,mono_apply,if_neg hx,smul_zero,zero_smul]
  simp

end FourierSchur.MainSwap.One

end
end

-- Exterior Dual Process
section

/-! The reversible stage consists of sorted union, one bank of pulses,
and the adjoint directory circuit. Each allowed post-pulse mode pattern
has the same spectator ancillas as its initial frame. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right)
open Control (pack_left pack_right)

def prepare (m K p w : ℕ) : Circuit (span m K p w) :=
  place (flat (directoryBits m K p) (m*w)) (Directory.circuit m K p 1)

def process (m K p : ℕ) (V : Circuit (w+1)) : Circuit (span m K p w) :=
  prepare m K p w ++ sweep (fits_payload m K p) V ++ dagger (prepare m K p w)

def store (a : Frame p 1 m K) (X : Fin m → Bits w) : Space (span m K p w) :=
  slot (flat (directoryBits m K p) (m*w)) (linearize X) (Directory.start a)

def encodeFrame (a : Frame p 1 m K) (w : ℕ) :
    Space (m*(w+1)) →ₗᵢ[ℂ] Space (span m K p w) :=
  (run (prepare m K p w)).symm.toLinearIsometry.comp
    (slot (layer m K p w) (spectator a w))

theorem store_ready (a : Frame p 1 m K) (X : Fin m → Bits w) :
    run (prepare m K p w) (store a X) = ket (record a X) := by
  rw [prepare,store,slot_run,Directory.action]
  exact slot_ket _ _ _

theorem frame_row {a b : Frame p 1 m K} (h : aligned a b) (X : Fin m → Bits w) :
    encodeFrame b w (ket (linearize (active a X))) = store a X := by
  apply (run (prepare m K p w)).injective
  rw [store_ready]
  change run (prepare m K p w) ((run (prepare m K p w)).symm
    (slot (layer m K p w) (spectator b w) (ket (linearize (active a X))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,slot_ket]
  congr 1
  funext j
  obtain ⟨u,rfl⟩ := (layer m K p w).surjective j
  cases u with
  | inl u => rw [pack_left,record_active]
  | inr u => rw [pack_right,record_spectator h]

theorem frame_base (a : Frame p 1 m K) (X : Fin m → Bits w) :
    encodeFrame a w (ket (linearize (active a X))) = store a X :=
  frame_row ⟨rfl,rfl,rfl⟩ X

theorem frame_changed (a : Frame p 1 m K) (X : Fin m → Bits w)
    (F : ∀ q : PulseSparse.Requests p K, PulseSparse.Local q 1 → PulseSparse.Local q 1) :
    encodeFrame a w (ket (linearize (active (PulseSparse.change F a) X))) =
      store (PulseSparse.change F a) X :=
  frame_row ⟨PulseSparse.change_q F a,PulseSparse.change_flag F a,
    funext (PulseSparse.key_unchanged F a)⟩ X

theorem encoded_at (a : Frame p 1 m K) (v : Space (m*(w+1))) :
    run (prepare m K p w) (encodeFrame a w v) =
      slot (layer m K p w) (spectator a w) v :=
  (run (prepare m K p w)).apply_symm_apply _

theorem process_run (a : Frame p 1 m K) (V : Circuit (w+1)) (v : Space (m*(w+1))) :
    run (process m K p V) (encodeFrame a w v) =
      encodeFrame a w (run (bank (fun _ : Fin m => V)) v) := by
  rw [process,run_append,run_append,encoded_at,sweep,layer,slot_run,run_dagger]
  rfl

theorem process_reverse (a : Frame p 1 m K) (V : Circuit (w+1)) (v : Space (m*(w+1))) :
    run (dagger (process m K p V)) (encodeFrame a w (run (bank (fun _ : Fin m => V)) v)) =
      encodeFrame a w v := by
  rw [← process_run,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Entrance
section

/-! Reversible input conversion. All working registers start and finish in the zero state. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open ExteriorCompress (total hodge physical_open loaded)
open ExteriorDual (pulse_degree)
open OriginalAlphabet.ClockLift.Stripe (pad)

abbrev front (p k r : ℕ) := timeBits p+k*bits (r+r)
abbrev baseWidth (p k r : ℕ) := front p k r + total r
abbrev inputWidth (p k r : ℕ) := short p k (r*r) (r+r)

theorem fit (p k r : ℕ) : inputWidth p k r ≤ baseWidth p k r :=
  Nat.add_le_add_left (long_le r) (front p k r)

def phaseGate (p k : ℕ) (hr : 0<r) (dual : Bool) : Circuit (baseWidth p k r) :=
  if dual then carry (front p k r) (hodge hr) else []

theorem phase_run (q : W p) (hr : 0<r) (dual : Bool) {f : ExteriorDual.Vector k r}
    (hf : supported f) :
    run (phaseGate p k hr dual) (ReachPad (fit p k r) (compact q (woven k r f))) =
      ReachPad (fit p k r) (compact q (woven k r (adjust dual f))) := by
  cases dual
  · rfl
  rw [compact_long,compact_long]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  let z : Bits (front p k r) := join (code q) (code (digitInput w))
  have he (v : Space (longWidth r)) : ReachPad (fit p k r) (tagged z v) =
      tagged z (ReachPad (long_le r) v) := pad (long_le r) z v
  calc
    _ = run (carry (front p k r) (hodge hr)) (tagged z (loaded f w)) :=
      congrArg (run (carry (front p k r) (hodge hr))) (he (longSlice f w))
    _ = tagged z (run (hodge hr) (loaded f w)) := ShuffleLift.slot_run _ _ _ _
    _ = tagged z (loaded (unstar f) w) := congrArg (tagged z) (physical_open hr hf w)
    _ = _ := (he (longSlice (unstar f) w)).symm

theorem widen_exact {D₁ D₂ : ℕ} (h : n ≤ M) (i : D₁ ≤ n) (j : D₂ ≤ n)
    (h₁ : D₁ ≤ M) (h₂ : D₂ ≤ M)
    {V : Circuit n} {x : Space D₁} {y : Space D₂}
    (he : run V (ReachPad i x) = ReachPad j y) :
    run (widen h V) (ReachPad h₁ x) = ReachPad h₂ y := by
  rw [← ReachPad_comp i h,widen_run,he,ReachPad_comp]

abbrev area (p k K r b N : ℕ) :=
  baseWidth p k r + transferWidth p k (r*r) K (r+r) b + (headBits p K + N)

theorem fit_area (p k K r b N : ℕ) : inputWidth p k r ≤ area p k K r b N :=
  (fit p k r).trans (by unfold area;omega)

theorem fit_wide (p k K r b N : ℕ) : wide p K b ≤ area p k K r b N := by
  unfold area transferWidth
  omega

def entrance (p N : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) : Circuit (area p k K r b N) :=
  widen (by unfold area;omega) (phaseGate p k hr dual) ++
  widen (by unfold area;omega) (transfer p hk hl h)

def issued (K b N : ℕ) (q : W p) (f : ExteriorDual.Vector k r) :=
  ReachPad (fit_area p k K r b N) (compact q (woven k r f))

theorem entrance_run (N : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K)
    (h : r+r ≤ b) (hb : 0<b) (dual : Bool) (q : W p) {f : ExteriorDual.Vector k r}
    (hf : supported f) :
    run (entrance p N hr hk hl h dual) (issued K b N q f) =
      ReachPad (fit_wide p k K r b N) (prepared hk hl hb q (embed h dual f)) := by
  rw [entrance,run_append,issued]
  rw [widen_exact _ _ _ _ (fit_area p k K r b N) (phase_run q hr dual hf)]
  exact widen_exact _ _ _ _ _ (transfer_joint hk hl hb h q (woven k r (adjust dual f)))

end FourierSchur.ExteriorJoin

end
end

-- Exterior Join Repeat
section

/-! Repetition uses the actual supplied list, even when that list is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open PulseSlot.Variable.Physical.Vacua.Print (marked marked_run marked_cost marked_uniform)
open ExteriorDual (alphabet target forSwap dualInput forSwap_norm dualInput_norm
  same_norm same_precision same_swap)
open DigitalPulse.Edge.Guard (Trace primitive inverted both_sides)
open OriginalAlphabet.GridPrinter (fadd fmul)
open TMAdjoint (uniform_append uniform_dagger)

theorem repeat_trace (p K m : ℕ) (dual : Bool) (U : Circuit N) :
    Trace U (repeatGate p K m dual U) m := by
  have hh : Trace U (marked (called p K U)) 1 :=
    .join (.join (.atWires _ .call) (primitive _ _)) (primitive _ _)
  have hc : Trace U (chain m (marked (called p K U))) m := by
    induction m with
    | zero => exact .empty
    | succ m ih => rw [ExteriorDual.chain_succ];exact .join ih hh
  cases dual
  · exact hc
  exact .join hc (primitive _ _)

theorem head_pos (p K N : ℕ) : 0 < headBits p K+N := by unfold headBits timeBits;omega

theorem repeat_length (p K m : ℕ) (dual : Bool) (U : Circuit N) :
    (repeatGate p K m dual U).length =
      m*(U.length+2) + (if dual then K*(p+3) else 0) := by
  cases dual <;> simp only [repeatGate,if_true,Bool.false_eq_true,if_false,
    ExteriorDual.chain_length,ExteriorDual.step_length,marked_cost _ (head_pos _ _ _),
    called,SchurControl.length,Nat.add_zero]

theorem repeat_fee (p K m : ℕ) (dual : Bool) (U : Circuit N) :
    (repeatGate p K m dual U).length ≤ m*(U.length+2)+K*(p+3) := by
  rw [repeat_length]
  split <;> omega

variable {P H C A : ℕ → ℕ}

theorem repeat_print {V : ∀ z, Circuit (A z)} (hp : Fast P) (hk : Fast H)
    (hm : Fast C) (hn : Fast A) (hkp : ∀ z, 0<H z)
    (hu : Uniform parameters A V) (dual : Bool) :
    Uniform parameters (fun z => headBits (P z) (H z)+A z)
      (fun z => repeatGate (P z) (H z) (C z) dual (V z)) := by
  have hc := head_fast hp hk
  have hw := fadd hc hn
  have hv := marked_uniform hw (fun z => head_pos _ _ _) (carry_uniform hu hc)
  have hh := ExteriorDual.chain_uniform hm hw hv (by
    intro z
    rw [marked_cost _ (head_pos _ _ _)]
    omega)
  cases dual
  · exact hh
  exact uniform_append hh (ExteriorDual.flat_uniform hc hn (ExteriorDual.flags_uniform hp hk hkp))

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Layout
section

/-! The three active physical addresses are independent of the signed time,
and all remaining bits coincide in the two frame conventions. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}
open TMAdjoint (uniform_append uniform_dagger)
variable {h : nativeWidth p 4 2 ≤ N} {W P : ℕ → ℕ}

theorem enough (h : nativeWidth p 4 2 ≤ N) : offset p + 4 < N := by
  unfold nativeWidth at h
  unfold offset
  omega

theorem room (h : nativeWidth p 4 2 ≤ N) : nativeWidth p 1 1 ≤ N := by
  unfold nativeWidth at *
  rw [Nat.clog_one_right]
  omega

def a (h : nativeWidth p 4 2 ≤ N) : Fin N := ⟨offset p,by have := enough h; omega⟩
def b (h : nativeWidth p 4 2 ≤ N) : Fin N := ⟨offset p + 1,by have := enough h; omega⟩
def d (h : nativeWidth p 4 2 ≤ N) : Fin N := ⟨offset p + 4,enough h⟩

theorem ab (h : nativeWidth p 4 2 ≤ N) : a h ≠ b h := by
  intro e
  have he := congrArg Fin.val e
  change offset p = offset p+1 at he
  omega

theorem bd (h : nativeWidth p 4 2 ≤ N) : b h ≠ d h := by
  intro e
  have he := congrArg Fin.val e
  change offset p+1 = offset p+4 at he
  omega

theorem ad (h : nativeWidth p 4 2 ≤ N) : a h ≠ d h := by
  intro e
  have he := congrArg Fin.val e
  change offset p = offset p+4 at he
  omega

def frame (h : nativeWidth p 4 2 ≤ N) : Circuit N := scatter (ab h) (bd h)

theorem frame_bits (h : nativeWidth p 4 2 ≤ N) (c : Controls p 1) :
    run (frame h) (ket (smallBits N c)) = ket (bigBits N c) := by
  have hd : smallBits N c (d h) = false := by
    rw [smallAt]
    change (if offset p + 4 < offset p then _ else if offset p + 4 = offset p then _
      else if offset p + 4 = offset p + 1 then _ else false) = false
    split_ifs <;> first | omega | rfl
  rw [frame,scatter_run _ _ (ad h) _ hd]
  apply congrArg ket
  funext i
  rw [bigAt]
  by_cases hb : i = b h
  · subst i
    rw [Function.update_self,smallAt]
    simp only [a,b,or_true,if_true]
    split_ifs <;> first | omega | rfl
  rw [Function.update_of_ne hb]
  by_cases he : i = d h
  · subst i
    rw [Function.update_self,smallAt]
    simp only [b,d]
    split_ifs <;> first | omega | rfl
  have hi : i.val ≠ offset p + 1 := fun e => hb (Fin.ext e)
  have hj : i.val ≠ offset p + 4 := fun e => he (Fin.ext e)
  rw [Function.update_of_ne he,smallAt]
  simp only [hi,hj,or_false,if_false]

theorem frame_state (h : nativeWidth p 4 2 ≤ N) (v : Sections p 1 1) :
    run (frame h) (ReachPad (room h) (nativeState v)) = ReachPad h (nativeState (lift v)) := by
  rw [native_one,native_two]
  simp only [map_sum,map_smul,ReachPad_ket]
  exact Finset.sum_congr rfl (fun c _ => congrArg (val v c • ·) (frame_bits h c))

theorem frame_uniform (hw : Fast W) (hp : Fast P)
    (h : ∀ z, nativeWidth (P z) 4 2 ≤ W z) :
    Generation.Uniform parameters W (fun z => frame (h z)) := by
  have ha : Fast (fun z => offset (P z)) := nplus (nprod (fast_const 2) hp) (fast_const 5)
  exact scatter_uniform (a:=fun z => a (h z)) (b:=fun z => b (h z)) (d:=fun z => d (h z)) hw ha (nplus ha (fast_const 1)) (nplus ha (fast_const 4))
    (fun z => ab (h z)) (fun z => bd (h z))

end FourierSchur.MainSwap.One

end
end

-- Exterior Dual Process TM
section

/-! One two-way Turing printer for a complete sparse stage.  The number of
rows counted is the allocated capacity, independent of the active data. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open Guard (Trace primitive)
variable {W M L P : ℕ → ℕ}

theorem offset_fast (hm : Fast M) (hk : Fast L) (hp : Fast P) :
    Fast (fun z => offset (M z) (L z) (P z)) := by
  have hs := Directory.size_fast hm hp (fast_const 1)
  have hq := Directory.prefix_fast hk hp
  exact fadd (fadd (fadd hq hs) (fast_const 1)) (fmul hm (fadd hp (fast_const 1)))

theorem process_print (hm : Fast M) (hk : Fast L) (hp : Fast P) (hw : Fast W)
    (hm₁ : ∀ z, 0 < M z) {V : ∀ z, Circuit (W z+1)}
    (hv : Uniform parameters _ V) (hl : ∀ z, 0 < (V z).length) :
    let D := fun z => span (M z) (L z) (P z) (W z)
    let F := fun z => process (M z) (L z) (P z) (V z)
    Fast D ∧ Uniform parameters D F ∧ Uniform parameters D (fun z => dagger (F z)) := by
  obtain ⟨hs,hu,_,_⟩ := Directory.generated hm hk hp (fast_const 1)
  have ha := flat_uniform hs (fmul hm hw) hu
  have he := sweep_uniform (offset_fast hm hk hp) hs hw hm hm₁
    (fun z => fits_payload _ _ _) hv hl
  have hc := TMAdjoint.uniform_append (TMAdjoint.uniform_append ha he)
    (TMAdjoint.uniform_dagger ha)
  exact ⟨fadd hs (fmul hm hw),hc,TMAdjoint.uniform_dagger hc⟩

theorem process_length (m K p : ℕ) (V : Circuit (w+1)) :
    (process m K p V).length = 2*(Directory.circuit m K p 1).length+m*V.length := by
  rw [process,List.length_append,List.length_append,dagger_cost,sweep_length,prepare,place_length]
  omega

theorem process_trace {T : Circuit n} {V : Circuit (w+1)} (m K p : ℕ)
    {q : ℕ} (h : Trace T V q) : Trace T (process m K p V) (m*q) := by
  have he : Trace T (sweep (fits_payload m K p) V) (m*q) :=
    Trace.atWires _ (RowMove.Guarded.bank_calls h _)
  have hq := Trace.join (Trace.join (primitive T (prepare m K p w)) he)
    (primitive T (dagger (prepare m K p w)))
  rw [Nat.zero_add,Nat.add_zero] at hq
  exact hq

theorem process_price (V : Circuit (w+1)) (h : 0 < m+K)
    (hw : PulseRoute.widthN (m+K) ≤ R) (hp : p+1 ≤ R) :
    (process m K p V).length ≤ 2*(m+K)*Directory.toll R + m*V.length := by
  rw [process_length,mul_assoc]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left 2 (Directory.charge (b:=1) h le_rfl hw hp (by omega))) le_rfl

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Full
section

/-! The complete physical word circuit, with both workspaces and uncomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open ExteriorCompress (total hodge physical_open loaded)
open ExteriorDual (pulse_degree)
open OriginalAlphabet.ClockLift.Stripe (pad)
open DigitalPulse.Edge.Guard (Trace primitive inverted both_sides)
open OriginalAlphabet.GridPrinter (fadd fmul)
open TMAdjoint (uniform_append uniform_dagger)

theorem fit_called (p k K r b N : ℕ) : headBits p K+N ≤ area p k K r b N :=
  Nat.le_add_left _ _

def full (p m : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K)
    (h : r+r ≤ b) (dual : Bool) (U : Circuit N) : Circuit (area p k K r b N) :=
  entrance p N hr hk hl h dual ++
  widen (fit_called p k K r b N) (repeatGate p K m dual U) ++
  dagger (entrance p N hr hk hl h dual)

theorem entrance_board (hN : nativeWidth p K b ≤ N) (hr : 0<r) (hk : k ≤ K)
    (hl : r*r ≤ K) (h : r+r ≤ b) (hb : 0<b) (dual : Bool) (q : W p)
    {f : ExteriorDual.Vector k r} (hf : supported f) :
    run (entrance p N hr hk hl h dual) (issued K b N q f) =
      ReachPad (fit_called p k K r b N) (board hN hk hl hb q (embed h dual f)) := by
  rw [entrance_run N hr hk hl h hb dual q hf,← prepared_board,ReachPad_comp]

theorem full_error (hU : SwapAction U p K b ε)
    (hk : k ≤ K) (hl : r*r ≤ K) (h : r+r ≤ b) (hr : 0<r)
    (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    {f : ExteriorDual.Vector k r} (hf : supported f) (hd : dataWidth D f)
    (ht : |t| ≤ 1) (dual : Bool) :
    ‖run (full p m hr hk hl h dual U) (issued K b N (quant p t) f) -
      issued K b N (quant p t) (pulse k r dual t f)‖ ≤ tariff p k m ε * ‖f‖ := by
  have hb : 0 < b := hr.trans_le (hw.trans hD)
  rw [full,run_append,ExteriorDual.reverse_distance,norm_sub_rev,run_append,
    entrance_board hU.choose hr hk hl h hb dual _ hf,
    entrance_board hU.choose hr hk hl h hb dual _ (pulse_degree dual t hf),
    widen_run,← map_sub,LinearIsometry.norm_map]
  exact repeated_error hU hU.choose hk hl hb ht h hr hw hD hm hf hd dual

theorem full_trace (p m : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K)
    (h : r+r ≤ b) (dual : Bool) (U : Circuit N) :
    Trace U (full p m hr hk hl h dual U) m :=
  both_sides _ (.atWires _ (repeat_trace p K m dual U))

theorem full_reference {I : Type} (hU : SwapAction U p K b ε) (he : 0 ≤ ε)
    (hk : k ≤ K) (hl : r*r ≤ K) (h : r+r ≤ b) (hr : 0<r)
    (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    (f : I → ExteriorDual.Vector k r) (hf : ∀ i, supported (f i))
    (hd : ∀ i, dataWidth D (f i)) (t : I → ℝ)
    (ht : ∀ i, |t i| ≤ 1) (dual : Bool) (hn : HasSum (fun i => ‖f i‖^2) 1) :
    let V := full p m hr hk hl h dual U
    let x := fun i => issued K b N (quant p (t i)) (f i)
    let y := fun i => issued K b N (quant p (t i)) (pulse k r dual (t i) (f i))
    let E := fun i => ‖run V (x i)-y i‖^2
    let F := fun i => ‖run (dagger V) (y i)-x i‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ tariff p k m ε) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ tariff p k m ε) := by
  intro V x y E F
  apply OriginalAlphabet.ActiveKeys.by_reference V x y (fun i => ‖f i‖)
    (tariff p k m ε) (by unfold tariff;positivity) hn
  intro i
  rw [ExteriorDual.reverse_distance,mul_comm]
  have e := full_error hU hk hl h hr hw hD hm (hf i) (hd i) (ht i) dual
  exact ⟨e,e⟩

end FourierSchur.ExteriorJoin

end
end
