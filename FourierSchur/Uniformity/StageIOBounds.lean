import FourierSchur.Uniformity.DenseIOLayoutMap
import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.Recursion.RecursiveTransformFrontOrder
import FourierSchur.Uniformity.GridOffset

-- Small Uniform Chronology Stage IO Bounds
section

/-! # Explicit area estimates for the stage register, scratch and NAND rows -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

/-- The scan costs only one linear pass over the top band. -/
theorem ioScanCost_band (n D : ℕ) : ioScanCost n D ≤ 46*bandSize n D := by
  have hb : 3<bandBits n D := channelWidth_ok _ _
  have hu : bits D ≤ bandBits n D := channelCap_ok _ _
  have hc : ioCellCost (bandBits n D) ≤ 43*bandBits n D := by
    have ht : 24≤bandBits n D := by unfold bandBits channelDigits; omega
    unfold ioCellCost exactCost diffFee sumFee
    omega
  have hm : ioHeader D ≤ 9*bandBits n D := by unfold ioHeader; omega
  have he := Nat.mul_le_mul_right (D+3) hc
  have hs : 3*bandBits n D ≤ bandSize n D := Nat.mul_le_mul_right _ (by omega : 3≤D+3)
  rw [show 43 * bandBits n D * (D+3) = 43 * bandSize n D by unfold bandSize; ring] at he
  unfold ioScanCost
  omega

def ioArea (n D t : ℕ) := (D+3)^2 * (plannedScale n D t)^2

theorem ioArea_pos (n D t : ℕ) : 1 ≤ ioArea n D t :=
  Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (pow_pos (Nat.succ_pos _) _)

theorem ioLevels_area (n D t : ℕ) (hd : d≤D+3) : levelsSize n D d ≤ 24*ioArea n D t := by
  have hw : bandBits n D ≤ 24*plannedScale n D t := by
    unfold plannedScale bandBits channelDigits
    omega
  have hu := hw.trans (Nat.mul_le_mul_left 24 (Nat.le_self_pow (by decide : 2≠0) _))
  apply (Nat.mul_le_mul hd (Nat.mul_le_mul_left (D+3) hu)).trans
  exact le_of_eq (by unfold ioArea; ring)

theorem ioBand_area (n D t : ℕ) : bandSize n D ≤ 24*ioArea n D t := by
  simpa only [levelsSize,one_mul] using ioLevels_area n D t (by omega : 1≤D+3)

theorem ioRack_area (n D d t : ℕ) (hd : d<D) :
    rackWidth n D (d+1) ≤ 48*ioArea n D t := by
  have hb := ioLevels_area n D t (by omega : d+1≤D+3)
  have hj : bits D ≤ bandSize n D :=
    (channelCap_ok n D).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have ht := ioBand_area n D t
  unfold rackWidth
  omega

theorem ioSpan_area (n D d t : ℕ) (hd : d<D) :
    stageSpan n D d t ≤ (24+levelConstant)*ioArea n D t := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (ioBand_area _ _ _) (by
    rw [ioArea,← Nat.mul_assoc]
    exact level_width _ _ _ _ hd.le)

theorem ioArea_lift (n D t c : ℕ) :
    c*ioArea n D t ≤ c*(D+3)^3*(plannedScale n D t)^2 := by
  rw [ioArea,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by decide)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO
section

/-! # Size and width of both reversible level conversions -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

def stageIOConstant := 30000+2*levelConstant

theorem stageIOWidth_bound (n D d t : ℕ) (hd : d<D) :
    stageIOWidth n D d t ≤ stageIOConstant*(D+3)^3*(plannedScale n D t)^2 := by
  apply le_trans _ (ioArea_lift _ _ _ _)
  have hu := ioArea_pos n D t
  have hs := (ioScanCost_band n D).trans (Nat.mul_le_mul_left _ (ioBand_area n D t))
  have hr := ioRack_area n D d t hd
  have ht := ioSpan_area n D d t hd
  rw [Nat.add_mul] at ht
  rw [stageIOWidth,stageIOConstant,Nat.add_mul,Nat.mul_assoc 2]
  omega

theorem stagePrep_gates (n D d t : ℕ) (hd : d<D) (post : Bool) :
    (stagePrep n D d t post).length ≤ stageIOConstant*(D+3)^3*(plannedScale n D t)^2 := by
  apply (ioBridge_fee n D d t hd post).trans
  apply le_trans _ (ioArea_lift _ _ _ _)
  have hs := (ioScanCost_band n D).trans (Nat.mul_le_mul_left _ (ioBand_area n D t))
  have hr := ioRack_area n D d t hd
  have ht := ioSpan_area n D d t hd
  rw [Nat.add_mul] at ht
  rw [stageIOConstant,Nat.add_mul,Nat.mul_assoc 2]
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Appended
section

/-! # A physical stage on the ordinary GT rack with no duplicate classical control or scratch output -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

def givenIndex (r : LetterResults μ d) := newRow (lengths μ) (lengths r.1.val)

theorem givenIndex_spec (r : LetterResults μ d) :
    moreAt (lengths μ) (lengths r.1.val) (givenIndex r) := by
  obtain ⟨j,hj⟩ := cover_rows r.1.property
  rw [givenIndex,newRow_eq hj]
  exact hj

theorem givenIndex_lt (r : LetterResults μ d) : givenIndex r < d := by
  have hs := chain_shape (gtRows_chain r.2) d
  rw [gtRows_full _ le_rfl] at hs
  obtain ⟨j,hj,h⟩ := moreRows_height (cover_rows r.1.property) hs
  rw [givenIndex,newRow_eq h]
  exact hj

theorem givenIndex_out (r : LetterResults μ (d+1)) :
    givenIndex r=(outChoice r).val.val := by
  apply moreAt_unique (givenIndex_spec r)
  rw [← outChoice_spec r]
  exact fun _ => rfl

def middleWord (n D : ℕ) (c : BranchMid μ d) :=
  rackWord n D (d+1) (extendRows c.path d (lengths μ)) (packedChoice (midChoice c).val)

def finalWord (n D : ℕ) (r : LetterResults μ d) :=
  rackWord n D d (gtRows r.2) (givenIndex r)

def startWord (n D : ℕ) (x : LetterChoices μ d) :=
  rackWord n D d (gtRows x.1) x.2.val

def appendLevel (n D d t : ℕ) :=
  stagePrep n D d t false ++ widen (stageIOWidth_stage _ _ _ _) (stageCore n D d t) ++
    dagger (stagePrep n D d t true)

def appendedFlow (n t : ℕ) (hd : d<D) :=
  ((stageFlow n t hd).lift (stageIOWidth_stage _ _ _ _)).convert
    (stagePrep n D d t false) (stagePrep n D d t true)

theorem appended_ok (n t : ℕ) (hd : d<D) :
    (appendedFlow n t hd).Implements (appendLevel n D d t) ((2:ℝ)^t)⁻¹ :=
  ((stageFlow_ok n t hd).lift (stageIOWidth_stage _ _ _ _)).convert _ _

theorem appended_out (n t : ℕ) (hd : d<D) (r : LetterResults μ (d+1)) :
    run (stagePrep n D d t true) (basisPad (stageIOWidth n D d t) (finalWord n D r)) =
      basisPad (stageIOWidth n D d t) (endRecord n D t r) := by
  have hj := Nat.le_of_lt_succ (givenIndex_lt r)
  have he := stagePrep_post n t hd (hj.trans_lt hd) (cut_chain (gtRows_chain r.2)) (lengths μ)
  rw [updateBand,if_pos hj,givenIndex_out,outChoice_spec,
    ← gtRows_full r.2 (le_refl (d+1)),extend_cut (gtRows_chain r.2)] at he
  rw [finalWord,givenIndex_out]
  exact he

theorem appended_live (hn : k+1≤n) (hd : d<D) (t : ℕ) (c : BranchMid μ d) :
    (appendedFlow n t hd).step (basisPad (stageIOWidth n D d t) (middleWord n D c))
      (realColumn (afterMatrix μ d) (fun r => basisPad (stageIOWidth n D d t) (finalWord n D r)) c) := by
  have hi := stagePrep_pre n t hd ((packedChoice_le (midChoice c).val).trans_lt hd)
    c.chain (lengths μ)
  exact BlockFlow.convert_column (afterMatrix μ d) c hi (appended_out n t hd)
    (BlockFlow.lift_ket_column (u:=endRecord n D t) (stageIOWidth_stage _ _ _ _)
      (afterMatrix μ d) c (stageFlow_live hn hd t c))

theorem appended_idle (n t : ℕ) (hd : d<D) (hl : d<j) (hj : j<D) (hc : RowChain X d)
    (B : ℕ → ℕ) :
    let z := basisPad (stageIOWidth n D d t) (rackWord n D (d+1) (extendRows X d B) j)
    (appendedFlow n t hd).step z z := by
  intro z
  have ho := stagePrep_post n t hd hj hc B
  rw [updateBand,if_neg (Nat.not_le.mpr hl)] at ho
  change ((stageFlow n t hd).lift (stageIOWidth_stage _ _ _ _)).step
    (run (stagePrep n D d t false) z) (run (stagePrep n D d t true) z)
  unfold z
  rw [stagePrep_pre n t hd hj hc B,ho]
  exact BlockFlow.lift_ket _ (stageFlow_idle n t hd hl B X)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Descent
section

/-! # Coherent reduction of a letter choice to its true lower-rank subword -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {ℓ : ℕ} {ν : Shape ℓ}
variable {u₀ : LetterChoices μ (d+1)} {u₁ : LetterChoices ν d}

structure Descends (e : LetterChoices μ (d+1)) (c : LetterChoices ν d) : Prop where
  rows : cutRows (gtRows e.1) d=gtRows c.1
  letter : e.2.val=c.2.val

theorem Descends.lower (h : Descends u₀ u₁) : lengths ν=gtRows u₀.1 d := by
  rw [← gtRows_full u₁.1 (le_refl d),← h.rows,cut_top]

theorem Descends.strip (h : Descends u₀ u₁) : rowStrip (lengths ν) (lengths μ) := by
  rw [h.lower]
  exact cut_horizontal _

theorem Descends.count (h : Descends u₀ u₁) : ℓ≤k := by
  let m := max (Tableaux.height ν) (Tableaux.height μ)
  rw [← length_sum ν (show Tableaux.height ν≤m from le_max_left ..),
    ← length_sum μ (show Tableaux.height μ≤m from le_max_right ..)]
  exact Finset.sum_le_sum (fun i _ => (h.strip i).2)

theorem descend_exists (e : LetterChoices μ (d+1)) (h : e.2.val<d) :
    ∃ ℓ, ∃ ν : Shape ℓ, ∃ c : LetterChoices ν d, Descends e c := by
  obtain ⟨ℓ,ν,hν⟩ := rowShape_realize (chain_shape (gtRows_chain e.1) d)
  obtain ⟨G,hG⟩ := chain_realize (cut_chain (gtRows_chain e.1))
    ((cut_top _ _).trans hν.symm)
  exact ⟨ℓ,ν,(G,⟨_,h⟩),hG.symm,rfl⟩

theorem Descends.start (h : Descends u₀ u₁) (n D : ℕ) :
    startWord n D u₀ = rackWord n D (d+1)
      (extendRows (gtRows u₁.1) d (lengths μ)) u₁.2.val := by
  rw [startWord,← h.rows,← h.letter,← gtRows_full u₀.1 (le_refl (d+1)),
    extend_cut (gtRows_chain u₀.1)]

def liftedResult (h : Descends u₀ u₁) (r : LetterResults ν d) : BranchMid μ d :=
  ⟨lengths ν,gtRows r.2,gtRows_chain _,
    ⟨by rw [h.lower]; exact chain_shape (gtRows_chain _) _,h.strip,
      .inr (by rw [gtRows_full _ le_rfl];exact cover_rows r.1.property)⟩⟩

theorem liftedResult_inj (h : Descends u₀ u₁) : Function.Injective (liftedResult h) :=
  fun _ _ he => result_injective (congrArg BranchMid.path he)

theorem liftedResult_index (h : Descends u₀ u₁) (r : LetterResults ν d) :
    packedChoice (midChoice (liftedResult h r)).val = givenIndex r := by
  have hs : moreRows (lengths ν) (gtRows r.2 d) := by
    rw [gtRows_full _ le_rfl]
    exact cover_rows r.1.property
  let c := midChoice (liftedResult h r)
  have he : sourceOf (gtRows r.2 d) c.val=lengths ν := midChoice_spec _
  change packedChoice c.val = _
  obtain ⟨_|j,hj⟩ := c
  · exact (moreRows_ne hs he.symm).elim
  have hm := valid_moreAt hj
  change sourceOf (gtRows r.2 d) (some j)=lengths ν at he
  change moreAt (sourceOf (gtRows r.2 d) (some j)) (gtRows r.2 d) j.val at hm
  rw [he,gtRows_full _ le_rfl] at hm
  exact moreAt_unique hm (givenIndex_spec r)

theorem liftedResult_word (h : Descends u₀ u₁) (r : LetterResults ν d) (n D : ℕ) :
    middleWord n D (liftedResult h r) =
      rackWord n D (d+1) (extendRows (gtRows r.2) d (lengths μ)) (givenIndex r) := by
  rw [middleWord,liftedResult_index]
  rfl

theorem liftedResult_mem (h : Descends u₀ u₁) (p : BranchMid μ d) (hp : branchPrior p u₀≠0) :
    p∈Set.range (liftedResult h) := by
  have hl := h.lower.trans (branchPrior_support hp)
  have hm : moreRows p.lower (p.path d) := by
    rcases p.source.2.2 with he|he
    · exact (u₁.2.isLt.ne (h.letter.symm.trans (prior_seed_support he hp).1)).elim
    exact he
  obtain ⟨r,hr⟩ := move_output hl hm
  exact ⟨r,mid_ext hl hr⟩

theorem descent_column (h : Descends u₀ u₁) (Y : BranchMid μ d → Space N) :
    realColumn (priorMatrix μ d) Y u₀ = realColumn (gtMatrix ν d) (fun r => Y (liftedResult h r)) u₁ := by
  symm
  apply Fintype.sum_of_injective _ (liftedResult_inj h)
  · intro p hp
    have hz : branchPrior p u₀=0 := Classical.byContradiction (fun he => hp (liftedResult_mem h p he))
    simp [priorMatrix,hz]
  · intro r
    have hm : moreRows (liftedResult h r).lower ((liftedResult h r).path d) := by
      change moreRows (lengths ν) (gtRows r.2 d)
      rw [gtRows_full _ le_rfl]
      exact cover_rows r.1.property
    have he := prior_move_entry (θ:=ν) (R:=liftedResult h r) rfl hm (r:=r) rfl
      (e:=u₀) (c:=u₁) ⟨h.rows,h.letter⟩
    rw [priorMatrix,Matrix.of_apply,he]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Seed Label
section

/-! # The newly active letter is the exact seed column before the next rotation -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {ℓ : ℕ} {ν : Shape ℓ}
variable {u₀ : LetterChoices μ (d+1)} {u₁ : LetterChoices ν d}

def seedLabel (e : LetterChoices μ (d+1)) : BranchMid μ d :=
  ⟨gtRows e.1 d,cutRows (gtRows e.1) d,cut_chain (gtRows_chain e.1),
    chain_shape (gtRows_chain e.1) d,cut_horizontal _,.inl (cut_top (gtRows e.1) d).symm⟩

theorem seedLabel_index (e : LetterChoices μ (d+1)) :
    packedChoice (midChoice (seedLabel e)).val=d := by
  let c := midChoice (seedLabel e)
  have he : sourceOf ((seedLabel e).path d) c.val=(seedLabel e).path d :=
    (midChoice_spec _).trans (cut_top (gtRows e.1) d).symm
  have hn : c.val=none := by
    by_contra h
    exact c.property.2 h he
  change packedChoice c.val = _
  rw [hn,packedChoice]

theorem extend_gt_cut (G : SSYT μ (d+1)) :
    extendRows (cutRows (gtRows G) d) d (lengths μ) = gtRows G := by
  rw [← gtRows_full G (le_refl (d+1)),extend_cut (gtRows_chain G)]

theorem seedLabel_word (e : LetterChoices μ (d+1)) (h : e.2.val=d) (n D : ℕ) :
    middleWord n D (seedLabel e)=startWord n D e := by
  rw [middleWord,seedLabel_index,startWord,h]
  exact congrArg (fun X => rackWord n D (d+1) X d) (extend_gt_cut e.1)

theorem seedLabel_column (e : LetterChoices μ (d+1)) (h : e.2.val=d)
    (Y : BranchMid μ d → Space N) :
    realColumn (priorMatrix μ d) Y e=Y (seedLabel e) := by
  rw [realColumn,Finset.sum_eq_single (seedLabel e)]
  · have he : priorMatrix μ d (seedLabel e) e=1 := by
      simp only [priorMatrix,Matrix.of_apply,branchPrior,seedLabel,h,if_true]
    rw [he,Complex.ofReal_one,one_smul]
  · intro p _ hp
    have he : priorMatrix μ d p e=0 := by
      by_contra hne
      have hl := branchPrior_support (p:=p) (c:=e) hne
      apply hp
      apply mid_ext hl.symm
      by_contra hx
      have hx' : cutRows (gtRows e.1) d ≠ p.path := Ne.symm hx
      exact hne (by rw [priorMatrix,Matrix.of_apply,branchPrior,if_pos hl,if_pos h,if_neg hx'])
    rw [he,Complex.ofReal_zero,zero_smul]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

def OnGT (n D d : ℕ) (R : BlockFlow N) : Prop :=
  ∀ {k : ℕ}, k+1≤n → ∀ {μ : Shape k} (x : LetterChoices μ d),
    R.step (basisPad N (startWord n D x))
      (realColumn (gtMatrix μ d) (fun r => basisPad N (finalWord n D r)) x)

def Bypasses (n D d : ℕ) (R : BlockFlow N) : Prop :=
  ∀ (X : ℕ → ℕ → ℕ), RowChain X d → ∀ j, d≤j → j<D →
    let v := basisPad N (rackWord n D d X j)
    R.step v v

theorem initial_gt (n D N : ℕ) : OnGT n D 0 (BlockFlow.strict ([] : Circuit N)) := by
  intro _ _ _ e
  exact Fin.elim0 e.2

theorem initial_bypass (n D N : ℕ) : Bypasses n D 0 (BlockFlow.strict ([] : Circuit N)) := by
  intro _ _ _ _ _
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower
section

/-! # Natural-width serial stacks with a fresh unchanged spectator register at every rank -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

noncomputable abbrev towerWidth (base band : ℕ) : ℕ → ℕ
  | 0 => base
  | d+1 => band + towerWidth base band d

noncomputable def towerPile (base band : ℕ) (U : ∀ d, Circuit (towerWidth base band (d+1))) :
    ∀ d, Circuit (towerWidth base band d)
  | 0 => []
  | d+1 => carry band (towerPile base band U d) ++ U d

def towerAt (count : ℕ → ℕ) (z : ℕ) := min z.unpair.2 (count z.unpair.1-1)

theorem towerWidth_eq (base band d : ℕ) : towerWidth base band d = base + d*band := by
  induction d with
  | zero => rw [towerWidth,zero_mul,add_zero]
  | succ d ih =>
    change band + towerWidth base band d = base + (d+1)*band
    rw [ih,Nat.succ_mul]
    omega

theorem towerWidth_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Fast (fun q => towerWidth (n' q) (D' q) (d' q)) := by
  simp only [towerWidth_eq]
  exact nplus hn (nprod hd hD)

theorem towerPile_bound (base band d G : ℕ)
    (U : ∀ d, Circuit (towerWidth base band (d+1)))
    (hu : ∀ i<d, (U i).length ≤ G) :
    (towerPile base band U d).length ≤ d*G := by
  induction d with
  | zero => simp [towerPile]
  | succ d ih =>
    change (carry band (towerPile base band U d) ++ U d).length ≤ _
    rw [List.length_append,SchurControl.length,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => hu i (by omega))) (hu d (by omega))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Front Wires
section

/-! # Permuting the leading band past the lower levels -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

abbrev ioFrontInput (n D d : ℕ) := bandSize n D + rackWidth n D d

theorem ioFront_size (n D d : ℕ) : ioFrontInput n D d = rackWidth n D (d+1) := by
  unfold ioFrontInput rackWidth
  rw [ioLevel_succ]
  omega

def ioFrontMove (n D d : ℕ) :=
  joinAt (levelsSize n D (d+1))
    (joinAt (levelsSize n D d) (fun i => bandSize n D+i) id)
    (fun i => bandSize n D+levelsSize n D d+i)

def ioFrontUndo (n D d : ℕ) :=
  joinAt (bandSize n D) (fun i => levelsSize n D d+i)
    (joinAt (levelsSize n D d) id (fun i => levelsSize n D (d+1)+i))

theorem ioFrontMove_ready (n D d : ℕ) :
    Accepts (ioFrontInput n D d + 2) (rackWidth n D (d+1)) (ioFrontMove n D d) := by
  unfold ioFrontInput ioFrontMove rackWidth
  apply join_safe _ ((seq_at _ _).weaken (by omega))
  rw [ioLevel_succ]
  exact join_safe ((seq_at _ _).weaken (by omega)) ((seq_safe _).weaken (by omega))

theorem ioFrontUndo_ready (n D d : ℕ) :
    Accepts (rackWidth n D (d+1) + 2) (ioFrontInput n D d) (ioFrontUndo n D d) := by
  have h := ioLevel_succ n D d
  unfold ioFrontInput ioFrontUndo rackWidth
  exact join_safe ((seq_at _ _).weaken (by omega))
    (join_safe ((seq_safe _).weaken (by omega)) ((seq_at _ _).weaken (by omega)))

theorem ioFrontMove_maps (n D d : ℕ) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    (tapRule (ioFrontMove_ready n D d)).Maps
      (join (code (bandWord n D B)) (rackWord n D d X j))
      (rackWord n D (d+1) (extendRows X d B) j) := by
  intro v hv _
  obtain ⟨hb,hr⟩ := at_join.mp hv
  rw [Nat.zero_add] at hr
  obtain ⟨hx,hj⟩ := at_join.mp hr
  exact (ioLevels_write (reads_at hx) (reads_seq hb)).joined (reads_at hj)

theorem ioFrontUndo_maps (n D d : ℕ) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    (tapRule (ioFrontUndo_ready n D d)).Maps
      (rackWord n D (d+1) (extendRows X d B) j)
      (join (code (bandWord n D B)) (rackWord n D d X j)) := by
  intro v hv _
  obtain ⟨hr,hj⟩ := at_join.mp hv
  obtain ⟨hx,hb⟩ := ioLevels_split.mp hr
  rw [Nat.zero_add] at hb hj
  exact (reads_at hb).joined ((reads_seq hx).joined (reads_at hj))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Front Action
section

/-! # Physical action and size of the static band permutation -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

def stageFrontWidth (n D d : ℕ) := ioFrontInput n D d + rackWidth n D (d+1) + 2 + 1

theorem stageFrontWidth_in (n D d : ℕ) :
    bandSize n D + rackWidth n D d ≤ stageFrontWidth n D d := by
  unfold stageFrontWidth ioFrontInput
  omega

theorem stageFrontWidth_out (n D d : ℕ) :
    rackWidth n D (d+1) ≤ stageFrontWidth n D d := by
  unfold stageFrontWidth
  omega

theorem ioFront_fit (n D d : ℕ) :
    ioFrontInput n D d + rackWidth n D (d+1) + 2 < stageFrontWidth n D d :=
  Nat.lt_succ_self _

theorem ioFront_pos (n D d : ℕ) : 0 < ioFrontInput n D d := by
  rw [ioFront_size]
  exact ioRack_pos _ _ _

def stageFront (n D d : ℕ) : Circuit (stageFrontWidth n D d) :=
  wireBridge (tapRule (ioFrontMove_ready n D d)) (tapRule (ioFrontUndo_ready n D d))
    (ioFront_pos _ _ _) (ioRack_pos _ _ _) (ioFront_fit _ _ _)

theorem stageFront_all (n D d : ℕ) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    run (stageFront n D d) (basisPad (stageFrontWidth n D d)
      (join (code (bandWord n D B)) (rackWord n D d X j))) =
      basisPad (stageFrontWidth n D d) (rackWord n D (d+1) (extendRows X d B) j) := by
  exact (congrArg (run (stageFront n D d)) (basisPad_eq (stageFrontWidth_in n D d)
    (join (code (bandWord n D B)) (rackWord n D d X j)))).trans
    ((wireBridge_run (ioFront_pos n D d) (ioRack_pos _ _ _) (ioFront_fit n D d)
      (stageFrontWidth_in n D d) (stageFrontWidth_out n D d)
      (ioFrontMove_maps n D d X B j) (ioFrontUndo_maps n D d X B j)).trans
      (basisPad_eq (stageFrontWidth_out n D d) _).symm)

theorem stageFront_run (n : ℕ) (_hd : d<D) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    run (stageFront n D d) (basisPad (stageFrontWidth n D d)
      (join (code (bandWord n D B)) (rackWord n D d X j))) =
      basisPad (stageFrontWidth n D d) (rackWord n D (d+1) (extendRows X d B) j) :=
  stageFront_all n D d X B j

def stageFrontConstant := 192

theorem stageFrontWidth_bound (n D d t : ℕ) (hd : d<D) :
    stageFrontWidth n D d ≤ stageFrontConstant*(D+3)^3*(plannedScale n D t)^2 := by
  apply le_trans _ (ioArea_lift _ _ _ _)
  rw [stageFrontWidth,ioFront_size,stageFrontConstant]
  have hu := ioArea_pos n D t
  have hr := ioRack_area n D d t hd
  omega

theorem stageFront_gates (n D d t : ℕ) (hd : d<D) :
    (stageFront n D d).length ≤ stageFrontConstant*(D+3)^3*(plannedScale n D t)^2 := by
  apply le_trans _ (ioArea_lift _ _ _ _)
  apply (wireBridge_fee (tapRule (ioFrontMove_ready n D d))
    (tapRule (ioFrontUndo_ready n D d)) _ _ (ioFront_fit n D d)).2.trans
  rw [ioFront_size,stageFrontConstant]
  have hu := ioArea_pos n D t
  have hr := ioRack_area n D d t hd
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Front
section

/-! # Uniform generation of the leading band permutation -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

theorem ioFrontInput_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Fast (fun q => ioFrontInput (n' q) (D' q) (d' q)) :=
  nplus (bandSize_fast hn hD) (ioRackWidth_fast hn hD hd)

theorem stageFrontWidth_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Fast (fun q => stageFrontWidth (n' q) (D' q) (d' q)) :=
  nplus (nplus (nplus (ioFrontInput_fast hn hD hd)
    (ioRackWidth_fast hn hD (nplus hd (fast_const 1)))) (fast_const 2)) (fast_const 1)

theorem ioFrontMove_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    TableBits (fun q => ioFrontMove (n' q) (D' q) (d' q)) := by
  have hb := bandSize_fast hn hD
  have hl := levelsSize_fast hn hD hd
  intro i hi
  exact joinAt_fast (B:=fun q j => bandSize (n' q) (D' q)+levelsSize (n' q) (D' q) (d' q)+j)
    (levelsSize_fast hn hD (nplus hd (fast_const 1)))
    (joinAt_fast (A:=fun q j => bandSize (n' q) (D' q)+j) (B:=fun _ => id) hl
      (fun {_} hj => nplus hb hj) (fun {_} hj => hj))
    (fun {_} hj => nplus (nplus hb hl) hj) hi

theorem ioFrontUndo_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    TableBits (fun q => ioFrontUndo (n' q) (D' q) (d' q)) := by
  have hl := levelsSize_fast hn hD hd
  have hr := levelsSize_fast hn hD (nplus hd (fast_const 1))
  intro i hi
  exact joinAt_fast (A:=fun q j => levelsSize (n' q) (D' q) (d' q)+j)
    (bandSize_fast hn hD) (fun {_} hj => nplus hl hj)
    (joinAt_fast (A:=fun _ => id) (B:=fun q j => levelsSize (n' q) (D' q) (d' q+1)+j)
      hl (fun {_} hj => hj) (fun {_} hj => nplus hr hj)) hi

theorem stageFront_print (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Uniform parameters (fun q => stageFrontWidth (n' q) (D' q) (d' q))
      (fun q => stageFront (n' q) (D' q) (d' q)) := by
  have a := hn.comp TMPair.unpair.fst
  have b := hD.comp TMPair.unpair.fst
  have c := hd.comp TMPair.unpair.fst
  exact wireBridge_print
    (r:=fun q => tapRule (ioFrontMove_ready (n' q) (D' q) (d' q)))
    (s:=fun q => tapRule (ioFrontUndo_ready (n' q) (D' q) (d' q)))
    (ioFrontInput_fast hn hD hd) (ioRackWidth_fast hn hD (nplus hd (fast_const 1)))
    (fast_const 2) (stageFrontWidth_fast hn hD hd)
    ⟨firstPair_fast,ioFrontMove_fast a b c⟩
    ⟨firstPair_fast,ioFrontUndo_fast a b c⟩
    (fun _ => ioFront_pos _ _ _) (fun _ => ioRack_pos _ _ _) (fun _ => ioFront_fit _ _ _)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower Roll
section

/-! # One ascending and one descending uniformly addressable stack per inserted letter -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

def rankCoefficient := stageIOConstant + stageFrontConstant
def towerBase (n D t : ℕ) := bits D + rankCoefficient*(D+3)^3*(plannedScale n D t)^2

abbrev rankWidth (n D t d : ℕ) := towerWidth (towerBase n D t) (bandSize n D) d

theorem towerBase_le (n D t d : ℕ) : towerBase n D t ≤ rankWidth n D t d := by
  rw [rankWidth,towerWidth_eq]
  exact Nat.le_add_right _ _

theorem rankRack (n D t d : ℕ) : rackWidth n D d ≤ rankWidth n D t d := by
  rw [rankWidth,towerWidth_eq,rackWidth,levelsSize,towerBase]
  omega

theorem rankFront (n t : ℕ) (hd : d<D) : stageFrontWidth n D d ≤ rankWidth n D t (d+1) := by
  apply (stageFrontWidth_bound n D d t hd).trans
  apply le_trans _ (towerBase_le _ _ _ _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))).trans
    (Nat.le_add_left _ _)

theorem rankSecond (n t : ℕ) (hd : d<D) : stageIOWidth n D d t ≤ rankWidth n D t (d+1) := by
  apply (stageIOWidth_bound n D d t hd).trans
  apply le_trans _ (towerBase_le _ _ _ _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))).trans
    (Nat.le_add_left _ _)

def shiftFront (n D t d : ℕ) : Circuit (rankWidth n D t (d+1)) :=
  if hd : d<D then widen (rankFront n t hd) (stageFront n D d) else []

def shiftAfter (n D t d : ℕ) : Circuit (rankWidth n D t (d+1)) :=
  if hd : d<D then widen (rankSecond n t hd) (appendLevel n D d t) else []

def shiftBack (n D t d : ℕ) := shiftFront n D t d ++ shiftAfter n D t d

def rankCircuit (n D t d : ℕ) : Circuit (rankWidth n D t d) :=
  dagger (towerPile (towerBase n D t) (bandSize n D) (shiftFront n D t) d) ++
    towerPile (towerBase n D t) (bandSize n D) (shiftBack n D t) d

theorem carry_adjoint (a : ℕ) (F : Circuit n) : dagger (carry a F) = carry a (dagger F) := by
  simp only [carry,place,dagger,← List.map_reverse,List.map_map]
  rfl

theorem rankCircuit_zero (n D t : ℕ) : rankCircuit n D t 0 = [] := rfl

theorem rankCircuit_next (n D t d : ℕ) :
    rankCircuit n D t (d+1) =
      (dagger (shiftFront n D t d) ++ carry (bandSize n D) (rankCircuit n D t d) ++
        shiftFront n D t d) ++ shiftAfter n D t d := by
  simp only [rankCircuit,towerPile,shiftBack,carry,place,dagger,List.reverse_append,
    List.map_append,List.append_assoc,← List.map_reverse,List.map_map]
  rfl

def bandHeader (n D : ℕ) (B : ℕ → ℕ) : Bits (bandSize n D) := code (bandWord n D B)

theorem shiftFront_run (n t : ℕ) (hd : d<D) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    run (shiftFront n D t d) (basisPad (rankWidth n D t (d+1))
      (join (bandHeader n D B) (rackWord n D d X j))) =
      basisPad (rankWidth n D t (d+1)) (rackWord n D (d+1) (extendRows X d B) j) := by
  have h : run (stageFront n D d) (basisPad (stageFrontWidth n D d)
      (join (bandHeader n D B) (rackWord n D d X j))) =
      basisPad (stageFrontWidth n D d) (rackWord n D (d+1) (extendRows X d B) j) :=
    stageFront_run n hd X B j
  have hu := stageFrontWidth_in n D d
  have hv := stageFrontWidth_out n D d
  rw [basisPad_eq hu,basisPad_eq hv] at h
  rw [shiftFront,dif_pos hd,basisPad_eq (hu.trans (rankFront n t hd)),basisPad_eq (rankRack _ _ _ _)]
  exact widen_action _ _ _ _ _ h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower Prior
section

/-! # The lower-rank induction step, lifted past the current old GT row -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {ℓ : ℕ} {ν : Shape ℓ}
variable {u₀ : LetterChoices μ (d+1)} {u₁ : LetterChoices ν d}

variable {R : BlockFlow (rankWidth n D t d)}

def previousFlow (R : BlockFlow (rankWidth n D t d)) : BlockFlow (rankWidth n D t (d+1)) :=
  (R.beside (bandSize n D)).convert (dagger (shiftFront n D t d)) (dagger (shiftFront n D t d))

theorem previousFlow_ok (h : R.Implements (rankCircuit n D t d) δ) (hp : 0≤δ) :
    (previousFlow R).Implements
      (dagger (shiftFront n D t d) ++ carry (bandSize n D) (rankCircuit n D t d) ++
        shiftFront n D t d) δ := by
  have he := (h.beside hp (bandSize n D)).convert (dagger (shiftFront n D t d))
    (dagger (shiftFront n D t d))
  rw [TMAdjoint.involutive] at he
  exact he

theorem shiftFront_inverse (n t : ℕ) (hd : d<D) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    run (dagger (shiftFront n D t d))
      (basisPad (rankWidth n D t (d+1)) (rackWord n D (d+1) (extendRows X d B) j)) =
      basisPad (rankWidth n D t (d+1)) (join (bandHeader n D B) (rackWord n D d X j)) := by
  rw [run_dagger,LinearIsometryEquiv.symm_apply_eq]
  exact (shiftFront_run _ _ hd _ _ _).symm

theorem previous_idle (hd : d<D) (hr : Bypasses n D d R) (hX : RowChain X d)
    (B : ℕ → ℕ) (hj : d≤j) (hu : j<D) :
    let z := basisPad (rankWidth n D t (d+1)) (rackWord n D (d+1) (extendRows X d B) j)
    (previousFlow R).step z z := by
  intro z
  change (R.beside (bandSize n D)).step (run (dagger (shiftFront n D t d)) z)
    (run (dagger (shiftFront n D t d)) z)
  unfold z
  rw [shiftFront_inverse n t hd]
  exact BlockFlow.beside_basis _ (hr _ hX j hj hu)

theorem previous_move (hd : d<D) (hr : OnGT n D d R) (hn : k+1≤n)
    (h : Descends u₀ u₁) :
    (previousFlow R).step (basisPad _ (startWord n D u₀))
      (realColumn (priorMatrix μ d)
        (fun c => basisPad (rankWidth n D t (d+1)) (middleWord n D c)) u₀) := by
  rw [descent_column h,h.start]
  have hx := shiftFront_inverse n t hd (gtRows u₁.1) (lengths μ) u₁.2.val
  have hy (r : LetterResults ν d) :
      run (dagger (shiftFront n D t d))
        (basisPad (rankWidth n D t (d+1)) (middleWord n D (liftedResult h r))) =
        basisPad (rankWidth n D t (d+1)) (join (shapeBand n D μ) (finalWord n D r)) := by
    rw [liftedResult_word]
    exact shiftFront_inverse n t hd _ _ _
  exact BlockFlow.convert_column (gtMatrix ν d) u₁ hx hy
    (BlockFlow.beside_column (u:=finalWord n D) (shapeBand n D μ)
      (gtMatrix ν d) u₁ (hr ((Nat.succ_le_succ h.count).trans hn) u₁))

theorem previous_live (hd : d<D) (hr : OnGT n D d R) (hi : Bypasses n D d R)
    (hn : k+1≤n) (e : LetterChoices μ (d+1)) :
    (previousFlow R).step (basisPad _ (startWord n D e))
      (realColumn (priorMatrix μ d)
        (fun c => basisPad (rankWidth n D t (d+1)) (middleWord n D c)) e) := by
  rcases (Nat.le_of_lt_succ e.2.isLt).eq_or_lt with he|he
  · rw [seedLabel_column _ he,seedLabel_word _ he,startWord,he]
    have hh := previous_idle hd hi (cut_chain (gtRows_chain e.1)) (lengths μ) le_rfl hd
    dsimp only at hh
    rwa [extend_gt_cut] at hh
  obtain ⟨ℓ,ν,c,hc⟩ := descend_exists e he
  exact previous_move hd hr hn hc

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower Pass
section

/-! # The complete compressed-alphabet CG transform at every rank, including idle letters -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {ℓ : ℕ} {ν : Shape ℓ}
variable {u₀ : LetterChoices μ (d+1)} {u₁ : LetterChoices ν d}

variable {R : BlockFlow (rankWidth n D t d)}

def advancedFlow (n t : ℕ) (hd : d<D) :=
  (appendedFlow n t hd).lift (rankSecond n t hd)

theorem advanced_ok (n t : ℕ) (hd : d<D) :
    (advancedFlow n t hd).Implements (shiftAfter n D t d) ((2:ℝ)^t)⁻¹ := by
  rw [shiftAfter,dif_pos hd]
  exact (appended_ok n t hd).lift _

theorem advanced_idle (n t : ℕ) (hd : d<D) (hX : RowChain X d) (B : ℕ → ℕ)
    (hj : d<j) (hu : j<D) :
    let z := basisPad (rankWidth n D t (d+1)) (rackWord n D (d+1) (extendRows X d B) j)
    (advancedFlow n t hd).step z z :=
  BlockFlow.lift_basis (rankSecond n t hd) (stageIOWidth_rack _ _ _ _)
    (stageIOWidth_rack _ _ _ _) (appended_idle n t hd hj hu hX B)

theorem advanced_live (hn : k+1≤n) (hd : d<D) (t : ℕ) (c : BranchMid μ d) :
    (advancedFlow n t hd).step (basisPad _ (middleWord n D c))
      (realColumn (afterMatrix μ d) (fun r => basisPad (rankWidth n D t (d+1)) (finalWord n D r)) c) :=
  BlockFlow.lift_column (u:=finalWord n D) (rankSecond n t hd)
    (stageIOWidth_rack _ _ _ _) (stageIOWidth_rack _ _ _ _) _ _ (appended_live hn hd t c)

theorem advance_on_gt (hd : d<D) (hr : OnGT n D d R) (hi : Bypasses n D d R) :
    OnGT n D (d+1) ((previousFlow R).joinStep (advancedFlow n t hd)) := by
  intro k hk μ e
  refine ⟨_,previous_live hd hr hi hk e,?_⟩
  rw [gtMatrix_split,← realColumn_mul]
  exact BlockFlow.columns (priorMatrix μ d) e (advanced_live hk hd t)

theorem advance_bypass (hd : d<D) (hi : Bypasses n D d R) :
    Bypasses n D (d+1) ((previousFlow R).joinStep (advancedFlow n t hd)) := by
  intro X hX j hj hu
  have hs := cut_chain hX
  have hp := previous_idle hd hi hs (X (d+1)) (le_of_lt hj) hu
  have ha := advanced_idle n t hd hs (X (d+1)) hj hu
  dsimp only at hp ha
  rw [extend_cut hX] at hp ha
  exact ⟨_,hp,ha⟩

theorem rankCircuit_action (n D t d : ℕ) (hd : d≤D) :
    ∃ R : BlockFlow (rankWidth n D t d),
      R.Implements (rankCircuit n D t d) (d*((2:ℝ)^t)⁻¹) ∧ OnGT n D d R ∧ Bypasses n D d R := by
  induction d with
  | zero =>
    refine ⟨BlockFlow.strict [],?_,initial_gt _ _ _,initial_bypass _ _ _⟩
    rw [Nat.cast_zero,zero_mul,rankCircuit_zero]
    exact BlockFlow.strict_ok _
  | succ d ih =>
    have h : d<D := hd
    obtain ⟨R,hr,hg,hi⟩ := ih h.le
    refine ⟨(previousFlow R).joinStep (advancedFlow n t h),?_,
      advance_on_gt h hg hi,advance_bypass h hi⟩
    rw [rankCircuit_next,Nat.cast_succ,add_mul,one_mul]
    exact (previousFlow_ok hr (by positivity)).append (advanced_ok n t h)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower Budget
section

/-! # Gate counts and stream generation for both serial stacks -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

def rankBudget := stageFrontConstant + stageIOConstant + stageIOConstant + levelConstant
def rankRate (n D t : ℕ) := rankBudget*(D+3)^3*(plannedScale n D t)^2

theorem shiftFront_nonempty (n t : ℕ) (hd : d<D) : 1≤(shiftFront n D t d).length := by
  rw [shiftFront,dif_pos hd,widen_length]
  exact (wireBridge_fee (tapRule (ioFrontMove_ready n D d))
    (tapRule (ioFrontUndo_ready n D d)) (ioFront_pos _ _ _) (ioRack_pos _ _ _)
    (ioFront_fit n D d)).1

theorem shiftBack_nonempty (n t : ℕ) (hd : d<D) : 1≤(shiftBack n D t d).length := by
  rw [shiftBack,List.length_append]
  exact (shiftFront_nonempty n t hd).trans (Nat.le_add_right _ _)

theorem shiftBack_bound (n t : ℕ) (hd : d<D) :
    (shiftBack n D t d).length ≤ rankRate n D t := by
  rw [shiftBack,shiftFront,shiftAfter,dif_pos hd,dif_pos hd,List.length_append,
    widen_length,widen_length,appendLevel,List.length_append,List.length_append,widen_length,
    dagger_cost,stageCore,SchurControl.length]
  have h₁ := stageFront_gates n D d t hd
  have h₂ := stagePrep_gates n D d t hd false
  have h₃ := stagePrep_gates n D d t hd true
  have h₄ := level_gates n D d t hd.le
  rw [rankRate,rankBudget]
  simp only [Nat.add_mul]
  omega

theorem shiftFront_bound (n t : ℕ) (hd : d<D) :
    (shiftFront n D t d).length ≤ rankRate n D t := by
  have hu := shiftBack_bound n t hd
  rw [shiftBack,List.length_append] at hu
  omega

theorem rankCircuit_cost (n D t d : ℕ) (hd : d≤D) :
    (rankCircuit n D t d).length ≤ 2*d*rankRate n D t := by
  rw [rankCircuit,List.length_append,dagger_cost]
  have hp := towerPile_bound (towerBase n D t) (bandSize n D) d (rankRate n D t)
    (shiftFront n D t) (fun _ h => shiftFront_bound n t (h.trans_le hd))
  have hq := towerPile_bound (towerBase n D t) (bandSize n D) d (rankRate n D t)
    (shiftBack n D t) (fun _ h => shiftBack_bound n t (h.trans_le hd))
  rw [Nat.mul_assoc]
  omega

theorem plannedScale_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') :
    Fast (fun q => plannedScale (n' q) (D' q) (t' q)) :=
  nplus (nplus (nplus (bits_small.binary.comp hn) (bits_small.binary.comp hD)) ht) (fast_const 1)

theorem towerBase_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') :
    Fast (fun q => towerBase (n' q) (D' q) (t' q)) :=
  nplus (bits_small.binary.comp hD)
    (nprod (nprod (fast_const rankCoefficient) (npow (nplus hD (fast_const 3)) 3))
      (npow (plannedScale_fast hn hD ht) 2))

theorem rankWidth_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') (hd : Fast d') :
    Fast (fun q => rankWidth (n' q) (D' q) (t' q) (d' q)) :=
  towerWidth_fast (towerBase_fast hn hD ht) (bandSize_fast hn hD) hd

theorem appendLevel_print (hn : Fast n') (hD : Fast D') (ht : Fast t') (hd : Fast d')
    (hl : ∀ q, d' q<D' q) :
    Uniform parameters (fun q => stageIOWidth (n' q) (D' q) (d' q) (t' q))
      (fun q => appendLevel (n' q) (D' q) (d' q) (t' q)) :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append (stagePrep_print hn hD hd ht hl false)
    (widen_uniform (carry_uniform (levelCircuit_print hn hD hd ht) (bandSize_fast hn hD))
      (stageIOWidth_fast hn hD hd ht) (fun _ => stageIOWidth_stage _ _ _ _)))
    (TMAdjoint.uniform_dagger (stagePrep_print hn hD hd ht hl true))

theorem shiftFront_print (hn : Fast n') (hD : Fast D') (ht : Fast t') (hd : Fast d')
    (hl : ∀ q, d' q<D' q) :
    Uniform parameters (fun q => rankWidth (n' q) (D' q) (t' q) (d' q+1))
      (fun q => shiftFront (n' q) (D' q) (t' q) (d' q)) := by
  simp only [shiftFront,dif_pos (hl _)]
  exact widen_uniform (stageFront_print hn hD hd)
    (rankWidth_fast hn hD ht (nplus hd (fast_const 1))) (fun q => rankFront _ _ (hl q))

theorem shiftBack_print (hn : Fast n') (hD : Fast D') (ht : Fast t') (hd : Fast d')
    (hl : ∀ q, d' q<D' q) :
    Uniform parameters (fun q => rankWidth (n' q) (D' q) (t' q) (d' q+1))
      (fun q => shiftBack (n' q) (D' q) (t' q) (d' q)) := by
  simp only [shiftBack,shiftAfter,dif_pos (hl _)]
  exact TMAdjoint.uniform_append (shiftFront_print hn hD ht hd hl)
    (widen_uniform (appendLevel_print hn hD ht hd hl)
      (rankWidth_fast hn hD ht (nplus hd (fast_const 1))) (fun q => rankSecond _ _ (hl q)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower Record
section

/-! # Definition 2.1 records for a stack of spectators -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open Control GridFlagAux
open SchurControl (carry)
variable {n d i p a b : ℕ} {ts : List Tape}
variable {base band count : ℕ → ℕ}

/-- An accumulated constant offset and two successive carries have identical active wires. -/
theorem ioTower_desc_step {s : Tape} (g : Gate n)
    (h : Describes p (placeGate (turn (flat (a+b) n)) g) s) :
    Describes p (placeGate (turn (flat a (b+n))) (placeGate (turn (flat b n)) g)) s := by
  obtain ⟨A,ha,he⟩ := h
  refine ⟨A,ha,he.trans ?_⟩
  have hu : (fun j : Fin g.active => unsigned (a+b+(g.wires (.inl j)).val)) =
      (fun j => unsigned (a+(b+(g.wires (.inl j)).val))) := by
    funext j
    rw [Nat.add_assoc]
  refine congrArg (fun f : Fin g.active → Tape =>
    [Γ'.bra] ++ unsigned g.active ++ (List.finRange g.active).flatMap f ++
    (bitOrder g.active).flatMap (fun j => (bitOrder g.active).flatMap
      (fun k => signed (A j k).1 ++ signed (A j k).2)) ++ [Γ'.ket]) hu

theorem ioTower_desc_base {s : Tape} (g : Gate n)
    (h : Describes p (placeGate (turn (flat 0 n)) g) s) : Describes p g s := by
  obtain ⟨A,ha,he⟩ := h
  refine ⟨A,ha,he.trans ?_⟩
  have hu : (fun j : Fin g.active => unsigned (0+(g.wires (.inl j)).val)) =
      (fun j => unsigned (g.wires (.inl j)).val) := by
    funext j
    rw [Nat.zero_add]
  refine congrArg (fun f : Fin g.active → Tape =>
    [Γ'.bra] ++ unsigned g.active ++ (List.finRange g.active).flatMap f ++
    (bitOrder g.active).flatMap (fun j => (bitOrder g.active).flatMap
      (fun k => signed (A j k).1 ++ signed (A j k).2)) ++ [Γ'.ket]) hu

theorem ioTower_desc_carry (C : Circuit n)
    (h : List.Forall₂ (Describes p) (carry (a+b) C) ts) :
    List.Forall₂ (Describes p) (carry a (carry b C)) ts := by
  unfold carry place at h ⊢
  rw [List.forall₂_map_left_iff] at h
  rw [List.map_map,List.forall₂_map_left_iff]
  exact h.imp (fun g _ he => ioTower_desc_step g he)

theorem ioTower_desc_zero (C : Circuit n)
    (h : List.Forall₂ (Describes p) (carry 0 C) ts) :
    List.Forall₂ (Describes p) C ts := by
  unfold carry place at h
  rw [List.forall₂_map_left_iff] at h
  exact h.imp (fun g _ he => ioTower_desc_base g he)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower Lift
section

/-! # A single address shift prints every nested carry in a tower -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open Control GridFlagAux
open SchurControl (carry)
variable {n d i p a b : ℕ} {ts : List Tape}
variable {base band count : ℕ → ℕ}

/-- Repeat the physical carry exactly, retaining its spectator order. -/
def ioTowerLift (a b : ℕ) (h : i≤d) (C : Circuit (towerWidth a b i)) :
    Circuit (towerWidth a b d) :=
  Nat.leRecOn (C:=fun k => Circuit (towerWidth a b k)) h (fun {_} => carry b) C

theorem ioTowerLift_self (C : Circuit (towerWidth a b i)) :
    ioTowerLift a b le_rfl C=C := by
  unfold ioTowerLift
  exact Nat.leRecOn_self (C:=fun k => Circuit (towerWidth a b k)) (next:=fun {_} => carry b) C

theorem ioTowerLift_succ (h : i≤d) (C : Circuit (towerWidth a b i)) :
    ioTowerLift a b (Nat.le_succ_of_le h) C = carry b (ioTowerLift a b h C) := by
  unfold ioTowerLift
  exact Nat.leRecOn_succ (C:=fun k => Circuit (towerWidth a b k)) (next:=fun {_} => carry b) h C

theorem ioTowerLift_length (h : i≤d) (C : Circuit (towerWidth a b i)) :
    (ioTowerLift a b h C).length=C.length := by
  induction d, h using Nat.le_induction with
  | base => rw [ioTowerLift_self]
  | succ d h ih => rw [ioTowerLift_succ h,SchurControl.length,ih]

theorem ioTowerLift_desc_aux (h : i≤d) (C : Circuit (towerWidth a b i)) (off : ℕ)
    (ht : List.Forall₂ (Describes p) (carry (off+(d-i)*b) C) ts) :
    List.Forall₂ (Describes p) (carry off (ioTowerLift a b h C)) ts := by
  induction d, h using Nat.le_induction generalizing off with
  | base =>
    rw [ioTowerLift_self]
    rw [Nat.sub_self,Nat.zero_mul,Nat.add_zero] at ht
    exact ht
  | succ d h ih =>
    rw [ioTowerLift_succ h]
    apply ioTower_desc_carry
    apply ih
    rw [show d+1-i=d-i+1 by omega,Nat.succ_mul,← Nat.add_assoc off,Nat.add_right_comm off ((d-i)*b) b] at ht
    exact ht

theorem ioTowerLift_desc (h : i≤d) (C : Circuit (towerWidth a b i))
    (ht : List.Forall₂ (Describes p) (carry ((d-i)*b) C) ts) :
    List.Forall₂ (Describes p) (ioTowerLift a b h C) ts := by
  apply ioTower_desc_zero
  apply ioTowerLift_desc_aux h C
  rwa [Nat.zero_add]

theorem ioTower_width (a b : ℕ) (h : i≤d) :
    (d-i)*b + towerWidth a b i = towerWidth a b d := by
  rw [towerWidth_eq,towerWidth_eq,Nat.add_left_comm,← Nat.add_mul,Nat.sub_add_cancel h]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower Uniform
section

/-! # Uniformity of the shifted row selected by a paired request -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open Control GridFlagAux
open SchurControl (carry)
variable {n d i p a b : ℕ} {ts : List Tape}
variable {base band count : ℕ → ℕ}

variable {start : ℕ → ℕ}

/-- Reuse the one-offset printer without changing its gate count or its requested precision. -/
theorem ioTowerLift_uniform {C : ∀ q, Circuit (towerWidth (base q) (band q) (start q))}
    (hb : Fast band) (hc : Fast count) (hs : Fast start) (hle : ∀ q, start q≤count q)
    (hu : Uniform parameters (fun q => towerWidth (base q) (band q) (start q)) C) :
    Uniform parameters (fun q => towerWidth (base q) (band q) (count q))
      (fun q => ioTowerLift (base q) (band q) (hle q) (C q)) := by
  let E := fun q => carry ((count q-start q)*band q) (C q)
  let F := fun q => ioTowerLift (base q) (band q) (hle q) (C q)
  have hh : Uniform parameters _ E :=
    carry_uniform hu (nprod (nat_sub.comp (hc.pair hs)) hb)
  have he : charge parameters F = charge parameters E := by
    funext t
    rw [charge,charge]
    dsimp only [E,F]
    rw [ioTowerLift_length,SchurControl.length]
  obtain ⟨y,hy,h⟩ := (uniform_iff parameters E).mp hh
  apply (uniform_iff parameters F).mpr
  refine ⟨y,he.symm ▸ hy,?_⟩
  intro t
  obtain ⟨ts,hs,ht⟩ := h t
  refine ⟨ts,ioTowerLift_desc (hle t.1) (C t.1) hs,?_⟩
  exact ht.trans (congrArg (fun w => unsigned w ++ ts.flatten)
    (ioTower_width (base t.1) (band t.1) (hle t.1)))

theorem ioTowerAt_fast (hc : Fast count) : Fast (towerAt count) :=
  min_binary TMPair.unpair.snd (nat_sub.comp ((hc.comp TMPair.unpair.fst).pair (fast_const 1)))

theorem ioTowerAt_le (hp : ∀ q, 0<count q) (z : ℕ) :
    towerAt count z+1 ≤ count z.unpair.1 := by
  have ht := hp z.unpair.1
  unfold towerAt
  omega

theorem ioTowerRow_uniform
    {U : ∀ q d, Circuit (towerWidth (base q) (band q) (d+1))}
    (hb : Fast band) (hc : Fast count) (hp : ∀ q, 0<count q)
    (hu : Uniform parameters (fun z : ℕ => towerWidth (base z.unpair.1) (band z.unpair.1)
        (towerAt count z+1)) (fun z => U z.unpair.1 (towerAt count z))) :
    Uniform parameters (fun z : ℕ => towerWidth (base z.unpair.1) (band z.unpair.1)
        (count z.unpair.1))
      (fun z => ioTowerLift (base z.unpair.1) (band z.unpair.1)
        (ioTowerAt_le hp z) (U z.unpair.1 (towerAt count z))) :=
  ioTowerLift_uniform (base:=fun z : ℕ => base z.unpair.1) (hb.comp TMPair.unpair.fst)
    (hc.comp TMPair.unpair.fst) (nplus (ioTowerAt_fast hc) (fast_const 1)) (ioTowerAt_le hp) hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower Range
section

/-! # Flattening the left recursion into the ordered list of lifted levels -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open Control GridFlagAux
open SchurControl (carry)
variable {n d i p a b : ℕ} {ts : List Tape}
variable {base band count : ℕ → ℕ}

def ioTowerLine (a b : ℕ) (U : ∀ i, Circuit (towerWidth a b (i+1))) (d i : ℕ) :
    Circuit (towerWidth a b d) :=
  if hi : i<d then ioTowerLift a b hi (U i) else []

theorem ioTower_pile_eq (a b : ℕ) (U : ∀ i, Circuit (towerWidth a b (i+1))) (d : ℕ) :
    (List.range d).flatMap (ioTowerLine a b U d) = towerPile a b U d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change _ = carry b (towerPile a b U d) ++ U d
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← ih]
    apply congrArg₂ List.append
    · unfold carry place
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro i hi
      have ht := List.mem_range.mp hi
      rw [ioTowerLine,dif_pos (show i<d+1 by omega),ioTowerLine,dif_pos ht]
      exact ioTowerLift_succ ht (U i)
    · rw [ioTowerLine,dif_pos (Nat.lt_succ_self d)]
      exact ioTowerLift_self (U d)

theorem ioTower_budget (a b : ℕ) (U : ∀ i, Circuit (towerWidth a b (i+1))) (d : ℕ)
    (h : ∀ i, i<d → 1≤(U i).length) : d ≤ (towerPile a b U d).length := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    change d+1 ≤ (carry b (towerPile a b U d) ++ U d).length
    rw [List.length_append,SchurControl.length]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h d (by omega))

def ioTowerWindow (a b : ℕ) (U : ∀ i, Circuit (towerWidth a b (i+1)))
    (d : ℕ) (hd : 0<d) (i : ℕ) : Circuit (towerWidth a b d) :=
  ioTowerLift a b (show min i (d-1)+1 ≤ d by omega) (U (min i (d-1)))

theorem ioTowerWindow_eq (a b : ℕ) (U : ∀ i, Circuit (towerWidth a b (i+1))) (d : ℕ) (hd : 0<d) :
    (List.range d).flatMap (ioTowerWindow a b U d hd) = towerPile a b U d := by
  rw [← ioTower_pile_eq]
  apply List.flatMap_congr
  intro i hi
  have ht := List.mem_range.mp hi
  rw [ioTowerLine,dif_pos ht]
  have he (k : ℕ) (hk : k+1≤d) (heq : k=i) :
      ioTowerLift a b hk (U k) = ioTowerLift a b ht (U i) := by
    subst k
    rfl
  exact he _ _ (min_eq_left (by omega))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower
section

/-! # Definition 2.1 uniform generation for all levels of the BCH recursion -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open Control GridFlagAux
open SchurControl (carry)
variable {n d i p a b : ℕ} {ts : List Tape}
variable {base band count : ℕ → ℕ}

/-- Concatenate a uniformly indexed tower. A nonempty row at every level pays for
enumerating the requests, while all added spectator addresses are computed in binary. -/
theorem towerPile_print
    (U : ∀ q d, Circuit (towerWidth (base q) (band q) (d+1)))
    (ha : Fast base) (hb : Fast band) (hc : Fast count) (hp : ∀ q, 0<count q)
    (hl : ∀ q i, i<count q → 1≤(U q i).length)
    (hu : Uniform parameters (fun z : ℕ => towerWidth (base z.unpair.1) (band z.unpair.1)
        (towerAt count z+1)) (fun z => U z.unpair.1 (towerAt count z))) :
    Uniform parameters (fun q => towerWidth (base q) (band q) (count q))
      (fun q => towerPile (base q) (band q) (U q) (count q)) := by
  let D := fun q => ioTowerWindow (base q) (band q) (U q) (count q) (hp q)
  have he : rows D count = fun q => towerPile (base q) (band q) (U q) (count q) := by
    funext q
    exact ioTowerWindow_eq _ _ _ _ (hp q)
  rw [← he]
  apply uniform_range D (towerWidth_fast ha hb hc) hc
  · intro q
    rw [he]
    exact ioTower_budget _ _ _ _ (hl q)
  · exact ioTowerRow_uniform (base:=base) (U:=U) hb hc hp hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Insert
section

/-! # Uniform one-letter BCH insertion on arbitrary valid GT inputs with all ranks traversed -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

theorem rankCircuit_print (hn : Fast n') (hD : Fast D') (ht : Fast t')
    (hp : ∀ q, 0<D' q) :
    Uniform parameters (fun q => rankWidth (n' q) (D' q) (t' q) (D' q))
      (fun q => rankCircuit (n' q) (D' q) (t' q) (D' q)) := by
  have ha := towerBase_fast hn hD ht
  have hb := bandSize_fast hn hD
  have hn' := hn.comp TMPair.unpair.fst
  have hD' := hD.comp TMPair.unpair.fst
  have ht' := ht.comp TMPair.unpair.fst
  have hf := towerPile_print (fun q => shiftFront (n' q) (D' q) (t' q)) ha hb hD hp
    (fun _ _ h => shiftFront_nonempty _ _ h)
    (shiftFront_print hn' hD' ht' (ioTowerAt_fast hD) (ioTowerAt_le hp))
  have hg := towerPile_print (fun q => shiftBack (n' q) (D' q) (t' q)) ha hb hD hp
    (fun _ _ h => shiftBack_nonempty _ _ h)
    (shiftBack_print hn' hD' ht' (ioTowerAt_fast hD) (ioTowerAt_le hp))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_dagger hf) hg

theorem rankCircuit_nonempty (n t : ℕ) (hp : 0<D) :
    1≤(rankCircuit n D t D).length := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [rankCircuit,List.length_append,dagger_cost]
  apply le_trans _ (Nat.le_add_right _ _)
  simp only [towerPile,List.length_append]
  exact (shiftFront_nonempty n t (Nat.lt_succ_self d)).trans (Nat.le_add_left _ _)

theorem insertion_action (hn : k+1≤n) (D t : ℕ) (f : LetterChoices μ D → ℂ) :
    ‖run (rankCircuit n D t D)
        (columnSum (fun x => basisPad _ (startWord n D x)) f) -
      columnSum (realColumn (gtMatrix μ D) (fun r => basisPad _ (finalWord n D r))) f‖ ≤
      D*((2:ℝ)^t)⁻¹ * ‖columnSum (fun x => basisPad (rankWidth n D t D) (startWord n D x)) f‖ := by
  obtain ⟨R,hr,hg,_⟩ := rankCircuit_action n D t D le_rfl
  exact hr _ _ (BlockFlow.weighted f (hg hn))

theorem insertion_cost (n D t : ℕ) : (rankCircuit n D t D).length ≤
    (2*rankBudget)*(D+3)^4*(plannedScale n D t)^2 := by
  apply (rankCircuit_cost _ _ _ _ le_rfl).trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right D 3))).trans
  unfold rankRate
  exact le_of_eq (by ring)

theorem insertion_width (n D t : ℕ) (hp : 0<D) :
    rankWidth n D t D ≤ (rankCoefficient+48)*(D+3)^3*(plannedScale n D t)^2 := by
  have hb := ioRack_area n D (D-1) t (by omega)
  rw [Nat.sub_add_cancel hp] at hb
  have hh := hb.trans (ioArea_lift _ _ _ _)
  rw [rankWidth,towerWidth_eq,towerBase,Nat.add_mul (rankCoefficient) 48,Nat.add_mul]
  unfold rackWidth levelsSize at hh
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Place
section

/-! # Printing an arbitrary uniform letter circuit in the shared stream -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open NandCompiler (zeros left right join_left join_right)
open ShuffleLift (slot slot_ket)
open Control (place place_length pack_left pack_right)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {W m b a : ℕ} {x : Tableaux.Word n D}

def streamAddress (p : ℕ × ℕ × ℕ × ℕ) :=
  streamActive p.1 p.2.1 p.2.2.1 p.2.2.2

theorem streamAddress_fast :
    Fast (fun t : (ℕ × ℕ × ℕ × ℕ) × ℕ => streamAddress t.1 t.2) := by
  have ht := fast_id (α:=(ℕ × ℕ × ℕ × ℕ) × ℕ)
  have hl := ht.fst.fst
  have hb := ht.fst.snd.fst
  have ho := ht.fst.snd.snd.fst
  have hs := ht.fst.snd.snd.snd
  exact A2TM.choose (nat_lt.comp (ht.snd.pair hl)) ht.snd
    (A2TM.choose (nat_lt.comp (ht.snd.pair (nplus hl hb)))
      (nplus ht.snd ho) (nplus hs ht.snd))

theorem stream_place_print {n' D' W' : ℕ → ℕ} {i' : ∀ q, Fin (n' q)}
    {F : ∀ q, Circuit (W' q)}
    (hn : Fast n') (hd : Fast D') (hw : Fast W') (hi : Fast (fun q => (i' q).val))
    (hw' : ∀ q, rackWidth (n' q) (D' q) (D' q) ≤ W' q)
    (hF : Uniform parameters W' F) :
    Uniform parameters (fun q => denseSpan (n' q) (D' q) + W' q)
      (fun q => place (streamLayout (D' q) (i' q) (hw' q)) (F q)) := by
  have hk := binary_k F
  have hs := denseSpan_fast hn hd
  have hb := bits_small.binary.comp hd
  have ht := (TMPlaceCore.fast_unsigned.comp (nplus hs hw)).apply (u:=Prod.fst) hk
  have hp := ((levelsSize_fast hn hd hd).pair (hb.pair ((nprod hb hi).pair hs))).apply
    (u:=Prod.fst) hk
  exact uniform_place (u:=fun q => denseSpan (n' q) (D' q) + W' q)
    (a:=fun q => denseSpan (n' q) (D' q)) hF
    (fun q => streamLayout (D' q) (i' q) (hw' q))
    (fun q => (levelsSize (n' q) (D' q) (D' q), bits (D' q), bits (D' q)*(i' q).val,
      denseSpan (n' q) (D' q))) streamAddress streamAddress_fast
    (fun q j => streamLayout_active _ _ _ j) ht hp

theorem stream_place_run (i : Fin n) (hw : rackWidth n D D ≤ W)
    {X Y : ℕ → ℕ → ℕ} {z z' : Fin n → ℕ} {F : Circuit W}
    (hz : ∀ j, j ≠ i → z j = z' j)
    (he : run F (basisPad W (rackWord n D D X (z i))) =
      basisPad W (rackWord n D D Y (z' i))) :
    run (place (streamLayout D i hw) F)
      (basisPad (denseSpan n D+W) (streamWord n D X z)) =
      basisPad (denseSpan n D+W) (streamWord n D Y z') := by
  rw [← stream_slot i hw X z,← stream_slot i hw Y z',ShuffleLift.slot_run,
    he,streamRest_eq D i hz]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Letters
section

/-! # A single Definition 2.1 generator for the full word traversal over all input positions -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

abbrev letterRoom (n D t : ℕ) := denseSpan n D + rankWidth n D t D

def letterSite (hn : 0<n) (j : ℕ) : Fin n := ⟨min j (n-1),(min_le_right _ _).trans_lt (Nat.sub_lt hn Nat.one_pos)⟩
def letterGate (hn : 0<n) (D t j : ℕ) : Circuit (letterRoom n D t) :=
  place (streamLayout D (letterSite hn j) (rankRack n D t D)) (rankCircuit n D t D)
def lettersThrough (hn : 0<n) (D t k : ℕ) := (List.range k).flatMap (letterGate hn D t)
def letterCircuit (hn : 0<n) (D t : ℕ) := lettersThrough hn D t n

theorem lettersThrough_next (hn : 0<n) (D t k : ℕ) :
    lettersThrough hn D t (k+1) = lettersThrough hn D t k ++ letterGate hn D t k := by
  simp [lettersThrough,List.range_succ]

theorem lettersThrough_length (hn : 0<n) (D t k : ℕ) :
    (lettersThrough hn D t k).length = k*(rankCircuit n D t D).length := by
  induction k with
  | zero => simp [lettersThrough]
  | succ k ih =>
    rw [lettersThrough_next,List.length_append,ih,letterGate,place_length,Nat.succ_mul]

theorem letterCircuit_cost (hn : 0<n) (D t : ℕ) :
    (letterCircuit hn D t).length ≤ n*((2*rankBudget)*(D+3)^4*(plannedScale n D t)^2) := by
  rw [letterCircuit,lettersThrough_length]
  exact Nat.mul_le_mul_left _ (insertion_cost _ _ _)

theorem letterRoom_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') :
    Fast (fun q => letterRoom (n' q) (D' q) (t' q)) :=
  nplus (denseSpan_fast hn hD) (rankWidth_fast hn hD ht hD)

theorem letterCircuit_print (hn : Fast n') (hD : Fast D') (ht : Fast t')
    (hp : ∀ q, 0<D' q) (hq : ∀ q, 0<n' q) :
    Uniform parameters (fun q => letterRoom (n' q) (D' q) (t' q))
      (fun q => letterCircuit (hq q) (D' q) (t' q)) := by
  let f := fun q => letterGate (hq q) (D' q) (t' q)
  have hl (q : ℕ) : n' q ≤ (rows f n' q).length := by
    change n' q ≤ (lettersThrough (hq q) (D' q) (t' q) (n' q)).length
    rw [lettersThrough_length]
    exact Nat.le_mul_of_pos_right _ (rankCircuit_nonempty _ _ (hp q))
  have hx := hn.comp TMPair.unpair.fst
  have hy := hD.comp TMPair.unpair.fst
  have hz := ht.comp TMPair.unpair.fst
  have hi := min_fast.comp (TMPair.unpair.snd.pair (nat_sub.comp (hx.pair (fast_const 1))))
  have hu := stream_place_print (i':=fun z : ℕ => letterSite (hq z.unpair.1) z.unpair.2)
    hx hy (rankWidth_fast hx hy hz hy) hi (fun z => rankRack (n' z.unpair.1) (D' z.unpair.1) (t' z.unpair.1) (D' z.unpair.1))
    (rankCircuit_print hx hy hz (fun z => hp z.unpair.1))
  have hh : Uniform parameters (fun z : ℕ => letterRoom (n' z.unpair.1) (D' z.unpair.1)
      (t' z.unpair.1)) (indexed f) := by
    unfold indexed f letterGate letterRoom
    exact hu
  have hm := uniform_range f (letterRoom_fast hn hD ht) hn hl hh
  unfold rows f at hm
  unfold letterCircuit lettersThrough
  exact hm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Shape Tape
section

/-! # The row written by insertion is the standard tableau row at the inserted letter -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

theorem givenIndex_extra (r : LetterResults μ D) :
    (extra r.1.property).val.1.val = givenIndex r := by
  let a := extra r.1.property
  change a.val.1.val = _
  by_contra h
  have hc : a.val.2.val < lengths r.1.val a.val.1.val := SmallCorner.at_cell a
  rw [givenIndex_spec r,if_neg h] at hc
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp ((SmallCorner.mem_base μ a.val).mpr hc)
  exact SmallFourier.extra_new r.1.property p hp he

def firstLetters (hk : k≤n) (x : Word n D) : Word k D := fun i => x (Fin.castLE hk i)

theorem firstLetters_next (hk : k<n) (x : Word n D) :
    firstLetters hk x = withLetter (x ⟨k,hk⟩) (firstLetters hk.le x) :=
  (withLetter_eq _ _ _).mpr ⟨rfl,rfl⟩

def mixedDigits (P : SYT μ) (x : Word n D) (i : Fin n) :=
  if h : i.val<k then (P.val.symm ⟨i,h⟩).val.1.val else (x i).val

theorem mixed_off (r : LetterResults μ D) (P : SYT μ) (x : Word n D) (hk : k<n) :
    ∀ i : Fin n, i ≠ ⟨k,hk⟩ → mixedDigits P x i = mixedDigits (grow r.1.property P) x i := by
  intro i hi
  have hn : i.val≠k := fun e => hi (Fin.ext e)
  unfold mixedDigits
  by_cases h : i.val<k
  · rw [dif_pos h,dif_pos (Nat.lt_succ_of_lt h)]
    exact (congrArg (fun a => a.val.1.val) (grow_inv r.1.property P ⟨i,h⟩)).symm
  rw [dif_neg h,dif_neg (by omega)]

theorem mixed_from (hk : k<n) (P : SYT μ) (x : Word n D) :
    mixedDigits P x ⟨k,hk⟩ = (x ⟨k,hk⟩).val :=
  dif_neg (Nat.lt_irrefl k)

theorem mixed_to (hk : k<n) (r : LetterResults μ D) (P : SYT μ) (x : Word n D) :
    mixedDigits (grow r.1.property P) x ⟨k,hk⟩ = givenIndex r := by
  rw [mixedDigits,dif_pos (show k<k+1 from Nat.lt_succ_self k)]
  change ((grow r.1.property P).val.symm (Fin.last k)).val.1.val = _
  rw [grow_inv_last,givenIndex_extra]

def processedWord (l : SchurLabel k D) (x : Word n D) : Bits (denseSpan n D) :=
  streamWord n D (gtRows l.2.1) (mixedDigits l.2.2 x)

theorem processed_done (l : SchurLabel n D) (x : Word n D) :
    processedWord l x = denseLabel l := by
  have hd : mixedDigits l.2.2 x = fun i => (SchurCode.position l i).1.val := by
    funext i
    rw [mixedDigits,dif_pos i.isLt]
    rfl
  rw [processedWord,hd]
  rfl

theorem letterSite_here (hn : 0<n) (hk : k<n) : letterSite hn k = ⟨k,hk⟩ :=
  Fin.ext (Nat.min_eq_left (by omega))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Marked Shape
section

/-! # A bijection with the labels after insertion and the physical column recurrence -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

def growLabel (P : SYT μ) (r : LetterResults μ D) : SchurLabel (k+1) D :=
  ⟨r.1.val,r.2,grow r.1.property P⟩

abbrev MarkedShapes (k D : ℕ) := Σ μ : Shape k, SYT μ × LetterResults μ D

def markedShape (q : MarkedShapes k D) := growLabel q.2.1 q.2.2

theorem markedShape_bijective (k D : ℕ) : Function.Bijective (markedShape (k:=k) (D:=D)) := by
  constructor
  · rintro ⟨μ,P,⟨s,h⟩,G⟩ ⟨ν,Q,⟨t,g⟩,H⟩ he
    have e : s=t := congrArg Sigma.fst he
    subst t
    have e' : (G,grow h P) = (H,grow g Q) := eq_of_heq (Sigma.mk.inj he).2
    obtain ⟨hG,hP⟩ := Prod.mk.inj e'
    have hm : μ=ν := (SmallFourier.prefix_grow h P).symm.trans
      ((congrArg (YoungPrefix.shape (Nat.le_succ k)) hP).trans (SmallFourier.prefix_grow g Q))
    subst ν
    obtain rfl := SmallFourier.grow_injective h hP
    subst H
    rfl
  rintro ⟨s,G,T⟩
  refine ⟨⟨_,YoungPrefix.path (Nat.le_succ k) T,⟨s,SmallFourier.pred_cover T⟩,G⟩,?_⟩
  change (⟨s,G,grow (SmallFourier.pred_cover T) (YoungPrefix.path (Nat.le_succ k) T)⟩ :
    SchurLabel (k+1) D) = _
  rw [SmallFourier.grow_preceding]

theorem stream_from (hw : rackWidth n D D ≤ N) (hk : k<n)
    (P : SYT μ) (G : SSYT μ D) (x : Word n D) :
    slot (streamLayout D ⟨k,hk⟩ hw) (streamRest D ⟨k,hk⟩ (mixedDigits P x))
      (basisPad N (startWord n D (G,x ⟨k,hk⟩))) =
    basisPad (denseSpan n D+N) (processedWord ⟨μ,G,P⟩ x) := by
  have he := stream_slot ⟨k,hk⟩ hw (gtRows G) (mixedDigits P x)
  rw [mixed_from] at he
  exact he

theorem stream_to (hw : rackWidth n D D ≤ N) (hk : k<n)
    (P : SYT μ) (r : LetterResults μ D) (x : Word n D) :
    slot (streamLayout D ⟨k,hk⟩ hw) (streamRest D ⟨k,hk⟩ (mixedDigits P x))
      (basisPad N (finalWord n D r)) =
    basisPad (denseSpan n D+N) (processedWord (growLabel P r) x) := by
  have he := stream_slot ⟨k,hk⟩ hw (gtRows r.2) (mixedDigits (grow r.1.property P) x)
  rw [mixed_to] at he
  rw [streamRest_eq D ⟨k,hk⟩ (mixed_off r P x hk)]
  exact he

theorem stream_column {R : BlockFlow N} (hw : rackWidth n D D ≤ N)
    (hr : OnGT n D D R) (hk : k<n) (P : SYT μ) (G : SSYT μ D) (x : Word n D) :
    (R.lane (streamLayout D ⟨k,hk⟩ hw)).step
      (basisPad _ (processedWord ⟨μ,G,P⟩ x))
      (realColumn (gtMatrix μ D) (fun r => basisPad _ (processedWord (growLabel P r) x))
        (G,x ⟨k,hk⟩)) := by
  have hs := BlockFlow.lane_step (streamLayout D ⟨k,hk⟩ hw)
    (streamRest D ⟨k,hk⟩ (mixedDigits P x)) (hr hk (G,x ⟨k,hk⟩))
  rw [stream_from] at hs
  simp only [realColumn,map_sum,map_smul,stream_to] at hs
  exact hs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch State
section

/-! # Coherent reindexing by a common predecessor for the full Schur superposition -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

def wordState (N : ℕ) (hk : k≤n) (x : Word n D) :=
  ∑ l : SchurLabel k D,(amplitude l.2.1 l.2.2 (firstLetters hk x):ℂ) •
    basisPad N (processedWord l x)

theorem wordState_old (N : ℕ) (hk : k≤n) (x : Word n D) :
    wordState N hk x = ∑ μ : Shape k,∑ P : SYT μ,∑ G : SSYT μ D,
      (amplitude G P (firstLetters hk x):ℂ) • basisPad N (processedWord ⟨μ,G,P⟩ x) := by
  rw [wordState,Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type_right _)

theorem wordState_new (N : ℕ) (hk : k<n) (x : Word n D) :
    wordState N hk x = ∑ μ : Shape k,∑ P : SYT μ,∑ r : LetterResults μ D,
      (amplitude r.2 (grow r.1.property P) (firstLetters hk x):ℂ) •
        basisPad N (processedWord (growLabel P r) x) := by
  rw [wordState,← Equiv.sum_comp (Equiv.ofBijective markedShape (markedShape_bijective k D)),
    Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)

theorem wordState_section (N : ℕ) (hk : k<n) (P : SYT μ) (x : Word n D) :
    (∑ r : LetterResults μ D, (amplitude r.2 (grow r.1.property P) (firstLetters hk x):ℂ) •
        basisPad N (processedWord (growLabel P r) x)) =
    ∑ G : SSYT μ D, (amplitude G P (firstLetters hk.le x):ℂ) •
      realColumn (gtMatrix μ D)
        (fun r => basisPad N (processedWord (growLabel P r) x)) (G,x ⟨k,hk⟩) := by
  simp only [firstLetters_next hk,gtMatrix_step,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_smul,realColumn,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm]

theorem wordState_step {R : BlockFlow N} (hw : rackWidth n D D ≤ N)
    (hr : OnGT n D D R) (hk : k<n) (x : Word n D) :
    (R.lane (streamLayout D ⟨k,hk⟩ hw)).step (wordState _ hk.le x) (wordState _ hk x) := by
  rw [wordState_old,wordState_new]
  apply BlockFlow.sum
  intro μ
  apply BlockFlow.sum
  intro P
  rw [wordState_section]
  exact BlockFlow.weighted _ (fun G => stream_column hw hr hk P G x)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Empty
section

/-! # The zero-letter Schur amplitude and its exact wire state -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

theorem empty_word_amplitude {s : Shape 0} (G : SSYT s D) (P : SYT s) (y : Word 0 D) :
    amplitude G P y = 1 := by
  have hp := CanonicalGT.amplitude_pos G P (fun c => Fin.elim0 (P.val c))
  have h := amplitude_product P G G
  rw [Fintype.sum_unique,if_pos rfl] at h
  rw [Subsingleton.elim (Tableaux.letters G) y] at hp
  rw [Subsingleton.elim (default : Word 0 D) y] at h
  nlinarith

theorem empty_word_label (D : ℕ) : ∃ l : SchurLabel 0 D, ∀ l', l'=l := by
  let s : Shape 0 := ⟨∅,rfl,fun _ _ _ hc => (Finset.notMem_empty _ hc).elim⟩
  let e : Cell s ≃ Fin 0 := ⟨fun c => c.val.1,Fin.elim0,
    fun c => Fin.elim0 c.val.1,fun i => Fin.elim0 i⟩
  let P : SYT s := ⟨e,fun {a} => Fin.elim0 (e a)⟩
  let G : SSYT s D := ⟨fun c => Fin.elim0 (e c),fun {a} => Fin.elim0 (e a),
    fun a => Fin.elim0 (e a)⟩
  refine ⟨⟨s,G,P⟩,?_⟩
  rintro ⟨t,H,Q⟩
  have ht : t=s := Subtype.ext (Finset.card_eq_zero.mp t.property.1)
  subst t
  have hh : H=G := Subtype.ext (funext fun c => Fin.elim0 (e c))
  have hq : Q=P := Subtype.ext (Equiv.ext fun c => Fin.elim0 (e c))
  rw [hh,hq]

theorem wordState_zero (N : ℕ) (x : Word n D) :
    wordState N (Nat.zero_le n) x =
      basisPad N (streamWord n D 0 (fun i => (x i).val)) := by
  obtain ⟨l,hl⟩ := empty_word_label D
  have hX : gtRows l.2.1 = 0 := by
    funext m r
    exact Nat.eq_zero_of_le_zero ((rowExtent_le (Tableaux.gt_lower _ m) r).trans
      (SmallCorner.length_le _ _))
  have hz : mixedDigits l.2.2 x = fun i => (x i).val :=
    funext fun _ => dif_neg (Nat.not_lt_zero _)
  rw [wordState,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)
    (fun l' _ hn => (hn (hl l')).elim),empty_word_amplitude,Complex.ofReal_one,one_smul,
    processedWord,hX,hz]

theorem wordState_done (N : ℕ) (x : Word n D) :
    wordState N (Nat.le_refl n) x =
      ∑ l : SchurLabel n D,(amplitude l.2.1 l.2.2 x:ℂ) • basisPad N (denseLabel l) := by
  simp only [wordState,processed_done]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Traversal
section

/-! # The n-letter BCH circuit approximates the canonical positive GT matrix on the entire input space -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

def youngTable (n D : ℕ) : Matrix (SchurLabel n D) (Word n D) ℝ :=
  Matrix.of fun l x => amplitude l.2.1 l.2.2 x

theorem traversal_action (hn : 0<n) (D t : ℕ) (hk : k≤n) :
    ∃ R : BlockFlow (letterRoom n D t),
      R.Implements (lettersThrough hn D t k) (k*(D*((2:ℝ)^t)⁻¹)) ∧
      ∀ x : Word n D, R.step (basisPad _ (streamWord n D 0 (fun i => (x i).val)))
        (wordState _ hk x) := by
  induction k with
  | zero =>
    refine ⟨BlockFlow.strict [],?_,?_⟩
    · rw [Nat.cast_zero,zero_mul]
      exact BlockFlow.strict_ok _
    intro x
    rw [wordState_zero]
    rfl
  | succ k ih =>
    obtain ⟨R,hR,hr⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨T,hT,ht,_⟩ := rankCircuit_action n D t D le_rfl
    let e := streamLayout D ⟨k,hk⟩ (rankRack n D t D)
    refine ⟨R.joinStep (T.lane e),?_,?_⟩
    · rw [lettersThrough_next,letterGate,letterSite_here hn hk,Nat.cast_succ,add_mul,one_mul]
      exact hR.append (hT.lane (by positivity) e)
    intro x
    exact ⟨_,hr x,wordState_step (rankRack n D t D) ht hk x⟩

theorem letterCircuit_action (hn : 0<n) (D t : ℕ) :
    ∃ R : BlockFlow (letterRoom n D t),
      R.Implements (letterCircuit hn D t) (n*(D*((2:ℝ)^t)⁻¹)) ∧
      ∀ x : Word n D, R.step (basisPad _ (streamWord n D 0 (fun i => (x i).val)))
        (realColumn (youngTable n D) (fun l => basisPad _ (denseLabel l)) x) := by
  obtain ⟨R,hr,hx⟩ := traversal_action hn D t (Nat.le_refl n)
  refine ⟨R,hr,?_⟩
  intro x
  have he := hx x
  rw [wordState_done] at he
  exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Dense Schur
section

/-! # Physical Schur transform with compact labels, including input and output conversions -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

def denseSchurWidth (n D t : ℕ) := denseInWidth n D + letterRoom n D t + denseOutWidth n D

theorem denseFitLeft (n D t : ℕ) : denseInWidth n D ≤ denseSchurWidth n D t :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
theorem denseFitMid (n D t : ℕ) : letterRoom n D t ≤ denseSchurWidth n D t :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
theorem denseFitRight (n D t : ℕ) : denseOutWidth n D ≤ denseSchurWidth n D t :=
  Nat.le_add_left _ _
theorem denseSchurFit (n D t : ℕ) : SchurCode.wires n D ≤ denseSchurWidth n D t :=
  (denseInIn _ _).trans (denseFitLeft _ _ _)

def denseSchur (hn : 0<n) (D t : ℕ) : Circuit (denseSchurWidth n D t) :=
  widen (denseFitLeft n D t) (denseIn n D) ++
  widen (denseFitMid n D t) (letterCircuit hn D t) ++
  dagger (widen (denseFitRight n D t) (dagger (denseOut n D)))

theorem widen_padded {F : Circuit m} {x : Bits a} {y : Bits b}
    (hw : m≤N) (ha : a≤m) (hb : b≤m) (h : run F (basisPad m x) = basisPad m y) :
    run (widen hw F) (basisPad N x) = basisPad N y := by
  rw [basisPad_eq ha,basisPad_eq hb] at h
  rw [basisPad_eq (ha.trans hw),basisPad_eq (hb.trans hw)]
  exact widen_action hw ha hb _ _ h

def SchurColumns (n D : ℕ) (R : BlockFlow N) : Prop :=
  ∀ x : Word n D, R.step (basisPad N (SchurCode.input x))
    (realColumn (youngTable n D) (fun l => basisPad N (SchurCode.output l)) x)

theorem denseSchur_action (hd : 2≤D) (hu : D≤n) (t : ℕ) :
    ∃ R : BlockFlow (denseSchurWidth n D t),
      R.Implements (denseSchur (by omega : 0<n) D t) (n*(D*((2:ℝ)^t)⁻¹)) ∧
      SchurColumns n D R := by
  obtain ⟨R,hR,hx⟩ := letterCircuit_action (by omega : 0<n) D t
  let A := widen (denseFitLeft n D t) (denseIn n D)
  let B := widen (denseFitRight n D t) (dagger (denseOut n D))
  refine ⟨_,(hR.lift (denseFitMid n D t)).convert A B,?_⟩
  intro x
  have hw : denseSpan n D ≤ letterRoom n D t := Nat.le_add_right _ _
  have hp := BlockFlow.lift_column (denseFitMid n D t) hw hw (youngTable n D) x (hx x)
  exact BlockFlow.convert_column (youngTable n D) x
    (widen_padded (denseFitLeft n D t) (denseInIn n D) (denseInOut n D) (denseIn_run hd hu x))
    (fun l => widen_padded (denseFitRight n D t) (denseOutOut n D) (denseOutIn n D)
      (denseOut_reverse hd hu l)) hp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Dense Cost
section

/-! # Small-alphabet size bound and uniform binary description -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

theorem denseSchurWidth_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') :
    Fast (fun q => denseSchurWidth (n' q) (D' q) (t' q)) :=
  nplus (nplus (denseInWidth_fast hn hD) (letterRoom_fast hn hD ht))
    (denseOutWidth_fast hn hD)

theorem denseSchur_print (hn : Fast n') (hD : Fast D') (ht : Fast t')
    (hd : ∀ q, 2≤D' q) (hu : ∀ q, D' q≤n' q) :
    Uniform parameters (fun q => denseSchurWidth (n' q) (D' q) (t' q))
      (fun q => denseSchur (show 0<n' q by have := hd q;have := hu q;omega)
        (D' q) (t' q)) := by
  have hw := denseSchurWidth_fast hn hD ht
  have hi := widen_uniform (denseIn_print hn hD hd hu) hw (fun _ => denseFitLeft _ _ _)
  have ho := widen_uniform (denseOut_reverse_print hn hD hd hu) hw (fun _ => denseFitRight _ _ _)
  have hm := widen_uniform (letterCircuit_print hn hD ht (fun q => by have := hd q;omega)
    (fun q => by have := hd q;have := hu q;omega)) hw (fun _ => denseFitMid _ _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hi hm) (TMAdjoint.uniform_dagger ho)

def denseFactor := 1000110 + 2*rankBudget

theorem denseSchur_cost (hd : 2≤D) (hu : D≤n) (t : ℕ) :
    (denseSchur (show 0<n by omega) D t).length ≤
      denseFactor*n*(D+3)^4*(plannedScale n D t)^5 := by
  simp only [denseSchur,List.length_append,dagger_cost,widen_length]
  have hL : bits n+1≤plannedScale n D t := by unfold plannedScale;omega
  have hE := Nat.pow_le_pow_left hL 5
  have hp := Nat.pow_le_pow_right (show 0<plannedScale n D t from by omega)
    (show 2≤(5:ℕ) by omega)
  have hi := (denseIn_bound hd hu).1.trans (Nat.mul_le_mul_left _ hE)
  have hm := (letterCircuit_cost (by omega : 0<n) D t).trans
    (Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ hp))
  have ho := (denseOut_bound hd hu).1.trans (Nat.mul_le_mul_left _ hE)
  exact (Nat.add_le_add (Nat.add_le_add hi hm) ho).trans_eq (by unfold denseFactor;ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Schur Flow
section

/-! # Block-flow semantics for arbitrary Schur inputs and coherent alphabet compression -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

theorem SchurColumns.lift {R : BlockFlow m} (hr : SchurColumns n D R)
    (h : m≤N) (hw : wires n D ≤ m) : SchurColumns n D (R.lift h) := by
  intro x
  exact BlockFlow.lift_column h hw hw _ x (hr x)

theorem SchurColumns.valid {R : BlockFlow N} (hr : SchurColumns n D R)
    (h : wires n D ≤ N) {u v : Space (wires n D)}
    (hu : (schur Main.data n D).valid u v) :
    R.step (ReachPad h u) (ReachPad h v) := by
  obtain ⟨f,rfl,rfl⟩ := packet_valid_expand hu
  have hs := BlockFlow.weighted f hr
  simp only [basisPad_eq h,realColumn] at hs
  simp only [map_sum,map_smul,columnSchur]
  exact hs

theorem SchurColumns.clean {R : BlockFlow (wires n D + m)} {C : Circuit (wires n D + m)}
    (hr : SchurColumns n D R) (hc : R.Implements C δ)
    {u v : Space (wires n D)} (hu : (schur Main.data n D).valid u v) (hn : ‖u‖=1) :
    ‖run C (Model.clean _ m u) - Model.clean _ m v‖ ≤ δ := by
  have he := hc _ _ (hr.valid (Nat.le_add_right _ _) hu)
  rw [LinearIsometry.norm_map,hn,mul_one,ReachPad_add] at he
  exact he

theorem packet_padded (hw : wires n (min n D) ≤ N) (x : Word n D) :
    realColumn (youngTable n D) (fun l => basisPad (width (Ledger n D)+N) (physicalLabel l)) x =
    realColumn (youngTable n (min n D))
      (fun j => basisPad (width (Ledger n D)+N)
        (join (ledgerBits (wordPacket x).1) (output j))) (wordPacket x).2 := by
  have he := packet_basis_action x
  simp only [RectShift.front,columnSchur,map_sum,map_smul,slot_ket,pack_turn] at he
  have hh := congrArg (ReachPad (Nat.add_le_add_left hw (width (Ledger n D)))) he
  simp only [map_sum,map_smul] at hh
  simp only [realColumn,basisPad_eq (Nat.add_le_add_left hw (width (Ledger n D)))]
  exact hh

def PacketColumns (n D : ℕ) (R : BlockFlow N) : Prop :=
  ∀ x : Word n D, R.step (basisPad N (physicalWord x))
    (realColumn (youngTable n D) (fun l => basisPad N (physicalLabel l)) x)

theorem SchurColumns.packet {R : BlockFlow N} (hr : SchurColumns n (min n D) R)
    (hw : wires n (min n D) ≤ N) : PacketColumns n D (R.beside (width (Ledger n D))) := by
  intro x
  rw [packet_padded hw]
  exact BlockFlow.beside_column (ledgerBits (wordPacket x).1) _ _ (hr (wordPacket x).2)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Accuracy
section

/-! # Dyadic precision selection and error allocation in a single binary program -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

def insertionDepth (n D q : ℕ) := bits n + bits D + bits q

theorem insertionDepth_fast (hn : Fast n') (hD : Fast D') (hq : Fast q') :
    Fast (fun z => insertionDepth (n' z) (D' z) (q' z)) :=
  nplus (nplus (bits_small.binary.comp hn) (bits_small.binary.comp hD))
    (bits_small.binary.comp hq)

theorem depth_error (n D : ℕ) (hq : 0<q) :
    (n:ℝ)*(D*((2:ℝ)^insertionDepth n D q)⁻¹) ≤ 1/(q:ℝ) := by
  have ht : n*D*q ≤ (2:ℕ)^insertionDepth n D q := by
    rw [insertionDepth,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (prefix_digits n).le (prefix_digits D).le)
      (prefix_digits q).le
  have he : (n:ℝ)*D*q ≤ (2:ℝ)^insertionDepth n D q := by exact_mod_cast ht
  rw [le_div_iff₀ (by positivity),← mul_assoc, mul_right_comm,← div_eq_mul_inv,
    div_le_iff₀ (by positivity), one_mul]
  exact he

def precisionSize (n q : ℕ) := bits n + bits q + 1

theorem depth_digits (hu : D≤n) (q : ℕ) :
    plannedScale n D (insertionDepth n D q) ≤ 5*precisionSize n q := by
  have h : bits D ≤ bits n := Nat.clog_mono_right 2 (Nat.succ_le_succ hu)
  unfold plannedScale insertionDepth precisionSize
  omega

theorem precisionSize_log (hn : 2≤n) (hq : 10≤q) :
    (precisionSize n q:ℝ) ≤ (8/Real.log 2)*Real.log (2*(n:ℝ)*q) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (10:ℝ) ≤ q := by exact_mod_cast hq
  have ha := prefix_bits_log hn
  have hb := prefix_bits_log (show 2≤q by omega)
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (show (n:ℝ)≤2*n*(q:ℝ) by nlinarith))
      (show 0≤4/Real.log 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (show (q:ℝ)≤2*n*(q:ℝ) by nlinarith))
      (show 0≤4/Real.log 2 by positivity)
  rw [precisionSize,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  rw [show (8:ℝ)/Real.log 2 = 4/Real.log 2+4/Real.log 2 by ring,add_mul]
  linarith only [ha,hb,h₁,h₂]

theorem precisionSize_pos (n q : ℕ) : 1≤precisionSize n q := Nat.succ_pos _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Core
section

/-! # All alphabet sizes with a shared small-alphabet circuit and the occupied-symbol ledger -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

def vacantShape : Shape 0 := ⟨∅,rfl,fun _ _ _ hc => (Finset.notMem_empty _ hc).elim⟩

abbrev bchCoreWidth (n D q : ℕ) :=
  width (Ledger n D) + denseSchurWidth n (min n D) (insertionDepth n (min n D) q)

def bchCore (hn : 0<n) (D q : ℕ) : Circuit (bchCoreWidth n D q) :=
  carry (width (Ledger n D)) (denseSchur hn (min n D) (insertionDepth n (min n D) q))

theorem bchCore_fit (n D q : ℕ) :
    width (Ledger n D) + wires n (min n D) ≤ bchCoreWidth n D q :=
  Nat.add_le_add_left (denseSchurFit _ _ _) _

theorem bchCore_action (hn : 2≤n) (hd : 2≤D) (hq : 0<q) :
    ∃ R : BlockFlow (bchCoreWidth n D q),
      R.Implements (bchCore (by omega : 0<n) D q) (1/(q:ℝ)) ∧ PacketColumns n D R := by
  obtain ⟨R,hr,hc⟩ := denseSchur_action (μ:=vacantShape) (θ:=vacantShape) (show 2≤min n D by omega)
    (min_le_left n D) (insertionDepth n (min n D) q)
  exact ⟨_,(hr.mono (depth_error n (min n D) hq)).beside (by positivity) _,
    hc.packet (denseSchurFit _ _ _)⟩

theorem bchCoreWidth_fast (hn : Fast n') (hD : Fast D') (hq : Fast q') :
    Fast (fun z => bchCoreWidth (n' z) (D' z) (q' z)) :=
  nplus (ledgerWidth_fast hn hD) (denseSchurWidth_fast hn (min_binary hn hD)
    (insertionDepth_fast hn (min_binary hn hD) hq))

theorem bchCore_print (hn : Fast n') (hD : Fast D') (hq : Fast q')
    (hp : ∀ z, 2≤n' z) (hd : ∀ z, 2≤D' z) :
    Uniform parameters (fun z => bchCoreWidth (n' z) (D' z) (q' z))
      (fun z => bchCore (show 0<n' z by have := hp z;omega) (D' z) (q' z)) :=
  carry_uniform (denseSchur_print (μ:=vacantShape) (θ:=vacantShape) hn (min_binary hn hD)
    (insertionDepth_fast hn (min_binary hn hD) hq)
    (fun z => le_min (hp z) (hd z)) (fun _ => min_le_left _ _)) (ledgerWidth_fast hn hD)

def bchUnit (n D : ℕ) := n*(min n D+3)^4*(bits n+bits D+1)
def bchRate (C n D q p : ℕ) := C*bchUnit n D*(precisionSize n q)^p
def coreFactor := denseFactor*5^5

theorem bchCore_cost (hn : 2≤n) (hd : 2≤D) (q : ℕ) :
    (bchCore (show 0<n by omega) D q).length ≤ bchRate coreFactor n D q 5 := by
  rw [bchCore,SchurControl.length]
  have he := (denseSchur_cost (μ:=vacantShape) (θ:=vacantShape) (le_min hn hd) (min_le_left n D)
    (insertionDepth n (min n D) q)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (depth_digits (min_le_left n D) q) 5))
  have hu : n*(min n D+3)^4 ≤ bchUnit n D := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply he.trans
  unfold bchRate coreFactor
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
  exact le_of_eq (by ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Ports
section

/-! # Compact output labels with the same address and standard tableau registers -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel)
open NandCompiler (ket join)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols)
variable {n d D z N : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

abbrev packetOutSpan (n d : ℕ) := width (Ledger n d) + wires n (min n d)

/-- Letter fields in a compact label at an arbitrary offset. -/
def packetOutSymbols (z n d : ℕ) :=
  placeBank (bits n+bits n) (wordAt z (gridRecordWidth n d))

theorem packetOutSymbols_safe (z n d : ℕ) :
    Available (z+wires n d) n (bits d) (packetOutSymbols z n d) := by
  intro i hi
  exact (split_safe (w:=bits n+bits n) (d:=bits d)
    (wordAt_before z n (gridRecordWidth n d) i hi)).2.weaken
    (show z+compactCellsSize n d≤z+(compactCellsSize n d+pathSpan n) by omega)

theorem packetOutSymbols_read {m : SchurLabel n d} (hx : AtBits v z (output m)) :
    storesLetters v (packetOutSymbols z n d) (tableauSymbols m.2.1) := by
  rw [compact_parts] at hx
  have hs := (at_join.mp hx).1
  intro i
  exact (reads_word (fin_numbered (symbols (tableau m) i))).mp (read_parts (packed_at hs i)).2

/-- Copy the row and column fields verbatim and replace just the letter. -/
def packetOutCell (z n D : ℕ) (A : DataBank) (i : ℕ) :=
  joinAt (bits n+bits n) (wordAt z (gridRecordWidth n D) i) (A i)

def packetOutWrite (z n D d : ℕ) (A : DataBank) :=
  joinAt (compactCellsSize n d) (interleave (gridRecordWidth n d) (packetOutCell z n D A))
    (fun j => z+compactCellsSize n D+j)

theorem packetOutWrite_safe (hz : z+wires n D ≤ N) (ha : Available N n (bits d) A) :
    Accepts N (wires n d) (packetOutWrite z n D d A) := by
  change z+(compactCellsSize n D+pathSpan n)≤N at hz
  apply join_safe _ ((seq_at (z+compactCellsSize n D) (pathSpan n)).weaken (by omega))
  apply interleave_safe
  intro i hi
  exact join_safe ((split_safe (w:=bits n+bits n) (d:=bits D)
    (wordAt_before z n (gridRecordWidth n D) i hi)).1.weaken
      (show z+compactCellsSize n D≤N by omega)) (ha i hi)

theorem packetOutWrite_read {m : SchurLabel n D} {k : SchurLabel n d}
    (hs : standardIn m = standardIn k)
    (hc : ∀ i, (rawLabel m i).1 = (rawLabel k i).1)
    (hx : AtBits v z (output m)) (ha : storesLetters v A (tableauSymbols k.2.1)) :
    Reads v (packetOutWrite z n D d A) (output k) := by
  rw [compact_parts] at hx ⊢
  obtain ⟨hm,ht⟩ := at_join.mp hx
  rw [hs] at ht
  refine Reads.joined ?_ (reads_at ht)
  refine reads_packed (x:=cellInput (tableau k)) (Z:=packetOutCell z n D A) ?_
  intro i
  have h : Reads v (wordAt z (gridRecordWidth n D) i.val) (code (rawLabel m i).1) :=
    (read_parts (packed_at hm i)).1
  rw [hc] at h
  exact h.paired ((reads_word (fin_numbered (symbols (tableau k) i))).mpr (ha i))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Gather
section

/-! # Recovering the occupied alphabet for an uncompressed Schur label -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel)
open NandCompiler (ket join)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols)
variable {n d D z N : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

def packetOutGatherPorts (n d : ℕ) :=
  joinAt (width (Ledger n d))
    (ledgerPort d (ledgerGatherFlag (wires n d) n d) (ledgerGatherBank (wires n d) n d))
    (packetOutWrite 0 n d (min n d)
      (ledgerRank (wires n d) n d (packetOutSymbols 0 n d)))

theorem packetOutSource (n d : ℕ) :
    Available (wires n d) n (bits d) (packetOutSymbols 0 n d) :=
  lift_bank (packetOutSymbols_safe 0 n d) (Nat.zero_add _).le

theorem packetOutGather_ready (n d : ℕ) :
    Accepts (wires n d + ledgerGatherSize n d) (packetOutSpan n d)
      (packetOutGatherPorts n d) := by
  obtain ⟨ha,hb,hc⟩ := ledgerGather_before (packetOutSource n d)
  exact join_safe (ledgerPort_safe hb hc) (packetOutWrite_safe (D:=d) (by omega)
    (shrink_bank ha (rank_narrow n d)))

theorem packetOutWires_pos (hn : 2≤n) (hd : 2≤d) : 0<wires n d :=
  Nat.add_pos_left (compactCellsPos hn hd) _

def packetOutGather (hn : 2≤n) (hd : 2≤d) : BinaryMap (wires n d) (packetOutSpan n d) where
  count := ledgerGatherSize n d
  rows := ledgerGatherRows (wires n d) n d (packetOutSymbols 0 n d)
  out := packetOutGatherPorts n d
  pos := Nat.add_pos_right _ (packetOutWires_pos hn (le_min hn hd))
  safe := ledgerGather_safe (packetOutSource _ _)
  ready := packetOutGather_ready _ _

theorem packetOutGather_action (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    ComputesBits (packetOutGather hn hd) (output m) (physicalLabel m) := by
  intro v hv hs
  obtain ⟨hh,hl⟩ := ledgerGather_action (n:=wires n d) (packetOutSymbols_read hv) hs
  have hr : storesLetters v (ledgerRank (wires n d) n d (packetOutSymbols 0 n d))
      (tableauSymbols (rankLabel m).2.1) := rank_crop hh
  exact (ledger_write hl).joined (packetOutWrite_read (k:=rankLabel m) rfl (fun _ => rfl) hv hr)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Scatter
section

/-! # Restoring original letters from their occupied ranks -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel)
open NandCompiler (ket join)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols)
variable {n d D z N : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

def packetOutRank (n d : ℕ) :=
  highBank (packetOutSpan n d) (bits (min n d))
    (packetOutSymbols (width (Ledger n d)) n (min n d))

theorem packetOutRank_ready (n d : ℕ) :
    Available (packetOutSpan n d+2) n (bits (n+1)) (packetOutRank n d) :=
  highBank_safe (Nat.lt_add_of_pos_right (by decide))
    (lift_bank (packetOutSymbols_safe (width (Ledger n d)) n (min n d)) (Nat.le_add_right _ _)) _

theorem packetOutRank_read {m : SchurLabel n d} (hz : FixedPair v (packetOutSpan n d))
    (hx : AtBits v (width (Ledger n d)) (output (rankLabel m))) :
    WordBank v (packetOutRank n d) (LabelRank.rank (tableauSymbols m.2.1)) :=
  fun i => zeroPad_read hz (packetOutSymbols_read hx i)
    ((rankedWord (tableauSymbols m.2.1) i).isLt.trans_le (Nat.le_pow_clog (by decide) _)) _

def packetOutScatterPorts (n d : ℕ) :=
  packetOutWrite (width (Ledger n d)) n (min n d) d (ledgerScatterBank (packetOutSpan n d+2) n d)

theorem packetOutScatter_ready (n d : ℕ) :
    Accepts (packetOutSpan n d + (2+ledgerScatterSize n d)) (wires n d)
      (packetOutScatterPorts n d) := by
  rw [← Nat.add_assoc]
  exact packetOutWrite_safe (D:=min n d) (z:=width (Ledger n d))
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (ledgerScatter_before _ _ _)

def packetOutScatter (hn : 2≤n) (hd : 2≤d) : BinaryMap (packetOutSpan n d) (wires n d) where
  count := 2+ledgerScatterSize n d
  rows := concatAt 2 firstPair (ledgerScatterRows (packetOutSpan n d+2) n d
    (ledgerPayloadAt 0 d) (packetOutRank n d))
  out := packetOutScatterPorts n d
  pos := packetOutWires_pos hn hd
  safe := concat_safe (firstPair_safe _) (ledgerScatter_safe
    (lift_bank (ledgerPayload_before 0 n d) (by unfold packetOutSpan; omega))
    (packetOutRank_ready n d))
  ready := packetOutScatter_ready _ _

theorem packetOutScatter_action (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    ComputesBits (packetOutScatter hn hd) (physicalLabel m) (output m) := by
  intro v hv hs
  obtain ⟨hl,hx⟩ := at_join.mp hv
  rw [Nat.zero_add] at hx
  dsimp only [packetOutScatter] at hs
  obtain ⟨hz,he⟩ := concat_run hs
  have ht := ledgerScatter_action (n:=packetOutSpan n d+2)
    (ledger_read (y:=tableauSymbols m.2.1) hl) (packetOutRank_read (m:=m) (firstPair_run hz) hx) he
  exact packetOutWrite_read (m:=rankLabel m) (k:=m) rfl (fun _ => rfl) hx ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Ports TM
section

/-! # Binary addresses for Schur labels and rank lookups -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel)
open NandCompiler (ket join)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols)
variable {n d D z N : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

theorem packetOutRecord_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => gridRecordWidth (f q) (g q)) :=
  nplus (nplus (index_fast.comp hf) (index_fast.comp hf)) (index_fast.comp hg)

theorem packetOutWires_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => wires (f q) (g q)) :=
  nplus (compactCellsSize_fast hf hg) (pathSpan_fast.comp hf)

theorem packetOutSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => packetOutSpan (f q) (g q)) :=
  nplus (ledgerWidth_fast hf hg) (packetOutWires_fast hf (min_binary hf hg))

theorem packetOutSymbols_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => packetOutSymbols (l q) (f q) (g q)) :=
  fun {_} hi {_} hj => placeBank_fast (nplus (index_fast.comp hf) (index_fast.comp hf))
    (wordAt_fast hl (packetOutRecord_fast hf hg)) hi hj

theorem packetOutRank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => packetOutRank (f q) (g q)) :=
  fun {_} hi {_} hj => highBank_fast (packetOutSpan_fast hf hg)
    (index_fast.comp (min_binary hf hg))
    (packetOutSymbols_fast (ledgerWidth_fast hf hg) hf (min_binary hf hg)) hi hj

theorem packetOutWrite_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hS : BinaryBank S) :
    TableBits (fun q => packetOutWrite (l q) (f q) (e q) (g q) (S q)) := by
  intro i hi
  apply joinAt_fast (B:=fun q j => l q + compactCellsSize (f q) (e q) + j)
    (compactCellsSize_fast hf hg) _
    (fun {_} hj => nplus (nplus hl (compactCellsSize_fast hf he)) hj) hi
  intro k hk
  apply interleave_fast (packetOutRecord_fast hf hg) _ hk
  intro r hr j hj
  exact joinAt_fast (nplus (index_fast.comp hf) (index_fast.comp hf))
    (wordAt_fast hl (packetOutRecord_fast hf he) hr) (hS hr) hj

theorem packetOutGatherPorts_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => packetOutGatherPorts (f q) (g q)) := by
  have hw := packetOutWires_fast hf hg
  intro i hi
  exact joinAt_fast (ledgerWidth_fast hf hg)
    (ledgerPort_fast hg (ledgerGatherFlag_fast hw hf hg) (ledgerGatherBank_fast hw hf hg))
    (packetOutWrite_fast (fast_const 0) hf hg (min_binary hf hg)
      (ledgerRank_fast hw hf hg (packetOutSymbols_fast (fast_const 0) hf hg))) hi

theorem packetOutScatterPorts_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => packetOutScatterPorts (f q) (g q)) :=
  fun {_} hi => packetOutWrite_fast (ledgerWidth_fast hf hg) hf (min_binary hf hg) hg
    (ledgerScatterBank_fast (nplus (packetOutSpan_fast hf hg) (fast_const 2)) hf hg) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Circuit
section

/-! # A clean reversible output circuit from the occupied packet to SchurCode.output -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel)
open NandCompiler (ket join)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols)
variable {n d D z N : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

def packetOutWidth (n d : ℕ) :=
  packetOutSpan n d + wires n d + (2+ledgerScatterSize n d) + ledgerGatherSize n d + 3

def packetOutBody (hn : 2≤n) (hd : 2≤d) : Circuit (packetOutWidth n d) :=
  codec (packetOutScatter hn hd) (packetOutGather hn hd)

/-- The occupied label is the input. The reverse map gathers ranks for clean uncomputation. -/
def packetOut (n d : ℕ) : Circuit (packetOutWidth n d) :=
  if h : 2≤n ∧ 2≤d then packetOutBody h.1 h.2 else []

theorem packetOut_eq (hn : 2≤n) (hd : 2≤d) : packetOut n d = packetOutBody hn hd := by
  rw [packetOut,dif_pos ⟨hn,hd⟩]

theorem packetOutIn (n d : ℕ) :
    width (Ledger n d) + wires n (min n d) ≤ packetOutWidth n d := by
  unfold packetOutWidth packetOutSpan
  omega

theorem packetOutOut (n d : ℕ) : wires n d ≤ packetOutWidth n d := by
  unfold packetOutWidth
  omega

theorem packetOut_transport (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    basisTransport (packetOut n d) (packetOutIn n d) (packetOutOut n d)
      (physicalLabel m) (output m) := by
  rw [packetOut_eq hn hd]
  exact codec_run (packetOutScatter_action hn hd m) (packetOutGather_action hn hd m)

theorem packetOut_run (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (packetOut n d) (basisPad (packetOutWidth n d) (physicalLabel m)) =
      basisPad (packetOutWidth n d) (output m) := by
  rw [basisPad_eq (packetOutIn n d),basisPad_eq (packetOutOut n d)]
  exact packetOut_transport hn hd m

theorem packetOut_reverse (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (dagger (packetOut n d)) (basisPad (packetOutWidth n d) (output m)) =
      basisPad (packetOutWidth n d) (physicalLabel m) :=
  undo_action (packetOut_run hn hd m)

theorem packetOutWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => packetOutWidth (f q) (g q)) :=
  nplus (nplus (nplus (nplus (packetOutSpan_fast hf hg) (packetOutWires_fast hf hg))
    (nplus (fast_const 2) (ledgerScatterSize_fast hf hg))) (ledgerGatherSize_fast hf hg))
    (fast_const 3)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Print
section

/-! # Definition 2.1 uniform generation of both output conversions -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel)
open NandCompiler (ket join)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols)
variable {n d D z N : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

theorem packetOutGather_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => packetOutGather (hn q) (hd q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hu := hg.comp TMPair.unpair.fst
  refine ⟨ledgerGatherSize_fast hf hg,?_,fun {_} hi => packetOutGatherPorts_fast ht hu hi⟩
  intro i hi
  exact ledgerGatherRows_fast (packetOutWires_fast ht hu) ht hu
    (packetOutSymbols_fast (fast_const 0) ht hu) hi

theorem packetOutScatter_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => packetOutScatter (hn q) (hd q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hu := hg.comp TMPair.unpair.fst
  have hb := nplus (packetOutSpan_fast ht hu) (fast_const 2)
  refine ⟨nplus (fast_const 2) (ledgerScatterSize_fast hf hg),?_,
    fun {_} hi => packetOutScatterPorts_fast ht hu hi⟩
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast
    (ledgerScatterRows_fast hb ht hu (ledgerPayloadAt_fast (fast_const 0) hu)
      (packetOutRank_fast ht hu)) hi

theorem packetOut_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => packetOutWidth (f q) (g q))
      (fun q => packetOut (f q) (g q)) := by
  have he : (fun q => packetOut (f q) (g q)) = (fun q => packetOutBody (hn q) (hd q)) :=
    funext fun q => packetOut_eq (hn q) (hd q)
  rw [he]
  exact codec_print (packetOutSpan_fast hf hg) (packetOutWires_fast hf hg)
    (packetOutScatter_print hf hg hn hd) (packetOutGather_print hf hg hn hd)

theorem packetOut_reverse_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => packetOutWidth (f q) (g q))
      (fun q => dagger (packetOut (f q) (g q))) :=
  TMAdjoint.uniform_dagger (packetOut_print hf hg hn hd)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Input
section

/-! # Explicit uniform packet input costs with two logarithmic sorting factors -/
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
open SmallCycleControl (bits)
open Tableaux (Word)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N : ℕ} {f g : ℕ → ℕ}

theorem packetIn_ledger_bound (hn : 2≤n) (hd : 2≤d) :
    (ledgerMachine hn hd).length ≤ 13865*packetInScale n d ∧
      ledgerSpace n d ≤ 1160*packetInScale n d := by
  have he : (ledgerMachine hn hd).length ≤
      12*(ledgerGatherSize n d + (2+ledgerScatterSize n d)) + digitLength n d +
        2*rankedLength n d :=
    codec_fee (ledgerTo hn hd) (ledgerFrom hn hd)
  obtain ⟨ha,hb,hc,_,_⟩ := packetInHardware n d
  have hu := packetInBody_bound hn d
  constructor
  · omega
  · unfold ledgerSpace
    omega

theorem packetIn_sharp (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length ≤ 13865*packetInScale n d ∧
      packetInWidth n d ≤ 1171*packetInScale n d := by
  obtain ⟨hl,hw⟩ := packetIn_ledger_bound hn hd
  obtain ⟨_,_,_,ha,hb⟩ := packetInHardware n d
  rw [packetIn_length hn hd]
  refine ⟨hl,?_⟩
  unfold packetInWidth
  omega

theorem packetIn_bound_sharp (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 ∧
      packetInWidth n d ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 := by
  obtain ⟨hl,hw⟩ := packetIn_sharp hn hd
  rw [show 14000*n*(bits d+bits n+1)*(bits n+1)^2 = 14000*packetInScale n d from
    by unfold packetInScale;ring]
  omega

theorem packetIn_reverse_bound_sharp (hn : 2≤n) (hd : 2≤d) :
    (dagger (packetIn n d)).length ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 := by
  rw [dagger_cost]
  exact (packetIn_bound_sharp hn hd).1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output
section

/-! # Linear overhead with additive alphabet and register widths -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (SchurLabel)
open NandCompiler (ket join)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols)
variable {n d D z N : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

theorem packetOut_sharp (hn : 2≤n) (hd : 2≤d) :
    (packetOut n d).length ≤ 13876*packetInScale n d ∧
      packetOutWidth n d ≤ 1168*packetInScale n d := by
  have he : (packetOut n d).length ≤
      12*((2+ledgerScatterSize n d)+ledgerGatherSize n d) + packetOutSpan n d + 2*wires n d := by
    rw [packetOut_eq hn hd]
    exact codec_fee (packetOutScatter hn hd) (packetOutGather hn hd)
  obtain ⟨ha,_,_,hb,hc⟩ := packetInHardware n d
  have hu := packetInBody_bound hn d
  change packetOutSpan n d ≤ 6*packetInScale n d at hc
  constructor
  · exact he.trans (by omega)
  · unfold packetOutWidth
    omega

theorem packetOut_bound (hn : 2≤n) (hd : 2≤d) :
    (packetOut n d).length ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 ∧
      packetOutWidth n d ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 := by
  obtain ⟨hl,hw⟩ := packetOut_sharp hn hd
  rw [show 14000*n*(bits d+bits n+1)*(bits n+1)^2 = 14000*packetInScale n d from
    by unfold packetInScale; ring]
  omega

theorem packetOut_reverse_bound (hn : 2≤n) (hd : 2≤d) :
    (dagger (packetOut n d)).length ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 := by
  rw [dagger_cost]
  exact (packetOut_bound hn hd).1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Schur
section

/-! # Complete BCH Schur algorithm with coherent alphabet compression and expansion -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}
def bchSchurWidth (n D t : ℕ) := packetInWidth n D + bchCoreWidth n D t + packetOutWidth n D

theorem bchFitLeft (n D t : ℕ) : packetInWidth n D ≤ bchSchurWidth n D t :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
theorem bchFitMid (n D t : ℕ) : bchCoreWidth n D t ≤ bchSchurWidth n D t :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
theorem bchFitRight (n D t : ℕ) : packetOutWidth n D ≤ bchSchurWidth n D t :=
  Nat.le_add_left _ _
theorem bchSchurFit (n D t : ℕ) : SchurCode.wires n D ≤ bchSchurWidth n D t :=
  (packetInIn _ _).trans (bchFitLeft _ _ _)

def bchSchur (hn : 0<n) (D t : ℕ) : Circuit (bchSchurWidth n D t) :=
  widen (bchFitLeft n D t) (packetIn n D) ++
  widen (bchFitMid n D t) (bchCore hn D t) ++
  dagger (widen (bchFitRight n D t) (dagger (packetOut n D)))

theorem bchSchur_action (hn : 2≤n) (hd : 2≤D) (ht : 0<t) :
    ∃ R : BlockFlow (bchSchurWidth n D t),
      R.Implements (bchSchur (by omega : 0<n) D t) (1/(t:ℝ)) ∧
      SchurColumns n D R := by
  obtain ⟨R,hR,hx⟩ := bchCore_action hn hd ht
  let A := widen (bchFitLeft n D t) (packetIn n D)
  let B := widen (bchFitRight n D t) (dagger (packetOut n D))
  refine ⟨_,(hR.lift (bchFitMid n D t)).convert A B,?_⟩
  intro x
  have hw := bchCore_fit n D t
  have hp := BlockFlow.lift_column (bchFitMid n D t) hw hw (youngTable n D) x (hx x)
  exact BlockFlow.convert_column (youngTable n D) x
    (widen_padded (bchFitLeft n D t) (packetInIn n D) (packetInOut n D) (packetIn_run hn hd x))
    (fun l => widen_padded (bchFitRight n D t) (packetOutOut n D) (packetOutIn n D)
      (packetOut_reverse hn hd l)) hp

theorem bchSchurWidth_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') :
    Fast (fun q => bchSchurWidth (n' q) (D' q) (t' q)) :=
  nplus (nplus (packetInWidth_fast hn hD) (bchCoreWidth_fast hn hD ht))
    (packetOutWidth_fast hn hD)

theorem bchSchur_print (hn : Fast n') (hD : Fast D') (ht : Fast t')
    (hp : ∀ q, 2≤n' q) (hd : ∀ q, 2≤D' q) :
    Uniform parameters (fun q => bchSchurWidth (n' q) (D' q) (t' q))
      (fun q => bchSchur (show 0<n' q by have := hp q;omega)
        (D' q) (t' q)) := by
  have hw := bchSchurWidth_fast hn hD ht
  have hi := widen_uniform (packetIn_print hn hD hp hd) hw (fun _ => bchFitLeft _ _ _)
  have ho := widen_uniform (packetOut_reverse_print hn hD hp hd) hw (fun _ => bchFitRight _ _ _)
  have hm := widen_uniform (bchCore_print hn hD ht hp hd) hw (fun _ => bchFitMid _ _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hi hm) (TMAdjoint.uniform_dagger ho)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Cost
section

/-! # Physical one- and two-qubit cost including the additive large-alphabet term -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

def bchAmount (n D : ℕ) := n*(min n D)^4+n*Nat.clog 2 D
def bchBudget := 42000 + 81*coreFactor + 42000

theorem bchCore_sharp (hn : 2≤n) (hd : 2≤D) (q : ℕ) :
    (bchCore (show 0<n by omega) D q).length ≤
      (81*coreFactor)*bchAmount n D*(precisionSize n q)^5 := by
  simp only [bchCore,SchurControl.length]
  have he := (denseSchur_cost (μ:=vacantShape) (θ:=vacantShape)
    (le_min hn hd) (min_le_left n D) (insertionDepth n (min n D) q))
  have hR : min n D+3 ≤ 3*min n D := by omega
  have hu : n*(min n D)^4 ≤ bchAmount n D := Nat.le_add_right _ _
  apply he.trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR 4))
    (Nat.pow_le_pow_left (depth_digits (min_le_left n D) q) 5)).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
  exact le_of_eq (by unfold coreFactor;ring)

theorem bchIO_sharp (hd : 2≤D) (n q : ℕ) :
    14000*n*(bits D+bits n+1)*(bits n+1)^2 ≤
      42000*bchAmount n D*(precisionSize n q)^5 := by
  have ha : 1≤Nat.clog 2 D := Nat.clog_pos (by decide) hd
  have hb : bits D ≤ Nat.clog 2 D+1 := SmallRows.digits_le D
  have hc : bits n+1≤precisionSize n q := by unfold precisionSize;omega
  have hp := precisionSize_pos n q
  have hu : bits D+bits n+1 ≤ 3*(Nat.clog 2 D*precisionSize n q) := by
    have h₁ := Nat.le_mul_of_pos_left (precisionSize n q) ha
    have h₂ := Nat.le_mul_of_pos_right (Nat.clog 2 D) hp
    omega
  have hm : n*Nat.clog 2 D ≤ bchAmount n D := Nat.le_add_left _ _
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (Nat.pow_le_pow_left hc 2)).trans
  apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
    (Nat.pow_le_pow_right hp (show 3≤(5:ℕ) by decide)))
  exact le_of_eq (by ring)

theorem bchSchur_cost (hn : 2≤n) (hd : 2≤D) (q : ℕ) :
    (bchSchur (show 0<n by omega) D q).length ≤
      bchBudget*bchAmount n D*(precisionSize n q)^5 := by
  simp only [bchSchur,List.length_append,dagger_cost,widen_length]
  have hi := (packetIn_bound_sharp hn hd).1.trans (bchIO_sharp hd n q)
  have hm := bchCore_sharp hn hd q
  have ho := (packetOut_bound hn hd).1.trans (bchIO_sharp hd n q)
  exact (Nat.add_le_add (Nat.add_le_add hi hm) ho).trans_eq (by unfold bchBudget;ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Program
section

/-! # One machine for every input triple and its inverse circuit -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

abbrev bchWork (x : Instance) :=
  bchSchurWidth (max 2 x.1) (max 2 x.2.1) x.2.2

abbrev bchWidth (x : Instance) := wires x.1 x.2.1 + bchWork x

def bchProgram (x : Instance) : Circuit (bchWidth x) :=
  widen (Nat.le_add_left _ _) (bchSchur
    (show 0<max 2 x.1 from lt_of_lt_of_le (by decide) (le_max_left _ _))
    (max 2 x.2.1) x.2.2)

theorem bchProgram_binary :
    Uniform parameters (fun z => bchWidth (callParse z)) (fun z => bchProgram (callParse z)) := by
  have hn : Fast (fun z => (callParse z).1) := TMPair.unpair.fst
  have hd : Fast (fun z => (callParse z).2.1) := TMPair.unpair.fst.comp TMPair.unpair.snd
  have hq : Fast (fun z => (callParse z).2.2) := TMPair.unpair.snd.comp TMPair.unpair.snd
  have hx := max_fast (fast_const 2) hn
  have hy := max_fast (fast_const 2) hd
  have hw := nplus (packetOutWires_fast hn hd) (bchSchurWidth_fast hx hy hq)
  exact widen_uniform (bchSchur_print hx hy hq
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)) hw (fun _ => Nat.le_add_left _ _)

theorem bchProgram_uniform : Uniform params bchWidth bchProgram := by
  have h := uniform_pullback bchProgram_binary callKey params id
    EffectiveLibraryScan.poly_id (fun _ _ => rfl)
  have he : (fun x => callParse (callKey x)) = id := funext parse_call
  exact (congrArg (fun f : Instance → Instance =>
    Uniform params (fun x => bchWidth (f x)) (fun x => bchProgram (f x))) he).mp h

theorem bchProgram_inverse : Uniform params bchWidth (fun x => dagger (bchProgram x)) :=
  TMAdjoint.uniform_dagger bchProgram_uniform

theorem bchProgram_cost (x : Instance) (hn : 2≤x.1) (hd : 2≤x.2.1) :
    (bchProgram x).length ≤ bchBudget*bchAmount x.1 x.2.1*(precisionSize x.1 x.2.2)^5 := by
  simp only [bchProgram,widen_length]
  exact (bchSchur_cost (le_max_left 2 x.1) (le_max_left 2 x.2.1) x.2.2).trans_eq
    (by rw [max_eq_right hn,max_eq_right hd])

theorem bchProgram_action (x : Instance) (hn : 2≤x.1) (hd : 2≤x.2.1) (hq : 0<x.2.2) :
    ∃ R : BlockFlow (bchWidth x), R.Implements (bchProgram x) (1/(x.2.2:ℝ)) ∧
      SchurColumns x.1 x.2.1 R := by
  obtain ⟨R,hR,hr⟩ := bchSchur_action (le_max_left 2 x.1) (le_max_left 2 x.2.1) hq
  have hw : bchWork x ≤ bchWidth x := Nat.le_add_left _ _
  refine ⟨_,hR.lift hw,?_⟩
  have he := hr.lift hw (bchSchurFit _ _ _)
  convert he using 1
  · exact (max_eq_right hn).symm
  · exact (max_eq_right hd).symm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Generated
section

/-! # Uniform full Schur change of basis for unbounded alphabets, with inverse and clean workspace -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

def bchCost (n D : ℕ) : ℝ := (n:ℝ)*GateBounds.bits D + n*((min n D:ℕ):ℝ)^4
def bchConstant : ℝ := ((bchBudget:ℝ)+1)*(8/Real.log 2)^5

theorem bchCost_nonneg (n D : ℕ) : 0≤bchCost n D := by unfold bchCost;positivity

theorem bchAmount_eq (n D : ℕ) : (bchAmount n D:ℝ) = bchCost n D := by
  unfold bchAmount bchCost GateBounds.bits
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,add_comm]

theorem bchConstant_pos : 0<bchConstant := by
  have := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold bchConstant
  positivity

theorem bchProgram_rate (x : Instance) (hn : 2≤x.1) (hd : 2≤x.2.1) (hq : 10≤x.2.2) :
    ((bchProgram x).length:ℝ) ≤ bchCost x.1 x.2.1 *
      (bchConstant * Real.log (2*(x.1:ℝ)*x.2.2)^(5:ℝ)) := by
  have ht : ((bchProgram x).length:ℝ) ≤
      (bchBudget:ℝ)*(bchAmount x.1 x.2.1:ℝ)*(precisionSize x.1 x.2.2:ℝ)^5 := by
    exact_mod_cast bchProgram_cost x hn hd
  have hc : (bchBudget:ℝ) ≤ bchBudget+1 := by linarith
  have ha := Nat.cast_nonneg (α:=ℝ) (bchAmount x.1 x.2.1)
  have hp := pow_le_pow_left₀ (by positivity) (precisionSize_log hn hq) 5
  apply (ht.trans (mul_le_mul (mul_le_mul_of_nonneg_right hc ha) hp
    (by positivity) (by positivity))).trans_eq
  rw [bchAmount_eq,show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  unfold bchConstant
  ring

theorem bch_generated : FourierSchur.Uniform.generated (schur Main.data)
    (fun n D => 2≤n ∧ 2≤D) bchCost bchConstant 5 := by
  refine ⟨bchWork,bchProgram,bchProgram_uniform,bchProgram_inverse,?_⟩
  rintro x ⟨hn,hd⟩ hq
  refine ⟨bchProgram_rate x hn hd hq,?_⟩
  obtain ⟨R,hr,hc⟩ := bchProgram_action x hn hd (by omega)
  intro u v hu hv
  exact hc.clean hr hu hv

theorem bch_occupied : OccupiedGenerated bchCost bchConstant 5 :=
  generated_occupied bch_generated

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Request
section

/-! # Explicit reciprocal input to the machine and logarithmic estimates -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

variable {κ β L : ℝ}

def bchRequest (n D : ℕ) (ε : ℝ) : Instance := (n,D,⌈1/ε⌉₊)

theorem bchRequest_control (he : 0<ε) (hu : ε≤1/10) :
    10 ≤ ⌈1/ε⌉₊ ∧ 1/(⌈1/ε⌉₊:ℝ) ≤ ε ∧ (⌈1/ε⌉₊:ℝ) ≤ 2/ε := by
  have hl : (10:ℝ) ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
  have hc := Nat.le_ceil (1/ε)
  have hp := hl.trans hc
  refine ⟨by exact_mod_cast hp, (div_le_iff₀ (by linarith)).mpr ?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp hc
  have hh := Nat.ceil_lt_add_one (by positivity : 0≤1/ε)
  linarith [show (2:ℝ)/ε = 2*(1/ε) by ring]

theorem bchRequest_log (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) :
    0 ≤ Real.log (2*(n:ℝ)*(2*(⌈1/ε⌉₊:ℝ))) ∧
    Real.log (2*(n:ℝ)*(2*(⌈1/ε⌉₊:ℝ))) ≤ 8*Real.log (n/ε) := by
  obtain ⟨hq,_,hr⟩ := bchRequest_control he hu
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (10:ℝ) ≤ ⌈1/ε⌉₊ := by exact_mod_cast hq
  refine ⟨Real.log_nonneg (by nlinarith),?_⟩
  have h : 2*(n:ℝ)*(2*(⌈1/ε⌉₊:ℝ)) ≤ 8*(n/ε) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ)≤2))
      (by positivity : (0:ℝ)≤2*n)).trans_eq (by ring)
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [(Krovi.logarithm hn he hu).1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

theorem bch_compact_rate (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10) :
    ((bchProgram (schurTighter (bchRequest n D ε))).length:ℝ) ≤
      bchCost n D * (bchConstant*8^5*Real.log (n/ε)^5) := by
  have hq := (bchRequest_control he hu).1
  have hp := bchProgram_rate (schurTighter (bchRequest n D ε)) hn hd
    (show 10≤2*⌈1/ε⌉₊ by omega)
  simp only [bchRequest,schurTighter,Nat.cast_mul,Nat.cast_ofNat] at hp
  rw [show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hp
  obtain ⟨hL,hl⟩ := bchRequest_log hn he hu
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ (bchCost_nonneg _ _)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hl 5) bchConstant_pos.le).trans_eq
  ring

end FourierSchur.SmallUniform

end
end
