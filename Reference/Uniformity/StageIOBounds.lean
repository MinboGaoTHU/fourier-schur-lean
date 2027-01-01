import Reference.Uniformity.DenseIOLayoutMap
import Reference.Uniformity.AlphabetSupport
import Reference.Recursion.RecursiveTransformFrontOrder
import Reference.Uniformity.GridOffset

-- Small Uniform Chronology Stage IO Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem ioScanCost_band (n D : ℕ) : ioScanCost n D ≤ 46*bandSize n D := by sorry

def ioArea (n D t : ℕ) := (D+3)^2 * (plannedScale n D t)^2

theorem ioArea_pos (n D t : ℕ) : 1 ≤ ioArea n D t := by sorry

theorem ioLevels_area (n D t : ℕ) (hd : d≤D+3) : levelsSize n D d ≤ 24*ioArea n D t := by sorry

theorem ioBand_area (n D t : ℕ) : bandSize n D ≤ 24*ioArea n D t := by sorry

theorem ioRack_area (n D d t : ℕ) (hd : d<D) :
    rackWidth n D (d+1) ≤ 48*ioArea n D t := by sorry

theorem ioSpan_area (n D d t : ℕ) (hd : d<D) :
    stageSpan n D d t ≤ (24+levelConstant)*ioArea n D t := by sorry

theorem ioArea_lift (n D t c : ℕ) :
    c*ioArea n D t ≤ c*(D+3)^3*(plannedScale n D t)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    stageIOWidth n D d t ≤ stageIOConstant*(D+3)^3*(plannedScale n D t)^2 := by sorry

theorem stagePrep_gates (n D d t : ℕ) (hd : d<D) (post : Bool) :
    (stagePrep n D d t post).length ≤ stageIOConstant*(D+3)^3*(plannedScale n D t)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Appended
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    moreAt (lengths μ) (lengths r.1.val) (givenIndex r) := by sorry

theorem givenIndex_lt (r : LetterResults μ d) : givenIndex r < d := by sorry

theorem givenIndex_out (r : LetterResults μ (d+1)) :
    givenIndex r=(outChoice r).val.val := by sorry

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
    (appendedFlow n t hd).Implements (appendLevel n D d t) ((2:ℝ)^t)⁻¹ := by sorry

theorem appended_out (n t : ℕ) (hd : d<D) (r : LetterResults μ (d+1)) :
    run (stagePrep n D d t true) (basisPad (stageIOWidth n D d t) (finalWord n D r)) =
      basisPad (stageIOWidth n D d t) (endRecord n D t r) := by sorry

theorem appended_live (hn : k+1≤n) (hd : d<D) (t : ℕ) (c : BranchMid μ d) :
    (appendedFlow n t hd).step (basisPad (stageIOWidth n D d t) (middleWord n D c))
      (realColumn (afterMatrix μ d) (fun r => basisPad (stageIOWidth n D d t) (finalWord n D r)) c) := by sorry

theorem appended_idle (n t : ℕ) (hd : d<D) (hl : d<j) (hj : j<D) (hc : RowChain X d)
    (B : ℕ → ℕ) :
    let z := basisPad (stageIOWidth n D d t) (rackWord n D (d+1) (extendRows X d B) j)
    (appendedFlow n t hd).step z z := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Descent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem Descends.lower (h : Descends u₀ u₁) : lengths ν=gtRows u₀.1 d := by sorry

theorem Descends.strip (h : Descends u₀ u₁) : rowStrip (lengths ν) (lengths μ) := by sorry

theorem Descends.count (h : Descends u₀ u₁) : ℓ≤k := by sorry

theorem descend_exists (e : LetterChoices μ (d+1)) (h : e.2.val<d) :
    ∃ ℓ, ∃ ν : Shape ℓ, ∃ c : LetterChoices ν d, Descends e c := by sorry

theorem Descends.start (h : Descends u₀ u₁) (n D : ℕ) :
    startWord n D u₀ = rackWord n D (d+1)
      (extendRows (gtRows u₁.1) d (lengths μ)) u₁.2.val := by sorry

def liftedResult (h : Descends u₀ u₁) (r : LetterResults ν d) : BranchMid μ d :=
  ⟨lengths ν,gtRows r.2,gtRows_chain _,
    ⟨by rw [h.lower]; exact chain_shape (gtRows_chain _) _,h.strip,
      .inr (by rw [gtRows_full _ le_rfl];exact cover_rows r.1.property)⟩⟩

theorem liftedResult_inj (h : Descends u₀ u₁) : Function.Injective (liftedResult h) := by sorry

theorem liftedResult_index (h : Descends u₀ u₁) (r : LetterResults ν d) :
    packedChoice (midChoice (liftedResult h r)).val = givenIndex r := by sorry

theorem liftedResult_word (h : Descends u₀ u₁) (r : LetterResults ν d) (n D : ℕ) :
    middleWord n D (liftedResult h r) =
      rackWord n D (d+1) (extendRows (gtRows r.2) d (lengths μ)) (givenIndex r) := by sorry

theorem liftedResult_mem (h : Descends u₀ u₁) (p : BranchMid μ d) (hp : branchPrior p u₀≠0) :
    p∈Set.range (liftedResult h) := by sorry

theorem descent_column (h : Descends u₀ u₁) (Y : BranchMid μ d → Space N) :
    realColumn (priorMatrix μ d) Y u₀ = realColumn (gtMatrix ν d) (fun r => Y (liftedResult h r)) u₁ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Seed Label
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    packedChoice (midChoice (seedLabel e)).val=d := by sorry

theorem extend_gt_cut (G : SSYT μ (d+1)) :
    extendRows (cutRows (gtRows G) d) d (lengths μ) = gtRows G := by sorry

theorem seedLabel_word (e : LetterChoices μ (d+1)) (h : e.2.val=d) (n D : ℕ) :
    middleWord n D (seedLabel e)=startWord n D e := by sorry

theorem seedLabel_column (e : LetterChoices μ (d+1)) (h : e.2.val=d)
    (Y : BranchMid μ d → Space N) :
    realColumn (priorMatrix μ d) Y e=Y (seedLabel e) := by sorry

def OnGT (n D d : ℕ) (R : BlockFlow N) : Prop :=
  ∀ {k : ℕ}, k+1≤n → ∀ {μ : Shape k} (x : LetterChoices μ d),
    R.step (basisPad N (startWord n D x))
      (realColumn (gtMatrix μ d) (fun r => basisPad N (finalWord n D r)) x)

def Bypasses (n D d : ℕ) (R : BlockFlow N) : Prop :=
  ∀ (X : ℕ → ℕ → ℕ), RowChain X d → ∀ j, d≤j → j<D →
    let v := basisPad N (rackWord n D d X j)
    R.step v v

theorem initial_gt (n D N : ℕ) : OnGT n D 0 (BlockFlow.strict ([] : Circuit N)) := by sorry

theorem initial_bypass (n D N : ℕ) : Bypasses n D 0 (BlockFlow.strict ([] : Circuit N)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem towerWidth_eq (base band d : ℕ) : towerWidth base band d = base + d*band := by sorry

theorem towerWidth_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Fast (fun q => towerWidth (n' q) (D' q) (d' q)) := by sorry

theorem towerPile_bound (base band d G : ℕ)
    (U : ∀ d, Circuit (towerWidth base band (d+1)))
    (hu : ∀ i<d, (U i).length ≤ G) :
    (towerPile base band U d).length ≤ d*G := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Front Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem ioFront_size (n D d : ℕ) : ioFrontInput n D d = rackWidth n D (d+1) := by sorry

def ioFrontMove (n D d : ℕ) :=
  joinAt (levelsSize n D (d+1))
    (joinAt (levelsSize n D d) (fun i => bandSize n D+i) id)
    (fun i => bandSize n D+levelsSize n D d+i)

def ioFrontUndo (n D d : ℕ) :=
  joinAt (bandSize n D) (fun i => levelsSize n D d+i)
    (joinAt (levelsSize n D d) id (fun i => levelsSize n D (d+1)+i))

theorem ioFrontMove_ready (n D d : ℕ) :
    Accepts (ioFrontInput n D d + 2) (rackWidth n D (d+1)) (ioFrontMove n D d) := by sorry

theorem ioFrontUndo_ready (n D d : ℕ) :
    Accepts (rackWidth n D (d+1) + 2) (ioFrontInput n D d) (ioFrontUndo n D d) := by sorry

theorem ioFrontMove_maps (n D d : ℕ) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    (tapRule (ioFrontMove_ready n D d)).Maps
      (join (code (bandWord n D B)) (rackWord n D d X j))
      (rackWord n D (d+1) (extendRows X d B) j) := by sorry

theorem ioFrontUndo_maps (n D d : ℕ) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    (tapRule (ioFrontUndo_ready n D d)).Maps
      (rackWord n D (d+1) (extendRows X d B) j)
      (join (code (bandWord n D B)) (rackWord n D d X j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Front Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    bandSize n D + rackWidth n D d ≤ stageFrontWidth n D d := by sorry

theorem stageFrontWidth_out (n D d : ℕ) :
    rackWidth n D (d+1) ≤ stageFrontWidth n D d := by sorry

theorem ioFront_fit (n D d : ℕ) :
    ioFrontInput n D d + rackWidth n D (d+1) + 2 < stageFrontWidth n D d := by sorry

theorem ioFront_pos (n D d : ℕ) : 0 < ioFrontInput n D d := by sorry

def stageFront (n D d : ℕ) : Circuit (stageFrontWidth n D d) :=
  wireBridge (tapRule (ioFrontMove_ready n D d)) (tapRule (ioFrontUndo_ready n D d))
    (ioFront_pos _ _ _) (ioRack_pos _ _ _) (ioFront_fit _ _ _)

theorem stageFront_all (n D d : ℕ) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    run (stageFront n D d) (basisPad (stageFrontWidth n D d)
      (join (code (bandWord n D B)) (rackWord n D d X j))) =
      basisPad (stageFrontWidth n D d) (rackWord n D (d+1) (extendRows X d B) j) := by sorry

theorem stageFront_run (n : ℕ) (_hd : d<D) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    run (stageFront n D d) (basisPad (stageFrontWidth n D d)
      (join (code (bandWord n D B)) (rackWord n D d X j))) =
      basisPad (stageFrontWidth n D d) (rackWord n D (d+1) (extendRows X d B) j) := by sorry

def stageFrontConstant := 192

theorem stageFrontWidth_bound (n D d t : ℕ) (hd : d<D) :
    stageFrontWidth n D d ≤ stageFrontConstant*(D+3)^3*(plannedScale n D t)^2 := by sorry

theorem stageFront_gates (n D d t : ℕ) (hd : d<D) :
    (stageFront n D d).length ≤ stageFrontConstant*(D+3)^3*(plannedScale n D t)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => ioFrontInput (n' q) (D' q) (d' q)) := by sorry

theorem stageFrontWidth_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Fast (fun q => stageFrontWidth (n' q) (D' q) (d' q)) := by sorry

theorem ioFrontMove_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    TableBits (fun q => ioFrontMove (n' q) (D' q) (d' q)) := by sorry

theorem ioFrontUndo_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    TableBits (fun q => ioFrontUndo (n' q) (D' q) (d' q)) := by sorry

theorem stageFront_print (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Uniform parameters (fun q => stageFrontWidth (n' q) (D' q) (d' q))
      (fun q => stageFront (n' q) (D' q) (d' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower Roll
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem towerBase_le (n D t d : ℕ) : towerBase n D t ≤ rankWidth n D t d := by sorry

theorem rankRack (n D t d : ℕ) : rackWidth n D d ≤ rankWidth n D t d := by sorry

theorem rankFront (n t : ℕ) (hd : d<D) : stageFrontWidth n D d ≤ rankWidth n D t (d+1) := by sorry

theorem rankSecond (n t : ℕ) (hd : d<D) : stageIOWidth n D d t ≤ rankWidth n D t (d+1) := by sorry

def shiftFront (n D t d : ℕ) : Circuit (rankWidth n D t (d+1)) :=
  if hd : d<D then widen (rankFront n t hd) (stageFront n D d) else []

def shiftAfter (n D t d : ℕ) : Circuit (rankWidth n D t (d+1)) :=
  if hd : d<D then widen (rankSecond n t hd) (appendLevel n D d t) else []

def shiftBack (n D t d : ℕ) := shiftFront n D t d ++ shiftAfter n D t d

def rankCircuit (n D t d : ℕ) : Circuit (rankWidth n D t d) :=
  dagger (towerPile (towerBase n D t) (bandSize n D) (shiftFront n D t) d) ++
    towerPile (towerBase n D t) (bandSize n D) (shiftBack n D t) d

theorem carry_adjoint (a : ℕ) (F : Circuit n) : dagger (carry a F) = carry a (dagger F) := by sorry

theorem rankCircuit_zero (n D t : ℕ) : rankCircuit n D t 0 = [] := by sorry

theorem rankCircuit_next (n D t d : ℕ) :
    rankCircuit n D t (d+1) =
      (dagger (shiftFront n D t d) ++ carry (bandSize n D) (rankCircuit n D t d) ++
        shiftFront n D t d) ++ shiftAfter n D t d := by sorry

def bandHeader (n D : ℕ) (B : ℕ → ℕ) : Bits (bandSize n D) := code (bandWord n D B)

theorem shiftFront_run (n t : ℕ) (hd : d<D) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    run (shiftFront n D t d) (basisPad (rankWidth n D t (d+1))
      (join (bandHeader n D B) (rackWord n D d X j))) =
      basisPad (rankWidth n D t (d+1)) (rackWord n D (d+1) (extendRows X d B) j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower Prior
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        shiftFront n D t d) δ := by sorry

theorem shiftFront_inverse (n t : ℕ) (hd : d<D) (X : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (j : ℕ) :
    run (dagger (shiftFront n D t d))
      (basisPad (rankWidth n D t (d+1)) (rackWord n D (d+1) (extendRows X d B) j)) =
      basisPad (rankWidth n D t (d+1)) (join (bandHeader n D B) (rackWord n D d X j)) := by sorry

theorem previous_idle (hd : d<D) (hr : Bypasses n D d R) (hX : RowChain X d)
    (B : ℕ → ℕ) (hj : d≤j) (hu : j<D) :
    let z := basisPad (rankWidth n D t (d+1)) (rackWord n D (d+1) (extendRows X d B) j)
    (previousFlow R).step z z := by sorry

theorem previous_move (hd : d<D) (hr : OnGT n D d R) (hn : k+1≤n)
    (h : Descends u₀ u₁) :
    (previousFlow R).step (basisPad _ (startWord n D u₀))
      (realColumn (priorMatrix μ d)
        (fun c => basisPad (rankWidth n D t (d+1)) (middleWord n D c)) u₀) := by sorry

theorem previous_live (hd : d<D) (hr : OnGT n D d R) (hi : Bypasses n D d R)
    (hn : k+1≤n) (e : LetterChoices μ (d+1)) :
    (previousFlow R).step (basisPad _ (startWord n D e))
      (realColumn (priorMatrix μ d)
        (fun c => basisPad (rankWidth n D t (d+1)) (middleWord n D c)) e) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower Pass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (advancedFlow n t hd).Implements (shiftAfter n D t d) ((2:ℝ)^t)⁻¹ := by sorry

theorem advanced_idle (n t : ℕ) (hd : d<D) (hX : RowChain X d) (B : ℕ → ℕ)
    (hj : d<j) (hu : j<D) :
    let z := basisPad (rankWidth n D t (d+1)) (rackWord n D (d+1) (extendRows X d B) j)
    (advancedFlow n t hd).step z z := by sorry

theorem advanced_live (hn : k+1≤n) (hd : d<D) (t : ℕ) (c : BranchMid μ d) :
    (advancedFlow n t hd).step (basisPad _ (middleWord n D c))
      (realColumn (afterMatrix μ d) (fun r => basisPad (rankWidth n D t (d+1)) (finalWord n D r)) c) := by sorry

theorem advance_on_gt (hd : d<D) (hr : OnGT n D d R) (hi : Bypasses n D d R) :
    OnGT n D (d+1) ((previousFlow R).joinStep (advancedFlow n t hd)) := by sorry

theorem advance_bypass (hd : d<D) (hi : Bypasses n D d R) :
    Bypasses n D (d+1) ((previousFlow R).joinStep (advancedFlow n t hd)) := by sorry

theorem rankCircuit_action (n D t d : ℕ) (hd : d≤D) :
    ∃ R : BlockFlow (rankWidth n D t d),
      R.Implements (rankCircuit n D t d) (d*((2:ℝ)^t)⁻¹) ∧ OnGT n D d R ∧ Bypasses n D d R := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Tower Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem shiftFront_nonempty (n t : ℕ) (hd : d<D) : 1≤(shiftFront n D t d).length := by sorry

theorem shiftBack_nonempty (n t : ℕ) (hd : d<D) : 1≤(shiftBack n D t d).length := by sorry

theorem shiftBack_bound (n t : ℕ) (hd : d<D) :
    (shiftBack n D t d).length ≤ rankRate n D t := by sorry

theorem shiftFront_bound (n t : ℕ) (hd : d<D) :
    (shiftFront n D t d).length ≤ rankRate n D t := by sorry

theorem rankCircuit_cost (n D t d : ℕ) (hd : d≤D) :
    (rankCircuit n D t d).length ≤ 2*d*rankRate n D t := by sorry

theorem plannedScale_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') :
    Fast (fun q => plannedScale (n' q) (D' q) (t' q)) := by sorry

theorem towerBase_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') :
    Fast (fun q => towerBase (n' q) (D' q) (t' q)) := by sorry

theorem rankWidth_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') (hd : Fast d') :
    Fast (fun q => rankWidth (n' q) (D' q) (t' q) (d' q)) := by sorry

theorem appendLevel_print (hn : Fast n') (hD : Fast D') (ht : Fast t') (hd : Fast d')
    (hl : ∀ q, d' q<D' q) :
    Uniform parameters (fun q => stageIOWidth (n' q) (D' q) (d' q) (t' q))
      (fun q => appendLevel (n' q) (D' q) (d' q) (t' q)) := by sorry

theorem shiftFront_print (hn : Fast n') (hD : Fast D') (ht : Fast t') (hd : Fast d')
    (hl : ∀ q, d' q<D' q) :
    Uniform parameters (fun q => rankWidth (n' q) (D' q) (t' q) (d' q+1))
      (fun q => shiftFront (n' q) (D' q) (t' q) (d' q)) := by sorry

theorem shiftBack_print (hn : Fast n') (hD : Fast D') (ht : Fast t') (hd : Fast d')
    (hl : ∀ q, d' q<D' q) :
    Uniform parameters (fun q => rankWidth (n' q) (D' q) (t' q) (d' q+1))
      (fun q => shiftBack (n' q) (D' q) (t' q) (d' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Describes p (placeGate (turn (flat a (b+n))) (placeGate (turn (flat b n)) g)) s := by sorry

theorem ioTower_desc_base {s : Tape} (g : Gate n)
    (h : Describes p (placeGate (turn (flat 0 n)) g) s) : Describes p g s := by sorry

theorem ioTower_desc_carry (C : Circuit n)
    (h : List.Forall₂ (Describes p) (carry (a+b) C) ts) :
    List.Forall₂ (Describes p) (carry a (carry b C)) ts := by sorry

theorem ioTower_desc_zero (C : Circuit n)
    (h : List.Forall₂ (Describes p) (carry 0 C) ts) :
    List.Forall₂ (Describes p) C ts := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ioTowerLift a b le_rfl C=C := by sorry

theorem ioTowerLift_succ (h : i≤d) (C : Circuit (towerWidth a b i)) :
    ioTowerLift a b (Nat.le_succ_of_le h) C = carry b (ioTowerLift a b h C) := by sorry

theorem ioTowerLift_length (h : i≤d) (C : Circuit (towerWidth a b i)) :
    (ioTowerLift a b h C).length=C.length := by sorry

theorem ioTowerLift_desc_aux (h : i≤d) (C : Circuit (towerWidth a b i)) (off : ℕ)
    (ht : List.Forall₂ (Describes p) (carry (off+(d-i)*b) C) ts) :
    List.Forall₂ (Describes p) (carry off (ioTowerLift a b h C)) ts := by sorry

theorem ioTowerLift_desc (h : i≤d) (C : Circuit (towerWidth a b i))
    (ht : List.Forall₂ (Describes p) (carry ((d-i)*b) C) ts) :
    List.Forall₂ (Describes p) (ioTowerLift a b h C) ts := by sorry

theorem ioTower_width (a b : ℕ) (h : i≤d) :
    (d-i)*b + towerWidth a b i = towerWidth a b d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun q => ioTowerLift (base q) (band q) (hle q) (C q)) := by sorry

theorem ioTowerAt_fast (hc : Fast count) : Fast (towerAt count) := by sorry

theorem ioTowerAt_le (hp : ∀ q, 0<count q) (z : ℕ) :
    towerAt count z+1 ≤ count z.unpair.1 := by sorry

theorem ioTowerRow_uniform
    {U : ∀ q d, Circuit (towerWidth (base q) (band q) (d+1))}
    (hb : Fast band) (hc : Fast count) (hp : ∀ q, 0<count q)
    (hu : Uniform parameters (fun z : ℕ => towerWidth (base z.unpair.1) (band z.unpair.1)
        (towerAt count z+1)) (fun z => U z.unpair.1 (towerAt count z))) :
    Uniform parameters (fun z : ℕ => towerWidth (base z.unpair.1) (band z.unpair.1)
        (count z.unpair.1))
      (fun z => ioTowerLift (base z.unpair.1) (band z.unpair.1)
        (ioTowerAt_le hp z) (U z.unpair.1 (towerAt count z))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (List.range d).flatMap (ioTowerLine a b U d) = towerPile a b U d := by sorry

theorem ioTower_budget (a b : ℕ) (U : ∀ i, Circuit (towerWidth a b (i+1))) (d : ℕ)
    (h : ∀ i, i<d → 1≤(U i).length) : d ≤ (towerPile a b U d).length := by sorry

def ioTowerWindow (a b : ℕ) (U : ∀ i, Circuit (towerWidth a b (i+1)))
    (d : ℕ) (hd : 0<d) (i : ℕ) : Circuit (towerWidth a b d) :=
  ioTowerLift a b (show min i (d-1)+1 ≤ d by omega) (U (min i (d-1)))

theorem ioTowerWindow_eq (a b : ℕ) (U : ∀ i, Circuit (towerWidth a b (i+1))) (d : ℕ) (hd : 0<d) :
    (List.range d).flatMap (ioTowerWindow a b U d hd) = towerPile a b U d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Tower
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun q => towerPile (base q) (band q) (U q) (count q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Insert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun q => rankCircuit (n' q) (D' q) (t' q) (D' q)) := by sorry

theorem rankCircuit_nonempty (n t : ℕ) (hp : 0<D) :
    1≤(rankCircuit n D t D).length := by sorry

theorem insertion_action (hn : k+1≤n) (D t : ℕ) (f : LetterChoices μ D → ℂ) :
    ‖run (rankCircuit n D t D)
        (columnSum (fun x => basisPad _ (startWord n D x)) f) -
      columnSum (realColumn (gtMatrix μ D) (fun r => basisPad _ (finalWord n D r))) f‖ ≤
      D*((2:ℝ)^t)⁻¹ * ‖columnSum (fun x => basisPad (rankWidth n D t D) (startWord n D x)) f‖ := by sorry

theorem insertion_cost (n D t : ℕ) : (rankCircuit n D t D).length ≤
    (2*rankBudget)*(D+3)^4*(plannedScale n D t)^2 := by sorry

theorem insertion_width (n D t : ℕ) (hp : 0<D) :
    rankWidth n D t D ≤ (rankCoefficient+48)*(D+3)^3*(plannedScale n D t)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Place
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun t : (ℕ × ℕ × ℕ × ℕ) × ℕ => streamAddress t.1 t.2) := by sorry

theorem stream_place_print {n' D' W' : ℕ → ℕ} {i' : ∀ q, Fin (n' q)}
    {F : ∀ q, Circuit (W' q)}
    (hn : Fast n') (hd : Fast D') (hw : Fast W') (hi : Fast (fun q => (i' q).val))
    (hw' : ∀ q, rackWidth (n' q) (D' q) (D' q) ≤ W' q)
    (hF : Uniform parameters W' F) :
    Uniform parameters (fun q => denseSpan (n' q) (D' q) + W' q)
      (fun q => place (streamLayout (D' q) (i' q) (hw' q)) (F q)) := by sorry

theorem stream_place_run (i : Fin n) (hw : rackWidth n D D ≤ W)
    {X Y : ℕ → ℕ → ℕ} {z z' : Fin n → ℕ} {F : Circuit W}
    (hz : ∀ j, j ≠ i → z j = z' j)
    (he : run F (basisPad W (rackWord n D D X (z i))) =
      basisPad W (rackWord n D D Y (z' i))) :
    run (place (streamLayout D i hw) F)
      (basisPad (denseSpan n D+W) (streamWord n D X z)) =
      basisPad (denseSpan n D+W) (streamWord n D Y z') := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Letters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    lettersThrough hn D t (k+1) = lettersThrough hn D t k ++ letterGate hn D t k := by sorry

theorem lettersThrough_length (hn : 0<n) (D t k : ℕ) :
    (lettersThrough hn D t k).length = k*(rankCircuit n D t D).length := by sorry

theorem letterCircuit_cost (hn : 0<n) (D t : ℕ) :
    (letterCircuit hn D t).length ≤ n*((2*rankBudget)*(D+3)^4*(plannedScale n D t)^2) := by sorry

theorem letterRoom_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') :
    Fast (fun q => letterRoom (n' q) (D' q) (t' q)) := by sorry

theorem letterCircuit_print (hn : Fast n') (hD : Fast D') (ht : Fast t')
    (hp : ∀ q, 0<D' q) (hq : ∀ q, 0<n' q) :
    Uniform parameters (fun q => letterRoom (n' q) (D' q) (t' q))
      (fun q => letterCircuit (hq q) (D' q) (t' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Shape Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (extra r.1.property).val.1.val = givenIndex r := by sorry

def firstLetters (hk : k≤n) (x : Word n D) : Word k D := fun i => x (Fin.castLE hk i)

theorem firstLetters_next (hk : k<n) (x : Word n D) :
    firstLetters hk x = withLetter (x ⟨k,hk⟩) (firstLetters hk.le x) := by sorry

def mixedDigits (P : SYT μ) (x : Word n D) (i : Fin n) :=
  if h : i.val<k then (P.val.symm ⟨i,h⟩).val.1.val else (x i).val

theorem mixed_off (r : LetterResults μ D) (P : SYT μ) (x : Word n D) (hk : k<n) :
    ∀ i : Fin n, i ≠ ⟨k,hk⟩ → mixedDigits P x i = mixedDigits (grow r.1.property P) x i := by sorry

theorem mixed_from (hk : k<n) (P : SYT μ) (x : Word n D) :
    mixedDigits P x ⟨k,hk⟩ = (x ⟨k,hk⟩).val := by sorry

theorem mixed_to (hk : k<n) (r : LetterResults μ D) (P : SYT μ) (x : Word n D) :
    mixedDigits (grow r.1.property P) x ⟨k,hk⟩ = givenIndex r := by sorry

def processedWord (l : SchurLabel k D) (x : Word n D) : Bits (denseSpan n D) :=
  streamWord n D (gtRows l.2.1) (mixedDigits l.2.2 x)

theorem processed_done (l : SchurLabel n D) (x : Word n D) :
    processedWord l x = denseLabel l := by sorry

theorem letterSite_here (hn : 0<n) (hk : k<n) : letterSite hn k = ⟨k,hk⟩ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Marked Shape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem markedShape_bijective (k D : ℕ) : Function.Bijective (markedShape (k:=k) (D:=D)) := by sorry

theorem stream_from (hw : rackWidth n D D ≤ N) (hk : k<n)
    (P : SYT μ) (G : SSYT μ D) (x : Word n D) :
    slot (streamLayout D ⟨k,hk⟩ hw) (streamRest D ⟨k,hk⟩ (mixedDigits P x))
      (basisPad N (startWord n D (G,x ⟨k,hk⟩))) =
    basisPad (denseSpan n D+N) (processedWord ⟨μ,G,P⟩ x) := by sorry

theorem stream_to (hw : rackWidth n D D ≤ N) (hk : k<n)
    (P : SYT μ) (r : LetterResults μ D) (x : Word n D) :
    slot (streamLayout D ⟨k,hk⟩ hw) (streamRest D ⟨k,hk⟩ (mixedDigits P x))
      (basisPad N (finalWord n D r)) =
    basisPad (denseSpan n D+N) (processedWord (growLabel P r) x) := by sorry

theorem stream_column {R : BlockFlow N} (hw : rackWidth n D D ≤ N)
    (hr : OnGT n D D R) (hk : k<n) (P : SYT μ) (G : SSYT μ D) (x : Word n D) :
    (R.lane (streamLayout D ⟨k,hk⟩ hw)).step
      (basisPad _ (processedWord ⟨μ,G,P⟩ x))
      (realColumn (gtMatrix μ D) (fun r => basisPad _ (processedWord (growLabel P r) x))
        (G,x ⟨k,hk⟩)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (amplitude G P (firstLetters hk x):ℂ) • basisPad N (processedWord ⟨μ,G,P⟩ x) := by sorry

theorem wordState_new (N : ℕ) (hk : k<n) (x : Word n D) :
    wordState N hk x = ∑ μ : Shape k,∑ P : SYT μ,∑ r : LetterResults μ D,
      (amplitude r.2 (grow r.1.property P) (firstLetters hk x):ℂ) •
        basisPad N (processedWord (growLabel P r) x) := by sorry

theorem wordState_section (N : ℕ) (hk : k<n) (P : SYT μ) (x : Word n D) :
    (∑ r : LetterResults μ D, (amplitude r.2 (grow r.1.property P) (firstLetters hk x):ℂ) •
        basisPad N (processedWord (growLabel P r) x)) =
    ∑ G : SSYT μ D, (amplitude G P (firstLetters hk.le x):ℂ) •
      realColumn (gtMatrix μ D)
        (fun r => basisPad N (processedWord (growLabel P r) x)) (G,x ⟨k,hk⟩) := by sorry

theorem wordState_step {R : BlockFlow N} (hw : rackWidth n D D ≤ N)
    (hr : OnGT n D D R) (hk : k<n) (x : Word n D) :
    (R.lane (streamLayout D ⟨k,hk⟩ hw)).step (wordState _ hk.le x) (wordState _ hk x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Empty
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    amplitude G P y = 1 := by sorry

theorem empty_word_label (D : ℕ) : ∃ l : SchurLabel 0 D, ∀ l', l'=l := by sorry

theorem wordState_zero (N : ℕ) (x : Word n D) :
    wordState N (Nat.zero_le n) x =
      basisPad N (streamWord n D 0 (fun i => (x i).val)) := by sorry

theorem wordState_done (N : ℕ) (x : Word n D) :
    wordState N (Nat.le_refl n) x =
      ∑ l : SchurLabel n D,(amplitude l.2.1 l.2.2 x:ℂ) • basisPad N (denseLabel l) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Traversal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (wordState _ hk x) := by sorry

theorem letterCircuit_action (hn : 0<n) (D t : ℕ) :
    ∃ R : BlockFlow (letterRoom n D t),
      R.Implements (letterCircuit hn D t) (n*(D*((2:ℝ)^t)⁻¹)) ∧
      ∀ x : Word n D, R.step (basisPad _ (streamWord n D 0 (fun i => (x i).val)))
        (realColumn (youngTable n D) (fun l => basisPad _ (denseLabel l)) x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Dense Schur
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem denseFitLeft (n D t : ℕ) : denseInWidth n D ≤ denseSchurWidth n D t := by sorry

theorem denseFitMid (n D t : ℕ) : letterRoom n D t ≤ denseSchurWidth n D t := by sorry

theorem denseFitRight (n D t : ℕ) : denseOutWidth n D ≤ denseSchurWidth n D t := by sorry

theorem denseSchurFit (n D t : ℕ) : SchurCode.wires n D ≤ denseSchurWidth n D t := by sorry

def denseSchur (hn : 0<n) (D t : ℕ) : Circuit (denseSchurWidth n D t) :=
  widen (denseFitLeft n D t) (denseIn n D) ++
  widen (denseFitMid n D t) (letterCircuit hn D t) ++
  dagger (widen (denseFitRight n D t) (dagger (denseOut n D)))

theorem widen_padded {F : Circuit m} {x : Bits a} {y : Bits b}
    (hw : m≤N) (ha : a≤m) (hb : b≤m) (h : run F (basisPad m x) = basisPad m y) :
    run (widen hw F) (basisPad N x) = basisPad N y := by sorry

def SchurColumns (n D : ℕ) (R : BlockFlow N) : Prop :=
  ∀ x : Word n D, R.step (basisPad N (SchurCode.input x))
    (realColumn (youngTable n D) (fun l => basisPad N (SchurCode.output l)) x)

theorem denseSchur_action (hd : 2≤D) (hu : D≤n) (t : ℕ) :
    ∃ R : BlockFlow (denseSchurWidth n D t),
      R.Implements (denseSchur (by omega : 0<n) D t) (n*(D*((2:ℝ)^t)⁻¹)) ∧
      SchurColumns n D R := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Dense Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => denseSchurWidth (n' q) (D' q) (t' q)) := by sorry

theorem denseSchur_print (hn : Fast n') (hD : Fast D') (ht : Fast t')
    (hd : ∀ q, 2≤D' q) (hu : ∀ q, D' q≤n' q) :
    Uniform parameters (fun q => denseSchurWidth (n' q) (D' q) (t' q))
      (fun q => denseSchur (show 0<n' q by have := hd q;have := hu q;omega)
        (D' q) (t' q)) := by sorry

def denseFactor := 1000110 + 2*rankBudget

theorem denseSchur_cost (hd : 2≤D) (hu : D≤n) (t : ℕ) :
    (denseSchur (show 0<n by omega) D t).length ≤
      denseFactor*n*(D+3)^4*(plannedScale n D t)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Schur Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (h : m≤N) (hw : wires n D ≤ m) : SchurColumns n D (R.lift h) := by sorry

theorem SchurColumns.valid {R : BlockFlow N} (hr : SchurColumns n D R)
    (h : wires n D ≤ N) {u v : Space (wires n D)}
    (hu : (schur Main.data n D).valid u v) :
    R.step (ReachPad h u) (ReachPad h v) := by sorry

theorem SchurColumns.clean {R : BlockFlow (wires n D + m)} {C : Circuit (wires n D + m)}
    (hr : SchurColumns n D R) (hc : R.Implements C δ)
    {u v : Space (wires n D)} (hu : (schur Main.data n D).valid u v) (hn : ‖u‖=1) :
    ‖run C (Model.clean _ m u) - Model.clean _ m v‖ ≤ δ := by sorry

theorem packet_padded (hw : wires n (min n D) ≤ N) (x : Word n D) :
    realColumn (youngTable n D) (fun l => basisPad (width (Ledger n D)+N) (physicalLabel l)) x =
    realColumn (youngTable n (min n D))
      (fun j => basisPad (width (Ledger n D)+N)
        (join (ledgerBits (wordPacket x).1) (output j))) (wordPacket x).2 := by sorry

def PacketColumns (n D : ℕ) (R : BlockFlow N) : Prop :=
  ∀ x : Word n D, R.step (basisPad N (physicalWord x))
    (realColumn (youngTable n D) (fun l => basisPad N (physicalLabel l)) x)

theorem SchurColumns.packet {R : BlockFlow N} (hr : SchurColumns n (min n D) R)
    (hw : wires n (min n D) ≤ N) : PacketColumns n D (R.beside (width (Ledger n D))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => insertionDepth (n' z) (D' z) (q' z)) := by sorry

theorem depth_error (n D : ℕ) (hq : 0<q) :
    (n:ℝ)*(D*((2:ℝ)^insertionDepth n D q)⁻¹) ≤ 1/(q:ℝ) := by sorry

def precisionSize (n q : ℕ) := bits n + bits q + 1

theorem depth_digits (hu : D≤n) (q : ℕ) :
    plannedScale n D (insertionDepth n D q) ≤ 5*precisionSize n q := by sorry

theorem precisionSize_log (hn : 2≤n) (hq : 10≤q) :
    (precisionSize n q:ℝ) ≤ (8/Real.log 2)*Real.log (2*(n:ℝ)*q) := by sorry

theorem precisionSize_pos (n q : ℕ) : 1≤precisionSize n q := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    width (Ledger n D) + wires n (min n D) ≤ bchCoreWidth n D q := by sorry

theorem bchCore_action (hn : 2≤n) (hd : 2≤D) (hq : 0<q) :
    ∃ R : BlockFlow (bchCoreWidth n D q),
      R.Implements (bchCore (by omega : 0<n) D q) (1/(q:ℝ)) ∧ PacketColumns n D R := by sorry

theorem bchCoreWidth_fast (hn : Fast n') (hD : Fast D') (hq : Fast q') :
    Fast (fun z => bchCoreWidth (n' z) (D' z) (q' z)) := by sorry

theorem bchCore_print (hn : Fast n') (hD : Fast D') (hq : Fast q')
    (hp : ∀ z, 2≤n' z) (hd : ∀ z, 2≤D' z) :
    Uniform parameters (fun z => bchCoreWidth (n' z) (D' z) (q' z))
      (fun z => bchCore (show 0<n' z by have := hp z;omega) (D' z) (q' z)) := by sorry

def bchUnit (n D : ℕ) := n*(min n D+3)^4*(bits n+bits D+1)
def bchRate (C n D q p : ℕ) := C*bchUnit n D*(precisionSize n q)^p
def coreFactor := denseFactor*5^5

theorem bchCore_cost (hn : 2≤n) (hd : 2≤D) (q : ℕ) :
    (bchCore (show 0<n by omega) D q).length ≤ bchRate coreFactor n D q 5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (z+wires n d) n (bits d) (packetOutSymbols z n d) := by sorry

theorem packetOutSymbols_read {m : SchurLabel n d} (hx : AtBits v z (output m)) :
    storesLetters v (packetOutSymbols z n d) (tableauSymbols m.2.1) := by sorry

/-- Copy the row and column fields verbatim and replace just the letter. -/
def packetOutCell (z n D : ℕ) (A : DataBank) (i : ℕ) :=
  joinAt (bits n+bits n) (wordAt z (gridRecordWidth n D) i) (A i)

def packetOutWrite (z n D d : ℕ) (A : DataBank) :=
  joinAt (compactCellsSize n d) (interleave (gridRecordWidth n d) (packetOutCell z n D A))
    (fun j => z+compactCellsSize n D+j)

theorem packetOutWrite_safe (hz : z+wires n D ≤ N) (ha : Available N n (bits d) A) :
    Accepts N (wires n d) (packetOutWrite z n D d A) := by sorry

theorem packetOutWrite_read {m : SchurLabel n D} {k : SchurLabel n d}
    (hs : standardIn m = standardIn k)
    (hc : ∀ i, (rawLabel m i).1 = (rawLabel k i).1)
    (hx : AtBits v z (output m)) (ha : storesLetters v A (tableauSymbols k.2.1)) :
    Reads v (packetOutWrite z n D d A) (output k) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Gather
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (wires n d) n (bits d) (packetOutSymbols 0 n d) := by sorry

theorem packetOutGather_ready (n d : ℕ) :
    Accepts (wires n d + ledgerGatherSize n d) (packetOutSpan n d)
      (packetOutGatherPorts n d) := by sorry

theorem packetOutWires_pos (hn : 2≤n) (hd : 2≤d) : 0<wires n d := by sorry

def packetOutGather (hn : 2≤n) (hd : 2≤d) : BinaryMap (wires n d) (packetOutSpan n d) where
  count := ledgerGatherSize n d
  rows := ledgerGatherRows (wires n d) n d (packetOutSymbols 0 n d)
  out := packetOutGatherPorts n d
  pos := Nat.add_pos_right _ (packetOutWires_pos hn (le_min hn hd))
  safe := ledgerGather_safe (packetOutSource _ _)
  ready := packetOutGather_ready _ _

theorem packetOutGather_action (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    ComputesBits (packetOutGather hn hd) (output m) (physicalLabel m) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (packetOutSpan n d+2) n (bits (n+1)) (packetOutRank n d) := by sorry

theorem packetOutRank_read {m : SchurLabel n d} (hz : FixedPair v (packetOutSpan n d))
    (hx : AtBits v (width (Ledger n d)) (output (rankLabel m))) :
    WordBank v (packetOutRank n d) (LabelRank.rank (tableauSymbols m.2.1)) := by sorry

def packetOutScatterPorts (n d : ℕ) :=
  packetOutWrite (width (Ledger n d)) n (min n d) d (ledgerScatterBank (packetOutSpan n d+2) n d)

theorem packetOutScatter_ready (n d : ℕ) :
    Accepts (packetOutSpan n d + (2+ledgerScatterSize n d)) (wires n d)
      (packetOutScatterPorts n d) := by sorry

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
    ComputesBits (packetOutScatter hn hd) (physicalLabel m) (output m) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Ports TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => gridRecordWidth (f q) (g q)) := by sorry

theorem packetOutWires_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => wires (f q) (g q)) := by sorry

theorem packetOutSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => packetOutSpan (f q) (g q)) := by sorry

theorem packetOutSymbols_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => packetOutSymbols (l q) (f q) (g q)) := by sorry

theorem packetOutRank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => packetOutRank (f q) (g q)) := by sorry

theorem packetOutWrite_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hS : BinaryBank S) :
    TableBits (fun q => packetOutWrite (l q) (f q) (e q) (g q) (S q)) := by sorry

theorem packetOutGatherPorts_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => packetOutGatherPorts (f q) (g q)) := by sorry

theorem packetOutScatterPorts_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => packetOutScatterPorts (f q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem packetOut_eq (hn : 2≤n) (hd : 2≤d) : packetOut n d = packetOutBody hn hd := by sorry

theorem packetOutIn (n d : ℕ) :
    width (Ledger n d) + wires n (min n d) ≤ packetOutWidth n d := by sorry

theorem packetOutOut (n d : ℕ) : wires n d ≤ packetOutWidth n d := by sorry

theorem packetOut_transport (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    basisTransport (packetOut n d) (packetOutIn n d) (packetOutOut n d)
      (physicalLabel m) (output m) := by sorry

theorem packetOut_run (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (packetOut n d) (basisPad (packetOutWidth n d) (physicalLabel m)) =
      basisPad (packetOutWidth n d) (output m) := by sorry

theorem packetOut_reverse (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (dagger (packetOut n d)) (basisPad (packetOutWidth n d) (output m)) =
      basisPad (packetOutWidth n d) (physicalLabel m) := by sorry

theorem packetOutWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => packetOutWidth (f q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryPrinted (fun q => packetOutGather (hn q) (hd q)) := by sorry

theorem packetOutScatter_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => packetOutScatter (hn q) (hd q)) := by sorry

theorem packetOut_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => packetOutWidth (f q) (g q))
      (fun q => packetOut (f q) (g q)) := by sorry

theorem packetOut_reverse_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => packetOutWidth (f q) (g q))
      (fun q => dagger (packetOut (f q) (g q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ledgerSpace n d ≤ 1160*packetInScale n d := by sorry

theorem packetIn_sharp (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length ≤ 13865*packetInScale n d ∧
      packetInWidth n d ≤ 1171*packetInScale n d := by sorry

theorem packetIn_bound_sharp (hn : 2≤n) (hd : 2≤d) :
    (packetIn n d).length ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 ∧
      packetInWidth n d ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 := by sorry

theorem packetIn_reverse_bound_sharp (hn : 2≤n) (hd : 2≤d) :
    (dagger (packetIn n d)).length ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      packetOutWidth n d ≤ 1168*packetInScale n d := by sorry

theorem packetOut_bound (hn : 2≤n) (hd : 2≤d) :
    (packetOut n d).length ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 ∧
      packetOutWidth n d ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 := by sorry

theorem packetOut_reverse_bound (hn : 2≤n) (hd : 2≤d) :
    (dagger (packetOut n d)).length ≤ 14000*n*(bits d+bits n+1)*(bits n+1)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Schur
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem bchFitLeft (n D t : ℕ) : packetInWidth n D ≤ bchSchurWidth n D t := by sorry

theorem bchFitMid (n D t : ℕ) : bchCoreWidth n D t ≤ bchSchurWidth n D t := by sorry

theorem bchFitRight (n D t : ℕ) : packetOutWidth n D ≤ bchSchurWidth n D t := by sorry

theorem bchSchurFit (n D t : ℕ) : SchurCode.wires n D ≤ bchSchurWidth n D t := by sorry

def bchSchur (hn : 0<n) (D t : ℕ) : Circuit (bchSchurWidth n D t) :=
  widen (bchFitLeft n D t) (packetIn n D) ++
  widen (bchFitMid n D t) (bchCore hn D t) ++
  dagger (widen (bchFitRight n D t) (dagger (packetOut n D)))

theorem bchSchur_action (hn : 2≤n) (hd : 2≤D) (ht : 0<t) :
    ∃ R : BlockFlow (bchSchurWidth n D t),
      R.Implements (bchSchur (by omega : 0<n) D t) (1/(t:ℝ)) ∧
      SchurColumns n D R := by sorry

theorem bchSchurWidth_fast (hn : Fast n') (hD : Fast D') (ht : Fast t') :
    Fast (fun q => bchSchurWidth (n' q) (D' q) (t' q)) := by sorry

theorem bchSchur_print (hn : Fast n') (hD : Fast D') (ht : Fast t')
    (hp : ∀ q, 2≤n' q) (hd : ∀ q, 2≤D' q) :
    Uniform parameters (fun q => bchSchurWidth (n' q) (D' q) (t' q))
      (fun q => bchSchur (show 0<n' q by have := hp q;omega)
        (D' q) (t' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (81*coreFactor)*bchAmount n D*(precisionSize n q)^5 := by sorry

theorem bchIO_sharp (hd : 2≤D) (n q : ℕ) :
    14000*n*(bits D+bits n+1)*(bits n+1)^2 ≤
      42000*bchAmount n D*(precisionSize n q)^5 := by sorry

theorem bchSchur_cost (hn : 2≤n) (hd : 2≤D) (q : ℕ) :
    (bchSchur (show 0<n by omega) D q).length ≤
      bchBudget*bchAmount n D*(precisionSize n q)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (fun z => bchWidth (callParse z)) (fun z => bchProgram (callParse z)) := by sorry

theorem bchProgram_uniform : Uniform params bchWidth bchProgram := by sorry

theorem bchProgram_inverse : Uniform params bchWidth (fun x => dagger (bchProgram x)) := by sorry

theorem bchProgram_cost (x : Instance) (hn : 2≤x.1) (hd : 2≤x.2.1) :
    (bchProgram x).length ≤ bchBudget*bchAmount x.1 x.2.1*(precisionSize x.1 x.2.2)^5 := by sorry

theorem bchProgram_action (x : Instance) (hn : 2≤x.1) (hd : 2≤x.2.1) (hq : 0<x.2.2) :
    ∃ R : BlockFlow (bchWidth x), R.Implements (bchProgram x) (1/(x.2.2:ℝ)) ∧
      SchurColumns x.1 x.2.1 R := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Generated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem bchCost_nonneg (n D : ℕ) : 0≤bchCost n D := by sorry

theorem bchAmount_eq (n D : ℕ) : (bchAmount n D:ℝ) = bchCost n D := by sorry

theorem bchConstant_pos : 0<bchConstant := by sorry

theorem bchProgram_rate (x : Instance) (hn : 2≤x.1) (hd : 2≤x.2.1) (hq : 10≤x.2.2) :
    ((bchProgram x).length:ℝ) ≤ bchCost x.1 x.2.1 *
      (bchConstant * Real.log (2*(x.1:ℝ)*x.2.2)^(5:ℝ)) := by sorry

theorem bch_generated : FourierSchur.Uniform.generated (schur Main.data)
    (fun n D => 2≤n ∧ 2≤D) bchCost bchConstant 5 := by sorry

theorem bch_occupied : OccupiedGenerated bchCost bchConstant 5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    10 ≤ ⌈1/ε⌉₊ ∧ 1/(⌈1/ε⌉₊:ℝ) ≤ ε ∧ (⌈1/ε⌉₊:ℝ) ≤ 2/ε := by sorry

theorem bchRequest_log (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) :
    0 ≤ Real.log (2*(n:ℝ)*(2*(⌈1/ε⌉₊:ℝ))) ∧
    Real.log (2*(n:ℝ)*(2*(⌈1/ε⌉₊:ℝ))) ≤ 8*Real.log (n/ε) := by sorry

theorem bch_compact_rate (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10) :
    ((bchProgram (schurTighter (bchRequest n D ε))).length:ℝ) ≤
      bchCost n D * (bchConstant*8^5*Real.log (n/ε)^5) := by sorry

end FourierSchur.SmallUniform

end
end
