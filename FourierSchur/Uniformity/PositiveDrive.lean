import FourierSchur.Uniformity.PositiveRecord
import FourierSchur.CircuitAssembly.CountControl
import FourierSchur.Uniformity.RefinementAmplify
import FourierSchur.CircuitAssembly.StablePrint

-- Small Uniform Chronology Positive Drive
section

/-! # Produce a bit and save its conditional matrix update -/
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

variable {U V₀ : ℕ → Bits a} {s₀ : Fin m → Bits b} {z₀ z₁ : Bits m}

variable {F : BinaryMap (a+b) w} {G : BinaryMap (a+b+1) a}

theorem psTwo_pad (u : Bits a) (x : Bits b) (f : Bool) (e : ℕ) :
    ket (psTwo u x f e (zeros a)) =
    basisPad (psStride a b e+a) (join (join u x) (psFlag f)) := by
  have heq (z : Bits (psStride a b e+a)) : ket z=basisPad _ z := by
    rw [basisPad_eq le_rfl,ReachPad_self]
  rw [heq,psTwo,psRecord,basisPad_trailing,basisPad_trailing]

def psDrive (hf : psNeeded F p≤psStride a b e+a) (hg : G.count+3≤e) :=
  psSpin (G.pos.trans_le (Nat.le_add_right ..)) hf ++ psLoad hg

theorem psDrive_ok (hf : psNeeded F p≤psStride a b e+a) (hg : G.count+3≤e) :
    ∃ R : BlockFlow (psStride a b e+a),
    R.Implements (psDrive hf hg) ((2:ℝ)^p)⁻¹ ∧
    ∀ (u : Bits a) (x : Bits b) (y : BitVec w) (v : Bool → Bits a),
    ComputesBits F (join u x) (code y) →
    (∀ f, ComputesBits G (join (join u x) (psFlag f)) (v f)) →
    R.step (ket (psTwo u x false e (zeros a)))
      (∑ f : Bool, psAmp y f • ket (psTwo u x f e (v f))) := by
  obtain ⟨R,hr,hs⟩ := psSpin_ok (G.pos.trans_le (Nat.le_add_right ..)) hf
  refine ⟨_,(hr.append (BlockFlow.strict_ok (psLoad hg))).mono (by rw [add_zero]),?_⟩

  intro u x y v hx hv
  have he : psFlag false=zeros 1 := rfl
  rw [psTwo_pad,he,basisPad_trailing]
  refine ⟨_,hs _ y hx,?_⟩
  exact BlockFlow.weighted (R:=BlockFlow.strict (psLoad hg)) (psAmp y)
    (fun f => psLoad_run hg (hv f))

theorem psDrive_cost (hf : psNeeded F p≤psStride a b e+a) (hg : G.count+3≤e) :
    0<(psDrive hf hg).length ∧ (psDrive hf hg).length ≤
      36*(a+b+w+F.count+G.count+2)+(positiveCoin w p).length := by
  have hx := psSpin_cost (G.pos.trans_le (Nat.le_add_right ..)) hf
  have hy := psLoad_cost hg
  rw [psDrive,List.length_append]
  omega

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Layout
section

/-! # Embedding the two-mode rotation with a common workspace for its vacuum -/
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

open CountLayout (embed)
open CountVacuum (tensor)
open ShuffleLift (slot slot_ket)
open MPSControl (loaded_at)

theorem mdEmbed (v : Space (n+k)) (b : ℕ) :
    embed (CountLayout.append n k b) v = ReachPad (show n+k ≤ n+(k+b) by omega) v := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun w => v x • w)
  obtain ⟨y,z,rfl⟩ := pack_surj (flat n k) x
  change slot (promote (flat n (k+b)) (flat k b)) (zeros b) (ket (pack (flat n k) y z)) = _
  rw [slot_ket,pack_promote,← basisPad_eq]
  change ket (join z (join y (zeros b))) = basisPad _ (join z y)
  rw [← PSTail.pad_self,← basisPad_assoc,basisPad_trailing]

theorem mdTensor (v : Space n) (w : Space k) (b : ℕ) :
    tensor v (clean k b w) = embed (CountLayout.append n k b) (tensor v w) := by
  apply (split (CountLayout.append n k b)).injective
  apply PiLp.ext
  intro y
  rw [CountLayout.block]
  apply (split (flat n k)).injective
  apply PiLp.ext
  intro x
  have hz : clean k b w (pack (flat k b) y x) =
      (if y = zeroBits b then w else (0:Space k)) x := by
    rw [← split_pack]
    exact congrArg (fun z : Space k => z x) (clean_block w y)
  rw [CountLayout.append,split_promote,tensor,loaded_at,hz]
  by_cases h : y = zeroBits b
  · rw [if_pos h,if_pos h,tensor,loaded_at]
  · simp [h]

theorem mdZero (h : n≤m) :
    ReachPad h (ket (zeroBits n)) = ket (zeroBits m) := by
  rw [ReachPad_ket]
  congr 1
  funext i
  split <;> rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Flow
section

/-! # Composable coherent implementation of the canonical history map -/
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

theorem target_norm (J : Tableau n d) (hw : rfPrefixSpan n d ≤ m) :
    ‖psTailTarget m J‖ = 1 := by
  apply psVec_norm (fun T => rfPrefixBits J n T) (Canonical.vectors J.1 J.2).coeff _
    (Canonical.vectors J.1 J.2).norm_sq hw
  exact fun _ _ e => psHistory_injective J (COneCoherent.join_inj e).2

theorem source_norm (ha : compactCellsSize n d ≤ m) (ψ : Tableau n d → ℂ) :
    ‖∑ J, ψ J • basisPad m (decodeData J)‖ = ‖WithLp.toLp 2 ψ‖ :=
  norm_basis (Reach.zeroFill m ∘ decodeData) ((fill_inj ha).comp psData_injective) ψ

theorem target_sum_norm (hm : 0<m) (hw : rfPrefixSpan n d ≤ m) (ψ : Tableau n d → ℂ) :
    ‖∑ J, ψ J • psTailTarget (copyRoom m (compactCellsSize n d)) J‖ = ‖WithLp.toLp 2 ψ‖ := by
  have ha : compactCellsSize n d ≤ m := (Nat.le_add_right ..).trans hw
  have he : run (copy hm ha) (∑ J, ψ J • psTailTarget (copyRoom m (compactCellsSize n d)) J) =
      ReachPad (active_fit m (compactCellsSize n d)) (∑ J, ψ J •
        slot (flat m (compactCellsSize n d)) (decodeData J) (psTailTarget m J)) := by
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl fun J _ => congrArg _ (target_copy hm ha hw J)
  rw [← (run (copy hm ha)).norm_map,he,LinearIsometry.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [weighted_norm_sq decodeData psData_injective (psTailTarget m) ψ,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun J _ => by rw [target_norm J hw,one_pow,mul_one]

theorem source_fit (N n d : ℕ) :
    compactCellsSize n d ≤ psCoherentRoom N n d :=
  (Nat.le_add_left ..).trans (active_fit (psTailRoom N n) (compactCellsSize n d))

end PSTail

def psCoherentFlow (n d h : ℕ) (hN : psSpan n d h + n*bits n ≤ N) :
    BlockFlow (psCoherentRoom N n d) where
  step x y := ∃ ψ : Tableau n d → ℂ,
    x = ∑ J, ψ J • basisPad (psCoherentRoom N n d) (decodeData J) ∧
    y = ∑ J, ψ J • psTailTarget (psCoherentRoom N n d) J
  zero := ⟨0,by simp,by simp⟩
  add := by
    rintro _ _ _ _ ⟨ψ,rfl,rfl⟩ ⟨φ,rfl,rfl⟩
    exact ⟨ψ+φ, by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib],
      by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]⟩
  scale := by
    rintro c _ _ ⟨ψ,rfl,rfl⟩
    exact ⟨fun J => c * ψ J,by simp only [Finset.smul_sum,mul_smul],
      by simp only [Finset.smul_sum,mul_smul]⟩
  norm := by
    rintro _ _ ⟨ψ,rfl,rfl⟩
    exact (PSTail.target_sum_norm (PSTail.room_pos N n) (PSTail.prefix_fit hN) ψ).trans
      (PSTail.source_norm (PSTail.source_fit N n d) ψ).symm

theorem psCoherentFlow_step (hN : psSpan n d h + n*bits n ≤ N) (J : Tableau n d) :
    (psCoherentFlow n d h hN).step (basisPad (psCoherentRoom N n d) (decodeData J))
      (psTailTarget (psCoherentRoom N n d) J) := by
  refine ⟨fun I => if I = J then 1 else 0,?_,?_⟩ <;> simp [ite_smul]

theorem psCoherentFlow_ok {P A Q : Circuit N} (L : ℕ)
    (hN : psSpan n d (4*L) + n*bits n ≤ N)
    (hp : psKeysClose n d (4*L) false P δ) (ha : psSortExact n d (4*L) A)
    (hq : psKeysClose n d (4*L) true Q δ) (hδ : 0≤δ) :
    (psCoherentFlow n d (4*L) hN).Implements (psCoherentTail n d (4*L) hN P A Q)
      (2*δ + (n:ℝ)/((2:ℝ)^L)^2) := by
  rintro _ _ ⟨ψ,rfl,rfl⟩
  rw [PSTail.source_norm (PSTail.source_fit N n d)]
  exact psCoherentTail_run L hN hp ha hq hδ ψ

theorem psCoherent_fit (hN : psSpan n d h + n*bits n ≤ N) :
    rfPrefixSpan n d ≤ psCoherentRoom N n d :=
  (PSTail.prefix_fit hN).trans ((Nat.le_add_right ..).trans (PSTail.active_fit _ _))

theorem psCoherentFlow_rf (hN : psSpan n d h + n*bits n ≤ N) (J : Tableau n d) :
    (psCoherentFlow n d h hN).step
      (basisPad (psCoherentRoom N n d) (join (decodeData J) (zeros (n*bits n))))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T : ℂ) •
        basisPad (psCoherentRoom N n d) (rfPrefixBits J n T)) := by
  rw [basisPad_trailing]
  exact psCoherentFlow_step hN J

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Restore
section

/-! # Reading flags in sorted order and returning sorted flags to their original cells -/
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

abbrev span (n d h : ℕ) := n*psOrderWidth n d h
def records (n d h : ℕ) := wordAt 0 (psOrderWidth n d h)

theorem records_safe (n d h : ℕ) :
    Available (span n d h) n (psOrderWidth n d h) (records n d h) := by
  simpa only [records,span,Nat.zero_add] using wordAt_before 0 n (psOrderWidth n d h)

def extract (n d h : ℕ) (hn : 2≤n) : BinaryMap (span n d h) n :=
  BinaryMap.wiring (by omega) (fun i => records n d h i 0)
    (fun i hi => records_safe n d h i hi 0 (psOrderWidth_pos _ _ _))

theorem extract_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (extract n d h hn) (psOrderBits c J K Z)
      (Z ∘ order (psOrderSites c J) K) := by
  intro v hv _ i
  have ht := packAt (x:=psOrderEntry c J K Z) hv i
  exact (readsJoint.mp (readsJoint.mp ht).1).1 0

def tag (n d h i : ℕ) := beyond (psPayloadWidth n) (records n d h i)
def flag (n d h i : ℕ) := fun _ : ℕ => span n d h+i

theorem inputs_safe (n d h : ℕ) :
    ReadyRows (span n d h+n) (bits (n+1)) 1 n (tag n d h) (flag n d h) := by
  constructor
  · intro i hi
    apply Accepts.weaken _ (Nat.le_add_right (span n d h) n)
    exact beyond_safe (records_safe n d h i hi) (Nat.add_le_add_left (Nat.le_add_right ..) _)
  · exact fun _ hi _ _ => Nat.add_lt_add_left hi _

def restore (n d h : ℕ) (hn : 2≤n) : BinaryMap (span n d h+n) n where
  count := stableCost n (bits (n+1)) 1
  rows := stableRows (span n d h+n) n (bits (n+1)) 1 (tag n d h) (flag n d h)
  out i := stableBank (span n d h+n) n (bits (n+1)) 1 (tag n d h) (flag n d h) i 0
  pos := by omega
  safe := stable_safe (inputs_safe n d h)
  ready := fun i hi => (stable_ranges (stable_before (inputs_safe n d h))).1 i hi 0 (by decide)

def jobs (σ : Equiv.Perm (Fin n)) (Z : Bits n) : RoutingRecord.Data (bits (n+1)) 1 n :=
  fun i => (⟨(σ i).val,((σ i).isLt.trans (Nat.lt_succ_self n)).trans_le (Nat.le_pow_clog (by decide) _)⟩,
    ⟨(Z (σ i)).toNat,flagFits _⟩)

theorem jobs_read {c : Bool} {J : Tableau n d} {K : Keys n h} {Z W : Bits n}
    (hx : AtBits v 0 (join (psOrderBits c J K W) (Z ∘ order (psOrderSites c J) K))) :
    RecordInputs v (jobs (order (psOrderSites c J) K) Z) (tag n d h) (flag n d h) := by
  obtain ⟨hs,hz⟩ := at_join.mp hx
  rw [Nat.zero_add] at hz
  intro i
  have he := packAt (x:=psOrderEntry c J K W) hs i
  refine ⟨as_nat_tap.mp (readsJoint.mp (readsJoint.mp he).2).1,?_⟩
  exact (readsFlag (v:=v) (X:=flag n d h i.val) (Z (order (psOrderSites c J) K i))).mp (fun _ => hz i)

theorem jobs_inverse (σ τ : Equiv.Perm (Fin n)) (Z : Bits n)
    (ho : ∀ i j, i ≤ j → (jobs σ Z (τ i)).1 ≤ (jobs σ Z (τ j)).1) (i : Fin n) :
    σ (τ i) = i := by
  have hi : Monotone (σ ∘ σ.symm) := by
    intro a b hab
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hab
  have he := Tuple.unique_monotone (f:=σ) (σ:=τ) (fun a b hab => ho a b hab) hi
  exact (congrFun he i).trans (σ.apply_symm_apply i)

theorem restore_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z W : Bits n) :
    ComputesBits (restore n d h hn)
      (join (psOrderBits c J K W) (Z ∘ order (psOrderSites c J) K)) Z := by
  intro v hv hu i
  obtain ⟨τ,_,ht,ho,_⟩ := stable_output (jobs_read hv) hu
  have he := (readsFlag (Z (order (psOrderSites c J) K (τ i)))).mpr (ht i).1 0
  exact he.trans (congrArg Z (jobs_inverse _ τ Z ho i))

end PSAppend
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Read
section

/-! # Projected key and block fields of an addressed refinement record -/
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

def keyAt (n : ℕ) (X : ℕ → ℕ) := beyond (bits (n+1)) (beyond (psPayloadWidth n) X)
def blockAt (n : ℕ) (X : ℕ → ℕ) := beyond (bits n) (keyAt n X)

theorem readKeyAt (c : Bool) (i : Fin n) (hx : Reads v X (psOrderEntry c J K Z i)) :
    Reads v (keyAt n X)
      (join (code ((psOrderSites c J).col (RefineCode.order (psOrderSites c J) K i)))
        (join (code (BitVec.ofFin (K (RefineCode.order (psOrderSites c J) K i))))
          (code ((psOrderSites c J).letter (RefineCode.order (psOrderSites c J) K i))))) :=
  (readsJoint.mp (readsJoint.mp hx).2).2

theorem keyAt_safe (hx : Accepts N (psOrderWidth n d h) X) :
    Accepts N (psKeyWidth n d h) (keyAt n X) :=
  (split_safe (w:=bits (n+1)) (d:=psKeyWidth n d h)
    (split_safe (w:=psPayloadWidth n) (d:=bits (n+1)+psKeyWidth n d h) hx).2).2

theorem blockAt_safe (hx : Accepts N (psOrderWidth n d h) X) :
    Accepts N (psBlockWidth d h) (blockAt n X) :=
  (split_safe (w:=bits n) (d:=psBlockWidth d h) (keyAt_safe hx)).2

theorem readBlock (c : Bool) (i : Fin n) (hx : Reads v X (psOrderEntry c J K Z i)) :
    Encodes v (psBlockWidth d h) (blockAt n X)
      (blockKey (psOrderSites c J) K (RefineCode.order (psOrderSites c J) K i)).val := by
  let P := psOrderSites c J
  let j := RefineCode.order P K i
  have h₁ := readsJoint.mp (readsJoint.mp (readKeyAt c i hx)).2
  have h₂ : Encodes v h (blockAt n X) (K j).val := (readsKey _).mp h₁.1
  have h₃ : Encodes v (bits d) (beyond h (blockAt n X)) (P.letter j).val :=
    (reads_word (fin_numbered _)).mp h₁.2
  intro a ha
  change v (blockAt n X a) = (field h (P.letter j).val (K j).val).testBit a
  rw [field_bits (K j).isLt]
  split
  · exact h₂ a ‹_›
  · have hu := h₃ (a-h) (by unfold psBlockWidth at ha; omega)
    rwa [beyond,Nat.add_sub_of_le (by omega)] at hu

theorem keyAt_fast (hf : Fast f) (hb : TableBits B) :
    TableBits (fun q => keyAt (f q) (B q)) :=
  fun {_} hi => beyond_fast (index_fast.comp (succ_fast.comp hf))
    (beyond_fast (psPayloadWidth_fast hf) hb) hi

theorem blockAt_fast (hf : Fast f) (hb : TableBits B) :
    TableBits (fun q => blockAt (f q) (B q)) :=
  fun {_} hi => beyond_fast (index_fast.comp hf) (keyAt_fast hf hb) hi

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Sort
section

/-! # Uniform sorting with retained addresses and its inverse -/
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

namespace PositiveRoute

theorem orderPort_fast (hf : Fast n') (hg : Fast d') (hh : Fast h') :
    BinaryBank (fun q => orderPort (n' q) (d' q) (h' q)) := by
  intro i hi j hj
  exact beyond_fast (psPayloadWidth_fast hf)
    (wordAt_fast (compactCellsSize_fast hf hg) (psOrderWidth_fast hf hg hh) hi) hj

theorem rankPort_fast (hf : Fast n') (hg : Fast d') (hh : Fast h') :
    BinaryBank (fun q => rankPort (n' q) (d' q) (h' q)) := by
  intro i hi j hj
  exact beyond_fast (index_fast.comp hf)
    (beyond_fast (bits_small.binary.comp hf) (orderPort_fast hf hg hh hi)) hj

theorem extractMap_print (hf : Fast n') (hg : Fast d') (hh : Fast h')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => extractMap (h' q) (hn q) (hd q)) := by
  have hu := TMPair.unpair.fst
  have ha := hf.comp hu
  have hb := hg.comp hu
  have hc := hh.comp hu
  have hi : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨fast_const 0,firstPair_fast,?_⟩
  intro i h
  exact joinAt_fast (psSpan_fast ha hb hc)
    (joinAt_fast (compactCellsSize_fast ha hb) hi (interleave_fast hc (rankPort_fast ha hb hc)))
    (interleave_fast (bits_small.binary.comp ha) (orderPort_fast ha hb hc)) h

end PositiveRoute

def psSort (h : ℕ) (hn : 2≤n) (hd : 2≤d) : BinaryMap (psSpan n d h) (psSortedWidth n d h) :=
  (PositiveRoute.extractMap h hn hd).comp
    ((BinaryMap.fst (compactCellsPos hn hd) (n*h)).pair (psZeroOrder n d h false hn))

theorem psSort_run (h : ℕ) (hn : 2≤n) (hd : 2≤d) (J : Tableau n d) (K : Keys n h) :
    ComputesBits (psSort h hn hd) (join (decodeData J) (psKeys K)) (psSorted J K) :=
  (PositiveRoute.extract_run h hn hd J K (fun _ => false)).comp
    ((ComputesBits.fst (compactCellsPos hn hd) _ _).pair (psZeroOrder_run hn false J K))

theorem psSort_print (hf : Fast n') (hg : Fast d') (hh : Fast h')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => psSort (h' q) (hn q) (hd q)) := by
  have hs := psSpan_fast hf hg hh
  have hc := compactCellsSize_fast hf hg
  have ho := nprod hf (psOrderWidth_fast hf hg hh)
  have ha := BinaryPrinted.fst (fun q => compactCellsPos (hn q) (hd q)) (fun q => n' q*h' q)
  exact (PositiveRoute.extractMap_print hf hg hh hn hd).comp
    (ha.pair (psZeroOrder_print hf hg hh false hn) hs hc) hs (nplus hc ho)

theorem psSort_count (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psSort h hn hd).count = (psZeroOrder n d h false hn).count :=
  Nat.zero_add _

theorem psSort_bound (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psSort h hn hd).count ≤ 51*joinMass n (psKeyWidth n d h) (psPayloadWidth n) :=
  (psSort_count h hn hd).trans_le (psZeroOrder_bound hn d h false)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Print
section

/-! # Full Definition 2.1 generation of the sequence of refining insertions -/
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

theorem rfWork_fast (hn : Fast n') (hp : Fast p') :
    Fast (fun q => rfWork (n' q) (p' q)) := rfPrecision_fast (bits_small.binary.comp hn) hp

theorem rfSlice_fast (hn : Fast n') (hd : Fast d') (hp : Fast p') :
    Fast (fun q => rfSlice (n' q) (d' q) (p' q)) :=
  nplus (rfPrefixSpan_fast hn hd) (rfChannelRoom_fast hn (bits_small.binary.comp hn) hp)

theorem rfRoom_fast (hn : Fast n') (hd : Fast d') (hp : Fast p') :
    Fast (fun q => rfRoom (n' q) (d' q) (p' q)) :=
  nplus (rfSlice_fast hn hd hp) (rfPortsWidth_fast hn hd (rfWork_fast hn hp))

theorem rfStep_print (hn : Fast n') (hd : Fast d') (hp : Fast p')
    {u : ∀ q, Fin (n' q)} (hu : Fast (fun q => (u q).val)) :
    Uniform parameters (fun q => rfRoom (n' q) (d' q) (p' q))
      (fun q => rfStep (d' q) (p' q) (u q)) := by
  have hw := rfRoom_fast hn hd hp
  have hr := widen_uniform (rfPorts_print hn hd (rfWork_fast hn hp) hu
    (fun q => (u q).isLt) (fun _ => rfPrecision_pos _ _)) hw (fun _ => rfRoomR _ _ _)
  have hs := widen_uniform (carry_uniform (rfChannel_print hn (bits_small.comp hn) hp)
    (rfPrefixSpan_fast hn hd)) hw (fun _ => rfRoomL _ _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hr hs) (TMAdjoint.uniform_dagger hr)

theorem rfStep_nonempty (d p : ℕ) (l : Fin n) : 0 < (rfStep d p l).length := by
  unfold rfStep rfRoute rfPorts
  simp only [List.length_append,widen_length]
  let F := stripLookup n d (rfWork n p) l.val (Nat.zero_lt_of_lt l.isLt) (rfPrecision_pos _ _)
  have h := window_cost (bridgeSlot F (rfPorts_lookup n d (rfWork n p))) F.safe F.ready
  exact ((F.pos.trans_le h.1).trans_le (Nat.le_add_right _ _)).trans_le
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem rfPrepare_rows (hn : 0<n) (d p : ℕ) :
    rfPrepare n d p = rowRange (fun j => rfStep d p (letterSite hn j)) n := by
  unfold rfPrepare rowRange
  apply List.flatMap_congr
  intro j hj
  have hl := List.mem_range.mp hj
  have he : letterSite hn j = ⟨j,hl⟩ := Fin.ext (min_eq_left (by omega))
  rw [rfStage,dif_pos hl,he]

theorem rfSite_fast (hn : Fast n') (ht : Fast t') (hl : ∀ q, 0<n' q) :
    Fast (fun z : ℕ => (letterSite (hl z) (t' z)).val) := by
  simp only [letterSite]
  exact min_binary ht (nat_sub.comp (hn.pair (fast_const 1)))

theorem rfRows_print (hn : Fast n') (hw : Fast N') (hl : ∀ q, 0<n' q)
    (F : ∀ q, Fin (n' q) → Circuit (N' q))
    (hg : ∀ q l, 0 < (F q l).length)
    (hp : ∀ {g : ℕ → ℕ}, Fast g → ∀ {u : ∀ z, Fin (n' (g z))}, Fast (fun z => (u z).val) →
      Uniform parameters (fun z => N' (g z)) (fun z => F (g z) (u z))) :
    Uniform parameters N' (fun q => rowRange (fun j => F q (letterSite (hl q) j)) (n' q)) := by
  let f := fun q j => F q (letterSite (hl q) j)
  have hj : Uniform parameters (fun z : ℕ => N' z.unpair.1) (indexed f) := by
    unfold indexed f
    exact hp TMPair.unpair.fst (u:=fun z : ℕ => letterSite (hl z.unpair.1) z.unpair.2)
      (rfSite_fast (hn.comp TMPair.unpair.fst) TMPair.unpair.snd (fun z => hl z.unpair.1))
  have hl' (q : ℕ) : n' q ≤ (rows f n' q).length := by
    unfold rows
    exact row_length_lower (f q) (fun _ => hg _ _) (n' q)
  have hm := uniform_range f hw hn hl' hj
  unfold rows f at hm
  unfold rowRange
  exact hm

theorem rfPrepare_print (hn : Fast n') (hd : Fast d') (hp : Fast p')
    (hl : ∀ q, 0<n' q) :
    Uniform parameters (fun q => rfRoom (n' q) (d' q) (p' q))
      (fun q => rfPrepare (n' q) (d' q) (p' q)) := by
  simp only [rfPrepare_rows (hl _)]
  exact rfRows_print hn (rfRoom_fast hn hd hp) hl (fun q => rfStep (d' q) (p' q))
    (fun _ l => rfStep_nonempty _ _ l) (fun {_} hg {_} hu =>
      rfStep_print (hn.comp hg) (hd.comp hg) (hp.comp hg) hu)
end FourierSchur.SmallUniform

end
end

-- Main Count Backward
section

/-! # Restoring the plane order using the recorded permutation -/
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

def restored (m n t : ℕ) :=
  stableBank (dst m n t) m (ix m) n (wordAt (part m n t) (ix m)) (inputY n)

theorem reverse_ready (m n t : ℕ) : ReadyRows (dst m n t) (ix m) n m
    (wordAt (part m n t) (ix m)) (inputY n) :=
  ⟨wordAt_before _ _ _,fun i hi => (wordAt_before 0 m n i hi).weaken
    (by unfold dst part body; omega)⟩

def backward (hm : 2≤m) (n t : ℕ) : BinaryMap (dst m n t) (src m n) where
  count := stableCost m (ix m) n
  rows := stableRows (dst m n t) m (ix m) n (wordAt (part m n t) (ix m)) (inputY n)
  out := joinAt (m*n) (interleave n (restored m n t)) (fun i => body m n t + i)
  pos := Nat.add_pos_right _ (span_pos hm)
  safe := stable_safe (reverse_ready _ _ _)
  ready := by
    refine join_safe (interleave_safe ?_) ((seq_at _ _).weaken (by unfold dst part; omega))
    intro i hi
    have hh := stable_before (reverse_ready m n t) i hi
    exact fun j hj => hh j (hj.trans_le ((Nat.le_add_right ..).trans (Nat.le_succ _)))

theorem backward_run (hm : 2≤m) (t : ℕ) (x : Labels m) (y : Fin m → BitVec n) :
    ComputesBits (backward hm n t) (dest t x y) (source x y) := by
  intro v hx hr
  obtain ⟨hu,hσ⟩ := at_join.mp hx
  obtain ⟨ht,hl⟩ := at_join.mp hu
  have hy := (at_join.mp (at_join.mp ht).1).1
  rw [Nat.zero_add] at hσ hl
  let K := fun i => (y i).toFin
  have hh : RecordInputs v (PositiveRoute.records (Tuple.sort x) K)
      (wordAt (part m n t) (ix m)) (inputY n) := by
    intro i
    exact ⟨imageRead hσ i,(PSOrder.readsKey (K (Tuple.sort x i))).mp
      (PSOrder.packAt (x:=fun j => code (y (Tuple.sort x j))) hy i)⟩
  obtain ⟨τ,_,hv,ho,_⟩ := stable_output hh hr
  have hr' : Reads v (interleave n (restored m n t)) (data y) := by
    apply PSOrder.readsPack (x:=fun i => code (y i))
    intro i
    apply (PSOrder.readsKey (K i)).mpr
    have h := (hv i).1
    simp only [PositiveRoute.records,PositiveRoute.restore_order ho] at h
    exact h
  exact hr'.joined (reads_at hl)

end Route

end FourierSchur.MainCount

end
end

-- Main Grover Stitch
section

/-! # Coupling the lookup, amplification, and sign conversion -/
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
open ExactThree (zeroBits)
open LinearOccupationRetained (clean_zero)

def stitch (A : Circuit (n+t+(b+a))) (T : Circuit (b+a+u)) (C : Circuit n)
    (ht : 0<t) (hr : n+t+6≤r) (hu : u≤r) (hw : n+t+r+a=n+w) (p : ℕ) :
    Circuit (n+w+b) :=
  let D := queue T (n+t) hu
  align hw (place (desk (n+t+r) a b)
    (D ++ iter A (Nat.lt_add_of_pos_right ht) hr p ++ dagger D)) ++
    place (flat (n+w) b) (place (flat n w) C)

theorem stitch_length (A : Circuit (n+t+(b+a))) (T : Circuit (b+a+u)) (C : Circuit n)
    (ht : 0<t) (hr : n+t+6≤r) (hu : u≤r) (hw : n+t+r+a=n+w) (p : ℕ) :
    (stitch A T C ht hr hu hw p).length ≤
      T.length + ((2*p+1)*A.length+p*(112*(n+t)+46)) + T.length + C.length := by
  simp only [stitch,List.length_append,align_length,place_length,dagger_cost,queue_length]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add le_rfl (iter_length _ _ _ _)) le_rfl) le_rfl

theorem stitch_error (A : Circuit (n+t+(b+a))) (T : Circuit (b+a+u)) (C : Circuit n)
    (ht : 0<t) (hr : n+t+6≤r) (hu : u≤r) (hw : n+t+r+a=n+w)
    (U : Bits (b+a) → UnitaryOn (n+t)) (hA : run A = multiplex (flat (n+t) (b+a)) U)
    (i : Bits b) (j : Bits (b+a))
    (hT : run T (ket (join (join i (zeros a)) (zeros u))) = ket (join j (zeros u)))
    (hp : 1≤p) (v z y : Space n) (δ : ℝ) (hC : run C z = y)
    (hs : split (flat n t) (U j (ket (zeroBits (n+t)))) (zeroBits t) =
      (Real.sin (GridAmplification.angle p):ℂ) • v)
    (hd : ‖v-z‖ ≤ δ) :
    ‖run (stitch A T C ht hr hu hw p) (branch i (ket (zeros (n+w)))) -
      branch i (clean n w y)‖ ≤ (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by
  unfold stitch
  dsimp only
  rw [show zeros (n+w) = zeroBits (n+w) from rfl,sign_error _ C i z y hC,← ReachPad_add,
    align_error hw (by omega),show zeroBits (n+t+r+a) = zeros _ from rfl,
    ← clean_zero (n+t+r) a,← ReachPad_comp (show n≤n+t+r by omega) (Nat.le_add_right _ a),
    ReachPad_add,desk_error,← clean_zero (n+t) r,← clean_clean z t r,pair_error,
    queue_run T hu _ _ hT,queue_run T hu _ _ hT]
  exact iter_error A U hA ht hr hp j v z δ hs hd

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Drive Step
section

/-! # A whole tape transition on superpositions with encoded spectators -/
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

variable {U V₀ : ℕ → Bits a} {s₀ : Fin m → Bits b} {z₀ z₁ : Bits m}

variable {F : BinaryMap (a+b) w} {G : BinaryMap (a+b+1) a}

def psDriveAt (hf : psNeeded F p≤psStride a b e+a) (hg : G.count+3≤e) (i : Fin m) :=
  place (psSlice (psPair_fit i a b e)) (psDrive hf hg)

def psLoadAt (hg : G.count+3≤e) (i : Fin m) :=
  place (psSlice (psPair_fit i a b e)) (psLoad hg)

theorem psLoadAt_run (hg : G.count+3≤e) (i : Fin m) (z₀ : Bits m)
    (hz : U (i.val+1)=zeros a)
    (hu : ∀ l, l≠i.val+1 → U l=V₀ l)
    (hv : ComputesBits G (join (join (U i.val) (s₀ i)) (psFlag (z₀ i))) (V₀ (i.val+1))) :
    run (psLoadAt hg i) (ket (psRecords U s₀ z₀ e)) = ket (psRecords V₀ s₀ z₀ e) := by
  have hi := psPair_fit i a b e
  have hx := psSlot_self hi (psTwo_at U s₀ z₀ e i)
  have hy := psSlot hi (psTwo_at V₀ s₀ z₀ e i) (psThrough i e s₀ hu (fun _ _ => rfl))
  rw [hz,psTwo_pad] at hx
  rw [← hu _ (by omega)] at hy
  rw [psLoadAt,← hx,slot_run,psLoad_run hg hv]
  exact hy

theorem psDriveAt_ok (hf : psNeeded F p≤psStride a b e+a) (hg : G.count+3≤e) (i : Fin m) :
    ∃ R : BlockFlow (psRack m a b e), R.Implements (psDriveAt hf hg i) ((2:ℝ)^p)⁻¹ ∧
    ∀ (U : ℕ → Bits a) (s : Fin m → Bits b) (z : Bits m) (y : BitVec w)
      (V : Bool → ℕ → Bits a) (t : Bool → Bits m),
      U (i.val+1)=zeros a → z i=false →
      (∀ f l, l≠i.val+1 → U l=V f l) → (∀ f j, j≠i → z j=t f j) → (∀ f, t f i=f) →
      ComputesBits F (join (U i.val) (s i)) (code y) →
      (∀ f, ComputesBits G (join (join (U i.val) (s i)) (psFlag f)) (V f (i.val+1))) →
      R.step (ket (psRecords U s z e))
        (∑ f : Bool, psAmp y f • ket (psRecords (V f) s (t f) e)) := by
  obtain ⟨R,hr,hs⟩ := psDrive_ok hf hg
  have hi := psPair_fit i a b e
  refine ⟨_,hr.lane (by positivity) (psSlice hi),?_⟩
  intro U s z y V t h₀ h₁ hu hz he hx hv
  have hr₀ := psSlot_self hi (psTwo_at U s z e i)
  rw [h₀,h₁] at hr₀
  have hr₁ (f : Bool) := psSlot hi (psTwo_at (V f) s (t f) e i)
    (psThrough i e s (hu f) (hz f))
  have hr₂ (f : Bool) := by
    have h := hr₁ f
    rw [← hu f _ (by omega),he] at h
    exact h
  have hs' := BlockFlow.lane_step (psSlice hi) (psIdle hi (psRecords U s z e))
    (hs _ _ y (fun f => V f (i.val+1)) hx hv)
  simp only [map_sum,map_smul,hr₀,hr₂] at hs'
  exact hs'

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Vacuum
section

/-! # Rotation accuracy with independent scratch sizes for preparation and shears -/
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

open CountLayout (embed)
open CountVacuum (tensor)
variable {p x y : ℕ} {ε : ℝ}

theorem mdCapacity (p x y : ℕ) : p+y ≤ p+(x+y) := by omega
theorem mdSpace (p x y : ℕ) : p+(p+x) ≤ p+(p+(x+y)) := by omega

def mdVacuum (x : ℕ) (d : Circuit (p+y)) :=
  high p (widen (mdCapacity p x y) d)
def mdExecute (y : ℕ) (c : Circuit (p+(p+x))) :=
  widen (mdSpace p x y) c

theorem mdVacuum_run (x : ℕ) (d : Circuit (p+y)) (w : Space p)
    (hd : ‖run d (ket (zeroBits (p+y))) - clean p y w‖ ≤ ε) :
    ‖run (widen (mdCapacity p x y) d) (ket (zeroBits (p+(x+y)))) - clean p (x+y) w‖ ≤ ε := by
  rw [← mdZero (mdCapacity p x y),widen_run]
  have hh : clean p (x+y) w = ReachPad (mdCapacity p x y) (clean p y w) := by
    rw [← ReachPad_add,← ReachPad_add,ReachPad_comp]
  rw [hh,← map_sub,LinearIsometry.norm_map]
  exact hd

theorem mdExecute_run (y : ℕ) (c : Circuit (p+(p+x))) (U : UnitaryOn (p+p))
    (h : ∀ v, run c (embed (CountLayout.append p p x) v) =
      embed (CountLayout.append p p x) (U v)) (v : Space (p+p)) :
    run (mdExecute (p:=p) (x:=x) y c) (embed (CountLayout.append p p (x+y)) v) =
      embed (CountLayout.append p p (x+y)) (U v) := by
  have he (w : Space (p+p)) : embed (CountLayout.append p p (x+y)) w =
      ReachPad (mdSpace p x y) (embed (CountLayout.append p p x) w) := by
    rw [mdEmbed,mdEmbed,ReachPad_comp]
  rw [he,mdExecute,widen_run,h,he]

theorem mdRotation (d : Circuit (p+y)) (c : Circuit (p+(p+x))) (U : UnitaryOn (p+p))
    (h : ∀ v, run c (embed (CountLayout.append p p x) v) =
      embed (CountLayout.append p p x) (U v)) (v w : Space p)
    (hd : ‖run d (ket (zeroBits (p+y))) - clean p y w‖ ≤ ε)
    (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖=1)
    (he : ‖U (tensor v w) - z • tensor v w‖ ≤ δ) :
    let l := mdVacuum (p:=p) (y:=y) x d
    let r := mdExecute (p:=p) (x:=x) y c
    ‖run (l ++ r ++ dagger l) (clean p (p+(x+y)) v) -
      z • clean p (p+(x+y)) v‖ ≤ ε + δ + ε := by
  intro l r
  rw [run_append,run_append,run_dagger,← (run l).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,map_smul]
  apply CountVacuum.transfer (run r) v (clean p (x+y) w) hv hz _ _
    (mdVacuum_run x d w hd)
  unfold r
  rw [mdTensor,mdExecute_run y c U h,← map_smul,← map_sub,LinearIsometry.norm_map]
  exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Restore TM
section

/-! # Printing the two transfers of the new key bit -/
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

theorem order_span_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => span (f q) (g q) (e q)) :=
  nprod hf (psOrderWidth_fast hf hg he)

theorem records_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    BinaryBank (fun q => records (f q) (g q) (e q)) :=
  fun {_} hi => wordAt_fast (fast_const 0) (psOrderWidth_fast hf hg he) hi

theorem tag_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    BinaryBank (fun q => tag (f q) (g q) (e q)) :=
  fun {_} hi {_} hj => beyond_fast (psPayloadWidth_fast hf) (records_fast hf hg he hi) hj

theorem flag_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    BinaryBank (fun q => flag (f q) (g q) (e q)) :=
  fun {_} hi {_} _ => nplus (order_span_fast hf hg he) hi

theorem extract_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => extract (f q) (g q) (e q) (hn q)) := by
  have hu := TMPair.unpair.fst
  exact ⟨fast_const 0,firstPair_fast,
    fun {_} hi => records_fast (hf.comp hu) (hg.comp hu) (he.comp hu) hi (fast_const 0)⟩

theorem restore_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => restore (f q) (g q) (e q) (hn q)) := by
  have u := hf.comp TMPair.unpair.fst
  have v := hg.comp TMPair.unpair.fst
  have w := he.comp TMPair.unpair.fst
  have ht := nplus (order_span_fast u v w) u
  have ha := index_fast.comp (nplus u (fast_const 1))
  refine ⟨stableCost_fast hf (index_fast.comp (nplus hf (fast_const 1))) (fast_const 1),?_,?_⟩
  · exact fun {_} hi => stableRows_fast ht u ha (fast_const 1) (tag_fast u v w) (flag_fast u v w) hi
  · exact fun {_} hi => stableBank_fast ht u ha (fast_const 1)
      (tag_fast u v w) (flag_fast u v w) hi (fast_const 0)

end PSAppend
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Shift
section

/-! # Signed content arithmetic modulo the requested output word size -/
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

inductive Arg where
  | total | row | col

def coordinates (c : Bool) (J : Tableau n d) (j : Fin n) : Arg → ℕ
  | .total => n
  | .row => (psRow c J j).val
  | .col => ((psOrderSites c J).col j).val

def vec (L : ℕ) (c : Bool) (J : Tableau n d) (j : Fin n) (a : Arg) :=
  BitVec.ofNat (L+2) (coordinates c J j a)

def shift (b : Bool) : WordExpr Arg :=
  if b then (.var .total) + ((.var .col) - (.var .row))
  else (.var .total) - ((.var .col) - (.var .row))

theorem coordVar (L : ℕ) (c : Bool) (J : Tableau n d) (j : Fin n) (a : Arg) :
    ExprVal (vec L c J j) (.var a) (coordinates c J j a:ℤ) :=
  (BitVec.ofInt_natCast _ _).symm

theorem shift_eval (L : ℕ) (c : Bool) (J : Tableau n d) (j : Fin n) (b : Bool) :
    exprEval (vec L c J j) (shift b) = RefineInput.tick n L ((psOrderSites c J).pos j) b := by
  have hp : ExprVal (vec L c J j) (.var .col - .var .row)
      ((psOrderSites c J).pos j) := by
    rw [psOrderSites_pos]
    exact eSub (coordVar L c J j .col) (coordVar L c J j .row)
  have hn : ExprVal (vec L c J j) (.var .total) (n:ℤ) := coordVar L c J j .total
  obtain ⟨hl,hu⟩ := (psOrderSites c J).bound j
  cases b
  · have he := eSub hn hp
    unfold ExprVal at he
    simp only [shift,Bool.false_eq_true,if_false,he,RefineInput.tick]
    rw [← BitVec.ofInt_natCast,Int.toNat_of_nonneg (by omega)]
  · have he := eAdd hn hp
    unfold ExprVal at he
    simp only [shift,if_true,he,RefineInput.tick]
    rw [← BitVec.ofInt_natCast,Int.toNat_of_nonneg (by omega)]

def env (n d h : ℕ) : Arg → ℕ → ℕ
  | .total => fixedWord (psOrderWidth n d h) n
  | .row => zeroHigh (psOrderWidth n d h) (bits n) (beyond 1 id)
  | .col => zeroHigh (psOrderWidth n d h) (bits n) (keyAt n id)

theorem env_safe (n d h w : ℕ) (a : Arg) :
    Accepts (psOrderWidth n d h+2) w (env n d h a) := by
  have hs := seq_safe (psOrderWidth n d h)
  cases a
  · exact fixedWord_safe _ _ _
  · exact zeroHigh_safe (by omega)
      ((split_safe (w:=1) (d:=bits n) (split_safe
        (w:=psPayloadWidth n) (d:=bits (n+1)+psKeyWidth n d h) hs).1).2.weaken
        (Nat.le_add_right _ _)) _
  · exact zeroHigh_safe (by omega)
      ((split_safe (w:=bits n) (d:=psBlockWidth d h) (keyAt_safe hs)).1.weaken
        (Nat.le_add_right _ _)) _

theorem env_read (c : Bool) (i : Fin n) (hx : AtBits v 0 (psOrderEntry c J K Z i))
    (hz : FixedPair v (psOrderWidth n d h)) (L : ℕ) (a : Arg) :
    Stores v (env n d h a) (vec L c J (RefineCode.order (psOrderSites c J) K i) a) := by
  have hh := reads_seq hx
  cases a
  · exact const_stores hz _ _
  · exact stores_code.mpr (as_nat_tap.mpr (zeroHigh_nat (decodeCoord_fits _) hz
      ((reads_word (fin_numbered _)).mp (readsJoint.mp (readsJoint.mp hh).1).2) _))
  · exact stores_code.mpr (as_nat_tap.mpr (zeroHigh_nat (decodeCoord_fits _) hz
      ((reads_word (fin_numbered _)).mp (readsJoint.mp (readKeyAt c i hh)).1) _))

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Size
section

/-! # Near-linear estimates for visible-address sorting -/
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

theorem psSort_size (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psSort h hn hd).count ≤ 153 * n * (bits n + bits d + h + 1) * bits n ^ 2 := by
  have hx : SmallValid.bits n ≤ bits n := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hy : SmallValid.bits d ≤ bits d := Nat.clog_mono_right 2 (Nat.le_succ d)
  have ha : psKeyWidth n d h + psPayloadWidth n + bits n + 1 ≤
      3 * (bits n + bits d + h + 1) := by
    unfold psKeyWidth psBlockWidth psPayloadWidth
    omega
  refine (psSort_bound h hn hd).trans ?_
  refine (Nat.mul_le_mul_left 51
    (Nat.mul_le_mul_right (bits n ^ 2) (Nat.mul_le_mul_left n ha))).trans_eq ?_
  ring

theorem psUnsort_size (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psUnsort h hn hd).count ≤ 50 * n * (bits n + bits d + h + 1) * bits n ^ 2 := by
  have ha : bits n + h + bits n + 1 ≤ 2 * (bits n + bits d + h + 1) := by omega
  refine (psUnsort_bound h hn hd).trans ?_
  refine (Nat.mul_le_mul_left 25
    (Nat.mul_le_mul_right (bits n ^ 2) (Nat.mul_le_mul_left n ha))).trans_eq ?_
  ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Budget
section

/-! # Rational accuracy schedule for uniform decoding -/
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

def rfBudget (n q : ℕ) := bits q + bits n + 2*bits n + 4
theorem rfBudget_fast (hn : Fast n') (hq : Fast t') :
    Fast (fun z => rfBudget (n' z) (t' z)) :=
  nplus (nplus (nplus (bits_small.binary.comp hq) (bits_small.binary.comp hn))
    (nprod (fast_const 2) (bits_small.binary.comp hn))) (fast_const 4)

theorem rfError_bound (n : ℕ) (hq : 0<q) :
    n*rfError (bits n) (rfBudget n q) ≤ (1:ℝ)/q := by
  have hn : (n:ℝ)≤2^bits n := by exact_mod_cast (prefix_digits n).le
  have hl : (q:ℝ)≤2^bits q := by exact_mod_cast (prefix_digits q).le
  have ht := mul_le_mul hn hl (by positivity) (by positivity)
  unfold rfError rfBudget
  rw [Nat.mul_comm 2 (bits n),pow_add,pow_add,pow_add,pow_mul]
  field_simp
  nlinarith

theorem rfSlots (hn : 0<n) : 2^bits n ≤ 2*n := by
  have hp : 0<bits n := Nat.clog_pos (by decide) (by omega)
  have hl : 2^(bits n-1)<n+1 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  rw [← Nat.sub_add_cancel (show 1≤bits n from hp),pow_succ]
  omega

end FourierSchur.SmallUniform

end
end
