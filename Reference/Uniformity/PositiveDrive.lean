import Reference.Uniformity.PositiveRecord
import Reference.CircuitAssembly.CountControl
import Reference.Uniformity.RefinementAmplify
import Reference.CircuitAssembly.StablePrint

-- Small Uniform Chronology Positive Drive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    basisPad (psStride a b e+a) (join (join u x) (psFlag f)) := by sorry

def psDrive (hf : psNeeded F p≤psStride a b e+a) (hg : G.count+3≤e) :=
  psSpin (G.pos.trans_le (Nat.le_add_right ..)) hf ++ psLoad hg

theorem psDrive_ok (hf : psNeeded F p≤psStride a b e+a) (hg : G.count+3≤e) :
    ∃ R : BlockFlow (psStride a b e+a),
    R.Implements (psDrive hf hg) ((2:ℝ)^p)⁻¹ ∧
    ∀ (u : Bits a) (x : Bits b) (y : BitVec w) (v : Bool → Bits a),
    ComputesBits F (join u x) (code y) →
    (∀ f, ComputesBits G (join (join u x) (psFlag f)) (v f)) →
    R.step (ket (psTwo u x false e (zeros a)))
      (∑ f : Bool, psAmp y f • ket (psTwo u x f e (v f))) := by sorry

theorem psDrive_cost (hf : psNeeded F p≤psStride a b e+a) (hg : G.count+3≤e) :
    0<(psDrive hf hg).length ∧ (psDrive hf hg).length ≤
      36*(a+b+w+F.count+G.count+2)+(positiveCoin w p).length := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    embed (CountLayout.append n k b) v = ReachPad (show n+k ≤ n+(k+b) by omega) v := by sorry

theorem mdTensor (v : Space n) (w : Space k) (b : ℕ) :
    tensor v (clean k b w) = embed (CountLayout.append n k b) (tensor v w) := by sorry

theorem mdZero (h : n≤m) :
    ReachPad h (ket (zeroBits n)) = ket (zeroBits m) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖psTailTarget m J‖ = 1 := by sorry

theorem source_norm (ha : compactCellsSize n d ≤ m) (ψ : Tableau n d → ℂ) :
    ‖∑ J, ψ J • basisPad m (decodeData J)‖ = ‖WithLp.toLp 2 ψ‖ := by sorry

theorem target_sum_norm (hm : 0<m) (hw : rfPrefixSpan n d ≤ m) (ψ : Tableau n d → ℂ) :
    ‖∑ J, ψ J • psTailTarget (copyRoom m (compactCellsSize n d)) J‖ = ‖WithLp.toLp 2 ψ‖ := by sorry

theorem source_fit (N n d : ℕ) :
    compactCellsSize n d ≤ psCoherentRoom N n d := by sorry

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
      (psTailTarget (psCoherentRoom N n d) J) := by sorry

theorem psCoherentFlow_ok {P A Q : Circuit N} (L : ℕ)
    (hN : psSpan n d (4*L) + n*bits n ≤ N)
    (hp : psKeysClose n d (4*L) false P δ) (ha : psSortExact n d (4*L) A)
    (hq : psKeysClose n d (4*L) true Q δ) (hδ : 0≤δ) :
    (psCoherentFlow n d (4*L) hN).Implements (psCoherentTail n d (4*L) hN P A Q)
      (2*δ + (n:ℝ)/((2:ℝ)^L)^2) := by sorry

theorem psCoherent_fit (hN : psSpan n d h + n*bits n ≤ N) :
    rfPrefixSpan n d ≤ psCoherentRoom N n d := by sorry

theorem psCoherentFlow_rf (hN : psSpan n d h + n*bits n ≤ N) (J : Tableau n d) :
    (psCoherentFlow n d h hN).step
      (basisPad (psCoherentRoom N n d) (join (decodeData J) (zeros (n*bits n))))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T : ℂ) •
        basisPad (psCoherentRoom N n d) (rfPrefixBits J n T)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (span n d h) n (psOrderWidth n d h) (records n d h) := by sorry

def extract (n d h : ℕ) (hn : 2≤n) : BinaryMap (span n d h) n :=
  BinaryMap.wiring (by omega) (fun i => records n d h i 0)
    (fun i hi => records_safe n d h i hi 0 (psOrderWidth_pos _ _ _))

theorem extract_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (extract n d h hn) (psOrderBits c J K Z)
      (Z ∘ order (psOrderSites c J) K) := by sorry

def tag (n d h i : ℕ) := beyond (psPayloadWidth n) (records n d h i)
def flag (n d h i : ℕ) := fun _ : ℕ => span n d h+i

theorem inputs_safe (n d h : ℕ) :
    ReadyRows (span n d h+n) (bits (n+1)) 1 n (tag n d h) (flag n d h) := by sorry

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
    RecordInputs v (jobs (order (psOrderSites c J) K) Z) (tag n d h) (flag n d h) := by sorry

theorem jobs_inverse (σ τ : Equiv.Perm (Fin n)) (Z : Bits n)
    (ho : ∀ i j, i ≤ j → (jobs σ Z (τ i)).1 ≤ (jobs σ Z (τ j)).1) (i : Fin n) :
    σ (τ i) = i := by sorry

theorem restore_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z W : Bits n) :
    ComputesBits (restore n d h hn)
      (join (psOrderBits c J K W) (Z ∘ order (psOrderSites c J) K)) Z := by sorry

end PSAppend
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          (code ((psOrderSites c J).letter (RefineCode.order (psOrderSites c J) K i))))) := by sorry

theorem keyAt_safe (hx : Accepts N (psOrderWidth n d h) X) :
    Accepts N (psKeyWidth n d h) (keyAt n X) := by sorry

theorem blockAt_safe (hx : Accepts N (psOrderWidth n d h) X) :
    Accepts N (psBlockWidth d h) (blockAt n X) := by sorry

theorem readBlock (c : Bool) (i : Fin n) (hx : Reads v X (psOrderEntry c J K Z i)) :
    Encodes v (psBlockWidth d h) (blockAt n X)
      (blockKey (psOrderSites c J) K (RefineCode.order (psOrderSites c J) K i)).val := by sorry

theorem keyAt_fast (hf : Fast f) (hb : TableBits B) :
    TableBits (fun q => keyAt (f q) (B q)) := by sorry

theorem blockAt_fast (hf : Fast f) (hb : TableBits B) :
    TableBits (fun q => blockAt (f q) (B q)) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryBank (fun q => orderPort (n' q) (d' q) (h' q)) := by sorry

theorem rankPort_fast (hf : Fast n') (hg : Fast d') (hh : Fast h') :
    BinaryBank (fun q => rankPort (n' q) (d' q) (h' q)) := by sorry

theorem extractMap_print (hf : Fast n') (hg : Fast d') (hh : Fast h')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => extractMap (h' q) (hn q) (hd q)) := by sorry

end PositiveRoute

def psSort (h : ℕ) (hn : 2≤n) (hd : 2≤d) : BinaryMap (psSpan n d h) (psSortedWidth n d h) :=
  (PositiveRoute.extractMap h hn hd).comp
    ((BinaryMap.fst (compactCellsPos hn hd) (n*h)).pair (psZeroOrder n d h false hn))

theorem psSort_run (h : ℕ) (hn : 2≤n) (hd : 2≤d) (J : Tableau n d) (K : Keys n h) :
    ComputesBits (psSort h hn hd) (join (decodeData J) (psKeys K)) (psSorted J K) := by sorry

theorem psSort_print (hf : Fast n') (hg : Fast d') (hh : Fast h')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => psSort (h' q) (hn q) (hd q)) := by sorry

theorem psSort_count (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psSort h hn hd).count = (psZeroOrder n d h false hn).count := by sorry

theorem psSort_bound (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psSort h hn hd).count ≤ 51*joinMass n (psKeyWidth n d h) (psPayloadWidth n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => rfWork (n' q) (p' q)) := by sorry

theorem rfSlice_fast (hn : Fast n') (hd : Fast d') (hp : Fast p') :
    Fast (fun q => rfSlice (n' q) (d' q) (p' q)) := by sorry

theorem rfRoom_fast (hn : Fast n') (hd : Fast d') (hp : Fast p') :
    Fast (fun q => rfRoom (n' q) (d' q) (p' q)) := by sorry

theorem rfStep_print (hn : Fast n') (hd : Fast d') (hp : Fast p')
    {u : ∀ q, Fin (n' q)} (hu : Fast (fun q => (u q).val)) :
    Uniform parameters (fun q => rfRoom (n' q) (d' q) (p' q))
      (fun q => rfStep (d' q) (p' q) (u q)) := by sorry

theorem rfStep_nonempty (d p : ℕ) (l : Fin n) : 0 < (rfStep d p l).length := by sorry

theorem rfPrepare_rows (hn : 0<n) (d p : ℕ) :
    rfPrepare n d p = rowRange (fun j => rfStep d p (letterSite hn j)) n := by sorry

theorem rfSite_fast (hn : Fast n') (ht : Fast t') (hl : ∀ q, 0<n' q) :
    Fast (fun z : ℕ => (letterSite (hl z) (t' z)).val) := by sorry

theorem rfRows_print (hn : Fast n') (hw : Fast N') (hl : ∀ q, 0<n' q)
    (F : ∀ q, Fin (n' q) → Circuit (N' q))
    (hg : ∀ q l, 0 < (F q l).length)
    (hp : ∀ {g : ℕ → ℕ}, Fast g → ∀ {u : ∀ z, Fin (n' (g z))}, Fast (fun z => (u z).val) →
      Uniform parameters (fun z => N' (g z)) (fun z => F (g z) (u z))) :
    Uniform parameters N' (fun q => rowRange (fun j => F q (letterSite (hl q) j)) (n' q)) := by sorry

theorem rfPrepare_print (hn : Fast n') (hd : Fast d') (hp : Fast p')
    (hl : ∀ q, 0<n' q) :
    Uniform parameters (fun q => rfRoom (n' q) (d' q) (p' q))
      (fun q => rfPrepare (n' q) (d' q) (p' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Count Backward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (wordAt (part m n t) (ix m)) (inputY n) := by sorry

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
    ComputesBits (backward hm n t) (dest t x y) (source x y) := by sorry

end Route

end FourierSchur.MainCount

end
end

-- Main Grover Stitch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      T.length + ((2*p+1)*A.length+p*(112*(n+t)+46)) + T.length + C.length := by sorry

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
      branch i (clean n w y)‖ ≤ (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Drive Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (psLoadAt hg i) (ket (psRecords U s₀ z₀ e)) = ket (psRecords V₀ s₀ z₀ e) := by sorry

theorem psDriveAt_ok (hf : psNeeded F p≤psStride a b e+a) (hg : G.count+3≤e) (i : Fin m) :
    ∃ R : BlockFlow (psRack m a b e), R.Implements (psDriveAt hf hg i) ((2:ℝ)^p)⁻¹ ∧
    ∀ (U : ℕ → Bits a) (s : Fin m → Bits b) (z : Bits m) (y : BitVec w)
      (V : Bool → ℕ → Bits a) (t : Bool → Bits m),
      U (i.val+1)=zeros a → z i=false →
      (∀ f l, l≠i.val+1 → U l=V f l) → (∀ f j, j≠i → z j=t f j) → (∀ f, t f i=f) →
      ComputesBits F (join (U i.val) (s i)) (code y) →
      (∀ f, ComputesBits G (join (join (U i.val) (s i)) (psFlag f)) (V f (i.val+1))) →
      R.step (ket (psRecords U s z e))
        (∑ f : Bool, psAmp y f • ket (psRecords (V f) s (t f) e)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem mdCapacity (p x y : ℕ) : p+y ≤ p+(x+y) := by sorry

theorem mdSpace (p x y : ℕ) : p+(p+x) ≤ p+(p+(x+y)) := by sorry

def mdVacuum (x : ℕ) (d : Circuit (p+y)) :=
  high p (widen (mdCapacity p x y) d)
def mdExecute (y : ℕ) (c : Circuit (p+(p+x))) :=
  widen (mdSpace p x y) c

theorem mdVacuum_run (x : ℕ) (d : Circuit (p+y)) (w : Space p)
    (hd : ‖run d (ket (zeroBits (p+y))) - clean p y w‖ ≤ ε) :
    ‖run (widen (mdCapacity p x y) d) (ket (zeroBits (p+(x+y)))) - clean p (x+y) w‖ ≤ ε := by sorry

theorem mdExecute_run (y : ℕ) (c : Circuit (p+(p+x))) (U : UnitaryOn (p+p))
    (h : ∀ v, run c (embed (CountLayout.append p p x) v) =
      embed (CountLayout.append p p x) (U v)) (v : Space (p+p)) :
    run (mdExecute (p:=p) (x:=x) y c) (embed (CountLayout.append p p (x+y)) v) =
      embed (CountLayout.append p p (x+y)) (U v) := by sorry

theorem mdRotation (d : Circuit (p+y)) (c : Circuit (p+(p+x))) (U : UnitaryOn (p+p))
    (h : ∀ v, run c (embed (CountLayout.append p p x) v) =
      embed (CountLayout.append p p x) (U v)) (v w : Space p)
    (hd : ‖run d (ket (zeroBits (p+y))) - clean p y w‖ ≤ ε)
    (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖=1)
    (he : ‖U (tensor v w) - z • tensor v w‖ ≤ δ) :
    let l := mdVacuum (p:=p) (y:=y) x d
    let r := mdExecute (p:=p) (x:=x) y c
    ‖run (l ++ r ++ dagger l) (clean p (p+(x+y)) v) -
      z • clean p (p+(x+y)) v‖ ≤ ε + δ + ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Restore TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => span (f q) (g q) (e q)) := by sorry

theorem records_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    BinaryBank (fun q => records (f q) (g q) (e q)) := by sorry

theorem tag_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    BinaryBank (fun q => tag (f q) (g q) (e q)) := by sorry

theorem flag_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    BinaryBank (fun q => flag (f q) (g q) (e q)) := by sorry

theorem extract_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => extract (f q) (g q) (e q) (hn q)) := by sorry

theorem restore_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => restore (f q) (g q) (e q) (hn q)) := by sorry

end PSAppend
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ExprVal (vec L c J j) (.var a) (coordinates c J j a:ℤ) := by sorry

theorem shift_eval (L : ℕ) (c : Bool) (J : Tableau n d) (j : Fin n) (b : Bool) :
    exprEval (vec L c J j) (shift b) = RefineInput.tick n L ((psOrderSites c J).pos j) b := by sorry

def env (n d h : ℕ) : Arg → ℕ → ℕ
  | .total => fixedWord (psOrderWidth n d h) n
  | .row => zeroHigh (psOrderWidth n d h) (bits n) (beyond 1 id)
  | .col => zeroHigh (psOrderWidth n d h) (bits n) (keyAt n id)

theorem env_safe (n d h w : ℕ) (a : Arg) :
    Accepts (psOrderWidth n d h+2) w (env n d h a) := by sorry

theorem env_read (c : Bool) (i : Fin n) (hx : AtBits v 0 (psOrderEntry c J K Z i))
    (hz : FixedPair v (psOrderWidth n d h)) (L : ℕ) (a : Arg) :
    Stores v (env n d h a) (vec L c J (RefineCode.order (psOrderSites c J) K i) a) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (psSort h hn hd).count ≤ 153 * n * (bits n + bits d + h + 1) * bits n ^ 2 := by sorry

theorem psUnsort_size (h : ℕ) (hn : 2≤n) (hd : 2≤d) :
    (psUnsort h hn hd).count ≤ 50 * n * (bits n + bits d + h + 1) * bits n ^ 2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => rfBudget (n' z) (t' z)) := by sorry

theorem rfError_bound (n : ℕ) (hq : 0<q) :
    n*rfError (bits n) (rfBudget n q) ≤ (1:ℝ)/q := by sorry

theorem rfSlots (hn : 0<n) : 2^bits n ≤ 2*n := by sorry

end FourierSchur.SmallUniform

end
end
