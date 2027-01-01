import FourierSchur.CircuitPrimitives.PermutationNetworkPair
import FourierSchur.Uniformity.BranchSignTM
import FourierSchur.Uniformity.RefineLookup
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Uniformity.GridOffset

-- Main Bundle Count Control
section

/-! # A binary-printable three-bit parking register selected by a count bit -/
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

def mdFlag (n b : ℕ) := left (n+3) b (right n 3 0)

theorem mdSeparate (n : ℕ) (j : Fin b) : right (n+3) b j ≠ mdFlag n b :=
  (separate _ _ _ _).symm

def mdX (n : ℕ) (j : Fin b) : Circuit (n+3+b) :=
  [controlNot (right (n+3) b j) (mdFlag n b) (mdSeparate n j)] ++ [bitNot (mdFlag n b)]

theorem mdX_ket (j : Fin b) (y : Bits b) (x : Bits n) :
    run (mdX n j) (ket (join (join x (zeros 3)) y)) =
      ket (join (join x (skipper (!(y j)))) y) := by
  rw [mdX,run_append,controlledNot_run,not_run]
  apply congrArg ket
  simp only [Toffoli.flipAt,Function.update_self,Function.update_idem,mdFlag,join_left,join_right]
  apply bits_ext
  · intro i
    obtain ⟨p,rfl⟩ := (flat n 3).surjective i
    cases p with
    | inl p =>
      have hn : left (n+3) b (flat n 3 (.inl p)) ≠ left (n+3) b (right n 3 0) :=
        fun e => separate _ _ _ _ (left_inj _ _ e)
      rw [Function.update_of_ne hn,join_left,join_left,show flat n 3 (.inl p)=left n 3 p from rfl,
        join_left,join_left]
    | inr p =>
      rw [show flat n 3 (.inr p)=right n 3 p from rfl]
      by_cases hp : p = 0
      · subst p
        simp [skipper,zeros,join_left,join_right]
      have hn : left (n+3) b (right n 3 p) ≠ left (n+3) b (right n 3 0) :=
        fun e => hp (right_inj _ _ (left_inj _ _ e))
      rw [Function.update_of_ne hn,join_left,join_left,join_right,join_right]
      simp [skipper,hp,zeros]
  · intro i
    rw [Function.update_of_ne (separate _ _ _ i).symm,join_right,join_right]

theorem mdX_run (j : Fin b) (y : Bits b) (v : Space n) :
    run (mdX n j) (branch y (clean n 3 v)) = branch y (skipSlot n (!(y j)) v) := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,NandCompiler.clean_ket,skipSlot_ket,branch_ket,mdX_ket]

theorem mdX_print (hw : Fast W) (hb : Fast B) (hj : Fast (fun q => (J q).val)) :
    Uniform parameters (fun q => W q+3+B q) (fun q => mdX (W q) (J q)) := by
  have hw' := nplus hw (fast_const 3)
  have hu := nplus hw' hb
  have hc : Fast (fun q => (right (W q+3) (B q) (J q)).val) := nplus hw' hj
  have hf : Fast (fun q => (mdFlag (W q) (B q)).val) := nplus hw (fast_const 0)
  exact uniform_append (uniform_two (Toffoli.perm Toffoli.cx) (print_perm Toffoli.cx) hu hc hf (fun q => mdSeparate _ _))
    (uniform_not hu hf)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Frame
section

/-! # No error amplification across distinct retained tableau histories -/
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

theorem weighted_norm_sq {α : Type} [Fintype α] (r : α → Bits w) (hr : Function.Injective r)
    (v : α → Space N) (c : α → ℂ) :
    ‖∑ i, c i • slot (flat N w) (r i) (v i)‖^2 = ∑ i, ‖c i‖^2 * ‖v i‖^2 := by
  rw [UniformDigit.pythagoras]
  · simp only [norm_smul,mul_pow,LinearIsometry.norm_map]
  intro i j hij
  rw [inner_smul_left,inner_smul_right,← (split (flat N w)).inner_map_map,PiLp.inner_apply]
  suffices he : ∀ k : Bits w,
      ⟪split (flat N w) (slot (flat N w) (r i) (v i)) k,
        split (flat N w) (slot (flat N w) (r j) (v j)) k⟫_ℂ = 0 by
    rw [Finset.sum_eq_zero (fun k _ => he k),mul_zero,mul_zero]
  intro k
  rw [slot_block,slot_block]
  by_cases hk : k = r i
  · subst k
    simp only [if_pos rfl,if_neg (hr.ne hij),inner_zero_right]
  · rw [if_neg hk,inner_zero_left]

def history (J : Tableau n d) (T : SYT J.1) := rfWord n (bits n) (rfHistory n T)

def frame (J : Tableau n d) (v : Space N) : Space (N+n*bits n) :=
  ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
    slot (flat N (n*bits n)) (history J T) v

theorem frame_norm (J : Tableau n d) (v : Space N) : ‖frame J v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold frame
  rw [weighted_norm_sq (history J) (psHistory_injective J) (fun _ => v)]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,← Finset.sum_mul,
    (Canonical.vectors J.1 J.2).norm_sq,one_mul]

theorem frame_dist (J : Tableau n d) (v u : Space N) :
    ‖frame J v - frame J u‖ = ‖v-u‖ := by
  rw [← frame_norm J (v-u)]
  simp only [frame,map_sub,smul_sub,Finset.sum_sub_distrib]

theorem frame_run (J : Tableau n d) (v : Space N) (Q : Circuit N) :
    run (place (flat N (n*bits n)) Q) (frame J v) = frame J (run Q v) := by
  simp only [frame,map_sum,map_smul,slot_run]

theorem frame_dock (J : Tableau n d) (ha : compactCellsSize n d < N) :
    run (dock ha (n*bits n)) (frame J (basisPad N (decodeData J))) =
      ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
        basisPad (N+n*bits n) (rfPrefixBits J n T) := by
  simp only [frame,map_sum,map_smul,dock_run]
  rfl

theorem frame_undock (J : Tableau n d) (h : ℕ) (ha : psSpan n d h < N) :
    run (dagger (dock ha (n*bits n)))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
        ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
          basisPad (N+n*bits n) (join (psSource J K) (history J T))) =
    frame J (psAccumState N h true J) := by
  simp only [frame,psAccumState,map_sum,map_smul,undock_run]
  rfl

end PSTail
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Fields
section

/-! # Unpacking shared sorted fields without additional gates -/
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

theorem readsJoint {x : Bits n} {y : Bits m} :
    Reads v X (join x y) ↔ Reads v X x ∧ Reads v (beyond n X) y := by
  constructor
  · intro hu
    exact ⟨fun i => (hu (i.castAdd m)).trans (SchurCode.join_left _ _ _),
      fun i => (hu (Fin.natAdd n i)).trans (SchurCode.join_right _ _ _)⟩
  · rintro ⟨hx,hy⟩ i
    cases i using Fin.addCases with
    | left i => exact (hx i).trans (SchurCode.join_left x y i).symm
    | right i => exact (hy i).trans (SchurCode.join_right x y i).symm

theorem readsPack {x : Fin n → Bits w} (hx : ∀ i, Reads v (A i.val) (x i)) :
    Reads v (interleave w A) (pack x) := by
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin (n*w)).surjective i
  change v (interleave w A (l.val+w*j.val)) = _
  rw [Nat.add_comm,interleave_position A _ _ l.isLt,SchurCode.pack_bit]
  exact hx j l

theorem packAt {x : Fin n → Bits w} (hx : AtBits v z (pack x)) (i : Fin n) :
    Reads v (wordAt z w i.val) (x i) := by
  intro j
  have h := hx (finProdFinEquiv (i,j))
  change v (z+(j.val+w*i.val)) = _ at h
  rw [SchurCode.pack_bit] at h
  unfold wordAt
  rw [Nat.add_assoc,Nat.add_comm (w*i.val)]
  exact h

theorem readsKey (x : Fin (2^h)) :
    Reads v X (code (BitVec.ofFin x)) ↔ Encodes v h X x.val := by
  have he : BitVec.ofFin x = BitVec.ofNat h x.val := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [he]
  exact as_nat_tap

theorem readsFlag (x : Bool) :
    Reads v X (positiveBool x) ↔ Encodes v 1 X x.toNat :=
  reads_word (bool_numbered x)

theorem entryRead (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (ht : StableValues v (jobs c J K Z) (RefineCode.order (psOrderSites c J) K) A) :
    Reads v (interleave (psOrderWidth n d h) A) (psOrderBits c J K Z) := by
  apply readsPack
  intro i
  let P := psOrderSites c J
  let j := RefineCode.order P K i
  have hp := split_value (flagFits (Z j)) (ht i).1
  have hc := split_value (decodeCoord_fits (P.col j)) (ht i).2.2
  have hk := split_value (K j).isLt hc.2
  exact readsJoint.mpr ⟨readsJoint.mpr ⟨(readsFlag _).mpr hp.1,
    (reads_word (fin_numbered _)).mpr hp.2⟩,readsJoint.mpr ⟨as_nat_tap.mpr (ht i).2.1,
    readsJoint.mpr ⟨(reads_word (fin_numbered _)).mpr hc.1,
      readsJoint.mpr ⟨(readsKey _).mpr hk.1,(reads_word (fin_numbered _)).mpr hk.2⟩⟩⟩⟩

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Ports Action
section

/-! # Exact pre- and post-insertion actions with the same retained prefix -/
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

theorem rfPorts_between (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (hT : Refines J.2 T) (l : Fin n) (ht : t=l.val ∨ t=l.val+1) :
    run (rfPorts n d w l.val l.isLt hw) (basisPad (rfPortsWidth n d w) (rfPrefixBits J t T)) =
      basisPad (rfPortsWidth n d w) (join (rfPrefixBits J l.val T)
        (join (rfWord n w (rfTape (StripLaw.pool J.2 T l)))
          (code (BitVec.ofNat (bits n) (rfHistory t T l.val))))) := by
  have hl : l.val≤t := by omega
  rw [rfPorts,run_append,stripLookup_emit_run (Nat.zero_lt_of_lt l.isLt) hw J T l hT hl,
    rfPorts_relocate,rfMasked_read J l t T ht,rfSelected_read]

theorem rfPorts_prefix (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (hT : Refines J.2 T) (l : Fin n) (_hfit : 2*n<2^w) :
    run (rfPorts n d w l.val l.isLt hw) (basisPad (rfPortsWidth n d w) (rfPrefixBits J l.val T)) =
      basisPad (rfPortsWidth n d w) (join (rfPrefixBits J l.val T)
        (join (rfWord n w (rfTape (StripLaw.pool J.2 T l)))
          (code (BitVec.ofNat (bits n) 0)))) := by
  rw [rfPorts_between hw J T hT l (Or.inl rfl),rfHistory_prior]

theorem rfPorts_next (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (hT : Refines J.2 T) (l : Fin n) (_hfit : 2*n<2^w) :
    run (rfPorts n d w l.val l.isLt hw)
      (basisPad (rfPortsWidth n d w) (rfPrefixBits J (l.val+1) T)) =
      basisPad (rfPortsWidth n d w) (join (rfPrefixBits J l.val T)
        (join (rfWord n w (rfTape (StripLaw.pool J.2 T l)))
          (code (BitVec.ofNat (bits n) (rfIndex (T.val.symm l)))))) := by
  rw [rfPorts_between hw J T hT l (Or.inr rfl),rfHistory_next]

theorem rfPorts_restore (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (hT : Refines J.2 T) (l : Fin n) (hfit : 2*n<2^w) :
    run (dagger (rfPorts n d w l.val l.isLt hw))
      (basisPad (rfPortsWidth n d w) (join (rfPrefixBits J l.val T)
        (join (rfWord n w (rfTape (StripLaw.pool J.2 T l)))
          (code (BitVec.ofNat (bits n) (rfIndex (T.val.symm l))))))) =
      basisPad (rfPortsWidth n d w) (rfPrefixBits J (l.val+1) T) :=
  undo_action (rfPorts_next hw J T hT l hfit)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Budget
section

/-! # A single logarithmic envelope for both padded decoding and the fixed address overhead -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {ε : ℝ} {f g : ℕ → ℕ}

theorem psClock_schur_binary (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, 2≤n → 2≤d → 10≤q →
      ((n*(bits d+1)*f (psClock n (6*q)):ℕ):ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_binary_polynomial hf
  refine ⟨s,3*K,by positivity,?_⟩
  intro n d q hn hd hq
  exact (psClock_cost_real (n:=n) hd (h n q hn hq)).trans_eq (by ring)

theorem psClock_padded_binary (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, 2≤n → 2≤d → 10≤q →
      ((n*(bits (d+n)+1)*f (psClock n (6*q)):ℕ):ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_schur_binary (ElementarySize.index.mul hf)
  refine ⟨s,K,hK,?_⟩
  intro n d q hn hd hq
  exact (Nat.cast_le.mpr (psClock_enlarge f n d (6*q))).trans (h n d q hn hd hq)

open ElementarySize (const index)

def psClockFrontFee (F : ℕ → ℕ) (C r L : ℕ) := C*L^r + L*F L

theorem psClockFrontFee_poly (hf : IsPolynomial f) (C r : ℕ) :
    IsPolynomial (psClockFrontFee f C r) :=
  ((const C).mul (index.pow r)).add (index.mul hf)

theorem psClockFrontFee_bound (f : ℕ → ℕ) (C r n d q : ℕ) :
    C*n*(bits d+1)*(bits n+bits q+1)^r + n*(bits (d+n)+1)*f (psClock n q) ≤
      n*(bits d+1)*psClockFrontFee f C r (psClock n q) := by
  rw [psClockFrontFee,Nat.mul_add _ (C*_)]
  refine Nat.add_le_add ?_ (psClock_enlarge f n d q)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (psClock_dominates n q) r)).trans_eq (by ring)

theorem psClock_combined_rate (hf : IsPolynomial f) (C r : ℕ) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ ε : ℝ, 2≤n → 2≤d → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → ((C*n*(bits d+1)*(bits n+bits (6*q)+1)^r +
        n*(bits (d+n)+1)*f (psClock n (6*q)):ℕ):ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_schur_rate (psClockFrontFee_poly hf C r)
  refine ⟨s,K,hK,?_⟩
  intro n d q ε hn hd he hu hq
  exact (Nat.cast_le.mpr (psClockFrontFee_bound f C r n d (6*q))).trans (h n d q ε hn hd he hu hq)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route In
section

/-! # Loading a sweep rack with one shared zero bit -/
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
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

open NandCompiler (zeros)
open SchurCode (pack)
variable {a' b' m' e' r' : ℕ → ℕ} {r : ℕ}

namespace PositiveRoute

theorem room (a e : ℕ) (hm : 0<m) (hb : 0<b) : 1 < psRack m a b e := by
  have h := Nat.le_mul_of_pos_left (a+b+1+e) hm
  unfold psRack
  omega

def loadMap (a e : ℕ) (hm : 0<m) (hb : 0<b) (hs : m*b≤n) (hf : Accepts (n+1) m X) :
    BinaryMap n (psRack m a b e) where
  count := 1
  rows := firstPair
  out := placeAll n m a b e X
  pos := Nat.zero_lt_of_lt (room a e hm hb)
  safe := fun i hi => firstPair_safe n i (by omega)
  ready := placeAll_safe hs hf a e

theorem loadMap_run (a e : ℕ) (hm : 0<m) (hb : 0<b) (hs : m*b≤n)
    (hf : Accepts (n+1) m X) (s : Fin m → Bits b) (z : Bits m)
    (hx : AtBits v 0 (pack s)) (hz : v n = false → Reads v X z)
    (hu : Runs n 1 firstPair v) :
    Reads v (loadMap a e hm hb hs hf).out (psRackBits a e s z) := by
  have hh : v n = false := hu 0 (by decide)
  exact placeAll_read a e hx (hz hh) hh

theorem loadMap_print (ha : Fast a') (he : Fast e') (hm : Fast m') (hb : Fast b') (hn : Fast f)
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) (hs : ∀ q, m' q*b' q ≤ f q)
    (hf : ∀ q, Accepts (f q+1) (m' q) (S q)) (hx : TableBits (fun q : ℕ => S q.unpair.1)) :
    BinaryPrinted (fun q => loadMap (a' q) (e' q) (hm₀ q) (hb₀ q) (hs q) (hf q)) :=
  let hu := TMPair.unpair.fst
  ⟨fast_const 1,firstPair_fast,placeAll_fast (hn.comp hu) (hm.comp hu) (ha.comp hu)
    (hb.comp hu) (he.comp hu) hx⟩

end PositiveRoute

open PositiveRoute

def psRouteIn (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    BinaryMap (m*b) (psRack m a b e) :=
  loadMap (X:=fun _ => m*b) a e hm hb le_rfl (fun _ _ => Nat.lt_succ_self _)

def psRouteFlagsIn (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    BinaryMap (m*b+m) (psRack m a b e) :=
  loadMap (X:=fun i => m*b+i) a e hm hb (Nat.le_add_right ..)
    ((seq_at _ _).weaken (Nat.le_succ _))

theorem psRouteIn_run (a e : ℕ) (hm : 0<m) (hb : 0<b) (s : Fin m → Bits b) :
    ComputesBits (psRouteIn a e hm hb) (pack s) (psRackBits a e s (zeros m)) :=
  fun _ hx hu => loadMap_run a e hm hb le_rfl _ s _ hx (fun hz _ => hz) hu

theorem psRouteFlagsIn_run (a e : ℕ) (hm : 0<m) (hb : 0<b) (s : Fin m → Bits b) (z : Bits m) :
    ComputesBits (psRouteFlagsIn a e hm hb) (join (pack s) z) (psRackBits a e s z) := by
  intro v hx hu
  obtain ⟨hs,hz⟩ := at_join.mp hx
  rw [Nat.zero_add] at hz
  exact loadMap_run a e hm hb (Nat.le_add_right ..) _ s z hs (fun _ => hz) hu

theorem psRouteIn_print (ha : Fast a') (he : Fast e') (hm : Fast m') (hb : Fast b')
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) :
    BinaryPrinted (fun q => psRouteIn (a' q) (e' q) (hm₀ q) (hb₀ q)) :=
  loadMap_print (S:=fun q _ => m' q*b' q) ha he hm hb (nprod hm hb) hm₀ hb₀
    (fun _ => le_rfl) (fun _ _ _ => Nat.lt_succ_self _)
    (fun {_} _ => (nprod hm hb).comp TMPair.unpair.fst)

theorem psRouteFlagsIn_print (ha : Fast a') (he : Fast e') (hm : Fast m') (hb : Fast b')
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) :
    BinaryPrinted (fun q => psRouteFlagsIn (a' q) (e' q) (hm₀ q) (hb₀ q)) :=
  loadMap_print (S:=fun q i => m' q*b' q+i) ha he hm hb (nplus (nprod hm hb) hm)
    hm₀ hb₀ (fun _ => Nat.le_add_right ..) (fun _ => (seq_at _ _).weaken (Nat.le_succ _))
    (fun {_} hi => nplus ((nprod hm hb).comp TMPair.unpair.fst) hi)

theorem psRouteIn_count (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    (psRouteIn a e hm hb).count = 1 := rfl

theorem psRouteFlagsIn_count (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    (psRouteFlagsIn a e hm hb).count = 1 := rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Spin Print
section

/-! # Uniformity and local gate count for the controlled coin -/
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

variable {N' : ℕ → ℕ} {F : ∀ q, BinaryMap (n' q) (w' q)}

theorem psNeeded_fast (hn : Fast n') (hw : Fast w') (hp : Fast p') (he : BinaryPrinted F) :
    Fast (fun q => psNeeded (F q) (p' q)) :=
  nplus (nplus (nplus (nplus (nplus hn hn) hw) he.count) (fast_const 8))
    (positiveCoinWidth_fast hw hp)

theorem psPost_print (hn : Fast n') (hw : Fast w') (hk : ∀ q, 0<n' q) (he : BinaryPrinted F) :
    BinaryPrinted (fun q => psPost (hk q) (F q)) := by
  have hi := BinaryPrinted.fst hk (fun _ => 1)
  have hl := BinaryPrinted.snd hn (g:=fun _ => 1) (fun _ => Nat.one_pos)
  have hd := nplus hn (fast_const 1)
  exact hi.pair ((he.comp hi hd hn).pair (psNot_print.comp hl hd (fast_const 1)) hd hw) hd hn

theorem psReverse_print (hn : Fast n') (hw : Fast w') (hk : ∀ q, 0<n' q) :
    BinaryPrinted (fun q => psReverse (hk q) (w' q)) := by
  have hi := BinaryPrinted.fst hk (fun q => w' q+1)
  have hm := nplus hw (fast_const 1)
  have hd := nplus hn hm
  have h₁ := BinaryPrinted.snd hw (g:=fun _ => 1) (fun _ => Nat.one_pos)
  have h₂ := BinaryPrinted.snd hn (g:=fun q => w' q+1) (fun _ => Nat.succ_pos _)
  exact hi.pair (psNot_print.comp (h₁.comp h₂ hd hm) hd (fast_const 1)) hd hn

theorem psSpin_print (hn : Fast n') (hw : Fast w') (hp : Fast p') (hd : Fast N')
    (hk : ∀ q, 0<n' q) (he : BinaryPrinted F) (hf : ∀ q, psNeeded (F q) (p' q) ≤ N' q) :
    Uniform parameters N' (fun q => psSpin (hk q) (hf q)) := by
  have h₁ := codec_print hn (nplus hn hw) ((psSame_print hk).pair he hn hn) (BinaryPrinted.fst hk w')
  have h₂ := codec_print (nplus hn (fast_const 1)) (nplus hn (nplus hw (fast_const 1)))
    (psPost_print hn hw hk he) (psReverse_print hn hw hk)
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (widen_uniform h₁ hd (fun q => psPre_fit (hk q) (hf q)))
      (widen_uniform (carry_uniform (positiveCoin_print hw hp) hn) hd (fun q => psCoin_fit (hf q))))
    (TMAdjoint.uniform_dagger (widen_uniform h₂ hd (fun q => psPost_fit (hk q) (hf q))))

theorem psSpin_cost {F : BinaryMap n w} (hn : 0<n) (hf : psNeeded F p≤N) :
    (psSpin hn hf).length ≤ 30*(n+w+F.count+2)+(positiveCoin w p).length := by
  unfold psSpin
  simp only [List.length_append,dagger_cost,widen_length,carry,place_length]
  have h₁ := codec_fee (psPre hn F) (BinaryMap.fst hn w)
  have h₂ := codec_fee (psPost hn F) (psReverse hn w)
  simp only [psPre,psPost,psSame,psReverse,BinaryMap.pair,BinaryMap.fst,BinaryMap.snd,
    BinaryMap.slice,BinaryMap.wiring,BinaryMap.comp,psNot] at h₁ h₂ ⊢
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Accum
section

/-! # The four-L-step refinement and its error on arbitrary coherent inputs -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open NandCompiler (join ket)
open LabelConversion (Packed Tableau)
open RefineCode (Sites Keys)
open scoped Classical
variable {n d h N L : ℕ} {δ : ℝ}

theorem psAccum (c : Bool) (D : ℕ → Circuit N) (L : ℕ)
    (ht : ∀ h < 4*L, ∃ R : BlockFlow N, R.Implements (D h) δ ∧
      ∀ (J : Tableau n d) (K : Keys n h),
        R.step (basisPad N (psSource J K))
          (∑ z : Bits n, (Real.sqrt (COneLaw.P (RefineLists.lists (psOrderSites c J) K)
            (z ∘ RefineCode.order (psOrderSites c J) K)):ℂ) •
            basisPad N (psSource J (RefineKeys.append K z)))) :
    ∃ R : BlockFlow N, R.Implements (rowRange D (4*L)) (↑(4*L:ℕ)*δ) ∧
      ∀ J : Tableau n d, R.step (basisPad N (decodeData J))
        (∑ K : Keys n (4*L), (Real.sqrt (RefineKeys.weight (psOrderSites c J) K):ℂ) •
          basisPad N (psSource J K)) :=
  psAccum_range c D (4*L) ht

theorem psAccum_coherent {R : BlockFlow N} {U : Circuit N} (c : Bool)
    (hR : R.Implements U δ)
    (ht : ∀ J : Tableau n d, R.step (basisPad N (decodeData J)) (psAccumState N h c J))
    (ψ : Tableau n d → ℂ) :
    ‖run U (∑ J, ψ J • basisPad N (decodeData J)) - ∑ J, ψ J • psAccumState N h c J‖ ≤
      δ*‖∑ J, ψ J • basisPad N (decodeData J)‖ :=
  hR _ _ (BlockFlow.weighted ψ ht)

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Digit
section

/-! # The selected rotation and exact cancellation of the uncontrolled vacuum -/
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

theorem mdFlat_run (c : Circuit n) (y : Bits b) (v : Space n) :
    run (place (flat n b) c) (branch y v) = branch y (run c v) := by
  apply (split (flat n b)).injective
  apply PiLp.ext
  intro z
  rw [place_run,branch_at,branch_at]
  split <;> simp

def mdPark (j : Fin b) (g : Circuit n) :=
  mdX n j ++ place (flat (n+3) b) (parkCircuit g) ++ dagger (mdX n j)

theorem mdPark_run (j : Fin b) (hg : quiet g) (y : Bits b) (v : Space n) :
    run (mdPark j g) (branch y (clean n 3 v)) =
      branch y (clean n 3 (if y j then run g v else v)) := by
  rw [mdPark,run_append,run_append,mdX_run,mdFlat_run,parkCircuit_run hg,run_dagger]
  apply (run (mdX n j)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,mdX_run]
  cases y j <;> rfl

def mdPrep (b : ℕ) (f : Circuit n) :=
  place (flat (n+3) b) (place (flat n 3) f)

theorem mdPrep_run (y : Bits b) (v : Space n) :
    run (mdPrep b f) (branch y (clean n 3 v)) =
      branch y (clean n 3 (run f v)) := by
  rw [mdPrep,mdFlat_run]
  exact congrArg (branch y) (CountLayout.active (flat n 3) f v)

def mdDigit (j : Fin b) (f g : Circuit n) :=
  mdPrep b f ++ mdPark j g ++ dagger (mdPrep b f)

theorem mdDigit_run (j : Fin b) (hg : quiet g) (y : Bits b) (v : Space n) :
    run (mdDigit j f g) (branch y (clean n 3 v)) =
      branch y (clean n 3 (if y j then run (f ++ g ++ dagger f) v else v)) := by
  rw [mdDigit,run_append,run_append,mdPrep_run,mdPark_run j hg,run_dagger]
  apply (run (mdPrep b f)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,mdPrep_run,run_append,run_append,run_dagger]
  split
  · rw [LinearIsometryEquiv.apply_symm_apply]
  · rfl

theorem mdDigit_print (hw : Fast W) (hb : Fast B) (hj : Fast (fun q => (J q).val))
    (hf : Uniform parameters W F) (hg : Uniform parameters W G) :
    Uniform parameters (fun q => W q+3+B q) (fun q => mdDigit (J q) (F q) (G q)) := by
  have hw' := nplus hw (fast_const 3)
  have hh := PSTail.flat_print hb hw' (PSTail.flat_print (fast_const 3) hw hf)
  have hu := mdX_print hw hb hj
  have hv := PSTail.flat_print hb hw' (parkCircuit_print hg)
  exact uniform_append (uniform_append hh (uniform_append (uniform_append hu hv)
    (uniform_dagger hu))) (uniform_dagger hh)

theorem mdDigit_fee (j : Fin b) (f g : Circuit n) :
    1 ≤ (mdDigit j f g).length ∧ (mdDigit j f g).length ≤ 2*f.length + 29*g.length + 4 := by
  simp only [mdDigit,mdPrep,mdPark,List.length_append,dagger_cost,place_length,
    show (mdX n j).length=2 from rfl]
  have := parkCircuit_fee g
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Action
section

/-! # Preparing the first keys and erasing the reference keys on padded columns -/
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

def psKeysClose (n d h : ℕ) (c : Bool) (P : Circuit N) (δ : ℝ) :=
  ∀ J : Tableau n d,
    ‖run P (basisPad N (decodeData J)) - psAccumState N h c J‖ ≤ δ

def psSortExact (n d h : ℕ) (A : Circuit N) :=
  ∀ (J : Tableau n d) (K : Keys n h),
    run A (basisPad N (psSource J K)) = basisPad N (psSorted J K)

namespace PSTail

theorem keys_pad (hs : psSpan n d h ≤ N) (hm : N≤m) (c : Bool) (J : Tableau n d) :
    ReachPad hm (psAccumState N h c J) = psAccumState m h c J := by
  simp only [psAccumState,map_sum,map_smul,pad_more hs hm]

theorem prepare_more {P : Circuit N} {c : Bool} (hs : psSpan n d h ≤ N) (hm : N≤m)
    (hp : psKeysClose n d h c P δ) (J : Tableau n d) :
    ‖run (widen hm P) (basisPad m (decodeData J)) - psAccumState m h c J‖ ≤ δ := by
  have hd : compactCellsSize n d ≤ N := (Nat.le_add_right ..).trans hs
  rw [← pad_more hd hm,← keys_pad hs hm,widen_run,← map_sub,LinearIsometry.norm_map]
  exact hp J

def sorted (m h : ℕ) (J : Tableau n d) :=
  ∑ K : Keys n h, (Real.sqrt (weight (sites J) K):ℂ) • basisPad m (psSorted J K)

def reference (m h : ℕ) (J : Tableau n d) :=
  ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
    ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
      basisPad m (join (psSource J K) (history J T))

theorem prepare_sort {P A : Circuit N} (hs : psSpan n d h+n*bits n ≤ N) (hm : N≤m)
    (hp : psKeysClose n d h false P δ) (ha : psSortExact n d h A) (J : Tableau n d) :
    ‖run (widen hm (P++A)) (basisPad m (decodeData J)) - sorted m h J‖ ≤ δ := by
  have hd : compactCellsSize n d ≤ N := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hs)
  have he : ReachPad hm (run A (psAccumState N h false J)) = sorted m h J := by
    simp only [psAccumState,map_sum,map_smul,ha J,pad_more hs hm]
    rfl
  rw [← pad_more hd hm,← he,widen_run,run_append,← map_sub,LinearIsometry.norm_map,
    ← map_sub,LinearIsometryEquiv.norm_map]
  exact hp J

theorem erase_reference {Q : Circuit N} (hm : psSpan n d h < m)
    (hs : psSpan n d h ≤ N) (hn : N ≤ m) (hq : psKeysClose n d h true Q δ)
    (J : Tableau n d) :
    ‖run (dagger (dock hm (n*bits n)) ++ place (flat m (n*bits n)) (dagger (widen hn Q)))
        (reference (m+n*bits n) h J) -
      frame J (basisPad m (decodeData J))‖ ≤ δ := by
  rw [run_append,reference,frame_undock J h hm,frame_run,frame_dist,run_dagger,
    ← (run (widen hn Q)).norm_map, map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact prepare_more hs hn hq J

theorem next_step {x y z : Space N} {Q : Circuit N}
    (he : ‖x - y‖ ≤ δ) (hf : ‖run Q y - z‖ ≤ ε) : ‖run Q x - z‖ ≤ δ+ε := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run Q y) _).trans (add_le_add ?_ hf)
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact he

end PSTail
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Alphabet
section

/-! # Stable letter extraction for the consecutive coordinate convention -/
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

abbrev input (n d h : ℕ) := psSpan n d h + n
abbrev lettersCost (n d : ℕ) := stableCost n (bits d) 0
abbrev temp (n d h : ℕ) := input n d h + lettersCost n d
def records (n d : ℕ) := wordAt 0 (gridRecordWidth n d)
def sym (n d : ℕ) := packetOutSymbols 0 n d
def lettersRows (n d h : ℕ) :=
  stableRows (input n d h) n (bits d) 0 (sym n d) (sym n d)
def bank (n d h : ℕ) :=
  keyBank 0 n (rankSortBank (input n d h) n (bits d) (sym n d))

theorem letters_le (n d h : ℕ) : input n d h+2 ≤ temp n d h :=
  Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem record_safe (n d h : ℕ) : Available (input n d h) n (gridRecordWidth n d) (records n d) :=
  fun i hi => (wordAt_before 0 n (gridRecordWidth n d) i hi).weaken
    (show 0+compactCellsSize n d ≤ compactCellsSize n d+n*h+n by omega)

theorem sym_safe (n d h : ℕ) : ReadyRows (input n d h) (bits d) 0 n (sym n d) (sym n d) :=
  letterRank_init (fun i hi => (split_safe (w:=bits n+bits n) (d:=bits d)
    (record_safe n d h i hi)).2)

theorem bank_safe (n d h : ℕ) : Available (temp n d h) n (bits d) (bank n d h) :=
  (stable_ranges (stable_before (sym_safe n d h))).2.2

def args (J : Tableau n d) (K : Keys n h) (Z : Bits n) := join (psSource J K) Z

theorem cells_read (hx : AtBits v 0 (args J K Z)) (i : Fin n) :
    Reads v (records n d i.val) (code (RefineCode.data J i)) :=
  packed_at (P:=Packed.mk (RefineCode.data J)) (at_join.mp (at_join.mp hx).1).1 i

theorem bank_read (hx : AtBits v 0 (args J K Z))
    (hu : Runs (input n d h) (lettersCost n d) (lettersRows n d h) v) :
    FixedPair v (input n d h) ∧ storesLetters v (bank n d h) (Tableaux.letters J.2) := by
  have hs : RecordInputs v (LabelRank.data (symbols J)) (sym n d) (sym n d) :=
    fun i => ⟨(reads_word (fin_numbered _)).mp (read_parts (cells_read hx i)).2,fun _ hj => by omega⟩
  obtain ⟨σ,_,ht,ho,_⟩ := stable_output hs hu
  refine ⟨firstPair_run (concat_run hu).1,?_⟩
  intro i
  have he : Encodes v (bits d) (bank n d h i.val) (symbols J (σ i)).val := (ht i).2.2
  rw [decode_letters _ _ ho i] at he
  exact he

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Zip
section

/-! # Refinement key extension by a single low bit, in original cell order -/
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

theorem span_pos (hn : 2≤n) (d h : ℕ) : 0 < psSpan n d h := by
  have hp : 0 < bits n := Nat.clog_pos (by decide) (by omega)
  unfold psSpan compactCellsSize gridRecordWidth
  positivity

theorem span_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psSpan (f q) (g q) (e q)) :=
  nplus (compactCellsSize_fast hf hg) (nprod hf he)

theorem key_read {J : Tableau n d} {K : Keys n h}
    (hx : AtBits v 0 (psSource J K)) (i : Fin n) :
    Encodes v h (wordAt (compactCellsSize n d) h i.val) (K i).val := by
  have ht := (at_join.mp hx).2
  rw [Nat.zero_add] at ht
  exact (readsKey _).mp (packed_at (P:=Packed.mk (fun j => BitVec.ofFin (K j))) ht i)

theorem field_eq (K : Keys n h) (Z : Bits n) (i : Fin n) :
    (append K Z i).val = field 1 (K i).val (Z i).toNat := by
  rw [RefineKeys.append_val,field,pow_one,Nat.add_comm]

def zipRow (n d h i : ℕ) :=
  joinAt 1 (fun _ => psSpan n d h+i) (wordAt (compactCellsSize n d) h i)

def zipOut (n d h : ℕ) :=
  joinAt (compactCellsSize n d) id (interleave (h+1) (zipRow n d h))

theorem zip_safe (n d h : ℕ) : Accepts (psSpan n d h+n) (psSpan n d (h+1)) (zipOut n d h) := by
  apply join_safe (fun i hi => hi.trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  apply interleave_safe
  intro i hi
  have ha : Accepts (psSpan n d h+n) 1 (fun _ => psSpan n d h+i) :=
    fun _ _ => Nat.add_lt_add_left hi _
  have hb := (wordAt_before (compactCellsSize n d) n h i hi).weaken (Nat.le_add_right _ n)
  exact (Nat.add_comm 1 h) ▸ (join_safe ha hb)

def zip (n d h : ℕ) (hn : 2≤n) : BinaryMap (psSpan n d h+n) (psSpan n d (h+1)) :=
  BinaryMap.wiring (span_pos hn d (h+1)) _ (zip_safe n d h)

theorem zip_run (hn : 2≤n) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (zip n d h hn) (join (psSource J K) Z) (psSource J (append K Z)) := by
  intro v hv _
  obtain ⟨hx,hz⟩ := at_join.mp hv
  rw [Nat.zero_add] at hz
  refine (reads_seq (at_join.mp hx).1).joined ?_
  apply reads_packed (x:=Packed.mk (fun i => BitVec.ofFin (append K Z i)))
  intro i
  apply (readsKey _).mpr
  have hz' : Reads v (fun _ => psSpan n d h+i.val) (positiveBool (Z i)) := fun _ => hz i
  rw [field_eq]
  exact (Nat.add_comm 1 h) ▸ (join_value (flagFits _) ((readsFlag _).mp hz') (key_read hx i))

def unRow (n d h i : ℕ) := wordAt (compactCellsSize n d) (h+1) i

def unzipOut (n d h : ℕ) :=
  joinAt (psSpan n d h)
    (joinAt (compactCellsSize n d) id (interleave h (fun i => beyond 1 (unRow n d h i))))
    (fun i => unRow n d h i 0)

theorem unzip_safe (n d h : ℕ) :
    Accepts (psSpan n d (h+1)) (psSpan n d h+n) (unzipOut n d h) := by
  have hr : Available (psSpan n d (h+1)) n (h+1) (unRow n d h) :=
    wordAt_before (compactCellsSize n d) n (h+1)
  apply join_safe _ (fun i hi => hr i hi 0 (Nat.succ_pos _))
  apply join_safe (fun i hi => hi.trans_le (Nat.le_add_right ..))
  exact interleave_safe (fun i hi => beyond_safe (hr i hi) (Nat.add_comm 1 h).le)

def unzip (n d h : ℕ) (hn : 2≤n) : BinaryMap (psSpan n d (h+1)) (psSpan n d h+n) :=
  BinaryMap.wiring (Nat.add_pos_left (span_pos hn d h) n) _ (unzip_safe n d h)

theorem unzip_run (hn : 2≤n) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (unzip n d h hn) (psSource J (append K Z)) (join (psSource J K) Z) := by
  intro v hv _
  have ht (i : Fin n) : Encodes v 1 (unRow n d h i.val) (Z i).toNat ∧
      Encodes v h (beyond 1 (unRow n d h i.val)) (K i).val := by
    apply split_value (flagFits _)
    rw [← field_eq,Nat.add_comm 1 h]
    exact key_read hv i
  change Reads v (unzipOut n d h) (join (join (decodeData J) (psKeys K)) Z)
  unfold unzipOut psSpan
  refine Reads.joined (Reads.joined (reads_seq (at_join.mp hv).1) ?_) ?_
  · exact reads_packed (x:=Packed.mk (fun i => BitVec.ofFin (K i)))
      (fun i => (readsKey _).mpr (ht i).2)
  · exact fun i => (readsFlag _).mpr (ht i).1 0

end PSAppend
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Ports
section

/-! # Joint width and length bound and coherent insertion of a selected cell -/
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

def rfPortsCost := 36595

theorem rfPorts_bound (d : ℕ) (hk : k<n) (hw : 0<w) :
    rfPortsWidth n d w + (rfPorts n d w k hk hw).length ≤
      rfPortsCost*n^2*(bits d+bits n+w+1)^2 := by
  have hn := Nat.zero_lt_of_lt hk
  have hs := rfSwapWord_bound n d w k hk
  have hg := stripLookup_emit_bound hn hw k (rfPorts_lookup n d w)
  have hl := stripLookup_bound hn d w
  have h : n*(bits d+bits n+w+1) ≤ n^2*(bits d+bits n+w+1)^2 :=
    Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
  rw [Nat.mul_assoc] at hs
  have hs' := hs.trans (Nat.mul_le_mul_left 64 h)
  rw [rfPorts,List.length_append,widen_length]
  conv_lhs => lhs; unfold rfPortsWidth
  refine le_trans (b:= (rfSwapWidth n d w + (rfSwapWord n d w k hk).length) +
      (stripLookupFee n d w +
        (mapEmit (stripLookup n d w k hn hw) (rfPorts_lookup n d w)).length))
    (by exact le_of_eq (by ac_rfl)) ?_
  exact (Nat.add_le_add hs' (Nat.add_le_add hl hg)).trans_eq
    (by unfold rfPortsCost stripLookupCost; ring)

theorem rfPorts_agree (J : Tableau n d) (T U : SYT J.1) (ht : StripLaw.agree T U k) :
    rfPrefixBits J k U = rfPrefixBits J k T := by
  have he : rfHistory k U = rfHistory k T := by
    funext i
    unfold rfHistory
    split
    next hi => rw [ht ⟨i,hi.1⟩ hi.2]
    rfl
  rw [rfPrefixBits,rfPrefixBits,he]

/-- After a coherent choice of cell the adjoint restores the corresponding child prefix. -/
theorem rfPorts_child (hw : 0<w) (J : Tableau n d) (T U : SYT J.1) (l : Fin n)
    (x : Cell J.1) (hu : U ∈ StripLaw.child J.2 T l x) (hfit : 2*n<2^w) :
    run (dagger (rfPorts n d w l.val l.isLt hw))
      (basisPad (rfPortsWidth n d w) (join (rfPrefixBits J l.val T)
        (join (rfWord n w (rfTape (StripLaw.pool J.2 T l)))
          (code (BitVec.ofNat (bits n) (rfIndex x)))))) =
      basisPad (rfPortsWidth n d w) (rfPrefixBits J (l.val+1) U) := by
  obtain ⟨ha,hx⟩ := Finset.mem_filter.mp hu
  obtain ⟨hr,he⟩ := (StripLaw.mem_fibre J.2 T U l.val).mp ha
  rw [← rfPorts_agree J T U he,StripLaw.pool_eq J.2 T U l he,← hx]
  exact rfPorts_restore hw J U hr l hfit

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route
section

/-! # Reading back the data and flags by direct addressing -/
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
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

open NandCompiler (zeros)
open SchurCode (pack)
variable {a' b' m' e' r' : ℕ → ℕ} {r : ℕ}

namespace PositiveRoute

def data (a b e : ℕ) (i j : ℕ) := (a+b+1+e)*i+(a+j)
def flag (a b e : ℕ) (i : ℕ) := (a+b+1+e)*i+(a+b)

theorem at_cell (a e : ℕ) {s : Fin m → Bits b} {z : Bits m}
    (hx : AtBits v 0 (psRackBits a e s z)) (i : Fin m) :
    Reads v (data a b e i.val) (s i) ∧ v (flag a b e i.val) = z i := by
  have h := atRow (at_join.mp hx).1 i
  obtain ⟨hu,hz⟩ := at_join.mp (at_join.mp h).1
  constructor
  · intro j
    rw [data,← Nat.add_assoc]
    exact (at_join.mp hu).2 j
  · exact hz 0

theorem data_safe (m a b e : ℕ) :
    Available (psRack m a b e) m b (data a b e) := by
  intro i hi j hj
  have ht := wordAt_before 0 m (a+b+1+e) i hi (a+j) (by omega)
  rw [wordAt,Nat.zero_add,Nat.zero_add] at ht
  exact ht.trans_le (Nat.le_add_right ..)

theorem flag_safe (m a b e : ℕ) :
    Accepts (psRack m a b e) m (flag a b e) := by
  intro i hi
  have ht := wordAt_before 0 m (a+b+1+e) i hi (a+b) (by omega)
  rw [wordAt,Nat.zero_add,Nat.zero_add] at ht
  exact ht.trans_le (Nat.le_add_right ..)

theorem data_fast (ha : Fast a') (hb : Fast b') (he : Fast e') :
    TableBits (fun q => interleave (b' q) (data (a' q) (b' q) (e' q))) := by
  have ht := nplus (nplus (nplus ha hb) (fast_const 1)) he
  intro j hj
  exact interleave_fast (B:=fun q => data (a' q) (b' q) (e' q)) hb
    (fun {_} hi {_} hk => nplus (nprod ht hi) (nplus ha hk)) hj

theorem flag_fast (ha : Fast a') (hb : Fast b') (he : Fast e') :
    TableBits (fun q => flag (a' q) (b' q) (e' q)) := by
  have ht := nplus (nplus (nplus ha hb) (fast_const 1)) he
  intro j hj
  exact nplus (nprod ht hj) (nplus ha hb)

end PositiveRoute

open PositiveRoute

def psRouteOut (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    BinaryMap (psRack m a b e) (m*b) :=
  BinaryMap.wiring (Nat.mul_pos hm hb) _ (interleave_safe (data_safe m a b e))

def psRouteFlagsOut (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    BinaryMap (psRack m a b e) (m*b+m) :=
  BinaryMap.wiring (Nat.add_pos_left (Nat.mul_pos hm hb) _) _
    (join_safe (interleave_safe (data_safe m a b e)) (flag_safe m a b e))

theorem psRouteOut_run (a e : ℕ) (hm : 0<m) (hb : 0<b) (s : Fin m → Bits b) :
    ComputesBits (psRouteOut a e hm hb) (psRackBits a e s (zeros m)) (pack s) :=
  fun _ hx _ => collect (fun i => (at_cell a e hx i).1)

theorem psRouteFlagsOut_run (a e : ℕ) (hm : 0<m) (hb : 0<b) (s : Fin m → Bits b) (z : Bits m) :
    ComputesBits (psRouteFlagsOut a e hm hb) (psRackBits a e s z) (join (pack s) z) :=
  fun _ hx _ => (collect (fun i => (at_cell a e hx i).1)).joined (fun i => (at_cell a e hx i).2)

theorem psRouteOut_print (ha : Fast a') (he : Fast e') (_hm : Fast m') (hb : Fast b')
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) :
    BinaryPrinted (fun q => psRouteOut (a' q) (e' q) (hm₀ q) (hb₀ q)) :=
  let hu := TMPair.unpair.fst
  ⟨fast_const 0,firstPair_fast,data_fast (ha.comp hu) (hb.comp hu) (he.comp hu)⟩

theorem psRouteFlagsOut_print (ha : Fast a') (he : Fast e') (hm : Fast m') (hb : Fast b')
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) :
    BinaryPrinted (fun q => psRouteFlagsOut (a' q) (e' q) (hm₀ q) (hb₀ q)) :=
  let hu := TMPair.unpair.fst
  ⟨fast_const 0,firstPair_fast,joinAt_fast ((nprod hm hb).comp hu)
    (data_fast (ha.comp hu) (hb.comp hu) (he.comp hu))
    (PositiveRoute.flag_fast (ha.comp hu) (hb.comp hu) (he.comp hu))⟩

theorem psRouteOut_count (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    (psRouteOut a e hm hb).count = 0 := rfl

theorem psRouteFlagsOut_count (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    (psRouteFlagsOut a e hm hb).count = 0 := rfl

end FourierSchur.SmallUniform

end
end
