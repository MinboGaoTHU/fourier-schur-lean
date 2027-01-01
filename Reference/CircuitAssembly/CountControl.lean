import Reference.CircuitPrimitives.PermutationNetworkPair
import Reference.Uniformity.BranchSignTM
import Reference.Uniformity.RefineLookup
import Reference.Uniformity.LetterEncoding
import Reference.Recursion.RecursionNodeBatch
import Reference.SchurTransform.TrimmingCost
import Reference.Uniformity.GridOffset

-- Main Bundle Count Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem mdSeparate (n : ℕ) (j : Fin b) : right (n+3) b j ≠ mdFlag n b := by sorry

def mdX (n : ℕ) (j : Fin b) : Circuit (n+3+b) :=
  [controlNot (right (n+3) b j) (mdFlag n b) (mdSeparate n j)] ++ [bitNot (mdFlag n b)]

theorem mdX_ket (j : Fin b) (y : Bits b) (x : Bits n) :
    run (mdX n j) (ket (join (join x (zeros 3)) y)) =
      ket (join (join x (skipper (!(y j)))) y) := by sorry

theorem mdX_run (j : Fin b) (y : Bits b) (v : Space n) :
    run (mdX n j) (branch y (clean n 3 v)) = branch y (skipSlot n (!(y j)) v) := by sorry

theorem mdX_print (hw : Fast W) (hb : Fast B) (hj : Fast (fun q => (J q).val)) :
    Uniform parameters (fun q => W q+3+B q) (fun q => mdX (W q) (J q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖∑ i, c i • slot (flat N w) (r i) (v i)‖^2 = ∑ i, ‖c i‖^2 * ‖v i‖^2 := by sorry

def history (J : Tableau n d) (T : SYT J.1) := rfWord n (bits n) (rfHistory n T)

def frame (J : Tableau n d) (v : Space N) : Space (N+n*bits n) :=
  ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
    slot (flat N (n*bits n)) (history J T) v

theorem frame_norm (J : Tableau n d) (v : Space N) : ‖frame J v‖ = ‖v‖ := by sorry

theorem frame_dist (J : Tableau n d) (v u : Space N) :
    ‖frame J v - frame J u‖ = ‖v-u‖ := by sorry

theorem frame_run (J : Tableau n d) (v : Space N) (Q : Circuit N) :
    run (place (flat N (n*bits n)) Q) (frame J v) = frame J (run Q v) := by sorry

theorem frame_dock (J : Tableau n d) (ha : compactCellsSize n d < N) :
    run (dock ha (n*bits n)) (frame J (basisPad N (decodeData J))) =
      ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
        basisPad (N+n*bits n) (rfPrefixBits J n T) := by sorry

theorem frame_undock (J : Tableau n d) (h : ℕ) (ha : psSpan n d h < N) :
    run (dagger (dock ha (n*bits n)))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
        ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
          basisPad (N+n*bits n) (join (psSource J K) (history J T))) =
    frame J (psAccumState N h true J) := by sorry

end PSTail
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Fields
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reads v X (join x y) ↔ Reads v X x ∧ Reads v (beyond n X) y := by sorry

theorem readsPack {x : Fin n → Bits w} (hx : ∀ i, Reads v (A i.val) (x i)) :
    Reads v (interleave w A) (pack x) := by sorry

theorem packAt {x : Fin n → Bits w} (hx : AtBits v z (pack x)) (i : Fin n) :
    Reads v (wordAt z w i.val) (x i) := by sorry

theorem readsKey (x : Fin (2^h)) :
    Reads v X (code (BitVec.ofFin x)) ↔ Encodes v h X x.val := by sorry

theorem readsFlag (x : Bool) :
    Reads v X (positiveBool x) ↔ Encodes v 1 X x.toNat := by sorry

theorem entryRead (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (ht : StableValues v (jobs c J K Z) (RefineCode.order (psOrderSites c J) K) A) :
    Reads v (interleave (psOrderWidth n d h) A) (psOrderBits c J K Z) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Ports Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          (code (BitVec.ofNat (bits n) (rfHistory t T l.val))))) := by sorry

theorem rfPorts_prefix (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (hT : Refines J.2 T) (l : Fin n) (_hfit : 2*n<2^w) :
    run (rfPorts n d w l.val l.isLt hw) (basisPad (rfPortsWidth n d w) (rfPrefixBits J l.val T)) =
      basisPad (rfPortsWidth n d w) (join (rfPrefixBits J l.val T)
        (join (rfWord n w (rfTape (StripLaw.pool J.2 T l)))
          (code (BitVec.ofNat (bits n) 0)))) := by sorry

theorem rfPorts_next (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (hT : Refines J.2 T) (l : Fin n) (_hfit : 2*n<2^w) :
    run (rfPorts n d w l.val l.isLt hw)
      (basisPad (rfPortsWidth n d w) (rfPrefixBits J (l.val+1) T)) =
      basisPad (rfPortsWidth n d w) (join (rfPrefixBits J l.val T)
        (join (rfWord n w (rfTape (StripLaw.pool J.2 T l)))
          (code (BitVec.ofNat (bits n) (rfIndex (T.val.symm l)))))) := by sorry

theorem rfPorts_restore (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (hT : Refines J.2 T) (l : Fin n) (hfit : 2*n<2^w) :
    run (dagger (rfPorts n d w l.val l.isLt hw))
      (basisPad (rfPortsWidth n d w) (join (rfPrefixBits J l.val T)
        (join (rfWord n w (rfTape (StripLaw.pool J.2 T l)))
          (code (BitVec.ofNat (bits n) (rfIndex (T.val.symm l))))))) =
      basisPad (rfPortsWidth n d w) (rfPrefixBits J (l.val+1) T) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by sorry

theorem psClock_padded_binary (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, 2≤n → 2≤d → 10≤q →
      ((n*(bits (d+n)+1)*f (psClock n (6*q)):ℕ):ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by sorry

open ElementarySize (const index)

def psClockFrontFee (F : ℕ → ℕ) (C r L : ℕ) := C*L^r + L*F L

theorem psClockFrontFee_poly (hf : IsPolynomial f) (C r : ℕ) :
    IsPolynomial (psClockFrontFee f C r) := by sorry

theorem psClockFrontFee_bound (f : ℕ → ℕ) (C r n d q : ℕ) :
    C*n*(bits d+1)*(bits n+bits q+1)^r + n*(bits (d+n)+1)*f (psClock n q) ≤
      n*(bits d+1)*psClockFrontFee f C r (psClock n q) := by sorry

theorem psClock_combined_rate (hf : IsPolynomial f) (C r : ℕ) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ ε : ℝ, 2≤n → 2≤d → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → ((C*n*(bits d+1)*(bits n+bits (6*q)+1)^r +
        n*(bits (d+n)+1)*f (psClock n (6*q)):ℕ):ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route In
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem room (a e : ℕ) (hm : 0<m) (hb : 0<b) : 1 < psRack m a b e := by sorry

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
    Reads v (loadMap a e hm hb hs hf).out (psRackBits a e s z) := by sorry

theorem loadMap_print (ha : Fast a') (he : Fast e') (hm : Fast m') (hb : Fast b') (hn : Fast f)
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) (hs : ∀ q, m' q*b' q ≤ f q)
    (hf : ∀ q, Accepts (f q+1) (m' q) (S q)) (hx : TableBits (fun q : ℕ => S q.unpair.1)) :
    BinaryPrinted (fun q => loadMap (a' q) (e' q) (hm₀ q) (hb₀ q) (hs q) (hf q)) := by sorry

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
    ComputesBits (psRouteIn a e hm hb) (pack s) (psRackBits a e s (zeros m)) := by sorry

theorem psRouteFlagsIn_run (a e : ℕ) (hm : 0<m) (hb : 0<b) (s : Fin m → Bits b) (z : Bits m) :
    ComputesBits (psRouteFlagsIn a e hm hb) (join (pack s) z) (psRackBits a e s z) := by sorry

theorem psRouteIn_print (ha : Fast a') (he : Fast e') (hm : Fast m') (hb : Fast b')
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) :
    BinaryPrinted (fun q => psRouteIn (a' q) (e' q) (hm₀ q) (hb₀ q)) := by sorry

theorem psRouteFlagsIn_print (ha : Fast a') (he : Fast e') (hm : Fast m') (hb : Fast b')
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) :
    BinaryPrinted (fun q => psRouteFlagsIn (a' q) (e' q) (hm₀ q) (hb₀ q)) := by sorry

theorem psRouteIn_count (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    (psRouteIn a e hm hb).count = 1 := by sorry

theorem psRouteFlagsIn_count (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    (psRouteFlagsIn a e hm hb).count = 1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Spin Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => psNeeded (F q) (p' q)) := by sorry

theorem psPost_print (hn : Fast n') (hw : Fast w') (hk : ∀ q, 0<n' q) (he : BinaryPrinted F) :
    BinaryPrinted (fun q => psPost (hk q) (F q)) := by sorry

theorem psReverse_print (hn : Fast n') (hw : Fast w') (hk : ∀ q, 0<n' q) :
    BinaryPrinted (fun q => psReverse (hk q) (w' q)) := by sorry

theorem psSpin_print (hn : Fast n') (hw : Fast w') (hp : Fast p') (hd : Fast N')
    (hk : ∀ q, 0<n' q) (he : BinaryPrinted F) (hf : ∀ q, psNeeded (F q) (p' q) ≤ N' q) :
    Uniform parameters N' (fun q => psSpin (hk q) (hf q)) := by sorry

theorem psSpin_cost {F : BinaryMap n w} (hn : 0<n) (hf : psNeeded F p≤N) :
    (psSpin hn hf).length ≤ 30*(n+w+F.count+2)+(positiveCoin w p).length := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Accum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          basisPad N (psSource J K)) := by sorry

theorem psAccum_coherent {R : BlockFlow N} {U : Circuit N} (c : Bool)
    (hR : R.Implements U δ)
    (ht : ∀ J : Tableau n d, R.step (basisPad N (decodeData J)) (psAccumState N h c J))
    (ψ : Tableau n d → ℂ) :
    ‖run U (∑ J, ψ J • basisPad N (decodeData J)) - ∑ J, ψ J • psAccumState N h c J‖ ≤
      δ*‖∑ J, ψ J • basisPad N (decodeData J)‖ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (place (flat n b) c) (branch y v) = branch y (run c v) := by sorry

def mdPark (j : Fin b) (g : Circuit n) :=
  mdX n j ++ place (flat (n+3) b) (parkCircuit g) ++ dagger (mdX n j)

theorem mdPark_run (j : Fin b) (hg : quiet g) (y : Bits b) (v : Space n) :
    run (mdPark j g) (branch y (clean n 3 v)) =
      branch y (clean n 3 (if y j then run g v else v)) := by sorry

def mdPrep (b : ℕ) (f : Circuit n) :=
  place (flat (n+3) b) (place (flat n 3) f)

theorem mdPrep_run (y : Bits b) (v : Space n) :
    run (mdPrep b f) (branch y (clean n 3 v)) =
      branch y (clean n 3 (run f v)) := by sorry

def mdDigit (j : Fin b) (f g : Circuit n) :=
  mdPrep b f ++ mdPark j g ++ dagger (mdPrep b f)

theorem mdDigit_run (j : Fin b) (hg : quiet g) (y : Bits b) (v : Space n) :
    run (mdDigit j f g) (branch y (clean n 3 v)) =
      branch y (clean n 3 (if y j then run (f ++ g ++ dagger f) v else v)) := by sorry

theorem mdDigit_print (hw : Fast W) (hb : Fast B) (hj : Fast (fun q => (J q).val))
    (hf : Uniform parameters W F) (hg : Uniform parameters W G) :
    Uniform parameters (fun q => W q+3+B q) (fun q => mdDigit (J q) (F q) (G q)) := by sorry

theorem mdDigit_fee (j : Fin b) (f g : Circuit n) :
    1 ≤ (mdDigit j f g).length ∧ (mdDigit j f g).length ≤ 2*f.length + 29*g.length + 4 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Tail Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ReachPad hm (psAccumState N h c J) = psAccumState m h c J := by sorry

theorem prepare_more {P : Circuit N} {c : Bool} (hs : psSpan n d h ≤ N) (hm : N≤m)
    (hp : psKeysClose n d h c P δ) (J : Tableau n d) :
    ‖run (widen hm P) (basisPad m (decodeData J)) - psAccumState m h c J‖ ≤ δ := by sorry

def sorted (m h : ℕ) (J : Tableau n d) :=
  ∑ K : Keys n h, (Real.sqrt (weight (sites J) K):ℂ) • basisPad m (psSorted J K)

def reference (m h : ℕ) (J : Tableau n d) :=
  ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
    ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
      basisPad m (join (psSource J K) (history J T))

theorem prepare_sort {P A : Circuit N} (hs : psSpan n d h+n*bits n ≤ N) (hm : N≤m)
    (hp : psKeysClose n d h false P δ) (ha : psSortExact n d h A) (J : Tableau n d) :
    ‖run (widen hm (P++A)) (basisPad m (decodeData J)) - sorted m h J‖ ≤ δ := by sorry

theorem erase_reference {Q : Circuit N} (hm : psSpan n d h < m)
    (hs : psSpan n d h ≤ N) (hn : N ≤ m) (hq : psKeysClose n d h true Q δ)
    (J : Tableau n d) :
    ‖run (dagger (dock hm (n*bits n)) ++ place (flat m (n*bits n)) (dagger (widen hn Q)))
        (reference (m+n*bits n) h J) -
      frame J (basisPad m (decodeData J))‖ ≤ δ := by sorry

theorem next_step {x y z : Space N} {Q : Circuit N}
    (he : ‖x - y‖ ≤ δ) (hf : ‖run Q y - z‖ ≤ ε) : ‖run Q x - z‖ ≤ δ+ε := by sorry

end PSTail
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Alphabet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem letters_le (n d h : ℕ) : input n d h+2 ≤ temp n d h := by sorry

theorem record_safe (n d h : ℕ) : Available (input n d h) n (gridRecordWidth n d) (records n d) := by sorry

theorem sym_safe (n d h : ℕ) : ReadyRows (input n d h) (bits d) 0 n (sym n d) (sym n d) := by sorry

theorem bank_safe (n d h : ℕ) : Available (temp n d h) n (bits d) (bank n d h) := by sorry

def args (J : Tableau n d) (K : Keys n h) (Z : Bits n) := join (psSource J K) Z

theorem cells_read (hx : AtBits v 0 (args J K Z)) (i : Fin n) :
    Reads v (records n d i.val) (code (RefineCode.data J i)) := by sorry

theorem bank_read (hx : AtBits v 0 (args J K Z))
    (hu : Runs (input n d h) (lettersCost n d) (lettersRows n d h) v) :
    FixedPair v (input n d h) ∧ storesLetters v (bank n d h) (Tableaux.letters J.2) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Append Zip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem span_pos (hn : 2≤n) (d h : ℕ) : 0 < psSpan n d h := by sorry

theorem span_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psSpan (f q) (g q) (e q)) := by sorry

theorem key_read {J : Tableau n d} {K : Keys n h}
    (hx : AtBits v 0 (psSource J K)) (i : Fin n) :
    Encodes v h (wordAt (compactCellsSize n d) h i.val) (K i).val := by sorry

theorem field_eq (K : Keys n h) (Z : Bits n) (i : Fin n) :
    (append K Z i).val = field 1 (K i).val (Z i).toNat := by sorry

def zipRow (n d h i : ℕ) :=
  joinAt 1 (fun _ => psSpan n d h+i) (wordAt (compactCellsSize n d) h i)

def zipOut (n d h : ℕ) :=
  joinAt (compactCellsSize n d) id (interleave (h+1) (zipRow n d h))

theorem zip_safe (n d h : ℕ) : Accepts (psSpan n d h+n) (psSpan n d (h+1)) (zipOut n d h) := by sorry

def zip (n d h : ℕ) (hn : 2≤n) : BinaryMap (psSpan n d h+n) (psSpan n d (h+1)) :=
  BinaryMap.wiring (span_pos hn d (h+1)) _ (zip_safe n d h)

theorem zip_run (hn : 2≤n) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (zip n d h hn) (join (psSource J K) Z) (psSource J (append K Z)) := by sorry

def unRow (n d h i : ℕ) := wordAt (compactCellsSize n d) (h+1) i

def unzipOut (n d h : ℕ) :=
  joinAt (psSpan n d h)
    (joinAt (compactCellsSize n d) id (interleave h (fun i => beyond 1 (unRow n d h i))))
    (fun i => unRow n d h i 0)

theorem unzip_safe (n d h : ℕ) :
    Accepts (psSpan n d (h+1)) (psSpan n d h+n) (unzipOut n d h) := by sorry

def unzip (n d h : ℕ) (hn : 2≤n) : BinaryMap (psSpan n d (h+1)) (psSpan n d h+n) :=
  BinaryMap.wiring (Nat.add_pos_left (span_pos hn d h) n) _ (unzip_safe n d h)

theorem unzip_run (hn : 2≤n) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :
    ComputesBits (unzip n d h hn) (psSource J (append K Z)) (join (psSource J K) Z) := by sorry

end PSAppend
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      rfPortsCost*n^2*(bits d+bits n+w+1)^2 := by sorry

theorem rfPorts_agree (J : Tableau n d) (T U : SYT J.1) (ht : StripLaw.agree T U k) :
    rfPrefixBits J k U = rfPrefixBits J k T := by sorry

/-- After a coherent choice of cell the adjoint restores the corresponding child prefix. -/
theorem rfPorts_child (hw : 0<w) (J : Tableau n d) (T U : SYT J.1) (l : Fin n)
    (x : Cell J.1) (hu : U ∈ StripLaw.child J.2 T l x) (hfit : 2*n<2^w) :
    run (dagger (rfPorts n d w l.val l.isLt hw))
      (basisPad (rfPortsWidth n d w) (join (rfPrefixBits J l.val T)
        (join (rfWord n w (rfTape (StripLaw.pool J.2 T l)))
          (code (BitVec.ofNat (bits n) (rfIndex x)))))) =
      basisPad (rfPortsWidth n d w) (rfPrefixBits J (l.val+1) U) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reads v (data a b e i.val) (s i) ∧ v (flag a b e i.val) = z i := by sorry

theorem data_safe (m a b e : ℕ) :
    Available (psRack m a b e) m b (data a b e) := by sorry

theorem flag_safe (m a b e : ℕ) :
    Accepts (psRack m a b e) m (flag a b e) := by sorry

theorem data_fast (ha : Fast a') (hb : Fast b') (he : Fast e') :
    TableBits (fun q => interleave (b' q) (data (a' q) (b' q) (e' q))) := by sorry

theorem flag_fast (ha : Fast a') (hb : Fast b') (he : Fast e') :
    TableBits (fun q => flag (a' q) (b' q) (e' q)) := by sorry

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
    ComputesBits (psRouteOut a e hm hb) (psRackBits a e s (zeros m)) (pack s) := by sorry

theorem psRouteFlagsOut_run (a e : ℕ) (hm : 0<m) (hb : 0<b) (s : Fin m → Bits b) (z : Bits m) :
    ComputesBits (psRouteFlagsOut a e hm hb) (psRackBits a e s z) (join (pack s) z) := by sorry

theorem psRouteOut_print (ha : Fast a') (he : Fast e') (_hm : Fast m') (hb : Fast b')
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) :
    BinaryPrinted (fun q => psRouteOut (a' q) (e' q) (hm₀ q) (hb₀ q)) := by sorry

theorem psRouteFlagsOut_print (ha : Fast a') (he : Fast e') (hm : Fast m') (hb : Fast b')
    (hm₀ : ∀ q, 0<m' q) (hb₀ : ∀ q, 0<b' q) :
    BinaryPrinted (fun q => psRouteFlagsOut (a' q) (e' q) (hm₀ q) (hb₀ q)) := by sorry

theorem psRouteOut_count (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    (psRouteOut a e hm hb).count = 0 := by sorry

theorem psRouteFlagsOut_count (a e : ℕ) (hm : 0<m) (hb : 0<b) :
    (psRouteFlagsOut a e hm hb).count = 0 := by sorry

end FourierSchur.SmallUniform

end
end
