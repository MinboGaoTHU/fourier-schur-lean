import Reference.Uniformity.PositiveMatchSortCost
import Reference.Uniformity.PositiveDrive
import Reference.Uniformity.PositiveFixed
import Reference.MatrixMultiplication.Bill
import Reference.CircuitAssembly.CountControl
import Reference.CircuitPrimitives.CountPhase

-- Small Uniform Chronology Positive Clean Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One binary printer for the entire coherent matrix sweep -/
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

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

variable {b' m' : ℕ → ℕ} {i' j' : ∀ q, Fin (r' q)}

theorem psStride_fast (ha : Fast a') (hb : Fast b') (he : Fast e') :
    Fast (fun q => psStride (a' q) (b' q) (e' q)) := by sorry

theorem psPlacement_print (hm : Fast m') (ha : Fast a') (hb : Fast b') (he : Fast e')
    (hu : ∀ q, 0<m' q)
    {D : ∀ q, Circuit (psStride (a' q) (b' q) (e' q)+a' q)}
    (hd : Uniform parameters _ D) (hp : ∀ q, 0<(D q).length) :
    Uniform parameters (fun q => psRack (m' q) (a' q) (b' q) (e' q))
      (fun q => psRoll (hu q) (fun i =>
        place (psSlice (psPair_fit i (a' q) (b' q) (e' q))) (D q)) (m' q)) := by sorry

theorem psClean_print (hm : Fast m') (hr : Fast r') (hw : Fast w') (hl : Fast L')
    (hp : Fast p') (he : Fast e') (hi : Fast (fun q => (i' q).val))
    (hj : Fast (fun q => (j' q).val)) (hm₀ : ∀ q, 0<m' q) (hr₀ : ∀ q, 0<r' q)
    (hf : ∀ q, psNeeded (psCurrentMap (w' q) (L' q) (i' q) (j' q)) (p' q)≤
      psStepSize (r' q) (w' q) (e' q))
    (hg : ∀ q, (psAdvanceMap (hr₀ q) (w' q)).count+3≤e' q) :
    Uniform parameters (fun q => psVolume (m' q) (r' q) (w' q) (e' q))
      (fun q => psClean (hm₀ q) (hf q) (hg q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Assembling both shifted coordinates and both flags at one site -/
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

def one (hn : 0<n) (d h L i : ℕ) :=
  (((tick n d h L false).pair (tick n d h L true)).comp (fetch hn d h i)).pair
    ((flag hn d h false i).pair (flag hn d h true i))

theorem one_run (hn : 0<n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (L : ℕ) (i : Fin n) :
    ComputesBits (one hn d h L i.val) (psOrderBits c J K Z)
      (positiveRawBits (CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L i)) := by sorry

theorem one_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a) (hb : Fast b)
    (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => one (hn q) (g q) (e q) (a q) (b q)) := by sorry

theorem one_bound (hn : 0<n) (d h L i : ℕ) :
    (one hn d h L i).count ≤ 24+96*(L+3)^2+28*(h+bits d) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The overhead in the logarithmic scale of Appendix J -/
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

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)} {β : ℝ}

def rfLogFactor (β : ℝ) := (2*β+2)+(8/Real.log 2)*8
def rfBound (β : ℝ) := ((rfGateConstant:ℝ)+1)*rfLogFactor β^5

theorem rfLogFactor_pos (hβ : 0<β) : 0<rfLogFactor β := by sorry

theorem rfBound_pos (hβ : 0<β) : 0<rfBound β := by sorry

theorem rfLogEstimate (hβ : 0<β) (hn : 2≤n) (hd : 2≤d)
    (hd' : (d:ℝ)≤(n:ℝ)^β) (he : 0<ε) (hu : ε≤1/10) :
    (rfLog n d ⌈1/ε⌉₊:ℝ) ≤ rfLogFactor β*Real.log (n/ε) := by sorry

theorem rfOverhead_rate (hβ : 0<β) (hn : 2≤n) (hd : 2≤d)
    (hd' : (d:ℝ)≤(n:ℝ)^β) (he : 0<ε) (hu : ε≤1/10) :
    (rfOverhead n d ⌈1/ε⌉₊:ℝ) ≤ rfBound β*(n:ℝ)^3*Real.log (n/ε)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform raw inputs to site records including the entire backward sweep -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

open COneLaw (Lists)
open CBuildLists (encoded)
open CBuildBase (RawInput)
open CTwoSystem (precision)

abbrev positiveLoadedWidth (L : ℕ) := psSiteWidth (positiveLanes L) (precision L)

def positiveLoad (hm : 0<m) (L : ℕ) :
    BinaryMap (m*positiveRawWidth L) (m*positiveLoadedWidth L) :=
  (psBackwardMap hm (positiveLanes_pos L) (precision L)).comp
    ((positiveDeck hm L).comp (positiveScan m L hm))

theorem positiveLoad_raw (hm : 0<m) (x : RawInput m L) :
    ComputesBits (positiveLoad hm L) (positiveInputBits x)
      (psSites (positiveBandData (positiveContexts x))) := by sorry

theorem positiveLoad_run (hm : 0<m) (L : ℕ) (s : Lists m n) :
    ComputesBits (positiveLoad hm L) (positiveInputBits (encoded s L))
      (psSites (positiveLoadedTable L s)) := by sorry

theorem positiveLoad_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveLoad (hm q) (l q)) := by sorry

theorem positiveLoadedWidth_fast (hl : Fast l) :
    Fast (fun q => positiveLoadedWidth (l q)) := by sorry

open ElementarySize (IsPolynomial const index)

theorem positiveLanes_poly : IsPolynomial positiveLanes := by sorry

theorem poPrecision_poly : IsPolynomial precision := by sorry

theorem positiveMatrixWidth_poly :
    IsPolynomial (fun L => pmWidth (positiveLanes L) (precision L)) := by sorry

theorem positiveOracleWidth_poly : IsPolynomial positiveOracleWidth := by sorry

theorem positiveLoadedWidth_poly : IsPolynomial positiveLoadedWidth := by sorry

def positiveLoadFee (L : ℕ) :=
  positiveScanCost.eval L + positiveOracleFee L + 170000000*(positiveLanes L+precision L+1)^8

theorem positiveLoad_cost : IsPolynomial positiveLoadFee := by sorry

theorem positiveLoad_bound (hm : 0<m) (L : ℕ) :
    (positiveLoad hm L).count ≤ m*positiveLoadFee L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Bare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reset the tape and export a full coherent sample -/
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

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

variable {b' m' : ℕ → ℕ} {i' j' : ∀ q, Fin (r' q)}

def psBareWidth (m r w e : ℕ) := m*psSiteWidth r w+m+psVolume m r w e+4

theorem psSite_pos (hr : 0<r) (w : ℕ) : 0<psSiteWidth r w := by sorry

theorem psBare_first (hm : 0<m) (hr : 0<r) (w e : ℕ) :
    bridgeRoom (psRouteIn (pmWidth r w) e hm (psSite_pos hr w))
      (psRouteOut (pmWidth r w) e hm (psSite_pos hr w)) ≤ psBareWidth m r w e := by sorry

theorem psBare_last (hm : 0<m) (hr : 0<r) (w e : ℕ) :
    bridgeRoom (psRouteFlagsIn (pmWidth r w) e hm (psSite_pos hr w))
      (psRouteFlagsOut (pmWidth r w) e hm (psSite_pos hr w)) ≤ psBareWidth m r w e := by sorry

theorem psBare_mid (m r w e : ℕ) : psVolume m r w e ≤ psBareWidth m r w e := by sorry

theorem psBare_data (m r w e : ℕ) : m*psSiteWidth r w+m ≤ psBareWidth m r w e := by sorry

def psBare (hm : 0<m) (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) :=
  widen (psBare_first hm hr w e) (codec _ _) ++
  widen (psBare_mid m r w e) (psClean hm hf hg) ++
  dagger (widen (psBare_last hm hr w e) (codec _ _))

def psVector (N : ℕ) (y : Bits n) (v : Bits m → ℂ) :=
  ∑ z : Bits m, v z • basisPad N (join y z)

theorem psBare_ok (hm : 0<m) (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) :
    ∃ R : BlockFlow (psBareWidth m r w e),
    R.Implements (psBare hm hf hg) (m*((2:ℝ)^p)⁻¹) ∧
    ∀ T : psBand m r w,
    R.step (basisPad _ (psSites T)) (psVector _ (psSites T) (COneTree.branch (psAmplitude T L a₀ b₀) m)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Both Algorithm 4.2 input maps from the retained tableau and independent keys -/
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

open PSOrder

def psDecode (n d h L : ℕ) (hn : 0<n) :
    BinaryMap (n*psOrderWidth n d h) (n*positiveRawWidth L) :=
  positiveTab (one hn d h L) hn

theorem psDecode_run (hn : 0<n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) (L : ℕ) :
    ComputesBits (psDecode n d h L hn) (psOrderBits c J K Z)
      (positiveInputBits (CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L)) := by sorry

theorem psDecode_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a)
    (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => psDecode (f q) (g q) (e q) (a q) (hn q)) := by sorry

theorem psDecode_bound (hn : 0<n) (d h L : ℕ) :
    (psDecode n d h L hn).count ≤ n*(24+96*(L+3)^2+28*(h+bits d)) := by sorry

def psInput (n d h L : ℕ) (c : Bool) (hn : 2≤n) :
    BinaryMap (psSpan n d h) (n*positiveRawWidth L) :=
  (psDecode n d h L (by omega)).comp (psZeroOrder n d h c hn)

theorem psInput_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (L : ℕ) :
    ComputesBits (psInput n d h L c hn) (psSource J K)
      (positiveInputBits (CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L)) := by sorry

theorem psInput_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psInput (f q) (g q) (e q) (a q) c (hn q)) := by sorry

theorem psInput_bound (hn : 2≤n) (d h L : ℕ) (c : Bool) :
    (psInput n d h L c hn).count ≤ 51*joinMass n (psKeyWidth n d h) (psPayloadWidth n)+
      n*(24+96*(L+3)^2+28*(h+bits d)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One algorithm on the binary triple, including the Fourier call and the inverse -/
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

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)} {β : ℝ}

abbrev rfKeyQFT (n t : ℕ) := comparisonKey (Nat.pair n t)
abbrev rfExtra (n d t : ℕ) := joinerExtra n d (6*t)
  (frameExtra n (rfKeyQFT n t)) (rfDecodeWidth n d (6*t))
abbrev rfKroviWidth (n d t : ℕ) := SchurCode.wires n d + rfExtra n d t
def rfKrovi (hn : 2≤n) (d t : ℕ) : Circuit (rfKroviWidth n d t) :=
  rfFull d (6*t) (fullPacket hn (rfKeyQFT n t))

theorem rfKrovi_print (hn : Fast n') (hd : Fast d') (ht : Fast t')
    (hn' : ∀ i,2≤n' i) (hd' : ∀ i,2≤d' i) :
    Uniform parameters (fun i => rfKroviWidth (n' i) (d' i) (t' i))
      (fun i => rfKrovi (hn' i) (d' i) (t' i)) := by sorry

def rfProgramWidth (x : Instance) := rfKroviWidth (max 2 x.1) (max 2 x.2.1) x.2.2
def rfProgram (x : Instance) : Circuit (rfProgramWidth x) :=
  rfKrovi (le_max_left 2 x.1) (max 2 x.2.1) x.2.2

theorem rfProgram_binary :
    Uniform parameters (fun z => rfProgramWidth (callParse z)) (fun z => rfProgram (callParse z)) := by sorry

theorem rfProgram_uniform : Uniform params rfProgramWidth rfProgram := by sorry

theorem rfProgram_inverse : Uniform params rfProgramWidth (fun x => dagger (rfProgram x)) := by sorry

theorem rfProgram_eq (hn : 2≤n) (hd : 2≤d) (t : ℕ) :
    HEq (rfProgram (n,d,t)) (rfKrovi hn d t) := by sorry

theorem rfKrovi_length (hn : 2≤n) (d t : ℕ) :
    (rfKrovi hn d t).length = (fullPacket hn (rfKeyQFT n t)).length + rfOverhead n d t := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Bare Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Single printer and linear dependence on tape length -/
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

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

variable {b' m' : ℕ → ℕ} {i' j' : ∀ q, Fin (r' q)}

theorem psBareWidth_fast (hm : Fast m') (hr : Fast r') (hw : Fast w') (he : Fast e') :
    Fast (fun q => psBareWidth (m' q) (r' q) (w' q) (e' q)) := by sorry

theorem psBare_print (hm : Fast m') (hr : Fast r') (hw : Fast w') (hl : Fast L')
    (hp : Fast p') (he : Fast e') (hi : Fast (fun q => (i' q).val))
    (hj : Fast (fun q => (j' q).val)) (hm₀ : ∀ q, 0<m' q) (hr₀ : ∀ q, 0<r' q)
    (hf : ∀ q, psNeeded (psCurrentMap (w' q) (L' q) (i' q) (j' q)) (p' q)≤
      psStepSize (r' q) (w' q) (e' q))
    (hg : ∀ q, (psAdvanceMap (hr₀ q) (w' q)).count+3≤e' q) :
    Uniform parameters (fun q => psBareWidth (m' q) (r' q) (w' q) (e' q))
      (fun q => psBare (hm₀ q) (hf q) (hg q)) := by sorry

theorem psRoll_cost (hm : 0<m) (h : ∀ j : Fin m, (C j).length ≤ t) :
    (psRoll hm C m).length ≤ m*t := by sorry

theorem psBare_cost (hm : 0<m) (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) :
    (psBare hm hf hg).length ≤
      m*(50*(pmWidth r w+psSiteWidth r w+(12*L+2)+(psCurrentMap w L a₀ b₀).count+
      (psAdvanceMap hr w).count+2)+(positiveCoin (12*L+2) p).length) +
      8*psBareWidth m r w e := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit near-linear input bounds for both refinement geometries -/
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

theorem psInput_linear (hn : 2≤n) (d h L : ℕ) (c : Bool) :
    (psInput n d h L c hn).count ≤ 153*n*(bits (d+1)+bits (n+1)+h+1)*
      (bits (n+1)^2+(L+3)^2) := by sorry

theorem psInput_sites (hn : 2≤n) (J : Tableau n d) (K : Keys n h) (L : ℕ) :
    ComputesBits (psInput n d h L false hn) (join (decodeData J) (psKeys K))
      (positiveInputBits (CBuildLists.encoded (RefineLists.lists (RefineCode.sites J) K) L)) := by sorry

theorem psInput_consecutive (hn : 2≤n) (J : Tableau n d) (K : Keys n h) (L : ℕ) :
    ComputesBits (psInput n d h L true hn) (join (decodeData J) (psKeys K))
      (positiveInputBits (CBuildLists.encoded (RefineLists.lists (RefineCode.consecutive J) K) L)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Engine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Probability inputs at dimension and precision determined by the outer algorithm -/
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

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

variable {b' m' : ℕ → ℕ} {i' j' : ∀ q, Fin (r' q)}

open COneLaw (Lists P)
open CTwoSystem (precision)

theorem psVector_norm (h : n+m≤N) (x : Bits n) (v : Bits m → ℂ) :
    ‖psVector N x v‖^2 = ∑ z, ‖v z‖^2 := by sorry

theorem psVector_distance (h : n+m≤N) (x : Bits n) (v u : Bits m → ℂ) :
    ‖psVector N x v-psVector N x u‖^2 = ∑ z, ‖v z-u z‖^2 := by sorry

def psIdeal (s : Lists m n) (z : Bits m) := (Real.sqrt (P s z) : ℂ)

theorem psIdeal_norm (h : t+m≤N) (x : Bits t) (s : Lists m n) :
    ‖psVector N x (psIdeal s)‖=1 := by sorry

abbrev psJudge (L : ℕ) := psCurrentMap (precision L) L (positiveA L) (positiveB L)
abbrev psStore (L : ℕ) := psAdvanceMap (positiveLanes_pos L) (precision L)

def psBuffer (L : ℕ) := psNeeded (psJudge L) (6*L)+(psStore L).count+3

theorem psJudge_fit (L : ℕ) : psNeeded (psJudge L) (6*L) ≤
    psStepSize (positiveLanes L) (precision L) (psBuffer L) := by sorry

theorem psStore_fit (L : ℕ) : (psStore L).count+3 ≤ psBuffer L := by sorry

def psEngineWidth (m L : ℕ) := psBareWidth m (positiveLanes L) (precision L) (psBuffer L)

def psEngine (hm : 0<m) (L : ℕ) : Circuit (psEngineWidth m L) :=
  psBare hm (psJudge_fit L) (psStore_fit L)

theorem psEngine_fit (m L : ℕ) : m*positiveLoadedWidth L+m ≤ psEngineWidth m L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Engine Cost Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A common polynomial allowance for the forward buffer, amplitude calculation and coin -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open CTwoSystem (precision)
open ElementarySize (IsPolynomial const index)
variable {m : ℕ}

def psEngineRate (L : ℕ) :=
  2*(pmWidth (positiveLanes L) (precision L) + positiveLoadedWidth L) + (12*L+2) +
  170000000*(positiveLanes L+precision L+L+1)^8 +
  170000024*(positiveLanes L+precision L+1)^8 +
  (4000+33000*exprCap pcExpr)*(12*L+2+6*L+1)^2 + 11

def psEngineFee (L : ℕ) := 68*psEngineRate L

theorem psEngineRate_poly : IsPolynomial psEngineRate := by sorry

theorem psEngine_cost : IsPolynomial psEngineFee := by sorry

theorem psEngineRate_covers (L : ℕ) :
    psBuffer L ≤ psEngineRate L ∧
    50*(pmWidth (positiveLanes L) (precision L)+positiveLoadedWidth L+(12*L+2)+
      (psJudge L).count+(psStore L).count+2)+(positiveCoin (12*L+2) (6*L)).length ≤
        50*psEngineRate L := by sorry

theorem psEngineRate_room (L : ℕ) :
    2*(pmWidth (positiveLanes L) (precision L)+positiveLoadedWidth L)+6 ≤ psEngineRate L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Engine Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform linear-time sweep with total statistical and physical error -/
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

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

variable {b' m' : ℕ → ℕ} {i' j' : ∀ q, Fin (r' q)}

open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)

theorem psBuffer_fast (hl : Fast L') : Fast (fun q => psBuffer (L' q)) := by sorry

theorem psEngineWidth_fast (hm : Fast m') (hl : Fast L') :
    Fast (fun q => psEngineWidth (m' q) (L' q)) := by sorry

theorem psEngine_print (hm : Fast m') (hl : Fast L') (hm₀ : ∀ q, 0<m' q) :
    Uniform parameters (fun q => psEngineWidth (m' q) (L' q))
      (fun q => psEngine (hm₀ q) (L' q)) := by sorry

abbrev psLoaded (s : Lists m n) (L : ℕ) := psSites (positiveLoadedTable L s)
abbrev psBranches (s : Lists m n) (L : ℕ) :=
  COneTree.branch (psAmplitude (positiveLoadedTable L s) L (positiveA L) (positiveB L)) m

theorem psModel_error (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ‖psVector (psEngineWidth m L) (psLoaded s L) (psBranches s L) -
      psVector (psEngineWidth m L) (psLoaded s L) (psIdeal s)‖ ≤ 5*(n:ℝ)*scale L := by sorry

theorem psEngine_error (hm : 0<m) (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ‖run (psEngine hm L) (basisPad _ (psLoaded s L)) -
      psVector (psEngineWidth m L) (psLoaded s L) (psIdeal s)‖ ≤ 6*(n:ℝ)*scale L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Engine Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Total wire and gate bound linear in the number of sites -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open CTwoSystem (precision)
open ElementarySize (IsPolynomial const index)
variable {m : ℕ}

theorem psEngineWidth_bound (hm : 0<m) (L : ℕ) :
    psEngineWidth m L ≤ m*(2*psEngineRate L) := by sorry

theorem psEngine_bound (hm : 0<m) (L : ℕ) :
    psEngineWidth m L + (psEngine hm L).length ≤ m * psEngineFee L := by sorry

theorem psEngineFee_poly : IsPolynomial psEngineFee := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Query
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Compute and erase a dyadic oracle under coherent sector control -/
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

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

variable {b' m' : ℕ → ℕ} {i' j' : ∀ q, Fin (r' q)}

open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)

variable {D : BinaryMap t n} {x : Bits t} {y : Bits n} {u : Bits m}

def psCollect (ht : 0<t) (hm : 0<m) (D : BinaryMap t n) :=
  (BinaryMap.fst ht m).pair ((D.comp (BinaryMap.fst ht m)).pair (BinaryMap.snd t hm))

def psExtract (ht : 0<t) (hm : 0<m) (n : ℕ) :=
  (BinaryMap.fst ht (n+m)).pair
    ((BinaryMap.snd n hm).comp (BinaryMap.snd t (Nat.add_pos_right n hm)))

theorem psCollect_run (ht : 0<t) (hm : 0<m) (h : ComputesBits D x y) (u : Bits m) :
    ComputesBits (psCollect ht hm D) (join x u) (join x (join y u)) := by sorry

theorem psExtract_run (ht : 0<t) (hm : 0<m) (x : Bits t) (y : Bits n) (u : Bits m) :
    ComputesBits (psExtract ht hm n) (join x (join y u)) (join x u) := by sorry

def psQuerySpace (D : BinaryMap t n) (m k : ℕ) := t+t+n+m+m+D.count+3+k

theorem psQuery_head (ht : 0<t) (h : psQuerySpace D m k ≤ N) :
    bridgeRoom (psPre ht D) (BinaryMap.fst ht n) ≤ N := by sorry

theorem psQuery_end (ht : 0<t) (hm : 0<m) (h : psQuerySpace D m k ≤ N) :
    bridgeRoom (psCollect ht hm D) (psExtract ht hm n) ≤ N := by sorry

theorem psQuery_mid (h : psQuerySpace D m k ≤ N) : t+k≤N := by sorry

def psQuery (ht : 0<t) (hm : 0<m) (h : psQuerySpace D m k ≤ N) (C : Circuit k) :=
  widen (psQuery_head ht h) (codec _ _) ++ widen (psQuery_mid h) (carry t C) ++
  dagger (widen (psQuery_end ht hm h) (codec _ _))

theorem psQuery_cost (ht : 0<t) (hm : 0<m) (h : psQuerySpace D m k ≤ N) (C : Circuit k) :
    0<(psQuery ht hm h C).length ∧
    (psQuery ht hm h C).length ≤ 24*psQuerySpace D m k + C.length := by sorry

end FourierSchur.SmallUniform

end
end
