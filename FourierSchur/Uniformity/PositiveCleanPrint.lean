import FourierSchur.Uniformity.PositiveMatchSortCost
import FourierSchur.Uniformity.PositiveDrive
import FourierSchur.Uniformity.PositiveFixed
import FourierSchur.MatrixMultiplication.Bill
import FourierSchur.CircuitAssembly.CountControl
import FourierSchur.CircuitPrimitives.CountPhase

-- Small Uniform Chronology Positive Clean Print
section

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
    Fast (fun q => psStride (a' q) (b' q) (e' q)) :=
  nplus (nplus (nplus ha hb) (fast_const 1)) he

theorem psPlacement_print (hm : Fast m') (ha : Fast a') (hb : Fast b') (he : Fast e')
    (hu : ∀ q, 0<m' q)
    {D : ∀ q, Circuit (psStride (a' q) (b' q) (e' q)+a' q)}
    (hd : Uniform parameters _ D) (hp : ∀ q, 0<(D q).length) :
    Uniform parameters (fun q => psRack (m' q) (a' q) (b' q) (e' q))
      (fun q => psRoll (hu q) (fun i =>
        place (psSlice (psPair_fit i (a' q) (b' q) (e' q))) (D q)) (m' q)) := by
  have hw := psRack_fast hm ha hb he
  refine rfRows_print hm hw hu (fun q i =>
    place (psSlice (psPair_fit i (a' q) (b' q) (e' q))) (D q)) ?_ ?_
  · intro q l
    rw [place_length]
    exact hp q
  intro g hg u hs
  exact psSlice_print (uniform_reindex hd hg)
    (nprod hs ((psStride_fast ha hb he).comp hg)) (hw.comp hg)
    (fun q => psPair_fit (u q) _ _ _)

theorem psClean_print (hm : Fast m') (hr : Fast r') (hw : Fast w') (hl : Fast L')
    (hp : Fast p') (he : Fast e') (hi : Fast (fun q => (i' q).val))
    (hj : Fast (fun q => (j' q).val)) (hm₀ : ∀ q, 0<m' q) (hr₀ : ∀ q, 0<r' q)
    (hf : ∀ q, psNeeded (psCurrentMap (w' q) (L' q) (i' q) (j' q)) (p' q)≤
      psStepSize (r' q) (w' q) (e' q))
    (hg : ∀ q, (psAdvanceMap (hr₀ q) (w' q)).count+3≤e' q) :
    Uniform parameters (fun q => psVolume (m' q) (r' q) (w' q) (e' q))
      (fun q => psClean (hm₀ q) (hf q) (hg q)) := by
  have ha := pmWidth_fast hr hw
  have hb := psSiteWidth_fast hr hw
  have hu := nplus ha hb
  have hh := nplus (psStride_fast ha hb he) ha
  have hm' := psLoad_print (nplus hu (fast_const 1)) ha he (psAdvanceMap_print hr hw hr₀) hg
  have hf' := psSpin_print hu (nplus (nprod (fast_const 12) hl) (fast_const 2)) hp hh
    (fun q => (pmWidth_pos (hr₀ q) (w' q)).trans_le (Nat.le_add_right ..))
    (psCurrentMap_print hr hw hl hi hj) hf

  exact TMAdjoint.uniform_append
    (psPlacement_print hm ha hb he hm₀ (TMAdjoint.uniform_append hf' hm')
      (fun q => (psDrive_cost (hf q) (hg q)).1))
    (TMAdjoint.uniform_dagger
      (psPlacement_print hm ha hb he hm₀ hm' (fun q => (psLoad_cost (hg q)).1)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order One
section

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
      (positiveRawBits (CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L i)) :=
  (((tick_run c J K Z L i false).pair (tick_run c J K Z L i true)).comp
    (fetch_run hn c J K Z i)).pair
    ((flag_run hn c J K Z L i false).pair (flag_run hn c J K Z L i true))

theorem one_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a) (hb : Fast b)
    (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => one (hn q) (g q) (e q) (a q) (b q)) := by
  have hw := psOrderWidth_fast hf hg he
  have ht := nprod hf hw
  exact (((tick_print hf hg he ha false).pair (tick_print hf hg he ha true) hw (PS.tick_fast ha)).comp
    (fetch_print hf hg he hb hn) ht hw).pair
    ((flag_print hf hg he hb hn false).pair (flag_print hf hg he hb hn true) ht (fast_const 1))
      ht (positiveTimeWidth_fast ha)

theorem one_bound (hn : 0<n) (d h L i : ℕ) :
    (one hn d h L i).count ≤ 24+96*(L+3)^2+28*(h+bits d) := by
  have ha := tick_bound n d h L false
  have hb := tick_bound n d h L true
  change 0+((tick n d h L false).count+(tick n d h L true).count)+
    (0+(2+exactCost (h+bits d))+(0+(2+exactCost (h+bits d)))) ≤ _
  unfold exactCost
  omega

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Rate
section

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

theorem rfLogFactor_pos (hβ : 0<β) : 0<rfLogFactor β := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold rfLogFactor
  positivity

theorem rfBound_pos (hβ : 0<β) : 0<rfBound β := by
  have := rfLogFactor_pos hβ
  unfold rfBound
  positivity

theorem rfLogEstimate (hβ : 0<β) (hn : 2≤n) (hd : 2≤d)
    (hd' : (d:ℝ)≤(n:ℝ)^β) (he : 0<ε) (hu : ε≤1/10) :
    (rfLog n d ⌈1/ε⌉₊:ℝ) ≤ rfLogFactor β*Real.log (n/ε) := by
  have hq := (bchRequest_control he hu).1
  have hL := (Krovi.logarithm hn he hu).1
  have hd₁ := Krovi.alphabet hβ hn hd he hu hd'
  have hd₂ : (bits d:ℝ)≤(GateBounds.bits d:ℝ)+1 := by
    exact_mod_cast (show bits d ≤ GateBounds.bits d + 1 from SmallRows.digits_le d)
  have hd₃ : (bits d:ℝ) ≤ (2*β+2)*Real.log (n/ε) := by linarith
  have hp := precisionSize_log hn hq
  have h₀ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h₁ : (10:ℝ) ≤ ⌈1/ε⌉₊ := by exact_mod_cast hq

  have hl := (Real.log_le_log (by positivity)
    (show 2*(n:ℝ)*(⌈1/ε⌉₊:ℝ) ≤ 2*(n:ℝ)*(2*(⌈1/ε⌉₊:ℝ)) by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith)).trans (bchRequest_log hn he hu).2
  have hp' := hp.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [show rfLog n d ⌈1/ε⌉₊ = bits d+precisionSize n ⌈1/ε⌉₊ by
    unfold rfLog precisionSize;omega,Nat.cast_add]
  exact (add_le_add hd₃ hp').trans_eq (by unfold rfLogFactor;ring)

theorem rfOverhead_rate (hβ : 0<β) (hn : 2≤n) (hd : 2≤d)
    (hd' : (d:ℝ)≤(n:ℝ)^β) (he : 0<ε) (hu : ε≤1/10) :
    (rfOverhead n d ⌈1/ε⌉₊:ℝ) ≤ rfBound β*(n:ℝ)^3*Real.log (n/ε)^5 := by
  have h : (rfOverhead n d ⌈1/ε⌉₊:ℝ) ≤
      (rfGateConstant:ℝ)*((n:ℝ)^3*(rfLog n d ⌈1/ε⌉₊:ℝ)^5) := by
    exact_mod_cast rfOverhead_bound hn hd ⌈1/ε⌉₊
  have he' := pow_le_pow_left₀ (by positivity) (rfLogEstimate hβ hn hd hd' he hu) 5
  have hc : (rfGateConstant:ℝ)≤rfGateConstant+1 := by linarith
  exact h.trans ((mul_le_mul hc (mul_le_mul_of_nonneg_left he' (by positivity)) (by positivity)
    (by positivity)).trans_eq (by unfold rfBound;ring))
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Load
section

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
      (psSites (positiveBandData (positiveContexts x))) :=
  (psBackwardMap_run hm (positiveLanes_pos L) _).comp
    ((positiveDeck_run hm _).comp (positiveScan_run hm x))

theorem positiveLoad_run (hm : 0<m) (L : ℕ) (s : Lists m n) :
    ComputesBits (positiveLoad hm L) (positiveInputBits (encoded s L))
      (psSites (positiveLoadedTable L s)) :=
  positiveLoad_raw hm (encoded s L)

theorem positiveLoad_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveLoad (hm q) (l q)) := by
  have hi := positiveInputWidth_fast hf hl.binary
  have hj := positiveContextsWidth_fast hf hl.binary
  have ht := nprod hf (positiveOracleWidth_fast hl.binary)
  have hr := positiveLanes_fast hl.binary
  have hw := poPrecision_fast hl.binary
  exact (psBackwardMap_print hf hr hw hm (fun _ => positiveLanes_pos _)).comp
    ((positiveDeck_print hf hl hm).comp (positiveScan_print hf hl hm) hi hj) hi ht

theorem positiveLoadedWidth_fast (hl : Fast l) :
    Fast (fun q => positiveLoadedWidth (l q)) :=
  psSiteWidth_fast (positiveLanes_fast hl) (poPrecision_fast hl)

open ElementarySize (IsPolynomial const index)

theorem positiveLanes_poly : IsPolynomial positiveLanes :=
  (const 3).add (((const 2).mul (((index.add (const 1)).mul (const 3)).add (const 1))).mul
    (((const 100).mul index).add (const 1)))

theorem poPrecision_poly : IsPolynomial precision := (const 200000).mul (index.pow 2)

theorem positiveMatrixWidth_poly :
    IsPolynomial (fun L => pmWidth (positiveLanes L) (precision L)) :=
  positiveLanes_poly.mul (positiveLanes_poly.mul (((const 2).mul poPrecision_poly).add (const 4)))

theorem positiveOracleWidth_poly : IsPolynomial positiveOracleWidth := by
  have h := positiveMatrixWidth_poly
  exact h.add (h.add (h.add (h.add h)))

theorem positiveLoadedWidth_poly : IsPolynomial positiveLoadedWidth :=
  positiveMatrixWidth_poly.add positiveOracleWidth_poly

def positiveLoadFee (L : ℕ) :=
  positiveScanCost.eval L + positiveOracleFee L + 170000000*(positiveLanes L+precision L+1)^8

theorem positiveLoad_cost : IsPolynomial positiveLoadFee :=
  (ElementarySize.IsPolynomial.add (f:=fun L => positiveScanCost.eval L)
    ⟨positiveScanCost,fun _ => rfl⟩ positiveOracle_cost).add
    ((const 170000000).mul (((positiveLanes_poly.add poPrecision_poly).add (const 1)).pow 8))

theorem positiveLoad_bound (hm : 0<m) (L : ℕ) :
    (positiveLoad hm L).count ≤ m*positiveLoadFee L := by
  change (positiveScan m L hm).count + (positiveDeck hm L).count +
    (psBackwardMap hm (positiveLanes_pos L) (precision L)).count ≤ _
  rw [positiveDeck_count,Nat.mul_comm (positiveOracleFee L)]
  refine (Nat.add_le_add (Nat.add_le_add (positiveScan_bound hm L) (Nat.le_refl _))
    (psBackwardMap_bound hm (positiveLanes_pos L) (precision L))).trans ?_
  unfold positiveLoadFee
  rw [Nat.mul_add m _ (_*_ ),Nat.mul_add m _ (positiveOracleFee L),
    Nat.mul_comm 170000000 m,Nat.mul_assoc m 170000000]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Bare
section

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

theorem psSite_pos (hr : 0<r) (w : ℕ) : 0<psSiteWidth r w :=
  (pmWidth_pos hr w).trans_le (Nat.le_add_right ..)

theorem psBare_first (hm : 0<m) (hr : 0<r) (w e : ℕ) :
    bridgeRoom (psRouteIn (pmWidth r w) e hm (psSite_pos hr w))
      (psRouteOut (pmWidth r w) e hm (psSite_pos hr w)) ≤ psBareWidth m r w e := by
  rw [bridgeRoom,psRouteIn_count,psRouteOut_count,psBareWidth]
  unfold psVolume
  omega

theorem psBare_last (hm : 0<m) (hr : 0<r) (w e : ℕ) :
    bridgeRoom (psRouteFlagsIn (pmWidth r w) e hm (psSite_pos hr w))
      (psRouteFlagsOut (pmWidth r w) e hm (psSite_pos hr w)) ≤ psBareWidth m r w e := by
  rw [bridgeRoom,psRouteFlagsIn_count,psRouteFlagsOut_count,psBareWidth]

theorem psBare_mid (m r w e : ℕ) : psVolume m r w e ≤ psBareWidth m r w e :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem psBare_data (m r w e : ℕ) : m*psSiteWidth r w+m ≤ psBareWidth m r w e :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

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
    R.step (basisPad _ (psSites T)) (psVector _ (psSites T) (COneTree.branch (psAmplitude T L a₀ b₀) m)) := by
  obtain ⟨R,hR,h⟩ := psClean_ok hm hf hg
  let u := widen (psBare_first hm hr w e) (codec _ _)
  let v := widen (psBare_last hm hr w e) (codec _ _)
  have hw := psBare_mid m r w e
  refine ⟨_,(hR.lift hw).convert u v,?_⟩
  intro T
  let x := psRackBits (pmWidth r w) e (psSite T)

  have hx : run u (basisPad _ (psSites T)) = basisPad _ (x (zeros m)) :=
    psCodec_run (psBare_first hm hr w e)
      (psRouteIn_run _ _ _ _ _) (psRouteOut_run _ _ _ _ _)
  have hy (z : Bits m) : run v (basisPad _ (join (psSites T) z)) = basisPad _ (x z) :=
    psCodec_run (psBare_last hm hr w e)
      (psRouteFlagsIn_run _ _ _ _ _ _) (psRouteFlagsOut_run _ _ _ _ _ _)
  change (R.lift hw).step (run u _) (run v _)
  simp only [psVector,map_sum,map_smul,hx,hy,basisPad_eq hw]
  have he := BlockFlow.lift_step hw (h T)
  simp only [psRackOutput,map_sum,map_smul] at he
  exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Decode
section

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
      (positiveInputBits (CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L)) :=
  positiveTab_run _ (one_run hn c J K Z L) _

theorem psDecode_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a)
    (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => psDecode (f q) (g q) (e q) (a q) (hn q)) := by
  exact positiveTab_print (D':=fun q => one (hn q) (g q) (e q) (a q))
    (nprod hf (psOrderWidth_fast hf hg he)) (PS.raw_fast ha) hf hn
    (fun {x y} hx hy => one_print (hf.comp hx) (hg.comp hx) (he.comp hx) (ha.comp hx)
      hy (fun q => hn (x q))) (fun _ _ => le_rfl)

theorem psDecode_bound (hn : 0<n) (d h L : ℕ) :
    (psDecode n d h L hn).count ≤ n*(24+96*(L+3)^2+28*(h+bits d)) :=
  (Nat.mul_le_mul_right n (one_bound hn d h L 0)).trans_eq (Nat.mul_comm _ _)

def psInput (n d h L : ℕ) (c : Bool) (hn : 2≤n) :
    BinaryMap (psSpan n d h) (n*positiveRawWidth L) :=
  (psDecode n d h L (by omega)).comp (psZeroOrder n d h c hn)

theorem psInput_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (L : ℕ) :
    ComputesBits (psInput n d h L c hn) (psSource J K)
      (positiveInputBits (CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L)) :=
  (psDecode_run (by omega) c J K _ L).comp (psZeroOrder_run hn c J K)

theorem psInput_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psInput (f q) (g q) (e q) (a q) c (hn q)) :=
  (psDecode_print hf hg he ha (fun q => by have := hn q; omega)).comp
    (psZeroOrder_print hf hg he c hn) (psSpan_fast hf hg he) (nprod hf (psOrderWidth_fast hf hg he))

theorem psInput_bound (hn : 2≤n) (d h L : ℕ) (c : Bool) :
    (psInput n d h L c hn).count ≤ 51*joinMass n (psKeyWidth n d h) (psPayloadWidth n)+
      n*(24+96*(L+3)^2+28*(h+bits d)) :=
  Nat.add_le_add (psZeroOrder_bound hn d h c) (psDecode_bound (by omega) d h L)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Program
section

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
      (fun i => rfKrovi (hn' i) (d' i) (t' i)) := by
  have hi := comparisonKey_fast.comp (fast_two (f:=Nat.pair) TMPair.pair hn ht)
  have hf := packetQFT_print hn hn hi hn' (fun _ => le_rfl)
  exact rfFull_print hn hd (nprod (fast_const 6) ht) (frameExtra_fast hn hi) hn' hd'
    (U:=fun i => fullPacket (hn' i) (rfKeyQFT (n' i) (t' i))) hf

def rfProgramWidth (x : Instance) := rfKroviWidth (max 2 x.1) (max 2 x.2.1) x.2.2
def rfProgram (x : Instance) : Circuit (rfProgramWidth x) :=
  rfKrovi (le_max_left 2 x.1) (max 2 x.2.1) x.2.2

theorem rfProgram_binary :
    Uniform parameters (fun z => rfProgramWidth (callParse z)) (fun z => rfProgram (callParse z)) := by
  have hn : Fast (fun z => (callParse z).1) := TMPair.unpair.fst
  have hd : Fast (fun z => (callParse z).2.1) := TMPair.unpair.fst.comp TMPair.unpair.snd
  have hq : Fast (fun z => (callParse z).2.2) := TMPair.unpair.snd.comp TMPair.unpair.snd
  have hx := max_fast (fast_const 2) hn
  have hy := max_fast (fast_const 2) hd
  exact rfKrovi_print hx hy hq (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)

theorem rfProgram_uniform : Uniform params rfProgramWidth rfProgram := by
  have h := uniform_pullback rfProgram_binary callKey params id
    EffectiveLibraryScan.poly_id (fun _ _ => rfl)
  have he : (fun x => callParse (callKey x)) = id := funext parse_call
  exact (congrArg (fun f : Instance → Instance =>
    Uniform params (fun x => rfProgramWidth (f x)) (fun x => rfProgram (f x))) he).mp h

theorem rfProgram_inverse : Uniform params rfProgramWidth (fun x => dagger (rfProgram x)) :=
  TMAdjoint.uniform_dagger rfProgram_uniform

theorem rfProgram_eq (hn : 2≤n) (hd : 2≤d) (t : ℕ) :
    HEq (rfProgram (n,d,t)) (rfKrovi hn d t) := by
  have h : ∀ m b (hm : 2≤m), m=n → b=d → HEq (rfKrovi hm b t) (rfKrovi hn d t) := by
    rintro m b hm rfl rfl
    rfl
  unfold rfProgram
  exact h (max 2 n) (max 2 d) (le_max_left _ _) (max_eq_right hn) (max_eq_right hd)

theorem rfKrovi_length (hn : 2≤n) (d t : ℕ) :
    (rfKrovi hn d t).length = (fullPacket hn (rfKeyQFT n t)).length + rfOverhead n d t := by
  unfold rfKrovi rfOverhead
  rw [rfFull_length]
  omega
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Bare Print
section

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
    Fast (fun q => psBareWidth (m' q) (r' q) (w' q) (e' q)) :=
  nplus (nplus (nplus (nprod hm (psSiteWidth_fast hr hw)) hm)
    (psRack_fast hm (pmWidth_fast hr hw) (psSiteWidth_fast hr hw) he)) (fast_const 4)

theorem psBare_print (hm : Fast m') (hr : Fast r') (hw : Fast w') (hl : Fast L')
    (hp : Fast p') (he : Fast e') (hi : Fast (fun q => (i' q).val))
    (hj : Fast (fun q => (j' q).val)) (hm₀ : ∀ q, 0<m' q) (hr₀ : ∀ q, 0<r' q)
    (hf : ∀ q, psNeeded (psCurrentMap (w' q) (L' q) (i' q) (j' q)) (p' q)≤
      psStepSize (r' q) (w' q) (e' q))
    (hg : ∀ q, (psAdvanceMap (hr₀ q) (w' q)).count+3≤e' q) :
    Uniform parameters (fun q => psBareWidth (m' q) (r' q) (w' q) (e' q))
      (fun q => psBare (hm₀ q) (hf q) (hg q)) := by
  have ha := pmWidth_fast hr hw
  have hb := psSiteWidth_fast hr hw
  have ht := psBareWidth_fast hm hr hw he
  have hu := psRack_fast hm ha hb he
  have hb₀ := fun q => psSite_pos (hr₀ q) (w' q)
  have hf' := codec_print (nprod hm hb) hu
    (psRouteIn_print ha he hm hb hm₀ hb₀) (psRouteOut_print ha he hm hb hm₀ hb₀)

  have hg' := codec_print (nplus (nprod hm hb) hm) hu
    (psRouteFlagsIn_print ha he hm hb hm₀ hb₀) (psRouteFlagsOut_print ha he hm hb hm₀ hb₀)
  have hk := psClean_print hm hr hw hl hp he hi hj hm₀ hr₀ hf hg
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (widen_uniform hf' ht (fun q => psBare_first (hm₀ q) (hr₀ q) _ _))
      (widen_uniform hk ht (fun _ => psBare_mid _ _ _ _)))
    (TMAdjoint.uniform_dagger (widen_uniform hg' ht (fun q => psBare_last (hm₀ q) (hr₀ q) _ _)))

theorem psRoll_cost (hm : 0<m) (h : ∀ j : Fin m, (C j).length ≤ t) :
    (psRoll hm C m).length ≤ m*t :=
  rowRange_fee (U:=fun j => C (letterSite hm j)) (fun _ => h _) m le_rfl

theorem psBare_cost (hm : 0<m) (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) :
    (psBare hm hf hg).length ≤
      m*(50*(pmWidth r w+psSiteWidth r w+(12*L+2)+(psCurrentMap w L a₀ b₀).count+
      (psAdvanceMap hr w).count+2)+(positiveCoin (12*L+2) p).length) +
      8*psBareWidth m r w e := by
  have h₁ := codec_fee (psRouteIn (pmWidth r w) e hm (psSite_pos hr w))
    (psRouteOut (pmWidth r w) e hm (psSite_pos hr w))
  have h₂ := codec_fee (psRouteFlagsIn (pmWidth r w) e hm (psSite_pos hr w))
    (psRouteFlagsOut (pmWidth r w) e hm (psSite_pos hr w))

  rw [psRouteIn_count,psRouteOut_count] at h₁
  rw [psRouteFlagsIn_count,psRouteFlagsOut_count] at h₂
  have ha := psRoll_cost (C:=psDriveAt hf hg) hm
    (fun _ => (place_length _ _).le.trans (psDrive_cost hf hg).2)
  have hb := psRoll_cost (C:=psLoadAt hg) hm
    (fun _ => (place_length _ _).le.trans (psLoad_cost hg).2)
  unfold psBare psClean
  simp only [List.length_append,dagger_cost,widen_length]
  rw [add_right_comm,← add_assoc,add_assoc]
  unfold psBareWidth psVolume
  nlinarith only [ha,hb,h₁,h₂,Nat.zero_le (m*pmWidth r w),
    Nat.zero_le (m*psSiteWidth r w),Nat.zero_le (m*L),Nat.zero_le m,
    Nat.zero_le (m*(psCurrentMap w L a₀ b₀).count),
    Nat.zero_le (m*(psAdvanceMap hr w).count),Nat.zero_le (psRack m (pmWidth r w) (psSiteWidth r w) e)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order
section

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
      (bits (n+1)^2+(L+3)^2) := by
  have hu : bits n ≤ bits (n+1) := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hv : bits d ≤ bits (d+1) := Nat.clog_mono_right 2 (Nat.le_succ d)
  let t := bits (d+1)+bits (n+1)+h+1
  have hk : psKeyWidth n d h+psPayloadWidth n+bits (n+1)+1 ≤ 3*t := by
    unfold psKeyWidth psBlockWidth psPayloadWidth t
    omega
  have hp : 1 ≤ (L+3)^2 := Nat.one_le_pow _ _ (by omega)
  have ht : 1 ≤ t := Nat.le_add_left _ _
  have hx := Nat.mul_le_mul_right ((L+3)^2) ht
  have hy := Nat.mul_le_mul_left t hp
  have hh : 24+96*(L+3)^2+28*(h+bits d) ≤ 153*t*(L+3)^2 := by
    rw [Nat.mul_assoc]
    have : h+bits d+1 ≤ t := by unfold t; omega
    omega
  refine (psInput_bound hn d h L c).trans ?_
  unfold joinMass
  refine (Nat.add_le_add (Nat.mul_le_mul_left 51 (Nat.mul_le_mul_right (bits (n+1)^2)
    (Nat.mul_le_mul_left n hk))) (Nat.mul_le_mul_left n hh)).trans_eq ?_
  unfold t
  ring

theorem psInput_sites (hn : 2≤n) (J : Tableau n d) (K : Keys n h) (L : ℕ) :
    ComputesBits (psInput n d h L false hn) (join (decodeData J) (psKeys K))
      (positiveInputBits (CBuildLists.encoded (RefineLists.lists (RefineCode.sites J) K) L)) :=
  psInput_run hn false J K L

theorem psInput_consecutive (hn : 2≤n) (J : Tableau n d) (K : Keys n h) (L : ℕ) :
    ComputesBits (psInput n d h L true hn) (join (decodeData J) (psKeys K))
      (positiveInputBits (CBuildLists.encoded (RefineLists.lists (RefineCode.consecutive J) K) L)) :=
  psInput_run hn true J K L

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Engine
section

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
    ‖psVector N x v‖^2 = ∑ z, ‖v z‖^2 := by
  let e : Bits m ↪ Bits N :=
    ⟨fun z => Reach.zeroFill N (join x z),
      (fill_inj h).comp (show Function.Injective (join x : Bits m → _) from
        fun _ _ he => (COneCoherent.join_inj he).2)⟩
  have he := SchurCode.load_norm_sq e v
  rw [SignPost.load_eq] at he
  exact he

theorem psVector_distance (h : n+m≤N) (x : Bits n) (v u : Bits m → ℂ) :
    ‖psVector N x v-psVector N x u‖^2 = ∑ z, ‖v z-u z‖^2 := by
  rw [← psVector_norm h x (fun z => v z-u z)]
  simp only [psVector,sub_smul,Finset.sum_sub_distrib]

def psIdeal (s : Lists m n) (z : Bits m) := (Real.sqrt (P s z) : ℂ)

theorem psIdeal_norm (h : t+m≤N) (x : Bits t) (s : Lists m n) :
    ‖psVector N x (psIdeal s)‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [psVector_norm h,one_pow]
  simp only [psIdeal,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (COneLaw.P_nonneg _ _),
    COneLaw.P_sum]

abbrev psJudge (L : ℕ) := psCurrentMap (precision L) L (positiveA L) (positiveB L)
abbrev psStore (L : ℕ) := psAdvanceMap (positiveLanes_pos L) (precision L)

def psBuffer (L : ℕ) := psNeeded (psJudge L) (6*L)+(psStore L).count+3

theorem psJudge_fit (L : ℕ) : psNeeded (psJudge L) (6*L) ≤
    psStepSize (positiveLanes L) (precision L) (psBuffer L) :=
  (show psNeeded (psJudge L) (6*L)≤psBuffer L by unfold psBuffer;omega).trans
    ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

theorem psStore_fit (L : ℕ) : (psStore L).count+3 ≤ psBuffer L := by
  unfold psBuffer
  omega

def psEngineWidth (m L : ℕ) := psBareWidth m (positiveLanes L) (precision L) (psBuffer L)

def psEngine (hm : 0<m) (L : ℕ) : Circuit (psEngineWidth m L) :=
  psBare hm (psJudge_fit L) (psStore_fit L)

theorem psEngine_fit (m L : ℕ) : m*positiveLoadedWidth L+m ≤ psEngineWidth m L :=
  psBare_data m _ _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Engine Cost Rate
section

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

theorem psEngineRate_poly : IsPolynomial psEngineRate := by
  have hh := positiveLanes_poly.add poPrecision_poly
  have hq := ((const 12).mul index).add (const 2)
  have hx := (const 2).mul (positiveMatrixWidth_poly.add positiveLoadedWidth_poly)
  have hj := (const 170000000).mul (((hh.add index).add (const 1)).pow 8)
  have hs := (const 170000024).mul ((hh.add (const 1)).pow 8)
  have hc := (const (4000+33000*exprCap pcExpr)).mul
    (((hq.add ((const 6).mul index)).add (const 1)).pow 2)
  exact ((((hx.add hq).add hj).add hs).add hc).add (const 11)

theorem psEngine_cost : IsPolynomial psEngineFee := (const 68).mul psEngineRate_poly

theorem psEngineRate_covers (L : ℕ) :
    psBuffer L ≤ psEngineRate L ∧
    50*(pmWidth (positiveLanes L) (precision L)+positiveLoadedWidth L+(12*L+2)+
      (psJudge L).count+(psStore L).count+2)+(positiveCoin (12*L+2) (6*L)).length ≤
        50*psEngineRate L := by
  have hj := psCurrentMap_bound (precision L) L (positiveA L) (positiveB L)
  have hs := psAdvanceMap_bound (positiveLanes_pos L) (precision L)
  have hc := positiveCoin_bound (12*L+2) (6*L)
  unfold psBuffer psNeeded psEngineRate psJudge psStore positiveLoadedWidth
  omega

theorem psEngineRate_room (L : ℕ) :
    2*(pmWidth (positiveLanes L) (precision L)+positiveLoadedWidth L)+6 ≤ psEngineRate L := by
  unfold psEngineRate
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Engine Run
section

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

theorem psBuffer_fast (hl : Fast L') : Fast (fun q => psBuffer (L' q)) := by
  have hr := positiveLanes_fast hl
  have hw := poPrecision_fast hl
  have hj := psCurrentMap_print hr hw hl (a:=fun q => positiveA (L' q)) (b:=fun q => positiveB (L' q))
    (fast_const 1) (fast_const 0)
  have hs := psAdvanceMap_print hr hw (fun _ => positiveLanes_pos _)
  have hp := psNeeded_fast (nplus (pmWidth_fast hr hw) (positiveLoadedWidth_fast hl))
    (nplus (nprod (fast_const 12) hl) (fast_const 2)) (nprod (fast_const 6) hl) hj
  exact nplus (nplus hp hs.count) (fast_const 3)

theorem psEngineWidth_fast (hm : Fast m') (hl : Fast L') :
    Fast (fun q => psEngineWidth (m' q) (L' q)) :=
  psBareWidth_fast hm (positiveLanes_fast hl) (poPrecision_fast hl) (psBuffer_fast hl)

theorem psEngine_print (hm : Fast m') (hl : Fast L') (hm₀ : ∀ q, 0<m' q) :
    Uniform parameters (fun q => psEngineWidth (m' q) (L' q))
      (fun q => psEngine (hm₀ q) (L' q)) :=
  psBare_print hm (positiveLanes_fast hl) (poPrecision_fast hl) hl (nprod (fast_const 6) hl)
    (psBuffer_fast hl) (i':=fun q => positiveA (L' q)) (j':=fun q => positiveB (L' q))
    (fast_const 1) (fast_const 0) hm₀ (fun _ => positiveLanes_pos _)
    (fun q => psJudge_fit (L' q)) (fun q => psStore_fit (L' q))

abbrev psLoaded (s : Lists m n) (L : ℕ) := psSites (positiveLoadedTable L s)
abbrev psBranches (s : Lists m n) (L : ℕ) :=
  COneTree.branch (psAmplitude (positiveLoadedTable L s) L (positiveA L) (positiveB L)) m

theorem psModel_error (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ‖psVector (psEngineWidth m L) (psLoaded s L) (psBranches s L) -
      psVector (psEngineWidth m L) (psLoaded s L) (psIdeal s)‖ ≤ 5*(n:ℝ)*scale L := by
  have ht := scale_pos L
  apply le_of_sq_le_sq _ (by positivity)
  rw [psVector_distance (psEngine_fit m L)]
  have he : psAmplitude (positiveLoadedTable L s) L (positiveA L) (positiveB L) =
      fun y i => COneRotation.ideal (positiveLoadedProbability L s y i) :=
    funext fun y => funext fun i => funext fun f => positiveAmp_eq _ f
  rw [psBranches,he]
  exact positiveLoadedProbability_total s hN

theorem psEngine_error (hm : 0<m) (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ‖run (psEngine hm L) (basisPad _ (psLoaded s L)) -
      psVector (psEngineWidth m L) (psLoaded s L) (psIdeal s)‖ ≤ 6*(n:ℝ)*scale L := by
  obtain ⟨R,hr,hs⟩ := psBare_ok hm (psJudge_fit L) (psStore_fit L)
  have hh := hr _ _ (hs (positiveLoadedTable L s))
  rw [pcInput_norm,mul_one,show ((2:ℝ)^(6*L))⁻¹=scale L by
    rw [scale,Nat.mul_comm,pow_mul,inv_pow]] at hh

  refine (norm_sub_le_norm_sub_add_norm_sub _
    (psVector (psEngineWidth m L) (psLoaded s L) (psBranches s L)) _).trans
      ((add_le_add hh (psModel_error s hN)).trans ?_)
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr s.le) (scale_pos L).le
  linarith

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Engine Cost
section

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
    psEngineWidth m L ≤ m*(2*psEngineRate L) := by
  let a := pmWidth (positiveLanes L) (precision L)
  let b := positiveLoadedWidth L
  have h₁ : 2*(a+b)+6 ≤ psEngineRate L := psEngineRate_room L
  have h₂ := (psEngineRate_covers L).1
  have h₃ : a+4 ≤ m*(a+4) := Nat.le_mul_of_pos_left _ hm
  change m*b + m + (m*(a+b+1+psBuffer L)+a)+4 ≤ _
  calc
    _ = m*(b+1+(a+b+1+psBuffer L))+(a+4) := by ring
    _ ≤ m*(b+1+(a+b+1+psBuffer L))+m*(a+4) := Nat.add_le_add_left h₃ _
    _ = m*(2*(a+b)+6+psBuffer L) := by ring
    _ ≤ m*(2*psEngineRate L) := Nat.mul_le_mul_left _ (by omega)

theorem psEngine_bound (hm : 0<m) (L : ℕ) :
    psEngineWidth m L + (psEngine hm L).length ≤ m * psEngineFee L := by
  have hc := psBare_cost hm (psJudge_fit L) (psStore_fit L)
  have hs := (psEngineRate_covers L).2
  have hw := psEngineWidth_bound hm L
  have hu : (psEngine hm L).length ≤ m*(50*psEngineRate L)+8*psEngineWidth m L :=
    hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left m hs) _)
  exact (Nat.add_le_add hw (hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hw) _))).trans_eq
    (by unfold psEngineFee; ring)

theorem psEngineFee_poly : IsPolynomial psEngineFee := psEngine_cost

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Query
section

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
    ComputesBits (psCollect ht hm D) (join x u) (join x (join y u)) :=
  (ComputesBits.fst ht x u).pair ((h.comp (ComputesBits.fst ht x u)).pair
    (ComputesBits.snd hm x u))

theorem psExtract_run (ht : 0<t) (hm : 0<m) (x : Bits t) (y : Bits n) (u : Bits m) :
    ComputesBits (psExtract ht hm n) (join x (join y u)) (join x u) :=
  (ComputesBits.fst ht x (join y u)).pair
    ((ComputesBits.snd hm y u).comp (ComputesBits.snd (Nat.add_pos_right n hm) x (join y u)))

def psQuerySpace (D : BinaryMap t n) (m k : ℕ) := t+t+n+m+m+D.count+3+k

theorem psQuery_head (ht : 0<t) (h : psQuerySpace D m k ≤ N) :
    bridgeRoom (psPre ht D) (BinaryMap.fst ht n) ≤ N := by
  change t+(t+n)+(0+D.count)+0+3 ≤ N
  unfold psQuerySpace at h
  omega

theorem psQuery_end (ht : 0<t) (hm : 0<m) (h : psQuerySpace D m k ≤ N) :
    bridgeRoom (psCollect ht hm D) (psExtract ht hm n) ≤ N := by
  change t+m+(t+(n+m))+(0+((0+D.count)+0))+(0+(0+0))+3 ≤ N
  unfold psQuerySpace at h
  omega

theorem psQuery_mid (h : psQuerySpace D m k ≤ N) : t+k≤N := by
  unfold psQuerySpace at h
  omega

def psQuery (ht : 0<t) (hm : 0<m) (h : psQuerySpace D m k ≤ N) (C : Circuit k) :=
  widen (psQuery_head ht h) (codec _ _) ++ widen (psQuery_mid h) (carry t C) ++
  dagger (widen (psQuery_end ht hm h) (codec _ _))

theorem psQuery_cost (ht : 0<t) (hm : 0<m) (h : psQuerySpace D m k ≤ N) (C : Circuit k) :
    0<(psQuery ht hm h C).length ∧
    (psQuery ht hm h C).length ≤ 24*psQuerySpace D m k + C.length := by
  have h₁ := codec_fee (psPre ht D) (BinaryMap.fst ht n)
  have h₂ := codec_fee (psCollect ht hm D) (psExtract ht hm n)
  have he : 0<(codec (psPre ht D) (BinaryMap.fst ht n)).length := by
    rw [codec,bridge_length _ ht]
    omega
  have e₁ : (psPre ht D).count=D.count := Nat.zero_add _
  have e₂ : (psCollect ht hm D).count=D.count := by
    change 0+(0+D.count+0)=_
    omega
  have e₃ : (psExtract ht hm n).count=0 := rfl
  have e₄ : (BinaryMap.fst ht n).count=0 := rfl
  rw [e₁,e₄] at h₁
  rw [e₂,e₃] at h₂
  rw [psQuery,List.length_append,List.length_append,dagger_cost,widen_length,widen_length,
    widen_length,carry,place_length]
  unfold psQuerySpace
  omega

end FourierSchur.SmallUniform

end
end
