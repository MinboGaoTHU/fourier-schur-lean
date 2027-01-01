import Reference.Uniformity.PositiveCleanPrint
import Reference.CircuitAssembly.CountSortTM
import Reference.CircuitAssembly.CountControl
import Reference.Uniformity.PositiveMatchSortCost
import Reference.Uniformity.RefinementAmplify
import Reference.Uniformity.PositiveFixed
import Reference.Uniformity.PositiveMatrixSign
import Reference.Uniformity.RefineLookup

-- Small Uniform Chronology Positive Fetch Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform fetch and a common workspace for all refinement depths -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open LabelConversion (Tableau)
open RefineCode (Keys)
open ElementarySize (IsPolynomial const index)
open SmallValid (bits)
open scoped Classical
variable {n d h L : ℕ} {f g e l : ℕ → ℕ}

def psFetch (hn : 2≤n) (d h L : ℕ) (c : Bool) :
    BinaryMap (psSpan n d h) (n*positiveLoadedWidth L) :=
  (positiveLoad (by omega : 0<n) L).comp (psInput n d h L c hn)

theorem psFetch_run (hn : 2≤n) (c : Bool) (J : Tableau n d) (K : Keys n h) (L : ℕ) :
    ComputesBits (psFetch hn d h L c) (psSource J K)
      (psSites (positiveLoadedTable L (RefineLists.lists (psOrderSites c J) K))) := by sorry

theorem psFetch_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hl : Small l)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psFetch (hn q) (g q) (e q) (l q) c) := by sorry

def psLayerScratch (d h L : ℕ) :=
  24+96*(L+3)^2+28*(h+bits d)+positiveLoadFee L+positiveLoadedWidth L

def psLayerRoom (n d L : ℕ) :=
  psAppendRoom n d (4*L)+n*psLayerScratch d (4*L) L+psEngineWidth n L

theorem psLayerRoom_engine (n d L : ℕ) : psEngineWidth n L ≤ psLayerRoom n d L := by sorry

theorem psLayerRoom_append (n d : ℕ) (hh : h≤4*L) : psAppendRoom n d h ≤ psLayerRoom n d L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Query Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary addressing and explicit machine for conditional preparation -/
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

variable {N' k' : ℕ → ℕ} {D' : ∀ q, BinaryMap (t' q) (n' q)}

theorem psCollect_print (ht : Fast t') (hm : Fast m') (hn : Fast n') (hd : BinaryPrinted D')
    (ht₀ : ∀ q, 0<t' q) (hm₀ : ∀ q, 0<m' q) :
    BinaryPrinted (fun q => psCollect (ht₀ q) (hm₀ q) (D' q)) := by sorry

theorem psExtract_print (ht : Fast t') (hm : Fast m') (hn : Fast n')
    (ht₀ : ∀ q, 0<t' q) (hm₀ : ∀ q, 0<m' q) :
    BinaryPrinted (fun q => psExtract (ht₀ q) (hm₀ q) (n' q)) := by sorry

theorem psQuerySpace_fast (ht : Fast t') (hm : Fast m') (hn : Fast n') (hk : Fast k')
    (hd : BinaryPrinted D') : Fast (fun q => psQuerySpace (D' q) (m' q) (k' q)) := by sorry

theorem psQuery_print {C' : ∀ q, Circuit (k' q)}
    (ht : Fast t') (hm : Fast m') (hn : Fast n') (hw : Fast N')
    (hd : BinaryPrinted D') (hc : Uniform parameters k' C')
    (ht₀ : ∀ q, 0<t' q) (hm₀ : ∀ q, 0<m' q)
    (h : ∀ q, psQuerySpace (D' q) (m' q) (k' q) ≤ N' q) :
    Uniform parameters N' (fun q => psQuery (ht₀ q) (hm₀ q) (h q) (C' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fetch Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The common space covers fetch, query, append and intermediate key registers -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open LabelConversion (Tableau)
open RefineCode (Keys)
open ElementarySize (IsPolynomial const index)
open SmallValid (bits)
open scoped Classical
variable {n d h L : ℕ} {f g e l : ℕ → ℕ}

theorem psFetch_space (hn : 2≤n) (d h L : ℕ) (c : Bool) :
    psQuerySpace (psFetch hn d h L c) n (psEngineWidth n L) ≤
      psAppendRoom n d h+n*psLayerScratch d h L+psEngineWidth n L := by sorry

theorem psLayerRoom_query (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool) :
    psQuerySpace (psFetch hn d h L c) n (psEngineWidth n L) ≤ psLayerRoom n d L := by sorry

theorem psLayerRoom_data (hn : 2≤n) (d : ℕ) (hh : h≤4*L) :
    psSpan n d h+n ≤ psLayerRoom n d L := by sorry

theorem psLayerRoom_next (hn : 2≤n) (d : ℕ) (hh : h≤4*L) :
    psSpan n d (h+1) ≤ psLayerRoom n d L := by sorry

theorem psLayerRoom_base (hn : 2≤n) (d L : ℕ) :
    compactCellsSize n d ≤ psLayerRoom n d L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Query Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Orthogonal sectors produce one error bound for all controlled samples -/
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

variable {E : α → Bits t} {Y₀ : α → Bits n} {z : α → Bits m → ℂ}
variable {c₀ : Circuit k}

theorem psOrthogonal (hE : Function.Injective E) (hδ : 0≤δ)
    (hz : ∀ j, ‖psVector k (Y₀ j) (z j)‖=1)
    (hc : ∀ j, ‖run c₀ (basisPad k (Y₀ j))-psVector k (Y₀ j) (z j)‖≤δ) :
    ∃ A : Bits t → BlockFlow k, (∀ x, (A x).Implements c₀ δ) ∧
    ∀ j, (A (E j)).step (basisPad k (Y₀ j)) (psVector k (Y₀ j) (z j)) := by sorry

theorem psQuery_ok (ht : 0<t) (hm : 0<m) (hk : n+m≤k)
    (h : psQuerySpace D m k ≤ N) (hE : Function.Injective E) (hδ : 0≤δ)
    (hd : ∀ j, ComputesBits D (E j) (Y₀ j))
    (hz : ∀ j, ‖psVector k (Y₀ j) (z j)‖=1)
    (hc : ∀ j, ‖run c₀ (basisPad k (Y₀ j))-psVector k (Y₀ j) (z j)‖≤δ) :
    ∃ R : BlockFlow N, R.Implements (psQuery ht hm h c₀) δ ∧
    ∀ j, R.step (basisPad N (E j)) (psVector N (E j) (z j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fetch Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary-time generation of the shared layer width -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open LabelConversion (Tableau)
open RefineCode (Keys)
open ElementarySize (IsPolynomial const index)
open SmallValid (bits)
open scoped Classical
variable {n d h L : ℕ} {f g e l : ℕ → ℕ}

theorem psAppendRoom_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psAppendRoom (f q) (g q) (e q)) := by sorry

theorem psLoadFee_fast : Fast positiveLoadFee := by sorry

theorem psLayerScratch_fast (hg : Fast g) (he : Fast e) (hl : Fast l) :
    Fast (fun q => psLayerScratch (g q) (e q) (l q)) := by sorry

theorem psLayerRoom_binary (hf : Fast f) (hg : Fast g) (hl : Fast l) :
    Fast (fun q => psLayerRoom (f q) (g q) (l q)) := by sorry

theorem psLayerRoom_fast (hf : Fast f) (hg : Fast g) (hl : Small l) :
    Fast (fun q => psLayerRoom (f q) (g q) (l q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fetch Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Factoring the alphabet cost out of the polynomial depth allowance -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open LabelConversion (Tableau)
open RefineCode (Keys)
open ElementarySize (IsPolynomial const index)
open SmallValid (bits)
open scoped Classical
variable {n d h L : ℕ} {f g e l : ℕ → ℕ}

def psLayerLocal (L : ℕ) :=
  24+96*(L+3)^2+28*(4*L+1)+positiveLoadFee L+positiveLoadedWidth L

def psLayerFee (L : ℕ) :=
  129*((7*L+3)*L^2)+psLayerLocal L+psEngineFee L

theorem psLayerLocal_poly : IsPolynomial psLayerLocal := by sorry

theorem psLayerFee_poly : IsPolynomial psLayerFee := by sorry

theorem psLayerScratch_bound (d L : ℕ) :
    psLayerScratch d (4*L) L ≤ (SmallCycleControl.bits d+1)*psLayerLocal L := by sorry

theorem psLayerMass_bound (hn : 2≤n) (d : ℕ) (hL : 32*n≤2^L) :
    joinMass n (psKeyWidth n d (4*L)) (psPayloadWidth n) ≤
      n*(SmallCycleControl.bits d+1)*((7*L+3)*L^2) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One global layer of the two key-refinement preparations -/
set_option autoImplicit false
set_option maxHeartbeats 750000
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

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

theorem psEngine_conditional {E : α → Bits t} {s₀ : α → Lists m n}
    {D : BinaryMap t (m*positiveLoadedWidth L)}
    (ht : 0<t) (hm : 0<m) (h : psQuerySpace D m (psEngineWidth m L) ≤ N)
    (hE : Function.Injective E) (hd : ∀ j, ComputesBits D (E j) (psLoaded (s₀ j) L))
    (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psQuery ht hm h (psEngine hm L)) (6*(n:ℝ)*scale L) ∧
    ∀ j, R.step (basisPad N (E j)) (psVector N (E j) (psIdeal (s₀ j))) := by sorry

open RefineCode (Keys order)

def psDigit (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) :=
  psQuery (psSpan_pos hn d h) (Nat.lt_of_lt_of_le (by decide : 0<2) hn) ((psLayerRoom_query hn d hh c).trans hW)
    (psEngine (Nat.lt_of_lt_of_le (by decide : 0<2) hn) L)

def psLayer (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) :=
  psDigit hn d hh c hW ++ psAppendCodec n d h c hn ((psLayerRoom_append n d hh).trans hW)

theorem psDigit_ok (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psDigit hn d hh c hW) (6*(n:ℝ)*scale L) ∧
    ∀ (J : Tableau n d) (K : Keys n h), R.step (basisPad N (psSource J K))
      (psVector N (psSource J K) (psIdeal (RefineLists.lists (psOrderSites c J) K))) := by sorry

theorem psLayer_ok (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psLayer hn d hh c hW) (6*(n:ℝ)*scale L) ∧
    ∀ (J : Tableau n d) (K : Keys n h), R.step (basisPad N (psSource J K))
      (psAccumBranch N c J K) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fetch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform refinement space and gate budgets, linear in the alphabet digit width -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open LabelConversion (Tableau)
open RefineCode (Keys)
open ElementarySize (IsPolynomial const index)
open SmallValid (bits)
open scoped Classical
variable {n d h L : ℕ} {f g e l : ℕ → ℕ}

theorem psLayerTotal_bound (hn : 2≤n) (d : ℕ) (hL : 32*n≤2^L) :
    psLayerRoom n d L + (psEngine (by omega : 0<n) L).length ≤
      n*(SmallCycleControl.bits d+1)*psLayerFee L := by sorry

theorem psLayerRoom_bound (hn : 2≤n) (d : ℕ) (hL : 32*n≤2^L) :
    psLayerRoom n d L ≤ n*(SmallCycleControl.bits d+1)*psLayerFee L := by sorry

theorem psLayerAppend_bound (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool) :
    (psAppendCodec n d h c hn (psLayerRoom_append n d hh)).length ≤
      12*psLayerRoom n d L := by sorry

theorem psLayerQuery_bound (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool) :
    (psQuery (psSpan_pos hn d h) (by omega : 0<n) (psLayerRoom_query hn d hh c)
      (psEngine (by omega : 0<n) L)).length ≤
        24*psLayerRoom n d L+(psEngine (by omega : 0<n) L).length := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Layer Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit uniform circuit generation for each layer at a shared width -/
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

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

theorem psLayer_print (hn : Fast n') (hd : Fast d') (hh : Fast h') (hl : Small L')
    (hw : Fast N') (hn₀ : ∀ q, 2≤n' q) (hh₀ : ∀ q, h' q≤4*L' q) (c : Bool)
    (hW : ∀ q, psLayerRoom (n' q) (d' q) (L' q)≤N' q) :
    Uniform parameters N' (fun q => psLayer (hn₀ q) (d' q) (hh₀ q) c (hW q)) := by sorry

theorem psLayer_cost (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) :
    0<(psLayer hn d hh c hW).length ∧ (psLayer hn d hh c hW).length ≤
      36*psLayerRoom n d L+(psEngine (by omega : 0<n) L).length := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Final Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The complete coherent history preparation given the two key preparations -/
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

variable {L : ℕ}

def psFinalSpace (n d L : ℕ) := psLayerRoom n d L + psSortRoom n d L

theorem psFinalSpace_fit (n d L : ℕ) : psLayerRoom n d L ≤ psFinalSpace n d L := by sorry

theorem psFinalSpace_sort (n d L : ℕ) : psSortRoom n d L ≤ psFinalSpace n d L := by sorry

theorem psFinalSpace_full (n d L : ℕ) :
    psSpan n d (4*L)+n*bits n ≤ psFinalSpace n d L := by sorry

abbrev psFinalWidth (n d L : ℕ) := psCoherentRoom (psFinalSpace n d L) n d

def psFinal (hn : 2≤n) (hd : 2≤d) (L : ℕ) (P Q : Circuit (psFinalSpace n d L)) :
    Circuit (psFinalWidth n d L) :=
  psCoherentTail n d (4*L) (psFinalSpace_full n d L)
    P (psSortCodec hn hd L (psFinalSpace_sort n d L)) Q

def psFinalFlow (n d L : ℕ) : BlockFlow (psFinalWidth n d L) :=
  psCoherentFlow n d (4*L) (psFinalSpace_full n d L)

theorem psFinalWidth_fit (n d L : ℕ) : rfPrefixSpan n d ≤ psFinalWidth n d L := by sorry

theorem psFinalFlow_step (L : ℕ) (J : Tableau n d) :
    (psFinalFlow n d L).step (basisPad (psFinalWidth n d L) (decodeData J))
      (psTailTarget (psFinalWidth n d L) J) := by sorry

theorem psFinalFlow_rf (L : ℕ) (J : Tableau n d) :
    (psFinalFlow n d L).step
      (basisPad (psFinalWidth n d L) (join (decodeData J) (zeros (n*bits n))))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T : ℂ) •
        basisPad (psFinalWidth n d L) (rfPrefixBits J n T)) := by sorry

theorem psFinal_ok (hn : 2≤n) (hd : 2≤d) (L : ℕ) {P Q : Circuit (psFinalSpace n d L)}
    (hp : psKeysClose n d (4*L) false P δ) (hq : psKeysClose n d (4*L) true Q δ) (hδ : 0≤δ) :
    (psFinalFlow n d L).Implements (psFinal hn hd L P Q) (2*δ + (n:ℝ)/((2:ℝ)^L)^2) := by sorry

theorem psFinalSpace_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psFinalSpace (f q) (g q) (e q)) := by sorry

theorem psFinalWidth_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psFinalWidth (f q) (g q) (e q)) := by sorry

theorem psFinal_print {P Q : ∀ q, Circuit (psFinalSpace (f q) (g q) (e q))}
    (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hp : Uniform parameters _ P) (hq : Uniform parameters _ Q) :
    Uniform parameters (fun q => psFinalWidth (f q) (g q) (e q))
      (fun q => psFinal (hn q) (hd q) (e q) (P q) (Q q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complete physical preparation for every length of the keys -/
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

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

def psKeyRow (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N) (h : ℕ) :=
  psLayer hn d (Nat.min_le_right h (4*L)) c hW

def psKeysProgram (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N) :=
  rowRange (psKeyRow hn d L c hW) (4*L)

theorem psKeysProgram_ok (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N)
    (hl : 32*n≤2^L) :
    ∃ R : BlockFlow N,
      R.Implements (psKeysProgram hn d L c hW) (↑(4*L:ℕ)*(6*(n:ℝ)*scale L)) ∧
      ∀ J : Tableau n d, R.step (basisPad N (decodeData J)) (psAccumState N (4*L) c J) := by sorry

theorem psKeysProgram_close (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N)
    (hl : 32*n≤2^L) :
    psKeysClose n d (4*L) c (psKeysProgram hn d L c hW) (↑(4*L:ℕ)*(6*(n:ℝ)*scale L)) := by sorry

theorem psKeysProgram_print (hn : Fast n') (hd : Fast d') (hl : Small L') (hw : Fast N')
    (c : Bool) (hn₀ : ∀ q, 2≤n' q) (hW : ∀ q, psLayerRoom (n' q) (d' q) (L' q)≤N' q) :
    Uniform parameters N' (fun q => psKeysProgram (hn₀ q) (d' q) (L' q) c (hW q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Final
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint width and length bound and direct decoder interface -/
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

open ElementarySize (IsPolynomial const)

def psFinalFee (L : ℕ) := 18*(psLayerFee L + psSortFee L) + 6

theorem psFinalFee_poly : IsPolynomial psFinalFee := by sorry

theorem psFinal_cost (hn : 2≤n) (hd : 2≤d) (L : ℕ) (P Q : Circuit (psFinalSpace n d L))
    (hl : 32*n≤2^L) :
    psFinalWidth n d L + (psFinal hn hd L P Q).length ≤
      P.length + Q.length + n*(bits d+1)*psFinalFee L := by sorry

theorem psFinal_decoder (hn : 2≤n) (hd : 2≤d) (L : ℕ) {P Q : Circuit (psFinalSpace n d L)}
    (hp : psKeysClose n d (4*L) false P δ) (hq : psKeysClose n d (4*L) true Q δ) (hδ : 0≤δ) :
    ∃ R : BlockFlow (rfDecoderWidth n d (psFinalWidth n d L)),
      R.Implements (rfDecoder (psFinalWidth_fit n d L) (psFinal hn hd L P Q))
        (2*δ + (n:ℝ)/((2:ℝ)^L)^2) ∧ JoinerColumns n d R := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Keys Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gate count for both calls of the fast key preparation -/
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

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

def psKeysFee (L : ℕ) := 4*L*(36*psLayerFee L)

theorem psKeysFee_poly : IsPolynomial psKeysFee := by sorry

theorem psKeysProgram_cost (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N)
    (hl : 32*n≤2^L) :
    (psKeysProgram hn d L c hW).length ≤ n*(bits d+1)*psKeysFee L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two physical operations of Theorem 4.2 with uniform generation -/
set_option autoImplicit false
set_option maxHeartbeats 920000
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

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

abbrev psPrepareWidth (n d q : ℕ) := psFinalWidth n d (psClock n q)

def psPrepare (hn : 2≤n) (hd : 2≤d) (q : ℕ) : Circuit (psPrepareWidth n d q) :=
  let L := psClock n q
  psFinal hn hd L
    (psKeysProgram hn d L false (psFinalSpace_fit n d L))
    (psKeysProgram hn d L true (psFinalSpace_fit n d L))

theorem psPrepare_nonneg (n L : ℕ) : 0≤(↑(4*L:ℕ):ℝ)*(6*(n:ℝ)*scale L) := by sorry

theorem psPrepare_ok (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    (psFinalFlow n d (psClock n q)).Implements (psPrepare hn hd q) (1/(q:ℝ)) := by sorry

theorem psPrepareWidth_fast (hn : Fast n') (hd : Fast d') (hq : Fast t') :
    Fast (fun i => psPrepareWidth (n' i) (d' i) (t' i)) := by sorry

theorem psPrepare_print (hn : Fast n') (hd : Fast d') (hq : Fast t')
    (hn₀ : ∀ i, 2≤n' i) (hd₀ : ∀ i, 2≤d' i) :
    Uniform parameters (fun i => psPrepareWidth (n' i) (d' i) (t' i))
      (fun i => psPrepare (hn₀ i) (hd₀ i) (t' i)) := by sorry

abbrev psDecoderWidth (n d q : ℕ) := rfDecoderWidth n d (psPrepareWidth n d q)

def psDecoder (hn : 2≤n) (hd : 2≤d) (q : ℕ) : Circuit (psDecoderWidth n d q) :=
  rfDecoder (psFinalWidth_fit n d (psClock n q)) (psPrepare hn hd q)

theorem psDecoder_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    ∃ R : BlockFlow (psDecoderWidth n d q),
      R.Implements (psDecoder hn hd q) (1/(q:ℝ)) ∧ JoinerColumns n d R := by sorry

theorem psDecoderWidth_fast (hn : Fast n') (hd : Fast d') (hq : Fast t') :
    Fast (fun i => psDecoderWidth (n' i) (d' i) (t' i)) := by sorry

theorem psDecoder_print (hn : Fast n') (hd : Fast d') (hq : Fast t')
    (hn₀ : ∀ i, 2≤n' i) (hd₀ : ∀ i, 2≤d' i) :
    Uniform parameters (fun i => psDecoderWidth (n' i) (d' i) (t' i))
      (fun i => psDecoder (hn₀ i) (hd₀ i) (t' i)) := by sorry

theorem psDecoder_fit (n d q : ℕ) :
    decodeSrcSpan n d ≤ psDecoderWidth n d q ∧ SchurCode.wires n d ≤ psDecoderWidth n d q := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Prepare Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint width and gate budgets for the two maps in Theorem 4.2 -/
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

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

def psPrepareFee (L : ℕ) := psKeysFee L+psKeysFee L+psFinalFee L

def psDecoderFee (L : ℕ) := psPrepareFee L + 36000*L^3

theorem psPrepareFee_poly : IsPolynomial psPrepareFee := by sorry

theorem psDecoderFee_poly : IsPolynomial psDecoderFee := by sorry

theorem psPrepare_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    psPrepareWidth n d q + (psPrepare hn hd q).length ≤
      n*(bits d+1)*psPrepareFee (psClock n q) := by sorry

theorem psDecoder_price {A B M : ℕ} (hn : bits n+1≤L)
    (h : A≤n*(bits d+1)*M) (hb : B≤A+36000*n*(bits d+1)*(bits n+1)^3) :
    B≤n*(bits d+1)*(M+36000*L^3) := by sorry

theorem psDecoder_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    psDecoderWidth n d q + (psDecoder hn hd q).length ≤
      n*(bits d+1)*psDecoderFee (psClock n q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Triple
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Single binary machines for both maps of the positive refinement algorithm -/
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

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

def psTripleWidth (w : ℕ → ℕ → ℕ → ℕ) (x : Instance) :=
  w (max 2 x.1) (max 2 x.2.1) (6*x.2.2)

abbrev psTripleBody (w : ℕ → ℕ → ℕ → ℕ) :=
  ∀ {n d : ℕ}, 2≤n → 2≤d → (q : ℕ) → Circuit (w n d q)

def psTriple (w : ℕ → ℕ → ℕ → ℕ) (C : psTripleBody w) (x : Instance) :
    Circuit (psTripleWidth w x) :=
  C (le_max_left 2 x.1) (le_max_left 2 x.2.1) (6*x.2.2)

theorem psTriple_eq (w : ℕ → ℕ → ℕ → ℕ) (C : psTripleBody w)
    (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (psTriple w C (n,d,q)) (C hn hd (6*q)) := by sorry

theorem psTriple_uniform (w : ℕ → ℕ → ℕ → ℕ) (C : psTripleBody w)
    (hc : ∀ {f g h : ℕ → ℕ}, Fast f → Fast g → Fast h → ∀ (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i),
      Uniform parameters (fun i => w (f i) (g i) (h i)) (fun i => C (hn i) (hd i) (h i))) :
    Uniform params (psTripleWidth w) (psTriple w C) := by sorry

theorem psPrepare_uniform :
    Uniform params (psTripleWidth psPrepareWidth) (psTriple psPrepareWidth @psPrepare) := by sorry

theorem psDecoder_uniform :
    Uniform params (psTripleWidth psDecoderWidth) (psTriple psDecoderWidth @psDecoder) := by sorry

end FourierSchur.SmallUniform

end
end
