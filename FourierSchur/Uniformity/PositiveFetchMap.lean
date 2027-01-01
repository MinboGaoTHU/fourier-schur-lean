import FourierSchur.Uniformity.PositiveCleanPrint
import FourierSchur.CircuitAssembly.CountSortTM
import FourierSchur.CircuitAssembly.CountControl
import FourierSchur.Uniformity.PositiveMatchSortCost
import FourierSchur.Uniformity.RefinementAmplify
import FourierSchur.Uniformity.PositiveFixed
import FourierSchur.Uniformity.PositiveMatrixSign
import FourierSchur.Uniformity.RefineLookup

-- Small Uniform Chronology Positive Fetch Map
section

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
      (psSites (positiveLoadedTable L (RefineLists.lists (psOrderSites c J) K))) :=
  (positiveLoad_run (by omega) L _).comp (psInput_run hn c J K L)

theorem psFetch_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hl : Small l)
    (c : Bool) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => psFetch (hn q) (g q) (e q) (l q) c) :=
  (positiveLoad_print hf hl (fun q => by have := hn q; omega)).comp
    (psInput_print hf hg he hl.binary c hn) (psSpan_fast hf hg he)
      (positiveInputWidth_fast hf hl.binary)

def psLayerScratch (d h L : ℕ) :=
  24+96*(L+3)^2+28*(h+bits d)+positiveLoadFee L+positiveLoadedWidth L

def psLayerRoom (n d L : ℕ) :=
  psAppendRoom n d (4*L)+n*psLayerScratch d (4*L) L+psEngineWidth n L

theorem psLayerRoom_engine (n d L : ℕ) : psEngineWidth n L ≤ psLayerRoom n d L :=
  Nat.le_add_left ..

theorem psLayerRoom_append (n d : ℕ) (hh : h≤4*L) : psAppendRoom n d h ≤ psLayerRoom n d L := by
  refine le_trans (b:=psAppendRoom n d (4*L)) ?_ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  unfold psAppendRoom joinMass psKeyWidth psBlockWidth
  gcongr

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Query Print
section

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
    BinaryPrinted (fun q => psCollect (ht₀ q) (hm₀ q) (D' q)) := by
  have hf := BinaryPrinted.fst ht₀ m'
  have hs := BinaryPrinted.snd ht hm₀
  have hx := nplus ht hm
  exact hf.pair ((hd.comp hf hx ht).pair hs hx hn) hx ht

theorem psExtract_print (ht : Fast t') (hm : Fast m') (hn : Fast n')
    (ht₀ : ∀ q, 0<t' q) (hm₀ : ∀ q, 0<m' q) :
    BinaryPrinted (fun q => psExtract (ht₀ q) (hm₀ q) (n' q)) := by
  have hy := nplus hn hm
  have hx := nplus ht hy
  have hf := BinaryPrinted.fst ht₀ (fun q => n' q+m' q)
  have hs := BinaryPrinted.snd ht (g:=fun q => n' q+m' q)
    (fun q => Nat.add_pos_right _ (hm₀ q))
  exact hf.pair ((BinaryPrinted.snd hn hm₀).comp hs hx hy) hx ht

theorem psQuerySpace_fast (ht : Fast t') (hm : Fast m') (hn : Fast n') (hk : Fast k')
    (hd : BinaryPrinted D') : Fast (fun q => psQuerySpace (D' q) (m' q) (k' q)) :=
  nplus (nplus (nplus (nplus (nplus (nplus (nplus ht ht) hn) hm) hm) hd.count) (fast_const 3)) hk

theorem psQuery_print {C' : ∀ q, Circuit (k' q)}
    (ht : Fast t') (hm : Fast m') (hn : Fast n') (hw : Fast N')
    (hd : BinaryPrinted D') (hc : Uniform parameters k' C')
    (ht₀ : ∀ q, 0<t' q) (hm₀ : ∀ q, 0<m' q)
    (h : ∀ q, psQuerySpace (D' q) (m' q) (k' q) ≤ N' q) :
    Uniform parameters N' (fun q => psQuery (ht₀ q) (hm₀ q) (h q) (C' q)) := by
  have hx := codec_print ht (nplus ht hn) ((psSame_print ht₀).pair hd ht ht)
    (BinaryPrinted.fst ht₀ n')
  have hy := codec_print (nplus ht hm) (nplus ht (nplus hn hm))
    (psCollect_print ht hm hn hd ht₀ hm₀) (psExtract_print ht hm hn ht₀ hm₀)
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (widen_uniform hx hw (fun q => psQuery_head (ht₀ q) (h q)))
      (widen_uniform (carry_uniform hc ht) hw (fun q => psQuery_mid (h q))))
    (TMAdjoint.uniform_dagger
      (widen_uniform hy hw (fun q => psQuery_end (ht₀ q) (hm₀ q) (h q))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fetch Space
section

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
      psAppendRoom n d h+n*psLayerScratch d h L+psEngineWidth n L := by
  have ha := (psAppend_width hn d h).1
  have hb := (joinMass_basic hn (psKeyWidth n d h) (psPayloadWidth n)).1
  have hp := psInput_bound hn d h L c
  have hl := positiveLoad_bound (by omega : 0<n) L
  have hc : (psFetch hn d h L c).count =
      (psInput n d h L c hn).count+(positiveLoad (by omega : 0<n) L).count := rfl
  rw [psQuerySpace,hc,psAppendRoom,psLayerScratch,Nat.mul_add n _ (positiveLoadedWidth L),
    Nat.mul_add n _ (positiveLoadFee L)]
  omega

theorem psLayerRoom_query (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool) :
    psQuerySpace (psFetch hn d h L c) n (psEngineWidth n L) ≤ psLayerRoom n d L := by
  apply (psFetch_space hn d h L c).trans
  unfold psLayerRoom psAppendRoom joinMass psKeyWidth psBlockWidth psLayerScratch
  gcongr

theorem psLayerRoom_data (hn : 2≤n) (d : ℕ) (hh : h≤4*L) :
    psSpan n d h+n ≤ psLayerRoom n d L :=
  (psAppend_width hn d h).1.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<129)).trans
    (psLayerRoom_append n d hh))

theorem psLayerRoom_next (hn : 2≤n) (d : ℕ) (hh : h≤4*L) :
    psSpan n d (h+1) ≤ psLayerRoom n d L :=
  (psAppend_width hn d h).2.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<129)).trans
    (psLayerRoom_append n d hh))

theorem psLayerRoom_base (hn : 2≤n) (d L : ℕ) :
    compactCellsSize n d ≤ psLayerRoom n d L :=
  (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
    (psLayerRoom_data hn d (Nat.zero_le (4*L))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Query Action
section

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
    ∀ j, (A (E j)).step (basisPad k (Y₀ j)) (psVector k (Y₀ j) (z j)) := by
  suffices ∀ x : Bits t, ∃ R : BlockFlow k, R.Implements c₀ δ ∧
      ∀ j, x=E j → R.step (basisPad k (Y₀ j)) (psVector k (Y₀ j) (z j)) by
    choose A ha hs using this
    exact ⟨A,ha,fun j => hs (E j) j rfl⟩
  intro x
  by_cases hx : ∃ j, x=E j
  · obtain ⟨j,rfl⟩ := hx
    have hy := pcInput_norm (N:=k) (Y₀ j)
    refine ⟨_,BlockFlow.axis_ok hy (hz j) (hc j),?_⟩
    intro i hi
    obtain rfl := hE hi
    exact BlockFlow.axis_step hy (hz _)
  exact ⟨_,(BlockFlow.strict_ok _).mono hδ,fun j h => (hx ⟨j,h⟩).elim⟩

theorem psQuery_ok (ht : 0<t) (hm : 0<m) (hk : n+m≤k)
    (h : psQuerySpace D m k ≤ N) (hE : Function.Injective E) (hδ : 0≤δ)
    (hd : ∀ j, ComputesBits D (E j) (Y₀ j))
    (hz : ∀ j, ‖psVector k (Y₀ j) (z j)‖=1)
    (hc : ∀ j, ‖run c₀ (basisPad k (Y₀ j))-psVector k (Y₀ j) (z j)‖≤δ) :
    ∃ R : BlockFlow N, R.Implements (psQuery ht hm h c₀) δ ∧
    ∀ j, R.step (basisPad N (E j)) (psVector N (E j) (z j)) := by
  obtain ⟨A,ha,hs⟩ := psOrthogonal hE hδ hz hc
  let e := turn (flat t k)
  have he := BlockFlow.parallel_ok ha hδ e
  let u := widen (psQuery_head ht h) (codec _ _)
  let v := widen (psQuery_end ht hm h) (codec _ _)
  have hw := psQuery_mid h
  refine ⟨_,(he.lift hw).convert u v,?_⟩
  intro j
  let x := E j
  let y := Y₀ j
  have hx : run u (basisPad N x) = basisPad N (join x y) :=
    psCodec_run (psQuery_head ht h) ((psSame_run ht x).pair (hd j)) (ComputesBits.fst ht _ _)
  have hy (s : Bits m) : run v (basisPad N (join x s)) = basisPad N (join x (join y s)) :=
    psCodec_run (psQuery_end ht hm h) (psCollect_run ht hm (hd j) s) (psExtract_run ht hm x y s)

  have hh := BlockFlow.parallel_step e x (hs j)
  simp only [psVector,e,map_sum,map_smul,BlockFlow.slot_pad] at hh
  have hi : t+n≤t+k := by omega
  have hj : t+(n+m)≤t+k := by omega
  have hv := BlockFlow.lift_step hw hh
  simp only [basisPad_eq hi,basisPad_eq hj,map_sum,map_smul,ReachPad_comp] at hv
  change ((BlockFlow.parallel A e).lift hw).step (run u (basisPad N x))
    (run v (psVector N x (z j)))
  simp only [psVector,hx,map_sum,map_smul,hy,basisPad_eq (hi.trans hw),basisPad_eq (hj.trans hw)]
  exact hv

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fetch Print
section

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
    Fast (fun q => psAppendRoom (f q) (g q) (e q)) := by
  have hk := psKeyWidth_fast hf hg he
  have hp := psPayloadWidth_fast hf
  have hu := index_fast.comp (succ_fast.comp hf)
  exact nprod (fast_const 129) (nprod (nprod hf
    (nplus (nplus (nplus hk hp) hu) (fast_const 1))) (npow hu 2))

theorem psLoadFee_fast : Fast positiveLoadFee := by
  obtain ⟨p,hp⟩ := positiveLoad_cost
  rw [← funext hp]
  exact polynomial_fast p

theorem psLayerScratch_fast (hg : Fast g) (he : Fast e) (hl : Fast l) :
    Fast (fun q => psLayerScratch (g q) (e q) (l q)) := by
  have ht := nplus (fast_const 24) (nprod (fast_const 96) (npow (nplus hl (fast_const 3)) 2))
  have hk := nprod (fast_const 28) (nplus he (index_fast.comp hg))
  exact nplus (nplus (nplus ht hk) (psLoadFee_fast.comp hl)) (positiveLoadedWidth_fast hl)

theorem psLayerRoom_binary (hf : Fast f) (hg : Fast g) (hl : Fast l) :
    Fast (fun q => psLayerRoom (f q) (g q) (l q)) := by
  have hh := nprod (fast_const 4) hl
  exact nplus (nplus (psAppendRoom_fast hf hg hh)
    (nprod hf (psLayerScratch_fast hg hh hl))) (psEngineWidth_fast hf hl)

theorem psLayerRoom_fast (hf : Fast f) (hg : Fast g) (hl : Small l) :
    Fast (fun q => psLayerRoom (f q) (g q) (l q)) := psLayerRoom_binary hf hg hl.binary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fetch Rate
section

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

theorem psLayerLocal_poly : IsPolynomial psLayerLocal := by
  have ht := (const 24).add ((const 96).mul ((index.add (const 3)).pow 2))
  have hk := (const 28).mul (((const 4).mul index).add (const 1))
  exact ((ht.add hk).add positiveLoad_cost).add positiveLoadedWidth_poly

theorem psLayerFee_poly : IsPolynomial psLayerFee :=
  (((const 129).mul ((((const 7).mul index).add (const 3)).mul (index.pow 2))).add
    psLayerLocal_poly).add psEngine_cost

theorem psLayerScratch_bound (d L : ℕ) :
    psLayerScratch d (4*L) L ≤ (SmallCycleControl.bits d+1)*psLayerLocal L := by
  have hd : bits d ≤ SmallCycleControl.bits d := Nat.clog_mono_right 2 (Nat.le_succ d)
  have hh : 28 ≤ psLayerLocal L := by unfold psLayerLocal;omega
  have ht := Nat.mul_le_mul hd hh
  rw [Nat.mul_comm (bits d)] at ht
  rw [Nat.add_mul,one_mul]
  have he : psLayerScratch d (4*L) L + 28 = psLayerLocal L+28*bits d := by
    unfold psLayerScratch psLayerLocal
    omega
  omega

theorem psLayerMass_bound (hn : 2≤n) (d : ℕ) (hL : 32*n≤2^L) :
    joinMass n (psKeyWidth n d (4*L)) (psPayloadWidth n) ≤
      n*(SmallCycleControl.bits d+1)*((7*L+3)*L^2) := by
  have ha : bits (n+1) ≤ L := Nat.clog_le_of_le_pow (by omega)
  have hb : bits n ≤ L := Nat.clog_le_of_le_pow (by omega)
  have hd : bits d ≤ SmallCycleControl.bits d := Nat.clog_mono_right 2 (Nat.le_succ d)
  have hw : psKeyWidth n d (4*L)+psPayloadWidth n+bits (n+1)+1 ≤
      (SmallCycleControl.bits d+1)*(7*L+3) := by
    unfold psKeyWidth psBlockWidth psPayloadWidth
    rw [Nat.add_mul,one_mul,Nat.mul_add _ _ 3]
    omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left n hw)
    (Nat.pow_le_pow_left ha 2)).trans_eq (by ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Layer
section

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
    ∀ j, R.step (basisPad N (E j)) (psVector N (E j) (psIdeal (s₀ j))) := by
  have hs := scale_pos L
  exact psQuery_ok ht hm (psEngine_fit m L) h hE (by positivity) hd
    (fun j => psIdeal_norm (psEngine_fit m L) _ (s₀ j)) (fun j => psEngine_error hm (s₀ j) hN)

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
      (psVector N (psSource J K) (psIdeal (RefineLists.lists (psOrderSites c J) K))) := by
  obtain ⟨R,hR,ht⟩ := psEngine_conditional
    (E:=fun x : Tableau n d × Keys n h => psSource x.1 x.2)
    (D:=psFetch hn d h L c)
    (s₀:=fun x : Tableau n d × Keys n h => RefineLists.lists (psOrderSites c x.1) x.2)
    (psSpan_pos hn d h) (Nat.lt_of_lt_of_le (by decide : 0<2) hn) ((psLayerRoom_query hn d hh c).trans hW)
    psSource_injective (fun x => psFetch_run hn c x.1 x.2 L) hN
  exact ⟨R,hR,fun J K => ht (J,K)⟩

theorem psLayer_ok (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psLayer hn d hh c hW) (6*(n:ℝ)*scale L) ∧
    ∀ (J : Tableau n d) (K : Keys n h), R.step (basisPad N (psSource J K))
      (psAccumBranch N c J K) := by
  obtain ⟨R,hR,ht⟩ := psDigit_ok hn d hh c hW hN
  have hw := (psLayerRoom_append n d hh).trans hW
  let A := psAppendCodec n d h c hn hw
  refine ⟨_,(hR.append (BlockFlow.strict_ok A)).mono (by rw [add_zero]),?_⟩
  intro J K
  refine ⟨_,ht J K,?_⟩
  let e := Equiv.arrowCongr (order (psOrderSites c J) K).symm (Equiv.refl Bool)
  change run A (psVector _ _ _) = _
  rw [psVector,← Equiv.sum_comp e,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_smul]
  exact congrArg (fun v => psIdeal (RefineLists.lists (psOrderSites c J) K) (e z) • v) (psAppendCodec_run hn c J K z hw)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fetch
section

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
      n*(SmallCycleControl.bits d+1)*psLayerFee L := by
  have hr := Nat.mul_le_mul_left 129 (psLayerMass_bound hn d hL)
  have hs := Nat.mul_le_mul_left n (psLayerScratch_bound d L)
  have he := (psEngine_bound (by omega : 0<n) L).trans (Nat.mul_le_mul_right (psEngineFee L)
    (Nat.le_mul_of_pos_right n (Nat.succ_pos (SmallCycleControl.bits d))))
  rw [psLayerRoom,Nat.add_assoc]
  refine (Nat.add_le_add (Nat.add_le_add hr hs) he).trans_eq ?_
  unfold psLayerFee
  rw [Nat.succ_eq_add_one]
  ring

theorem psLayerRoom_bound (hn : 2≤n) (d : ℕ) (hL : 32*n≤2^L) :
    psLayerRoom n d L ≤ n*(SmallCycleControl.bits d+1)*psLayerFee L :=
  (Nat.le_add_right _ _).trans (psLayerTotal_bound hn d hL)

theorem psLayerAppend_bound (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool) :
    (psAppendCodec n d h c hn (psLayerRoom_append n d hh)).length ≤
      12*psLayerRoom n d L := by
  have hw := psLayerRoom_append n d hh
  unfold psAppendRoom at hw
  exact (psAppendCodec_cost hn d h c (psLayerRoom_append n d hh)).trans (by omega)

theorem psLayerQuery_bound (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool) :
    (psQuery (psSpan_pos hn d h) (by omega : 0<n) (psLayerRoom_query hn d hh c)
      (psEngine (by omega : 0<n) L)).length ≤
        24*psLayerRoom n d L+(psEngine (by omega : 0<n) L).length :=
  (psQuery_cost _ _ _ _).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 24 (psLayerRoom_query hn d hh c)) _)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Layer Print
section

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
    Uniform parameters N' (fun q => psLayer (hn₀ q) (d' q) (hh₀ q) c (hW q)) := by
  have hm := fun q => Nat.lt_of_lt_of_le (by decide : 0<2) (hn₀ q)
  have hg := psFetch_print hn hd hh hl c hn₀
  have hc := psEngine_print hn hl.binary hm
  have hu := psQuery_print (psSpan_fast hn hd hh) hn (nprod hn (positiveLoadedWidth_fast hl.binary))
    hw hg hc (fun q => psSpan_pos (hn₀ q) _ _) hm
    (fun q => (psLayerRoom_query (hn₀ q) (d' q) (hh₀ q) c).trans (hW q))
  have hv := psAppendCodec_print hn hd hh hw c hn₀
    (fun q => (psLayerRoom_append (n' q) (d' q) (hh₀ q)).trans (hW q))
  exact TMAdjoint.uniform_append hu hv

theorem psLayer_cost (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) :
    0<(psLayer hn d hh c hW).length ∧ (psLayer hn d hh c hW).length ≤
      36*psLayerRoom n d L+(psEngine (by omega : 0<n) L).length := by
  have hm : 0<n := by omega
  have h₁ := psQuery_cost (psSpan_pos hn d h) hm ((psLayerRoom_query hn d hh c).trans hW)
    (psEngine hm L)
  have h₂ := psAppendCodec_cost hn d h c ((psLayerRoom_append n d hh).trans hW)
  have h₃ := psLayerRoom_append n d hh
  have h₄ := psLayerRoom_query hn d hh c
  unfold psAppendRoom at h₃
  rw [psLayer,List.length_append,psDigit]
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Final Core
section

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

theorem psFinalSpace_fit (n d L : ℕ) : psLayerRoom n d L ≤ psFinalSpace n d L :=
  Nat.le_add_right ..

theorem psFinalSpace_sort (n d L : ℕ) : psSortRoom n d L ≤ psFinalSpace n d L :=
  Nat.le_add_left ..

theorem psFinalSpace_full (n d L : ℕ) :
    psSpan n d (4*L)+n*bits n ≤ psFinalSpace n d L :=
  (psSortRoom_fit n d L).trans (psFinalSpace_sort n d L)

abbrev psFinalWidth (n d L : ℕ) := psCoherentRoom (psFinalSpace n d L) n d

def psFinal (hn : 2≤n) (hd : 2≤d) (L : ℕ) (P Q : Circuit (psFinalSpace n d L)) :
    Circuit (psFinalWidth n d L) :=
  psCoherentTail n d (4*L) (psFinalSpace_full n d L)
    P (psSortCodec hn hd L (psFinalSpace_sort n d L)) Q

def psFinalFlow (n d L : ℕ) : BlockFlow (psFinalWidth n d L) :=
  psCoherentFlow n d (4*L) (psFinalSpace_full n d L)

theorem psFinalWidth_fit (n d L : ℕ) : rfPrefixSpan n d ≤ psFinalWidth n d L :=
  psCoherent_fit (psFinalSpace_full n d L)

theorem psFinalFlow_step (L : ℕ) (J : Tableau n d) :
    (psFinalFlow n d L).step (basisPad (psFinalWidth n d L) (decodeData J))
      (psTailTarget (psFinalWidth n d L) J) :=
  psCoherentFlow_step (psFinalSpace_full n d L) J

theorem psFinalFlow_rf (L : ℕ) (J : Tableau n d) :
    (psFinalFlow n d L).step
      (basisPad (psFinalWidth n d L) (join (decodeData J) (zeros (n*bits n))))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T : ℂ) •
        basisPad (psFinalWidth n d L) (rfPrefixBits J n T)) :=
  psCoherentFlow_rf (psFinalSpace_full n d L) J

theorem psFinal_ok (hn : 2≤n) (hd : 2≤d) (L : ℕ) {P Q : Circuit (psFinalSpace n d L)}
    (hp : psKeysClose n d (4*L) false P δ) (hq : psKeysClose n d (4*L) true Q δ) (hδ : 0≤δ) :
    (psFinalFlow n d L).Implements (psFinal hn hd L P Q) (2*δ + (n:ℝ)/((2:ℝ)^L)^2) :=
  psCoherentFlow_ok L (psFinalSpace_full n d L) hp
    (psSortCodec_run hn hd L (psFinalSpace_sort n d L)) hq hδ

theorem psFinalSpace_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psFinalSpace (f q) (g q) (e q)) :=
  nplus (psLayerRoom_binary hf hg he) (psSortRoom_fast hf hg he)

theorem psFinalWidth_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => psFinalWidth (f q) (g q) (e q)) :=
  psCoherentRoom_fast (psFinalSpace_fast hf hg he) hf hg

theorem psFinal_print {P Q : ∀ q, Circuit (psFinalSpace (f q) (g q) (e q))}
    (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hp : Uniform parameters _ P) (hq : Uniform parameters _ Q) :
    Uniform parameters (fun q => psFinalWidth (f q) (g q) (e q))
      (fun q => psFinal (hn q) (hd q) (e q) (P q) (Q q)) :=
  psCoherentTail_print hf hg (nprod (fast_const 4) he) (psFinalSpace_fast hf hg he)
    (fun q => psFinalSpace_full (f q) (g q) (e q)) hp
    (psSortCodec_print hf hg he (psFinalSpace_fast hf hg he) hn hd
      (fun q => psFinalSpace_sort (f q) (g q) (e q))) hq

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Keys
section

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
      ∀ J : Tableau n d, R.step (basisPad N (decodeData J)) (psAccumState N (4*L) c J) := by
  apply psAccum_range c (psKeyRow hn d L c hW)
  intro h hh
  have he : psKeyRow hn d L c hW h = psLayer hn d hh.le c hW := by
    unfold psKeyRow
    congr 1
    exact min_eq_left hh.le
  rw [he]
  exact psLayer_ok hn d hh.le c hW hl

theorem psKeysProgram_close (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N)
    (hl : 32*n≤2^L) :
    psKeysClose n d (4*L) c (psKeysProgram hn d L c hW) (↑(4*L:ℕ)*(6*(n:ℝ)*scale L)) := by
  obtain ⟨R,hr,hs⟩ := psKeysProgram_ok hn d L c hW hl
  intro J
  simpa only [pcInput_norm,mul_one] using hr _ _ (hs J)

theorem psKeysProgram_print (hn : Fast n') (hd : Fast d') (hl : Small L') (hw : Fast N')
    (c : Bool) (hn₀ : ∀ q, 2≤n' q) (hW : ∀ q, psLayerRoom (n' q) (d' q) (L' q)≤N' q) :
    Uniform parameters N' (fun q => psKeysProgram (hn₀ q) (d' q) (L' q) c (hW q)) := by
  let f := fun q => psKeyRow (hn₀ q) (d' q) (L' q) c (hW q)
  let g := fun q => 4*L' q
  have hg : Fast g := nprod (fast_const 4) hl.binary
  have hp (q : ℕ) : g q ≤ (rows f g q).length :=
    row_length_lower (f q) (fun h =>
      (psLayer_cost (hn₀ q) (d' q) (Nat.min_le_right h (g q)) c (hW q)).1) _

  have hu : Uniform parameters (fun q : ℕ => N' q.unpair.1) (indexed f) := by
    have hi := TMPair.unpair.fst
    exact psLayer_print (hn.comp hi) (hd.comp hi)
      (min_binary TMPair.unpair.snd (hg.comp hi)) (hl.comp hi) (hw.comp hi)
      (fun q => hn₀ q.unpair.1) (fun q => Nat.min_le_right _ _) c (fun q => hW q.unpair.1)
  exact uniform_range f hw hg hp hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Final
section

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

theorem psFinalFee_poly : IsPolynomial psFinalFee :=
  ((const 18).mul (psLayerFee_poly.add psSortFee_poly)).add (const 6)

theorem psFinal_cost (hn : 2≤n) (hd : 2≤d) (L : ℕ) (P Q : Circuit (psFinalSpace n d L))
    (hl : 32*n≤2^L) :
    psFinalWidth n d L + (psFinal hn hd L P Q).length ≤
      P.length + Q.length + n*(bits d+1)*psFinalFee L := by
  have hw := psFinalSpace_full n d L
  have hc := psCoherentTail_cost hw P (psSortCodec hn hd L (psFinalSpace_sort n d L)) Q
  have hu : psFinalWidth n d L + (psFinal hn hd L P Q).length ≤
      P.length + Q.length + (psSortCodec hn hd L (psFinalSpace_sort n d L)).length +
        18*psFinalSpace n d L + 11 := by
    unfold psFinal psFinalWidth psCoherentRoom PSTail.copyRoom psTailRoom
    unfold psTailRoom at hc
    unfold psSpan at hw
    omega
  have hs := psSortCodec_cost hn hd L (psFinalSpace_sort n d L) hl
  have ha := psLayerRoom_bound hn d hl
  have hp : 2 ≤ n*(bits d+1) := hn.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have he : n*(bits d+1)*psFinalFee L =
      18*(n*(bits d+1)*psLayerFee L+n*(bits d+1)*psSortFee L)+6*(n*(bits d+1)) := by
    unfold psFinalFee
    ring
  refine hu.trans ?_
  have hx : psFinalSpace n d L = psLayerRoom n d L + psSortRoom n d L := rfl
  rw [he]
  omega

theorem psFinal_decoder (hn : 2≤n) (hd : 2≤d) (L : ℕ) {P Q : Circuit (psFinalSpace n d L)}
    (hp : psKeysClose n d (4*L) false P δ) (hq : psKeysClose n d (4*L) true Q δ) (hδ : 0≤δ) :
    ∃ R : BlockFlow (rfDecoderWidth n d (psFinalWidth n d L)),
      R.Implements (rfDecoder (psFinalWidth_fit n d L) (psFinal hn hd L P Q))
        (2*δ + (n:ℝ)/((2:ℝ)^L)^2) ∧ JoinerColumns n d R :=
  rfDecoder_action (psFinalWidth_fit n d L) hn hd (psFinal_ok hn hd L hp hq hδ) (psFinalFlow_rf L)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Keys Cost
section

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

theorem psKeysFee_poly : IsPolynomial psKeysFee :=
  ((const 4).mul index).mul ((const 36).mul psLayerFee_poly)

theorem psKeysProgram_cost (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N)
    (hl : 32*n≤2^L) :
    (psKeysProgram hn d L c hW).length ≤ n*(bits d+1)*psKeysFee L := by
  have hs := psLayerTotal_bound hn d hl
  have he (j : Fin (4*L)) : (psKeyRow hn d L c hW j.val).length ≤
      36*(n*(bits d+1)*psLayerFee L) := by
    exact (psLayer_cost hn d (Nat.min_le_right j.val (4*L)) c hW).2.trans (by omega)
  exact (rowRange_fee he (4*L) le_rfl).trans_eq (by unfold psKeysFee; ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Prepare
section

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

theorem psPrepare_nonneg (n L : ℕ) : 0≤(↑(4*L:ℕ):ℝ)*(6*(n:ℝ)*scale L) := by
  have h := scale_pos L
  positivity

theorem psPrepare_ok (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    (psFinalFlow n d (psClock n q)).Implements (psPrepare hn hd q) (1/(q:ℝ)) := by
  let L := psClock n q
  have hw := psFinalSpace_fit n d L
  have hl := psClock_capacity n q
  have hδ := psPrepare_nonneg n L
  exact (psFinal_ok hn hd L (psKeysProgram_close hn d L false hw hl)
    (psKeysProgram_close hn d L true hw hl) hδ).mono (psClock_error n hq)

theorem psPrepareWidth_fast (hn : Fast n') (hd : Fast d') (hq : Fast t') :
    Fast (fun i => psPrepareWidth (n' i) (d' i) (t' i)) :=
  psFinalWidth_fast hn hd (psClock_small hn hq).binary

theorem psPrepare_print (hn : Fast n') (hd : Fast d') (hq : Fast t')
    (hn₀ : ∀ i, 2≤n' i) (hd₀ : ∀ i, 2≤d' i) :
    Uniform parameters (fun i => psPrepareWidth (n' i) (d' i) (t' i))
      (fun i => psPrepare (hn₀ i) (hd₀ i) (t' i)) := by
  have hl := psClock_small hn hq
  have hw := psFinalSpace_fast hn hd hl.binary
  exact psFinal_print hn hd hl.binary hn₀ hd₀
    (psKeysProgram_print hn hd hl hw false hn₀ (fun i => psFinalSpace_fit _ _ _))
    (psKeysProgram_print hn hd hl hw true hn₀ (fun i => psFinalSpace_fit _ _ _))

abbrev psDecoderWidth (n d q : ℕ) := rfDecoderWidth n d (psPrepareWidth n d q)

def psDecoder (hn : 2≤n) (hd : 2≤d) (q : ℕ) : Circuit (psDecoderWidth n d q) :=
  rfDecoder (psFinalWidth_fit n d (psClock n q)) (psPrepare hn hd q)

theorem psDecoder_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) :
    ∃ R : BlockFlow (psDecoderWidth n d q),
      R.Implements (psDecoder hn hd q) (1/(q:ℝ)) ∧ JoinerColumns n d R :=
  rfDecoder_action (psFinalWidth_fit n d (psClock n q)) hn hd (psPrepare_ok hn hd hq)
    (psFinalFlow_rf (psClock n q))

theorem psDecoderWidth_fast (hn : Fast n') (hd : Fast d') (hq : Fast t') :
    Fast (fun i => psDecoderWidth (n' i) (d' i) (t' i)) :=
  rfDecoderWidth_fast hn hd (psPrepareWidth_fast hn hd hq)

theorem psDecoder_print (hn : Fast n') (hd : Fast d') (hq : Fast t')
    (hn₀ : ∀ i, 2≤n' i) (hd₀ : ∀ i, 2≤d' i) :
    Uniform parameters (fun i => psDecoderWidth (n' i) (d' i) (t' i))
      (fun i => psDecoder (hn₀ i) (hd₀ i) (t' i)) :=
  rfDecoder_print hn hd (psPrepareWidth_fast hn hd hq) (fun _ => psFinalWidth_fit _ _ _)
    hn₀ hd₀ (psPrepare_print hn hd hq hn₀ hd₀)

theorem psDecoder_fit (n d q : ℕ) :
    decodeSrcSpan n d ≤ psDecoderWidth n d q ∧ SchurCode.wires n d ≤ psDecoderWidth n d q :=
  (rfDecoder_fit n d (psPrepareWidth n d q)).symm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Prepare Cost
section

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

theorem psPrepareFee_poly : IsPolynomial psPrepareFee :=
  (psKeysFee_poly.add psKeysFee_poly).add psFinalFee_poly

theorem psDecoderFee_poly : IsPolynomial psDecoderFee :=
  psPrepareFee_poly.add ((const 36000).mul (index.pow 3))

theorem psPrepare_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    psPrepareWidth n d q + (psPrepare hn hd q).length ≤
      n*(bits d+1)*psPrepareFee (psClock n q) := by
  let L := psClock n q
  have hw := psFinalSpace_fit n d L
  have hl := psClock_capacity n q
  have hp := psKeysProgram_cost hn d L false hw hl
  have hq := psKeysProgram_cost hn d L true hw hl
  have hx := psFinal_cost hn hd L (psKeysProgram hn d L false hw)
    (psKeysProgram hn d L true hw) hl
  refine hx.trans ((Nat.add_le_add_right (Nat.add_le_add hp hq) _).trans_eq ?_)
  rw [psPrepareFee,Nat.mul_add (n*(bits d+1)),Nat.mul_add (n*(bits d+1))]

theorem psDecoder_price {A B M : ℕ} (hn : bits n+1≤L)
    (h : A≤n*(bits d+1)*M) (hb : B≤A+36000*n*(bits d+1)*(bits n+1)^3) :
    B≤n*(bits d+1)*(M+36000*L^3) := by
  refine hb.trans ((Nat.add_le_add h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 3))).trans_eq ?_)
  ring

theorem psDecoder_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    psDecoderWidth n d q + (psDecoder hn hd q).length ≤
      n*(bits d+1)*psDecoderFee (psClock n q) :=
  psDecoder_price (L:=psClock n q) (by unfold psClock;omega)
    (psPrepare_bound hn hd q)
    (rfDecoder_sharp (psFinalWidth_fit n d (psClock n q)) hn hd (psPrepare hn hd q))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Triple
section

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
    HEq (psTriple w C (n,d,q)) (C hn hd (6*q)) := by
  have h : ∀ u v (hu : 2≤u) (hv : 2≤v), u=n → v=d → HEq (C hu hv (6*q)) (C hn hd (6*q)) := by
    rintro u v hu hv rfl rfl
    rfl
  exact h _ _ (le_max_left 2 n) (le_max_left 2 d) (max_eq_right hn) (max_eq_right hd)

theorem psTriple_uniform (w : ℕ → ℕ → ℕ → ℕ) (C : psTripleBody w)
    (hc : ∀ {f g h : ℕ → ℕ}, Fast f → Fast g → Fast h → ∀ (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i),
      Uniform parameters (fun i => w (f i) (g i) (h i)) (fun i => C (hn i) (hd i) (h i))) :
    Uniform params (psTripleWidth w) (psTriple w C) := by
  have hn : Fast (fun z => (callParse z).1) := TMPair.unpair.fst
  have hd : Fast (fun z => (callParse z).2.1) := TMPair.unpair.fst.comp TMPair.unpair.snd
  have hq : Fast (fun z => (callParse z).2.2) := TMPair.unpair.snd.comp TMPair.unpair.snd
  have h₁ : Uniform parameters (fun z => psTripleWidth w (callParse z))
      (fun z => psTriple w C (callParse z)) :=
    hc (max_fast (fast_const 2) hn) (max_fast (fast_const 2) hd) (nprod (fast_const 6) hq)
      (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)
  have h₂ := uniform_pullback h₁ callKey params id EffectiveLibraryScan.poly_id (fun _ _ => rfl)
  have he : (fun x => callParse (callKey x)) = id := funext parse_call
  exact (congrArg (fun f : Instance → Instance =>
    Uniform params (fun x => psTripleWidth w (f x)) (fun x => psTriple w C (f x))) he).mp h₂

theorem psPrepare_uniform :
    Uniform params (psTripleWidth psPrepareWidth) (psTriple psPrepareWidth @psPrepare) :=
  psTriple_uniform _ _ (@psPrepare_print)

theorem psDecoder_uniform :
    Uniform params (psTripleWidth psDecoderWidth) (psTriple psDecoderWidth @psDecoder) :=
  psTriple_uniform _ _ (@psDecoder_print)

end FourierSchur.SmallUniform

end
end
