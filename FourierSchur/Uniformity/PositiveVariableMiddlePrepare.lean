import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.Uniformity.PositiveFetchMap
import FourierSchur.CircuitAssembly.CountControl
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Uniformity.RefineLookup
import FourierSchur.Uniformity.RefineSlotCircuit
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Uniformity.RefinementMap

-- Small Uniform Chronology Positive Variable Middle Prepare
section

/-! # Instantiation by the uniform capacity decoder, with one height-restricted Fourier call -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

theorem pvDecoderColumns_iff : pvDecoderColumns n d F ↔ JoinerColumns n (d+n) F := Iff.rfl

abbrev pvSchurWidth (n d q b : ℕ) := pvWholeWidth n d (6*q) b (psDecoderWidth n (d+n) (6*q))

abbrev pvSchur (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) :
    Circuit (pvSchurWidth n d q b) :=
  pvWhole hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))

theorem pvSchurIn (n d q b : ℕ) : pvSourceSpan n d ≤ pvSchurWidth n d q b :=
  pvWholeIn _ _ _ _ _

theorem pvSchurOut (hn : 2≤n) (d q b : ℕ) : pvDestSpan n d ≤ pvSchurWidth n d q b :=
  pvWholeOut hn _ _ _ _

theorem pvSchur_bound_error (hq : 0<q) {δ ε : ℝ} (hc : δ≤ε/3) (he : 1/(q:ℝ) ≤ ε) :
    1/((6*q:ℕ):ℝ)+(δ+1/((6*q:ℕ):ℝ)) ≤ ε := by
  have hr : 0 < (q:ℝ) := by positivity
  have hp : 1/((6*q:ℕ):ℝ) = (1/(q:ℝ))/6 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [hp]
  linarith [show 0≤1/(q:ℝ) by positivity]

def pvShort (n d : ℕ) (c : Circuit (W n+b)) (δ : ℝ) :=
  ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
    ‖run c (clean _ b s) - clean _ b t‖ ≤ δ

theorem pvSchur_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    {c : Circuit (W n+b)} (hc : pvShort n d c δ) (hδ : 0≤δ) (hε : δ ≤ ε/3)
    (he : 1/(q:ℝ) ≤ ε) (a : VariableInput n d) :
    ‖run (pvWhole hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))) (ReachPad (pvWholeIn n d (6*q) b (psDecoderWidth n (d+n) (6*q))) (pvSource hd a)) -
      ReachPad (pvWholeOut hn d (6*q) b (psDecoderWidth n (d+n) (6*q))) (SchurPadBack.dst a)‖ ≤ ε := by
  have hq' : 0<6*q := by omega
  obtain ⟨R,hR,hF⟩ := psDecoder_action hn (pvFits hd n) hq'
  obtain ⟨hu,hv⟩ := psDecoder_fit n (d+n) (6*q)
  have hz := pvWhole_run hn hd hq' (c:=c) hc hδ hu hv (pvDecoderColumns_iff.mpr hF)
    hR (by positivity) a
  have hz' := hz.trans (pvSchur_bound_error hq hε he)
  exact hz'

theorem pvSchur_reverse [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    {c : Circuit (W n+b)} (hc : pvShort n d c δ) (hδ : 0≤δ) (hε : δ ≤ ε/3)
    (he : 1/(q:ℝ) ≤ ε) (a : VariableInput n d) :
    ‖run (dagger (pvWhole hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))))
        (ReachPad (pvWholeOut hn d (6*q) b (psDecoderWidth n (d+n) (6*q))) (SchurPadBack.dst a)) -
      ReachPad (pvWholeIn n d (6*q) b (psDecoderWidth n (d+n) (6*q))) (pvSource hd a)‖ ≤ ε := by
  rw [run_dagger,← (run (pvWhole hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q)))).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact pvSchur_run hn hd hq hc hδ hε he a

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coherence
section

/-! # Full coherent forward and inverse action of both positive operations -/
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

def psClose {α : Type} [Fintype α] (U : Circuit N) (src dst : α → Space N) (ε : ℝ) : Prop :=
  ∀ ψ : α → ℂ,
    let x := ∑ i, ψ i • src i
    let y := ∑ i, ψ i • dst i
    ‖run U x-y‖ ≤ ε*‖x‖ ∧ ‖run (dagger U) y-x‖ ≤ ε*‖y‖

theorem psClose_of_step [Fintype α] {R : BlockFlow N} {U : Circuit N} {src dst : α → Space N}
    (h : R.Implements U ε) (hs : ∀ i, R.step (src i) (dst i)) :
    psClose U src dst ε := by
  intro ψ x y
  have hz : R.step x y := BlockFlow.weighted ψ hs
  refine ⟨h _ _ hz,?_⟩
  rw [run_dagger,← (run U).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev,R.norm hz]
  exact h _ _ hz

theorem psClose_undo [Fintype α] {R : BlockFlow N} {U : Circuit N} {src dst : α → Space N}
    (h : R.Implements U ε) (hs : ∀ i, R.step (src i) (dst i)) :
    psClose (dagger U) dst src ε := by
  intro ψ x y
  obtain ⟨ha,hb⟩ := psClose_of_step h hs ψ
  refine ⟨hb,?_⟩
  rw [run_dagger,run_dagger,LinearIsometryEquiv.symm_symm]
  exact ha

def psRead (N : ℕ) (l : SchurLabel n d) :=
  ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • basisPad N (decodeSrcBit l T)

theorem psPrepare_close (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε) :
    psClose (psPrepare hn hd q) (fun J : Tableau n d => basisPad _ (decodeData J))
      (psTailTarget (psPrepareWidth n d q)) ε :=
  psClose_of_step ((psPrepare_ok hn hd hq).mono he) (psFinalFlow_step _)

theorem psDecoder_close (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε) :
    psClose (dagger (psDecoder hn hd q)) (psRead (n:=n) (d:=d) _)
      (fun l => basisPad _ (SchurCode.output l)) ε := by
  obtain ⟨R,hR,h⟩ := psDecoder_action hn hd hq
  exact psClose_undo (hR.mono he) h

theorem psEpsilon (he : 0<ε) (hu : ε≤1/10) :
    0<6*⌈1/ε⌉₊ ∧ 1/((6*⌈1/ε⌉₊:ℕ):ℝ) ≤ ε/6 := by
  obtain ⟨hn,hq,_⟩ := bchRequest_control he hu
  refine ⟨by omega,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm,← div_div]
  exact div_le_div_of_nonneg_right hq (by norm_num)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Budget
section

/-! # Separating the unique Fourier sublist from the near-linear overhead -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

theorem pvEnd_lower (n d b N : ℕ) : b+N ≤ pvEndWidth n d b N := by
  unfold pvEndWidth pvJointWidth pvCoreWidth pvDecodeWidth pvMiddleWidth
  omega

theorem pvWhole_cost (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    pvWholeWidth n d q b N + (pvWhole hn hd q c C).length ≤
      b+c.length + N+C.length +
      (163000000*cosetFrontScale n (d+n) q + 136000*n*bits d*(bits n+1)^3) := by
  have hu := pvEnd_cost hn hd c C
  have hv := pvFront_bound hn hd q
  rw [pvWhole,pvTie_length]
  change pvFrontWidth n d q+pvEndWidth n d b N + _ ≤ _
  omega

theorem pvFront_rate (n d q : ℕ) :
    cosetFrontScale n (d+n) q ≤ 2*n*(digits d+1)*(digits n+digits q+1)^5 := by
  have ha : digits (d+n)+digits n+1 ≤ 2*(digits d+1)*(digits n+digits q+1) := by
    have hb : digits (d+n) ≤ digits d+digits n := pdBits_add d n
    nlinarith
  have hf := Nat.mul_le_mul_right ((digits n+digits q+1)^4) (Nat.mul_le_mul_left n ha)
  exact hf.trans_eq (by ring)

theorem pvLabel_rate (n d q : ℕ) :
    n*bits d*(bits n+1)^3 ≤ n*(digits d+1)*(digits n+digits q+1)^5 := by
  have hd : bits d ≤ digits d := Nat.clog_mono_right _ (Nat.le_succ _)
  have hn : bits n ≤ digits n := Nat.clog_mono_right _ (Nat.le_succ _)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hd.trans (Nat.le_succ _)))
    ((Nat.pow_le_pow_left (by omega : bits n+1≤digits n+digits q+1) 3).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))

theorem pvCharges (n d q : ℕ) :
    163000000*cosetFrontScale n (d+n) q + 136000*n*bits d*(bits n+1)^3 ≤
      327000000*n*(digits d+1)*(digits n+digits q+1)^5 := by
  have ha := pvFront_rate n d q
  have hb := pvLabel_rate n d q
  simp only [Nat.mul_assoc] at ha hb ⊢
  omega

def pvCost (n d q : ℕ) :=
  327000000*n*(digits d+1)*(digits n+digits (6*q)+1)^5 +
  n*(digits (d+n)+1)*psDecoderFee (psClock n (6*q))

theorem pvSchur_cost (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) :
    pvSchurWidth n d q b + (pvSchur hn hd q c).length ≤ b+c.length+pvCost n d q := by
  have hu := pvWhole_cost hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))
  have hv := psDecoder_bound hn (pvFits hd n) (6*q)
  have hh := pvCharges n d (6*q)
  refine hu.trans ?_
  change psDecoderWidth n (d+n) (6*q) + (psDecoder hn (pvFits hd n) (6*q)).length ≤
    n*(digits (d+n)+1)*psDecoderFee (psClock n (6*q)) at hv
  unfold pvCost
  omega

theorem pvSchurWidth_lower (n d q b : ℕ) : b ≤ pvSchurWidth n d q b :=
  (Nat.le_add_right b _).trans
    ((pvEnd_lower n d b (psDecoderWidth n (d+n) (6*q))).trans (Nat.le_add_left ..))

theorem pvSchur_length (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) :
    (pvSchur hn hd q c).length ≤ c.length+pvCost n d q := by
  have ht := pvSchur_cost hn hd q c
  have hu := pvSchurWidth_lower n d q b
  omega

theorem pvCost_real :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ ε : ℝ, 2≤n → 2≤d → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → (pvCost n d q:ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s :=
  psClock_combined_rate psDecoderFee_poly 327000000 5

theorem pvCost_binary :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, 2≤n → 2≤d → 10≤q →
      (pvCost n d q:ℝ) ≤ K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by
  obtain ⟨s,K,hK,h⟩ :=
    psClock_schur_binary (psClockFrontFee_poly psDecoderFee_poly 327000000 5)
  refine ⟨s,K,hK,fun n d q hn hd hq => ?_⟩
  exact (Nat.cast_le.mpr (psClockFrontFee_bound psDecoderFee 327000000 5 n d (6*q))).trans
    (h n d q hn hd hq)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Four Two
section

/-! # Theorem 4.2 and Algorithm 4.2 for arbitrary alphabet size -/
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

theorem psPair_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    psPrepareWidth n d q+(psPrepare hn hd q).length+
      (psDecoderWidth n d q+(dagger (psDecoder hn hd q)).length) ≤
      n*(bits d+1)*(psPrepareFee (psClock n q)+psDecoderFee (psClock n q)) := by
  rw [dagger_cost,Nat.mul_add (n*(bits d+1))]
  exact Nat.add_le_add (psPrepare_bound hn hd q) (psDecoder_bound hn hd q)

abbrev psBuildProgram := psTriple psPrepareWidth @psPrepare

def psReadProgram (x : Instance) := dagger (psTriple psDecoderWidth @psDecoder x)

theorem psReadProgram_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (psReadProgram (n,d,q)) (dagger (psDecoder hn hd (6*q))) := by
  have hh : ∀ {m b : ℕ} (A : Circuit m) (B : Circuit b),
      m=b → HEq A B → HEq (dagger A) (dagger B) := by
    rintro m b A B rfl h
    obtain rfl := eq_of_heq h
    rfl
  exact hh _ _ (by simp only [psTripleWidth,max_eq_right hn,max_eq_right hd])
    (psTriple_eq psDecoderWidth @psDecoder hn hd q)

/-- Theorem 4.2 and Algorithm 4.2. The preparation preserves the semistandard
tableau and writes the row-major standard refinement. The decoder consumes
the sorted letters, refinement and spectator tableau. Both estimates include
the workspace and hold for arbitrary superpositions and their inverses. -/
theorem theorem_4_2_generated :
    Uniform params (psTripleWidth psPrepareWidth) psBuildProgram ∧
    Uniform params (psTripleWidth psPrepareWidth) (fun x => dagger (psBuildProgram x)) ∧
    Uniform params (psTripleWidth psDecoderWidth) psReadProgram ∧
    Uniform params (psTripleWidth psDecoderWidth) (psTriple psDecoderWidth @psDecoder) ∧
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
    0<ε → ε≤1/10 →
      let q := ⌈1/ε⌉₊
      let P := psPrepare hn hd (6*q)
      let D := dagger (psDecoder hn hd (6*q))
      HEq (psBuildProgram (n,d,q)) P ∧ HEq (psReadProgram (n,d,q)) D ∧
      psClose P (fun J : Tableau n d => basisPad _ (decodeData J))
        (psTailTarget (psPrepareWidth n d (6*q))) ε ∧
      psClose D (psRead (n:=n) (d:=d) _) (fun l => basisPad _ (SchurCode.output l)) ε ∧
      ((psPrepareWidth n d (6*q)+P.length+(psDecoderWidth n d (6*q)+D.length):ℕ):ℝ) ≤
        K*n*GateBounds.bits d*Real.log (n/ε)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_schur_rate (psPrepareFee_poly.add psDecoderFee_poly)

  refine ⟨psPrepare_uniform,TMAdjoint.uniform_dagger psPrepare_uniform,
    TMAdjoint.uniform_dagger psDecoder_uniform,psDecoder_uniform,s,K,hK,?_⟩
  intro n d ε hn hd he hu q P D
  have hq := psEpsilon he hu
  have hε := hq.2.trans (by linarith : ε/6≤ε)
  exact ⟨psTriple_eq psPrepareWidth @psPrepare hn hd q,psReadProgram_eq hn hd q,
    psPrepare_close hn hd hq.1 hε,psDecoder_close hn hd hq.1 hε,
    (Nat.cast_le (α:=ℝ) |>.mpr (psPair_bound hn hd (6*q))).trans (h n d q ε hn hd he hu rfl)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Machine
section

/-! # One binary generator for the coherent variable-length compiler and its adjoint -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

theorem pvSchur_print {c : ∀ j, Circuit (W (f j)+h j)} (hf : Fast f) (hg : Fast g)
    (hu : Fast u) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j)
    (hc : Uniform parameters (fun j => W (f j)+h j) c) :
    Uniform parameters (fun j => pvSchurWidth (f j) (g j) (u j) (h j))
      (fun j => pvSchur (hn j) (hd j) (u j) (c j)) := by
  have hq := nprod (fast_const 6) hu
  have hC := psDecoder_print hf (nplus hg hf) hq hn (fun j => pvFits (hd j) (f j))
  have hw := pvWhole_print hf hg hq hn hd hc hC
  exact hw

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvRepack {w : pvParameter → ℕ} {D : ∀ x, Circuit (w x)}
    (hD : Uniform parameters (fun j => w (pvOpen j)) (fun j => D (pvOpen j))) :
    Uniform params w D := by
  have h' := pvMachine hD
  have he : (fun x => pvOpen (pvEncode x)) = id := funext pvOpen_encode
  exact (congrArg (fun z : pvParameter → pvParameter =>
    Uniform params (fun x => w (z x)) (fun x => D (z x))) he).mp h'

def pvOracleKey (x : pvParameter) : pvParameter := (max 2 x.1,max 2 x.2.1,3*max 10 x.2.2)

def pvProgramWidth (B : pvParameter → ℕ) (x : pvParameter) :=
  pvSchurWidth (max 2 x.1) (max 2 x.2.1) (max 10 x.2.2) (B (pvOracleKey x))

def pvProgram (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (x : pvParameter) :
    Circuit (pvProgramWidth B x) :=
  pvSchur (le_max_left 2 x.1) (le_max_left 2 x.2.1) (max 10 x.2.2) (U (pvOracleKey x))

theorem pvProgram_uniform (hU : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (pvProgramWidth B) (pvProgram U) := by
  apply pvRepack
  have hu := pvAsk_print hU
  have he := pvSchur_print (h:=fun j => B (pvAsk j)) (c:=fun j => U (pvAsk j))
    pvN_fast pvD_fast pvQ_fast pvN_pos pvD_pos hu
  exact he

theorem pvProgram_reverse_uniform (hU : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (pvProgramWidth B) (fun x => dagger (pvProgram U x)) :=
  TMAdjoint.uniform_dagger (pvProgram_uniform hU)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Schur
section

/-! # A height-restricted single Fourier invocation between fast exterior circuits -/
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

abbrev psSchurExtra (n d q a : ℕ) := joinerExtra n d q a (psDecoderWidth n d q)
abbrev psSchurWidth (n d q a : ℕ) := SchurCode.wires n d + psSchurExtra n d q a

def psSchur (hn : 2≤n) (hd : 2≤d) (q : ℕ) (F : Circuit (W n+a)) :
    Circuit (psSchurWidth n d q a) :=
  joiner n d q F (psDecoder hn hd q)

def psOutside (hn : 2≤n) (hd : 2≤d) (q : ℕ) :=
  (cosetFront n d q).length+(psDecoder hn hd q).length

theorem psSchur_length (hn : 2≤n) (hd : 2≤d) (q : ℕ) (F : Circuit (W n+a)) :
    (psSchur hn hd q F).length = F.length+psOutside hn hd q := by
  rw [psSchur,joiner_length,psOutside,add_comm _ F.length,add_assoc]

theorem psSchur_print (hn : Fast n') (hd : Fast d') (hq : Fast t')
    (hn₀ : ∀ i, 2≤n' i) (hd₀ : ∀ i, 2≤d' i)
    {U : ∀ i, Circuit (W (n' i)+a' i)}
    (hu : Uniform parameters (fun i => W (n' i)+a' i) U) :
    Uniform parameters (fun i => psSchurWidth (n' i) (d' i) (t' i) (a' i))
      (fun i => psSchur (hn₀ i) (hd₀ i) (t' i) (U i)) :=
  psJoiner_print hn hd hq hn₀ hd₀ hu (psDecoder_print hn hd hq hn₀ hd₀)

def psRestricted (d : ℕ) (F : Circuit (W n+a)) (δ : ℝ) :=
  ∀ s t : Space (W n), (GateBounds.short Main.data n d).valid s t → ‖s‖=1 →
    ‖run F (clean _ a s)-clean _ a t‖≤δ

theorem psSchur_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (hf : psRestricted d F δ) (hδ : 0≤δ) :
    CleanImplements (psSchur hn hd q F) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+1/(q:ℝ)) := by
  obtain ⟨R,hr,hs⟩ := psDecoder_action hn hd hq
  obtain ⟨ha,hb⟩ := psDecoder_fit n d q
  exact joiner_short hn hd hq hb ha hr hs hf hδ

theorem psSchur_full (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (hf : Krovi.Fourier n a F δ) :
    CleanImplements (psSchur hn hd q F) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+1/(q:ℝ)) := by
  obtain ⟨R,hr,hs⟩ := psDecoder_action hn hd hq
  obtain ⟨ha,hb⟩ := psDecoder_fit n d q
  exact joiner_run hn hd hq hb ha hr hs hf

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Outside
section

/-! # The nonquery gate count is independent of all oracle workspace -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

def pvOutside (hn : 2≤n) (hd : 2≤d) (q : ℕ) :=
  (pvFront hn hd (6*q)).length +
    ((pvRoute n d).length + (pvDecode n (psDecoder hn (pvFits hd n) (6*q))).length +
      (pvClean hn hd).length)

theorem pvOutside_eq (hn : 2≤n) (hd : 2≤d) (q b : ℕ) :
    (pvPrelude hn hd (6*q) b (psDecoderWidth n (d+n) (6*q))).length +
      (pvEpilogue hn hd (6*q) b (psDecoder hn (pvFits hd n) (6*q))).length =
    pvOutside hn hd q := by
  rw [pvPrelude,pvAfter_length,pvEpilogue,pvBefore_length,pvTie_length,pvTie_length,
    pvBefore_length]
  rfl

theorem pvSchur_exact (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) :
    (pvSchur hn hd q c).length = c.length + pvOutside hn hd q := by
  have ht := pvWhole_length hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))
  rw [pvOutside_eq] at ht
  exact ht

theorem pvOutside_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvOutside hn hd q ≤ pvCost n d q := by
  have ht := pvSchur_length hn hd q ([] : Circuit (W n+0))
  rw [pvSchur_exact] at ht
  exact Nat.le_of_add_le_add_left ht

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvProgramWidth_eq (hn : 2≤n) (hd : 2≤d) (hq : 10≤q) (B : pvParameter → ℕ) :
    pvProgramWidth B (n,d,q) = pvSchurWidth n d q (B (n,d,3*q)) := by
  simp only [pvProgramWidth,pvOracleKey,max_eq_right hn,max_eq_right hd,max_eq_right hq]

theorem pvProgram_eq (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    HEq (pvProgram U (n,d,q)) (pvSchur hn hd q (U (n,d,3*q))) := by
  have h : ∀ u v z (hu : 2≤u) (hv : 2≤v), u=n → v=d → z=q →
      HEq (pvSchur hu hv z (U (u,v,3*z))) (pvSchur hn hd q (U (n,d,3*q))) := by
    rintro u v z hu hv rfl rfl rfl
    rfl
  exact h _ _ _ (le_max_left 2 n) (le_max_left 2 d) (max_eq_right hn) (max_eq_right hd)
    (max_eq_right hq)

theorem pvLength_eq {A : Circuit n} {B : Circuit m} (h : n=m) (h' : HEq A B) :
    A.length=B.length := by
  subst m
  rw [eq_of_heq h']

theorem pvProgram_length (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    (pvProgram U (n,d,q)).length = (U (n,d,3*q)).length + pvOutside hn hd q := by
  have h := pvLength_eq (pvProgramWidth_eq hn hd hq B) (pvProgram_eq hn hd hq U)
  exact h.trans (pvSchur_exact hn hd q _)

theorem pvProgram_cost (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    pvProgramWidth B (n,d,q) + (pvProgram U (n,d,q)).length ≤
      B (n,d,3*q)+(U (n,d,3*q)).length+pvCost n d q := by
  have h := pvLength_eq (pvProgramWidth_eq hn hd hq B) (pvProgram_eq hn hd hq U)
  rw [h,pvProgramWidth_eq hn hd hq]
  exact pvSchur_cost hn hd q _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Call Domain
section

/-! # A single-length input and a height-restricted output in one Fourier promise -/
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

open SchurSlice (W Sorted src dst block)
open Tableaux GateBounds
variable {n d q a : ℕ} {δ : ℝ} {F : Circuit (W n+a)}

/-- The Fourier promise only concerns inputs supported at the maximum length
whose Fourier images vanish on partitions of height greater than the alphabet. -/
def psFixedCall (d : ℕ) (F : Circuit (W n+a)) (δ : ℝ) : Prop :=
  ∀ x : Images n → ℂ, (∀ j, j.1 ≠ Fin.last n → x j = 0) →
    (∀ L : Pairs n, ¬ height L.2.1 ≤ d → qft YoungForm.young x L = 0) →
    ‖load (FourierCode.code n).input x‖ = 1 →
    ‖run F (clean _ a (load (FourierCode.code n).input x)) -
      clean _ a (load (FourierCode.code n).output (qft YoungForm.young x))‖ ≤ δ

theorem psRestricted.fixed (hf : psRestricted d F δ) : psFixedCall d F δ :=
  fun x _ ho hx => hf _ _ ⟨x,ho,rfl,rfl⟩ hx

end FourierSchur.SmallUniform

namespace FourierSchur.Krovi
open SmallUniform Model SchurSlice Tableaux
variable {n d a : ℕ} {δ : ℝ} {F : Circuit (SchurSlice.W n+a)}

theorem Fourier.fixed (hf : Krovi.Fourier n a F δ) :
    psFixedCall d F δ := by
  intro x hi _ hx
  let y : Perm n → ℂ := fun g => x ⟨Fin.last n,g⟩
  have he : x = Krovi.embed y := by
    funext ⟨k,g⟩
    by_cases hk : k = Fin.last n
    · subst k
      simp only [Krovi.embed,SchurSlice.slice,dite_true]
      rfl
    · rw [hi ⟨k,g⟩ hk]
      simp [Krovi.embed,SchurSlice.slice,hk]
  rw [he] at hx ⊢
  exact hf y hx

end FourierSchur.Krovi

end
end

-- Small Uniform Chronology Positive Program
section

/-! # A uniform single-oracle compiler on binary triples -/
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

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

theorem psBinary {w : Instance → ℕ} {C : ∀ i, Circuit (w i)} (h : Uniform params w C) :
    Uniform parameters (fun z => w (callParse z)) (fun z => C (callParse z)) := by
  refine uniform_pullback h callParse parameters id EffectiveLibraryScan.poly_id ?_
  intro i p
  have hi : callKey (callParse i)=i := by simp [callKey,callParse]
  rw [id_eq,query_eq,call_query,hi]

theorem psUnbinary {w : Instance → ℕ} {C : ∀ i, Circuit (w i)}
    (h : Uniform parameters (fun z => w (callParse z)) (fun z => C (callParse z))) :
    Uniform params w C := by
  have h' := uniform_pullback h callKey params id EffectiveLibraryScan.poly_id (fun _ _ => rfl)
  have he : (fun x => callParse (callKey x)) = id := funext parse_call
  exact (congrArg (fun f : Instance → Instance =>
    Uniform params (fun x => w (f x)) (fun x => C (f x))) he).mp h'

def psOracleKey (x : Instance) : Instance := (max 2 x.1,max 2 x.2.1,3*x.2.2)

theorem psOracleKey_fast : Fast (fun z => callKey (psOracleKey (callParse z))) :=
  fast_two (f:=Nat.pair) TMPair.pair (max_fast (fast_const 2) TMPair.unpair.fst)
    (fast_two (f:=Nat.pair) TMPair.pair
      (max_fast (fast_const 2) (TMPair.unpair.fst.comp TMPair.unpair.snd))
      (nprod (fast_const 3) (TMPair.unpair.snd.comp TMPair.unpair.snd)))

def psProgramWidth (B : Instance → ℕ) (x : Instance) :=
  psSchurWidth (max 2 x.1) (max 2 x.2.1) (6*x.2.2) (B (psOracleKey x))

def psProgram (U : ∀ x : Instance, Circuit (W x.1+B x)) (x : Instance) :
    Circuit (psProgramWidth B x) :=
  psSchur (le_max_left 2 x.1) (le_max_left 2 x.2.1) (6*x.2.2) (U (psOracleKey x))

theorem psProgram_uniform (h : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (psProgramWidth B) (psProgram U) := by
  have hn : Fast (fun z => (callParse z).1) := TMPair.unpair.fst
  have hd : Fast (fun z => (callParse z).2.1) := TMPair.unpair.fst.comp TMPair.unpair.snd
  have hq : Fast (fun z => (callParse z).2.2) := TMPair.unpair.snd.comp TMPair.unpair.snd
  have hu := psBinary (uniform_call_map h psOracleKey psOracleKey_fast)
  apply psUnbinary
  exact psSchur_print (a':=fun z => B (psOracleKey (callParse z)))
    (max_fast (fast_const 2) hn) (max_fast (fast_const 2) hd) (nprod (fast_const 6) hq)
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)
    (U:=fun z => U (psOracleKey (callParse z))) hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Action
section

/-! # Forward and adjoint accuracy on the whole coherent input space -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

def pvAction (hn : 2≤n) (hd : 2≤d) (ε : ℝ) (D : Circuit N) : Prop :=
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  ∃ (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N), ∀ a : VariableInput n d,
    ‖run D (ReachPad hi (pvSource hd a)) - ReachPad ho (SchurPadBack.dst a)‖ ≤ ε ∧
    ‖run (dagger D) (ReachPad ho (SchurPadBack.dst a)) - ReachPad hi (pvSource hd a)‖ ≤ ε

theorem pvAction_transfer {D : Circuit m} {A : Circuit N} {hn : 2≤n} {hd : 2≤d}
    (hm : m=N) (he : HEq D A) (hA : pvAction hn hd ε A) :
    pvAction hn hd ε D := by
  subst m
  rw [eq_of_heq he]
  exact hA

theorem pvAssembleAction [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) {D : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (hx : ∀ a : VariableInput n d, ‖run D (ReachPad hi (pvSource hd a)) -
      ReachPad ho (SchurPadBack.dst a)‖ ≤ ε)
    (hy : ∀ a : VariableInput n d, ‖run (dagger D) (ReachPad ho (SchurPadBack.dst a)) -
      ReachPad hi (pvSource hd a)‖ ≤ ε) : pvAction hn hd ε D :=
  ⟨hi,ho,fun a => ⟨hx a,hy a⟩⟩

theorem pvSchur_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) {c : Circuit (W n+b)}
    (hc : pvShort n d c δ) (hδ : 0≤δ) (hε : δ≤ε/3) (he : 1/(q:ℝ)≤ε) :
    pvAction hn hd ε (pvSchur hn hd q c) := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  have hx := pvSchur_run hn hd hq hc hδ hε he
  have hy := pvSchur_reverse hn hd hq hc hδ hε he
  have hh := pvAssembleAction hn hd (D:=pvWhole hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q)))
    (pvWholeIn n d (6*q) b (psDecoderWidth n (d+n) (6*q)))
    (pvWholeOut hn d (6*q) b (psDecoderWidth n (d+n) (6*q))) (ε:=ε) hx hy
  exact hh

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvProgram_action (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hc : pvShort n d (U (n,d,3*q)) δ) (hδ : 0≤δ) (hε : δ≤ε/3)
    (he : 1/(q:ℝ)≤ε) : pvAction hn hd ε (pvProgram U (n,d,q)) := by
  have hu := pvSchur_action hn hd (by omega : 0<q) hc hδ hε he
  exact pvAction_transfer (pvProgramWidth_eq hn hd hq B) (pvProgram_eq hn hd hq U) hu

def pvOracle (U : ∀ x : pvParameter, Circuit (W x.1+B x)) : Prop :=
  ∀ n d q : ℕ, 2≤n → 2≤d → 10≤q → pvShort n d (U (n,d,q)) (1/(q:ℝ))

theorem pvThird (hq : 10≤q) (he : 1/(q:ℝ)≤ε) : 1/((3*q:ℕ):ℝ) ≤ ε/3 := by
  have hr : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have ht : 1/((3*q:ℕ):ℝ) = (1/(q:ℝ))/3 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [ht]
  exact div_le_div_of_nonneg_right he (by norm_num)

theorem pvProgram_run (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hU : pvOracle U) (he : 1/(q:ℝ)≤ε) :
    pvAction hn hd ε (pvProgram U (n,d,q)) := by
  have hu := hU n d (3*q) hn hd (by omega)
  exact pvProgram_action hn hd hq hu (by positivity) (pvThird hq he) he

theorem pvAccuracy (he : 0<ε) (he' : ε≤1/10) :
    10 ≤ ⌈1/ε⌉₊ ∧ 1/(⌈1/ε⌉₊:ℝ) ≤ ε := by
  have hv : 1/ε ≤ (⌈1/ε⌉₊:ℝ) := Nat.le_ceil _
  have hn : (10:ℝ) ≤ ⌈1/ε⌉₊ := (le_div_iff₀ he).mpr (by linarith) |>.trans hv
  refine ⟨by exact_mod_cast hn, (div_le_iff₀ (by linarith : (0:ℝ) < ⌈1/ε⌉₊)).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ he).mp hv

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Call Slices
section

/-! # Relative error on the coset slices at full length -/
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

open SchurSlice (W Sorted src dst block)
open Tableaux GateBounds
variable {n d q a : ℕ} {δ : ℝ} {F : Circuit (W n+a)}

theorem psFixedCall.relative (hf : psFixedCall d F δ) (x : Images n → ℂ)
    (hi : ∀ j, j.1 ≠ Fin.last n → x j = 0)
    (ho : ∀ L : Pairs n, ¬ height L.2.1 ≤ d → qft YoungForm.young x L = 0) :
    ‖run F (clean _ a (load (FourierCode.code n).input x)) -
      clean _ a (load (FourierCode.code n).output (qft YoungForm.young x))‖ ≤
      δ * ‖load (FourierCode.code n).input x‖ := by
  let s := load (FourierCode.code n).input x
  let t := load (FourierCode.code n).output (qft YoungForm.young x)
  change ‖run F (clean _ a s) - clean _ a t‖ ≤ δ * ‖s‖
  by_cases hz : ‖s‖ = 0
  · have hv : (short Main.data n d).valid s t := ⟨x,ho,rfl,rfl⟩
    have ht := (SchurMiddle.norm_eq s t hv).symm.trans hz
    simp [norm_eq_zero.mp hz,norm_eq_zero.mp ht]
  let z : ℂ := (‖s‖ : ℂ)⁻¹
  have h₁ : ‖z‖ = ‖s‖⁻¹ := by simp [z]
  have hs : load (FourierCode.code n).input (z • x) = z • s := Physical.load_smul _ _ _
  have hq : qft YoungForm.young (z • x) = z • qft YoungForm.young x := by
    rw [← Coherent.transform_apply,← Coherent.transform_apply,Matrix.mulVec_smul]
  have ht : load (FourierCode.code n).output (qft YoungForm.young (z • x)) = z • t := by
    rw [hq,Physical.load_smul]
  have hh := hf (z • x)
    (fun j hj => by rw [Pi.smul_apply,hi j hj,smul_zero])
    (fun L hL => by rw [hq,Pi.smul_apply,ho L hL,smul_zero])
    (by rw [hs,norm_smul,h₁,inv_mul_cancel₀ hz])
  rw [hs,ht,map_smul,map_smul,map_smul,← smul_sub,norm_smul,h₁] at hh
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hh

theorem psFixedCall.on_slice (hf : psFixedCall d F δ) (x : Word n d → ℂ) (μ : Sorted n d) :
    ‖run F (clean _ a (src x μ)) - clean _ a (dst x μ)‖ ≤ δ * ‖src x μ‖ := by
  have hi (j : Images n) (hj : j.1 ≠ Fin.last n) : SchurSlice.block x μ j = 0 := by
    simp only [SchurSlice.block,SchurSlice.slice,dif_neg hj]
  have ho (L : Pairs n) (hL : ¬ height L.2.1 ≤ d) :
      qft YoungForm.young (SchurSlice.block x μ) L = 0 := by
    rw [SchurSlice.block_qft]
    obtain ⟨k,L⟩ := L
    by_cases hk : k = Fin.last n
    · subst k
      simp only [SchurSlice.slice,dite_true]
      exact SchurAssembly.support (YoungForm.young n) x μ L.1 (lt_of_not_ge hL) L.2.1 L.2.2
    · simp [SchurSlice.slice,hk]
  have hs : src x μ = load (FourierCode.code n).input (SchurSlice.block x μ) :=
    (SchurSlice.slice_load (FourierCode.code n).input (Coset.fullJ x μ)).symm
  have ht : dst x μ = load (FourierCode.code n).output (qft YoungForm.young (SchurSlice.block x μ)) := by
    rw [SchurSlice.block_qft,SchurSlice.slice_load]
    rfl
  rw [hs,ht]
  exact hf.relative _ hi ho

end FourierSchur.SmallUniform

end
end

-- Main Short Circuit
section

/-! Uniform composition keeps the oracle's own auxiliary width in its header. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

open GateBounds (load narrow short qft)
open SignReduction (pre post cut identity)
open FourierSchur.Uniform (Instance params)
variable {a : ℕ} {ε : ℝ}
abbrev extra (n a : ℕ) := cap n none + ((F n).wires+a+backWidth n)
def compiled (n : ℕ) {a : ℕ} (C : Circuit ((F n).wires+a)) :
    Circuit ((F n).wires + extra n a) :=
  pvTie ([] : Circuit (F n).wires) (pvTie (pulse n none) (pvTie C (backEnd n)))

theorem compiled_length (hn : 2 ≤ n) (C : Circuit ((F n).wires+a)) :
    (compiled n C).length ≤ C.length + SignComplete.cost n := by
  rw [compiled,pvTie_length,pvTie_length,pvTie_length,List.length_nil]
  have h := signed_cost hn
  omega

theorem compiled_print {a : Instance → ℕ} {U : ∀ x : Instance, Circuit ((F x.1).wires+a x)}
    (h : Uniform params (fun x => (F x.1).wires+a x) U) :
    Uniform params (fun x => (F x.1).wires + extra x.1 (a x)) (fun x => compiled x.1 (U x)) := by
  have hn : Fast (fun z => (callParse z).1) := TMPair.unpair.fst
  have he := PositiveConnect.empty_print (d_fast hn)
  have hb := pvTie_print (pvTie_print (uniform_flip hn) (uniform_sign hn (some true)))
    (uniform_sign hn (some false))
  apply psUnbinary
  exact pvTie_print he (pvTie_print (uniform_sign hn none) (pvTie_print (psBinary h) hb))

theorem compiled_reverse_print {a : Instance → ℕ} {U : ∀ x : Instance, Circuit ((F x.1).wires+a x)}
    (h : Uniform params (fun x => (F x.1).wires+a x) U) :
    Uniform params (fun x => (F x.1).wires + extra x.1 (a x)) (fun x => dagger (compiled x.1 (U x))) :=
  TMAdjoint.uniform_dagger (compiled_print h)

theorem compiled_action (C : Circuit ((F n).wires+a))
    (h : ∀ u v : Space (F n).wires, (narrow Main.data n w).valid u v → ‖u‖ = 1 →
      ‖run C (clean (F n).wires a u) - clean (F n).wires a v‖ ≤ ε) :
    ∀ u v : Space (F n).wires, (short Main.data n w).valid u v → ‖u‖ = 1 →
      ‖run (compiled n C) (clean (F n).wires (extra n a) u) - clean (F n).wires (extra n a) v‖ ≤ ε := by
  rintro _ _ ⟨x,hx,rfl,rfl⟩ hu
  have hu' : ‖load (F n).input (pre x)‖ = 1 := by
    rw [← (ReachPad (pulse_fit n none)).norm_map, ← front_load, LinearIsometryEquiv.norm_map,
      LinearIsometry.norm_map]
    exact hu
  have h' := h (load (F n).input (pre x)) (load (F n).output (qft Main.data.R (pre x)))
    ⟨pre x,(cut Main.data.R x).mp hx,rfl,rfl⟩ hu'
  rw [← ReachPad_add] at h'
  have H {k : ℕ} {z z' : Space k} (e : z = z') : ‖z-z'‖ ≤ (0:ℝ) := by rw [e,sub_self,norm_zero]
  have h₁ : (F n).wires ≤ (F n).wires+a+backWidth n :=
    (back_fit n).trans (Nat.le_add_left _ _)
  have h₂ : (F n).wires ≤ extra n a := (pulse_fit n none).trans (Nat.le_add_right _ _)
  have e := pvTie_error h₁ h₁ h' (H (back_load _))
  have f := pvTie_error h₂ h₂ (H (front_load x)) e
  have g : run ([] : Circuit (F n).wires) (ReachPad le_rfl (load (F n).input x)) =
      ReachPad le_rfl (load (F n).input x) := rfl
  have t := pvTie_error (Nat.le_add_right _ (extra n a)) (Nat.le_add_right _ (extra n a)) (H g) f
  rw [zero_add,zero_add,add_zero,ReachPad_add,← identity Main.data.R x] at t
  exact t

theorem compiled_inverse (C : Circuit ((F n).wires+a))
    (h : ∀ u v : Space (F n).wires, (narrow Main.data n w).valid u v → ‖u‖ = 1 →
      ‖run C (clean (F n).wires a u) - clean (F n).wires a v‖ ≤ ε) :
    ∀ u v : Space (F n).wires, (short Main.data n w).valid u v → ‖u‖ = 1 →
      ‖run (dagger (compiled n C)) (clean (F n).wires (extra n a) v) - clean (F n).wires (extra n a) u‖ ≤ ε := by
  intro u v hv hu
  rw [run_dagger, ← LinearIsometryEquiv.norm_map (run (compiled n C)), map_sub,
      LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
  exact compiled_action C h u v hv hu

end FourierSchur.MainShort

end
end

-- Small Uniform Chronology Positive Program Cost
section

/-! # Exact one-call length identity and additive overhead -/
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

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

theorem psProgram_eq (hn : 2≤n) (hd : 2≤d) (U : ∀ x : Instance, Circuit (W x.1+B x)) (q : ℕ) :
    HEq (psProgram U (n,d,q)) (psSchur hn hd (6*q) (U (n,d,3*q))) := by
  have h : ∀ u v (hu : 2≤u) (hv : 2≤v), u=n → v=d →
      HEq (psSchur hu hv (6*q) (U (u,v,3*q))) (psSchur hn hd (6*q) (U (n,d,3*q))) := by
    rintro u v hu hv rfl rfl
    rfl
  exact h _ _ (le_max_left 2 n) (le_max_left 2 d) (max_eq_right hn) (max_eq_right hd)

theorem psProgramWidth_eq (hn : 2≤n) (hd : 2≤d) (B : Instance → ℕ) (q : ℕ) :
    psProgramWidth B (n,d,q) = psSchurWidth n d (6*q) (B (n,d,3*q)) := by
  simp only [psProgramWidth,psOracleKey,max_eq_right hn,max_eq_right hd]

theorem psProgram_length (hn : 2≤n) (hd : 2≤d) (U : ∀ x : Instance, Circuit (W x.1+B x)) (q : ℕ) :
    (psProgram U (n,d,q)).length = (U (n,d,3*q)).length+psOutside hn hd (6*q) := by
  have h : ∀ {n m} {A : Circuit n} {B : Circuit m}, n=m → HEq A B → A.length=B.length := by
    rintro n m A B rfl he
    rw [eq_of_heq he]
  exact (h (psProgramWidth_eq hn hd B q) (psProgram_eq hn hd U q)).trans (psSchur_length ..)

def psOutsideFee (L : ℕ) := 163000000*L^5 + psDecoderFee L

theorem psOutsideFee_poly : IsPolynomial psOutsideFee :=
  ((const 163000000).mul (index.pow 5)).add psDecoderFee_poly

theorem psOutside_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    psOutside hn hd q ≤ n*(bits d+1)*psOutsideFee (psClock n q) := by
  have hf := (Nat.le_add_left ..).trans (cosetFront_sharp hn hd q)
  have hg := (Nat.le_add_left ..).trans (psDecoder_bound hn hd q)
  have hh := Nat.pow_le_pow_left (psClock_dominates n q) 5
  have hh' : 163000000*n*(bits d+1)*(bits n+bits q+1)^5 ≤
      n*(bits d+1)*(163000000*(psClock n q)^5) :=
    (Nat.mul_le_mul_left _ hh).trans_eq (by ring)
  rw [psOutside,psOutsideFee,Nat.mul_add (n*(bits d+1))]
  exact Nat.add_le_add (hf.trans hh') hg

end FourierSchur.SmallUniform

end
end
