import Reference.SchurTransform.SmallAlphabet
import Reference.Uniformity.PositiveVariableMiddlePrepare
import Reference.Uniformity.PositiveVariableMiddleSplit
import Reference.PulseCircuits.WireSparseAddress

-- Small Uniform Chronology Positive Least Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Accumulated key and collision error at the minimal power of two -/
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

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

theorem psLeast_error (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) :
    let L := psLeast (psThreshold n ε)
    2*((↑(4*L:ℕ):ℝ)*(5*(n:ℝ)*scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ ε := by sorry

theorem psLeast_fee (n : ℕ) (ε : ℝ) : psPrepareFee (psLeast (psThreshold n ε)) ≤
    psPrepareFee (psClock n (6*⌈1/ε⌉₊)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive At
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preparation at the requested bit depth with its exact error estimate -/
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

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

def psBuildAt (hn : 2≤n) (hd : 2≤d) (L : ℕ) : Circuit (psFinalWidth n d L) :=
  psFinal hn hd L
    (psKeysProgram hn d L false (psFinalSpace_fit n d L))
    (psKeysProgram hn d L true (psFinalSpace_fit n d L))

def psBuildError (n L : ℕ) :=
  2*((↑(4*L:ℕ):ℝ)*(5*(n:ℝ)*scale L))+(n:ℝ)/((2:ℝ)^L)^2

theorem psBuildAt_ok (hn : 2≤n) (hd : 2≤d) (hl : 32*n≤2^L) :
    (psFinalFlow n d L).Implements (psBuildAt hn hd L) (psBuildError n L) := by sorry

theorem psBuildAt_close (hn : 2≤n) (hd : 2≤d) (hl : 32*n≤2^L) :
    psClose (psBuildAt hn hd L) (fun J : Tableau n d => basisPad _ (decodeData J))
      (psTailTarget (psFinalWidth n d L)) (psBuildError n L) := by sorry

theorem psBuildAt_print (hn : Fast n') (hd : Fast d') (hl : Small L')
    (hn₀ : ∀ i, 2≤n' i) (hd₀ : ∀ i, 2≤d' i) :
    Uniform parameters (fun i => psFinalWidth (n' i) (d' i) (L' i))
      (fun i => psBuildAt (hn₀ i) (hd₀ i) (L' i)) := by sorry

theorem psBuildAt_bound (hn : 2≤n) (hd : 2≤d) (hl : 32*n≤2^L) :
    psFinalWidth n d L + (psBuildAt hn hd L).length ≤ n*(bits d+1)*psPrepareFee L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Minimal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary threshold and reciprocal input machines for Algorithm 4.2 -/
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

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

def psMinimalWidth (x : Instance) :=
  psFinalWidth (max 2 x.1) (max 2 x.2.1) (psLeast x.2.2)

def psMinimal (x : Instance) : Circuit (psMinimalWidth x) :=
  psBuildAt (le_max_left _ _) (le_max_left _ _) (psLeast x.2.2)

theorem psMinimal_uniform : Uniform params psMinimalWidth psMinimal := by sorry

theorem psMinimal_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (psMinimal (n,d,q)) (psBuildAt hn hd (psLeast q)) := by sorry

def psMinimalRequest (x : Instance) : Instance := (x.1,x.2.1,32*x.1*x.2.2)

theorem psMinimalRequest_fast : Fast (fun z => callKey (psMinimalRequest (callParse z))) := by sorry

def psReciprocalWidth (x : Instance) := psMinimalWidth (psMinimalRequest x)
def psReciprocal (x : Instance) : Circuit (psReciprocalWidth x) := psMinimal (psMinimalRequest x)

theorem psReciprocal_uniform : Uniform params psReciprocalWidth psReciprocal := by sorry

theorem psReciprocal_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (psReciprocal (n,d,q)) (psBuildAt hn hd (psExactClock n q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2 with the least dyadic size for real and reciprocal precision -/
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

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

/-- One machine receives (n,d,⌈32n/ε⌉). Its selected N is exactly the least
admissible power of two. Both passes have 4 log₂ N levels. The total error
includes both passes and the stable sort collision term. -/
theorem algorithm_4_2_generated :
    Uniform params psMinimalWidth psMinimal ∧
    Uniform params psMinimalWidth (fun x => dagger (psMinimal x)) ∧
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
    0<ε → ε≤1/10 →
      let q := psThreshold n ε
      let L := psLeast q
      let A := psBuildAt hn hd L
      IsLeast {N : ℕ | 32*(n:ℝ)/ε ≤ N ∧ ∃ j : ℕ, N=2^j} (2^L) ∧
      HEq (psMinimal (n,d,q)) A ∧
      psClose A (fun J : Tableau n d => basisPad _ (decodeData J))
        (psTailTarget (psFinalWidth n d L)) (psBuildError n L) ∧
      psBuildError n L ≤ ε ∧
      ((psFinalWidth n d L+A.length:ℕ):ℝ) ≤ K*n*GateBounds.bits d*Real.log (n/ε)^s := by sorry

/-- For reciprocal input q no rounding convention is needed. -/
theorem algorithm_4_2_binary :
    Uniform params psReciprocalWidth psReciprocal ∧
    Uniform params psReciprocalWidth (fun x => dagger (psReciprocal x)) ∧
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ (n d q : ℕ) (hn : 2≤n) (hd : 2≤d), 10≤q →
      let L := psExactClock n q
      let A := psBuildAt hn hd L
      IsLeast {N : ℕ | 32*n*q ≤ N ∧ ∃ j : ℕ, N=2^j} (2^L) ∧
      HEq (psReciprocal (n,d,q)) A ∧
      psClose A (fun J : Tableau n d => basisPad _ (decodeData J))
        (psTailTarget (psFinalWidth n d L)) (psBuildError n L) ∧
      psBuildError n L ≤ 1/(q:ℝ) ∧
      ((psFinalWidth n d L+A.length:ℕ):ℝ) ≤ K*n*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint coset states for arbitrary word amplitudes in the physical register -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation
open NandCompiler (ket join)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput)
open GateBounds (load Images qft)
open Tableaux (Word Perm SchurLabel FourierLabel SYT)
open Control (flat)
open ShuffleLift (slot slot_ket)
open GridFlagAux (turn pack_turn)
open FourierSchur.Uniform (Instance params)
open scoped Classical
variable {n d q N : ℕ} {ε : ℝ}

def psCosetInput (q : ℕ) (ψ : Word n d → ℂ) : Space (cosetFrontWidth n d q) :=
  ReachPad (cosetFrontIn n d q) (load (SchurCode.code n d).input ψ)

/-- The sorted register and all permutations from the joint map (2.5). -/
def psCosetState (q : ℕ) (ψ : Word n d → ℂ) : Space (cosetFrontWidth n d q) :=
  ∑ μ : Sorted n d, ∑ g : Perm n, Coset.fullJ ψ μ g •
    basisPad (cosetFrontWidth n d q) (cosetRecord μ g)

theorem psCosetInput_norm (q : ℕ) (ψ : Word n d → ℂ) :
    ‖psCosetInput q ψ‖ = ‖load (SchurCode.code n d).input ψ‖ := by sorry

theorem psCosetInput_smul (q : ℕ) (ψ : Word n d → ℂ) (c : ℂ) :
    psCosetInput q (c • ψ) = c • psCosetInput q ψ := by sorry

theorem psCosetState_smul (q : ℕ) (ψ : Word n d → ℂ) (c : ℂ) :
    psCosetState q (c • ψ) = c • psCosetState q ψ := by sorry

theorem psCosetState_unit (q : ℕ) (a : UnitInput n d) :
    psCosetState q a.val = ReachPad (cosetFrontOut n d q) (packedMiddleInput a) := by sorry

theorem psCosetState_norm (q : ℕ) (ψ : Word n d → ℂ) :
    ‖psCosetState q ψ‖ = ‖psCosetInput q ψ‖ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Relative errors of both transformations without a normalization hypothesis -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation
open NandCompiler (ket join)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput)
open GateBounds (load Images qft)
open Tableaux (Word Perm SchurLabel FourierLabel SYT)
open Control (flat)
open ShuffleLift (slot slot_ket)
open GridFlagAux (turn pack_turn)
open FourierSchur.Uniform (Instance params)
open scoped Classical
variable {n d q N : ℕ} {ε : ℝ}

theorem psCoset_forward (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε)
    (ψ : Word n d → ℂ) :
    ‖run (cosetFront n d q) (psCosetInput q ψ) - psCosetState q ψ‖ ≤ ε*‖psCosetInput q ψ‖ := by sorry

theorem psCoset_reverse (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε)
    (ψ : Word n d → ℂ) :
    ‖run (dagger (cosetFront n d q)) (psCosetState q ψ)-psCosetInput q ψ‖ ≤
      ε*‖psCosetState q ψ‖ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single physical height-restricted call in either direction -/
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

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

def psForwardAndInverse (n d : ℕ) (q a : ℕ) (C : Circuit (psSchurWidth n d q a))
    (ε : ℝ) :=
  CleanImplements C (Physical.Source n d) (Bridge.ideal n d) ε ∧
    ∀ ψ : Physical.Source n d, ‖ψ‖=1 →
      ‖run (dagger C) (clean (SchurCode.wires n d) (psSchurExtra n d q a) (Bridge.ideal n d ψ)) -
        clean (SchurCode.wires n d) (psSchurExtra n d q a) ψ.val‖≤ε

theorem psForwardAndInverse_ok (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10)
    (hf : psFixedCall d F (ε/3)) :
    psForwardAndInverse n d (6*⌈1/ε⌉₊) a (psSchur hn hd (6*⌈1/ε⌉₊) F) ε := by sorry

theorem psWiden_dagger (h : n≤N) (A : Circuit n) :
    dagger (widen h A) = widen h (dagger A) := by sorry

theorem psMiddle_dagger (d : ℕ) (c : Circuit (W n+a)) :
    dagger (cosetMiddle d c) = cosetMiddle d (dagger c) := by sorry

abbrev psStagePre (n d q a : ℕ) : Circuit (psSchurWidth n d q a) :=
  widen (joinerFront n d q a (psDecoderWidth n d q)) (cosetFront n d q)

abbrev psStageQuery (d q : ℕ) (F : Circuit (W n+a)) : Circuit (psSchurWidth n d q a) :=
  widen (joinerMiddle n d q a (psDecoderWidth n d q)) (cosetMiddle d F)

abbrev psStagePost (hn : 2≤n) (hd : 2≤d) (q a : ℕ) : Circuit (psSchurWidth n d q a) :=
  widen (joinerBack n d q a (psDecoderWidth n d q)) (dagger (psDecoder hn hd q))

def psSplit (hn : 2≤n) (hd : 2≤d) (q : ℕ) (F : Circuit (W n+a)) (A : Circuit N) :=
  HEq A (psStagePre n d q a ++ psStageQuery d q F ++ psStagePost hn hd q a) ∧
  HEq (dagger A) (dagger (psStagePost hn hd q a) ++ (psStageQuery d q (dagger F) ++ dagger (psStagePre n d q a)))

theorem psSplit_ok (hn : 2≤n) (hd : 2≤d) (q : ℕ) (F : Circuit (W n+a)) :
    psSplit hn hd q F (psSchur hn hd q F) := by sorry

theorem psSplit_transfer (hn : 2≤n) (hd : 2≤d) (q : ℕ) {A : Circuit N}
    (hw : N=psSchurWidth n d q a) (hh : HEq A (psSchur hn hd q F)) : psSplit hn hd q F A := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reading disjoint sorted-word sectors of the padded physical register -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation
open NandCompiler (ket join)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput)
open GateBounds (load Images qft)
open Tableaux (Word Perm SchurLabel FourierLabel SYT)
open Control (flat)
open ShuffleLift (slot slot_ket)
open GridFlagAux (turn pack_turn)
open FourierSchur.Uniform (Instance params)
open scoped Classical
variable {n d q N : ℕ} {ε : ℝ}

def psCosetAddress (n d N : ℕ) (p : Sorted n d × Images n) :=
  Reach.zeroFill N (join (packedMiddleLabel p.1) ((FourierCode.code n).input p.2))

def psCosetAddressMap (h : packedMiddleWidth n d ≤ N) : Sorted n d × Images n ↪ Bits N where
  toFun := psCosetAddress n d N
  inj' := by
    intro a b h₁
    obtain ⟨he,hf⟩ := COneCoherent.join_inj (fill_inj h h₁)
    exact Prod.ext (packedMiddleLabel_inj he) ((FourierCode.code n).input.injective hf)

def psCosetSlice (n d : ℕ) (v : Space N) (μ : Sorted n d) (i : Images n) :=
  v (psCosetAddress n d N (μ,i))

theorem psCosetState_load (q : ℕ) (ψ : Word n d → ℂ) :
    psCosetState q ψ = load (psCosetAddressMap (cosetFrontOut n d q))
      (fun p => SchurSlice.block ψ p.1 p.2) := by sorry

theorem psCosetSlice_eq (q : ℕ) (ψ : Word n d → ℂ) (μ : Sorted n d) :
    psCosetSlice n d (psCosetState q ψ) μ = SchurSlice.block ψ μ := by sorry

theorem psCosetSlice_bound (h : packedMiddleWidth n d ≤ N) (v : Space N) :
    (∑ μ : Sorted n d, ‖WithLp.toLp 2 (psCosetSlice n d v μ)‖^2) ≤ ‖v‖^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Programs, exact stage costs and action on the whole physical source -/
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

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

def psAction (n d : ℕ) (ε : ℝ) (C : Circuit N) :=
  ∃ h : SchurCode.wires n d ≤ N, ∀ ψ : Physical.Source n d, ‖ψ‖=1 →
    ‖run C (ReachPad h ψ.val) - ReachPad h (Bridge.ideal n d ψ)‖≤ε ∧
    ‖run (dagger C) (ReachPad h (Bridge.ideal n d ψ)) - ReachPad h ψ.val‖≤ε

theorem psAction_of {A : Circuit N} {C : Circuit (SchurCode.wires n d + w)}
    (hw : N=SchurCode.wires n d+w) (hh : HEq A C)
    (hc : CleanImplements C (Physical.Source n d) (Bridge.ideal n d) ε) :
    psAction n d ε A := by sorry

def psResult (hn : 2≤n) (hd : 2≤d) (q : ℕ) (ε cost : ℝ)
    (F : Circuit (W n+a)) (A : Circuit N) : Prop :=
  psSplit hn hd (6*q) F A ∧
  (psStageQuery d (6*q) F).length = F.length ∧
  (psStagePre n d (6*q) a).length + (psStagePost hn hd (6*q) a).length = psOutside hn hd (6*q) ∧
  A.length = F.length + psOutside hn hd (6*q) ∧
  (dagger A).length = F.length + psOutside hn hd (6*q) ∧
  (psOutside hn hd (6*q):ℝ) ≤ cost ∧ (N:ℝ) + psOutside hn hd (6*q) ≤ a + cost ∧
  psAction n d ε A

theorem psStageQuery_length (F : Circuit (W n+a)) (d q : ℕ) :
    (psStageQuery d q F).length = F.length := by sorry

theorem psOutside_eq (hn : 2≤n) (hd : 2≤d) (q a : ℕ) :
    (psStagePre n d q a).length + (psStagePost hn hd q a).length = psOutside hn hd q := by sorry

def psGenerated (U : ∀ x : Instance, Circuit (W x.1+B x)) :=
  Uniform params (psProgramWidth B) (psProgram U) ∧
  Uniform params (psProgramWidth B) (fun x => dagger (psProgram U x))

theorem psGenerated_of (hu : Uniform params (fun x => W x.1+B x) U) : psGenerated U := by sorry

theorem psProgram_result {cost : ℝ} (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10)
    (hc : psFixedCall d (U (n,d,3*⌈1/ε⌉₊)) (ε/3))
    (hcost : ((n*(bits d+1)*psWorkspaceFee (psClock n (6*⌈1/ε⌉₊)):ℕ):ℝ)≤cost) :
    psResult hn hd ⌈1/ε⌉₊ ε cost (U (n,d,3*⌈1/ε⌉₊)) (psProgram U (n,d,⌈1/ε⌉₊)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Spectrum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (2.6) and the inherited error of the prepared joint Fourier image -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation
open NandCompiler (ket join)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput)
open GateBounds (load Images qft)
open Tableaux (Word Perm SchurLabel FourierLabel SYT)
open Control (flat)
open ShuffleLift (slot slot_ket)
open GridFlagAux (turn pack_turn)
open FourierSchur.Uniform (Instance params)
open scoped Classical
variable {n d q N : ℕ} {ε : ℝ}

/-- The mathematical Fourier image on sorted-word sectors. The projection
discards any amplitude outside the clean input addresses of these sectors. -/
def psCosetFourier (n d : ℕ) (v : Space N) : Space (decodeSrcSpan n d) :=
  ∑ μ : Sorted n d, slot (turn (flat (digitLength n d) (W n))) (packedMiddleLabel μ)
    (load (FourierCode.code n).output (qft YoungForm.young (psCosetSlice n d v μ)))

theorem psCosetFourier_sub (n d : ℕ) (v u : Space N) :
    psCosetFourier n d (v-u) = psCosetFourier n d v-psCosetFourier n d u := by sorry

theorem psCosetFourier_bound (h : packedMiddleWidth n d ≤ N) (v : Space N) :
    ‖psCosetFourier n d v‖ ≤ ‖v‖ := by sorry

theorem psCosetFourier_image (q : ℕ) (ψ : Word n d → ℂ) :
    psCosetFourier n d (psCosetState q ψ) =
      packedMiddleAssemble n d (CosetJoint.image ψ) := by sorry

def psCosetSpectrum (ψ : Word n d → ℂ) :=
  ∑ l : SchurLabel n d, Canonical.transform ψ l •
    ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • ket (decodeSrcBit l T)

/-- Equation (2.6), including the sorted register, in the physical decoder layout. -/
theorem psCoset_equation_2_6 (q : ℕ) (ψ : Word n d → ℂ) :
    psCosetFourier n d (psCosetState q ψ) = psCosetSpectrum ψ := by sorry

theorem psCosetFourier_error (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε)
    (ψ : Word n d → ℂ) :
    ‖psCosetFourier n d (run (cosetFront n d q) (psCosetInput q ψ))-psCosetSpectrum ψ‖ ≤
      ε*‖psCosetInput q ψ‖ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Invocation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Relative uniform Schur compilation for arbitrary Fourier subprograms -/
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

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

def psFixedGuarantee (U : ∀ x : Instance, Circuit (W x.1+B x)) (K : ℝ) (s : ℕ) : Prop :=
  ∀ n d : ℕ, ∀ (hn : 2≤n) (hd : 2≤d) (ε : ℝ), 0<ε → ε≤1/10 →
    psResult hn hd ⌈1/ε⌉₊ ε (K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s)
      (U (n,d,3*⌈1/ε⌉₊)) (psProgram U (n,d,⌈1/ε⌉₊))

def psVariableGuarantee (U : ∀ x : Instance, Circuit (W x.1+B x)) (K : ℝ) (s : ℕ) : Prop :=
  ∀ n d : ℕ, ∀ (hn : 2≤n) (hd : 2≤d) (ε : ℝ), 0<ε → ε≤1/10 →
    pvResult hn hd ⌈1/ε⌉₊ ε (K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s)
      (U (n,d,3*⌈1/ε⌉₊)) (pvProgram U (n,d,⌈1/ε⌉₊))

/-- Uniform relative compilation also works with a family known only on fixed length,
with no promise for other lengths. -/
theorem psAlgorithm41 :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ (B : Instance → ℕ) (U : ∀ x : Instance, Circuit (W x.1+B x)),
        Uniform params (fun x => W x.1+B x) U →
        psGenerated U ∧
        ∀ n d : ℕ, ∀ (hn : 2≤n) (hd : 2≤d) (ε : ℝ), 0<ε → ε≤1/10 →
          psFixedCall d (U (n,d,3*⌈1/ε⌉₊)) (ε/3) →
          psResult hn hd ⌈1/ε⌉₊ ε (K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s)
            (U (n,d,3*⌈1/ε⌉₊)) (psProgram U (n,d,⌈1/ε⌉₊)) := by sorry

def psInvocations (U : ∀ x : Instance, Circuit (W x.1+B x)) :=
  ∀ n d : ℕ, 2≤n → 2≤d → ∀ ε : ℝ, 0<ε → ε≤1/10 →
    psFixedCall d (U (n,d,3*⌈1/ε⌉₊)) (ε/3) ∧ pvShort n d (U (n,d,3*⌈1/ε⌉₊)) (ε/3)

theorem psInvocations_of (ho : pvOracle U) : psInvocations U := by sorry

theorem psLemma31 (hu : Uniform params (fun x => W x.1+B x) U) (ho : pvOracle U) :
    psInvocations U ∧ psGenerated U ∧ pvGenerated U ∧
      (∃ s : ℕ, ∃ K : ℝ, 0<K ∧ psFixedGuarantee U K s) ∧
      (∃ r : ℕ, ∃ A : ℝ, 0<A ∧ psVariableGuarantee U A r) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Close
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Forward and adjoint action on all linear combinations of coset columns -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation
open NandCompiler (ket join)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput)
open GateBounds (load Images qft)
open Tableaux (Word Perm SchurLabel FourierLabel SYT)
open Control (flat)
open ShuffleLift (slot slot_ket)
open GridFlagAux (turn pack_turn)
open FourierSchur.Uniform (Instance params)
open scoped Classical
variable {n d q N : ℕ} {ε : ℝ}

def psCosetColumn (q : ℕ) (x : Word n d) := psCosetState q (Pi.single x 1)

theorem psCoset_columns (q : ℕ) (ψ : Word n d → ℂ) :
    (∑ x, ψ x • psCosetColumn q x) = psCosetState q ψ := by sorry

theorem psCoset_words (q : ℕ) (ψ : Word n d → ℂ) :
    (∑ x, ψ x • basisPad (cosetFrontWidth n d q) (SchurCode.input x)) = psCosetInput q ψ := by sorry

theorem psCoset_close (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε) :
    psClose (cosetFront n d q) (fun x : Word n d => basisPad _ (SchurCode.input x))
      (psCosetColumn q) ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Three One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1 and Algorithm 4.1 with explicit uniformly generated programs -/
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

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

/-- Both reductions use the same explicit binary-input height-restricted Fourier
family. At precision q = ⌈1/ε⌉ the invocation uses 3q and the exterior stages use
6q. The exact decompositions, clean actions, adjoints and auxiliary gate bounds
are in psResult and pvResult. -/
theorem lemma_3_1_generated :
    Uniform params (fun x => W x.1+psRootExtra x) psRoot ∧
    pvOracle psRoot ∧ psInvocations psRoot ∧ psGenerated psRoot ∧ pvGenerated psRoot ∧
      (∃ s : ℕ, ∃ K : ℝ, 0<K ∧ psFixedGuarantee psRoot K s) ∧
      (∃ r : ℕ, ∃ A : ℝ, 0<A ∧ psVariableGuarantee psRoot A r) := by sorry

theorem algorithm_4_1_generated :
    Uniform params (fun x => W x.1+psRootExtra x) psRoot ∧
    psInvocations psRoot ∧ psGenerated psRoot ∧
      (∃ s : ℕ, ∃ K : ℝ, 0<K ∧ psFixedGuarantee psRoot K s) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The binary instance machine and an explicit fifth-power logarithmic budget -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation
open NandCompiler (ket join)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput)
open GateBounds (load Images qft)
open Tableaux (Word Perm SchurLabel FourierLabel SYT)
open Control (flat)
open ShuffleLift (slot slot_ket)
open GridFlagAux (turn pack_turn)
open FourierSchur.Uniform (Instance params)
open scoped Classical
variable {n d q N : ℕ} {ε : ℝ}

def psCosetBody : psTripleBody cosetFrontWidth :=
  fun {n d} _ _ q => cosetFront n d q

abbrev psCosetProgram := psTriple cosetFrontWidth psCosetBody

theorem psCoset_uniform :
    Uniform params (psTripleWidth cosetFrontWidth) psCosetProgram := by sorry

theorem psCosetProgram_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (psCosetProgram (n,d,q)) (cosetFront n d (6*q)) := by sorry

theorem psCosetProgram_inverse (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (dagger (psCosetProgram (n,d,q))) (dagger (cosetFront n d (6*q))) := by sorry

/-- The constant charges both directions and the full physical width. -/
def psCosetConstant : ℝ := 978000000*psClockFactor^5

theorem psCosetConstant_pos : 0<psCosetConstant := by sorry

theorem psCoset_rate (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10) (hq : q=⌈1/ε⌉₊) :
    ((cosetFrontWidth n d (6*q)+(cosetFront n d (6*q)).length+
      (dagger (cosetFront n d (6*q))).length:ℕ):ℝ) ≤
      psCosetConstant*n*GateBounds.bits d*Real.log (n/ε)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A generated coset preparation for arbitrary input superpositions (Lemma 4.1) -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation
open NandCompiler (ket join)
open SchurSlice (Sorted W src dst)
open SchurBack (UnitInput)
open GateBounds (load Images qft)
open Tableaux (Word Perm SchurLabel FourierLabel SYT)
open Control (flat)
open ShuffleLift (slot slot_ket)
open GridFlagAux (turn pack_turn)
open FourierSchur.Uniform (Instance params)
open scoped Classical
variable {n d q N : ℕ} {ε : ℝ}

/-- Lemma 4.1, uniformly in the binary triple. Both machines are unconditional.
The width and the two gate lists share one budget. The joint state is the
sorted-word and permutation encoding from (2.5). Its mathematical Fourier
image satisfies (2.6), with the same relative accuracy on actual outputs. -/
theorem lemma_4_1_generated :
    Uniform params (psTripleWidth cosetFrontWidth) psCosetProgram ∧
    Uniform params (psTripleWidth cosetFrontWidth) (fun x => dagger (psCosetProgram x)) ∧
    0<psCosetConstant ∧
    ∀ (n d : ℕ) (ε : ℝ), 2≤n → 2≤d → 0<ε → ε≤1/10 →
      let q := ⌈1/ε⌉₊
      let C := cosetFront n d (6*q)
      HEq (psCosetProgram (n,d,q)) C ∧
      HEq (dagger (psCosetProgram (n,d,q))) (dagger C) ∧
      ((cosetFrontWidth n d (6*q)+C.length+(dagger C).length:ℕ):ℝ) ≤
        psCosetConstant*n*GateBounds.bits d*Real.log (n/ε)^5 ∧
      psClose C (fun x : Word n d => basisPad _ (SchurCode.input x)) (psCosetColumn (6*q)) ε ∧
      ∀ ψ : Word n d → ℂ,
        let u := psCosetInput (6*q) ψ
        let v := psCosetState (6*q) ψ
        ‖v‖ = ‖u‖ ∧
        ‖run C u-v‖ ≤ ε*‖u‖ ∧
        ‖run (dagger C) v-u‖ ≤ ε*‖v‖ ∧
        psCosetFourier n d v = psCosetSpectrum ψ ∧
        ‖psCosetFourier n d (run C u)-psCosetSpectrum ψ‖ ≤ ε*‖u‖ := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Sparse Chronology
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The repeated physical gate list equals the nested ordinal enumeration with the individual command labels of every repetition. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open DigitalPulse.Edge.Series.Tests.Factors
open Interlock.Packet (Times ClockInput)
variable {h : sparseDigit A C z} {o : sparseOuter A a₁ dual z}

def sparseOrdinal (A a : ℝ) (dual : Bool) (z h o j i : ℕ) :=
  ((h*All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))+o)*
    sparseRepeats A a z+j)*sparseCount z+i

theorem sparseOrdinal_fast {J I : ℕ → ℕ} (A a : ℝ) (dual : Bool)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) (hj : Fast J) (hi : Fast I) :
    Fast (fun x => sparseOrdinal A a dual (Z x) (H x) (O x) (J x) (I x)) := by sorry

theorem sparseOrdinal_trace (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (j : Fin (sparseRepeats A a₁ z)) (i : Fin (sparseCount z)) :
    let t := sparseOrdinal A a₁ dual z h.val o.val j.val i.val
    t < ClockLift.Series.steps A C a₁ dual z ∧
    ClockLift.Series.atTime A C a₁ dual (Fan.Request.input z) t = All.address h o i ∧
    ClockLift.Series.label A C a₁ dual (Fan.Request.input z) t = sparseChoice z i.val := by sorry

theorem sparseOrdinal_duration (θ : Times A C a₁ dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (j : Fin (sparseRepeats A a₁ z)) (i : Fin (sparseCount z)) :
    ClockLift.Series.duration A C a₁ dual (Fan.Request.input z) θ t
      (sparseOrdinal A a₁ dual z h.val o.val j.val i.val) =
      Select.take A C a₁ dual (Fan.Request.input z) t θ (All.address h o i) := by sorry

def sparseByLabel (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c+T c)) (z : ℕ)
    (i : Fin (sparseCount z)) (y : PulseChoice) : Circuit (sparseWidth A a T z) :=
  Basis.step (Fan.Request.limit z) (Fan.Request.exponent z) (ClockLift.Request.capacity z)
    (ClockLift.Request.rounds z) (Fan.Request.depth A a z) (T (Fan.Request.depth A a z))
    y (G (Fan.Request.depth A a z)) (Fan.Request.slots_pos z) i
    (Deploy.room (Device.cap z) (Fan.Request.depth A a z)) (Device.gates A a z)

theorem sparseSegment_chronology (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c+T c))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z) :
    sparseSegment A a₁ T G z =
      (List.finRange (sparseRepeats A a₁ z)).flatMap fun j =>
        (List.finRange (sparseCount z)).flatMap fun i =>
          sparseByLabel A a₁ T G z i (ClockLift.Series.label A C a₁ dual (Fan.Request.input z)
            (sparseOrdinal A a₁ dual z h.val o.val j.val i.val)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
