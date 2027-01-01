import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.Uniformity.PositiveFetchMap
import Reference.CircuitAssembly.CountControl
import Reference.Uniformity.GeneratedCircuits
import Reference.Uniformity.RefineLookup
import Reference.Uniformity.RefineSlotCircuit
import Reference.Uniformity.GridOffset
import Reference.Uniformity.RefinementMap

-- Small Uniform Chronology Positive Variable Middle Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvDecoderColumns_iff : pvDecoderColumns n d F ↔ JoinerColumns n (d+n) F := by sorry

abbrev pvSchurWidth (n d q b : ℕ) := pvWholeWidth n d (6*q) b (psDecoderWidth n (d+n) (6*q))

abbrev pvSchur (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) :
    Circuit (pvSchurWidth n d q b) :=
  pvWhole hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))

theorem pvSchurIn (n d q b : ℕ) : pvSourceSpan n d ≤ pvSchurWidth n d q b := by sorry

theorem pvSchurOut (hn : 2≤n) (d q b : ℕ) : pvDestSpan n d ≤ pvSchurWidth n d q b := by sorry

theorem pvSchur_bound_error (hq : 0<q) {δ ε : ℝ} (hc : δ≤ε/3) (he : 1/(q:ℝ) ≤ ε) :
    1/((6*q:ℕ):ℝ)+(δ+1/((6*q:ℕ):ℝ)) ≤ ε := by sorry

def pvShort (n d : ℕ) (c : Circuit (W n+b)) (δ : ℝ) :=
  ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
    ‖run c (clean _ b s) - clean _ b t‖ ≤ δ

theorem pvSchur_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    {c : Circuit (W n+b)} (hc : pvShort n d c δ) (hδ : 0≤δ) (hε : δ ≤ ε/3)
    (he : 1/(q:ℝ) ≤ ε) (a : VariableInput n d) :
    ‖run (pvWhole hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))) (ReachPad (pvWholeIn n d (6*q) b (psDecoderWidth n (d+n) (6*q))) (pvSource hd a)) -
      ReachPad (pvWholeOut hn d (6*q) b (psDecoderWidth n (d+n) (6*q))) (SchurPadBack.dst a)‖ ≤ ε := by sorry

theorem pvSchur_reverse [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    {c : Circuit (W n+b)} (hc : pvShort n d c δ) (hδ : 0≤δ) (hε : δ ≤ ε/3)
    (he : 1/(q:ℝ) ≤ ε) (a : VariableInput n d) :
    ‖run (dagger (pvWhole hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))))
        (ReachPad (pvWholeOut hn d (6*q) b (psDecoderWidth n (d+n) (6*q))) (SchurPadBack.dst a)) -
      ReachPad (pvWholeIn n d (6*q) b (psDecoderWidth n (d+n) (6*q))) (pvSource hd a)‖ ≤ ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coherence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    psClose U src dst ε := by sorry

theorem psClose_undo [Fintype α] {R : BlockFlow N} {U : Circuit N} {src dst : α → Space N}
    (h : R.Implements U ε) (hs : ∀ i, R.step (src i) (dst i)) :
    psClose (dagger U) dst src ε := by sorry

def psRead (N : ℕ) (l : SchurLabel n d) :=
  ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • basisPad N (decodeSrcBit l T)

theorem psPrepare_close (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε) :
    psClose (psPrepare hn hd q) (fun J : Tableau n d => basisPad _ (decodeData J))
      (psTailTarget (psPrepareWidth n d q)) ε := by sorry

theorem psDecoder_close (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε) :
    psClose (dagger (psDecoder hn hd q)) (psRead (n:=n) (d:=d) _)
      (fun l => basisPad _ (SchurCode.output l)) ε := by sorry

theorem psEpsilon (he : 0<ε) (hu : ε≤1/10) :
    0<6*⌈1/ε⌉₊ ∧ 1/((6*⌈1/ε⌉₊:ℕ):ℝ) ≤ ε/6 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvEnd_lower (n d b N : ℕ) : b+N ≤ pvEndWidth n d b N := by sorry

theorem pvWhole_cost (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    pvWholeWidth n d q b N + (pvWhole hn hd q c C).length ≤
      b+c.length + N+C.length +
      (163000000*cosetFrontScale n (d+n) q + 136000*n*bits d*(bits n+1)^3) := by sorry

theorem pvFront_rate (n d q : ℕ) :
    cosetFrontScale n (d+n) q ≤ 2*n*(digits d+1)*(digits n+digits q+1)^5 := by sorry

theorem pvLabel_rate (n d q : ℕ) :
    n*bits d*(bits n+1)^3 ≤ n*(digits d+1)*(digits n+digits q+1)^5 := by sorry

theorem pvCharges (n d q : ℕ) :
    163000000*cosetFrontScale n (d+n) q + 136000*n*bits d*(bits n+1)^3 ≤
      327000000*n*(digits d+1)*(digits n+digits q+1)^5 := by sorry

def pvCost (n d q : ℕ) :=
  327000000*n*(digits d+1)*(digits n+digits (6*q)+1)^5 +
  n*(digits (d+n)+1)*psDecoderFee (psClock n (6*q))

theorem pvSchur_cost (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) :
    pvSchurWidth n d q b + (pvSchur hn hd q c).length ≤ b+c.length+pvCost n d q := by sorry

theorem pvSchurWidth_lower (n d q b : ℕ) : b ≤ pvSchurWidth n d q b := by sorry

theorem pvSchur_length (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) :
    (pvSchur hn hd q c).length ≤ c.length+pvCost n d q := by sorry

theorem pvCost_real :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ ε : ℝ, 2≤n → 2≤d → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → (pvCost n d q:ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s := by sorry

theorem pvCost_binary :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, 2≤n → 2≤d → 10≤q →
      (pvCost n d q:ℝ) ≤ K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Four Two
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      n*(bits d+1)*(psPrepareFee (psClock n q)+psDecoderFee (psClock n q)) := by sorry

abbrev psBuildProgram := psTriple psPrepareWidth @psPrepare

def psReadProgram (x : Instance) := dagger (psTriple psDecoderWidth @psDecoder x)

theorem psReadProgram_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (psReadProgram (n,d,q)) (dagger (psDecoder hn hd (6*q))) := by sorry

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
        K*n*GateBounds.bits d*Real.log (n/ε)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun j => pvSchur (hn j) (hd j) (u j) (c j)) := by sorry

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvRepack {w : pvParameter → ℕ} {D : ∀ x, Circuit (w x)}
    (hD : Uniform parameters (fun j => w (pvOpen j)) (fun j => D (pvOpen j))) :
    Uniform params w D := by sorry

def pvOracleKey (x : pvParameter) : pvParameter := (max 2 x.1,max 2 x.2.1,3*max 10 x.2.2)

def pvProgramWidth (B : pvParameter → ℕ) (x : pvParameter) :=
  pvSchurWidth (max 2 x.1) (max 2 x.2.1) (max 10 x.2.2) (B (pvOracleKey x))

def pvProgram (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (x : pvParameter) :
    Circuit (pvProgramWidth B x) :=
  pvSchur (le_max_left 2 x.1) (le_max_left 2 x.2.1) (max 10 x.2.2) (U (pvOracleKey x))

theorem pvProgram_uniform (hU : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (pvProgramWidth B) (pvProgram U) := by sorry

theorem pvProgram_reverse_uniform (hU : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (pvProgramWidth B) (fun x => dagger (pvProgram U x)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Schur
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (psSchur hn hd q F).length = F.length+psOutside hn hd q := by sorry

theorem psSchur_print (hn : Fast n') (hd : Fast d') (hq : Fast t')
    (hn₀ : ∀ i, 2≤n' i) (hd₀ : ∀ i, 2≤d' i)
    {U : ∀ i, Circuit (W (n' i)+a' i)}
    (hu : Uniform parameters (fun i => W (n' i)+a' i) U) :
    Uniform parameters (fun i => psSchurWidth (n' i) (d' i) (t' i) (a' i))
      (fun i => psSchur (hn₀ i) (hd₀ i) (t' i) (U i)) := by sorry

def psRestricted (d : ℕ) (F : Circuit (W n+a)) (δ : ℝ) :=
  ∀ s t : Space (W n), (GateBounds.short Main.data n d).valid s t → ‖s‖=1 →
    ‖run F (clean _ a s)-clean _ a t‖≤δ

theorem psSchur_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (hf : psRestricted d F δ) (hδ : 0≤δ) :
    CleanImplements (psSchur hn hd q F) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+1/(q:ℝ)) := by sorry

theorem psSchur_full (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (hf : Krovi.Fourier n a F δ) :
    CleanImplements (psSchur hn hd q F) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+1/(q:ℝ)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Outside
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pvOutside hn hd q := by sorry

theorem pvSchur_exact (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) :
    (pvSchur hn hd q c).length = c.length + pvOutside hn hd q := by sorry

theorem pvOutside_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvOutside hn hd q ≤ pvCost n d q := by sorry

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvProgramWidth_eq (hn : 2≤n) (hd : 2≤d) (hq : 10≤q) (B : pvParameter → ℕ) :
    pvProgramWidth B (n,d,q) = pvSchurWidth n d q (B (n,d,3*q)) := by sorry

theorem pvProgram_eq (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    HEq (pvProgram U (n,d,q)) (pvSchur hn hd q (U (n,d,3*q))) := by sorry

theorem pvLength_eq {A : Circuit n} {B : Circuit m} (h : n=m) (h' : HEq A B) :
    A.length=B.length := by sorry

theorem pvProgram_length (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    (pvProgram U (n,d,q)).length = (U (n,d,3*q)).length + pvOutside hn hd q := by sorry

theorem pvProgram_cost (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    pvProgramWidth B (n,d,q) + (pvProgram U (n,d,q)).length ≤
      B (n,d,3*q)+(U (n,d,3*q)).length+pvCost n d q := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Call Domain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem psRestricted.fixed (hf : psRestricted d F δ) : psFixedCall d F δ := by sorry

end FourierSchur.SmallUniform

namespace FourierSchur.Krovi
open SmallUniform Model SchurSlice Tableaux
variable {n d a : ℕ} {δ : ℝ} {F : Circuit (SchurSlice.W n+a)}

theorem Fourier.fixed (hf : Krovi.Fourier n a F δ) :
    psFixedCall d F δ := by sorry

end FourierSchur.Krovi

end
end

-- Small Uniform Chronology Positive Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (fun z => w (callParse z)) (fun z => C (callParse z)) := by sorry

theorem psUnbinary {w : Instance → ℕ} {C : ∀ i, Circuit (w i)}
    (h : Uniform parameters (fun z => w (callParse z)) (fun z => C (callParse z))) :
    Uniform params w C := by sorry

def psOracleKey (x : Instance) : Instance := (max 2 x.1,max 2 x.2.1,3*x.2.2)

theorem psOracleKey_fast : Fast (fun z => callKey (psOracleKey (callParse z))) := by sorry

def psProgramWidth (B : Instance → ℕ) (x : Instance) :=
  psSchurWidth (max 2 x.1) (max 2 x.2.1) (6*x.2.2) (B (psOracleKey x))

def psProgram (U : ∀ x : Instance, Circuit (W x.1+B x)) (x : Instance) :
    Circuit (psProgramWidth B x) :=
  psSchur (le_max_left 2 x.1) (le_max_left 2 x.2.1) (6*x.2.2) (U (psOracleKey x))

theorem psProgram_uniform (h : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (psProgramWidth B) (psProgram U) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pvAction hn hd ε D := by sorry

theorem pvAssembleAction [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) {D : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (hx : ∀ a : VariableInput n d, ‖run D (ReachPad hi (pvSource hd a)) -
      ReachPad ho (SchurPadBack.dst a)‖ ≤ ε)
    (hy : ∀ a : VariableInput n d, ‖run (dagger D) (ReachPad ho (SchurPadBack.dst a)) -
      ReachPad hi (pvSource hd a)‖ ≤ ε) : pvAction hn hd ε D := by sorry

theorem pvSchur_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) {c : Circuit (W n+b)}
    (hc : pvShort n d c δ) (hδ : 0≤δ) (hε : δ≤ε/3) (he : 1/(q:ℝ)≤ε) :
    pvAction hn hd ε (pvSchur hn hd q c) := by sorry

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvProgram_action (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hc : pvShort n d (U (n,d,3*q)) δ) (hδ : 0≤δ) (hε : δ≤ε/3)
    (he : 1/(q:ℝ)≤ε) : pvAction hn hd ε (pvProgram U (n,d,q)) := by sorry

def pvOracle (U : ∀ x : pvParameter, Circuit (W x.1+B x)) : Prop :=
  ∀ n d q : ℕ, 2≤n → 2≤d → 10≤q → pvShort n d (U (n,d,q)) (1/(q:ℝ))

theorem pvThird (hq : 10≤q) (he : 1/(q:ℝ)≤ε) : 1/((3*q:ℕ):ℝ) ≤ ε/3 := by sorry

theorem pvProgram_run (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hU : pvOracle U) (he : 1/(q:ℝ)≤ε) :
    pvAction hn hd ε (pvProgram U (n,d,q)) := by sorry

theorem pvAccuracy (he : 0<ε) (he' : ε≤1/10) :
    10 ≤ ⌈1/ε⌉₊ ∧ 1/(⌈1/ε⌉₊:ℝ) ≤ ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Call Slices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      δ * ‖load (FourierCode.code n).input x‖ := by sorry

theorem psFixedCall.on_slice (hf : psFixedCall d F δ) (x : Word n d → ℂ) (μ : Sorted n d) :
    ‖run F (clean _ a (src x μ)) - clean _ a (dst x μ)‖ ≤ δ * ‖src x μ‖ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Short Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (compiled n C).length ≤ C.length + SignComplete.cost n := by sorry

theorem compiled_print {a : Instance → ℕ} {U : ∀ x : Instance, Circuit ((F x.1).wires+a x)}
    (h : Uniform params (fun x => (F x.1).wires+a x) U) :
    Uniform params (fun x => (F x.1).wires + extra x.1 (a x)) (fun x => compiled x.1 (U x)) := by sorry

theorem compiled_reverse_print {a : Instance → ℕ} {U : ∀ x : Instance, Circuit ((F x.1).wires+a x)}
    (h : Uniform params (fun x => (F x.1).wires+a x) U) :
    Uniform params (fun x => (F x.1).wires + extra x.1 (a x)) (fun x => dagger (compiled x.1 (U x))) := by sorry

theorem compiled_action (C : Circuit ((F n).wires+a))
    (h : ∀ u v : Space (F n).wires, (narrow Main.data n w).valid u v → ‖u‖ = 1 →
      ‖run C (clean (F n).wires a u) - clean (F n).wires a v‖ ≤ ε) :
    ∀ u v : Space (F n).wires, (short Main.data n w).valid u v → ‖u‖ = 1 →
      ‖run (compiled n C) (clean (F n).wires (extra n a) u) - clean (F n).wires (extra n a) v‖ ≤ ε := by sorry

theorem compiled_inverse (C : Circuit ((F n).wires+a))
    (h : ∀ u v : Space (F n).wires, (narrow Main.data n w).valid u v → ‖u‖ = 1 →
      ‖run C (clean (F n).wires a u) - clean (F n).wires a v‖ ≤ ε) :
    ∀ u v : Space (F n).wires, (short Main.data n w).valid u v → ‖u‖ = 1 →
      ‖run (dagger (compiled n C)) (clean (F n).wires (extra n a) v) - clean (F n).wires (extra n a) u‖ ≤ ε := by sorry

end FourierSchur.MainShort

end
end

-- Small Uniform Chronology Positive Program Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HEq (psProgram U (n,d,q)) (psSchur hn hd (6*q) (U (n,d,3*q))) := by sorry

theorem psProgramWidth_eq (hn : 2≤n) (hd : 2≤d) (B : Instance → ℕ) (q : ℕ) :
    psProgramWidth B (n,d,q) = psSchurWidth n d (6*q) (B (n,d,3*q)) := by sorry

theorem psProgram_length (hn : 2≤n) (hd : 2≤d) (U : ∀ x : Instance, Circuit (W x.1+B x)) (q : ℕ) :
    (psProgram U (n,d,q)).length = (U (n,d,3*q)).length+psOutside hn hd (6*q) := by sorry

def psOutsideFee (L : ℕ) := 163000000*L^5 + psDecoderFee L

theorem psOutsideFee_poly : IsPolynomial psOutsideFee := by sorry

theorem psOutside_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    psOutside hn hd q ≤ n*(bits d+1)*psOutsideFee (psClock n q) := by sorry

end FourierSchur.SmallUniform

end
end
