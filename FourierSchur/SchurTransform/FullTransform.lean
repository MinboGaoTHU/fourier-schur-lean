import FourierSchur.SchurTransform.SmallAlphabet
import FourierSchur.Uniformity.PositiveVariableMiddlePrepare
import FourierSchur.Uniformity.PositiveVariableMiddleSplit
import FourierSchur.PulseCircuits.WireSparseAddress

-- Small Uniform Chronology Positive Least Error
section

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
    2*((↑(4*L:ℕ):ℝ)*(5*(n:ℝ)*scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ ε := by
  let L := psLeast (psThreshold n ε)
  let X := (2:ℝ)^L
  have hsize : 32*((n:ℝ)/ε) ≤ X := by
    rw [← mul_div_assoc]
    exact psLeast_size n ε
  have hx : 2 ≤ X := by
    unfold X L
    exact_mod_cast (show 2 ≤ 32*n by omega).trans (psLeast_capacity n he hu)
  have hx' : 1 ≤ X := by linarith
  have hp : 0 < X := by linarith
  have hl : (L:ℝ) ≤ X := by
    unfold X
    exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hu : (L:ℝ) ≤ X^4 := hl.trans (le_self_pow₀ hx' (by decide))
  have hb : 41*((n:ℝ)/ε) ≤ X^2 := by
    calc
      _ ≤ 64*((n:ℝ)/ε) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2*(32*((n:ℝ)/ε)) := by ring
      _ ≤ X*X := mul_le_mul hx hsize (by positivity) hp.le
      _ = X^2 := (sq X).symm

  have hv : (40*(L:ℝ)+X^4)*((n:ℝ)/ε) ≤ X^6 := by
    calc
      _ ≤ (41*X^4)*((n:ℝ)/ε) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = X^4*(41*((n:ℝ)/ε)) := by ring
      _ ≤ X^4*X^2 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = X^6 := by ring
  change 2*((↑(4*L:ℕ):ℝ)*(5*(n:ℝ)*(X⁻¹^6)))+(n:ℝ)/X^2 ≤ ε
  push_cast
  rw [inv_pow]
  field_simp at hv ⊢
  nlinarith only [hv]

theorem psLeast_fee (n : ℕ) (ε : ℝ) : psPrepareFee (psLeast (psThreshold n ε)) ≤
    psPrepareFee (psClock n (6*⌈1/ε⌉₊)) := by
  obtain ⟨P,hP⟩ := psPrepareFee_poly
  rw [←hP,←hP]
  exact SmallCost.eval_mono P (psLeast_dominated n ε)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive At
section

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
    (psFinalFlow n d L).Implements (psBuildAt hn hd L) (psBuildError n L) := by
  have hw := psFinalSpace_fit n d L
  have hs := scale_pos L
  exact psFinal_ok hn hd L (psKeysProgram_close_five hn d L false hw hl)
    (psKeysProgram_close_five hn d L true hw hl) (by positivity)

theorem psBuildAt_close (hn : 2≤n) (hd : 2≤d) (hl : 32*n≤2^L) :
    psClose (psBuildAt hn hd L) (fun J : Tableau n d => basisPad _ (decodeData J))
      (psTailTarget (psFinalWidth n d L)) (psBuildError n L) :=
  psClose_of_step (psBuildAt_ok hn hd hl) (psFinalFlow_step L)

theorem psBuildAt_print (hn : Fast n') (hd : Fast d') (hl : Small L')
    (hn₀ : ∀ i, 2≤n' i) (hd₀ : ∀ i, 2≤d' i) :
    Uniform parameters (fun i => psFinalWidth (n' i) (d' i) (L' i))
      (fun i => psBuildAt (hn₀ i) (hd₀ i) (L' i)) := by
  have hw := psFinalSpace_fast hn hd hl.binary
  exact psFinal_print hn hd hl.binary hn₀ hd₀
    (psKeysProgram_print hn hd hl hw false hn₀ (fun i => psFinalSpace_fit _ _ _))
    (psKeysProgram_print hn hd hl hw true hn₀ (fun i => psFinalSpace_fit _ _ _))

theorem psBuildAt_bound (hn : 2≤n) (hd : 2≤d) (hl : 32*n≤2^L) :
    psFinalWidth n d L + (psBuildAt hn hd L).length ≤ n*(bits d+1)*psPrepareFee L := by
  have hw := psFinalSpace_fit n d L
  have hp := psKeysProgram_cost hn d L false hw hl
  have hq := psKeysProgram_cost hn d L true hw hl
  have hx := psFinal_cost hn hd L (psKeysProgram hn d L false hw)
    (psKeysProgram hn d L true hw) hl
  refine hx.trans ((Nat.add_le_add_right (Nat.add_le_add hp hq) _).trans_eq ?_)
  rw [psPrepareFee,Nat.mul_add (n*(bits d+1)),Nat.mul_add (n*(bits d+1))]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Minimal
section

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

theorem psMinimal_uniform : Uniform params psMinimalWidth psMinimal := by
  have hn : Fast (fun z => (callParse z).1) := TMPair.unpair.fst
  have hd : Fast (fun z => (callParse z).2.1) := TMPair.unpair.fst.comp TMPair.unpair.snd
  have hq : Fast (fun z => (callParse z).2.2) := TMPair.unpair.snd.comp TMPair.unpair.snd
  apply psUnbinary
  exact psBuildAt_print (max_fast (fast_const 2) hn) (max_fast (fast_const 2) hd)
    (psLeast_small hq) (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)

theorem psMinimal_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (psMinimal (n,d,q)) (psBuildAt hn hd (psLeast q)) := by
  have h : ∀ u v (hu : 2≤u) (hv : 2≤v), u=n → v=d →
      HEq (psBuildAt hu hv (psLeast q)) (psBuildAt hn hd (psLeast q)) := by
    rintro u v hu hv rfl rfl
    rfl
  exact h _ _ (le_max_left 2 n) (le_max_left 2 d) (max_eq_right hn) (max_eq_right hd)

def psMinimalRequest (x : Instance) : Instance := (x.1,x.2.1,32*x.1*x.2.2)

theorem psMinimalRequest_fast : Fast (fun z => callKey (psMinimalRequest (callParse z))) :=
  fast_two (f:=Nat.pair) TMPair.pair TMPair.unpair.fst
    (fast_two (f:=Nat.pair) TMPair.pair (TMPair.unpair.fst.comp TMPair.unpair.snd)
      (nprod (nprod (fast_const 32) TMPair.unpair.fst) (TMPair.unpair.snd.comp TMPair.unpair.snd)))

def psReciprocalWidth (x : Instance) := psMinimalWidth (psMinimalRequest x)
def psReciprocal (x : Instance) : Circuit (psReciprocalWidth x) := psMinimal (psMinimalRequest x)

theorem psReciprocal_uniform : Uniform params psReciprocalWidth psReciprocal :=
  uniform_call_map psMinimal_uniform psMinimalRequest psMinimalRequest_fast

theorem psReciprocal_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (psReciprocal (n,d,q)) (psBuildAt hn hd (psExactClock n q)) :=
  psMinimal_eq hn hd (32*n*q)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Algorithm
section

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
      ((psFinalWidth n d L+A.length:ℕ):ℝ) ≤ K*n*GateBounds.bits d*Real.log (n/ε)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_schur_rate psPrepareFee_poly
  refine ⟨psMinimal_uniform,TMAdjoint.uniform_dagger psMinimal_uniform,s,K,hK,?_⟩
  intro n d ε hn hd he hu q L A
  have hl := psLeast_capacity n he hu
  have hb := (psBuildAt_bound hn hd hl).trans (Nat.mul_le_mul_left _ (psLeast_fee n ε))
  exact ⟨psLeast_minimum n ε,psMinimal_eq hn hd q,psBuildAt_close hn hd hl,
    psLeast_error hn he hu,(Nat.cast_le.mpr hb).trans (h n d _ ε hn hd he hu rfl)⟩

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
      ((psFinalWidth n d L+A.length:ℕ):ℝ) ≤ K*n*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_schur_binary psPrepareFee_poly
  refine ⟨psReciprocal_uniform,TMAdjoint.uniform_dagger psReciprocal_uniform,s,K,hK,?_⟩
  intro n d q hn hd hq L A
  have hq₀ : 0<q := by omega
  have hl := psExactClock_capacity n hq₀
  have hf : psPrepareFee (psExactClock n q) ≤ psPrepareFee (psClock n (6*q)) := by
    obtain ⟨P,hP⟩ := psPrepareFee_poly
    rw [←hP,←hP]
    exact SmallCost.eval_mono P (psExactClock_dominated n q)
  have hb := (psBuildAt_bound hn hd hl).trans (Nat.mul_le_mul_left _ hf)
  exact ⟨psExactClock_least n q,psReciprocal_eq hn hd q,psBuildAt_close hn hd hl,
    psExactClock_error hn hq₀,(Nat.cast_le.mpr hb).trans (h n d q hn hd hq)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset State
section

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
    ‖psCosetInput q ψ‖ = ‖load (SchurCode.code n d).input ψ‖ :=
  LinearIsometry.norm_map _ _

theorem psCosetInput_smul (q : ℕ) (ψ : Word n d → ℂ) (c : ℂ) :
    psCosetInput q (c • ψ) = c • psCosetInput q ψ := by
  exact (congrArg (ReachPad (cosetFrontIn n d q))
    (Physical.load_smul (SchurCode.code n d).input c ψ)).trans (map_smul _ _ _)

theorem psCosetState_smul (q : ℕ) (ψ : Word n d → ℂ) (c : ℂ) :
    psCosetState q (c • ψ) = c • psCosetState q ψ := by
  simp only [psCosetState,Coset.fullJ,Coset.J,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,smul_smul]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun g _ =>
    congrArg (fun z : ℂ => z • basisPad (cosetFrontWidth n d q) (cosetRecord μ g)) (mul_left_comm _ _ _)

theorem psCosetState_unit (q : ℕ) (a : UnitInput n d) :
    psCosetState q a.val = ReachPad (cosetFrontOut n d q) (packedMiddleInput a) := by
  simp only [psCosetState,packedMiddleInput,map_sum,map_smul,basisPad_eq (cosetFrontOut n d q)]
  rfl

theorem psCosetState_norm (q : ℕ) (ψ : Word n d → ℂ) :
    ‖psCosetState q ψ‖ = ‖psCosetInput q ψ‖ := by
  let e := turn (flat (digitLength n d) (W n))
  have hs : psCosetState q ψ =
      ReachPad (cosetFrontOut n d q) (∑ μ, slot e (packedMiddleLabel μ) (src ψ μ)) := by
    simp only [e,psCosetState,src,map_sum,map_smul,slot_ket,pack_turn,
      basisPad_eq (cosetFrontOut n d q)]
    rfl
  rw [hs,LinearIsometry.norm_map,psCosetInput_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [packedMiddleBlocks,SchurSlice.norm_sq]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Estimate
section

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
    ‖run (cosetFront n d q) (psCosetInput q ψ) - psCosetState q ψ‖ ≤ ε*‖psCosetInput q ψ‖ := by
  by_cases hz : ‖psCosetInput q ψ‖ = 0
  · have ha := norm_eq_zero.mp hz
    have hb := norm_eq_zero.mp ((psCosetState_norm q ψ).trans hz)
    rw [ha,hb,map_zero,sub_zero,norm_zero,mul_zero]
  let r := ‖psCosetInput q ψ‖
  have hr : 0<r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  let c : ℂ := (r:ℂ)⁻¹
  have hc : ‖c‖ = r⁻¹ := by
    rw [show c = (r:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have ht : ‖load (SchurCode.code n d).input (c • ψ)‖ = 1 := by
    rw [← psCosetInput_norm q,psCosetInput_smul,norm_smul,hc]
    exact inv_mul_cancel₀ hr.ne'
  have hu := (cosetFront_run hn hd hq ⟨c • ψ,ht⟩).trans he
  rw [← psCosetState_unit] at hu
  change ‖run (cosetFront n d q) (psCosetInput q (c • ψ)) - psCosetState q (c • ψ)‖ ≤ ε at hu
  rw [psCosetInput_smul,psCosetState_smul,map_smul,← smul_sub,norm_smul,hc,← div_eq_inv_mul] at hu
  exact (div_le_iff₀ hr).mp hu

theorem psCoset_reverse (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε)
    (ψ : Word n d → ℂ) :
    ‖run (dagger (cosetFront n d q)) (psCosetState q ψ)-psCosetInput q ψ‖ ≤
      ε*‖psCosetState q ψ‖ := by
  rw [run_dagger,← (run (cosetFront n d q)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev,psCosetState_norm]
  exact psCoset_forward hn hd hq he ψ

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Split
section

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
    psForwardAndInverse n d (6*⌈1/ε⌉₊) a (psSchur hn hd (6*⌈1/ε⌉₊) F) ε := by
  obtain ⟨hq,hx⟩ := psEpsilon he hu
  have hy : 1/((6*⌈1/ε⌉₊:ℕ):ℝ)+ε/3+1/((6*⌈1/ε⌉₊:ℕ):ℝ) ≤ ε := by linarith
  have hz := psSchur_fixed hn hd hq hf (by positivity)
  exact ⟨fun x hx => (hz x hx).trans hy,fun x hx => (hz.reverse x hx).trans hy⟩

theorem psWiden_dagger (h : n≤N) (A : Circuit n) :
    dagger (widen h A) = widen h (dagger A) := by
  simp only [widen,place,dagger,← List.map_reverse,List.map_map]
  rfl

theorem psMiddle_dagger (d : ℕ) (c : Circuit (W n+a)) :
    dagger (cosetMiddle d c) = cosetMiddle d (dagger c) := by
  simp only [cosetMiddle,carry,place,dagger,← List.map_reverse,List.map_map]
  rfl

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
    psSplit hn hd q F (psSchur hn hd q F) := by
  refine ⟨HEq.rfl,heq_of_eq ?_⟩
  change dagger (psStagePre n d q a ++ psStageQuery d q F ++ psStagePost hn hd q a) = _
  rw [pvDagger_append,pvDagger_append,psStageQuery,psWiden_dagger _ (cosetMiddle d F),psMiddle_dagger]

theorem psSplit_transfer (hn : 2≤n) (hd : 2≤d) (q : ℕ) {A : Circuit N}
    (hw : N=psSchurWidth n d q a) (hh : HEq A (psSchur hn hd q F)) : psSplit hn hd q F A := by
  subst N
  rw [eq_of_heq hh]
  exact psSplit_ok hn hd q F

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Blocks
section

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
      (fun p => SchurSlice.block ψ p.1 p.2) := by
  rw [SignPost.load_eq,Fintype.sum_prod_type,psCosetState]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Fintype.sum_sigma,Finset.sum_eq_single (Fin.last n)]
  · simp only [SchurSlice.block,SchurSlice.slice,dite_true]
    rfl
  · intro i _ hi
    simp [SchurSlice.block,SchurSlice.slice,hi]
  · simp

theorem psCosetSlice_eq (q : ℕ) (ψ : Word n d → ℂ) (μ : Sorted n d) :
    psCosetSlice n d (psCosetState q ψ) μ = SchurSlice.block ψ μ := by
  rw [psCosetState_load]
  funext i
  exact SchurCode.load_on_code (psCosetAddressMap (cosetFrontOut n d q))
    (fun p => SchurSlice.block ψ p.1 p.2) (μ,i)

theorem psCosetSlice_bound (h : packedMiddleWidth n d ≤ N) (v : Space N) :
    (∑ μ : Sorted n d, ‖WithLp.toLp 2 (psCosetSlice n d v μ)‖^2) ≤ ‖v‖^2 := by
  have hh := Finset.sum_le_univ_sum_of_nonneg
    (s:=Finset.univ.map (psCosetAddressMap h)) (fun i => sq_nonneg ‖v i‖)
  rw [Finset.sum_map,Fintype.sum_prod_type] at hh
  simp only [EuclideanSpace.norm_sq_eq]
  exact hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Result
section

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
    psAction n d ε A := by
  subst N
  rw [eq_of_heq hh]
  refine ⟨Nat.le_add_right (SchurCode.wires n d) w,fun x hx => ?_⟩
  rw [ReachPad_add]
  exact ⟨hc x hx,hc.reverse x hx⟩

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
    (psStageQuery d q F).length = F.length :=
  (widen_length (joinerMiddle n d q a (psDecoderWidth n d q)) (cosetMiddle d F)).trans (cosetMiddle_length d F)

theorem psOutside_eq (hn : 2≤n) (hd : 2≤d) (q a : ℕ) :
    (psStagePre n d q a).length + (psStagePost hn hd q a).length = psOutside hn hd q := by
  rw [psStagePre,psStagePost,widen_length,widen_length,dagger_cost]
  rfl

def psGenerated (U : ∀ x : Instance, Circuit (W x.1+B x)) :=
  Uniform params (psProgramWidth B) (psProgram U) ∧
  Uniform params (psProgramWidth B) (fun x => dagger (psProgram U x))

theorem psGenerated_of (hu : Uniform params (fun x => W x.1+B x) U) : psGenerated U :=
  ⟨psProgram_uniform hu,TMAdjoint.uniform_dagger (psProgram_uniform hu)⟩

theorem psProgram_result {cost : ℝ} (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10)
    (hc : psFixedCall d (U (n,d,3*⌈1/ε⌉₊)) (ε/3))
    (hcost : ((n*(bits d+1)*psWorkspaceFee (psClock n (6*⌈1/ε⌉₊)):ℕ):ℝ)≤cost) :
    psResult hn hd ⌈1/ε⌉₊ ε cost (U (n,d,3*⌈1/ε⌉₊)) (psProgram U (n,d,⌈1/ε⌉₊)) := by
  let q := ⌈1/ε⌉₊
  have hw := psProgramWidth_eq hn hd B q
  have hh := psProgram_eq hn hd U q
  have h₁ := psProgram_length hn hd U q
  have h₂ := (dagger_cost _).trans h₁
  have h₃ := (Nat.cast_le.mpr (psOutside_scale hn hd (6*q))).trans hcost
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr (psCapacity hn hd (6*q) (B (n,d,3*q)))
  rw [←hw,Nat.cast_add,Nat.cast_add (B (n,d,3*q))] at h₄
  have h₅ := h₄.trans (add_le_add_right hcost _)
  have h₆ := psAction_of (w:=psSchurExtra n d (6*q) (B (n,d,3*q))) hw hh (psForwardAndInverse_ok hn hd he hu hc).1
  exact ⟨psSplit_transfer hn hd (6*q) hw hh,psStageQuery_length (U (n,d,3*q)) d (6*q),psOutside_eq hn hd (6*q) (B (n,d,3*q)),h₁,h₂,h₃,h₅,h₆⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Spectrum
section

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
    psCosetFourier n d (v-u) = psCosetFourier n d v-psCosetFourier n d u := by
  unfold psCosetFourier
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [← map_sub]
  apply congrArg
  simp only [SignPost.load_eq,qft,psCosetSlice,PiLp.sub_apply,mul_sub,Finset.sum_sub_distrib,
    sub_smul]

theorem psCosetFourier_bound (h : packedMiddleWidth n d ≤ N) (v : Space N) :
    ‖psCosetFourier n d v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold psCosetFourier
  rw [packedMiddleBlocks]
  simp only [Coherent.load_norm,Coherent.qft_norm]
  exact psCosetSlice_bound h v

theorem psCosetFourier_image (q : ℕ) (ψ : Word n d → ℂ) :
    psCosetFourier n d (psCosetState q ψ) =
      packedMiddleAssemble n d (CosetJoint.image ψ) := by
  simp only [psCosetFourier,psCosetSlice_eq,SchurSlice.block_qft,SchurSlice.slice_load,
    map_sum,map_smul,slot_ket,pack_turn]
  rfl

def psCosetSpectrum (ψ : Word n d → ℂ) :=
  ∑ l : SchurLabel n d, Canonical.transform ψ l •
    ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) • ket (decodeSrcBit l T)

/-- Equation (2.6), including the sorted register, in the physical decoder layout. -/
theorem psCoset_equation_2_6 (q : ℕ) (ψ : Word n d → ℂ) :
    psCosetFourier n d (psCosetState q ψ) = psCosetSpectrum ψ := by
  rw [psCosetFourier_image,CosetJoint.equation_2_6,map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul,packedMiddleColumn]

theorem psCosetFourier_error (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε)
    (ψ : Word n d → ℂ) :
    ‖psCosetFourier n d (run (cosetFront n d q) (psCosetInput q ψ))-psCosetSpectrum ψ‖ ≤
      ε*‖psCosetInput q ψ‖ := by
  rw [← psCoset_equation_2_6 q,← psCosetFourier_sub]
  exact (psCosetFourier_bound (cosetFrontOut n d q) _).trans (psCoset_forward hn hd hq he ψ)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Invocation
section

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
            (U (n,d,3*⌈1/ε⌉₊)) (psProgram U (n,d,⌈1/ε⌉₊)) := by
  obtain ⟨s,K,hK,h⟩ := psClock_schur_rate psWorkspaceFee_poly
  exact ⟨s,K,hK,fun B U hu => ⟨psGenerated_of hu,fun n d hn hd ε he he' hf =>
    psProgram_result hn hd he he' hf (h n d _ ε hn hd he he' rfl)⟩⟩

def psInvocations (U : ∀ x : Instance, Circuit (W x.1+B x)) :=
  ∀ n d : ℕ, 2≤n → 2≤d → ∀ ε : ℝ, 0<ε → ε≤1/10 →
    psFixedCall d (U (n,d,3*⌈1/ε⌉₊)) (ε/3) ∧ pvShort n d (U (n,d,3*⌈1/ε⌉₊)) (ε/3)

theorem psInvocations_of (ho : pvOracle U) : psInvocations U := by
  intro n d hn hd ε he hu
  obtain ⟨hq,hε⟩ := pvAccuracy he hu
  have hc : psRestricted d (U (n,d,3*⌈1/ε⌉₊)) (1/((3*⌈1/ε⌉₊:ℕ):ℝ)) :=
    ho n d _ hn hd (by omega)
  have hc' := hc.mono (pvThird hq hε)
  exact ⟨hc'.fixed,hc'.variable⟩

theorem psLemma31 (hu : Uniform params (fun x => W x.1+B x) U) (ho : pvOracle U) :
    psInvocations U ∧ psGenerated U ∧ pvGenerated U ∧
      (∃ s : ℕ, ∃ K : ℝ, 0<K ∧ psFixedGuarantee U K s) ∧
      (∃ r : ℕ, ∃ A : ℝ, 0<A ∧ psVariableGuarantee U A r) := by
  obtain ⟨s,K,hK,h⟩ := psAlgorithm41
  obtain ⟨hf,he⟩ := h B U hu
  obtain ⟨r,A,hA,h'⟩ := pvLemma31
  obtain ⟨hv,he'⟩ := h' B U hu ho
  have hi := psInvocations_of ho
  exact ⟨hi,hf,hv,⟨s,K,hK,fun n d hn hd ε hp hb =>
    he n d hn hd ε hp hb (hi n d hn hd ε hp hb).1⟩,⟨r,A,hA,he'⟩⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Close
section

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
    (∑ x, ψ x • psCosetColumn q x) = psCosetState q ψ := by
  simp only [psCosetColumn,psCosetState,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (Coset.recover μ g).val]
  · simp only [Coset.fullJ,Coset.J,Pi.single_eq_same,one_mul,smul_smul,mul_comm]
  · intro x _ hx
    simp [Coset.fullJ,Coset.J,Pi.single_eq_of_ne (Ne.symm hx)]
  · simp

theorem psCoset_words (q : ℕ) (ψ : Word n d → ℂ) :
    (∑ x, ψ x • basisPad (cosetFrontWidth n d q) (SchurCode.input x)) = psCosetInput q ψ := by
  have he := congrArg (ReachPad (cosetFrontIn n d q)) (SignPost.load_eq (SchurCode.code n d).input ψ)
  simp only [basisPad_eq (cosetFrontIn n d q),← map_smul,← map_sum]
  exact he.symm

theorem psCoset_close (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤ε) :
    psClose (cosetFront n d q) (fun x : Word n d => basisPad _ (SchurCode.input x))
      (psCosetColumn q) ε := by
  intro ψ
  dsimp only
  rw [psCoset_words,psCoset_columns]
  exact ⟨psCoset_forward hn hd hq he ψ,psCoset_reverse hn hd hq he ψ⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Three One
section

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
      (∃ r : ℕ, ∃ A : ℝ, 0<A ∧ psVariableGuarantee psRoot A r) :=
  ⟨psRoot_uniform,psRoot_oracle,psLemma31 psRoot_uniform psRoot_oracle⟩

theorem algorithm_4_1_generated :
    Uniform params (fun x => W x.1+psRootExtra x) psRoot ∧
    psInvocations psRoot ∧ psGenerated psRoot ∧
      (∃ s : ℕ, ∃ K : ℝ, 0<K ∧ psFixedGuarantee psRoot K s) := by
  obtain ⟨h,_,h₁,h₂,_,h₃,_⟩ := lemma_3_1_generated
  exact ⟨h,h₁,h₂,h₃⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset Program
section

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
    Uniform params (psTripleWidth cosetFrontWidth) psCosetProgram :=
  psTriple_uniform _ psCosetBody
    (fun {_ _ _} hf hg hh hn hd => cosetFront_print hf hg hh hn hd)

theorem psCosetProgram_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (psCosetProgram (n,d,q)) (cosetFront n d (6*q)) :=
  psTriple_eq _ psCosetBody hn hd q

theorem psCosetProgram_inverse (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    HEq (dagger (psCosetProgram (n,d,q))) (dagger (cosetFront n d (6*q))) := by
  have hu : ∀ {m k : ℕ} (A : Circuit m) (B : Circuit k),
      m=k → HEq A B → HEq (dagger A) (dagger B) := by
    rintro m k A B rfl h
    obtain rfl := eq_of_heq h
    rfl
  exact hu _ _ (by simp only [psTripleWidth,max_eq_right hn,max_eq_right hd])
    (psCosetProgram_eq hn hd q)

/-- The constant charges both directions and the full physical width. -/
def psCosetConstant : ℝ := 978000000*psClockFactor^5

theorem psCosetConstant_pos : 0<psCosetConstant := by
  have hh := psClockFactor_pos
  unfold psCosetConstant
  positivity

theorem psCoset_rate (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10) (hq : q=⌈1/ε⌉₊) :
    ((cosetFrontWidth n d (6*q)+(cosetFront n d (6*q)).length+
      (dagger (cosetFront n d (6*q))).length:ℕ):ℝ) ≤
      psCosetConstant*n*GateBounds.bits d*Real.log (n/ε)^5 := by
  have hp : ((163000000*(psClock n (6*q))^5:ℕ):ℝ) ≤
      163000000*(psClockFactor*Real.log (n/ε))^5 := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (psClock_log hn he hu hq) 5) (by positivity)
  have hb := (Nat.cast_le (α:=ℝ) |>.mpr (psFront_budget hn hd (6*q))).trans
    (psClock_cost_real hd hp)
  rw [dagger_cost]
  have hh (x y : ℕ) : ((x+y+y:ℕ):ℝ) ≤ 2*((x+y:ℕ):ℝ) := by
    exact_mod_cast (by omega : x+y+y ≤ 2*(x+y))
  refine ((hh _ _).trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2))).trans_eq ?_
  unfold psCosetConstant
  ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coset
section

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
        ‖psCosetFourier n d (run C u)-psCosetSpectrum ψ‖ ≤ ε*‖u‖ := by
  refine ⟨psCoset_uniform,TMAdjoint.uniform_dagger psCoset_uniform,psCosetConstant_pos,?_⟩
  intro n d ε hn hd he hu q C
  obtain ⟨hq,hε⟩ := psEpsilon he hu
  have hs := hε.trans (by linarith : ε/6≤ε)
  exact ⟨psCosetProgram_eq hn hd q,psCosetProgram_inverse hn hd q,psCoset_rate hn hd he hu rfl,
    psCoset_close hn hd hq hs,fun ψ => ⟨psCosetState_norm _ ψ,psCoset_forward hn hd hq hs ψ,
    psCoset_reverse hn hd hq hs ψ,psCoset_equation_2_6 _ ψ,psCosetFourier_error hn hd hq hs ψ⟩⟩

end FourierSchur.SmallUniform

end
end

-- Pulse Slot Wire Sparse Chronology
section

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
    Fast (fun x => sparseOrdinal A a dual (Z x) (H x) (O x) (J x) (I x)) :=
  fadd (fmul (fadd (fmul (fadd (fmul hh ((ActiveKeys.outer_fast A a dual).comp hz)) ho)
    ((sparseRepeats_fast A a).comp hz)) hj) (sparseCount_fast.comp hz)) hi

theorem sparseOrdinal_trace (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (j : Fin (sparseRepeats A a₁ z)) (i : Fin (sparseCount z)) :
    let t := sparseOrdinal A a₁ dual z h.val o.val j.val i.val
    t < ClockLift.Series.steps A C a₁ dual z ∧
    ClockLift.Series.atTime A C a₁ dual (Fan.Request.input z) t = All.address h o i ∧
    ClockLift.Series.label A C a₁ dual (Fan.Request.input z) t = sparseChoice z i.val := by
  intro t
  have hn := ClockLift.Series.numbered (A:=A) (a:=a₁) (C:=C) (dual:=dual)
    (x:=Fan.Request.input z) h o j i
  have he : ClockLift.Series.atTime A C a₁ dual (Fan.Request.input z) t = All.address h o i := hn.2
  refine ⟨hn.1,he,?_⟩
  rw [ClockLift.Series.label,he]
  exact ClockLift.Series.pick_eq (A:=A) (a:=a₁) (C:=C) (dual:=dual)
    (x:=Fan.Request.input z) h o i

theorem sparseOrdinal_duration (θ : Times A C a₁ dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (j : Fin (sparseRepeats A a₁ z)) (i : Fin (sparseCount z)) :
    ClockLift.Series.duration A C a₁ dual (Fan.Request.input z) θ t
      (sparseOrdinal A a₁ dual z h.val o.val j.val i.val) =
      Select.take A C a₁ dual (Fan.Request.input z) t θ (All.address h o i) := by
  rw [ClockLift.Series.duration, (sparseOrdinal_trace h o j i).2.1]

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
            (sparseOrdinal A a₁ dual z h.val o.val j.val i.val)) := by
  have he : sparseSegment A a₁ T G z =
      (List.finRange (sparseRepeats A a₁ z)).flatMap (fun _ => sparseSeries A a₁ T G z) := by
    simp only [sparseSegment,List.flatMap_def,List.map_const',List.length_finRange]
  rw [he]
  apply List.flatMap_congr
  intro j _
  unfold sparseSeries Basis.series
  apply List.flatMap_congr
  intro i _
  rw [(sparseOrdinal_trace h o j i).2.2]
  rfl

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
