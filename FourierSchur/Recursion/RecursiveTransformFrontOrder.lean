import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.Recursion.Twin
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.Foundations.PulseOperations
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.Hecke.InitialState
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.RepresentationTheory.UnitaryBranching

-- Recursive Transform Front Order
section

/-! The length register stays fixed. On both sides of the rectangular
coset calculation the spectator is read as a packed word, independently
of the active length and of the branch of the Schur superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveTransform.Front
open Model
open InteractionLayerNext.Slot (stack rowOrder row_bits)
open InteractionLayerNext.Order (wordSize wordOrder)
open RectRegisters (A B W)
open PulseRoutePlace (transport transport_ket)
open SchurFront (VariableInput variableWord variableFrame zeroWord)
open SchurVariable (onImages padKey)
open RectFJ (contents)
open NandCompiler (ket join left right bits_ext join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open Tableaux (Word)
variable {n d v m a b : ℕ}

abbrev span (n d : ℕ) := Nat.clog 2 (n+1) + (n * Nat.clog 2 (d+n) + W n)

def target (n d : ℕ) : Fin (span n d) ≃ Fin (B n d) :=
  stack (Equiv.refl _) (stack (rowOrder (Fin (d+n)) n) (Equiv.refl _))

theorem stack_join (f : Fin n ≃ Fin m) (g : Fin a ≃ Fin b) (x : Bits m) (y : Bits b) :
    join x y ∘ stack f g = join (x ∘ f) (y ∘ g) := by
  apply bits_ext
  · intro i
    have e : stack f g (left _ _ i) = left _ _ (f i) := by
      rw [stack,Control.flat,left,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,e,join_left,join_left]
    rfl
  · intro i
    have e : stack f g (right _ _ i) = right _ _ (g i) := by
      rw [stack,Control.flat,right,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,e,join_right,join_right]
    rfl

theorem packed (x : Word n d) :
    code x ∘ rowOrder (Fin d) n = code (Packed.mk x) := by
  rw [row_bits]
  apply (GridTensorCore.read (OriginalAlphabet.Hot.rows n (width (Fin d)))).injective
  rw [Equiv.apply_symm_apply]
  funext i j
  exact (SchurCode.pack_bit (fun i => code (x i)) i j).symm

def source (hd : 2 ≤ d) (a : VariableInput n d) : Space (wordSize n d) :=
  ∑ k, ∑ x, a.val k x • ket (join (code k) (code (Packed.mk (zeroWord hd k x))))

theorem word (hd : 2 ≤ d) (k : Fin (n+1)) (x : Word k.val d) :
    variableWord hd k x ∘ wordOrder n d =
      join (code k) (code (Packed.mk (zeroWord hd k x))) := by
  erw [variableWord,wordOrder,stack_join,packed]
  rfl

theorem source_eq (hd : 2 ≤ d) (z : RectFJ.UnitVec n d v) :
    transport (wordOrder n d).symm (∑ i, z.val i • RectRegisters.src hd i) =
      source hd (RectFJ.input z) := by
  rw [RectFJ.expand_src]
  simp only [source,RectFJ.input,map_sum,map_smul,transport_ket,Equiv.symm_symm,word]
  rfl

def framed (a : VariableInput n d) : Space (span n d) :=
  ∑ k : Fin (n+1), ∑ μ : SchurVariableSlice.Sorted k d, ∑ g : Tableaux.Perm k.val,
    Coset.fullJ (a.val k) μ g •
      ket (join (code k) (join (code (Packed.mk (padKey n d k μ)))
        ((FourierCode.code n).input ⟨k,g⟩)))

theorem frame (k : Fin (n+1)) (μ : SchurVariableSlice.Sorted k d) (g : Tableaux.Perm k.val) :
    variableFrame k (contents n d k μ) g ∘ target n d =
      join (code k) (join (code (Packed.mk (padKey n d k μ)))
        ((FourierCode.code n).input ⟨k,g⟩)) := by
  rw [variableFrame,target,stack_join,stack_join,packed]
  rfl

theorem target_eq (a : VariableInput n d) :
    transport (target n d).symm (onImages (contents n d) a) = framed a := by
  simp only [framed,onImages,map_sum,map_smul,transport_ket,Equiv.symm_symm,frame]

end FourierSchur.RecursiveTransform.Front

end
end

-- Recursive Transform Front Wires
section

/-! Explicit, costed bridges between logical indexing and packed
indexing. Physical generators use packed rows throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveTransform.Front
open Model SmallUniform
open RecursiveCompiler.Direct.Explicit (Link Wiring Box)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open InteractionLayerNext (chain chain_length)
open InteractionLayerNext.Order (wordOrder wordSize wordSize_eq)
open RectRegisters (A B)
variable {n d v m : ℕ}

def taps (e : Fin n ≃ Fin m) (i : ℕ) : ℕ :=
  if hi : i < m then (e.symm ⟨i,hi⟩).val else 0

theorem safe (e : Fin n ≃ Fin m) : Accepts (n+2) m (taps e) := by
  intro i hi
  rw [taps,dif_pos hi]
  exact (e.symm ⟨i,hi⟩).isLt.trans_le (Nat.le_add_right _ _)

theorem send (e : Fin n ≃ Fin m) (a : Bits n) :
    (tapRule (safe e)).Maps a (a ∘ e.symm) := by
  intro v h _ i
  change v (taps e i.val) = a (e.symm i)
  rw [taps,dif_pos i.isLt]
  simpa only [Nat.zero_add] using h (e.symm i)

def board (e : Fin n ≃ Fin m) (hn : 0 < n) (hm : 0 < m) : Box :=
  ⟨n+m+2+1,wireBridge (tapRule (safe e)) (tapRule (safe e.symm)) hn hm (Nat.lt_succ_self _)⟩

theorem board_cost (e : Fin n ≃ Fin m) (hn : 0 < n) (hm : 0 < m) :
    (board e hn hm).2.length ≤ 48+n+2*m :=
  (wireBridge_fee (tapRule (safe e)) (tapRule (safe e.symm)) hn hm (Nat.lt_succ_self _)).2

theorem board_run (e : Fin n ≃ Fin m) (hn : 0 < n) (hm : 0 < m)
    (a : n ≤ (board e hn hm).1) (b : m ≤ (board e hn hm).1) (x : Space n) :
    run (board e hn hm).2 (ReachPad a x) = ReachPad b (transport e x) := by
  have h (z : Bits n) : run (board e hn hm).2 (ReachPad a (ket z)) =
      ReachPad b (transport e (ket z)) := by
    rw [transport_ket]
    refine wireBridge_run hn hm (Nat.lt_succ_self _) a b (send e z) ?_
    have hr := send e.symm (z ∘ e.symm)
    have eq : (z ∘ e.symm) ∘ e.symm.symm = z := by funext i; simp
    rw [eq] at hr
    exact hr
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,h]

theorem routed {X : Type} (e : Fin n ≃ Fin m) (hn : 0 < n) (hm : 0 < m)
    (x : X → Space n) (y : X → Space m) (h : ∀ i, transport e (x i) = y i) :
    Link (board e hn hm) x y 0 := by
  have a : n ≤ n+m+2+1 := by omega
  have b : m ≤ n+m+2+1 := by omega
  refine ⟨a,b,?_⟩
  intro i
  erw [board_run e hn hm a b,h,sub_self,norm_zero]

theorem restore (e : Fin n ≃ Fin m) (x : Space m) :
    transport e (transport e.symm x) = x := by
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,transport_ket,Equiv.symm_symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun z => x i • ket z) (by funext j; simp)

theorem spane (n d : ℕ) : span n d = B n d := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (target n d)

theorem positive (hn : 2 ≤ n) (d : ℕ) : 0 < wordSize n d ∧ 0 < span n d := by
  have h : 0 < Nat.clog 2 (n+1) := Nat.clog_pos (by decide) (by omega)
  exact ⟨Nat.add_pos_left h _,Nat.add_pos_left h _⟩

def incoming (hn : 2 ≤ n) (d : ℕ) :=
  board (wordOrder n d).symm ((positive hn d).1.trans_eq (wordSize_eq n d)) (positive hn d).1

def outgoing (hn : 2 ≤ n) (d : ℕ) :=
  board (target n d) (positive hn d).2 ((positive hn d).2.trans_eq (spane n d))

def wrapped (hn : 2 ≤ n) (d : ℕ) (c : Box) : Box :=
  chain (chain (incoming hn d) c) (outgoing hn d)

theorem fee (hn : 2 ≤ n) (d : ℕ) (c : Box) :
    (wrapped hn d c).2.length ≤ 96+3*(wordSize n d + span n d)+c.2.length := by
  have a := board_cost (wordOrder n d).symm ((positive hn d).1.trans_eq (wordSize_eq n d))
    (positive hn d).1
  have b := board_cost (target n d) (positive hn d).2
    ((positive hn d).2.trans_eq (spane n d))
  rw [wrapped,chain_length,chain_length,incoming,outgoing]
  have h := wordSize_eq n d
  have t := spane n d
  omega

def Physical (c : Box) (n d : ℕ) (hd : 2 ≤ d) (δ : ℝ) :=
  Link c (source (n:=n) hd) framed δ

theorem logical (hn : 2 ≤ n) {hd : 2 ≤ d} {c : Box} {δ : ℝ} (v : ℕ)
    (hc : Physical c n d hd δ) : Wiring (wrapped hn d c) n d v hd δ := by
  have a : Link (incoming hn d)
      (fun z : RectFJ.UnitVec n d v => ∑ i, z.val i • RectRegisters.src hd i)
      (fun z => source hd (RectFJ.input z)) 0 :=
    routed _ _ _ _ _ (source_eq hd)
  have b : Link (outgoing hn d) (fun z : RectFJ.UnitVec n d v => framed (RectFJ.input z))
      (fun z => SchurVariable.onImages (RectFJ.contents n d) (RectFJ.input z)) 0 := by
    refine routed _ _ _ _ _ ?_
    intro z
    rw [← target_eq,restore]
  obtain ⟨hi,ho,h⟩ := hc
  have t : Link c (fun z : RectFJ.UnitVec n d v => source hd (RectFJ.input z))
      (fun z => framed (RectFJ.input z)) δ := ⟨hi,ho,fun z => h (RectFJ.input z)⟩
  have e := (a.seq t).seq b
  rw [zero_add,add_zero] at e
  exact e

end FourierSchur.RecursiveTransform.Front

end
end

-- Schur Comparison
section

/-! # Appendix J: the composed circuit with the replacement Fourier block

We keep the sharper cost of the exterior circuits and the positive
isometry. The last estimate is useful in the large-alphabet range of J.1.
The small-alphabet argument still requires a different construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.Krovi
open Model GateBounds Control SchurSlice SchurMiddle

theorem composed_cost {A K x L : ℝ} {s t : ℕ}
    (ha : 0 < A) (hk : 0 < K) (hx : 1 ≤ x) (hl : 1 ≤ L) :
    A*x^2*Real.sqrt x*L^s + K*x*L^t ≤ (A+K)*x^2*Real.sqrt x*L^(s+t) := by
  have h₁ : L^s ≤ L^(s+t) := pow_le_pow_right₀ hl (Nat.le_add_right ..)
  have h₂ : L^t ≤ L^(s+t) := pow_le_pow_right₀ hl (Nat.le_add_left ..)
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hq : 0 < L := zero_lt_one.trans_le hl
  have hs : x ≤ x^2*Real.sqrt x :=
    (le_self_pow₀ hx (by decide : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr hx))
  calc
    _ ≤ A*x^2*Real.sqrt x*L^(s+t) + K*(x^2*Real.sqrt x)*L^(s+t) := by gcongr
    _ = _ := by ring

theorem replacement_schur {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ),
      2 ≤ n → 2 ≤ d → (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      ∃ b, ∃ D : Circuit (B n d+b),
        CleanImplements D (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
        Accurate n d b D ε ∧
        (D.length:ℝ) ≤ K*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^s ∧
        (D.length:ℝ) ≤ K*(n:ℝ)^3*Real.log (n/ε)^s := by
  obtain ⟨A,K,ha,hk,s,t,f⟩ := lemma_J_2 hc
  refine ⟨A+K,by positivity,s+t,?_⟩
  intro n d ε hn hd hdn he hu
  obtain ⟨_,a,C,_,hC,b,r,e,u,v,huv,hl,hclean,hacc,h₃,_⟩ := f n d ε hn hd hdn he hu
  refine ⟨b,u ++ place e (place (frame n d a) C) ++ v,hclean,hacc,?_,h₃⟩
  rw [hl,show u.length+C.length+v.length = C.length+(u.length+v.length) by omega,Nat.cast_add]
  exact (add_le_add hC huv).trans (composed_cost ha hk
    (by exact_mod_cast (by omega : 1 ≤ n)) (logarithm hn he hu).1)

theorem large_alphabet_bound {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ),
      2 ≤ n → 2 ≤ d → (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      (n:ℝ)*Real.sqrt n ≤ ((min n d:ℕ):ℝ)^4 →
      ∃ b, ∃ D : Circuit (B n d+b),
        CleanImplements D (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
        Accurate n d b D ε ∧
        (D.length:ℝ) ≤ K*n*((min n d:ℕ):ℝ)^4*Real.log (n/ε)^s := by
  obtain ⟨K,hk,s,f⟩ := replacement_schur hc
  refine ⟨K,hk,s,?_⟩
  intro n d ε hn hd hdn he hu hr
  obtain ⟨b,D,hclean,hacc,hc',_⟩ := f n d ε hn hd hdn he hu
  have hL := (logarithm hn he hu).1
  refine ⟨b,D,hclean,hacc,hc'.trans ?_⟩
  calc
    _ = K*n*((n:ℝ)*Real.sqrt n)*Real.log (n/ε)^s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity))
      (pow_nonneg (zero_le_one.trans hL) _)

end FourierSchur.Krovi

end
end

-- Small Uniform Chronology Comparison Request
section

/-! # Binary requests for the single Fourier block of the corrected Krovi circuit -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

open Control SchurSlice SchurMiddle
open Krovi (OneCall Fourier Accurate linear_overhead logarithm)

def comparisonKey (q : ℕ) := directRequest (Nat.pair q.unpair.1 (6*q.unpair.2))
def comparisonWidth (q : ℕ) := frameWidth (degree (comparisonKey q)) (comparisonKey q)
def comparisonQFT (q : ℕ) : Circuit (comparisonWidth q) := fixedPacket (comparisonKey q)

theorem comparisonKey_fast : Fast comparisonKey :=
  directRequest_fast.comp (fast_two (f:=Nat.pair) TMPair.pair TMPair.unpair.fst
    (nprod (fast_const 6) TMPair.unpair.snd))

theorem comparisonKey_eq (n : ℕ) (ht : 10≤t) :
    comparisonKey (Nat.pair n t) = request n (SmallQFT.accuracy (reciprocal t/6)) := by
  have he : reciprocal (6*t) = reciprocal t/6 := by
    simp [reciprocal,div_eq_mul_inv,mul_comm]
  simp only [comparisonKey,Nat.unpair_pair]
  rw [directRequest_eq n (by omega : 0<6*t),he]

theorem comparisonQFT_print : Uniform parameters comparisonWidth comparisonQFT :=
  uniform_reindex fixedPacket_print comparisonKey_fast

theorem comparisonQFT_uniform :
    Fast comparisonWidth ∧ Uniform parameters comparisonWidth comparisonQFT ∧
    Uniform parameters comparisonWidth (fun q => dagger (comparisonQFT q)) ∧
    ∃ A : ℝ, 0<A ∧ ∃ s : ℕ, ∀ (n t : ℕ) (hn : 2≤n), 10≤t →
      let q := Nat.pair n t
      let i := comparisonKey q
      HEq (comparisonQFT q) (fullPacket hn i) ∧
      Fourier n (frameExtra n i) (fullPacket hn i) (reciprocal t/6) ∧
      ((fullPacket hn i).length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*Real.log (n/reciprocal t)^s := by
  obtain ⟨hw,_,_,C,hC,s,h⟩ := fixedPacket_uniform
  refine ⟨hw.comp comparisonKey_fast,comparisonQFT_print,
    TMAdjoint.uniform_dagger comparisonQFT_print,C,hC,s,?_⟩
  intro n t hn ht
  have ht' : (10:ℝ)≤t := by exact_mod_cast ht
  have hd : 0<reciprocal t := by unfold reciprocal; positivity
  have hu : reciprocal t ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) ht'
  have hp := h n _ hn hd hu
  dsimp only at hp ⊢
  rw [← comparisonKey_eq n ht] at hp
  exact hp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Comparison Join
section

/-! # The composed cubic and quartic estimates use one uniformly generated Fourier block -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

open Control SchurSlice SchurMiddle
open Krovi (OneCall Fourier Accurate linear_overhead logarithm)

theorem lemma_J_2_generated_call {β : ℝ} (hβ : 0<β) :
    Uniform parameters (fun q => frameWidth (degree q) q) fixedPacket ∧
    Uniform parameters (fun q => frameWidth (degree q) q) (fun q => dagger (fixedPacket q)) ∧
    ∃ A K : ℝ, 0<A ∧ 0<K ∧ ∃ s t : ℕ, ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n),
      2≤d → (d:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
      let L := Real.log (n/ε)
      let i := request n (SmallQFT.accuracy (ε/6))
      let a := frameExtra n i
      let C := fullPacket hn i
      HEq (fixedPacket i) C ∧ Fourier n a C (ε/6) ∧
      (C.length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*L^s ∧
      ∃ b r, ∃ e : Model.Layout (Krovi.B n d+b) (SchurMiddle.S n d+(W n+a)) r,
      ∃ u v : Circuit (Krovi.B n d+b), ((u.length+v.length:ℕ):ℝ) ≤ K*n*L^t ∧
        let D := u ++ Control.place e (Control.place (Krovi.frame n d a) C) ++ v
        D.length = u.length+C.length+v.length ∧
        CleanImplements D (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
        Accurate n d b D ε ∧
        (D.length:ℝ) ≤ (A+K)*(n:ℝ)^2*Real.sqrt n*L^(s+t) ∧
        (D.length:ℝ) ≤ (A+K)*(n:ℝ)^3*L^(s+t) ∧
        (D.length:ℝ) ≤ (A+K)*(n:ℝ)^4*L^(s+t) := by
  obtain ⟨_,hp,hi,A,hA,s,h⟩ := fixedPacket_uniform
  obtain ⟨t,K,hK,hu⟩ := linear_overhead hβ
  refine ⟨hp,hi,A,K,hA,hK,s,t,?_⟩
  intro n d ε hn hd hdn he he' L i a C
  obtain ⟨h₀,h₁,h₂⟩ := h n ε hn he he'
  have hC : (C.length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*L^s := h₂
  obtain ⟨b,r,e,u,v,huv,ok⟩ := hu n d ε hn hd hdn he he' a
  obtain ⟨hl,hclean,hacc⟩ := ok C h₁
  refine ⟨h₀,h₁,hC,b,r,e,u,v,huv,hl,hclean,hacc,?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL := (logarithm hn he he').1
  have j := Krovi.join_bounds (s:=s) (t:=t) hA hK hn' hL
  rw [hl,show u.length+C.length+v.length = C.length+(u.length+v.length) by omega,Nat.cast_add]
  have hf := add_le_add hC huv
  exact ⟨hf.trans (Krovi.composed_cost hA hK hn' hL),hf.trans j.1,(hf.trans j.1).trans j.2⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Comparison Codec
section

/-! # Uniform quadratic image-list conversion with positive phases and clean inverse -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

def codecConstant := SmallConvert.K*5^3
theorem codecConstant_pos : 0 < codecConstant := by
  have h := SmallConvert.K_pos
  unfold codecConstant
  positivity

theorem conversion_log (hn : 2≤n) :
    (((n+2)*rowCost n : ℕ):ℝ) ≤ codecConstant*(n:ℝ)^2*Real.log n ^3 := by
  have hx : (2:ℝ)≤n := by exact_mod_cast hn
  have h := conversion hn (show (0:ℝ)<1/10 by norm_num) le_rfl
  have h₀ := (Krovi.logarithm hn (show (0:ℝ)<1/10 by norm_num) le_rfl).1
  have h₁ : (10:ℝ) ≤ (n:ℝ)^4 :=
    (by norm_num : (10:ℝ)≤(2:ℝ)^4).trans (pow_le_pow_left₀ (by norm_num) hx _)
  have h₂ : (n:ℝ)/(1/10) ≤ (n:ℝ)^5 := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right h₁ (show 0≤(n:ℝ) by positivity)]
  have h₃ := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow] at h₃
  have hK := K_pos
  exact h.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans h₀) h₃ 3) (by positivity)).trans_eq
      (by unfold codecConstant; push_cast; ring))

theorem image_conversion :
    Fast peelRoom ∧ Uniform parameters peelRoom peel ∧
    Uniform parameters peelRoom (fun q => dagger (peel q)) ∧
    ∀ q : ℕ, let n := degree q
      ((peel q).length:ℝ) ≤ codecConstant*(n:ℝ)^2*Real.log n^3 ∧
      ((dagger (peel q)).length:ℝ) ≤ codecConstant*(n:ℝ)^2*Real.log n^3 ∧
      ∀ g : Perm n, let x := basisPad (peelRoom q) (imageBits (bits n) g)
                    let y := basisPad (peelRoom q) (SmallDigits.digits n g)
                    run (peel q) x = y ∧ run (dagger (peel q)) y = x := by
  refine ⟨peelRoom_fast,peel_print,TMAdjoint.uniform_dagger peel_print,?_⟩
  intro q n
  have he : ((peel q).length:ℝ) ≤ codecConstant*(n:ℝ)^2*Real.log n^3 :=
    (Nat.cast_le.mpr ((peel_fee q).trans (Nat.mul_le_mul_right _ (Nat.le_add_right n 2)))).trans
      (conversion_log (degree_ge q))
  exact ⟨he,by rw [dagger_cost]; exact he,fun g => ⟨peel_run q g,undo_action (peel_run q g)⟩⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Comparison Record
section

/-! # Uniform exact conversion from arbitrary valid record lengths to paths and image lists -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

theorem record_log (hn : 2≤n) :
    (rowCost n:ℝ) ≤ codecConstant*(n:ℝ)*Real.log n ^3 := by
  have he := conversion_log hn
  have hv : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hv
  have hz : ((n*rowCost n:ℕ):ℝ) ≤ codecConstant*(n:ℝ)^2*Real.log n ^3 :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))).trans he
  rw [Nat.cast_mul] at hz
  exact hz.trans_eq (by ring)

theorem record_print (hl : Fast l) (he : Fast e) (hk : ∀ q, 2≤e q) (h : ∀ q, e q≤l q) :
    Fast (fun q => frameRoom (l q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => inputCodec (hk q) (h q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => dagger (inputCodec (hk q) (h q))) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => labelCodec (hk q) (h q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => dagger (labelCodec (hk q) (h q))) :=
  ⟨frameRoom_fast.comp hl,inputCodec_print hl he hk h,
    TMAdjoint.uniform_dagger (inputCodec_print hl he hk h),labelCodec_print hl he hk h,
    TMAdjoint.uniform_dagger (labelCodec_print hl he hk h)⟩

theorem record_conversion (hk : 2≤k) (h : k≤n) :
    ((inputCodec hk h).length:ℝ) ≤ codecConstant*(n:ℝ)*Real.log n^3 ∧
    ((labelCodec hk h).length:ℝ) ≤ codecConstant*(n:ℝ)*Real.log n^3 ∧
    (∀ g : Perm k,
      let x := ReachPad frameBound (ket (records h (imageCols g)))
      let y := ReachPad ((imageFits h).trans frameBound) (ket (imageBits (bits k) g))
      run (inputCodec hk h) x = y ∧ run (dagger (inputCodec hk h)) y = x) ∧
    (∀ L : FourierLabel k,
      let x := ReachPad frameBound (ket (records h (FourierCode.coords L)))
      let y := ReachPad ((labelFits h).trans frameBound) (ket (code (label L)))
      run (labelCodec hk h) x = y ∧ run (dagger (labelCodec hk h)) y = x) := by
  have hh := record_log (hk.trans h)
  exact ⟨(Nat.cast_le.mpr (inputCodec_fee hk h)).trans hh,
    (Nat.cast_le.mpr (labelCodec_fee hk h)).trans hh,
    fun g => ⟨inputCodec_run hk h g,undo_action (inputCodec_run hk h g)⟩,
    fun L => ⟨labelCodec_run hk h L,undo_action (labelCodec_run hk h L)⟩⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Sequence
section

/-! # Prefix partitions and entry-ordered rows in the comparison convention -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

def rowVal (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0
def colVal (xs : List ℕ) (i : ℕ) := pathCount xs i (rowVal xs i)
def entryVal (xs : List ℕ) (w i : ℕ) := field w (colVal xs i) (rowVal xs i)
def partitionVal (xs : List ℕ) (R j : ℕ) := pathCount xs (j/R+1) (j%R)

def RowsValid (xs : List ℕ) (n R w : ℕ) :=
  xs.length = n ∧ (∀ i<n, rowVal xs i < R) ∧ R ≤ n ∧ n < 2^w

theorem rowVal_eq (hi : j<xs.length) : rowVal xs j=xs[j] := by
  simp [rowVal,hi]

theorem count_step (hi : j<xs.length) (r : ℕ) :
    pathCount xs (j+1) r = pathCount xs j r + if rowVal xs j = r then 1 else 0 :=
  by rw [rowVal_eq hi]; exact prefix_difference xs hi r

theorem count_zero (xs : List ℕ) (r : ℕ) : pathCount xs 0 r = 0 := by
  simp [pathCount]

theorem count_cap (xs : List ℕ) (j r : ℕ) : pathCount xs j r ≤ xs.length :=
  (List.length_filter_le _ _).trans (by rw [List.length_take];exact min_le_right _ _)

theorem RowsValid.bound (h : RowsValid xs n R w) (j r : ℕ) :
    pathCount xs j r < 2^w :=
  (count_cap xs j r).trans_lt (h.1.trans_lt h.2.2.2)

theorem RowsValid.row (h : RowsValid xs n R w) (hj : j<n) : rowVal xs j < 2^w :=
  (h.2.1 j hj).trans_le h.2.2.1 |>.trans h.2.2.2

theorem RowsValid.pos (h : RowsValid xs n R w) (hn : 0<n) : 0<R :=
  Nat.zero_lt_of_lt (h.2.1 0 hn)

theorem partitionVal_at (hs : 0<R) (i : ℕ) (hr : j<R) :
    partitionVal xs R (j+R*i) = pathCount xs (i+1) j := by
  rw [partitionVal,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hr,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Increment
section

/-! # Bounded binary increment at the one occupied row of a new prefix -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

def lowFlag (z a i : ℕ) := if i=0 then a else z
def stepCountCost (w : ℕ) := exactCost w+sumFee w
def stepCountRows (n z w r : ℕ) (X Y : ℕ → ℕ) :=
  concatAt (exactCost w) (exactRows n w X (fixedWord z r) (z+1))
    (sumRows (n+exactCost w) Y (lowFlag z (exactAddr n w)))
def stepCountOut (n w : ℕ) := sumWord (n+exactCost w)

theorem lowFlag_safe (hz : z<n) (ha : a<n) (w : ℕ) : Accepts n w (lowFlag z a) := by
  intro i _
  unfold lowFlag
  split <;> assumption

theorem lowFlag_run (hz : FixedPair v z) (a w : ℕ) :
    Encodes v w (lowFlag z a) (if v a then 1 else 0) := by
  intro i hi
  by_cases h : i=0
  · subst i
    cases hu : v a <;> simp [lowFlag,hu]
  · have hu := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1 ≤ i)
    rw [lowFlag,if_neg h,hz.1,Nat.testBit_lt_two_pow (by split <;> omega)]

theorem stepCount_safe (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (r : ℕ) :
    Live n (stepCountCost w) (stepCountRows n z w r X Y) :=
  concat_safe (exact_safe hx ((fixedWord_safe z r w).weaken hz) (by omega))
    (sum_safe (hy.weaken (Nat.le_add_right _ _)) (lowFlag_safe (by omega) (exact_before n w) w))

theorem stepCount_before (n w : ℕ) : Accepts (n+stepCountCost w) w (stepCountOut n w) := by
  rw [stepCountCost,← Nat.add_assoc]
  exact sum_before _ _

theorem stores_value {x : ℕ} (hx : x<2^w) (he : Encodes v w X x) :
    Stores v X (BitVec.ofNat w x) := by
  rw [stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  exact he

theorem sum_value {x y : ℕ} (hx : Encodes v w X x) (hy : Encodes v w Y y)
    (hl : x+y < 2^w) (h : Runs n (sumFee w) (sumRows n X Y) v) :
    Encodes v w (sumWord n) (x+y) := by
  have hr := sum_run (stores_value (by omega) hx) (stores_value (by omega) hy) h
  rw [stores_nat,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (show x<2^w by omega),Nat.mod_eq_of_lt (show y<2^w by omega),Nat.mod_eq_of_lt hl] at hr
  exact hr

theorem stepCount_run {x y r : ℕ} (hz : FixedPair v z)
    (hx : Encodes v w X x) (hy : Encodes v w Y y)
    (hx' : x<2^w) (hr : r<2^w) (hl : y+(if x=r then 1 else 0)<2^w)
    (h : Runs n (stepCountCost w) (stepCountRows n z w r X Y) v) :
    Encodes v w (stepCountOut n w) (y+if x=r then 1 else 0) := by
  obtain ⟨h₀,h₁⟩ := concat_run h
  have hv := lowFlag_run hz (exactAddr n w) w
  simp only [exact_result h₀ hx (fixedWord_run hz r w) hx' hr,hz.2,Bool.true_and,decide_eq_true_eq] at hv
  exact sum_value hy hv hl h₁

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Forward
section

/-! # Forward prefix-counter bank and the address-order invariant -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

def prefixSize (n w : ℕ) := n*(w+w)
def countSize (n R w : ℕ) := n*R*w
def countFee (n R w : ℕ) := 2+stepCountCost w*(n*R)
def countLoc (n w j : ℕ) := prefixSize n w+2+stepCountCost w*j
def countBus (n w j : ℕ) := stepCountOut (countLoc n w j) w
def priorBus (n R w j : ℕ) :=
  if j<R then fixedWord (prefixSize n w) 0 else countBus n w (j-R)
def countProgram (n R w : ℕ) :=
  concatAt 2 firstPair (tile (stepCountCost w) fun j =>
    stepCountRows (countLoc n w j) (prefixSize n w) w (j%R)
      (wordAt 0 (w+w) (j/R)) (priorBus n R w j))

theorem cell_limit {i r : ℕ} (hi : i<n) (hr : r<R) : r+R*i<n*R := by
  have hh := Nat.mul_le_mul_left R hi
  rw [Nat.mul_succ,mul_comm R n] at hh
  omega

theorem step_limit {j k : ℕ} (s n : ℕ) (hj : j<k) : n+s*j+s ≤ n+s*k := by
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _

theorem countBus_before (n w : ℕ) (hj : j<k) :
    Accepts (countLoc n w k) w (countBus n w j) :=
  (stepCount_before _ w).weaken (step_limit _ _ hj)

theorem priorBus_safe (n w j : ℕ) (hr : 0<R) :
    Accepts (countLoc n w j) w (priorBus n R w j) := by
  unfold priorBus
  split
  · exact (fixedWord_safe _ _ _).weaken (Nat.le_add_right _ _)
  · exact countBus_before n w (by omega)

theorem rowBus_safe (hj : j<n*R) (w : ℕ) :
    Accepts (countLoc n w j) w (wordAt 0 (w+w) (j/R)) := by
  have hp : 0<R := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have hi := (Nat.div_lt_iff_lt_mul hp).mpr hj
  intro b hb
  have hh := wordAt_before 0 n (w+w) (j/R) hi b (by omega)
  unfold countLoc prefixSize
  omega

theorem countProgram_safe (n R w : ℕ) :
    Live (prefixSize n w) (countFee n R w) (countProgram n R w) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro j hj
  exact stepCount_safe (Nat.le_add_right _ _) (rowBus_safe hj w)
    (priorBus_safe n w j (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj))) _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Forward Run
section

/-! # Forward induction at every row of every prefix -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

def EntryValues (v : ℕ → Bool) (xs : List ℕ) (w : ℕ) :=
  ∀ i<xs.length, Encodes v (w+w) (wordAt 0 (w+w) i) (entryVal xs w i)
def PartitionValues (v : ℕ → Bool) (xs : List ℕ) (R w : ℕ) :=
  ∀ j<xs.length*R, Encodes v w (wordAt 0 w j) (partitionVal xs R j)

theorem countProgram_cell (hx : RowsValid xs n R w) (hv : EntryValues v xs w)
    (h : Runs (prefixSize n w) (countFee n R w) (countProgram n R w) v)
    (r : ℕ) (hr : r<R) (i : ℕ) (hi : i<n) :
    Encodes v w (countBus n w (r+R*i)) (pathCount xs (i+1) r) := by
  obtain ⟨hz,ht⟩ := concat_run h
  have h₀ := firstPair_run hz
  have hp := Nat.zero_lt_of_lt hr
  induction i with
  | zero | succ i ih =>
    have hi' : _ < xs.length := hi.trans_eq hx.1.symm
    have he := tile_run ht _ (cell_limit hi hr)
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at he
    have hu := (split_value (hx.row hi) (hv _ hi')).1
    rw [count_step hi']
    refine stepCount_run h₀ hu ?_ (hx.row hi) (hr.trans_le hx.2.2.1 |>.trans hx.2.2.2) ?_ he
    · unfold priorBus
      first
      | simp only [Nat.mul_zero,Nat.add_zero,if_pos hr,count_zero]
        exact fixedWord_run h₀ 0 w
      | rw [Nat.mul_succ,if_neg (by omega),← Nat.add_assoc,Nat.add_sub_cancel]
        apply_assumption
        omega
    · rw [← count_step hi']
      exact hx.bound _ _

theorem countProgram_run (hx : RowsValid xs n R w) (hv : EntryValues v xs w)
    (h : Runs (prefixSize n w) (countFee n R w) (countProgram n R w) v)
    (hj : j<n*R) : Encodes v w (countBus n w j) (partitionVal xs R j) := by
  have hp := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have hh := countProgram_cell hx hv h (j%R) (Nat.mod_lt j hp) _ ((Nat.div_lt_iff_lt_mul hp).mpr hj)
  rw [Nat.mod_add_div] at hh
  exact hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Forward TM
section

/-! # Binary address machine for every prefix counter -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

theorem lowFlag_fast (hl : Fast l) (hf : Fast f) : TableBits (fun q => lowFlag (l q) (f q)) :=
  fun {_} hi => fast_if_eq (z:=0) hi hf hl

theorem stepCountCost_fast (he : Fast e) : Fast (fun q => stepCountCost (e q)) :=
  nplus (exactCost_fast he) (sumFee_fast he)

theorem stepCountRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => stepCountRows (l q) (f q) (e q) (g q) (S q) (T q)) :=
  fun {_} hi => concat_fast (exactCost_fast he)
    (exactRows_fast hl he hs (fixedWord_fast hf hg) (nplus hf (fast_const 1)))
    (sumRows_fast (nplus hl (exactCost_fast he)) ht (lowFlag_fast hf (exactAddr_fast hl he))) hi

theorem prefixSize_fast (hl : Fast l) (he : Fast e) :
    Fast (fun q => prefixSize (l q) (e q)) := nprod hl (nplus he he)

theorem countSize_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => countSize (l q) (f q) (e q)) := nprod (nprod hl hf) he

theorem countFee_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => countFee (l q) (f q) (e q)) :=
  nplus (fast_const 2) (nprod (stepCountCost_fast he) (nprod hl hf))

theorem countLoc_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => countLoc (l q) (e q) (i q)) :=
  nplus (nplus (prefixSize_fast hl he) (fast_const 2)) (nprod (stepCountCost_fast he) hi)

theorem countBus_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => countBus (l q) (e q) (i q)) :=
  sumWord_fast (nplus (countLoc_fast hl he hi) (exactCost_fast he))

theorem priorBus_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => priorBus (l q) (f q) (e q) (i q)) := by
  intro j hj
  unfold priorBus
  simp only [ite_apply]
  exact A2TM.choose (p:=fun q => i q < f q) (nat_lt.comp (hi.pair hf))
    (fixedWord_fast (prefixSize_fast hl he) (fast_const 0) hj)
    (countBus_fast hl he (nat_sub.comp (hi.pair hf)) hj)

theorem countProgram_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableRows (fun q => countProgram (l q) (f q) (e q)) := by
  intro j hj
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro k hk
  apply tile_fast (stepCountCost_fast he) hk
  intro a b ha hb
  exact stepCountRows_fast (countLoc_fast hl he ha) (prefixSize_fast hl he) he
    (TMDiv.nat_mod.comp (ha.pair hf))
    (wordAt_fast (fast_const 0) (nplus he he) (TMDiv.nat_div.comp (ha.pair hf)))
    (priorBus_fast hl hf he ha) hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Changed
section

/-! # Successive differences recover both coordinates of the changed cell -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

def changedCost (w : ℕ) := exactCost w + 4*(w+w)
def changedRows (n z w r : ℕ) (X Y Z : ℕ → ℕ) :=
  concatAt (exactCost w) (exactRows n w X Y (z+1))
    (moveRows (n+exactCost w) (exactAddr n w) Z (joinAt w (fixedWord z r) X))
def changedOut (n w : ℕ) := moved (n+exactCost w)
def recovered (xs : List ℕ) (w i r : ℕ) := if rowVal xs i < r then entryVal xs w i else 0

theorem changed_before (n w : ℕ) : Accepts (n+changedCost w) (w+w) (changedOut n w) := by
  rw [changedCost,← Nat.add_assoc]
  exact moved_before _ _

theorem changed_safe (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (hu : Accepts n (w+w) Z) (r : ℕ) : Live n (changedCost w) (changedRows n z w r X Y Z) :=
  concat_safe (exact_safe hx hy (by omega))
    (move_safe (hu.weaken (Nat.le_add_right _ _))
      ((join_safe ((fixedWord_safe z r w).weaken hz) hx).weaken (Nat.le_add_right _ _))
      (exact_before _ _))

theorem recovered_step (xs : List ℕ) (w i r : ℕ) (hi : i<xs.length) :
    (if pathCount xs i r = pathCount xs (i+1) r then recovered xs w i r
      else field w (pathCount xs i r) r) = recovered xs w i (r+1) := by
  rw [count_step hi]
  by_cases h : rowVal xs i=r
  · simp [h,recovered,entryVal,colVal]
  · have he : rowVal xs i < r+1 ↔ rowVal xs i<r := by omega
    simp [recovered,h,he]

theorem changed_run {i r : ℕ} (hu : RowsValid xs m R w) (hi : i<m) (hr : r<R)
    (hz : FixedPair v z) (hx : Encodes v w X (pathCount xs i r))
    (hy : Encodes v w Y (pathCount xs (i+1) r))
    (hv : Encodes v (w+w) Z (recovered xs w i r))
    (h : Runs n (changedCost w) (changedRows n z w r X Y Z) v) :
    Encodes v (w+w) (changedOut n w) (recovered xs w i (r+1)) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  have ht : r<2^w := (hr.trans_le hu.2.2.1).trans hu.2.2.2
  have he := move_result h₂ hv (join_value ht (fixedWord_run hz r w) hx)
  simp only [exact_result h₁ hx hy (hu.bound _ _) (hu.bound _ _),hz.2,Bool.true_and,
    decide_eq_true_eq,recovered_step xs w i r (hi.trans_eq hu.1.symm)] at he
  exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Reverse
section

/-! # Address certification for the inverse conversion by successive differences -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

def changeFee (n R w : ℕ) := 2+changedCost w*(n*R)
def changeLoc (n R w j : ℕ) := countSize n R w+2+changedCost w*j
def changeBus (n R w j : ℕ) := changedOut (changeLoc n R w j) w
def changePrior (n R w j : ℕ) :=
  if j<R then fixedWord (countSize n R w) 0 else wordAt 0 w (j-R)
def changeLast (n R w j : ℕ) :=
  if j%R=0 then fixedWord (countSize n R w) 0 else changeBus n R w (j-1)
def changeProgram (n R w : ℕ) :=
  concatAt 2 firstPair (tile (changedCost w) fun j =>
    changedRows (changeLoc n R w j) (countSize n R w) w (j%R)
      (changePrior n R w j) (wordAt 0 w j) (changeLast n R w j))

theorem changeBus_before (n R w : ℕ) (hj : j<k) :
    Accepts (changeLoc n R w k) (w+w) (changeBus n R w j) :=
  (changed_before _ w).weaken (step_limit _ _ hj)

theorem changeInput_safe (hj : j<n*R) (w k : ℕ) :
    Accepts (changeLoc n R w k) w (wordAt 0 w j) :=
  (wordAt_before 0 (n*R) w j hj).weaken (by unfold changeLoc countSize; omega)

theorem changePrior_safe (hj : j<n*R) (w : ℕ) :
    Accepts (changeLoc n R w j) w (changePrior n R w j) := by
  unfold changePrior
  split
  · exact (fixedWord_safe _ _ _).weaken (Nat.le_add_right _ _)
  · exact changeInput_safe (by omega) _ _

theorem changeLast_safe (n R w j : ℕ) :
    Accepts (changeLoc n R w j) (w+w) (changeLast n R w j) := by
  unfold changeLast
  split
  · exact (fixedWord_safe _ _ _).weaken (Nat.le_add_right _ _)
  · have hh : j≠0 := by intro h; subst j; simp_all
    exact changeBus_before n R w (by omega)

theorem changeProgram_safe (n R w : ℕ) :
    Live (countSize n R w) (changeFee n R w) (changeProgram n R w) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro j hj
  exact changed_safe (Nat.le_add_right _ _) (changePrior_safe hj w) (changeInput_safe hj _ _)
    (changeLast_safe _ _ _ _) _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Reverse Run
section

/-! # The running selector emits the row and column without redundant registers -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

def changeResult (n R w i : ℕ) := changeBus n R w ((R-1)+R*i)

theorem currentValue {i r : ℕ} (hx : RowsValid xs n R w) (hv : PartitionValues v xs R w)
    (hi : i<n) (hr : r<R) :
    Encodes v w (wordAt 0 w (r+R*i)) (pathCount xs (i+1) r) := by
  rw [← partitionVal_at (Nat.zero_lt_of_lt hr) _ hr]
  exact hv _ (cell_limit (hi.trans_eq hx.1.symm) hr)

theorem previousValue {i r : ℕ} (hx : RowsValid xs n R w) (hv : PartitionValues v xs R w)
    (hz : FixedPair v (countSize n R w)) (hi : i<n) (hr : r<R) :
    Encodes v w (changePrior n R w (r+R*i)) (pathCount xs i r) := by
  cases i with
  | zero =>
    rw [changePrior,Nat.mul_zero,Nat.add_zero,if_pos hr,count_zero]
    exact fixedWord_run hz 0 w
  | succ i =>
    rw [changePrior,Nat.mul_succ,if_neg (by omega),← Nat.add_assoc,Nat.add_sub_cancel]
    exact currentValue hx hv (by omega) hr

theorem changeProgram_cell {i : ℕ} (hx : RowsValid xs n R w)
    (hv : PartitionValues v xs R w)
    (h : Runs (countSize n R w) (changeFee n R w) (changeProgram n R w) v)
    (hi : i<n) (r : ℕ) (hr : r<R) :
    Encodes v (w+w) (changeBus n R w (r+R*i)) (recovered xs w i (r+1)) := by
  obtain ⟨hz,ht⟩ := concat_run h
  have h₀ := firstPair_run hz
  induction r with
  | zero | succ r ih =>
    have he := tile_run ht _ (cell_limit hi hr)
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at he
    refine changed_run hx hi hr h₀ (previousValue hx hv h₀ hi hr) (currentValue hx hv hi hr) ?_ he
    rw [changeLast,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    first
    | rw [if_pos rfl,recovered,if_neg (Nat.not_lt_zero _)]
      exact fixedWord_run h₀ 0 _
    | rw [if_neg (Nat.succ_ne_zero _),Nat.succ_add,Nat.succ_sub_one]
      apply_assumption
      omega

theorem changeProgram_run {i : ℕ} (hx : RowsValid xs n R w)
    (hv : PartitionValues v xs R w)
    (h : Runs (countSize n R w) (changeFee n R w) (changeProgram n R w) v)
    (hi : i<n) : Encodes v (w+w) (changeResult n R w i) (entryVal xs w i) := by
  have hp := hx.pos (Nat.zero_lt_of_lt hi)
  have hh := changeProgram_cell hx hv h hi (R-1) (by omega)
  rw [Nat.sub_add_cancel hp,recovered,if_pos (hx.2.1 i hi)] at hh
  exact hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Reverse TM
section

/-! # Binary address machine for the successive-difference bank -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

theorem changedCost_fast (he : Fast e) : Fast (fun q => changedCost (e q)) :=
  nplus (exactCost_fast he) (nprod (fast_const 4) (nplus he he))

theorem changedRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun q => changedRows (l q) (f q) (e q) (g q) (S q) (T q) (U q)) :=
  fun {_} hi => concat_fast (exactCost_fast he)
    (exactRows_fast hl he hs ht (nplus hf (fast_const 1)))
    (fun {_} hj => move_fast (nplus hl (exactCost_fast he)) (exactAddr_fast hl he)
      hu (joinAt_fast he (fixedWord_fast hf hg) hs) hj) hi

theorem changeFee_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => changeFee (l q) (f q) (e q)) :=
  nplus (fast_const 2) (nprod (changedCost_fast he) (nprod hl hf))

theorem changeLoc_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    Fast (fun q => changeLoc (l q) (f q) (e q) (i q)) :=
  nplus (nplus (countSize_fast hl hf he) (fast_const 2)) (nprod (changedCost_fast he) hi)

theorem changeBus_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => changeBus (l q) (f q) (e q) (i q)) :=
  fun {_} hj => moved_fast (nplus (changeLoc_fast hl hf he hi) (exactCost_fast he)) hj

theorem changePrior_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => changePrior (l q) (f q) (e q) (i q)) := by
  intro j hj
  unfold changePrior
  simp only [ite_apply]
  exact A2TM.choose (p:=fun q => i q < f q) (nat_lt.comp (hi.pair hf))
    (fixedWord_fast (countSize_fast hl hf he) (fast_const 0) hj)
    (wordAt_fast (fast_const 0) he (nat_sub.comp (hi.pair hf)) hj)

theorem changeLast_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => changeLast (l q) (f q) (e q) (i q)) := by
  intro j hj
  unfold changeLast
  simp only [ite_apply]
  exact fast_if_eq (z:=0) (TMDiv.nat_mod.comp (hi.pair hf))
    (fixedWord_fast (countSize_fast hl hf he) (fast_const 0) hj)
    (changeBus_fast hl hf he (nat_sub.comp (hi.pair (fast_const 1))) hj)

theorem changeProgram_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableRows (fun q => changeProgram (l q) (f q) (e q)) := by
  intro j hj
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro k hk
  apply tile_fast (changedCost_fast he) hk
  intro a b ha hb
  exact changedRows_fast (changeLoc_fast hl hf he ha) (countSize_fast hl hf he) he
    (TMDiv.nat_mod.comp (ha.pair hf))
    (changePrior_fast hl hf he ha) (wordAt_fast (fast_const 0) he ha)
    (changeLast_fast hl hf he ha) hb

theorem changeResult_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => changeResult (l q) (f q) (e q) (i q)) :=
  changeBus_fast hl hf he (nplus (nat_sub.comp (hf.pair (fast_const 1))) (nprod hf hi))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Bits
section

/-! # Physical bit strings of the path records and partition sequence -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

def listWords (n w : ℕ) (a : ℕ → ℕ) : Bits (n*w) :=
  fun i => (a (i.val/w)).testBit (i.val%w)
def entryBits (xs : List ℕ) (n w : ℕ) : Bits (prefixSize n w) :=
  listWords n (w+w) (entryVal xs w)
def partitionBits (xs : List ℕ) (n R w : ℕ) : Bits (countSize n R w) :=
  listWords (n*R) w (partitionVal xs R)
def prefixCountPort (n w : ℕ) := interleave w (countBus n w)
def changePort (n R w : ℕ) := interleave (w+w) (changeResult n R w)

theorem listWord_input {a : ℕ → ℕ} (h : AtBits v 0 (listWords n w a)) (hi : j<n) :
    Encodes v w (wordAt 0 w j) (a j) := by
  intro i hb
  have he := h ⟨i+w*j,cell_limit hi hb⟩
  rw [listWords] at he
  dsimp only at he
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hb),Nat.div_eq_of_lt hb,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,add_comm i] at he
  rw [wordAt,Nat.add_assoc]
  simpa only [Nat.zero_add] using he

theorem listWord_output {a : ℕ → ℕ} {B : DataBank}
    (h : ∀ j<n, Encodes v w (B j) (a j)) :
    Reads v (interleave w B) (listWords n w a) := by
  intro i
  have hw := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
  exact h _ ((Nat.div_lt_iff_lt_mul hw).mpr i.isLt) _ (Nat.mod_lt _ hw)

theorem prefixCountPort_safe (n R w : ℕ) :
    Accepts (prefixSize n w + countFee n R w) (countSize n R w) (prefixCountPort n w) := by
  rw [countFee,← Nat.add_assoc]
  exact interleave_safe (k:=n*R) (fun j hj => countBus_before n w hj)

theorem changePort_safe (n R w : ℕ) (hp : 0<R) :
    Accepts (countSize n R w + changeFee n R w) (prefixSize n w) (changePort n R w) := by
  rw [changeFee,← Nat.add_assoc]
  exact interleave_safe (fun j hj => changeBus_before n R w (cell_limit hj (by omega)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Bridge
section

/-! # Physical reversible bridge between the two tableau encodings -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

def prefixRoom (n R w : ℕ) := prefixSize n w + countSize n R w + countFee n R w + changeFee n R w + 3

theorem prefix_span (n R w : ℕ) : prefixSize n w+countSize n R w ≤ prefixRoom n R w := by
  unfold prefixRoom
  omega

theorem prefixWindow (hn : 0<n) (hR : 0<R) (hw : 0<w) :
    Windows (prefixRoom n R w) 0 (prefixSize n w) (prefixSize n w) (countSize n R w)
      (prefixSize n w+countSize n R w) (countFee n R w) := by
  unfold prefixRoom
  exact ⟨by unfold countSize; positivity,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

theorem inverseWindow (hn : 0<n) (R : ℕ) (hw : 0<w) :
    Windows (prefixRoom n R w) 0 (countSize n R w) (countSize n R w) (prefixSize n w)
      (countSize n R w+prefixSize n w) (changeFee n R w) := by
  unfold prefixRoom
  exact ⟨by unfold prefixSize; positivity,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

def prefixForward (hn : 0<n) (hR : 0<R) (hw : 0<w) :=
  windowEmit (prefixWindow hn hR hw) (countProgram_safe n R w) (prefixCountPort_safe n R w)

def prefixInverse (hn : 0<n) (hR : 0<R) (hw : 0<w) :=
  windowEmit (inverseWindow hn R hw) (changeProgram_safe n R w) (changePort_safe n R w hR)

def prefixCircuit (hn : 0<n) (hR : 0<R) (hw : 0<w) :=
  frontBridge (prefix_span n R w) (prefixForward hn hR hw) (prefixInverse hn hR hw)

theorem forwardTransfer (hn : 0<n) (hR : 0<R) (hw : 0<w) (hx : RowsValid xs n R w) :
    Transfer (prefixForward hn hR hw) 0 (prefixSize n w) (prefixSize n w + countSize n R w)
      (countFee n R w) (entryBits xs n w) (partitionBits xs n R w) := by
  apply window_transfer
  intro v hv hs
  apply listWord_output
  intro j hj
  exact countProgram_run hx (fun i hi => listWord_input hv (hi.trans_eq hx.1)) hs hj

theorem inverseTransfer (hn : 0<n) (hR : 0<R) (hw : 0<w) (hx : RowsValid xs n R w) :
    Transfer (prefixInverse hn hR hw) 0 (countSize n R w) (countSize n R w + prefixSize n w)
      (changeFee n R w) (partitionBits xs n R w) (entryBits xs n w) := by
  apply window_transfer
  intro v hv hs
  apply listWord_output
  intro i hi
  exact changeProgram_run hx (fun j hj => listWord_input hv (by rwa [hx.1] at hj)) hs hi

theorem prefixFit (n R w : ℕ) : prefixSize n w ≤ prefixRoom n R w :=
  (Nat.le_add_right _ _).trans (prefix_span n R w)

theorem countFit (n R w : ℕ) : countSize n R w ≤ prefixRoom n R w :=
  (Nat.le_add_left _ _).trans (prefix_span n R w)

theorem prefixCircuit_run (hn : 0<n) (hR : 0<R) (hw : 0<w) (hx : RowsValid xs n R w) :
    run (prefixCircuit hn hR hw) (ReachPad (prefixFit n R w) (ket (entryBits xs n w))) =
      ReachPad (countFit n R w) (ket (partitionBits xs n R w)) :=
  clean_bridge _ (by unfold prefixSize; positivity) _ _ (by unfold prefixRoom; omega)
    (by unfold prefixRoom; omega) (forwardTransfer hn hR hw hx) (inverseTransfer hn hR hw hx)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Bridge TM
section

/-! # Uniform forward and inverse path-conversion gates -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

theorem prefixRoom_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => prefixRoom (l q) (f q) (e q)) :=
  nplus (nplus (nplus (nplus (prefixSize_fast hl he) (countSize_fast hl hf he))
    (countFee_fast hl hf he)) (changeFee_fast hl hf he)) (fast_const 3)

theorem prefixCountPort_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => prefixCountPort (l q) (e q)) :=
  interleave_fast he (B:=fun q => countBus (l q) (e q)) (fun {_} hi => countBus_fast hl he hi)

theorem changePort_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableBits (fun q => changePort (l q) (f q) (e q)) :=
  interleave_fast (nplus he he) (B:=fun q => changeResult (l q) (f q) (e q))
    (fun {_} hi => changeResult_fast hl hf he hi)

theorem prefixForward_print (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : ∀ q, 0 < l q) (hR : ∀ q, 0 < f q) (hw : ∀ q, 0 < e q) :
    Uniform parameters (fun q => prefixRoom (l q) (f q) (e q))
      (fun q => prefixForward (hn q) (hR q) (hw q)) := by
  have h₁ := prefixSize_fast hl he
  have h₂ := countSize_fast hl hf he
  have a := hl.comp TMPair.unpair.fst
  have b := hf.comp TMPair.unpair.fst
  have c := he.comp TMPair.unpair.fst
  have hᵢ := min_binary TMPair.unpair.snd
    (nat_sub.comp ((countSize_fast a b c).pair (fast_const 1)))
  exact window_print (R:=fun q => countProgram (l q) (f q) (e q))
    (O:=fun q => prefixCountPort (l q) (e q))
    (prefixRoom_fast hl hf he) (fast_const 0) h₁ h₁ h₂ (nplus h₁ h₂) (countFee_fast hl hf he)
    (countProgram_fast a b c TMPair.unpair.snd) (prefixCountPort_fast a c hᵢ)
    (fun q => prefixWindow (hn q) (hR q) (hw q))
    (fun q => countProgram_safe _ _ _) (fun q => prefixCountPort_safe _ _ _)

theorem prefixInverse_print (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : ∀ q, 0 < l q) (hR : ∀ q, 0 < f q) (hw : ∀ q, 0 < e q) :
    Uniform parameters (fun q => prefixRoom (l q) (f q) (e q))
      (fun q => prefixInverse (hn q) (hR q) (hw q)) := by
  have h₁ := prefixSize_fast hl he
  have h₂ := countSize_fast hl hf he
  have a := hl.comp TMPair.unpair.fst
  have b := hf.comp TMPair.unpair.fst
  have c := he.comp TMPair.unpair.fst
  have hᵢ := min_binary TMPair.unpair.snd
    (nat_sub.comp ((prefixSize_fast a c).pair (fast_const 1)))
  exact window_print (R:=fun q => changeProgram (l q) (f q) (e q))
    (O:=fun q => changePort (l q) (f q) (e q))
    (prefixRoom_fast hl hf he) (fast_const 0) h₂ h₂ h₁ (nplus h₂ h₁) (changeFee_fast hl hf he)
    (changeProgram_fast a b c TMPair.unpair.snd) (changePort_fast a b c hᵢ)
    (fun q => inverseWindow (hn q) _ (hw q))
    (fun q => changeProgram_safe _ _ _) (fun q => changePort_safe _ _ _ (hR q))

theorem prefixCircuit_print (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : ∀ q, 0 < l q) (hR : ∀ q, 0 < f q) (hw : ∀ q, 0 < e q) :
    Uniform parameters (fun q => prefixRoom (l q) (f q) (e q))
      (fun q => prefixCircuit (hn q) (hR q) (hw q)) :=
  uniform_frontBridge (prefixRoom_fast hl hf he) (prefixSize_fast hl he)
    (countSize_fast hl hf he) (fun q => prefix_span _ _ _)
    (fun q => Nat.mul_pos (hn q) (Nat.add_pos_left (hw q) _))
    (prefixForward_print hl hf he hn hR hw) (prefixInverse_print hl hf he hn hR hw)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Tableau
section

/-! # Identifying every generated prefix count with a row length of the actual Young path -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

def entryRows (P : SYT μ) := List.ofFn fun i : Fin n => (row (P.val.symm i)).val
theorem entryRows_length (P : SYT μ) : (entryRows P).length=n := List.length_ofFn
theorem entryRows_row (P : SYT μ) (i : Fin n) :
    rowVal (entryRows P) i.val = (row (P.val.symm i)).val := by
  simp [rowVal,entryRows,i.isLt]

theorem path_insert (P : SYT μ) (i : Fin n) :
    Tableaux.path P (i.val+1) = insert (P.val.symm i) (Tableaux.path P i.val) := by
  ext a
  simp only [Tableaux.path,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  rw [← Equiv.apply_eq_iff_eq P.val,Equiv.apply_symm_apply,← Fin.val_inj]
  omega

theorem entryRows_valid (P : SYT μ) (hh : Tableaux.height μ ≤ R) (hu : R≤n) (hw : n<2^w) :
    RowsValid (entryRows P) n R w := by
  refine ⟨entryRows_length P,?_,hu,hw⟩
  intro j hj
  let i := (⟨j,hj⟩ : Fin n)
  rw [entryRows_row P i]
  exact le_trans (Finset.le_sup (f:=fun a : Fin n × Fin n => a.1.val+1)
    (P.val.symm i).property) hh

theorem tableau_count (P : SYT μ) (j : ℕ) (hj : j≤n) (r : ℕ) :
    pathCount (entryRows P) j r =
    ((Tableaux.path P j).filter fun a => (row a).val = r).card := by
  induction j with
  | zero => simp [count_zero,Tableaux.path]
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    have hm : P.val.symm i ∉ Tableaux.path P i.val := by
      simp [Tableaux.path]
    have ht : P.val.symm i ∉ (Tableaux.path P i.val).filter (fun a => (row a).val = r) :=
      fun h => hm (Finset.mem_filter.mp h).1
    rw [count_step (by rw [entryRows_length]; exact hj),entryRows_row P i,ih (by omega),
      path_insert P i,Finset.filter_insert]
    split
    · exact (Finset.card_insert_of_notMem ht).symm
    · exact Nat.add_zero _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Column
section

/-! # The number of preceding cells in the row is exactly the zero-based column -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

theorem same_row_order (P : SYT μ) (a b : Cell μ) (hr : row a = row b) :
    P.val a < P.val b ↔ col a < col b := by
  constructor
  · intro h
    by_contra! hh
    exact (not_le.mpr h) (P.property.monotone (show b≤a from ⟨hr.symm.le,hh⟩))
  · intro h
    exact P.property (lt_of_le_not_ge (show a≤b from ⟨hr.le,h.le⟩)
      (fun hba => (not_le.mpr h) hba.2))

theorem earlier_cells (P : SYT μ) (b : Cell μ) :
    ((Tableaux.path P (P.val b).val).filter fun a => (row a).val = (row b).val).card =
      (col b).val := by
  rw [← Finset.card_range (col b).val]
  refine Finset.card_bij (fun a _ => (col a).val) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hp,hr⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_range.mpr ((same_row_order P a b (Fin.ext hr)).mp (Finset.mem_filter.mp hp).2)
  · intro a ha c hc he
    exact Subtype.ext (Prod.ext (Fin.ext ((Finset.mem_filter.mp ha).2.trans
      (Finset.mem_filter.mp hc).2.symm)) (Fin.ext he))
  · intro j hj
    have h := Finset.mem_range.mp hj
    let d : Fin n := ⟨j,h.trans (col b).isLt⟩
    let a : Cell μ := ⟨(row b,d),μ.2.2 (show (row b,d)≤b.val from ⟨le_rfl,h.le⟩) b.property⟩
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩,rfl⟩
    exact (same_row_order P a b rfl).mpr h

theorem entryRows_col (P : SYT μ) (i : Fin n) :
    colVal (entryRows P) i.val = (col (P.val.symm i)).val := by
  rw [colVal,entryRows_row,tableau_count P i.val i.isLt.le]
  simpa only [Equiv.apply_symm_apply] using earlier_cells P (P.val.symm i)

theorem entryRows_pair (P : SYT μ) (w : ℕ) (i : Fin n) :
    entryVal (entryRows P) w i.val =
      field w (col (P.val.symm i)).val (row (P.val.symm i)).val := by
  rw [entryVal,entryRows_col,entryRows_row]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Cost
section

/-! # Linear-in-array-size gate count with logarithmic size fields -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

theorem prefixCircuit_fee (hn : 0<n) (hR : 0<R) (hw : 0<w) :
    (prefixCircuit hn hR hw).length ≤ 1000*n*R*(w+1) := by
  rw [prefixCircuit,bridge_length _ (by unfold prefixSize; positivity)]
  have h₁ := (window_cost (prefixWindow hn hR hw) (countProgram_safe n R w)
    (prefixCountPort_safe n R w)).2
  have h₂ := (window_cost (inverseWindow hn R hw) (changeProgram_safe n R w)
    (changePort_safe n R w hR)).2
  refine (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _).trans ?_
  have he := Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right n hR)
  have ht := Nat.mul_pos hn hR
  unfold countFee stepCountCost changeFee changedCost exactCost sumFee countSize prefixSize
  ring_nf at he ht ⊢
  omega

theorem prefix_bits_log (hn : 2≤n) :
    (bits n:ℝ)+1 ≤ (4/Real.log 2)*Real.log n := by
  have h₁ : (bits n:ℝ) ≤ (SmallValid.bits n:ℝ)+1 := by exact_mod_cast SmallRows.digits_le n
  have h₂ : 1 ≤ (1/Real.log 2)*Real.log n := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  rw [show (4:ℝ)/Real.log 2 = 3/Real.log 2 + 1/Real.log 2 by ring,add_mul]
  linarith [SmallQFT.bits_real hn]

def prefixConstant := 1000*(4/Real.log 2)
theorem prefixConstant_pos : 0<prefixConstant := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold prefixConstant
  positivity

theorem prefixCircuit_cost (hn : 2≤n) (hR : 0<R) (hw : 0<bits n) :
    ((prefixCircuit (show 0<n by omega) hR hw).length:ℝ) ≤
      prefixConstant*(n:ℝ)*R*Real.log n := by
  refine (Nat.cast_le.mpr (prefixCircuit_fee (show 0<n by omega) hR hw)).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (prefix_bits_log hn) (by positivity)).trans_eq
    (by unfold prefixConstant; ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Entries
section

/-! # Bit-level agreement with entry-order coordinates and the full prefix-partition array -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

theorem prefix_digits (n : ℕ) : n < 2^bits n := Nat.le_pow_clog (by decide) (n+1)
theorem prefix_positive (hn : 0<n) : 0<bits n := Nat.clog_pos (by decide) (by omega)

def orderedBits (P : SYT μ) := entryBits (entryRows P) n (bits n)
def sequenceBits (P : SYT μ) (R : ℕ) := partitionBits (entryRows P) n R (bits n)

theorem listWords_at (A : ℕ → ℕ) (i : Fin n) (b : Fin w) :
    listWords n w A ⟨b.val+w*i.val,cell_limit i.isLt b.isLt⟩ = (A i.val).testBit b.val := by
  rw [listWords]
  dsimp only
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt b.isLt),Nat.div_eq_of_lt b.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]

theorem orderedBits_at (P : SYT μ) (i : Fin n) (b : Fin (bits n + bits n)) :
    orderedBits P ⟨b.val+(bits n+bits n)*i.val,cell_limit i.isLt b.isLt⟩ =
      if b.val<bits n then (row (P.val.symm i)).val.testBit b.val
      else (col (P.val.symm i)).val.testBit (b.val-bits n) := by
  refine (listWords_at (entryVal (entryRows P) (bits n)) i b).trans ?_
  rw [entryRows_pair,field_bits
    ((row (P.val.symm i)).isLt.trans (prefix_digits n))]

theorem sequenceBits_at (P : SYT μ) (i : Fin n) (r : Fin R) (b : Fin (bits n)) :
    sequenceBits P R ⟨b.val + bits n*(r.val+R*i.val),
      cell_limit (cell_limit i.isLt r.isLt) b.isLt⟩ =
      (((Tableaux.path P (i.val+1)).filter fun a => (row a).val = r.val).card).testBit b.val := by
  let j : Fin (n*R) := ⟨r.val+R*i.val,cell_limit i.isLt r.isLt⟩
  refine (listWords_at (partitionVal (entryRows P) R) j b).trans ?_
  dsimp only [j]
  rw [partitionVal_at (Nat.zero_lt_of_lt r.isLt) _ r.isLt,tableau_count P _ i.isLt]

theorem prefixCircuit_action (hn : 0<n) (hR : 0<R) (hu : R≤n) (P : SYT μ)
    (hh : Tableaux.height μ ≤ R) :
    let F := prefixCircuit hn hR (prefix_positive hn)
    let x := ReachPad (prefixFit n R (bits n)) (ket (orderedBits P))
    let y := ReachPad (countFit n R (bits n)) (ket (sequenceBits P R))
    run F x = y ∧ run (dagger F) y = x := by
  have he := prefixCircuit_run hn hR (prefix_positive hn) (entryRows_valid P hh hu (prefix_digits n))
  exact ⟨he,undo_action he⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Conversion
section

/-! # Appendix J. Uniform conversion to and from full prefix partitions in O(n R log n) gates -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

def rowCapacity (q : ℕ) := q.unpair.2+1
def pathRequest (n R : ℕ) := request n (R-1)
def prefixWidth (q : ℕ) := prefixRoom (degree q) (rowCapacity q) (bits (degree q))
theorem degree_positive (q : ℕ) : 0<degree q := lt_of_lt_of_le (by decide) (degree_ge q)
theorem rowCapacity_pos (q : ℕ) : 0<rowCapacity q := Nat.succ_pos _
def prefixQFTCodec (q : ℕ) : Circuit (prefixWidth q) :=
  prefixCircuit (degree_positive q) (rowCapacity_pos q) (prefix_positive (degree_positive q))

theorem paired_binary {g : ℕ → ℕ → ℕ} {u v : ℕ×ℕ → ℕ}
    (hf : Fast (fun x : ℕ×ℕ => g x.1 x.2)) (hu : Fast u) (hv : Fast v) :
    Fast (fun x : ℕ×ℕ => g (u x) (v x)) :=
  hf.comp (hu.pair hv)

theorem pathRequest_fast : Fast (fun a : ℕ × ℕ => pathRequest a.1 a.2) := by
  have hp := fast_id (α:=ℕ×ℕ)
  have h : Fast (fun a : ℕ × ℕ => a.2-1) := nat_sub.comp (hp.snd.pair (fast_const 1))
  exact paired_binary (g:=request) request_fast hp.fst h

theorem pathRequest_eq (hn : 2≤n) (hR : 0<R) :
    degree (pathRequest n R)=n ∧ rowCapacity (pathRequest n R)=R := by
  refine ⟨(decode hn _).1,?_⟩
  simp [pathRequest,rowCapacity,request,Nat.sub_add_cancel hR]

theorem rowCapacity_fast : Fast rowCapacity := nplus TMPair.unpair.snd (fast_const 1)
theorem prefixWidth_fast : Fast prefixWidth :=
  prefixRoom_fast degree_fast rowCapacity_fast (bits_small.binary.comp degree_fast)
theorem prefixCodec_print : Uniform parameters prefixWidth prefixQFTCodec :=
  prefixCircuit_print degree_fast rowCapacity_fast (bits_small.binary.comp degree_fast)
    degree_positive rowCapacity_pos (fun q => prefix_positive (degree_positive q))

theorem prefixCodec_cost (q : ℕ) :
    ((prefixQFTCodec q).length:ℝ) ≤ prefixConstant*degree q*rowCapacity q*Real.log (degree q) := by
  refine (Nat.cast_le.mpr (prefixCircuit_fee (degree_positive q) (rowCapacity_pos q)
    (prefix_positive (degree_positive q)))).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (prefix_bits_log (degree_ge q)) (by positivity)).trans_eq
    (by unfold prefixConstant; ring)

def PrefixPair (n R : ℕ) (U : Circuit (prefixRoom n R (bits n))) : Prop :=
  R ≤ n → ∀ {μ : Shape n}, ∀ P : SYT μ, Tableaux.height μ ≤ R →
    let x := ReachPad (prefixFit n R (bits n)) (ket (orderedBits P))
    let y := ReachPad (countFit n R (bits n)) (ket (sequenceBits P R))
    run U x = y ∧ run (dagger U) y = x

theorem prefixPair_exact (hn : 0<n) (hr : 0<R) :
    PrefixPair n R (prefixCircuit hn hr (prefix_positive hn)) := by
  intro h μ P hh
  exact prefixCircuit_action hn hr h P hh

theorem prefixCodec_exact (q : ℕ) :
    PrefixPair (degree q) (rowCapacity q) (prefixQFTCodec q) :=
  prefixPair_exact (degree_positive q) (rowCapacity_pos q)

theorem prefixCodec_inverse : Uniform parameters prefixWidth (fun q => dagger (prefixQFTCodec q)) :=
  TMAdjoint.uniform_dagger prefixCodec_print

theorem prefix_conversion :
    Fast (fun a : ℕ × ℕ => pathRequest a.1 a.2) ∧ Fast prefixWidth ∧
    Uniform parameters prefixWidth prefixQFTCodec ∧
    Uniform parameters prefixWidth (fun q => dagger (prefixQFTCodec q)) ∧
    ∀ q : ℕ, ((prefixQFTCodec q).length:ℝ) ≤
        prefixConstant*degree q*rowCapacity q*Real.log (degree q) ∧
      ((dagger (prefixQFTCodec q)).length:ℝ) ≤
        prefixConstant*degree q*rowCapacity q*Real.log (degree q) ∧
      PrefixPair (degree q) (rowCapacity q) (prefixQFTCodec q) := by
  refine ⟨pathRequest_fast,prefixWidth_fast,prefixCodec_print,prefixCodec_inverse,?_⟩
  intro q
  exact ⟨prefixCodec_cost q,by rw [dagger_cost]; exact prefixCodec_cost q,prefixCodec_exact q⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Standard Wires
section

/-! # Padding and removing the endpoint bit in ordered Schur coordinates -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

def fullStride (n : ℕ) := bits n+bits n
def stretchOne (n i : ℕ) :=
  let x := wordAt 0 (rawStride n) i
  joinAt (bits n) (zeroHigh (pathSpan n) (SmallValid.bits n) x)
    (zeroHigh (pathSpan n) (SmallValid.bits n) (beyond (SmallValid.bits n) x))
def cropOne (n i : ℕ) :=
  let x := wordAt 0 (fullStride n) i
  joinAt (SmallValid.bits n) x (beyond (bits n) x)
def stretchCoordinates (n : ℕ) := interleave (fullStride n) (stretchOne n)
def cropCoordinates (n : ℕ) := interleave (rawStride n) (cropOne n)

theorem stretchOne_safe (hj : j<n) :
    Accepts (pathSpan n+2) (fullStride n) (stretchOne n j) := by
  have hx := (wordAt_before 0 n (rawStride n)) j hj
  rw [Nat.zero_add] at hx
  obtain ⟨ha,hb⟩ := split_safe (w:=SmallValid.bits n) (d:=SmallValid.bits n) hx
  exact join_safe (zeroHigh_safe (by unfold pathSpan; omega) (ha.weaken (Nat.le_add_right _ _)) _)
    (zeroHigh_safe (by unfold pathSpan; omega) (hb.weaken (Nat.le_add_right _ _)) _)

theorem cropOne_safe (hj : j<n) :
    Accepts (prefixSize n (bits n)+2) (rawStride n) (cropOne n j) := by
  have hx := (wordAt_before 0 n (fullStride n)) j hj
  rw [Nat.zero_add] at hx
  obtain ⟨ha,hb⟩ := split_safe (w:=bits n) (d:=bits n) hx
  have hh : SmallValid.bits n ≤ bits n := coordBits_le le_rfl
  exact (join_safe (w:=SmallValid.bits n) (d:=SmallValid.bits n)
    (fun i hi => ha i (hi.trans_le hh)) (fun i hi => hb i (hi.trans_le hh))).weaken
      (Nat.le_add_right _ _)

theorem stretchCoordinates_safe (n : ℕ) :
    Accepts (pathSpan n+2) (prefixSize n (bits n)) (stretchCoordinates n) :=
  interleave_safe (fun _ hi => stretchOne_safe hi)

theorem cropCoordinates_safe (n : ℕ) :
    Accepts (prefixSize n (bits n)+2) (pathSpan n) (cropCoordinates n) :=
  interleave_safe (fun _ hi => cropOne_safe hi)

theorem stretchCoordinates_run (P : SYT μ) :
    (tapRule (stretchCoordinates_safe n)).Maps (code (path P)) (orderedBits P) := by
  intro v hx hr
  have hz := firstPair_run hr
  refine listWord_output (v:=v) (n:=n) (w:=fullStride n) (B:=stretchOne n)
    (a:=entryVal (entryRows P) (bits n)) ?_
  intro j hj
  let i : Fin n := ⟨j,hj⟩
  have hp := (reads_packed_at (x:=path P) hx i).parts
  have hs : n ≤ 2^SmallValid.bits n := Nat.le_pow_clog (by decide) n
  rw [entryRows_pair P _ i]
  exact join_value ((row (P.val.symm i)).isLt.trans (prefix_digits n))
    (zeroHigh_nat ((row (P.val.symm i)).isLt.trans_le hs) hz
      ((reads_word (fin_numbered _)).mp hp.1) _)
    (zeroHigh_nat ((col (P.val.symm i)).isLt.trans_le hs) hz
      ((reads_word (fin_numbered _)).mp hp.2) _)

theorem cropCoordinates_run (P : SYT μ) :
    (tapRule (cropCoordinates_safe n)).Maps (orderedBits P) (code (path P)) := by
  intro v hx _
  refine reads_packed (v:=v) (Z:=cropOne n) (x:=path P) ?_
  intro i
  have hp := listWord_input (n:=n) (w:=bits n+bits n) (a:=entryVal (entryRows P) (bits n)) hx i.isLt
  rw [entryRows_pair] at hp
  have hh : SmallValid.bits n ≤ bits n := coordBits_le le_rfl
  obtain ⟨ha,hb⟩ := split_value ((row (P.val.symm i)).isLt.trans (prefix_digits n)) hp
  exact ((reads_word (fin_numbered (row (P.val.symm i)))).mpr
    (fun j hj => ha j (hj.trans_le hh))).paired
    ((reads_word (fin_numbered (col (P.val.symm i)))).mpr (fun j hj => hb j (hj.trans_le hh)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Standard Lift
section

/-! # Coherent conversion from the standard tableau register of SchurCode -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

def standardRoom (n : ℕ) := pathSpan n+prefixSize n (bits n)+3
theorem standardSpan (n : ℕ) : pathSpan n+prefixSize n (bits n)+2 < standardRoom n :=
  Nat.lt_succ_self _
theorem standardPath (hn : 2≤n) : 0<pathSpan n := by
  have hi : 0<SmallValid.bits n := Nat.clog_pos (by decide) hn
  unfold pathSpan rawStride
  positivity
theorem standardOrdered (hn : 2≤n) : 0<prefixSize n (bits n) := by
  have hi := prefix_positive (show 0<n by omega)
  unfold prefixSize
  positivity

def standardLift (hn : 2≤n) :=
  wireBridge (tapRule (stretchCoordinates_safe n)) (tapRule (cropCoordinates_safe n))
    (standardPath hn) (standardOrdered hn) (standardSpan n)

theorem standardFit (n : ℕ) : pathSpan n ≤ standardRoom n := by unfold standardRoom; omega
theorem orderedFit (n : ℕ) : prefixSize n (bits n) ≤ standardRoom n := by unfold standardRoom; omega
theorem standardLift_run (hn : 2≤n) (P : SYT μ) :
    run (standardLift hn) (ReachPad (standardFit n) (ket (code (path P)))) =
      ReachPad (orderedFit n) (ket (orderedBits P)) :=
  wireBridge_run _ _ _ _ _ (stretchCoordinates_run P) (cropCoordinates_run P)
theorem standardLift_fee (hn : 2≤n) :
    (standardLift hn).length ≤ 24*2 + pathSpan n+2*prefixSize n (bits n) :=
  (wireBridge_fee (tapRule (stretchCoordinates_safe n)) (tapRule (cropCoordinates_safe n))
    (standardPath hn) (standardOrdered hn) (standardSpan n)).2

def standardWidth (n R : ℕ) := standardRoom n+prefixRoom n R (bits n)
theorem liftRoom (n R : ℕ) : standardRoom n ≤ standardWidth n R := Nat.le_add_right _ _
theorem pathRoom (n R : ℕ) : prefixRoom n R (bits n) ≤ standardWidth n R := Nat.le_add_left _ _
theorem pathInput (n R : ℕ) : pathSpan n ≤ standardWidth n R :=
  (standardFit n).trans (liftRoom n R)
theorem pathOutput (n R : ℕ) : countSize n R (bits n) ≤ standardWidth n R :=
  (countFit n R _).trans (pathRoom n R)
theorem pathMid (n R : ℕ) : prefixSize n (bits n) ≤ standardWidth n R :=
  (orderedFit n).trans (liftRoom n R)

theorem stdNonzero (hn : 2≤n) : 0<n := lt_of_lt_of_le (by decide) hn

def standardConvert (hn : 2≤n) (hr : 0<R) : Circuit (standardWidth n R) :=
  widen (liftRoom n R) (standardLift hn) ++
  widen (pathRoom n R) (prefixCircuit (stdNonzero hn) hr (prefix_positive (stdNonzero hn)))

theorem standardConvert_run (hn : 2≤n) (hr : 0<R) (hu : R≤n) (P : SYT μ)
    (hh : Tableaux.height μ ≤ R) :
    run (standardConvert hn hr) (ReachPad (pathInput n R) (ket (code (path P)))) =
      ReachPad (pathOutput n R) (ket (sequenceBits P R)) := by
  have hs := widen_action (liftRoom n R) _ _ (pathInput n R) (pathMid n R) (standardLift_run hn P)
  have hp := widen_action (pathRoom n R) _ _ (pathMid n R) (pathOutput n R)
    (prefixCircuit_action (stdNonzero hn) hr hu P hh).1
  rw [standardConvert,run_append,hs,hp]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Standard Lift TM
section

/-! # Uniform Schur-standard to prefix-partition converter on all binary (n,R) -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

theorem stretchCoordinates_fast (hl : Fast l) :
    TableBits (fun q => stretchCoordinates (l q)) := by
  have hh := bits_small.binary.comp hl
  have hs := index_fast.comp hl
  have hk := pathSpan_fast.comp hl
  apply interleave_fast (nplus hh hh)
  intro i hi
  have hm : TableBits (fun q => wordAt 0 (rawStride (l q)) (i q)) :=
    wordAt_fast (fast_const 0) (rawStride_fast.comp hl) hi
  intro j hj
  exact joinAt_fast hh (zeroHigh_fast hk hs hm)
    (zeroHigh_fast hk hs (beyond_fast hs hm)) hj
theorem cropCoordinates_fast (hl : Fast l) :
    TableBits (fun q => cropCoordinates (l q)) := by
  have hh := bits_small.binary.comp hl
  apply interleave_fast (rawStride_fast.comp hl)
  intro i hi
  have hm : TableBits (fun q => wordAt 0 (fullStride (l q)) (i q)) :=
    wordAt_fast (fast_const 0) (nplus hh hh) hi
  intro j hj
  exact joinAt_fast (index_fast.comp hl) hm (beyond_fast hh hm) hj

theorem standardRoom_fast : Fast standardRoom :=
  nplus (nplus pathSpan_fast (prefixSize_fast fast_id bits_small.binary)) (fast_const 3)
theorem standardWidth_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => standardWidth (l q) (f q)) :=
  nplus (standardRoom_fast.comp hl) (prefixRoom_fast hl hf (bits_small.binary.comp hl))

theorem standardLift_print (hl : Fast l) (hn : ∀ q, 2≤l q) :
    Uniform parameters (fun q => standardRoom (l q)) (fun q => standardLift (hn q)) := by
  have hi := hl.comp TMPair.unpair.fst
  exact wireBridge_print (r:=fun q => tapRule (stretchCoordinates_safe (l q)))
    (s:=fun q => tapRule (cropCoordinates_safe (l q))) (pathSpan_fast.comp hl)
    (prefixSize_fast hl (bits_small.binary.comp hl)) (fast_const 2) (standardRoom_fast.comp hl)
    (tapRule_print _ (stretchCoordinates_fast hi)) (tapRule_print _ (cropCoordinates_fast hi))
    (fun q => standardPath (hn q)) (fun q => standardOrdered (hn q)) (fun q => standardSpan _)

theorem standardConvert_print (hl : Fast l) (hf : Fast f) (hn : ∀ q, 2≤l q) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => standardWidth (l q) (f q))
      (fun q => standardConvert (hn q) (hr q)) :=
  TMAdjoint.uniform_append
    (widen_uniform (standardLift_print hl hn) (standardWidth_fast hl hf) (fun _ => liftRoom _ _))
    (widen_uniform (prefixCircuit_print hl hf (bits_small.binary.comp hl)
      (fun q => stdNonzero (hn q)) hr (fun q => prefix_positive (stdNonzero (hn q))))
      (standardWidth_fast hl hf) (fun _ => pathRoom _ _))

theorem standardCodec_uniform :
    Fast (fun q => standardWidth (degree q) (rowCapacity q)) ∧
    Uniform parameters (fun q => standardWidth (degree q) (rowCapacity q))
      (fun q => standardConvert (degree_ge q) (rowCapacity_pos q)) ∧
    Uniform parameters (fun q => standardWidth (degree q) (rowCapacity q))
      (fun q => dagger (standardConvert (degree_ge q) (rowCapacity_pos q))) := by
  have h := standardConvert_print degree_fast rowCapacity_fast degree_ge rowCapacity_pos
  exact ⟨standardWidth_fast degree_fast rowCapacity_fast,h,TMAdjoint.uniform_dagger h⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Standard Reach
section

/-! # Gate and auxiliary-wire bounds for the standard Young label of every Schur sector -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

def standardBudget (n R : ℕ) := 1100*n*R*(bits n+1)

theorem smallPath_le (n : ℕ) : pathSpan n ≤ prefixSize n (bits n) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add (coordBits_le le_rfl) (coordBits_le le_rfl))

theorem standardWidth_le (hn : 2≤n) (hr : 0<R) : standardWidth n R ≤ standardBudget n R := by
  have he := Nat.mul_le_mul_right (bits n) (Nat.le_mul_of_pos_right n hr)
  have ht := Nat.mul_pos (stdNonzero hn) hr
  have ha := smallPath_le n
  unfold standardWidth standardRoom prefixRoom countFee stepCountCost changeFee changedCost
    exactCost sumFee countSize prefixSize standardBudget
  unfold prefixSize at ha
  ring_nf at he ht ha ⊢
  omega

theorem standardConvert_fee (hn : 2≤n) (hr : 0<R) :
    (standardConvert hn hr).length ≤ standardBudget n R := by
  rw [standardConvert,List.length_append,widen_length,widen_length]
  refine (Nat.add_le_add (standardLift_fee hn)
    (prefixCircuit_fee (stdNonzero hn) hr (prefix_positive (stdNonzero hn)))).trans ?_
  have he := Nat.mul_le_mul_right (bits n) (Nat.le_mul_of_pos_right n hr)
  have ht := Nat.mul_pos (stdNonzero hn) hr
  have ha := smallPath_le n
  unfold prefixSize at ha
  unfold prefixSize standardBudget
  ring_nf at he ht ha ⊢
  omega

def standardOut (l : SchurLabel n d) := sequenceBits l.2.2 (min n d)
def standardIn (l : SchurLabel n d) := code (LabelConversion.standard l)

theorem standard_height (l : SchurLabel n d) : Tableaux.height l.1 ≤ min n d := by
  refine le_min ?_ (Tableaux.schur_height l)
  exact Finset.sup_le (fun i _ => i.1.isLt)

theorem standardReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (standardIn l))
      (fun l => ket (standardOut l)) (standardBudget n (min n d)) := by
  have hr := lt_min (stdNonzero hn) (stdNonzero hd)
  have hw := standardWidth_le hn hr
  exact ⟨_,pathInput n (min n d),pathOutput n (min n d),
    hw.trans (Nat.le_add_left _ _),hw.trans (Nat.le_add_left _ _),
    standardConvert hn hr,standardConvert_fee hn hr,
    fun l => standardConvert_run hn hr (min_le_left _ _) l.2.2 (standard_height l)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Prefix
section

/-! # Appendix J. Combining occupied-level GT arrays and prefix partitions with compact Schur labels -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

def gtBits (l : SchurLabel n d) := code (LabelConversion.output (tableau l))
def comparisonMiddle (l : SchurLabel n d) := join (gtBits l) (standardIn l)
def comparisonOutput (l : SchurLabel n d) := join (gtBits l) (standardOut l)
def comparisonBudget (n d : ℕ) := 3*LabelConversion.budget n d+standardBudget n (min n d)

theorem middleBits (l : SchurLabel n d) :
    code (fullOutput l) = comparisonMiddle l :=
  pair_join _ _

theorem occupiedReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (SchurCode.output l))
      (fun l => ket (comparisonMiddle l)) (3*LabelConversion.budget n d) := by
  have hp := Reach.of_from (LabelConversion.full_forward n d hn hd)
    (LabelConversion.full_backward n d hn hd)
  have he : 192*(LabelConversion.toGT n d+LabelConversion.fromGT n d) +
      3*(BitCircuit.width (LabelConversion.Cells n d × LabelConversion.Standard n)+
         BitCircuit.width (GT n d × LabelConversion.Standard n)) ≤ 3*LabelConversion.budget n d := by
    have := LabelConversion.physical_budget hn hd
    omega
  have ht := hp.mono he
  simp only [LabelConversion.full_input_bits,middleBits] at ht
  exact ht

theorem prefixReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (comparisonMiddle l))
      (fun l => ket (comparisonOutput l)) (standardBudget n (min n d)) := by
  have h := (standardReach hn hd).left gtBits
  simp only [ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h
  exact h

theorem comparisonReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (SchurCode.output l))
      (fun l => ket (comparisonOutput l)) (comparisonBudget n d) :=
  (occupiedReach hn hd).trans (prefixReach hn hd)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Cost
section

/-! # Gate and room bound for both label conversions of Appendix J -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

def comparisonOrder (n d : ℕ) :=
  48000000003300*((min n d)^2+n*min n d+n*Nat.clog 2 d)*(Nat.clog 2 n)^4

theorem standardBudget_le (hn : 2≤n) (R : ℕ) :
    standardBudget n R ≤ 3300*(n*R)*(Nat.clog 2 n)^4 := by
  have hh : 1≤Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have hu : bits n ≤ Nat.clog 2 n+1 := SmallRows.digits_le n
  have hi : Nat.clog 2 n ≤ (Nat.clog 2 n)^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hh (show 1≤(4:ℕ) by decide))
  have hv : bits n + 1 ≤ 3*(Nat.clog 2 n)^4 := by omega
  exact (Nat.mul_le_mul_left (1100*n*R) hv).trans_eq (by ring)

theorem comparisonBudget_le (hn : 2≤n) (d : ℕ) :
    comparisonBudget n d ≤ comparisonOrder n d := by
  have hs := standardBudget_le hn (min n d)
  have hg := LabelConversion.polylog hn d
  refine (Nat.add_le_add (Nat.mul_le_mul_left 3 hg) hs).trans ?_
  unfold comparisonOrder
  ring_nf
  omega

theorem comparison_move (hn : 2≤n) (hd : 2≤d) :
    RectShift.Move (fun l : SchurLabel n d => ket (SchurCode.output l))
      (fun l => ket (comparisonOutput l)) (comparisonOrder n d) 0 :=
  RectShift.exact_move ((comparisonReach hn hd).mono (comparisonBudget_le hn d))

theorem comparison_inverse (hn : 2≤n) (hd : 2≤d) :
    RectShift.Move (fun l : SchurLabel n d => ket (comparisonOutput l))
      (fun l => ket (SchurCode.output l)) (comparisonOrder n d) 0 :=
  (comparison_move hn hd).symm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Support
section

/-! # The occupied-level GT and prefix array as an isometric physical target -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open Physical (Source Target)
variable {ε G : ℝ} {a b : ℕ}

abbrev outputSize (n d : ℕ) := BitCircuit.width (GT n d)+countSize n (min n d) (bits n)
def onOccupied (y : Target n d) : Space (outputSize n d) :=
  ∑ l : SchurLabel n d, y.val (SchurCode.output l) • ket (comparisonOutput l)
theorem compactExpansion (y : Target n d) :
    (∑ l : SchurLabel n d, y.val (SchurCode.output l) • ket (SchurCode.output l)) = y.val :=
  (SignPost.load_eq (SchurCode.code n d).output
    (Physical.read (SchurCode.code n d).output y.val)).symm.trans
      (Physical.load_read _ y.property)

theorem occupiedCircuit (hn : 2≤n) (hd : 2≤d) :
    ∃ N, ∃ h₁ : Krovi.B n d ≤ N, ∃ h₂ : outputSize n d ≤ N,
    N ≤ Krovi.B n d + comparisonOrder n d ∧ N ≤ outputSize n d + comparisonOrder n d ∧
    ∃ U : Circuit N, U.length ≤ comparisonOrder n d ∧
    ∀ y : Target n d, run U (ReachPad h₁ y.val) = ReachPad h₂ (onOccupied y) ∧
      run (dagger U) (ReachPad h₂ (onOccupied y)) = ReachPad h₁ y.val := by
  obtain ⟨N,h₁,h₂,hu,hv,U,hg,h⟩ := (comparisonReach hn hd).mono (comparisonBudget_le hn d)
  refine ⟨N,h₁,h₂,hu,hv,U,hg,?_⟩
  intro y
  suffices hrun : run U (ReachPad h₁ y.val) = ReachPad h₂ (onOccupied y) from
    ⟨hrun,undo_action hrun⟩
  conv_lhs => rw [← compactExpansion y]
  simp only [onOccupied,map_sum,map_smul,h]

theorem onOccupied_norm (hn : 2≤n) (hd : 2≤d) (y : Target n d) : ‖onOccupied y‖ = ‖y‖ := by
  obtain ⟨_,h₁,h₂,_,_,U,_,h⟩ := occupiedCircuit hn hd
  rw [← (ReachPad h₂).norm_map,← (h y).1,(run U).norm_map,(ReachPad h₁).norm_map]
  rfl

def occupiedIso (hn : 2≤n) (hd : 2≤d) : Target n d →ₗᵢ[ℂ] Space (outputSize n d) where
  toFun := onOccupied
  map_add' := by
    intro y z
    have he (l : SchurLabel n d) : (y+z).val (SchurCode.output l) =
        y.val (SchurCode.output l)+z.val (SchurCode.output l) := rfl
    simp only [onOccupied,he,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro c y
    have he (l : SchurLabel n d) : (c • y).val (SchurCode.output l) =
        c*y.val (SchurCode.output l) := rfl
    simp only [onOccupied,he,RingHom.id_apply,Finset.smul_sum,mul_smul]
  norm_map' := onOccupied_norm hn hd

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Channels
section

/-! # Forward and adjoint diamond guarantees on occupied GT targets, before and after discarding workspace -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open Physical (Source Target)
variable {ε G : ℝ} {a b : ℕ}

section View
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
def visibleChannels (h : m≤N) (u v : E →ₗᵢ[ℂ] Space N) (ε : ℝ) :=
  let e := (widthCast (Nat.add_sub_of_le h).symm).toLinearIsometry
  Krovi.channels m (N-m) (e.comp u) (e.comp v) ε

theorem visibleChannels_le (h : m≤N) (u v : E →ₗᵢ[ℂ] Space N) (he : 0≤ε)
    (hu : ∀ x, ‖x‖ = 1 → ‖u x - v x‖ ≤ ε/2) : visibleChannels h u v ε := by
  apply Krovi.channels_le _ _ he
  intro x hx
  let e := widthCast (Nat.add_sub_of_le h).symm
  change ‖e (u x) - e (v x)‖ ≤ ε/2
  rw [← map_sub,e.norm_map]
  exact hu x hx
end View

def originalStart (h : Krovi.B n d ≤ N) :=
  (ReachPad h).comp (Source n d).subtypeₗᵢ
def occupiedEnd (hn : 2≤n) (hd : 2≤d) (h : outputSize n d ≤ N) :=
  (ReachPad h).comp (occupiedIso hn hd)

def OccupiedAccurate (hn : 2≤n) (hd : 2≤d) (hi : Krovi.B n d ≤ N)
    (ho : outputSize n d ≤ N) (U : Circuit N) (ε : ℝ) : Prop :=
  (∀ x : Source n d, ‖x‖=1 → ‖run U (originalStart hi x) -
    occupiedEnd hn hd ho (Physical.unitary n d x)‖ ≤ ε/2) ∧
  visibleChannels (E:=↥(Source n d)) ho ((run U).toLinearIsometry.comp (originalStart hi))
    ((occupiedEnd hn hd ho).comp (Physical.unitary n d).toLinearIsometry) ε ∧
  visibleChannels (E:=↥(Target n d)) hi ((run (dagger U)).toLinearIsometry.comp (occupiedEnd hn hd ho))
    ((originalStart hi).comp (Physical.unitary n d).symm.toLinearIsometry) ε

theorem occupied_accurate (hn : 2≤n) (hd : 2≤d) (hi : Krovi.B n d ≤ N)
    (ho : outputSize n d ≤ N) (U : Circuit N) (he : 0≤ε)
    (h : ∀ x : Source n d, ‖x‖=1 → ‖run U (originalStart hi x) -
      occupiedEnd hn hd ho (Physical.unitary n d x)‖ ≤ ε/2) :
    OccupiedAccurate hn hd hi ho U ε := by
  refine ⟨h,visibleChannels_le (E:=↥(Source n d)) ho _ _ he h,visibleChannels_le (E:=↥(Target n d)) hi _ _ he ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := (Physical.unitary n d).surjective y
  rw [LinearIsometryEquiv.norm_map] at hy
  change ‖run (dagger U) (occupiedEnd hn hd ho (Physical.unitary n d x)) -
    originalStart hi ((Physical.unitary n d).symm (Physical.unitary n d x))‖ ≤ _
  rw [LinearIsometryEquiv.symm_apply_apply,run_dagger,← (run U).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h x hy

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Compose
section

/-! # Postcomposing a clean compact-output Schur circuit without loss of precision -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open Physical (Source Target)
variable {ε G : ℝ} {a b : ℕ}

def OccupiedBound (hn : 2≤n) (hd : 2≤d) (G ε : ℝ) : Prop :=
  ∃ N, ∃ hi : Krovi.B n d ≤ N, ∃ ho : outputSize n d ≤ N, ∃ U : Circuit N,
    (U.length:ℝ) ≤ G ∧ ((dagger U).length:ℝ) ≤ G ∧ OccupiedAccurate hn hd hi ho U ε

theorem attach_occupied (hn : 2≤n) (hd : 2≤d) (he : 0≤ε)
    (F : Circuit (Krovi.B n d+a)) (hF : (F.length:ℝ)≤G)
    (h : CleanImplements F (Source n d) (Bridge.ideal n d) (ε/2)) :
    OccupiedBound hn hd (G+comparisonOrder n d) ε := by
  obtain ⟨N,hi,ho,_,_,U,hU,hu⟩ := occupiedCircuit hn hd
  let M := max (Krovi.B n d+a) N
  have ha : Krovi.B n d+a ≤ M := le_max_left _ _
  have hb : N ≤ M := le_max_right _ _
  obtain ⟨A,hA,ea⟩ := ReachPad_place ha F
  obtain ⟨B,hB,eb⟩ := ReachPad_place hb U
  have hc : ((A++B).length:ℝ) ≤ G+comparisonOrder n d := by
    rw [List.length_append,hA,hB,Nat.cast_add]
    exact add_le_add hF (Nat.cast_le.mpr hU)
  refine ⟨M,hi.trans hb,ho.trans hb,A++B,hc,by rw [dagger_cost]; exact hc,?_⟩
  apply occupied_accurate _ _ _ _ _ he
  intro x hx
  have ht := h x hx
  have hev := (hu (Physical.unitary n d x)).1
  change ‖run (A++B) (ReachPad (hi.trans hb) x.val) -
    ReachPad (ho.trans hb) (onOccupied (Physical.unitary n d x))‖ ≤ _
  have hi' := Nat.le_add_right (Krovi.B n d) a
  rw [run_append,← ReachPad_comp hi' ha,ea,← ReachPad_comp ho hb,← hev,← eb,
    ← map_sub,(run B).norm_map,ReachPad_comp hi hb,← ReachPad_comp hi' ha,
    ← map_sub,LinearIsometry.norm_map,ReachPad_add]
  exact ht

theorem OccupiedBound.mono {hn : 2≤n} {hd : 2≤d} {H : ℝ} (h : OccupiedBound hn hd G ε)
    (hG : G≤H) : OccupiedBound hn hd H ε := by
  obtain ⟨N,hi,ho,U,h₁,h₂,h₃⟩ := h
  exact ⟨N,hi,ho,U,h₁.trans hG,h₂.trans hG,h₃⟩

theorem comparison_after_task (hn : 2≤n) (hd : 2≤d) (he : 0≤ε)
    (h : (GateBounds.schur Main.data n d).has G (ε/2)) :
    OccupiedBound hn hd (G+comparisonOrder n d) ε := by
  obtain ⟨a,C,hC,h'⟩ := Bridge.schur_iff.mp h
  exact attach_occupied hn hd he C hC h'

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Rate
section

/-! # Absorbing the complete Appendix J conversion for polynomial-size alphabets -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open Physical (Source Target)
variable {ε G : ℝ} {a b : ℕ}

variable {β L A K : ℝ} {s : ℕ}

def conversionFactor (β : ℝ) : ℝ := 48000000003300*(2*β+3)*3^4

theorem conversionFactor_pos (hβ : 0<β) : 0<conversionFactor β := by
  unfold conversionFactor
  positivity

theorem comparisonOrder_rate (hβ : 0<β) (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10)
    (hdn : (d:ℝ) ≤ (n:ℝ)^β) :
    (comparisonOrder n d:ℝ) ≤ conversionFactor β*(n:ℝ)^2*Real.log (n/ε)^5 := by
  let L := Real.log (n/ε)
  have hL : 1 ≤ L := (Krovi.logarithm hn he hu).1
  have hp := zero_lt_one.trans_le hL
  have ha : (Nat.clog 2 d:ℝ) ≤ (2*β+1)*L := Krovi.alphabet hβ hn hd he hu hdn
  have hb : (Nat.clog 2 n:ℝ) ≤ 3*L := by
    have hh := Krovi.alphabet (show (0:ℝ)<1 by norm_num) hn hn he hu (by rw [Real.rpow_one])
    norm_num at hh
    exact hh
  have hn' : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hr : ((min n d:ℕ):ℝ) ≤ n := by exact_mod_cast min_le_left n d
  have hs : ((min n d:ℕ):ℝ)^2+(n:ℝ)*(min n d:ℕ)+n*Nat.clog 2 d ≤
      (n:ℝ)^2*(2*β+3)*L := by
    have hq : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    calc
      _ ≤ (n:ℝ)^2 + n*n + (n:ℝ)^2*((2*β+1)*L) := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg (n:ℝ))]
  unfold comparisonOrder
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_add,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
    (pow_le_pow_left₀ (by positivity) hb 4) (by positivity) (by positivity)).trans_eq
      (by unfold conversionFactor; change _ = _ * L^5; ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Replacement
section

/-! # Unconditional corrected Krovi comparison with GT and Young prefix output and diamond error -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open Physical (Source Target)
variable {ε G : ℝ} {a b : ℕ}

variable {β L A K : ℝ} {s : ℕ}

theorem replacementRate (hA : 0<A) (hK : 0<K) (hn : 2≤n) (hl : 1≤L) (s : ℕ) :
    A*(n:ℝ)^2*Real.sqrt n*L^s + K*(n:ℝ)^2*L^5 ≤
      (A+K)*(n:ℝ)^2*Real.sqrt n*L^(s+5) := by
  have hp := zero_lt_one.trans_le hl
  have hs := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1≤n))
  have h₀ := pow_le_pow_right₀ hl (Nat.le_add_right s 5)
  have h₁ := pow_le_pow_right₀ hl (Nat.le_add_left 5 s)
  calc
    _ ≤ A*(n:ℝ)^2*Real.sqrt n*L^(s+5) + K*(n:ℝ)^2*Real.sqrt n*L^(s+5) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity))
        (mul_le_mul (le_mul_of_one_le_right (by positivity) hs) h₁ (by positivity) (by positivity))
    _ = _ := by ring

theorem replacement_occupied (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      (d:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
      OccupiedBound hn hd (K*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^s) ε := by
  obtain ⟨A,hA,s,h⟩ := Krovi.replacement_schur hβ
  have hK := conversionFactor_pos hβ
  refine ⟨A+conversionFactor β,by positivity,s+5,?_⟩
  intro n d ε hn hd hdn he hu
  obtain ⟨a,F,hF,_,hG,_⟩ := h n d ε hn hd hdn he hu
  exact (attach_occupied hn hd he.le F hG hF).mono
    ((add_le_add le_rfl (comparisonOrder_rate hβ hn hd he hu hdn)).trans
      (replacementRate hA hK hn (Krovi.logarithm hn he hu).1 s))

theorem replacement_occupied_cubic (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      (d:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
      OccupiedBound hn hd (K*(n:ℝ)^3*Real.log (n/ε)^s) ε := by
  obtain ⟨K,hK,s,h⟩ := replacement_occupied hβ
  refine ⟨K,hK,s,?_⟩
  intro n d ε hn hd hdn he hu
  have hL := (Krovi.logarithm hn he hu).1
  have hs : Real.sqrt n ≤ (n:ℝ) :=
    Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast (by omega : 1≤n)))
  exact (h n d ε hn hd hdn he hu).mono
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
      (pow_nonneg (zero_le_one.trans hL) s)).trans_eq (by ring))

theorem occupied_large_alphabet (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      (d:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
      (n:ℝ)*Real.sqrt n ≤ ((min n d:ℕ):ℝ)^4 →
      OccupiedBound hn hd (K*n*((min n d:ℕ):ℝ)^4*Real.log (n/ε)^s) ε := by
  obtain ⟨K,hK,s,h⟩ := replacement_occupied hβ
  refine ⟨K,hK,s,?_⟩
  intro n d ε hn hd hdn he hu hr
  have hL := (Krovi.logarithm hn he hu).1
  apply (h n d ε hn hd hdn he hu).mono
  rw [show K*(n:ℝ)^2*Real.sqrt n = K*n*((n:ℝ)*Real.sqrt n) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity))
    (pow_nonneg (zero_le_one.trans hL) s)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Main
section

/-! # Specialization of the exact Appendix J conversion to the compact Main.data Schur task -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open LabelConversion (GT standard fullInput fullOutput tableau)
open RectShift (front)

open Physical (Source Target)
variable {ε G : ℝ} {a b : ℕ}

variable {β L A K : ℝ} {s : ℕ}

def occupiedAddition (τ : ℝ) (n d : ℕ) (C c ε : ℝ) :=
  ((n:ℝ)*GateBounds.bits d + Recursion.weight (τ-2) n d) *
    (C*Real.log (2*n/(ε/2))^c) + comparisonOrder n d

theorem from_compact (hn : 2≤n) (hd : 2≤d) (he : 0≤ε)
    (h : (GateBounds.schur Main.data n d).both G (ε/2)) :
    OccupiedBound hn hd (G+comparisonOrder n d) ε := by
  obtain ⟨a,U,hU,hu⟩ := h
  exact comparison_after_task hn hd he ⟨a,U,hU,fun x y hxy hx => (hu x y hxy hx).1⟩

theorem main_occupied {τ : ℝ} (h : FourierSchur.Uniform.statement Main.data τ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      0<ε → ε≤1/10 → OccupiedBound hn hd (occupiedAddition τ n d C c ε) ε := by
  obtain ⟨C,c,hC,hc,H⟩ := FourierSchur.Uniform.to_instances h
  refine ⟨C,c,hC,hc,?_⟩
  intro n d ε hn hd he hu
  exact from_compact hn hd he.le
    (H n d 1 (ε/2) hn hd le_rfl (by positivity) (by linarith)).2.2.2

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coordinate Swap
section

/-! # Uniform reversible exchange of two adjacent registers of unrelated binary widths -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

def reverseFields (a b : ℕ) := joinAt b (fun i => a+i) id
theorem reverseFields_safe (a b : ℕ) : Accepts (a+b+2) (b+a) (reverseFields a b) :=
  join_safe ((seq_at a b).weaken (by omega)) ((seq_safe a).weaken (by omega))
theorem reverseFields_run (x : Bits n) (y : Bits m) :
    (tapRule (reverseFields_safe n m)).Maps (join x y) (join y x) := by
  intro v hx _
  obtain ⟨h₁,h₂⟩ := at_join.mp hx
  rw [Nat.zero_add] at h₂
  exact (reads_at h₂).joined (reads_seq h₁)
theorem reverseFields_fast (hl : Fast l) (hf : Fast f) :
    TableBits (fun q => reverseFields (l q) (f q)) :=
  joinAt_fast hf (A:=fun q i => l q+i) (fun {_} hi => nplus hl hi) literalTable

def swapWidth (n m : ℕ) := n+m+(m+n)+3
theorem swapWidth_fast (hl : Fast l) (hf : Fast f) : Fast (fun q => swapWidth (l q) (f q)) :=
  nplus (nplus (nplus hl hf) (nplus hf hl)) (fast_const 3)
theorem swapSpace (n m : ℕ) : n+m+(m+n)+2 < swapWidth n m := Nat.lt_succ_self _
def fieldExchange (hn : 0<n) (hm : 0<m) :=
  wireBridge (tapRule (reverseFields_safe n m)) (tapRule (reverseFields_safe m n))
    (Nat.add_pos_left hn _) (Nat.add_pos_left hm _) (swapSpace n m)
theorem fieldExchange_print (hl : Fast l) (hf : Fast f)
    (hn : ∀ q, 0<l q) (hm : ∀ q, 0<f q) :
    Uniform parameters (fun q => swapWidth (l q) (f q)) (fun q => fieldExchange (hn q) (hm q)) := by
  have ha := hl.comp TMPair.unpair.fst
  have hb := hf.comp TMPair.unpair.fst
  exact wireBridge_print (r:=fun q => tapRule (reverseFields_safe (l q) (f q)))
    (s:=fun q => tapRule (reverseFields_safe (f q) (l q)))
    (nplus hl hf) (nplus hf hl) (fast_const 2) (swapWidth_fast hl hf)
    (tapRule_print _ (reverseFields_fast ha hb)) (tapRule_print _ (reverseFields_fast hb ha))
    (fun q => Nat.add_pos_left (hn q) _) (fun q => Nat.add_pos_left (hm q) _) (fun _ => swapSpace _ _)
theorem fieldExchange_run (hn : 0<n) (hm : 0<m) (h : swapWidth n m ≤ N)
    (x : Bits n) (y : Bits m) :
    run (widen h (fieldExchange hn hm)) (basisPad N (join x y)) = basisPad N (join y x) := by
  have h₁ : n+m ≤ swapWidth n m := by unfold swapWidth; omega
  have h₂ : m+n ≤ swapWidth n m := by unfold swapWidth; omega
  rw [basisPad_eq (h₁.trans h),basisPad_eq (h₂.trans h)]
  exact widen_action h h₁ h₂ _ _ (wireBridge_run _ _ _ _ _ (reverseFields_run x y) (reverseFields_run y x))
theorem fieldExchange_fee (hn : 0<n) (hm : 0<m) :
    (fieldExchange hn hm).length ≤ 24*2 + (n+m)+2*(m+n) :=
  (wireBridge_fee (tapRule (reverseFields_safe n m)) (tapRule (reverseFields_safe m n))
    (Nat.add_pos_left hn _) (Nat.add_pos_left hm _) (swapSpace n m)).2

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Two Paths
section

/-! # A pair of width-changing converters in the original tableau order -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open SchurControl (carry)
def dualWidth (n m k : ℕ) := n+k+swapWidth n m+(m+k)+swapWidth m m
theorem dualFirst (n m k : ℕ) : n+k ≤ dualWidth n m k := by unfold dualWidth; omega
theorem dualSecond (n m k : ℕ) : swapWidth n m ≤ dualWidth n m k := by unfold dualWidth; omega
theorem dualThird (n m k : ℕ) : m+k ≤ dualWidth n m k := by unfold dualWidth; omega
theorem dualLast (n m k : ℕ) : swapWidth m m ≤ dualWidth n m k := by unfold dualWidth; omega

def dualCircuit (hn : 0<n) (hm : 0<m) (U : Circuit k) :=
  widen (dualFirst n m k) (carry n U) ++
  widen (dualSecond n m k) (fieldExchange hn hm) ++
  widen (dualThird n m k) (carry m U) ++
  widen (dualLast n m k) (fieldExchange hm hm)

theorem dualCircuit_run (hn : 0<n) (hm : 0<m) (U : Circuit k)
    {x x' : Bits n} {y y' : Bits m} (hi : n≤k) (ho : m≤k)
    (h : run U (ReachPad hi (ket x)) = ReachPad ho (ket y))
    (h' : run U (ReachPad hi (ket x')) = ReachPad ho (ket y')) :
    run (dualCircuit hn hm U) (basisPad (dualWidth n m k) (join x x')) =
      basisPad (dualWidth n m k) (join y y') := by
  rw [dualCircuit,run_append,run_append,run_append,
    carryWiden_run _ _ x' y' x hi ho h',fieldExchange_run,carryWiden_run _ _ x y y' hi ho h,
    fieldExchange_run]

theorem dualCircuit_fee (hn : 0<n) (hm : 0<m) (U : Circuit k) :
    (dualCircuit hn hm U).length ≤ 2*U.length+96+3*n+9*m := by
  rw [dualCircuit,List.length_append,List.length_append,List.length_append,
    widen_length,widen_length,widen_length,widen_length,SchurControl.length,SchurControl.length]
  have := fieldExchange_fee hn hm
  have := fieldExchange_fee hm hm
  omega

theorem dualWidth_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => dualWidth (l q) (f q) (e q)) :=
  nplus (nplus (nplus (nplus hl he) (swapWidth_fast hl hf)) (nplus hf he)) (swapWidth_fast hf hf)

theorem dualCircuit_print {C : ∀ q, Circuit (e q)} (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : ∀ q, 0<l q) (hm : ∀ q, 0<f q) (hc : Uniform parameters e C) :
    Uniform parameters (fun q => dualWidth (l q) (f q) (e q))
      (fun q => dualCircuit (hn q) (hm q) (C q)) := by
  have hw := dualWidth_fast hl hf he
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append
      (TMAdjoint.uniform_append
        (widen_uniform (carry_uniform hc hl) hw (fun _ => dualFirst _ _ _))
        (widen_uniform (fieldExchange_print hl hf hn hm) hw (fun _ => dualSecond _ _ _)))
      (widen_uniform (carry_uniform hc hf) hw (fun _ => dualThird _ _ _)))
    (widen_uniform (fieldExchange_print hf hf hm hm) hw (fun _ => dualLast _ _ _))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Codec
section

/-! # Simultaneous prefix-partition arrays for both Young coordinates in the unrestricted QFT -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open Tableaux (FourierLabel)
open SmallValid (label)
variable {q : ℕ}

def sequenceSize (n : ℕ) := countSize n n (bits n)
theorem sequenceSize_pos (hn : 2≤n) : 0<sequenceSize n :=
  Nat.mul_pos (Nat.mul_pos (stdNonzero hn) (stdNonzero hn)) (prefix_positive (stdNonzero hn))

def twinSize (n : ℕ) := dualWidth (pathSpan n) (sequenceSize n) (standardWidth n n)
def twinCircuit (hn : 2≤n) : Circuit (twinSize n) :=
  dualCircuit (standardPath hn) (sequenceSize_pos hn) (standardConvert hn (stdNonzero hn))
def twinBits (L : FourierLabel n) := join (sequenceBits L.2.1 n) (sequenceBits L.2.2 n)

theorem twinInput (n : ℕ) : labelBits n ≤ twinSize n := by
  have he := pathInput n n
  exact (Nat.add_le_add_left he (pathSpan n)).trans (dualFirst _ _ _)

theorem twinOutput (n : ℕ) : sequenceSize n+sequenceSize n ≤ twinSize n := by
  have he : sequenceSize n ≤ standardWidth n n := pathOutput n n
  exact (Nat.add_le_add_left he (sequenceSize n)).trans (dualThird _ _ _)

theorem shape_short (μ : Shape n) : Tableaux.height μ ≤ n :=
  Finset.sup_le (fun i _ => i.1.isLt)

def BasisConversion (F : Circuit N) (x : Bits n) (y : Bits m) :=
  run F (basisPad N x) = basisPad N y

theorem dualBasis (hn : 0<n) (hm : 0<m) (U : Circuit k)
    {x x' : Bits n} {y y' : Bits m} (hi : n≤k) (ho : m≤k)
    (h : run U (ReachPad hi (ket x)) = ReachPad ho (ket y))
    (h' : run U (ReachPad hi (ket x')) = ReachPad ho (ket y')) :
    BasisConversion (dualCircuit hn hm U) (join x x') (join y y') :=
  dualCircuit_run hn hm U hi ho h h'

theorem twinCircuit_exact (hn : 2≤n) (L : FourierLabel n) :
    BasisConversion (twinCircuit hn) (code (label L)) (twinBits L) := by
  rw [label,pair_join]
  exact dualBasis (standardPath hn) (sequenceSize_pos hn)
    (standardConvert hn (stdNonzero hn)) (pathInput n n) (pathOutput n n)
    (standardConvert_run hn (stdNonzero hn) le_rfl L.2.1 (shape_short _))
    (standardConvert_run hn (stdNonzero hn) le_rfl L.2.2 (shape_short _))

theorem BasisConversion.padded {U : Circuit N} {x : Bits n} {y : Bits m}
    (h : BasisConversion U x y) (hi : n≤N) (ho : m≤N) :
    run U (ReachPad hi (ket x)) = ReachPad ho (ket y) ∧
    run (dagger U) (ReachPad ho (ket y)) = ReachPad hi (ket x) := by
  unfold BasisConversion at h
  rw [basisPad_eq hi,basisPad_eq ho] at h
  exact ⟨h,undo_action h⟩

theorem sequenceSize_fast : Fast sequenceSize :=
  countSize_fast fast_id fast_id bits_small.binary
theorem twinSize_fast : Fast twinSize :=
  dualWidth_fast pathSpan_fast sequenceSize_fast (standardWidth_fast fast_id fast_id)
theorem twinCircuit_print (hl : Fast l) (hn : ∀ q, 2≤l q) :
    Uniform parameters (fun q => twinSize (l q)) (fun q => twinCircuit (hn q)) :=
  dualCircuit_print (pathSpan_fast.comp hl) (sequenceSize_fast.comp hl)
    (standardWidth_fast hl hl) (fun q => standardPath (hn q))
    (fun q => sequenceSize_pos (hn q))
    (standardConvert_print hl hl hn (fun q => stdNonzero (hn q)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Cost
section

/-! # Two prefix partitions with the same quadratic-logarithmic conversion bound -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open Tableaux (FourierLabel)
open SmallValid (label)
variable {q : ℕ}

theorem twinCircuit_fee (hn : 2≤n) :
    (twinCircuit hn).length ≤ 2400*n*n*(bits n+1) := by
  refine (dualCircuit_fee (standardPath hn) (sequenceSize_pos hn)
    (standardConvert hn (stdNonzero hn))).trans ?_
  have h₀ := standardConvert_fee hn (stdNonzero hn)
  have h₁ := smallPath_le n
  have h₂ := Nat.mul_le_mul_right (bits n) (Nat.le_mul_of_pos_right n (stdNonzero hn))
  have h₃ := Nat.mul_pos (stdNonzero hn) (stdNonzero hn)
  unfold standardBudget at h₀
  unfold prefixSize at h₁
  unfold sequenceSize countSize
  ring_nf at h₀ h₁ h₂ h₃ ⊢
  omega

theorem twin_cost (hn : 2≤n) :
    ((twinCircuit hn).length:ℝ) ≤ (2400*(4/Real.log 2))*(n:ℝ)^2*Real.log n := by
  refine (Nat.cast_le.mpr (twinCircuit_fee hn)).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (prefix_bits_log hn) (by positivity)).trans_eq (by ring)

theorem BasisConversion.linear {I : Type} [Fintype I] {U : Circuit N}
    {x : I → Bits n} {y : I → Bits m} (h : ∀ i, BasisConversion U (x i) (y i))
    (hi : n≤N) (ho : m≤N) (a : I → ℂ) :
    run U (ReachPad hi (∑ i, a i • ket (x i))) = ReachPad ho (∑ i, a i • ket (y i)) := by
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) ((h i).padded hi ho).1

def prefixSpectrum (x : Tableaux.Perm n → ℂ) : Space (sequenceSize n+sequenceSize n) :=
  ∑ L : FourierLabel n, SmallFourier.transform x L • ket (twinBits L)

theorem twinSpectrum {U : Circuit (twinSize n)}
    (h : ∀ L : FourierLabel n, BasisConversion U (code (label L)) (twinBits L))
    (x : Tableaux.Perm n → ℂ) :
    run U (ReachPad (twinInput n) (SmallLayer.fourier n (SmallConvert.coef x))) =
      ReachPad (twinOutput n) (prefixSpectrum x) :=
  BasisConversion.linear h (twinInput n) (twinOutput n) (SmallFourier.transform x)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Family
section

/-! # A uniform RRZ circuit between image lists and full prefix arrays -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open Tableaux (FourierLabel)
open SmallValid (label)
variable {q : ℕ}

open Tableaux (Perm)
open SmallConvert (coef)
variable {δ A : ℝ} {s : ℕ}

def pairedRoom (q : ℕ) := peelRoom q + work q + twinSize (degree q)
theorem pairedRoom_fast : Fast pairedRoom :=
  nplus (nplus peelRoom_fast work_fast) (twinSize_fast.comp degree_fast)

theorem firstRoom (q : ℕ) : peelRoom q ≤ pairedRoom q := by unfold pairedRoom; omega
theorem mainRoom (q : ℕ) : work q ≤ pairedRoom q := by unfold pairedRoom; omega
theorem lastRoom (q : ℕ) : twinSize (degree q) ≤ pairedRoom q := by unfold pairedRoom; omega

def pairedQFT (q : ℕ) :=
  widen (firstRoom q) (peel q) ++ widen (mainRoom q) (generatedQFT q) ++
    widen (lastRoom q) (twinCircuit (degree_ge q))

theorem pairedQFT_print : Uniform parameters pairedRoom pairedQFT :=
  TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (widen_uniform peel_print pairedRoom_fast firstRoom)
      (widen_uniform generatedQFT_forward pairedRoom_fast mainRoom))
    (widen_uniform (twinCircuit_print degree_fast degree_ge) pairedRoom_fast lastRoom)

theorem pairedQFT_fee (q : ℕ) :
    (pairedQFT q).length = (peel q).length + (generatedQFT q).length + (twinCircuit (degree_ge q)).length := by
  rw [pairedQFT,List.length_append,List.length_append,widen_length,widen_length,widen_length]

def imageSum (x : Perm n → ℂ) := ∑ g, x g • ket (imageBits (bits n) g)
def PairedAction (n : ℕ) (U : Circuit N) (δ : ℝ) : Prop :=
  ∃ a : n*bits n ≤ N, ∃ b : sequenceSize n+sequenceSize n ≤ N, ∀ x : Perm n → ℂ,
    ‖run U (ReachPad a (imageSum x)) - ReachPad b (prefixSpectrum x)‖ ≤ δ * ‖coef x‖ ∧
    ‖run (dagger U) (ReachPad b (prefixSpectrum x)) - ReachPad a (imageSum x)‖ ≤ δ * ‖coef x‖

theorem sandwichError {A B : Circuit N} {C : Circuit k} {x y : Space N} {u v : Space k}
    (h : k≤N) (ha : run A x = ReachPad h u) (hb : run B (ReachPad h v) = y)
    (hc : ‖run C u - v‖ ≤ δ) :
    ‖run (A++widen h C++B) x - y‖ ≤ δ ∧ ‖run (dagger (A++widen h C++B)) y - x‖ ≤ δ := by
  have he : ‖run (A++widen h C++B) x - y‖ ≤ δ := by
    rw [run_append,run_append,ha,widen_run,← hb,← map_sub,LinearIsometryEquiv.norm_map,
      ← map_sub,LinearIsometry.norm_map]
    exact hc
  refine ⟨he,?_⟩
  rw [run_dagger,← (run (A++widen h C++B)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he

theorem pairedVia (A : Circuit m) (B : Circuit (twinSize n)) (C : Circuit k)
    (ha : m≤N) (hc : k≤N) (hb : twinSize n ≤ N)
    (hi : n*bits n ≤ m) (hj : SmallDigits.size n ≤ m)
    (hf : ∀ L : FourierLabel n, BasisConversion B (code (label L)) (twinBits L))
    (hp : ∀ x : Perm n → ℂ, run A (ReachPad hi
      (∑ g, x g • ket (imageBits (bits n) g))) =
      ReachPad hj (SmallDigits.input (coef x)))
    (hu : SmallQFT.Action n k C δ) :
    PairedAction n (widen ha A ++ widen hc C ++ widen hb B) δ := by
  obtain ⟨a,b,e,_⟩ := hu
  have ho := (twinOutput n).trans hb
  refine ⟨hi.trans ha,ho,?_⟩
  intro x
  have hx := widen_action ha hi hj (hi.trans ha) (a.trans hc) (hp x)
  have hy := widen_action hb _ _ (b.trans hc) ho (twinSpectrum hf x)
  have hx' : run (widen ha A) (ReachPad (hi.trans ha) (imageSum x)) =
      ReachPad hc (ReachPad a (SmallDigits.input (coef x))) :=
    hx.trans (ReachPad_comp a hc _).symm
  have hy' : run (widen hb B) (ReachPad hc (ReachPad b (SmallLayer.fourier n (coef x)))) =
      ReachPad ho (prefixSpectrum x) :=
    (congrArg (run (widen hb B)) (ReachPad_comp b hc _)).trans hy
  exact sandwichError hc hx' hy' (e (coef x))

theorem pairedQFT_run (q : ℕ) (ha : SmallQFT.Action (degree q) (work q) (generatedQFT q) δ) :
    PairedAction (degree q) (pairedQFT q) δ :=
  pairedVia (peel q) (twinCircuit (degree_ge q)) (generatedQFT q) (firstRoom q) (mainRoom q)
    (lastRoom q) (peelRoom_image q) (peelRoom_digit q) (twinCircuit_exact (degree_ge q))
    (peel_linear q) ha

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Rate
section

/-! # Absorbing both exact encoding changes in the native RRZ gate estimate -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open Tableaux (FourierLabel)
open SmallValid (label)
variable {q : ℕ}

open Tableaux (Perm)
open SmallConvert (coef)
variable {δ A : ℝ} {s : ℕ}

def pairFactor (A : ℝ) := codecConstant+A+2400*(4/Real.log 2)
theorem pairFactor_pos (hA : 0<A) : 0<pairFactor A := by
  have hk := codecConstant_pos
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold pairFactor
  positivity

theorem pairLog (hn : 2≤n) (he : 0<δ) (hu : δ≤1/2) :
    0 ≤ Real.log n ∧ Real.log n ≤ Real.log (n/δ) ∧ 1 ≤ Real.log (n/δ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n:ℝ) ≤ n/δ := (le_div_iff₀ he).mpr (by nlinarith)
  exact ⟨Real.log_nonneg (by linarith),Real.log_le_log (by positivity) hp,
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_d9.le.trans
      ((le_div_iff₀ he).mpr (by linarith)))⟩

theorem pairedCostRate (hn : 2≤n) (he : 0<δ) (hu : δ≤1/2) (hA : 0<A) (s : ℕ) :
    codecConstant*(n:ℝ)^2*Real.log n^3 + A*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^s +
      (2400*(4/Real.log 2))*(n:ℝ)^2*Real.log n ≤
    pairFactor A*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^(s+3) := by
  let L := Real.log (n/δ)
  let K := 2400*(4/Real.log 2)
  obtain ⟨hh,ha,hb⟩ := pairLog hn he hu
  have hs := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1≤n))
  have h₀ := (pow_le_pow_left₀ hh ha 3).trans (pow_le_pow_right₀ hb (Nat.le_add_left 3 s))
  have h₁ := pow_le_pow_right₀ hb (Nat.le_add_right s 3)
  have h₂ := ha.trans (le_self_pow₀ hb (show s+3 ≠ 0 by omega))
  have hK : 0<K := by
    have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold K
    positivity
  have hc := codecConstant_pos
  calc
    _ ≤ codecConstant*(n:ℝ)^2*Real.sqrt n*L^(s+3) +
        A*(n:ℝ)^2*Real.sqrt n*L^(s+3) + K*(n:ℝ)^2*Real.sqrt n*L^(s+3) :=
      add_le_add (add_le_add
        (mul_le_mul (le_mul_of_one_le_right (by positivity) hs) h₀ (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left h₁ (by positivity)))
        (mul_le_mul (le_mul_of_one_le_right (by positivity) hs) h₂ hh (by positivity))
    _ = _ := by unfold pairFactor K L; ring

theorem pairedFee (hq : degree q=n) (hn : 2≤n) (he : 0<δ) (hu : δ≤1/2) (hA : 0<A)
    (hg : ((generatedQFT q).length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^s) :
    ((pairedQFT q).length:ℝ) ≤ pairFactor A*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^(s+3) := by
  subst n
  rw [pairedQFT_fee,Nat.cast_add,Nat.cast_add]
  exact (add_le_add (add_le_add (image_conversion.2.2.2 q).1 hg) (twin_cost (degree_ge q))).trans
    (pairedCostRate hn he hu hA s)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Comparison
section

/-! # Appendix J unrestricted QFT row with both encoding conversions and a uniform generator -/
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

open SmallCycleControl (bits)
open Tableaux (SYT Shape Cell row col)
open Transfer (pathCount prefix_difference)
open NandCompiler (ket join zeros)
variable {w d z a b c j R : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {xs : List ℕ}

variable {Z : ℕ → ℕ} {U : ℕ → ℕ → ℕ}

variable {μ : Shape n}

open BitCircuit (code)
open Tableaux (SchurLabel)
open SmallValid (path)

open Tableaux (FourierLabel)
open SmallValid (label)
variable {q : ℕ}

open Tableaux (Perm)
open SmallConvert (coef)
variable {δ A : ℝ} {s : ℕ}

theorem pairedAction_at (hq : degree q=n)
    (ha : SmallQFT.Action n (work q) (generatedQFT q) δ) :
    PairedAction n (pairedQFT q) δ := by
  subst n
  exact pairedQFT_run _ ha

theorem unrestricted_comparison :
    Fast (fun a : ℕ × ℕ => request a.1 a.2) ∧ Fast pairedRoom ∧
    Uniform parameters pairedRoom pairedQFT ∧
    Uniform parameters pairedRoom (fun q => dagger (pairedQFT q)) ∧
    ∃ K : ℝ, 0<K ∧ ∃ s : ℕ, ∀ (n : ℕ) (δ : ℝ), 2≤n → 0<δ → δ≤1/2 →
      let q := request n (SmallQFT.accuracy δ)
      ((pairedQFT q).length:ℝ) ≤ K*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^s ∧
      ((dagger (pairedQFT q)).length:ℝ) ≤ K*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^s ∧
      PairedAction n (pairedQFT q) δ := by
  obtain ⟨_,_,_,_,A,hA,s,h⟩ := lemma_A_7
  refine ⟨request_fast,pairedRoom_fast,pairedQFT_print,TMAdjoint.uniform_dagger pairedQFT_print,
    pairFactor A,pairFactor_pos hA,s+3,?_⟩
  intro n δ hn he hu q
  obtain ⟨_,hg,_,ha⟩ := h n δ hn he hu
  have hq : degree q=n := (decode hn _).1
  have hfee := pairedFee hq hn he hu hA hg
  exact ⟨hfee,by rw [dagger_cost]; exact hfee,pairedAction_at hq ha⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Rename
section

/-! # Appendix J.1. Invariance of the exact positive basis under order embeddings of alphabets -/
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

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

def letterLift (he : StrictMono e) (G : SSYT s d) : SSYT s D :=
  ⟨e ∘ G.val,he.monotone.comp G.property.1,
    fun a b hc hr => he (G.property.2 a b hc hr)⟩

def labelLift (he : StrictMono e) (l : SchurLabel n d) : SchurLabel n D :=
  ⟨l.1,letterLift he l.2.1,l.2.2⟩

theorem sorted_lift (he : StrictMono e) (x : Word n d) :
    sorted (e ∘ x) = e ∘ sorted x :=
  Tuple.unique_monotone (f:=e ∘ x) (σ:=Tuple.sort (e ∘ x)) (τ:=Tuple.sort x)
    (Tuple.monotone_sort _) (he.monotone.comp (Tuple.monotone_sort x))

theorem letters_lift (he : StrictMono e) (G : SSYT s d) :
    letters (letterLift he G) = e ∘ letters G :=
  sorted_lift he (G.val ∘ (Tableaux.enumerate s).symm)

theorem refine_lift_iff (he : StrictMono e) (G : SSYT s d) (P : SYT s) :
    Refines (letterLift he G) P ↔ Refines G P := by
  unfold Refines
  rw [letters_lift]
  exact ⟨fun h c => he.injective (h c),fun h c => congrArg e (h c)⟩

theorem left_cancel_letters (he : StrictMono e) {x y : Word n d} :
    e ∘ x = e ∘ y ↔ x = y :=
  ⟨fun h => funext fun i => he.injective (congrFun h i),fun h => by rw [h]⟩

def transportedPositive (he : StrictMono e) (G : SSYT s d) :
    Tableaux.Positive (YoungForm.young n) (letterLift he G) where
  coeff := (Canonical.vectors s G).coeff
  positive P h := (Canonical.vectors s G).positive P ((refine_lift_iff he G P).mp h)
  support P h := (Canonical.vectors s G).support P (mt (refine_lift_iff he G P).mpr h)
  norm_sq := (Canonical.vectors s G).norm_sq
  fixed g h P := by
    rw [letters_lift,Function.comp_assoc,left_cancel_letters he] at h
    exact (Canonical.vectors s G).fixed g h P

theorem vectors_lift (he : StrictMono e) (G : SSYT s d) :
    (Canonical.vectors s (letterLift he G)).coeff = (Canonical.vectors s G).coeff :=
  PositiveRefinement.unique_coeff _ _ _ (transportedPositive he G)

def stabilizerLift (he : StrictMono e) (x : Word n d) : stabilizer (e ∘ x) ≃ stabilizer x where
  toFun g := ⟨g.val,(left_cancel_letters he).mp g.property⟩
  invFun g := ⟨g.val,(left_cancel_letters he).mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coset_lift (he : StrictMono e) (x y : Word n d) (g : Perm n) :
    coset n D (e ∘ y,g) (e ∘ x) = coset n d (y,g) x := by
  simp only [coset,Matrix.of_apply,sorted_lift he,Function.comp_assoc,left_cancel_letters he,
    Fintype.card_congr (stabilizerLift he y)]

theorem amplitude_lift (he : StrictMono e) (G : SSYT s d) (P : SYT s) (x : Word n d) :
    CanonicalGT.amplitude (letterLift he G) P (e ∘ x) = CanonicalGT.amplitude G P x := by
  unfold CanonicalGT.amplitude GateBounds.schurEntry
  simp only [vectors_lift he,letters_lift he,coset_lift he]

end FourierSchur.SmallUniform

end
end
