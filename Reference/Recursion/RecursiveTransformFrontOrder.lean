import Reference.PulseCircuits.CircuitPrinterCells
import Reference.CircuitPrimitives.CBuildPadding
import Reference.Encodings.RectCreateRoute
import Reference.Recursion.Twin
import Reference.Interactions.ShareNarrow
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.Foundations.PulseOperations
import Reference.SchurTransform.LabelConversion
import Reference.Hecke.InitialState
import Reference.CircuitPrimitives.CapacityInput
import Reference.RepresentationTheory.UnitaryBranching

-- Recursive Transform Front Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    join x y ∘ stack f g = join (x ∘ f) (y ∘ g) := by sorry

theorem packed (x : Word n d) :
    code x ∘ rowOrder (Fin d) n = code (Packed.mk x) := by sorry

def source (hd : 2 ≤ d) (a : VariableInput n d) : Space (wordSize n d) :=
  ∑ k, ∑ x, a.val k x • ket (join (code k) (code (Packed.mk (zeroWord hd k x))))

theorem word (hd : 2 ≤ d) (k : Fin (n+1)) (x : Word k.val d) :
    variableWord hd k x ∘ wordOrder n d =
      join (code k) (code (Packed.mk (zeroWord hd k x))) := by sorry

theorem source_eq (hd : 2 ≤ d) (z : RectFJ.UnitVec n d v) :
    transport (wordOrder n d).symm (∑ i, z.val i • RectRegisters.src hd i) =
      source hd (RectFJ.input z) := by sorry

def framed (a : VariableInput n d) : Space (span n d) :=
  ∑ k : Fin (n+1), ∑ μ : SchurVariableSlice.Sorted k d, ∑ g : Tableaux.Perm k.val,
    Coset.fullJ (a.val k) μ g •
      ket (join (code k) (join (code (Packed.mk (padKey n d k μ)))
        ((FourierCode.code n).input ⟨k,g⟩)))

theorem frame (k : Fin (n+1)) (μ : SchurVariableSlice.Sorted k d) (g : Tableaux.Perm k.val) :
    variableFrame k (contents n d k μ) g ∘ target n d =
      join (code k) (join (code (Packed.mk (padKey n d k μ)))
        ((FourierCode.code n).input ⟨k,g⟩)) := by sorry

theorem target_eq (a : VariableInput n d) :
    transport (target n d).symm (onImages (contents n d) a) = framed a := by sorry

end FourierSchur.RecursiveTransform.Front

end
end

-- Recursive Transform Front Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem safe (e : Fin n ≃ Fin m) : Accepts (n+2) m (taps e) := by sorry

theorem send (e : Fin n ≃ Fin m) (a : Bits n) :
    (tapRule (safe e)).Maps a (a ∘ e.symm) := by sorry

def board (e : Fin n ≃ Fin m) (hn : 0 < n) (hm : 0 < m) : Box :=
  ⟨n+m+2+1,wireBridge (tapRule (safe e)) (tapRule (safe e.symm)) hn hm (Nat.lt_succ_self _)⟩

theorem board_cost (e : Fin n ≃ Fin m) (hn : 0 < n) (hm : 0 < m) :
    (board e hn hm).2.length ≤ 48+n+2*m := by sorry

theorem board_run (e : Fin n ≃ Fin m) (hn : 0 < n) (hm : 0 < m)
    (a : n ≤ (board e hn hm).1) (b : m ≤ (board e hn hm).1) (x : Space n) :
    run (board e hn hm).2 (ReachPad a x) = ReachPad b (transport e x) := by sorry

theorem routed {X : Type} (e : Fin n ≃ Fin m) (hn : 0 < n) (hm : 0 < m)
    (x : X → Space n) (y : X → Space m) (h : ∀ i, transport e (x i) = y i) :
    Link (board e hn hm) x y 0 := by sorry

theorem restore (e : Fin n ≃ Fin m) (x : Space m) :
    transport e (transport e.symm x) = x := by sorry

theorem spane (n d : ℕ) : span n d = B n d := by sorry

theorem positive (hn : 2 ≤ n) (d : ℕ) : 0 < wordSize n d ∧ 0 < span n d := by sorry

def incoming (hn : 2 ≤ n) (d : ℕ) :=
  board (wordOrder n d).symm ((positive hn d).1.trans_eq (wordSize_eq n d)) (positive hn d).1

def outgoing (hn : 2 ≤ n) (d : ℕ) :=
  board (target n d) (positive hn d).2 ((positive hn d).2.trans_eq (spane n d))

def wrapped (hn : 2 ≤ n) (d : ℕ) (c : Box) : Box :=
  chain (chain (incoming hn d) c) (outgoing hn d)

theorem fee (hn : 2 ≤ n) (d : ℕ) (c : Box) :
    (wrapped hn d c).2.length ≤ 96+3*(wordSize n d + span n d)+c.2.length := by sorry

def Physical (c : Box) (n d : ℕ) (hd : 2 ≤ d) (δ : ℝ) :=
  Link c (source (n:=n) hd) framed δ

theorem logical (hn : 2 ≤ n) {hd : 2 ≤ d} {c : Box} {δ : ℝ} (v : ℕ)
    (hc : Physical c n d hd δ) : Wiring (wrapped hn d c) n d v hd δ := by sorry

end FourierSchur.RecursiveTransform.Front

end
end

-- Schur Comparison
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    A*x^2*Real.sqrt x*L^s + K*x*L^t ≤ (A+K)*x^2*Real.sqrt x*L^(s+t) := by sorry

theorem replacement_schur {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ),
      2 ≤ n → 2 ≤ d → (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      ∃ b, ∃ D : Circuit (B n d+b),
        CleanImplements D (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
        Accurate n d b D ε ∧
        (D.length:ℝ) ≤ K*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^s ∧
        (D.length:ℝ) ≤ K*(n:ℝ)^3*Real.log (n/ε)^s := by sorry

theorem large_alphabet_bound {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ),
      2 ≤ n → 2 ≤ d → (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      (n:ℝ)*Real.sqrt n ≤ ((min n d:ℕ):ℝ)^4 →
      ∃ b, ∃ D : Circuit (B n d+b),
        CleanImplements D (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
        Accurate n d b D ε ∧
        (D.length:ℝ) ≤ K*n*((min n d:ℕ):ℝ)^4*Real.log (n/ε)^s := by sorry

end FourierSchur.Krovi

end
end

-- Small Uniform Chronology Comparison Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem comparisonKey_fast : Fast comparisonKey := by sorry

theorem comparisonKey_eq (n : ℕ) (ht : 10≤t) :
    comparisonKey (Nat.pair n t) = request n (SmallQFT.accuracy (reciprocal t/6)) := by sorry

theorem comparisonQFT_print : Uniform parameters comparisonWidth comparisonQFT := by sorry

theorem comparisonQFT_uniform :
    Fast comparisonWidth ∧ Uniform parameters comparisonWidth comparisonQFT ∧
    Uniform parameters comparisonWidth (fun q => dagger (comparisonQFT q)) ∧
    ∃ A : ℝ, 0<A ∧ ∃ s : ℕ, ∀ (n t : ℕ) (hn : 2≤n), 10≤t →
      let q := Nat.pair n t
      let i := comparisonKey q
      HEq (comparisonQFT q) (fullPacket hn i) ∧
      Fourier n (frameExtra n i) (fullPacket hn i) (reciprocal t/6) ∧
      ((fullPacket hn i).length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*Real.log (n/reciprocal t)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Comparison Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (D.length:ℝ) ≤ (A+K)*(n:ℝ)^4*L^(s+t) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Comparison Codec
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem codecConstant_pos : 0 < codecConstant := by sorry

theorem conversion_log (hn : 2≤n) :
    (((n+2)*rowCost n : ℕ):ℝ) ≤ codecConstant*(n:ℝ)^2*Real.log n ^3 := by sorry

theorem image_conversion :
    Fast peelRoom ∧ Uniform parameters peelRoom peel ∧
    Uniform parameters peelRoom (fun q => dagger (peel q)) ∧
    ∀ q : ℕ, let n := degree q
      ((peel q).length:ℝ) ≤ codecConstant*(n:ℝ)^2*Real.log n^3 ∧
      ((dagger (peel q)).length:ℝ) ≤ codecConstant*(n:ℝ)^2*Real.log n^3 ∧
      ∀ g : Perm n, let x := basisPad (peelRoom q) (imageBits (bits n) g)
                    let y := basisPad (peelRoom q) (SmallDigits.digits n g)
                    run (peel q) x = y ∧ run (dagger (peel q)) y = x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Comparison Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (rowCost n:ℝ) ≤ codecConstant*(n:ℝ)*Real.log n ^3 := by sorry

theorem record_print (hl : Fast l) (he : Fast e) (hk : ∀ q, 2≤e q) (h : ∀ q, e q≤l q) :
    Fast (fun q => frameRoom (l q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => inputCodec (hk q) (h q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => dagger (inputCodec (hk q) (h q))) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => labelCodec (hk q) (h q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => dagger (labelCodec (hk q) (h q))) := by sorry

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
      run (labelCodec hk h) x = y ∧ run (dagger (labelCodec hk h)) y = x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Sequence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem rowVal_eq (hi : j<xs.length) : rowVal xs j=xs[j] := by sorry

theorem count_step (hi : j<xs.length) (r : ℕ) :
    pathCount xs (j+1) r = pathCount xs j r + if rowVal xs j = r then 1 else 0 := by sorry

theorem count_zero (xs : List ℕ) (r : ℕ) : pathCount xs 0 r = 0 := by sorry

theorem count_cap (xs : List ℕ) (j r : ℕ) : pathCount xs j r ≤ xs.length := by sorry

theorem RowsValid.bound (h : RowsValid xs n R w) (j r : ℕ) :
    pathCount xs j r < 2^w := by sorry

theorem RowsValid.row (h : RowsValid xs n R w) (hj : j<n) : rowVal xs j < 2^w := by sorry

theorem RowsValid.pos (h : RowsValid xs n R w) (hn : 0<n) : 0<R := by sorry

theorem partitionVal_at (hs : 0<R) (i : ℕ) (hr : j<R) :
    partitionVal xs R (j+R*i) = pathCount xs (i+1) j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Increment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem lowFlag_safe (hz : z<n) (ha : a<n) (w : ℕ) : Accepts n w (lowFlag z a) := by sorry

theorem lowFlag_run (hz : FixedPair v z) (a w : ℕ) :
    Encodes v w (lowFlag z a) (if v a then 1 else 0) := by sorry

theorem stepCount_safe (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (r : ℕ) :
    Live n (stepCountCost w) (stepCountRows n z w r X Y) := by sorry

theorem stepCount_before (n w : ℕ) : Accepts (n+stepCountCost w) w (stepCountOut n w) := by sorry

theorem stores_value {x : ℕ} (hx : x<2^w) (he : Encodes v w X x) :
    Stores v X (BitVec.ofNat w x) := by sorry

theorem sum_value {x y : ℕ} (hx : Encodes v w X x) (hy : Encodes v w Y y)
    (hl : x+y < 2^w) (h : Runs n (sumFee w) (sumRows n X Y) v) :
    Encodes v w (sumWord n) (x+y) := by sorry

theorem stepCount_run {x y r : ℕ} (hz : FixedPair v z)
    (hx : Encodes v w X x) (hy : Encodes v w Y y)
    (hx' : x<2^w) (hr : r<2^w) (hl : y+(if x=r then 1 else 0)<2^w)
    (h : Runs n (stepCountCost w) (stepCountRows n z w r X Y) v) :
    Encodes v w (stepCountOut n w) (y+if x=r then 1 else 0) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cell_limit {i r : ℕ} (hi : i<n) (hr : r<R) : r+R*i<n*R := by sorry

theorem step_limit {j k : ℕ} (s n : ℕ) (hj : j<k) : n+s*j+s ≤ n+s*k := by sorry

theorem countBus_before (n w : ℕ) (hj : j<k) :
    Accepts (countLoc n w k) w (countBus n w j) := by sorry

theorem priorBus_safe (n w j : ℕ) (hr : 0<R) :
    Accepts (countLoc n w j) w (priorBus n R w j) := by sorry

theorem rowBus_safe (hj : j<n*R) (w : ℕ) :
    Accepts (countLoc n w j) w (wordAt 0 (w+w) (j/R)) := by sorry

theorem countProgram_safe (n R w : ℕ) :
    Live (prefixSize n w) (countFee n R w) (countProgram n R w) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Forward Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Encodes v w (countBus n w (r+R*i)) (pathCount xs (i+1) r) := by sorry

theorem countProgram_run (hx : RowsValid xs n R w) (hv : EntryValues v xs w)
    (h : Runs (prefixSize n w) (countFee n R w) (countProgram n R w) v)
    (hj : j<n*R) : Encodes v w (countBus n w j) (partitionVal xs R j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Forward TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem lowFlag_fast (hl : Fast l) (hf : Fast f) : TableBits (fun q => lowFlag (l q) (f q)) := by sorry

theorem stepCountCost_fast (he : Fast e) : Fast (fun q => stepCountCost (e q)) := by sorry

theorem stepCountRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => stepCountRows (l q) (f q) (e q) (g q) (S q) (T q)) := by sorry

theorem prefixSize_fast (hl : Fast l) (he : Fast e) :
    Fast (fun q => prefixSize (l q) (e q)) := by sorry

theorem countSize_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => countSize (l q) (f q) (e q)) := by sorry

theorem countFee_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => countFee (l q) (f q) (e q)) := by sorry

theorem countLoc_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => countLoc (l q) (e q) (i q)) := by sorry

theorem countBus_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => countBus (l q) (e q) (i q)) := by sorry

theorem priorBus_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => priorBus (l q) (f q) (e q) (i q)) := by sorry

theorem countProgram_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableRows (fun q => countProgram (l q) (f q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Changed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem changed_before (n w : ℕ) : Accepts (n+changedCost w) (w+w) (changedOut n w) := by sorry

theorem changed_safe (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (hu : Accepts n (w+w) Z) (r : ℕ) : Live n (changedCost w) (changedRows n z w r X Y Z) := by sorry

theorem recovered_step (xs : List ℕ) (w i r : ℕ) (hi : i<xs.length) :
    (if pathCount xs i r = pathCount xs (i+1) r then recovered xs w i r
      else field w (pathCount xs i r) r) = recovered xs w i (r+1) := by sorry

theorem changed_run {i r : ℕ} (hu : RowsValid xs m R w) (hi : i<m) (hr : r<R)
    (hz : FixedPair v z) (hx : Encodes v w X (pathCount xs i r))
    (hy : Encodes v w Y (pathCount xs (i+1) r))
    (hv : Encodes v (w+w) Z (recovered xs w i r))
    (h : Runs n (changedCost w) (changedRows n z w r X Y Z) v) :
    Encodes v (w+w) (changedOut n w) (recovered xs w i (r+1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (changeLoc n R w k) (w+w) (changeBus n R w j) := by sorry

theorem changeInput_safe (hj : j<n*R) (w k : ℕ) :
    Accepts (changeLoc n R w k) w (wordAt 0 w j) := by sorry

theorem changePrior_safe (hj : j<n*R) (w : ℕ) :
    Accepts (changeLoc n R w j) w (changePrior n R w j) := by sorry

theorem changeLast_safe (n R w j : ℕ) :
    Accepts (changeLoc n R w j) (w+w) (changeLast n R w j) := by sorry

theorem changeProgram_safe (n R w : ℕ) :
    Live (countSize n R w) (changeFee n R w) (changeProgram n R w) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Reverse Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Encodes v w (wordAt 0 w (r+R*i)) (pathCount xs (i+1) r) := by sorry

theorem previousValue {i r : ℕ} (hx : RowsValid xs n R w) (hv : PartitionValues v xs R w)
    (hz : FixedPair v (countSize n R w)) (hi : i<n) (hr : r<R) :
    Encodes v w (changePrior n R w (r+R*i)) (pathCount xs i r) := by sorry

theorem changeProgram_cell {i : ℕ} (hx : RowsValid xs n R w)
    (hv : PartitionValues v xs R w)
    (h : Runs (countSize n R w) (changeFee n R w) (changeProgram n R w) v)
    (hi : i<n) (r : ℕ) (hr : r<R) :
    Encodes v (w+w) (changeBus n R w (r+R*i)) (recovered xs w i (r+1)) := by sorry

theorem changeProgram_run {i : ℕ} (hx : RowsValid xs n R w)
    (hv : PartitionValues v xs R w)
    (h : Runs (countSize n R w) (changeFee n R w) (changeProgram n R w) v)
    (hi : i<n) : Encodes v (w+w) (changeResult n R w i) (entryVal xs w i) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Reverse TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem changedCost_fast (he : Fast e) : Fast (fun q => changedCost (e q)) := by sorry

theorem changedRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun q => changedRows (l q) (f q) (e q) (g q) (S q) (T q) (U q)) := by sorry

theorem changeFee_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => changeFee (l q) (f q) (e q)) := by sorry

theorem changeLoc_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    Fast (fun q => changeLoc (l q) (f q) (e q) (i q)) := by sorry

theorem changeBus_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => changeBus (l q) (f q) (e q) (i q)) := by sorry

theorem changePrior_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => changePrior (l q) (f q) (e q) (i q)) := by sorry

theorem changeLast_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => changeLast (l q) (f q) (e q) (i q)) := by sorry

theorem changeProgram_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableRows (fun q => changeProgram (l q) (f q) (e q)) := by sorry

theorem changeResult_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => changeResult (l q) (f q) (e q) (i q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Encodes v w (wordAt 0 w j) (a j) := by sorry

theorem listWord_output {a : ℕ → ℕ} {B : DataBank}
    (h : ∀ j<n, Encodes v w (B j) (a j)) :
    Reads v (interleave w B) (listWords n w a) := by sorry

theorem prefixCountPort_safe (n R w : ℕ) :
    Accepts (prefixSize n w + countFee n R w) (countSize n R w) (prefixCountPort n w) := by sorry

theorem changePort_safe (n R w : ℕ) (hp : 0<R) :
    Accepts (countSize n R w + changeFee n R w) (prefixSize n w) (changePort n R w) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem prefix_span (n R w : ℕ) : prefixSize n w+countSize n R w ≤ prefixRoom n R w := by sorry

theorem prefixWindow (hn : 0<n) (hR : 0<R) (hw : 0<w) :
    Windows (prefixRoom n R w) 0 (prefixSize n w) (prefixSize n w) (countSize n R w)
      (prefixSize n w+countSize n R w) (countFee n R w) := by sorry

theorem inverseWindow (hn : 0<n) (R : ℕ) (hw : 0<w) :
    Windows (prefixRoom n R w) 0 (countSize n R w) (countSize n R w) (prefixSize n w)
      (countSize n R w+prefixSize n w) (changeFee n R w) := by sorry

def prefixForward (hn : 0<n) (hR : 0<R) (hw : 0<w) :=
  windowEmit (prefixWindow hn hR hw) (countProgram_safe n R w) (prefixCountPort_safe n R w)

def prefixInverse (hn : 0<n) (hR : 0<R) (hw : 0<w) :=
  windowEmit (inverseWindow hn R hw) (changeProgram_safe n R w) (changePort_safe n R w hR)

def prefixCircuit (hn : 0<n) (hR : 0<R) (hw : 0<w) :=
  frontBridge (prefix_span n R w) (prefixForward hn hR hw) (prefixInverse hn hR hw)

theorem forwardTransfer (hn : 0<n) (hR : 0<R) (hw : 0<w) (hx : RowsValid xs n R w) :
    Transfer (prefixForward hn hR hw) 0 (prefixSize n w) (prefixSize n w + countSize n R w)
      (countFee n R w) (entryBits xs n w) (partitionBits xs n R w) := by sorry

theorem inverseTransfer (hn : 0<n) (hR : 0<R) (hw : 0<w) (hx : RowsValid xs n R w) :
    Transfer (prefixInverse hn hR hw) 0 (countSize n R w) (countSize n R w + prefixSize n w)
      (changeFee n R w) (partitionBits xs n R w) (entryBits xs n w) := by sorry

theorem prefixFit (n R w : ℕ) : prefixSize n w ≤ prefixRoom n R w := by sorry

theorem countFit (n R w : ℕ) : countSize n R w ≤ prefixRoom n R w := by sorry

theorem prefixCircuit_run (hn : 0<n) (hR : 0<R) (hw : 0<w) (hx : RowsValid xs n R w) :
    run (prefixCircuit hn hR hw) (ReachPad (prefixFit n R w) (ket (entryBits xs n w))) =
      ReachPad (countFit n R w) (ket (partitionBits xs n R w)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Bridge TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => prefixRoom (l q) (f q) (e q)) := by sorry

theorem prefixCountPort_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => prefixCountPort (l q) (e q)) := by sorry

theorem changePort_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableBits (fun q => changePort (l q) (f q) (e q)) := by sorry

theorem prefixForward_print (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : ∀ q, 0 < l q) (hR : ∀ q, 0 < f q) (hw : ∀ q, 0 < e q) :
    Uniform parameters (fun q => prefixRoom (l q) (f q) (e q))
      (fun q => prefixForward (hn q) (hR q) (hw q)) := by sorry

theorem prefixInverse_print (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : ∀ q, 0 < l q) (hR : ∀ q, 0 < f q) (hw : ∀ q, 0 < e q) :
    Uniform parameters (fun q => prefixRoom (l q) (f q) (e q))
      (fun q => prefixInverse (hn q) (hR q) (hw q)) := by sorry

theorem prefixCircuit_print (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : ∀ q, 0 < l q) (hR : ∀ q, 0 < f q) (hw : ∀ q, 0 < e q) :
    Uniform parameters (fun q => prefixRoom (l q) (f q) (e q))
      (fun q => prefixCircuit (hn q) (hR q) (hw q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Tableau
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem entryRows_length (P : SYT μ) : (entryRows P).length=n := by sorry

theorem entryRows_row (P : SYT μ) (i : Fin n) :
    rowVal (entryRows P) i.val = (row (P.val.symm i)).val := by sorry

theorem path_insert (P : SYT μ) (i : Fin n) :
    Tableaux.path P (i.val+1) = insert (P.val.symm i) (Tableaux.path P i.val) := by sorry

theorem entryRows_valid (P : SYT μ) (hh : Tableaux.height μ ≤ R) (hu : R≤n) (hw : n<2^w) :
    RowsValid (entryRows P) n R w := by sorry

theorem tableau_count (P : SYT μ) (j : ℕ) (hj : j≤n) (r : ℕ) :
    pathCount (entryRows P) j r =
    ((Tableaux.path P j).filter fun a => (row a).val = r).card := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Column
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    P.val a < P.val b ↔ col a < col b := by sorry

theorem earlier_cells (P : SYT μ) (b : Cell μ) :
    ((Tableaux.path P (P.val b).val).filter fun a => (row a).val = (row b).val).card =
      (col b).val := by sorry

theorem entryRows_col (P : SYT μ) (i : Fin n) :
    colVal (entryRows P) i.val = (col (P.val.symm i)).val := by sorry

theorem entryRows_pair (P : SYT μ) (w : ℕ) (i : Fin n) :
    entryVal (entryRows P) w i.val =
      field w (col (P.val.symm i)).val (row (P.val.symm i)).val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (prefixCircuit hn hR hw).length ≤ 1000*n*R*(w+1) := by sorry

theorem prefix_bits_log (hn : 2≤n) :
    (bits n:ℝ)+1 ≤ (4/Real.log 2)*Real.log n := by sorry

def prefixConstant := 1000*(4/Real.log 2)
theorem prefixConstant_pos : 0<prefixConstant := by sorry

theorem prefixCircuit_cost (hn : 2≤n) (hR : 0<R) (hw : 0<bits n) :
    ((prefixCircuit (show 0<n by omega) hR hw).length:ℝ) ≤
      prefixConstant*(n:ℝ)*R*Real.log n := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Entries
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem prefix_digits (n : ℕ) : n < 2^bits n := by sorry

theorem prefix_positive (hn : 0<n) : 0<bits n := by sorry

def orderedBits (P : SYT μ) := entryBits (entryRows P) n (bits n)
def sequenceBits (P : SYT μ) (R : ℕ) := partitionBits (entryRows P) n R (bits n)

theorem listWords_at (A : ℕ → ℕ) (i : Fin n) (b : Fin w) :
    listWords n w A ⟨b.val+w*i.val,cell_limit i.isLt b.isLt⟩ = (A i.val).testBit b.val := by sorry

theorem orderedBits_at (P : SYT μ) (i : Fin n) (b : Fin (bits n + bits n)) :
    orderedBits P ⟨b.val+(bits n+bits n)*i.val,cell_limit i.isLt b.isLt⟩ =
      if b.val<bits n then (row (P.val.symm i)).val.testBit b.val
      else (col (P.val.symm i)).val.testBit (b.val-bits n) := by sorry

theorem sequenceBits_at (P : SYT μ) (i : Fin n) (r : Fin R) (b : Fin (bits n)) :
    sequenceBits P R ⟨b.val + bits n*(r.val+R*i.val),
      cell_limit (cell_limit i.isLt r.isLt) b.isLt⟩ =
      (((Tableaux.path P (i.val+1)).filter fun a => (row a).val = r.val).card).testBit b.val := by sorry

theorem prefixCircuit_action (hn : 0<n) (hR : 0<R) (hu : R≤n) (P : SYT μ)
    (hh : Tableaux.height μ ≤ R) :
    let F := prefixCircuit hn hR (prefix_positive hn)
    let x := ReachPad (prefixFit n R (bits n)) (ket (orderedBits P))
    let y := ReachPad (countFit n R (bits n)) (ket (sequenceBits P R))
    run F x = y ∧ run (dagger F) y = x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Conversion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem degree_positive (q : ℕ) : 0<degree q := by sorry

theorem rowCapacity_pos (q : ℕ) : 0<rowCapacity q := by sorry

def prefixQFTCodec (q : ℕ) : Circuit (prefixWidth q) :=
  prefixCircuit (degree_positive q) (rowCapacity_pos q) (prefix_positive (degree_positive q))

theorem paired_binary {g : ℕ → ℕ → ℕ} {u v : ℕ×ℕ → ℕ}
    (hf : Fast (fun x : ℕ×ℕ => g x.1 x.2)) (hu : Fast u) (hv : Fast v) :
    Fast (fun x : ℕ×ℕ => g (u x) (v x)) := by sorry

theorem pathRequest_fast : Fast (fun a : ℕ × ℕ => pathRequest a.1 a.2) := by sorry

theorem pathRequest_eq (hn : 2≤n) (hR : 0<R) :
    degree (pathRequest n R)=n ∧ rowCapacity (pathRequest n R)=R := by sorry

theorem rowCapacity_fast : Fast rowCapacity := by sorry

theorem prefixWidth_fast : Fast prefixWidth := by sorry

theorem prefixCodec_print : Uniform parameters prefixWidth prefixQFTCodec := by sorry

theorem prefixCodec_cost (q : ℕ) :
    ((prefixQFTCodec q).length:ℝ) ≤ prefixConstant*degree q*rowCapacity q*Real.log (degree q) := by sorry

def PrefixPair (n R : ℕ) (U : Circuit (prefixRoom n R (bits n))) : Prop :=
  R ≤ n → ∀ {μ : Shape n}, ∀ P : SYT μ, Tableaux.height μ ≤ R →
    let x := ReachPad (prefixFit n R (bits n)) (ket (orderedBits P))
    let y := ReachPad (countFit n R (bits n)) (ket (sequenceBits P R))
    run U x = y ∧ run (dagger U) y = x

theorem prefixPair_exact (hn : 0<n) (hr : 0<R) :
    PrefixPair n R (prefixCircuit hn hr (prefix_positive hn)) := by sorry

theorem prefixCodec_exact (q : ℕ) :
    PrefixPair (degree q) (rowCapacity q) (prefixQFTCodec q) := by sorry

theorem prefixCodec_inverse : Uniform parameters prefixWidth (fun q => dagger (prefixQFTCodec q)) := by sorry

theorem prefix_conversion :
    Fast (fun a : ℕ × ℕ => pathRequest a.1 a.2) ∧ Fast prefixWidth ∧
    Uniform parameters prefixWidth prefixQFTCodec ∧
    Uniform parameters prefixWidth (fun q => dagger (prefixQFTCodec q)) ∧
    ∀ q : ℕ, ((prefixQFTCodec q).length:ℝ) ≤
        prefixConstant*degree q*rowCapacity q*Real.log (degree q) ∧
      ((dagger (prefixQFTCodec q)).length:ℝ) ≤
        prefixConstant*degree q*rowCapacity q*Real.log (degree q) ∧
      PrefixPair (degree q) (rowCapacity q) (prefixQFTCodec q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Standard Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (pathSpan n+2) (fullStride n) (stretchOne n j) := by sorry

theorem cropOne_safe (hj : j<n) :
    Accepts (prefixSize n (bits n)+2) (rawStride n) (cropOne n j) := by sorry

theorem stretchCoordinates_safe (n : ℕ) :
    Accepts (pathSpan n+2) (prefixSize n (bits n)) (stretchCoordinates n) := by sorry

theorem cropCoordinates_safe (n : ℕ) :
    Accepts (prefixSize n (bits n)+2) (pathSpan n) (cropCoordinates n) := by sorry

theorem stretchCoordinates_run (P : SYT μ) :
    (tapRule (stretchCoordinates_safe n)).Maps (code (path P)) (orderedBits P) := by sorry

theorem cropCoordinates_run (P : SYT μ) :
    (tapRule (cropCoordinates_safe n)).Maps (orderedBits P) (code (path P)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Standard Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem standardSpan (n : ℕ) : pathSpan n+prefixSize n (bits n)+2 < standardRoom n := by sorry

theorem standardPath (hn : 2≤n) : 0<pathSpan n := by sorry

theorem standardOrdered (hn : 2≤n) : 0<prefixSize n (bits n) := by sorry

def standardLift (hn : 2≤n) :=
  wireBridge (tapRule (stretchCoordinates_safe n)) (tapRule (cropCoordinates_safe n))
    (standardPath hn) (standardOrdered hn) (standardSpan n)

theorem standardFit (n : ℕ) : pathSpan n ≤ standardRoom n := by sorry

theorem orderedFit (n : ℕ) : prefixSize n (bits n) ≤ standardRoom n := by sorry

theorem standardLift_run (hn : 2≤n) (P : SYT μ) :
    run (standardLift hn) (ReachPad (standardFit n) (ket (code (path P)))) =
      ReachPad (orderedFit n) (ket (orderedBits P)) := by sorry

theorem standardLift_fee (hn : 2≤n) :
    (standardLift hn).length ≤ 24*2 + pathSpan n+2*prefixSize n (bits n) := by sorry

def standardWidth (n R : ℕ) := standardRoom n+prefixRoom n R (bits n)
theorem liftRoom (n R : ℕ) : standardRoom n ≤ standardWidth n R := by sorry

theorem pathRoom (n R : ℕ) : prefixRoom n R (bits n) ≤ standardWidth n R := by sorry

theorem pathInput (n R : ℕ) : pathSpan n ≤ standardWidth n R := by sorry

theorem pathOutput (n R : ℕ) : countSize n R (bits n) ≤ standardWidth n R := by sorry

theorem pathMid (n R : ℕ) : prefixSize n (bits n) ≤ standardWidth n R := by sorry

theorem stdNonzero (hn : 2≤n) : 0<n := by sorry

def standardConvert (hn : 2≤n) (hr : 0<R) : Circuit (standardWidth n R) :=
  widen (liftRoom n R) (standardLift hn) ++
  widen (pathRoom n R) (prefixCircuit (stdNonzero hn) hr (prefix_positive (stdNonzero hn)))

theorem standardConvert_run (hn : 2≤n) (hr : 0<R) (hu : R≤n) (P : SYT μ)
    (hh : Tableaux.height μ ≤ R) :
    run (standardConvert hn hr) (ReachPad (pathInput n R) (ket (code (path P)))) =
      ReachPad (pathOutput n R) (ket (sequenceBits P R)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Standard Lift TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    TableBits (fun q => stretchCoordinates (l q)) := by sorry

theorem cropCoordinates_fast (hl : Fast l) :
    TableBits (fun q => cropCoordinates (l q)) := by sorry

theorem standardRoom_fast : Fast standardRoom := by sorry

theorem standardWidth_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => standardWidth (l q) (f q)) := by sorry

theorem standardLift_print (hl : Fast l) (hn : ∀ q, 2≤l q) :
    Uniform parameters (fun q => standardRoom (l q)) (fun q => standardLift (hn q)) := by sorry

theorem standardConvert_print (hl : Fast l) (hf : Fast f) (hn : ∀ q, 2≤l q) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => standardWidth (l q) (f q))
      (fun q => standardConvert (hn q) (hr q)) := by sorry

theorem standardCodec_uniform :
    Fast (fun q => standardWidth (degree q) (rowCapacity q)) ∧
    Uniform parameters (fun q => standardWidth (degree q) (rowCapacity q))
      (fun q => standardConvert (degree_ge q) (rowCapacity_pos q)) ∧
    Uniform parameters (fun q => standardWidth (degree q) (rowCapacity q))
      (fun q => dagger (standardConvert (degree_ge q) (rowCapacity_pos q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Standard Reach
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem smallPath_le (n : ℕ) : pathSpan n ≤ prefixSize n (bits n) := by sorry

theorem standardWidth_le (hn : 2≤n) (hr : 0<R) : standardWidth n R ≤ standardBudget n R := by sorry

theorem standardConvert_fee (hn : 2≤n) (hr : 0<R) :
    (standardConvert hn hr).length ≤ standardBudget n R := by sorry

def standardOut (l : SchurLabel n d) := sequenceBits l.2.2 (min n d)
def standardIn (l : SchurLabel n d) := code (LabelConversion.standard l)

theorem standard_height (l : SchurLabel n d) : Tableaux.height l.1 ≤ min n d := by sorry

theorem standardReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (standardIn l))
      (fun l => ket (standardOut l)) (standardBudget n (min n d)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    code (fullOutput l) = comparisonMiddle l := by sorry

theorem occupiedReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (SchurCode.output l))
      (fun l => ket (comparisonMiddle l)) (3*LabelConversion.budget n d) := by sorry

theorem prefixReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (comparisonMiddle l))
      (fun l => ket (comparisonOutput l)) (standardBudget n (min n d)) := by sorry

theorem comparisonReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (SchurCode.output l))
      (fun l => ket (comparisonOutput l)) (comparisonBudget n d) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    standardBudget n R ≤ 3300*(n*R)*(Nat.clog 2 n)^4 := by sorry

theorem comparisonBudget_le (hn : 2≤n) (d : ℕ) :
    comparisonBudget n d ≤ comparisonOrder n d := by sorry

theorem comparison_move (hn : 2≤n) (hd : 2≤d) :
    RectShift.Move (fun l : SchurLabel n d => ket (SchurCode.output l))
      (fun l => ket (comparisonOutput l)) (comparisonOrder n d) 0 := by sorry

theorem comparison_inverse (hn : 2≤n) (hd : 2≤d) :
    RectShift.Move (fun l : SchurLabel n d => ket (comparisonOutput l))
      (fun l => ket (SchurCode.output l)) (comparisonOrder n d) 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (∑ l : SchurLabel n d, y.val (SchurCode.output l) • ket (SchurCode.output l)) = y.val := by sorry

theorem occupiedCircuit (hn : 2≤n) (hd : 2≤d) :
    ∃ N, ∃ h₁ : Krovi.B n d ≤ N, ∃ h₂ : outputSize n d ≤ N,
    N ≤ Krovi.B n d + comparisonOrder n d ∧ N ≤ outputSize n d + comparisonOrder n d ∧
    ∃ U : Circuit N, U.length ≤ comparisonOrder n d ∧
    ∀ y : Target n d, run U (ReachPad h₁ y.val) = ReachPad h₂ (onOccupied y) ∧
      run (dagger U) (ReachPad h₂ (onOccupied y)) = ReachPad h₁ y.val := by sorry

theorem onOccupied_norm (hn : 2≤n) (hd : 2≤d) (y : Target n d) : ‖onOccupied y‖ = ‖y‖ := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hu : ∀ x, ‖x‖ = 1 → ‖u x - v x‖ ≤ ε/2) : visibleChannels h u v ε := by sorry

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
    OccupiedAccurate hn hd hi ho U ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Compose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    OccupiedBound hn hd (G+comparisonOrder n d) ε := by sorry

theorem OccupiedBound.mono {hn : 2≤n} {hd : 2≤d} {H : ℝ} (h : OccupiedBound hn hd G ε)
    (hG : G≤H) : OccupiedBound hn hd H ε := by sorry

theorem comparison_after_task (hn : 2≤n) (hd : 2≤d) (he : 0≤ε)
    (h : (GateBounds.schur Main.data n d).has G (ε/2)) :
    OccupiedBound hn hd (G+comparisonOrder n d) ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem conversionFactor_pos (hβ : 0<β) : 0<conversionFactor β := by sorry

theorem comparisonOrder_rate (hβ : 0<β) (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10)
    (hdn : (d:ℝ) ≤ (n:ℝ)^β) :
    (comparisonOrder n d:ℝ) ≤ conversionFactor β*(n:ℝ)^2*Real.log (n/ε)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Replacement
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (A+K)*(n:ℝ)^2*Real.sqrt n*L^(s+5) := by sorry

theorem replacement_occupied (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      (d:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
      OccupiedBound hn hd (K*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^s) ε := by sorry

theorem replacement_occupied_cubic (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      (d:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
      OccupiedBound hn hd (K*(n:ℝ)^3*Real.log (n/ε)^s) ε := by sorry

theorem occupied_large_alphabet (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∃ s : ℕ, ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      (d:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
      (n:ℝ)*Real.sqrt n ≤ ((min n d:ℕ):ℝ)^4 →
      OccupiedBound hn hd (K*n*((min n d:ℕ):ℝ)^4*Real.log (n/ε)^s) ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Occupied Main
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    OccupiedBound hn hd (G+comparisonOrder n d) ε := by sorry

theorem main_occupied {τ : ℝ} (h : FourierSchur.Uniform.statement Main.data τ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      0<ε → ε≤1/10 → OccupiedBound hn hd (occupiedAddition τ n d C c ε) ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coordinate Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem reverseFields_safe (a b : ℕ) : Accepts (a+b+2) (b+a) (reverseFields a b) := by sorry

theorem reverseFields_run (x : Bits n) (y : Bits m) :
    (tapRule (reverseFields_safe n m)).Maps (join x y) (join y x) := by sorry

theorem reverseFields_fast (hl : Fast l) (hf : Fast f) :
    TableBits (fun q => reverseFields (l q) (f q)) := by sorry

def swapWidth (n m : ℕ) := n+m+(m+n)+3
theorem swapWidth_fast (hl : Fast l) (hf : Fast f) : Fast (fun q => swapWidth (l q) (f q)) := by sorry

theorem swapSpace (n m : ℕ) : n+m+(m+n)+2 < swapWidth n m := by sorry

def fieldExchange (hn : 0<n) (hm : 0<m) :=
  wireBridge (tapRule (reverseFields_safe n m)) (tapRule (reverseFields_safe m n))
    (Nat.add_pos_left hn _) (Nat.add_pos_left hm _) (swapSpace n m)
theorem fieldExchange_print (hl : Fast l) (hf : Fast f)
    (hn : ∀ q, 0<l q) (hm : ∀ q, 0<f q) :
    Uniform parameters (fun q => swapWidth (l q) (f q)) (fun q => fieldExchange (hn q) (hm q)) := by sorry

theorem fieldExchange_run (hn : 0<n) (hm : 0<m) (h : swapWidth n m ≤ N)
    (x : Bits n) (y : Bits m) :
    run (widen h (fieldExchange hn hm)) (basisPad N (join x y)) = basisPad N (join y x) := by sorry

theorem fieldExchange_fee (hn : 0<n) (hm : 0<m) :
    (fieldExchange hn hm).length ≤ 24*2 + (n+m)+2*(m+n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Two Paths
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem dualFirst (n m k : ℕ) : n+k ≤ dualWidth n m k := by sorry

theorem dualSecond (n m k : ℕ) : swapWidth n m ≤ dualWidth n m k := by sorry

theorem dualThird (n m k : ℕ) : m+k ≤ dualWidth n m k := by sorry

theorem dualLast (n m k : ℕ) : swapWidth m m ≤ dualWidth n m k := by sorry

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
      basisPad (dualWidth n m k) (join y y') := by sorry

theorem dualCircuit_fee (hn : 0<n) (hm : 0<m) (U : Circuit k) :
    (dualCircuit hn hm U).length ≤ 2*U.length+96+3*n+9*m := by sorry

theorem dualWidth_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => dualWidth (l q) (f q) (e q)) := by sorry

theorem dualCircuit_print {C : ∀ q, Circuit (e q)} (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : ∀ q, 0<l q) (hm : ∀ q, 0<f q) (hc : Uniform parameters e C) :
    Uniform parameters (fun q => dualWidth (l q) (f q) (e q))
      (fun q => dualCircuit (hn q) (hm q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Codec
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem sequenceSize_pos (hn : 2≤n) : 0<sequenceSize n := by sorry

def twinSize (n : ℕ) := dualWidth (pathSpan n) (sequenceSize n) (standardWidth n n)
def twinCircuit (hn : 2≤n) : Circuit (twinSize n) :=
  dualCircuit (standardPath hn) (sequenceSize_pos hn) (standardConvert hn (stdNonzero hn))
def twinBits (L : FourierLabel n) := join (sequenceBits L.2.1 n) (sequenceBits L.2.2 n)

theorem twinInput (n : ℕ) : labelBits n ≤ twinSize n := by sorry

theorem twinOutput (n : ℕ) : sequenceSize n+sequenceSize n ≤ twinSize n := by sorry

theorem shape_short (μ : Shape n) : Tableaux.height μ ≤ n := by sorry

def BasisConversion (F : Circuit N) (x : Bits n) (y : Bits m) :=
  run F (basisPad N x) = basisPad N y

theorem dualBasis (hn : 0<n) (hm : 0<m) (U : Circuit k)
    {x x' : Bits n} {y y' : Bits m} (hi : n≤k) (ho : m≤k)
    (h : run U (ReachPad hi (ket x)) = ReachPad ho (ket y))
    (h' : run U (ReachPad hi (ket x')) = ReachPad ho (ket y')) :
    BasisConversion (dualCircuit hn hm U) (join x x') (join y y') := by sorry

theorem twinCircuit_exact (hn : 2≤n) (L : FourierLabel n) :
    BasisConversion (twinCircuit hn) (code (label L)) (twinBits L) := by sorry

theorem BasisConversion.padded {U : Circuit N} {x : Bits n} {y : Bits m}
    (h : BasisConversion U x y) (hi : n≤N) (ho : m≤N) :
    run U (ReachPad hi (ket x)) = ReachPad ho (ket y) ∧
    run (dagger U) (ReachPad ho (ket y)) = ReachPad hi (ket x) := by sorry

theorem sequenceSize_fast : Fast sequenceSize := by sorry

theorem twinSize_fast : Fast twinSize := by sorry

theorem twinCircuit_print (hl : Fast l) (hn : ∀ q, 2≤l q) :
    Uniform parameters (fun q => twinSize (l q)) (fun q => twinCircuit (hn q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (twinCircuit hn).length ≤ 2400*n*n*(bits n+1) := by sorry

theorem twin_cost (hn : 2≤n) :
    ((twinCircuit hn).length:ℝ) ≤ (2400*(4/Real.log 2))*(n:ℝ)^2*Real.log n := by sorry

theorem BasisConversion.linear {I : Type} [Fintype I] {U : Circuit N}
    {x : I → Bits n} {y : I → Bits m} (h : ∀ i, BasisConversion U (x i) (y i))
    (hi : n≤N) (ho : m≤N) (a : I → ℂ) :
    run U (ReachPad hi (∑ i, a i • ket (x i))) = ReachPad ho (∑ i, a i • ket (y i)) := by sorry

def prefixSpectrum (x : Tableaux.Perm n → ℂ) : Space (sequenceSize n+sequenceSize n) :=
  ∑ L : FourierLabel n, SmallFourier.transform x L • ket (twinBits L)

theorem twinSpectrum {U : Circuit (twinSize n)}
    (h : ∀ L : FourierLabel n, BasisConversion U (code (label L)) (twinBits L))
    (x : Tableaux.Perm n → ℂ) :
    run U (ReachPad (twinInput n) (SmallLayer.fourier n (SmallConvert.coef x))) =
      ReachPad (twinOutput n) (prefixSpectrum x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem pairedRoom_fast : Fast pairedRoom := by sorry

theorem firstRoom (q : ℕ) : peelRoom q ≤ pairedRoom q := by sorry

theorem mainRoom (q : ℕ) : work q ≤ pairedRoom q := by sorry

theorem lastRoom (q : ℕ) : twinSize (degree q) ≤ pairedRoom q := by sorry

def pairedQFT (q : ℕ) :=
  widen (firstRoom q) (peel q) ++ widen (mainRoom q) (generatedQFT q) ++
    widen (lastRoom q) (twinCircuit (degree_ge q))

theorem pairedQFT_print : Uniform parameters pairedRoom pairedQFT := by sorry

theorem pairedQFT_fee (q : ℕ) :
    (pairedQFT q).length = (peel q).length + (generatedQFT q).length + (twinCircuit (degree_ge q)).length := by sorry

def imageSum (x : Perm n → ℂ) := ∑ g, x g • ket (imageBits (bits n) g)
def PairedAction (n : ℕ) (U : Circuit N) (δ : ℝ) : Prop :=
  ∃ a : n*bits n ≤ N, ∃ b : sequenceSize n+sequenceSize n ≤ N, ∀ x : Perm n → ℂ,
    ‖run U (ReachPad a (imageSum x)) - ReachPad b (prefixSpectrum x)‖ ≤ δ * ‖coef x‖ ∧
    ‖run (dagger U) (ReachPad b (prefixSpectrum x)) - ReachPad a (imageSum x)‖ ≤ δ * ‖coef x‖

theorem sandwichError {A B : Circuit N} {C : Circuit k} {x y : Space N} {u v : Space k}
    (h : k≤N) (ha : run A x = ReachPad h u) (hb : run B (ReachPad h v) = y)
    (hc : ‖run C u - v‖ ≤ δ) :
    ‖run (A++widen h C++B) x - y‖ ≤ δ ∧ ‖run (dagger (A++widen h C++B)) y - x‖ ≤ δ := by sorry

theorem pairedVia (A : Circuit m) (B : Circuit (twinSize n)) (C : Circuit k)
    (ha : m≤N) (hc : k≤N) (hb : twinSize n ≤ N)
    (hi : n*bits n ≤ m) (hj : SmallDigits.size n ≤ m)
    (hf : ∀ L : FourierLabel n, BasisConversion B (code (label L)) (twinBits L))
    (hp : ∀ x : Perm n → ℂ, run A (ReachPad hi
      (∑ g, x g • ket (imageBits (bits n) g))) =
      ReachPad hj (SmallDigits.input (coef x)))
    (hu : SmallQFT.Action n k C δ) :
    PairedAction n (widen ha A ++ widen hc C ++ widen hb B) δ := by sorry

theorem pairedQFT_run (q : ℕ) (ha : SmallQFT.Action (degree q) (work q) (generatedQFT q) δ) :
    PairedAction (degree q) (pairedQFT q) δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem pairFactor_pos (hA : 0<A) : 0<pairFactor A := by sorry

theorem pairLog (hn : 2≤n) (he : 0<δ) (hu : δ≤1/2) :
    0 ≤ Real.log n ∧ Real.log n ≤ Real.log (n/δ) ∧ 1 ≤ Real.log (n/δ) := by sorry

theorem pairedCostRate (hn : 2≤n) (he : 0<δ) (hu : δ≤1/2) (hA : 0<A) (s : ℕ) :
    codecConstant*(n:ℝ)^2*Real.log n^3 + A*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^s +
      (2400*(4/Real.log 2))*(n:ℝ)^2*Real.log n ≤
    pairFactor A*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^(s+3) := by sorry

theorem pairedFee (hq : degree q=n) (hn : 2≤n) (he : 0<δ) (hu : δ≤1/2) (hA : 0<A)
    (hg : ((generatedQFT q).length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^s) :
    ((pairedQFT q).length:ℝ) ≤ pairFactor A*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^(s+3) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Twin Comparison
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PairedAction n (pairedQFT q) δ := by sorry

theorem unrestricted_comparison :
    Fast (fun a : ℕ × ℕ => request a.1 a.2) ∧ Fast pairedRoom ∧
    Uniform parameters pairedRoom pairedQFT ∧
    Uniform parameters pairedRoom (fun q => dagger (pairedQFT q)) ∧
    ∃ K : ℝ, 0<K ∧ ∃ s : ℕ, ∀ (n : ℕ) (δ : ℝ), 2≤n → 0<δ → δ≤1/2 →
      let q := request n (SmallQFT.accuracy δ)
      ((pairedQFT q).length:ℝ) ≤ K*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^s ∧
      ((dagger (pairedQFT q)).length:ℝ) ≤ K*(n:ℝ)^2*Real.sqrt n*Real.log (n/δ)^s ∧
      PairedAction n (pairedQFT q) δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Rename
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    sorted (e ∘ x) = e ∘ sorted x := by sorry

theorem letters_lift (he : StrictMono e) (G : SSYT s d) :
    letters (letterLift he G) = e ∘ letters G := by sorry

theorem refine_lift_iff (he : StrictMono e) (G : SSYT s d) (P : SYT s) :
    Refines (letterLift he G) P ↔ Refines G P := by sorry

theorem left_cancel_letters (he : StrictMono e) {x y : Word n d} :
    e ∘ x = e ∘ y ↔ x = y := by sorry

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
    (Canonical.vectors s (letterLift he G)).coeff = (Canonical.vectors s G).coeff := by sorry

def stabilizerLift (he : StrictMono e) (x : Word n d) : stabilizer (e ∘ x) ≃ stabilizer x where
  toFun g := ⟨g.val,(left_cancel_letters he).mp g.property⟩
  invFun g := ⟨g.val,(left_cancel_letters he).mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coset_lift (he : StrictMono e) (x y : Word n d) (g : Perm n) :
    coset n D (e ∘ y,g) (e ∘ x) = coset n d (y,g) x := by sorry

theorem amplitude_lift (he : StrictMono e) (G : SSYT s d) (P : SYT s) (x : Word n d) :
    CanonicalGT.amplitude (letterLift he G) P (e ∘ x) = CanonicalGT.amplitude G P x := by sorry

end FourierSchur.SmallUniform

end
end
