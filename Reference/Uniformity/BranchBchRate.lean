import Reference.Uniformity.StageIOBounds
import Reference.SchurTransform.TrimmingCost
import Reference.Uniformity.DenseIOLayoutMap
import Reference.Uniformity.GridOffset
import Reference.Recursion.RecursiveTransformFrontOrder

-- Small Uniform Chronology Branch Bch Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The conversion and compact circuits fit the stated n min(n,d)^4 polylogarithmic bound -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

variable {κ β L : ℝ}

theorem bch_conversion_cost (hn : 2≤n) (hd : 2≤D) :
    comparisonOrder n D ≤ 96000000006600*bchAmount n D*(Nat.clog 2 n)^4 := by sorry

theorem bch_conversion_rate (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10) :
    (comparisonOrder n D:ℝ) ≤ bchCost n D * (96000000006600*3^4*Real.log (n/ε)^5) := by sorry

theorem bch_alphabet_rate (hβ : 0<β) (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10)
    (hD : (D:ℝ)≤(n:ℝ)^β) :
    bchCost n D ≤ (2*β+2)*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε) := by sorry

def bchFactor (β : ℝ) :=
  (2*β+2)*(bchConstant*8^5+96000000006600*3^4)

theorem bchFactor_pos (hβ : 0<β) : 0<bchFactor β := by sorry

theorem bch_full_rate (hβ : 0<β) (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10)
    (hD : (D:ℝ)≤(n:ℝ)^β) :
    ((bchProgram (schurTighter (bchRequest n D ε))).length:ℝ)+comparisonOrder n D ≤
      bchFactor β*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε)^6 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bch Dual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The identical uniform circuit and its adjoint satisfy both channel inequalities -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

variable {κ β L : ℝ}

def bchCompact (n D : ℕ) (ε : ℝ) := bchProgram (schurTighter (bchRequest n D ε))
def bchBill (n D : ℕ) (ε : ℝ) : ℝ := (bchCompact n D ε).length + (comparisonOrder n D:ℝ)

theorem bch_error (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10) :
    CleanImplements (bchCompact n D ε) (Physical.Source n D) (Bridge.ideal n D) (ε/2) := by sorry

theorem bch_dual_output (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10)
    (hG : bchBill n D ε ≤ κ) :
    (schur Main.data n D).both κ (ε/2) ∧
    PrintedOccupied hn hd κ ε (printedSchur bchProgram (bchRequest n D ε)) := by sorry

theorem bch_unrestricted (hn : 2≤n) (hd : 2≤D) (he : 0<ε) (hu : ε≤1/10) :
    let G := bchCost n D * ((bchConstant*8^5+96000000006600*3^4)*Real.log (n/ε)^5)
    (schur Main.data n D).both G (ε/2) ∧
    PrintedOccupied hn hd G ε (printedSchur bchProgram (bchRequest n D ε)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch J One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma J.1 with the BCH construction, positive GT phases, and uniform generation -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

variable {κ β L : ℝ}

/-- One uniform pair of generators for the BCH circuits, also in the full
occupied GT and prefix-partition encoding.  The reciprocal input is exactly
the ceiling of the inverse requested tolerance. -/
theorem lemma_J_1_generated (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∃ (L : Instance → ℕ) (U : ∀ x, Circuit (L x)),
      Uniform params L U ∧ Uniform params L (fun x => dagger (U x)) ∧
      ∀ (n D : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤D),
        (D:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
          let G := K*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε)^6
          (schur Main.data n D).both G (ε/2) ∧
          PrintedOccupied hn hd G ε (U (n,D,⌈1/ε⌉₊)) := by sorry

/-- Full Schur change of basis over a polynomial-size alphabet with all
conversion gates charged. The two channel estimates retain clean padding
and apply to arbitrary coherent inputs. -/
theorem lemma_J_1 (hβ : 0<β) :
    ∃ K : ℝ, 0<K ∧ ∀ (n D : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤D),
      (D:ℝ) ≤ (n:ℝ)^β → 0<ε → ε≤1/10 →
      (schur Main.data n D).both (K*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε)^6) (ε/2) ∧
      OccupiedBound hn hd (K*n*((min n D:ℕ):ℝ)^4*Real.log (n/ε)^6) ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A printed controlled quarter turn for width-masked binary digits -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

theorem fisher_split (i j : Fin n) (hij : i ≠ j) (ψ : Space n)
    (h : ∀ x : Bits n, x i = true → ψ x = 0) (x : Bits n) :
    run (turning i j hij (Real.pi/4)) ψ x =
      if x j then ψ (Function.update x i false) / (Real.sqrt 2 : ℂ) else ψ x := by sorry

theorem fisher_split_print {i j : ∀ z, Fin (W z)} (hij : ∀ z, i z ≠ j z)
    (hw : Fast W) (hi : Fast (fun z => (i z).val)) (hj : Fast (fun z => (j z).val)) :
    Uniform parameters W (fun z => turning (i z) (j z) (hij z) (Real.pi/4)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Launch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single printed layer on the low digits of a retained binary bound -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (raw_surj raw_up off_bit on_bit depth scale allowed_le count_flags)
open NandCompiler (separate)

def fisherWire (hw : 0<w) (k : ℕ) : Fin w :=
  ⟨min k (w-1),by omega⟩

def fisherPiece (hw : 0<w) (k : ℕ) : Circuit (w+w+w) :=
  turning (dst (fisherWire hw k)) (ctl (fisherWire hw k))
    (Ne.symm (separate _ _ _ _)) (Real.pi/4)

def fisherLaunch (hw : 0<w) (k : ℕ) := (List.range k).flatMap (fisherPiece hw)

theorem fisherLaunch_length (hw : 0<w) (k : ℕ) : (fisherLaunch hw k).length = k := by sorry

theorem fisherLaunch_print (hw : Fast W) (hp : ∀ z, 0<W z) :
    Uniform parameters (fun z => W z+W z+W z) (fun z => fisherLaunch (hp z) (W z)) := by sorry

def fisherLow (w k : ℕ) := (Finset.univ : Finset (Fin w)).filter (fun i => i.val<k)

theorem fisherLaunch_run (hw : 0<w) (hk : k≤w) :
    ∀ x f u v y : Bits w, run (fisherLaunch hw k) (ket (raw x f (zeros w))) (raw u v y) =
      if u = x ∧ v = f ∧ Allowed (fisherLow w k) f y then
        (Real.sqrt 2 : ℂ)⁻¹ ^ UniformDigitStart.count (fisherLow w k) f else 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Integer threshold for tuning the dense success amplitude to one half -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

inductive FisherArg where
  | limit | mask | choice | sample | range | coin

def fisherValues (m : ℕ) (x f y : Word w) (t : Word p) (c : Bool) : FisherArg → BitVec m
  | .limit => BitVec.ofNat m x.val
  | .mask => BitVec.ofNat m f.val
  | .choice => BitVec.ofNat m y.val
  | .sample => BitVec.ofNat m t.val
  | .range => BitVec.ofNat m (2^p)
  | .coin => BitVec.ofNat m c.toNat

def fisherRad (x f : Word w) := radicalAverage (f.val+1) (4*(x.val+1))
def fisherBit (x f y : Word w) (t : Word p) (c : Bool) :=
  if y≤x ∧ radicalTest (f.val+1) (4*(x.val+1)) (2^p) t.val then false else c

def fisherExpr : WordExpr FisherArg :=
  ePick (eAnd (eLess (.var .choice) (.var .limit+1))
    (eLess ((WordExpr.var .sample * .var .sample) * (.num 4 * (.var .limit+1)))
      ((WordExpr.var .range * .var .range) * (.var .mask+1)))) 0 (.var .coin)

def fisherBits (w p : ℕ) := judgeWidth 1 (w+2) p

theorem fisherBits_pos (w p : ℕ) : 0 < fisherBits w p := by sorry

theorem fisherExpr_eval (x f y : Word w) (t : Word p) (c : Bool) :
    ExprFlag (fisherValues (fisherBits w p) x f y t c) fisherExpr (fisherBit x f y t c = true) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible sign test on the data, output and uniform sampling registers -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

abbrev fisherPortWidth (w p : ℕ) := w+w+w+(p+1)

def fisherDeck (x f y : Word w) (t : Word p) (c : Bool) : Bits (fisherPortWidth w p) :=
  join (raw (code (BitVec.ofFin x)) (code (BitVec.ofFin f)) (code (BitVec.ofFin y)))
    (join (code (BitVec.ofFin t)) (fun _ : Fin 1 => c))

def fisherPorts (w p : ℕ) : FisherArg → ℕ → ℕ
  | .limit => zeroHigh (fisherPortWidth w p) w (fun i => 0+i)
  | .mask => zeroHigh (fisherPortWidth w p) w (fun i => w+i)
  | .choice => zeroHigh (fisherPortWidth w p) w (fun i => w+w+i)
  | .sample => zeroHigh (fisherPortWidth w p) p (fun i => w+w+w+i)
  | .range => powerWord (fisherPortWidth w p) p
  | .coin => zeroHigh (fisherPortWidth w p) 1 (fun i => w+w+w+p+i)

theorem fisherPorts_safe (w p : ℕ) (r : FisherArg) :
    Accepts (fisherPortWidth w p+2) (fisherBits w p) (fisherPorts w p r) := by sorry

theorem fisherPorts_run (h : AtBits v 0 (fisherDeck x f y t c))
    (hz : FixedPair v (fisherPortWidth w p)) (r : FisherArg) :
    Stores v (fisherPorts w p r) (fisherValues (fisherBits w p) x f y t c r) := by sorry

def fisherMap (w p : ℕ) : BinaryMap (fisherPortWidth w p) 2 where
  count := 2+exprFee (fisherBits w p) fisherExpr
  rows := concatAt 2 firstPair (exprRows (fisherPortWidth w p) (fisherBits w p)
    (fisherPorts w p) (fisherPortWidth w p+2) fisherExpr)
  out := fun _ => exprPort (fisherPortWidth w p) (fisherBits w p)
    (fisherPorts w p) (fisherPortWidth w p+2) fisherExpr 0
  pos := by decide
  safe := concat_safe (firstPair_safe _)
    (expr_safe fisherExpr (fisherBits_pos _ _) le_rfl (fisherPorts_safe w p))
  ready := fun _ _ => by
    rw [← Nat.add_assoc]
    exact expr_before fisherExpr le_rfl (fisherPorts_safe w p) 0 (fisherBits_pos _ _)

theorem fisherMap_run (x f y : Word w) (t : Word p) (c : Bool) :
    ComputesBits (fisherMap w p) (fisherDeck x f y t c) (fun _ => fisherBit x f y t c) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Map TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform digital implementation of every amplitude threshold -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

theorem fisherPortWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => fisherPortWidth (W z) (P z)) := by sorry

theorem fisherBits_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => fisherBits (W z) (P z)) := by sorry

theorem fisherPorts_fast (hw : Fast W) (hp : Fast P) (r : FisherArg) :
    TableBits (fun z => fisherPorts (W z) (P z) r) := by sorry

theorem fisherRows_fast (hw : Fast W) (hp : Fast P) :
    TableRows (fun z => (fisherMap (W z) (P z)).rows) := by sorry

theorem fisherMap_print (hw : Fast W) (hp : Fast P) :
    BinaryPrinted (fun z => fisherMap (W z) (P z)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Wave
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single amplification pass and uniform circuit generator for the masked digit -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

open SmallReflectionTM (Sets)

abbrev fisherRoom (w p : ℕ) := kickRoom (fisherMap w p)
theorem fisherDataFit (w p : ℕ) : w+w+w < fisherRoom w p := by sorry

abbrev fisherWork (N : ℕ) := 3+(N+1)

theorem fisherTrail (k N : ℕ) : 3+(trailing k N+1) ≤ fisherWork N := by sorry

def fisherMirror (h : k<N) : Circuit (N+(1+fisherWork N)) :=
  conjunction (trail_eq h).le (trail_eq h).le (fisherTrail _ _) (fisherTrail _ _)
    (blankTest (trailing k N)) (blankTest (trailing k N))

theorem fisherMirror_sets (h : k<N) : Sets (vacancy k N) (fisherMirror h) := by sorry

theorem fisherMirror_print (hk : Fast W) (hN : Fast L) (h : ∀ q, W q<L q) :
    Uniform parameters (fun q => L q+(1+fisherWork (L q))) (fun q => fisherMirror (h q)) := by sorry

def fisherDraw (w p : ℕ) : Circuit (fisherRoom w p) :=
  widen (Nat.le_add_right _ _) (carry (w+w+w) (BinaryQFT.transform (p+1)))

def fisherWave (hw : 0<w) (p : ℕ) : Circuit (fisherRoom w p) :=
  widen (fisherDataFit w p).le (fisherLaunch hw w) ++
    fisherDraw w p ++ kick (fisherMap w p) ++ dagger (fisherDraw w p)

abbrev fisherScaleWidth (w p : ℕ) := fisherRoom w p + (1+fisherWork (fisherRoom w p))

def fisherScale (hw : 0<w) (p : ℕ) : Circuit (fisherScaleWidth w p) :=
  boost (fisherWave hw p) (fisherMirror (fisherDataFit w p))
    (fisherMirror ((Nat.le_add_right _ _).trans_lt (fisherDataFit w p))) 1

theorem fisherRoom_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => fisherRoom (W z) (P z)) := by sorry

theorem fisherWork_fast (hl : Fast L) : Fast (fun z => fisherWork (L z)) := by sorry

theorem fisherScaleWidth_fast (hw : Fast W) (hp : Fast P) :
    Fast (fun z => fisherScaleWidth (W z) (P z)) := by sorry

theorem fisherScale_print (hw : Fast W) (hp : Fast P) (h : ∀ z, 0<W z) :
    Uniform parameters (fun z => fisherScaleWidth (W z) (P z))
      (fun z => fisherScale (h z) (P z)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # MSB to LSB cumulative OR by three NAND gates per input bit -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherMask (x : Word w) : Word w := ⟨2^depth x - 1,by
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (UniformDigitStart.depth_le x)
  have hp : 0<2^w := by positivity
  omega⟩

theorem fisherMask_val (x : Word w) : (fisherMask x).val+1 = 2^depth x := by sorry

theorem fisherCode (x : Word w) : code (BitVec.ofFin x) = bits x := by sorry

theorem fisherMask_bits (x : Word w) : bits (fisherMask x) = Fisher.widthFlag x := by sorry

theorem fisherHigh (x i : ℕ) :
    (x.testBit i || decide (2^(i+1) ≤ x)) = decide (2^i ≤ x) := by sorry

def fisherOr (n i : ℕ) (j : ℕ) :=
  if j=0 then nand i i else
    if j=1 then nand (n-1) (n-1) else nand n (n+1)

def fisherRows (w b : ℕ) :=
  concatAt 1 (fun _ => fixedStep false)
    (tile 3 (fun i => fisherOr (w+b+1+3*i) (w-(i+1))))

theorem fisherRows_safe (w b : ℕ) : Live (w+b) (1+3*w) (fisherRows w b) := by sorry

theorem fisherOr_run {i : ℕ} (h : Runs n 3 (fisherOr n i) v) :
    v (n+2) = (v i || v (n-1)) := by sorry

theorem fisherRows_run {r : ℕ} (hr : r≤w)
    (hx : AtBits v 0 (code (BitVec.ofFin x)))
    (h : Runs (w+b) (1+3*w) (fisherRows w b) v) :
    v (w+b+3*r) = decide (2^(w-r) ≤ x.val) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean reversible width mask insertion and deletion -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherLoad (hw : 0<w) (b : ℕ) : BinaryMap (w+b) (w+w+b) where
  count := 1+3*w
  rows := fisherRows w b
  out := joinAt (w+w) (joinAt w id (fun i => w+b+3*(w-i))) (fun i => w+i)
  pos := by omega
  safe := fisherRows_safe w b
  ready := by
    apply join_safe
    · apply join_safe
      · exact (seq_safe _).weaken (by omega)
      · intro i hi
        dsimp
        omega
    · exact (seq_at _ _).weaken (by omega)

def fisherDrop (hw : 0<w) (b : ℕ) : BinaryMap (w+w+b) (w+b) where
  count := 2
  rows := firstPair
  out := joinAt w id (fun i => w+w+i)
  pos := by omega
  safe := firstPair_safe _
  ready := join_safe ((seq_safe _).weaken (by omega)) ((seq_at _ _).weaken (by omega))

def fisherFilled (x : Word w) (y : Bits b) :=
  join (join (code (BitVec.ofFin x)) (code (BitVec.ofFin (fisherMask x)))) y

theorem fisherLoad_run (hw : 0<w) (x : Word w) (y : Bits b) :
    ComputesBits (fisherLoad hw b) (join (code (BitVec.ofFin x)) y) (fisherFilled x y) := by sorry

theorem fisherDrop_run (hw : 0<w) (x : Word w) (y : Bits b) :
    ComputesBits (fisherDrop hw b) (fisherFilled x y) (join (code (BitVec.ofFin x)) y) := by sorry

def fisherRouteWidth (w b : ℕ) := (w+b)+(w+w+b)+(1+3*w)+2+3
def fisherRoute (hw : 0<w) (b : ℕ) : Circuit (fisherRouteWidth w b) :=
  codec (fisherLoad hw b) (fisherDrop hw b)

theorem fisherRoute_run (hw : 0<w) (x : Word w) (y : Bits b) :
    run (fisherRoute hw b) (basisPad (fisherRouteWidth w b) (join (code (BitVec.ofFin x)) y)) =
    basisPad (fisherRouteWidth w b) (fisherFilled x y) := by sorry

theorem fisherRoute_fee (hw : 0<w) (b : ℕ) :
    (fisherRoute hw b).length ≤ 12*((1+3*w)+2)+(w+b)+2*(w+w+b) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform machine for the coherent bounded digit -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

theorem fisherRows_print (hw : Fast W) (hb : Fast L) :
    TableRows (fun q => fisherRows (W q) (L q)) := by sorry

theorem fisherLoad_print (hw : Fast W) (hb : Fast L) (h : ∀ q, 0<W q) :
    BinaryPrinted (fun q => fisherLoad (h q) (L q)) := by sorry

theorem fisherDrop_print (hw : Fast W) (L : ℕ → ℕ) (h : ∀ q, 0<W q) :
    BinaryPrinted (fun q => fisherDrop (h q) (L q)) := by sorry

theorem fisherRouteWidth_fast (hw : Fast W) (hb : Fast L) :
    Fast (fun q => fisherRouteWidth (W q) (L q)) := by sorry

theorem fisherRoute_print (hw : Fast W) (hb : Fast L) (h : ∀ q, 0<W q) :
    Uniform parameters (fun q => fisherRouteWidth (W q) (L q))
      (fun q => fisherRoute (h q) (L q)) := by sorry

def fisherPlaces (q : ℕ) := SmallCycleControl.bits q+3

def fisherDigitWidth (w q : ℕ) :=
  fisherRouteWidth w 0 + fisherScaleWidth w (fisherPlaces q) + fisherRouteWidth w w

theorem fisherDigitFit (w q : ℕ) : w+w ≤ fisherDigitWidth w q := by sorry

theorem fisherHeadFit (w q : ℕ) : fisherRouteWidth w 0 ≤ fisherDigitWidth w q := by sorry

theorem fisherPeakFit (w q : ℕ) : fisherScaleWidth w (fisherPlaces q) ≤ fisherDigitWidth w q := by sorry

theorem fisherTailFit (w q : ℕ) : fisherRouteWidth w w ≤ fisherDigitWidth w q := by sorry

def fisherDigit (w q : ℕ) : Circuit (fisherDigitWidth w q) :=
  if h : 0<w then
    widen (fisherHeadFit w q) (fisherRoute h 0) ++
    widen (fisherPeakFit w q) (fisherScale h (fisherPlaces q)) ++
    dagger (widen (fisherTailFit w q) (fisherRoute h w))
  else []

theorem fisherPlaces_fast (hq : Fast Q) : Fast (fun z => fisherPlaces (Q z)) := by sorry

theorem fisherDigitWidth_fast (hw : Fast W) (hq : Fast Q) :
    Fast (fun z => fisherDigitWidth (W z) (Q z)) := by sorry

theorem fisherDigit_print (hw : Fast W) (hq : Fast Q) (h : ∀ z, 0<W z) :
    Uniform parameters (fun z => fisherDigitWidth (W z) (Q z))
      (fun z => fisherDigit (W z) (Q z)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Draw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact action on threshold register and its adjoint -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherDrawCode (p : ℕ) : (Word p × Bool) ≃ Bits (p+1) :=
  Equiv.ofBijective (fun z => code (BitVec.ofFin z.1,z.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨t,c⟩ ⟨u,d⟩ h
      have he := BitCircuit.Encoding.inj h
      exact congrArg (fun z : BitVec p × Bool => (z.1.toFin,z.2)) he,
      by simp [Bits,Word,Nat.pow_succ]⟩)

theorem fisherDrawCode_value (t : Word p) (c : Bool) :
    fisherDrawCode p (t,c) = join (code (BitVec.ofFin t)) (fun _ : Fin 1 => c) := by sorry

theorem fisherFourier (x : Bits n) (p : ℕ) :
    run (carry n (BinaryQFT.transform (p+1))) (ket (join x (zeros (p+1)))) =
      drawScale (p+1) • ∑ z : Word p × Bool, ket (join x (fisherDrawCode p z)) := by sorry

theorem fisherPortFit (w p : ℕ) : fisherPortWidth w p ≤ fisherRoom w p := by sorry

theorem fisherDraw_run (u : Bits (w+w+w)) (p : ℕ) :
    run (fisherDraw w p) (basisPad (fisherRoom w p) u) =
      drawScale (p+1) • ∑ z : Word p × Bool, basisPad (fisherRoom w p)
        (join u (fisherDrawCode p z)) := by sorry

theorem fisherDraw_point (u : Bits (w+w+w)) (d : Word p × Bool) (z : Space (w+w+w)) :
    ⟪basisPad (fisherRoom w p) (join u (fisherDrawCode p d)),run (fisherDraw w p)
      (ReachPad (fisherDataFit w p).le z)⟫_ℂ = drawScale (p+1) * z u := by sorry

theorem fisherKick (x f y : Word w) (t : Word p) (c : Bool) :
    run (kick (fisherMap w p)) (basisPad (fisherRoom w p) (fisherDeck x f y t c)) =
      (boolPhase (fisherBit x f y t c):ℂ) • basisPad (fisherRoom w p) (fisherDeck x f y t c) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Mean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Averaged signed phase and its exact action on the zero-work block -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

theorem fisherMean (x f y : Word w) (p : ℕ) :
    ((2:ℂ)^(p+1))⁻¹ * (∑ t : Word p, ∑ c : Bool, (boolPhase (fisherBit x f y t c):ℂ)) =
      if y≤x then (fisherRad x f (2^p):ℂ) else 0 := by sorry

theorem fisherKick_entry (x f y : Word w) (t : Word p) (c : Bool)
    (z : Space (w+w+w)) :
    ⟪basisPad (fisherRoom w p) (fisherDeck x f y t c),run (kick (fisherMap w p))
      (run (fisherDraw w p) (ReachPad (fisherDataFit w p).le z))⟫_ℂ =
    (boolPhase (fisherBit x f y t c):ℂ) * (drawScale (p+1) *
      z (raw (code (BitVec.ofFin x)) (code (BitVec.ofFin f)) (code (BitVec.ofFin y)))) := by sorry

theorem fisherBlock (x f y : Word w) (p : ℕ) (z : Space (w+w+w)) :
    let u := raw (code (BitVec.ofFin x)) (code (BitVec.ofFin f)) (code (BitVec.ofFin y))
    ⟪basisPad (fisherRoom w p) u,
      run (dagger (fisherDraw w p)) (run (kick (fisherMap w p))
        (run (fisherDraw w p) (ReachPad (fisherDataFit w p).le z)))⟫_ℂ =
    (if y≤x then (fisherRad x f (2^p):ℂ) else 0) * z u := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact forward and reverse matrix entries on the retained prefix -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherLabel (x f : Word w) : Bits (w+w) :=
  join (code (BitVec.ofFin x)) (code (BitVec.ofFin f))

def fisherKey (x : Word w) := fisherLabel x (fisherMask x)

theorem fisherLabel_surj (u : Bits (w+w)) : ∃ x f : Word w, fisherLabel x f = u := by sorry

theorem fisherEntry (hw : 0<w) (p : ℕ) (x f y : Word w) (a b : Bits w) :
    ⟪sampleTag (fisherRoom w p) (fisherLabel x f) y,run (fisherWave hw p)
      (basisPad (fisherRoom w p) (join a b))⟫_ℂ =
    (if y≤x then (fisherRad x f (2^p):ℂ) else 0) *
      (if code (BitVec.ofFin x) = a ∧ code (BitVec.ofFin f) = b ∧
          Allowed Finset.univ b (bits y) then
          (Real.sqrt 2:ℂ)⁻¹ ^ UniformDigitStart.count Finset.univ b else 0) := by sorry

def fisherRate (x : Word w) (p : ℕ) := fisherRad x (fisherMask x) (2^p) * scale x

theorem fisherAtKey (hw : 0<w) (p : ℕ) (x y : Word w) :
    ⟪sampleTag (fisherRoom w p) (fisherKey x) y,run (fisherWave hw p)
      (basisPad (fisherRoom w p) (fisherKey x))⟫_ℂ =
    if y≤x then (fisherRate x p:ℂ) else 0 := by sorry

theorem fisherOffKey (hw : 0<w) (p : ℕ) (u v : Bits (w+w)) (y : Word w) (h : u≠v) :
    ⟪sampleTag (fisherRoom w p) u y,run (fisherWave hw p)
      (basisPad (fisherRoom w p) v)⟫_ℂ = 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Amplitude
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Count, normalization and approximation for the bounded digit -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

abbrev FisherBelow (x : Word w) := {y : Word w // y ≤ x}

theorem fisherCard (x : Word w) : Fintype.card (FisherBelow x) = x.val+1 := by sorry

def fisherAmplitude (x : Word w) (p : ℕ) :=
  Real.sqrt ((x.val:ℝ)+1) * fisherRate x p

theorem fisherAmpRate (x : Word w) (p : ℕ) :
    (fisherAmplitude x p:ℂ) * Coset.amp (FisherBelow x) = (fisherRate x p:ℂ) := by sorry

theorem fisherAmpCard (x : Word w) (p : ℕ) :
    Coset.amp (FisherBelow x) * Fintype.card (FisherBelow x) * (fisherRate x p:ℂ) =
      (fisherAmplitude x p:ℂ) := by sorry

theorem fisherAmplitude_error (x : Word w) (p : ℕ) :
    |fisherAmplitude x p - 1/2| ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Both zero-work projections and norm of the intended bounded preparation -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherGoal (N : ℕ) (x : Word w) :=
  Coset.amp (FisherBelow x) • ∑ y : FisherBelow x, sampleTag N (fisherKey x) y.val

theorem fisherGoal_norm (h : w+w+w ≤ N) (x : Word w) : ‖fisherGoal N x‖ = 1 := by sorry

theorem fisherForward (hw : 0<w) (p : ℕ) (x : Word w) :
    tagProject (w+w+w) (fisherRoom w p)
      (run (fisherWave hw p) (basisPad (fisherRoom w p) (fisherKey x))) =
      (fisherAmplitude x p:ℂ) • fisherGoal (fisherRoom w p) x := by sorry

theorem fisherReverse (hw : 0<w) (p : ℕ) (x : Word w) :
    tagProject (w+w) (fisherRoom w p)
      ((run (fisherWave hw p)).symm (fisherGoal (fisherRoom w p) x)) =
      (fisherAmplitude x p:ℂ) • basisPad (fisherRoom w p) (fisherKey x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Proof
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One amplification pass from a two-word source to a three-word target -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

open Real (sin)

theorem fisherWalk {U : UnitaryOn N} {z y : Space N} {δ : ℝ}
    (hz : tagProject n N z=z) (hy : tagProject m N y=y)
    (he : ‖tagProject m N (U z) - (sin (GridAmplification.angle 1):ℂ) • y‖ ≤ δ)
    (hf : ‖tagProject n N (U.symm y) - (sin (GridAmplification.angle 1):ℂ) • z‖ ≤ δ) :
    PointWalk U (SmallReflection.phase (vacancy m N) true)
      (SmallReflection.phase (vacancy n N) false) z y 1 δ := by sorry

theorem fisherError (x : Word w) (p : ℕ) {y : Space N} (hy : ‖y‖=1) :
    ‖(fisherAmplitude x p:ℂ) • y - (sin (GridAmplification.angle 1):ℂ) • y‖ ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem fisherWalk_proof (hw : 0<w) (p : ℕ) (x : Word w) :
    let N := fisherRoom w p
    PointWalk (run (fisherWave hw p)) (SmallReflection.phase (vacancy (w+w+w) N) true)
      (SmallReflection.phase (vacancy (w+w) N) false)
      (basisPad N (fisherKey x)) (fisherGoal N x) 1 (((2:ℝ)^p)⁻¹) := by sorry

theorem fisherGoal_grow (h : w+w+w ≤ N) (x : Word w) (k : ℕ) :
    fisherGoal (N+k) x = clean N k (fisherGoal N x) := by sorry

theorem fisherScale_run (hw : 0<w) (p : ℕ) (x : Word w) :
    ‖run (fisherScale hw p) (basisPad (fisherScaleWidth w p) (fisherKey x)) -
      fisherGoal (fisherScaleWidth w p) x‖ ≤ 8 * ((2:ℝ)^p)⁻¹ := by sorry

theorem fisherPlaces_error (hq : 0<q) :
    8 * ((2:ℝ)^fisherPlaces q)⁻¹ ≤ 1/(q:ℝ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complete norm error bound for the uniformly generated bounded digit -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherOutput (N : ℕ) (x : Word w) :=
  Coset.amp (FisherBelow x) • ∑ y : FisherBelow x,
    basisPad N (join (code (BitVec.ofFin x)) (code (BitVec.ofFin y.val)))

theorem fisherHead_run (hw : 0<w) (q : ℕ) (x : Word w) :
    run (widen (fisherHeadFit w q) (fisherRoute hw 0))
      (basisPad (fisherDigitWidth w q) (code (BitVec.ofFin x))) =
    basisPad (fisherDigitWidth w q) (fisherKey x) := by sorry

theorem fisherTail_run (hw : 0<w) (q : ℕ) (x : Word w) :
    run (widen (fisherTailFit w q) (fisherRoute hw w)) (fisherOutput (fisherDigitWidth w q) x) =
    fisherGoal (fisherDigitWidth w q) x := by sorry

theorem fisherPeak_run (hw : 0<w) (hq : 0<q) (x : Word w) :
    ‖run (widen (fisherPeakFit w q) (fisherScale hw (fisherPlaces q)))
      (basisPad (fisherDigitWidth w q) (fisherKey x)) -
      fisherGoal (fisherDigitWidth w q) x‖ ≤ 1/(q:ℝ) := by sorry

theorem fisherDigit_run (hw : 0<w) (hq : 0<q) (x : Word w) :
    ‖run (fisherDigit w q) (basisPad (fisherDigitWidth w q) (code (BitVec.ofFin x))) -
      Coset.amp {y : Word w // y ≤ x} • ∑ y : {y : Word w // y ≤ x},
        basisPad (fisherDigitWidth w q)
          (join (code (BitVec.ofFin x)) (code (BitVec.ofFin y.val)))‖ ≤ 1/(q:ℝ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Quadratic polylogarithmic gate and width bound -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

theorem fisherMirror_fee (h : k<N) :
    (fisherMirror h).length ≤ 28*N+39 := by sorry

theorem fisherDraw_fee (w p : ℕ) :
    (fisherDraw w p).length ≤ (p+1)^2+(p+1) := by sorry

theorem fisherWave_fee (hw : 0<w) (p : ℕ) :
    (fisherWave hw p).length ≤ w+2*((p+1)^2+(p+1)) + 24*(fisherMap w p).count+5 := by sorry

theorem fisherScale_fee (hw : 0<w) (p : ℕ) :
    (fisherScale hw p).length ≤
      3*(w+2*((p+1)^2+(p+1)) + 24*(fisherMap w p).count+5) +
      4*(28*fisherRoom w p+39)+2 := by sorry

theorem fisherMap_bound (w q : ℕ) :
    (fisherMap w (fisherPlaces q)).count ≤
      2 + 144*exprCap fisherExpr * (w+SmallCycleControl.bits q+1)^2 := by sorry

theorem fisherDigit_rate (hw : 0<w) (q : ℕ) :
    fisherDigitWidth w q + (fisherDigit w q).length ≤
      (4000+30000*exprCap fisherExpr) * (w+SmallCycleControl.bits q+1)^2 := by sorry

theorem fisherDigit_bound :
    ∃ C p : ℕ, ∀ w q : ℕ, 0<w → fisherDigitWidth w q + (fisherDigit w q).length ≤
      C * (w+SmallCycleControl.bits q+1)^p := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical preparation of all padded list permutations -/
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
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open Fisher (reflect permute)
open Coset (amp)

theorem cosetDigit_nonempty (hw : 0<w) (q : ℕ) : 0<(fisherDigit w q).length := by sorry

def cosetAccuracy (w q : ℕ) := 2^w*q
abbrev cosetCellWidth (w q : ℕ) := fisherDigitWidth w (cosetAccuracy w q)
abbrev cosetTapeWidth (w q : ℕ) := cosetParallelWidth w (cosetCellWidth w q)
abbrev cosetFisherWidth (w q : ℕ) :=
  cosetReflectWidth w + cosetTapeWidth w q + fisherSparseWidth w

theorem cosetFisherEntry (w q : ℕ) : cosetReflectWidth w ≤ cosetFisherWidth w q := by sorry

theorem cosetFisherTape (w q : ℕ) : cosetTapeWidth w q ≤ cosetFisherWidth w q := by sorry

theorem cosetFisherExit (w q : ℕ) : fisherSparseWidth w ≤ cosetFisherWidth w q := by sorry

theorem cosetFisherFit (w q : ℕ) : 2^w*w+2^w*w ≤ cosetFisherWidth w q := by sorry

def cosetTape (w q : ℕ) : Circuit (cosetTapeWidth w q) :=
  cosetParallel (fisherDigitFit w (cosetAccuracy w q)) (fisherDigit w (cosetAccuracy w q)) (2^w)
def cosetFisher (hw : 0<w) (q : ℕ) : Circuit (cosetFisherWidth w q) :=
  widen (cosetFisherEntry w q) (cosetReflect hw) ++
  widen (cosetFisherTape w q) (cosetTape w q) ++
  widen (cosetFisherExit w q) (fisherSparse w)

theorem cosetTape_run (hw : 0<w) (hq : 0<q) (x : Fisher.Vec w) :
    ‖run (cosetTape w q) (basisPad (cosetTapeWidth w q) (cosetVector x)) -
      cosetPartial (cosetCellWidth w q) x (2^w)‖ ≤ 1/(q:ℝ) := by sorry

theorem cosetTape_widen (hw : 0<w) (hq : 0<q) (x : Fisher.Vec w) :
    ‖run (widen (cosetFisherTape w q) (cosetTape w q))
        (basisPad (cosetFisherWidth w q) (cosetVector x)) -
      ReachPad (cosetFisherTape w q) (cosetPartial (cosetCellWidth w q) x (2^w))‖ ≤
      1/(q:ℝ) := by sorry

theorem cosetFisher_exact (hw : 0<w) (q : ℕ) (s : Fisher.Labels w) :
    run (widen (cosetFisherExit w q) (fisherSparse w))
      (ReachPad (cosetFisherTape w q)
        (cosetPartial (cosetCellWidth w q) (reflect s.val) (2^w))) =
      cosetOrderTarget (cosetFisherWidth w q) s := by sorry

theorem cosetFisher_run (hw : 0<w) (hq : 0<q) (s : Fisher.Labels w) :
    ‖run (cosetFisher hw q) (basisPad (cosetFisherWidth w q) (cosetVector s.val)) -
      cosetOrderTarget (cosetFisherWidth w q) s‖ ≤ 1/(q:ℝ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Order TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary-uniform list permutations from independently prepared distances -/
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
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

theorem cosetAccuracy_fast (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetAccuracy (f j) (g j)) := by sorry

theorem cosetTapeWidth_fast (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetTapeWidth (f j) (g j)) := by sorry

theorem cosetFisherWidth_fast (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetFisherWidth (f j) (g j)) := by sorry

theorem cosetTape_print (hw : A2TM.Small f) (hq : Fast g) (hp : ∀ j, 0<f j) :
    Uniform parameters (fun j => cosetTapeWidth (f j) (g j))
      (fun j => cosetTape (f j) (g j)) := by sorry

theorem cosetFisher_print (hw : A2TM.Small f) (hq : Fast g) (hp : ∀ j, 0<f j) :
    Uniform parameters (fun j => cosetFisherWidth (f j) (g j))
      (fun j => cosetFisher (hp j) (g j)) := by sorry

abbrev cosetOrderWidth (n q : ℕ) := cosetFisherWidth (bits n) q

theorem cosetOrderFit (n q : ℕ) : cosetVectorWidth n+cosetVectorWidth n ≤ cosetOrderWidth n q := by sorry

theorem cosetOrderPos (hn : 2≤n) : 0<bits n := by sorry

def cosetOrder (n q : ℕ) : Circuit (cosetOrderWidth n q) :=
  if h : 2≤n then cosetFisher (cosetOrderPos h) q else []

theorem cosetOrder_run (hn : 2≤n) (hq : 0<q) : CosetOrderAction n q (cosetOrder n q) := by sorry

theorem cosetOrderWidth_fast (hn : Fast f) (hq : Fast g) :
    Fast (fun j => cosetOrderWidth (f j) (g j)) := by sorry

theorem cosetOrder_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) :
    Uniform parameters (fun j => cosetOrderWidth (f j) (g j))
      (fun j => cosetOrder (f j) (g j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Order Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Quadratic accuracy dependence and fifth-power address overhead -/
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
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

local notation "L" => SmallCycleControl.bits

theorem cosetAccuracy_bits (w q : ℕ) : L (cosetAccuracy w q) ≤ w+L q := by sorry

theorem cosetCell_bound (hw : 0<w) (q : ℕ) :
    cosetCellWidth w q + (fisherDigit w (cosetAccuracy w q)).length ≤ 40336000*(w+L q+1)^2 := by sorry

theorem cosetFisher_bound (hw : 0<w) (q : ℕ) :
    cosetFisherWidth w q + (cosetFisher hw q).length ≤
      40500000*2^w*((w+1)^5 + (w+L q+1)^2) := by sorry

def cosetOrderScale (n q : ℕ) := n*((L n+1)^5 + (L n+L q+1)^2)

theorem cosetOrder_bound (hn : 2≤n) (q : ℕ) :
    cosetOrderWidth n q + (cosetOrder n q).length ≤ 81000000*cosetOrderScale n q := by sorry

def cosetFrontScale (n d q : ℕ) := n*(L d+L n+1)*(L n+L q+1)^4

theorem cosetFront_scales (n d q : ℕ) :
    cosetOrderScale n q ≤ 2*cosetFrontScale n d q ∧ packetInScale n d ≤ cosetFrontScale n d q := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform physical Schur front end in explicit register order -/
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
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open GateBounds (load)
open SchurBack (UnitInput)

/-- Physical width of the input-to-coset circuit with precision parameter q. -/
abbrev cosetFrontWidth (n d q : ℕ) := cosetCoreWidth n d (cosetOrderWidth n q)

theorem cosetFrontIn (n d q : ℕ) : SchurCode.wires n d ≤ cosetFrontWidth n d q := by sorry

theorem cosetFrontOut (n d q : ℕ) : packedMiddleWidth n d ≤ cosetFrontWidth n d q := by sorry

/-- The spectator and permutation both use increasing physical address order. -/
def cosetFront (n d q : ℕ) : Circuit (cosetFrontWidth n d q) :=
  if h : 2≤n ∧ 2≤d then cosetCore h.1 h.2 (cosetOrder n q) else []

theorem cosetFront_eq (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    cosetFront n d q = cosetCore hn hd (cosetOrder n q) := by sorry

theorem cosetFront_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (a : UnitInput n d) :
    ‖run (cosetFront n d q) (ReachPad (cosetFrontIn n d q)
      (load (SchurCode.code n d).input a.val)) -
      ReachPad (cosetFrontOut n d q) (packedMiddleInput a)‖ ≤ 1/(q:ℝ) := by sorry

theorem cosetFront_reverse (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (a : UnitInput n d) :
    ‖run (dagger (cosetFront n d q)) (ReachPad (cosetFrontOut n d q) (packedMiddleInput a)) -
      ReachPad (cosetFrontIn n d q) (load (SchurCode.code n d).input a.val)‖ ≤ 1/(q:ℝ) := by sorry

theorem cosetFrontWidth_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun j => cosetFrontWidth (f j) (g j) (h j)) := by sorry

theorem cosetFront_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => cosetFrontWidth (f j) (g j) (h j))
      (fun j => cosetFront (f j) (g j) (h j)) := by sorry

theorem cosetFront_uniform (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) (_hq : ∀ j, 0<h j) :
    Uniform parameters (fun j => cosetFrontWidth (f j) (g j) (h j))
      (fun j => cosetFront (f j) (g j) (h j)) := by sorry

theorem cosetFront_reverse_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => cosetFrontWidth (f j) (g j) (h j))
      (fun j => dagger (cosetFront (f j) (g j) (h j))) := by sorry

theorem cosetFront_additive (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    cosetFrontWidth n d q + (cosetFront n d q).length ≤
      6200*packetInScale n d + 81000000*cosetOrderScale n q := by sorry

theorem cosetFront_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    (cosetFront n d q).length ≤ 163000000*cosetFrontScale n d q ∧
    cosetFrontWidth n d q ≤ 163000000*cosetFrontScale n d q := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent word layout and record selection under a quantum length -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

abbrev pvSourceSpan (n d : ℕ) := bits (n+1)+digitLength n d
abbrev pvInputSpan (n d : ℕ) := bits (n+1)+SchurCode.wires n (d+n)

def pvWord (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) : Bits (pvSourceSpan n d) :=
  join (code k) (code (Packed.mk (zeroWord hd k x)))

def pvPadded (k : Fin (n+1)) (x : Word k.val d) : Bits (pvInputSpan n d) :=
  join (code k) ((SchurCode.code n (d+n)).input (CosetPad.pad (Nat.le_of_lt_succ k.isLt) x))

def pvSource (hd : 2≤d) (a : VariableInput n d) : Space (pvSourceSpan n d) :=
  ∑ k, ∑ x, a.val k x • ket (pvWord hd k x)

def pvPaddedInput (a : VariableInput n d) : Space (pvInputSpan n d) :=
  ∑ k, ∑ x, a.val k x • ket (pvPadded k x)

def pvFullFrame (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) : Bits (pvSpan n d) :=
  join (code k) (cosetRecord (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ)
    (CosetPad.perm (Nat.le_of_lt_succ k.isLt) g))

def pvFullImages (a : VariableInput n d) : Space (pvSpan n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ g : Perm k.val, Coset.fullJ (a.val k) μ g •
    ket (pvFullFrame k μ g)

def pvCutFee (n d : ℕ) := 2+((1+7*bits (n+1))+4*bits d)

def pvCut (hd : 2≤d) (hn : bits (n+1) ≤ m) (i c : ℕ) (hx : Accepts (m+2) (bits d) X) :
    BinaryMap m (bits d) where
  count := pvCutFee n d
  rows := concatAt 2 firstPair (concatAt (1+7*bits (n+1)) (compareRows (m+2) (fixedWord m i) id)
    (moveRows (m+2+(1+7*bits (n+1))) (m+2+7*bits (n+1)) X (fixedWord m c)))
  out := moved (m+2+(1+7*bits (n+1)))
  pos := Nat.clog_pos (by decide) hd
  safe := concat_safe (firstPair_safe _)
    (concat_safe (compare_safe (fixedWord_safe m i _)
      ((seq_safe _).weaken (hn.trans (Nat.le_add_right _ _))))
      (move_safe (hx.weaken (Nat.le_add_right _ _))
        ((fixedWord_safe _ _ _).weaken (Nat.le_add_right _ _)) (by omega)))
  ready := by
    unfold pvCutFee
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact moved_before _ _

theorem pvCut_run (hd : 2≤d) (hn : bits (n+1) ≤ m) (hi : i ≤ n)
    (hx : Accepts (m+2) (bits d) X) (x : Bits m) (y : Fin d) (k : Fin (n+1))
    (hk : ∀ v, AtBits v 0 x → Reads v id (code k))
    (ha : i < k.val → ∀ v, AtBits v 0 x → FixedPair v m → Encodes v (bits d) X y.val)
    (hb : k.val ≤ i → c = y.val) :
    ComputesBits (pvCut hd hn i c hx) x (code y) := by sorry

theorem pvCutFee_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvCutFee (f q) (g q)) := by sorry

theorem pvCut_print (hf : Fast f) (hg : Fast g) (hl : Fast l) (hi : Fast e) (hc : Fast h)
    (hd : ∀ q, 2≤g q) (hn : ∀ q, bits (f q+1)≤l q)
    (hx : ∀ q, Accepts (l q+2) (bits (g q)) (T q))
    (ht : TableBits (fun q : ℕ => T q.unpair.1)) :
    BinaryPrinted (fun q => pvCut (hd q) (hn q) (e q) (h q) (hx q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform address resize and ordered letter replacement -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

def pvAddress (m z a i j : ℕ) := if j<a then min (wordAt z a i j) m else m

theorem pvAddress_safe (m z a i w : ℕ) : Accepts (m+2) w (pvAddress m z a i) := by sorry

theorem pvAddress_run {x : Word t d} (hx : AtBits v z (code (Packed.mk x))) (i : Fin t)
    (h : z+t*bits d ≤ m) (hz : FixedPair v m) (w : ℕ) :
    Encodes v w (pvAddress m z (bits d) i.val) (x i).val := by sorry

theorem pvAddress_fast (hm : Fast l) (hz : Fast f) (ha : Fast g) (hi : Fast e) :
    TableBits (fun q => pvAddress (l q) (f q) (g q) (e q)) := by sorry

theorem pvSourceSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvSourceSpan (f q) (g q)) := by sorry

theorem pvHead_pos (hn : 2≤n) : 0<bits (n+1) := by sorry

def pvSuffix (fill : Bool) (d i : ℕ) := if fill then d+i else 0

theorem pvSuffix_fast (fill : Bool) (hg : Fast g) (he : Fast e) :
    Fast (fun q => pvSuffix fill (g q) (e q)) := by sorry

def pvLetter (n d : ℕ) (hb : 2≤b) (fill : Bool) (i : ℕ) :
    BinaryMap (pvSourceSpan n d) (bits b) :=
  pvCut hb (Nat.le_add_right (bits (n+1)) _) i (pvSuffix fill d i)
    (pvAddress_safe _ (bits (n+1)) (bits d) i _)

def pvRewrite (hn : 2≤n) (d : ℕ) (hb : 2≤b) (fill : Bool) :
    BinaryMap (pvSourceSpan n d) (pvSourceSpan n b) :=
  (BinaryMap.fst (pvHead_pos hn) (digitLength n d)).pair
    (BinaryMap.tab (pvLetter n d hb fill) (pvCutFee n b) (fun _ => le_rfl) (by omega : 0<n))

theorem pvRewrite_run (hn : 2≤n) (hb : 2≤b) (fill : Bool) (k : Fin (n+1))
    (x : Word n d) (y : Word n b)
    (h₁ : ∀ i : Fin n, i.val < k.val → (x i).val = (y i).val)
    (h₂ : ∀ i : Fin n, k.val ≤ i.val → pvSuffix fill d i.val = (y i).val) :
    ComputesBits (pvRewrite hn d hb fill) (join (code k) (code (Packed.mk x)))
      (join (code k) (code (Packed.mk y))) := by sorry

theorem pvRewrite_count (hn : 2≤n) (d : ℕ) (hb : 2≤b) (fill : Bool) :
    (pvRewrite hn d hb fill).count = pvCutFee n b*n := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Insert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform insertion and removal of the suffix of distinct alphabet letters -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem pvLetter_print (hf : Fast f) (hg : Fast g) (hl : Fast l) (he : Fast e)
    (hb : ∀ q, 2≤l q) (fill : Bool) :
    BinaryPrinted (fun q => pvLetter (f q) (g q) (hb q) fill (e q)) := by sorry

theorem pvRewrite_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hb : ∀ q, 2≤l q) (fill : Bool) :
    BinaryPrinted (fun q => pvRewrite (hn q) (g q) (hb q) fill) := by sorry

theorem pvFits (hd : 2≤d) (n : ℕ) : 2≤d+n := by sorry

def pvInsert (hn : 2≤n) (hd : 2≤d) := pvRewrite hn d (pvFits hd n) true
def pvErase (hn : 2≤n) (hd : 2≤d) := pvRewrite hn (d+n) hd false

def pvExtended (k : Fin (n+1)) (x : Word k.val d) : Bits (pvSourceSpan n (d+n)) :=
  join (code k) (code (Packed.mk (CosetPad.pad (Nat.le_of_lt_succ k.isLt) x)))

theorem pvInsert_run (hn : 2≤n) (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) :
    ComputesBits (pvInsert hn hd) (pvWord hd k x) (pvExtended k x) := by sorry

theorem pvErase_run (hn : 2≤n) (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) :
    ComputesBits (pvErase hn hd) (pvExtended k x) (pvWord hd k x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Retaining the length while changing the Fourier image frame -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

def pvFrameStart (n d : ℕ) := bits (n+1)+digitLength n (d+n)
def pvFrameRead (n d j r : ℕ) :=
  if j=0 then r else pvAddress (pvSpan n d) (pvFrameStart n d) (bits (n+1)) j r

def pvFramePlace (n : ℕ) (fill : Bool) (j : ℕ) :=
  if j=0 then if fill then n else 0 else (j-1)/4

def pvFrameValue (n : ℕ) (fill : Bool) (j : ℕ) :=
  if fill then if j=0 then n else if (j-1)%4=0 then (j-1)/4 else 0 else 0

theorem pvFrameHead (n d : ℕ) : bits (n+1) ≤ pvSpan n d := by sorry

theorem pvFrameRead_safe (n d j : ℕ) :
    Accepts (pvSpan n d+2) (bits (n+1)) (pvFrameRead n d j) := by sorry

def pvFrameField (hn : 2≤n) (d : ℕ) (fill : Bool) (j : ℕ) :=
  pvCut (Nat.le_succ_of_le hn) (pvFrameHead n d) (pvFramePlace n fill j)
    (pvFrameValue n fill j) (pvFrameRead_safe n d j)

def pvFrameSeries (w : FrameKey n d) (fill : Bool) : Series n :=
  entries (if fill then expanded w else SchurFront.reduced w)

def pvInputRecord (w : FrameKey n d) (fill : Bool) : Bits (pvSpan n d) :=
  join (code w.1) (join (code (Packed.mk w.2.1)) (code (Packed.mk (pvFrameSeries w fill))))

theorem pvInputRecord_full (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) :
    pvInputRecord (n:=n) (d:=d) ⟨k,padKey n d k μ,g⟩ true = pvFullFrame k μ g := by sorry

theorem pvInputRecord_short (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) :
    pvInputRecord (n:=n) (d:=d) ⟨k,padKey n d k μ,g⟩ false = pvFrame k μ g := by sorry

theorem pvAddr_eq (i : Fin n) (a : Fin 4) :
    (addr i a).val = (a.val+4*i.val)+1 := by sorry

theorem pvPlace_addr (i : Fin n) (a : Fin 4) (fill : Bool) :
    pvFramePlace n fill (addr i a).val = i.val := by sorry

theorem pvValue_addr (i : Fin n) (a : Fin 4) (fill : Bool) :
    pvFrameValue n fill (addr i a).val = if fill then
      (if a = 0 then i.castSucc else (0 : Fin (n+1))).val else 0 := by sorry

theorem pvAddr_read (w : FrameKey n d) (fill : Bool) (i : Fin n) (a : Fin 4)
    (hv : AtBits v 0 (pvInputRecord w fill)) (hz : FixedPair v (pvSpan n d)) :
    Encodes v (bits (n+1)) (pvFrameRead n d (addr i a).val)
      (pvFrameSeries w fill (addr i a)).val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Frame Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two-way computation of every Fourier record at coherent length -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

theorem pvFrameField_run (hn : 2≤n) (w : FrameKey n d) (fill : Bool) (j : Fin (n*4+1)) :
    ComputesBits (pvFrameField hn d fill j.val) (pvInputRecord w (!fill))
      (code (pvFrameSeries w fill j)) := by sorry

theorem pvSpectator_pos (hn : 2≤n) (d : ℕ) : 0<digitLength n (d+n) := by sorry

def pvFrameMap (hn : 2≤n) (d : ℕ) (fill : Bool) : BinaryMap (pvSpan n d) (pvSpan n d) :=
  (BinaryMap.fst (pvHead_pos hn) (decodeSrcSpan n (d+n))).pair
    ((BinaryMap.slice (pvSpectator_pos hn d) (bits (n+1))
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)).pair
      (BinaryMap.tab (pvFrameField hn d fill) (pvCutFee n (n+1)) (fun _ => le_rfl)
        (Nat.succ_pos (n*4))))

theorem pvFrameMap_run (hn : 2≤n) (w : FrameKey n d) (fill : Bool) :
    ComputesBits (pvFrameMap hn d fill) (pvInputRecord w (!fill)) (pvInputRecord w fill) := by sorry

theorem pvFrameMap_count (hn : 2≤n) (d : ℕ) (fill : Bool) :
    (pvFrameMap hn d fill).count = pvCutFee n (n+1)*(n*4+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Frame TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 generation of the reduction and expansion of the Fourier frame -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

theorem pvFrameSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvSpan (f q) (g q)) := by sorry

theorem pvFrameRead_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    TableBits (fun q => pvFrameRead (f q) (g q) (e q)) := by sorry

theorem pvFramePlace_fast (hf : Fast f) (he : Fast e) (fill : Bool) :
    Fast (fun q => pvFramePlace (f q) fill (e q)) := by sorry

theorem pvFrameValue_fast (hf : Fast f) (he : Fast e) (fill : Bool) :
    Fast (fun q => pvFrameValue (f q) fill (e q)) := by sorry

theorem pvFrameField_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hn : ∀ q, 2≤f q) (fill : Bool) :
    BinaryPrinted (fun q => pvFrameField (hn q) (g q) fill (e q)) := by sorry

theorem pvFrameMap_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (fill : Bool) :
    BinaryPrinted (fun q => pvFrameMap (hn q) (g q) fill) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Setup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform reversible setup of the capacity word and its coherent length -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

def pvSetupWidth (n d : ℕ) :=
  pvSourceSpan n d+pvSourceSpan n (d+n)+(0+pvCutFee n (d+n)*n)+(0+pvCutFee n d*n)+3

def pvSetup (hn : 2≤n) (hd : 2≤d) : Circuit (pvSetupWidth n d) :=
  codec (pvInsert hn hd) (pvErase hn hd)

theorem pvSetupIn (n d : ℕ) : pvSourceSpan n d ≤ pvSetupWidth n d := by sorry

theorem pvSetupOut (n d : ℕ) : pvSourceSpan n (d+n) ≤ pvSetupWidth n d := by sorry

theorem pvSetup_run (hn : 2≤n) (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) :
    run (pvSetup hn hd) (basisPad (pvSetupWidth n d) (pvWord hd k x)) =
      basisPad (pvSetupWidth n d) (pvExtended k x) := by sorry

theorem pvLeading (x : Bits n) (y : Bits m) (h : m≤b) (hb : n+b≤N) :
    basisPad N (join x (Reach.leading b y)) = basisPad N (join x y) := by sorry

theorem pvExtended_eq (k : Fin (n+1)) (x : Word k.val d) (h : pvInputSpan n d≤N) :
    basisPad N (pvPadded k x) = basisPad N (pvExtended k x) := by sorry

theorem pvSetup_widen (hn : 2≤n) (hd : 2≤d) (h : pvSetupWidth n d≤N)
    (ho : pvInputSpan n d≤N) (a : VariableInput n d) :
    run (widen h (pvSetup hn hd)) (ReachPad ((pvSetupIn n d).trans h) (pvSource hd a)) =
      ReachPad ho (pvPaddedInput a) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Trim
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cleaning the padded permutation while retaining the packed spectator -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

def pvTrimCount (n : ℕ) := 0+(0+pvCutFee n (n+1)*(n*4+1))
def pvTrimWidth (n d : ℕ) := pvSpan n d+pvSpan n d+pvTrimCount n+pvTrimCount n+3

def pvTrim (hn : 2≤n) (d : ℕ) : Circuit (pvTrimWidth n d) :=
  codec (pvFrameMap hn d false) (pvFrameMap hn d true)

theorem pvTrimFit (n d : ℕ) : pvSpan n d ≤ pvTrimWidth n d := by sorry

theorem pvTrim_run (hn : 2≤n) (k : Fin (n+1)) (μ : Sorted k d) (g : Perm k.val) :
    run (pvTrim hn d) (basisPad (pvTrimWidth n d) (pvFullFrame k μ g)) =
      basisPad (pvTrimWidth n d) (pvFrame k μ g) := by sorry

theorem pvTrim_widen (hn : 2≤n) (h : pvTrimWidth n d≤N)
    (ho : pvSpan n d≤N) (a : VariableInput n d) :
    run (widen h (pvTrim hn d)) (ReachPad ho (pvFullImages a)) =
      ReachPad ho (pvImages a) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Relative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Relative error and orthogonal decomposition by retained word length -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

open SchurFront (state state_smul UnitInput keep series_norm extendInput extent_norm wireStart)
open Coset (fullJ)
open CosetPad (pad sorted perm)
def pvLifted (x : Word n d → ℂ) :=
  ∑ μ : Coset.Sorted n (Fin d), ∑ g : Perm n, fullJ x μ g •
    ket (join (code (Packed.mk μ.val)) ((FourierCode.code n).input ⟨Fin.last n,g⟩))

theorem pvLifted_smul (z : ℂ) (x : Word n d → ℂ) : pvLifted (z • x) = z • pvLifted x := by sorry

theorem pvRelative {δ : ℝ} (c : Circuit N) (hx : (SchurCode.code n d).wires ≤ N)
    (hy : packedMiddleWidth n d ≤ N)
    (h : ∀ x : UnitInput n d, ‖run c (ReachPad hx (state x.val)) -
      ReachPad hy (pvLifted x.val)‖ ≤ δ) (x : Word n d → ℂ) :
    ‖run c (ReachPad hx (state x)) - ReachPad hy (pvLifted x)‖ ≤ δ*‖state x‖ := by sorry

theorem pvWireStart_eq (a : VariableInput n d) : wireStart a = pvPaddedInput a := by sorry

theorem pvFullImages_eq (a : VariableInput n d) :
    (∑ k, keep k (pvLifted (extendInput a k))) = pvFullImages a := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single uniformly generated coset circuit controls all active lengths -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

open SchurFront (state keep wireStart extendInput extent_norm series_norm UnitInput)

def pvSeriesWidth (n d q : ℕ) := bits (n+1)+cosetFrontWidth n (d+n) q

def pvSeries (n d q : ℕ) : Circuit (pvSeriesWidth n d q) := carry (bits (n+1)) (cosetFront n (d+n) q)

theorem pvSeriesIn (n d q : ℕ) : pvInputSpan n d ≤ pvSeriesWidth n d q := by sorry

theorem pvSeriesOut (n d q : ℕ) : pvSpan n d ≤ pvSeriesWidth n d q := by sorry

theorem pvSeries_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (x : VariableInput n d) :
    ‖run (pvSeries n d q) (ReachPad (pvSeriesIn n d q) (pvPaddedInput x)) -
      ReachPad (pvSeriesOut n d q) (pvFullImages x)‖ ≤ 1/(q:ℝ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complete coherent front end including exact insertion, one full transform and exact trimming -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

def pvFrontWidth (n d q : ℕ) := pvSetupWidth n d+pvSeriesWidth n d q+pvTrimWidth n d

theorem pvSetupFit (n d q : ℕ) : pvSetupWidth n d ≤ pvFrontWidth n d q := by sorry

theorem pvSeriesFit (n d q : ℕ) : pvSeriesWidth n d q ≤ pvFrontWidth n d q := by sorry

theorem pvTrimRoom (n d q : ℕ) : pvTrimWidth n d ≤ pvFrontWidth n d q := by sorry

theorem pvFrontIn (n d q : ℕ) : pvSourceSpan n d ≤ pvFrontWidth n d q := by sorry

theorem pvFrontOut (n d q : ℕ) : pvSpan n d ≤ pvFrontWidth n d q := by sorry

def pvFront (hn : 2≤n) (hd : 2≤d) (q : ℕ) : Circuit (pvFrontWidth n d q) :=
  widen (pvSetupFit n d q) (pvSetup hn hd) ++
  widen (pvSeriesFit n d q) (pvSeries n d q) ++
  widen (pvTrimRoom n d q) (pvTrim hn d)

theorem pvFront_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (x : VariableInput n d) :
    ‖run (pvFront hn hd q) (ReachPad (pvFrontIn n d q) (pvSource hd x)) -
      ReachPad (pvFrontOut n d q) (pvImages x)‖ ≤ 1/(q:ℝ) := by sorry

theorem pvFront_reverse (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (x : VariableInput n d) :
    ‖run (dagger (pvFront hn hd q)) (ReachPad (pvFrontOut n d q) (pvImages x)) -
      ReachPad (pvFrontIn n d q) (pvSource hd x)‖ ≤ 1/(q:ℝ) := by sorry

theorem pvSource_norm (hn : 2≤n) (hd : 2≤d) (x : VariableInput n d) :
    ‖pvSource hd x‖ = 1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary gate generation for arbitrary fast capacity, alphabet and precision parameters -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

theorem pvSetup_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvSetupWidth (f q) (g q))
      (fun q => pvSetup (hn q) (hd q)) := by sorry

theorem pvTrim_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    Uniform parameters (fun q => pvTrimWidth (f q) (g q))
      (fun q => pvTrim (hn q) (g q)) := by sorry

theorem pvSeries_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvSeriesWidth (f q) (g q) (l q))
      (fun q => pvSeries (f q) (g q) (l q)) := by sorry

theorem pvSetupWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvSetupWidth (f q) (g q)) := by sorry

theorem pvTrimWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => pvTrimWidth (f q) (g q)) := by sorry

theorem pvSeriesWidth_fast (hf : Fast f) (hg : Fast g) (hl : Fast l) :
    Fast (fun q => pvSeriesWidth (f q) (g q) (l q)) := by sorry

theorem pvFrontWidth_fast (hf : Fast f) (hg : Fast g) (hl : Fast l) :
    Fast (fun q => pvFrontWidth (f q) (g q) (l q)) := by sorry

theorem pvFront_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvFrontWidth (f q) (g q) (l q))
      (fun q => pvFront (hn q) (hd q) (l q)) := by sorry

theorem pvFront_reverse_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvFrontWidth (f q) (g q) (l q))
      (fun q => dagger (pvFront (hn q) (hd q) (l q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear gate count up to logarithmic factors for both changes of frame -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

local notation "B" => SmallCycleControl.bits

theorem pvHeader_bound (hn : 2≤n) (d : ℕ) :
    bits (n+1) ≤ packetInScale n d := by sorry

theorem pvSource_bound (hn : 2≤n) (ha : a≤d) :
    pvSourceSpan n a ≤ 2*packetInScale n d := by sorry

theorem pvCut_bound (n : ℕ) (ha : a≤d+1) :
    n*pvCutFee n a ≤ 11*packetInScale n d := by sorry

theorem pvSetup_bound (hn : 2≤n) (hd : 2≤d) :
    pvSetupWidth n d + (pvSetup hn hd).length ≤ 300*packetInScale n (d+n) := by sorry

theorem pvTrimCount_bound (hn : 2≤n) (d : ℕ) :
    pvTrimCount n ≤ 55*packetInScale n (d+n) := by sorry

theorem pvTrim_bound (hn : 2≤n) (d : ℕ) :
    pvTrimWidth n d + (pvTrim hn d).length ≤ 1500*packetInScale n (d+n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1 coherent front end with one circuit and one uniform generator -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width)
open LabelConversion (Packed)
open SchurCode (pack)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurVariableSlice (Sorted W)
open SchurFront (VariableInput VarWord zeroWord)
open SchurVariable (padKey)
open Control ShuffleLift
open GridFlagAux (turn pack_turn)
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {l e h f g u o : ℕ → ℕ}
variable {v : ℕ → Bool}
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
open SchurFront (FrameKey Series entries expanded addr)

theorem pvFront_additive (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvFrontWidth n d q + (pvFront hn hd q).length ≤
      10000*packetInScale n (d+n) + 81000000*cosetOrderScale n q := by sorry

theorem pvFront_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvFrontWidth n d q + (pvFront hn hd q).length ≤
      163000000*cosetFrontScale n (d+n) q := by sorry

end FourierSchur.SmallUniform

end
end

-- Recursive Transform Front Published
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete coherent coset preparation for all retained lengths.
The circuit and its inverse use the same packed interface, and the
precision register is a binary natural number. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Front
open Model SmallUniform
open RecursiveCompiler.Direct.Explicit (Box Wiring)
open InteractionLayerNext (Printed)
open EffectiveLibraryBits
variable {n d q v : ℕ} {f g p : ℕ → ℕ}

def ordinary (hn : 2 ≤ n) (hd : 2 ≤ d) (q : ℕ) : Box :=
  ⟨pvFrontWidth n d q,pvFront hn hd q⟩

theorem ordinary_print (hf : Fast f) (hg : Fast g) (hp : Fast p)
    (hn : ∀ i, 2 ≤ f i) (hd : ∀ i, 2 ≤ g i) :
    Printed (fun i => ordinary (hn i) (hd i) (p i)) := by sorry

theorem ordinary_fee (hn : 2 ≤ n) (hd : 2 ≤ d) (q : ℕ) :
    (ordinary hn hd q).1 + (ordinary hn hd q).2.length ≤
      163000000*cosetFrontScale n (d+n) q := by sorry

theorem ordinary_ports {c : Box} {δ : ℝ} (hd : 2≤d)
    (h : RecursiveCompiler.Direct.Explicit.Link c (pvSource (n:=n) hd) pvImages δ) :
    Physical c n d hd δ := by sorry

theorem ordinary_actual (hn : 2 ≤ n) (hd : 2 ≤ d) (hq : 0 < q) :
    Physical (ordinary hn hd q) n d hd (1/(q:ℝ)) := by sorry

theorem ordinary_wiring (hn : 2 ≤ n) (hd : 2 ≤ d) (hq : 0 < q) (v : ℕ) :
    Wiring (wrapped hn d (ordinary hn hd q)) n d v hd (1/(q:ℝ)) := by sorry

end FourierSchur.RecursiveTransform.Front

end
end
