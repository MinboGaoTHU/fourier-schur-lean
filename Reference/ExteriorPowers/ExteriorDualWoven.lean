import Reference.ExteriorPowers.ExteriorDualRow
import Reference.ExteriorPowers.ExteriorCompressOrder
import Reference.Recursion.RecursionNodeTreeCost
import Reference.HarmonicAnalysis.PieriSpectrum
import Reference.Uniformity.GridOffset
import Reference.Uniformity.BranchSignTM
import Reference.Encodings.RectCorner
import Reference.ExteriorPowers.ExteriorFieldGroupsStandard
import Reference.PulseCircuits.BankJoinCert
import Reference.PulseCircuits.MaskedMachine
import Reference.PulseGeneration.RouteSwitchMass
import Reference.Uniformity.AlphabetSupport
import Reference.CircuitPrimitives.SmallUniformBoost

-- Exterior Dual Woven
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Put all copies on the original second word, in row-major order, and
identify the unrestricted collective matrix units of that word. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open Tableaux (Word)
open OriginalAlphabet (fullEntries fullHamiltonian)
open WordCasimir (vec E)

abbrev Long (r : ℕ) := Word (r*r) (r+r)
abbrev Physical (k r : ℕ) := HaarPair.Joint k (r*r) (r+r)
def reshape (w : Long r) : Rows r := fun i j => w (finProdFinEquiv (i,j))
def flatten (W : Rows r) : Long r :=
  fun a => let p := finProdFinEquiv.symm a; W p.1 p.2

theorem reshape_flatten (W : Rows r) : reshape (flatten W) = W := by sorry

theorem flatten_reshape (w : Long r) : flatten (reshape w) = w := by sorry

theorem reshape_replace (w : Long r) (i j : Fin r) (u : Modes r) :
    reshape (Function.update w (finProdFinEquiv (i,j)) u) = replace (reshape w) i j u := by sorry

def woven (k r : ℕ) : Vector k r →L[ℂ] Physical k r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun f => WithLp.toLp 2 (fun i => expandRows (read f i.1) (reshape i.2))
       map_add' := by
         intro f g
         apply PiLp.ext
         intro i
         simp [expandRows,read,mul_add]
       map_smul' := by
         intro c f
         apply PiLp.ext
         intro i
         simp [expandRows,read,mul_left_comm] } : Vector k r →ₗ[ℂ] Physical k r)

theorem woven_at (f : Vector k r) (w : Letters k r) (b : Long r) :
    woven k r f (w,b) = expandRows (read f w) (reshape b) := by sorry

theorem woven_perm (f : Vector k r) (w : Letters k r) (x : Group r) (h : middle x)
    (σ : Orders r) : woven k r f (w,flatten (permRows x h σ)) = orderAmplitude σ * f (w,x) := by sorry

theorem left_at (f : Physical k r) (w : Letters k r) (b : Long r) (u v : Modes r) :
    fullEntries k (r*r) (r+r) false u v f (w,b) =
      ∑ j, if w j = u then f (Function.update w j v,b) else 0 := by sorry

theorem right_at (f : Vector k r) (w : Letters k r) (b : Long r) (u v : Modes r) :
    fullEntries k (r*r) (r+r) true u v (woven k r f) (w,b) =
      expandRows (collective v u (read f w)) (reshape b) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A prefix-masked H⁺ pulse on an arbitrary joint input over the promised width spaces. The spectator sites are zero letters and the output uses the original real time. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState)
open NandCompiler (ket)
open OriginalAlphabet.Retained (evolution)

theorem real_slot (hk : k ≤ K) (hl : l ≤ K) (hb : 0 < b)
    {t : ℝ} (ht : |t| ≤ 1) (q : ElementaryFixed.W p) (hq : q = ElementaryFixed.quant p t)
    (x : HaarPair.Space k l b b) :
    ∃ v : Sections p K b, Supported b v ∧ (∀ c, v c ≠ 0 → c = ctrl K k l q) ∧
      ‖nativeState v‖ = ‖x‖ ∧
      nativeState v = ∑ i : Word k b × Word l b,
        x.val i • ket (nativeCode (ctrl K k l q) (double K hb i.1 i.2)) ∧
      nativeState (pulse b (fun _ => t) v) = ∑ i : Word k b × Word l b,
        (evolution k l b b false t x).val i •
          ket (nativeCode (ctrl K k l q) (double K hb i.1 i.2)) := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Alternating
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Swapping two positions in one copy negates the full embedded word. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open Equiv (swap)

def exchangeAt (i j l : Fin r) :=
  swap (finProdFinEquiv (i,j)) (finProdFinEquiv (i,l))

theorem exchange_reshape (b : Long r) (i j l : Fin r) :
    reshape (b ∘ exchangeAt i j l) =
      Function.update (reshape b) i (reshape b i ∘ swap j l) := by sorry

theorem expand_alternating (f : Group r → ℂ) (W : Rows r) (i j l : Fin r) (h : j ≠ l) :
    expandRows f (Function.update W i (W i ∘ swap j l)) = -expandRows f W := by sorry

theorem woven_alternating (f : Vector k r) (w : Letters k r) (b : Long r) (i j l : Fin r)
    (h : j ≠ l) :
    woven k r f (w,b ∘ exchangeAt i j l) = -woven k r f (w,b) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Images
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both unrestricted two-word operators of (2.9), at the actual word
lengths k and r². The sign is on the contraction, with no sign on the swap. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open OriginalAlphabet (fullEntries fullHamiltonian)
open Collective (contractSum swapSum)

theorem matrix_totals (f : Vector k r) (w : Letters k r) (b : Long r) (d : Bool) :
    fullHamiltonian k (r*r) (r+r) d (woven k r f) (w,b) =
      expandRows (lanes d (read f) w) (reshape b) := by sorry

def signedTime (d : Bool) (t : ℝ) := if d then -t else t

theorem matrix_scaled (f : Vector k r) (d : Bool) (t : ℝ) :
    ((((-(signedTime d t) / (r:ℝ) : ℝ) : ℂ) * Complex.I) •
      (fullHamiltonian k (r*r) (r+r) d (woven k r f))) =
      woven k r (((-Complex.I * (t:ℂ)) • H k r d) f) := by sorry

theorem word_evolution (f : Vector k r) (d : Bool) (t : ℝ) :
    QueryPrecision.evolution (fullHamiltonian k (r*r) (r+r) d) r (signedTime d t)
      (woven k r f) = woven k r (pulse k r d t f) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Initial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The initially occupied subset is the second summand.  With the inverse
permutation written to the order tape, its coefficients are the ordinary
normalized alternating tensor coefficients of the set-1 letters. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

def filled (r : ℕ) : Group r := fun _ => entries (Fin.natAdd r : Fin r → Modes r)

theorem filled_ordered (r : ℕ) : StrictMono (Fin.natAdd r : Fin r → Modes r) := by sorry

theorem filled_middle (r : ℕ) : middle (filled r) := by sorry

theorem filled_sorted (i : Fin r) : sortedRows (filled r) (filled_middle r) i = Fin.natAdd r := by sorry

def filledRows (σ : Orders r) : Rows r :=
  fun i j => finSumFinEquiv (Sum.inr (σ i j))

theorem filled_rows (σ : Orders r) :
    filledRows σ = permRows (filled r) (filled_middle r) (fun i => (σ i).symm) := by sorry

theorem filled_value (σ : Orders r) (f : Vector k r) (w : Letters k r) :
    woven k r f (w,flatten (filledRows σ)) = orderAmplitude σ * f (w,filled r) := by sorry

theorem filled_weight (σ : Orders r) :
    orderAmplitude σ = (Real.sqrt (Fintype.card (Orders r):ℝ) : ℂ)⁻¹ * ∏ i, rowSign (σ i) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Positions
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every nonzero coefficient of the expanded vector has unique occupied
subsets and unique permutation labels. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

abbrev Middle (r : ℕ) := {x : Group r // middle x}
abbrev Source (r : ℕ) := Middle r × Orders r

def arrange (p : Source r) : Long r := flatten (permRows p.1.val p.1.property p.2)

theorem arrange_shape (p : Source r) : shape (reshape (arrange p)) = p.1.val := by sorry

theorem arrange_injective (r : ℕ) : Function.Injective (arrange (r:=r)) := by sorry

theorem arrange_exists (W : Rows r) (hi : ∀ i, Function.Injective (W i)) :
    ∃ p : Source r, permRows p.1.val p.1.property p.2 = W := by sorry

theorem woven_outside (f : Vector k r) (w : Letters k r) (b : Long r)
    (hb : b ∉ Set.range (arrange (r:=r))) :
    woven k r f (w,b) = 0 := by sorry

theorem arrange_sum {A : Type*} [AddCommMonoid A] (f : Vector k r) (w : Letters k r)
    (T : Long r → ℂ → A) (ht : ∀ b, T b 0 = 0) :
    (∑ b : Long r, T b (woven k r f (w,b))) =
      ∑ x : Middle r, ∑ σ : Orders r, T (flatten (permRows x.val x.property σ))
        (orderAmplitude σ * f (w,x.val)) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rescaling physical sections preserves each promised width and commutes with the actual native encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Query.Wire (nativeState)

theorem fits_scale (a : ℂ) (v : Register n b) (h : fits D s v) :
    fits D s (a • v) := by sorry

theorem supported_scale (a : ℂ) (v : Sections p K b) (h : Supported D v) :
    Supported D (a • v) := by sorry

theorem native_scale (a : ℂ) (v : Sections p K b) :
    nativeState (a • v) = a • nativeState v := by sorry

theorem pulse_scale (D : ℕ) (T : Controls p K → ℝ) (a : ℂ) (v : Sections p K b) :
    pulse D T (a • v) = a • pulse D T v := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exterior word meets the actual Schur–Weyl width promise r. In any
letter basis, a weight larger than r repeats a letter in one alternating row.
Swapping the two equal positions then annihilates the coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open Equiv (swap)
open SlotBlocks (tensor slots)
open SiteWidth (Width width_iff count)
open WordCasimir (vec)

theorem repeat_row (b : Long r) (a : Modes r) (h : r < count b a) :
    ∃ i j l : Fin r, j ≠ l ∧ b ∘ exchangeAt i j l = b := by sorry

theorem auxiliary_width (f : Vector k r) (w : Letters k r) :
    Width r (HaarPair.second w (woven k r f)) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Main Grover Copy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Controlled copying into the temporary address field -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open GridFlagAux (copyOp addr bitXor multiplex_ket)
open NandCompiler (quantum_ket)
open NandCompiler (left_inj right_inj)

def copyBank (ha : 0<a) (w : Fin a ↪ Fin n) : Transfers (a-1) (n+a) where
  src i := right n a (Fin.cast (Nat.sub_add_cancel ha) i)
  dst i := left n a (w (Fin.cast (Nat.sub_add_cancel ha) i))
  apart _ _ := (separate _ _ _ _).symm
  distinct := (left_inj _ _).comp (w.injective.comp (Fin.cast_injective _))

def copy (ha : 0<a) (w : Fin a ↪ Fin n) := sendBits (copyBank ha w)

theorem copy_length (ha : 0<a) (w : Fin a ↪ Fin n) : (copy ha w).length = a := by sorry

theorem copy_run (ha : 0<a) (w : Fin a ↪ Fin n) :
    run (copy ha w) = multiplex (flat n a) (copyOp w) := by sorry

theorem copy_addr_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (ha : ∀ i, 0<g i) :
    Uniform parameters (fun i => f i+(g i+h i)+g i)
      (fun i => copy (ha i) (addr (f i) (g i) (h i))) := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Place
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomially indexed embeddings of active registers -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place promote nest)
open TMPlaceCore (fast_unsigned)

theorem place_print {U : ∀ i, Circuit (f i)} (hu : Uniform parameters f U)
    (L : ∀ i, Model.Layout (g i) (f i) (h i)) (hg : Fast g)
    (A : ℕ → ℕ → ℕ)
    (ha : ∀ {v j : ℕ → ℕ}, Fast v → Fast j → Fast (fun i => A (v i) (j i)))
    (he : ∀ i k, (L i (.inl k)).val = A i k.val) :
    Uniform parameters g (fun i => place (L i) (U i)) := by sorry

theorem flat_print {U : ∀ i, Circuit (f i)} (hu : Uniform parameters f U) (hf : Fast f)
    (hg : Fast g) :
    Uniform parameters (fun i => f i+g i) (fun i => place (flat (f i) (g i)) (U i)) := by sorry

theorem promote_left (E : Model.Layout N n a) (S : Model.Layout a m b) (i : Fin n) :
    promote E S (.inl (left n m i)) = E (.inl i) := by sorry

theorem promote_right (E : Model.Layout N n a) (S : Model.Layout a m b) (i : Fin m) :
    promote E S (.inl (right n m i)) = E (.inr (S (.inl i))) := by sorry

theorem promote_passive (E : Model.Layout N n a) (S : Model.Layout a m b) (i : Fin b) :
    promote E S (.inr i) = E (.inr (S (.inr i))) := by sorry

theorem nest_active (E : Model.Layout N n a) (S : Model.Layout n m b) (i : Fin m) :
    nest E S (.inl i) = E (.inl (S (.inl i))) := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end

-- Exterior Tint Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary request uniformity for the chosen side and inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint
open Model Model.Generation NandCompiler HaarLoops
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open A2TM EffectiveLibraryBits EffectiveLibraryTime
open Control (placeGate place)
open Hot (rows rows_at bankLayout)
open SmallEraseTM (Stream parameters recordOne fast_recordOne fast_range)
open DigitalPulse.Edge.Series.Tests (printI localI)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallUniform (binary_k unary_budget)
open EffectiveLibraryInteger (tuple)
open TMPlaceCore (fast_unsigned)
variable {S P W M : ℕ → ℕ}

open Control (flat)
variable {T : ℕ → ℕ} {dual : ℕ → Bool} {v : ℕ → Choice}

theorem raw_fast (hs : Fast S) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => raw (S z) (P z) (W z)) := by sorry

theorem width_fast (hs : Fast S) (ht : Fast T) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => width (S z) (T z) (P z) (W z)) := by sorry

theorem data_uniform (hs : Fast S) (ht : Fast T) (hp : Fast P) (hw : Fast W)
    (hd : Fast dual) (hc : Fast (fun z => (v z).1))
    (ha : Fast (fun z => (v z).2.1)) (hu : Fast (fun z => (v z).2.2.val)) :
    Uniform parameters (fun z => width (S z) (T z) (P z) (W z))
      (fun z => data (S z) (T z) (P z) (W z) (dual z) (v z)) := by sorry

theorem data_bound (k l p w : ℕ) (dual : Bool) (v : Choice) :
    (data k l p w dual v).length ≤ (k+l)*(p+8) := by sorry

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Masked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A quarter-turn conditioned on both the active and the set bit.
The spare letter may contain arbitrary data. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}

def kick (n m : ℕ) : Circuit (n+3) :=
  List.replicate m (turnI (topBit n))

theorem kick_at (m : ℕ) (x : Bits (n+3)) (v : Space (n+3)) :
    run (kick n m) v x = (if x (topBit n) then Complex.I^m else 1)*v x := by sorry

def paint (n m : ℕ) : Circuit (n+3) :=
  latch n ++ kick n m ++ dagger (latch n)

theorem paint_at (m : ℕ) (x : Bits n) (s o : Bool) (v : Space (n+3)) :
    run (paint n m) v (cell x s o false) =
      (if o && s then Complex.I^m else 1)*v (cell x s o false) := by sorry

def gateAt (p w : ℕ) (d : Bool) (v : Choice) : Circuit (p+w+3) :=
  localGate p w v.2.1 ++ paint (p+w) (times d v.2.2)

def symbol (p w : ℕ) (d : Bool) (v : Choice) : Circuit (BitCircuit.width (CharAt p w)) :=
  relabel (Ma.resize p w).symm (letter p w d v)

theorem symbol_entry (x y : CharAt p w) (d : Bool) (v : Choice) :
    run (symbol p w d v) (ket (code x)) (code y) =
      run (letter p w d v) (ket (Ma.atLetter x)) (Ma.atLetter y) := by sorry

theorem gate_entry (x y : CharAt p w) (d : Bool) (v : Choice) (o u : Bool) :
    run (gateAt p w d v) (ket (mark x o)) (mark y u) =
      if u = o then if o then run (symbol p w d v) (ket (code x)) (code y)
        else ket (code x) (code y) else 0 := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Lanes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The noncomputable layout of abstract coded symbols is used only in
the proof. All physical wires use consecutive arithmetic addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}

def stripGates (K p w : ℕ) (d : Bool) (v : Choice) :=
  bank (fun _ : Fin K => gateAt p w d v)

theorem strip_entry (x y : Initial p w K) (d : Bool) (v : Choice)
    {C : Circuit (BitCircuit.width (Initial p w K))}
    (hc : gated K (2*(2^p*2^w)) (symbol p w d v) C) :
    run (stripGates K p w d v) (ket (strip x)) (strip y) =
      run C (ket (code x)) (code y) := by sorry

def half (K p w : ℕ) (d : Bool) (v : Choice) (e : Bool) : Circuit (K*(p+w+3)) :=
  if e then stripGates K p w d v else []

def target (p w : ℕ) (d : Bool) (v : Choice) (e : Bool) :
    Circuit (BitCircuit.width (CharAt p w)) :=
  if e then symbol p w d v else []

def Corresponds (K p w : ℕ) (d : Bool) (v : Choice) (e : Bool)
    (C : Circuit (BitCircuit.width (Initial p w K))) : Prop :=
  gated K (2*(2^p*2^w)) (target p w d v e) C ∧
    ∀ x y : Initial p w K, run (half K p w d v e) (ket (strip x)) (strip y) =
      run C (ket (code x)) (code y)

theorem reference (K p w : ℕ) (d : Bool) (v : Choice) (e : Bool) :
    ∃ C, Corresponds K p w d v e C := by sorry

def lanes (K p w : ℕ) (d : Bool) (v : Choice) :=
  both (half K p w false v (!v.1)) (half K p w d v v.1)

def tint (K p w : ℕ) (d : Bool) (v : Choice) : Circuit (total K p w) :=
  relabel (wire K (p+w+2)) (lanes K p w d v)

theorem tint_entry (d : Bool) (v : Choice) (x y : Pair p w K)
    {C D : Circuit (BitCircuit.width (Initial p w K))}
    (hc : Corresponds K p w false v (!v.1) C) (hd : Corresponds K p w d v v.1 D) :
    run (tint K p w d v) (ket (ready x)) (ready y) =
      run (both C D) (ket (code x)) (code y) := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Enter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One and the same printed circuit for every choice of active
letters and every value of the spare symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open HaarTail (PairWords routeBasis)
open PulseGrid (backBasis)
open PulseSlot.Variable.Physical.Masked.Link (entered flip scratch)

theorem tint_whole (d : Bool) (v : Choice)
    {C D : Circuit (BitCircuit.width (Initial p w K))}
    (hc : Corresponds K p w false v (!v.1) C) (hd : Corresponds K p w d v v.1 D)
    (x : Space (BitCircuit.width (Pair p w K))) :
    run (tint K p w d v) (loaded K p w x) = loaded K p w (run (both C D) x) := by sorry

theorem tint_action (d : Bool) (v : Choice) (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) :
    run (tint K p w d v) (loaded K p w (registerPair c f x)) =
    loaded K p w (registerPair c f (routeBasis k l (ExteriorTint.basis p w d v) x)) := by sorry

def enter (K p w : ℕ) (d : Bool) (v : Choice) : Circuit (total K p w) :=
  List.append (tint K p w d v) (place (flat (Link.data K p w) (scratch K)) (flip K p w))

theorem enter_action (d : Bool) (v : Choice) (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) :
    run (enter K p w d v) (loaded K p w (registerPair c f x)) =
    entered c f (routeBasis k l (ExteriorTint.basis p w d v) x) := by sorry

theorem leave_action (d : Bool) (v : Choice) (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) :
    run (dagger (enter K p w d v)) (entered c f x) =
    loaded K p w (registerPair c f (backBasis k l (ExteriorTint.basis p w d v) x)) := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact physical length of the forward and inverse words. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}

theorem gateAt_length (p w : ℕ) (d : Bool) (v : Choice) :
    (gateAt p w d v).length = Physical.Masked.cost p v.2.1 + 14 + times d v.2.2 := by sorry

theorem strip_length (K p w : ℕ) (d : Bool) (v : Choice) :
    (stripGates K p w d v).length = K*(Physical.Masked.cost p v.2.1 + 14 + times d v.2.2) := by sorry

theorem tint_length (K p w : ℕ) (d : Bool) (v : Choice) :
    (tint K p w d v).length = K*(Physical.Masked.cost p v.2.1 + 14 + times (v.1 && d) v.2.2) := by sorry

theorem enter_length (K p w : ℕ) (d : Bool) (v : Choice) :
    (enter K p w d v).length = K*(Physical.Masked.cost p v.2.1 + 14 + times (v.1 && d) v.2.2) + (K+K)*3 := by sorry

theorem enter_bound (K p w : ℕ) (d : Bool) (v : Choice) :
    (enter K p w d v).length ≤ K*(p+41) := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Gate Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every latch, masked Walsh operation and phase is printed by a
single request machine. The number of quarter-turns is binary. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open DigitalPulse.Edge.Series.Tests (uniformI)

theorem kick_uniform (hn : Fast N) (hs : Fast S) (b : ℕ) (hb : ∀ z, S z ≤ b) :
    Uniform parameters (fun z => N z + 3) (fun z => kick (N z) (S z)) := by sorry

theorem gateAt_uniform (hp : Fast P) (hw : Fast W) (hd : Fast D)
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => P z + W z + 3)
      (fun z => gateAt (P z) (W z) (D z) (V z)) := by sorry

theorem half_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (hd : Fast D) (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val))
    (he : Fast E) :
    Uniform parameters (fun z => N z*(P z+W z+3))
      (fun z => half (N z) (P z) (W z) (D z) (V z) (E z)) := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Enter Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Definition 2.1 printers of both orientations of the physical
basis and the subsequent masked address change. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}

theorem tint_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (hd : Fast D) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => tint (N z) (P z) (W z) (D z) (V z)) := by sorry

theorem enter_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (hd : Fast D) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => enter (N z) (P z) (W z) (D z) (V z)) := by sorry

theorem leave_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (hd : Fast D) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => dagger (enter (N z) (P z) (W z) (D z) (V z))) := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Banks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exterior arrays in bank, group, copy and site order. The
within-group letter is exactly the binary digit input used by the
local exchange. Its set bit follows the offset bits. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open ShuffleLift (slot slot_ket slot_run slot_block)
open ExteriorHaar (Register route unroute route_at unroute_at rawGroups concrete_phase)
open SmallUniform (digitInput)
open HaarTail (routeBasis)
open PulseSlot.Variable.Physical.Masked.Link (entered)
open ExteriorFlow (phase install)
open scoped InnerProductSpace
variable {a b m u : ℕ}

abbrev extent (w : ℕ) := (2^w*2^w)*(w+1)
abbrev tray (g w : ℕ) := g * extent w
abbrev extra (g w : ℕ) := tray g w + tray g w

def groupWord (x : Register g r) (q : Bool) (γ : Fin g) :
    Tableaux.Word (r*r) (r+r) := fun a =>
  let b := (finProdFinEquiv (m:=r) (n:=r)).symm a
  finSumFinEquiv (x.2 (((q,γ),b.1),b.2))

theorem group_at (x : Register g r) (q : Bool) (γ : Fin g) (i j : Fin r) :
    groupWord x q γ (finProdFinEquiv (i,j)) = finSumFinEquiv (x.2 (((q,γ),i),j)) := by sorry

theorem group_width (w : ℕ) :
    BitCircuit.width (LabelConversion.Packed (2^w*2^w) (Fin (2^w+2^w))) = extent w := by sorry

def address (w : ℕ) := finCongr (group_width w)

def localBits (x : Register g (2^w)) (q : Bool) (γ : Fin g) : Bits (extent w) :=
  code (digitInput (groupWord x q γ)) ∘ (address w).symm

def trayBits (x : Register g (2^w)) (q : Bool) : Bits (tray g w) :=
  (read (Hot.rows g (extent w))).symm (localBits x q)

theorem tray_read (x : Register g (2^w)) (q : Bool) (γ : Fin g) :
    read (Hot.rows g (extent w)) (trayBits x q) γ = localBits x q γ := by sorry

def bothBanks (x : Register g (2^w)) : Bits (extra g w) :=
  join (trayBits x false) (trayBits x true)

theorem bothBanks_inj : Function.Injective (@bothBanks g w) := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Shell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical vector of a coherent data and two-bank state. The encoding
is isometric even when the banks are entangled with both data words. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open ShuffleLift (slot slot_ket slot_run slot_block)
open ExteriorHaar (Register route unroute route_at unroute_at rawGroups concrete_phase)
open SmallUniform (digitInput)
open HaarTail (routeBasis)
open PulseSlot.Variable.Physical.Masked.Link (entered)
open ExteriorFlow (phase install)
open scoped InnerProductSpace
variable {a b m u : ℕ}

theorem branch_norm {I : Type} [Fintype I] (e : Layout n b a) {r : I → Bits a}
    (hr : Function.Injective r) (x : I → Space b) :
    ‖∑ i, slot e (r i) (x i)‖^2 = ∑ i, ‖x i‖^2 := by sorry

abbrev room (K p w : ℕ) := (Link.data K p w + Link.scratch K) + extra (2^p) w

def shell (c : Frame p w K k) (f : Frame p w K l) (x : ExteriorHaar.W k l (2^p) (2^w)) :
    Space (room K p w) :=
  ∑ z, slot (flat (Link.data K p w + Link.scratch K) (extra (2^p) w)) (bothBanks z)
    (loaded K p w (registerPair c f (x z)))

def staged (c : Frame p w K k) (f : Frame p w K l) (x : ExteriorHaar.W k l (2^p) (2^w)) :
    Space (room K p w) :=
  ∑ z, slot (flat (Link.data K p w + Link.scratch K) (extra (2^p) w)) (bothBanks z)
    (entered c f (x z))

theorem register_norm (c : Frame p w K k) (f : Frame p w K l) (x : States k l (2^p) (2^w)) :
    ‖registerPair c f x‖ = ‖x‖ := by sorry

theorem shell_norm (c : Frame p w K k) (f : Frame p w K l) (x : ExteriorHaar.W k l (2^p) (2^w)) :
    ‖shell c f x‖ = ‖x‖ := by sorry

theorem shell_sub (c : Frame p w K k) (f : Frame p w K l)
    (x y : ExteriorHaar.W k l (2^p) (2^w)) :
    shell c f (x-y) = shell c f x - shell c f y := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Site
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Isolate a single bank and group. Every other auxiliary letter is
retained independently of the projected local word. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}

abbrev Field (r : ℕ) := Word (r*r) (r+r)

def setWord (x : Register g r) (q : Bool) (a : Fin g) (b : Field r) : Register g r :=
  (x.1,fun s => if s.1.1 = (q,a) then finSumFinEquiv.symm (b (finProdFinEquiv (s.1.2,s.2)))
    else x.2 s)

theorem setWord_self (x : Register g r) (q : Bool) (a : Fin g) :
    setWord x q a (groupWord x q a) = x := by sorry

theorem setWord_get (x : Register g r) (q : Bool) (a : Fin g) (b : Field r) (i j : Fin r) :
    (setWord x q a b).2 (((q,a),i),j) =
      finSumFinEquiv.symm (b (finProdFinEquiv (i,j))) := by sorry

theorem setWord_replace (x : Register g r) (q : Bool) (a : Fin g) (b : Field r)
    (i j : Fin r) (u : Row r) :
    setWord x q a (Function.update b (finProdFinEquiv (i,j)) (finSumFinEquiv u)) =
      ((setWord x q a b).1, Function.update (setWord x q a b).2 (((q,a),i),j) u) := by sorry

open ExteriorHaar (fibersAux fibersAux_apply pair_apply)

theorem site_amplitude (s : Slot (Bool × Fin g) r) (i j : Row r)
    (v : W k l g r) (x : Register g r) :
    fibersAux (States k l g r) (ExteriorPulse.site Unit s i j) v x =
    if i = x.2 s then v (x.1,Function.update x.2 s j) else 0 := by sorry

theorem field_amplitude (q : Bool) (a : Fin g) (x : Register g r)
    (i j : Row r) (v : W k l g r) (b : Field r) :
    localField k l r q a i j v (setWord x q a b) =
      ∑ s, if b s = finSumFinEquiv i then
        v (setWord x q a (Function.update b s (finSumFinEquiv j))) else 0 := by sorry

open ExteriorHaar (lettersByGroup)
open PulseCompact (view view_unit OutsideOnly)
open SiteWidth (Outside)
open DigitalPulse (unitMatrix)

def letters (r : ℕ) (a : Fin g) : Fin (r+r) ↪ Fin (2*(g*r)) where
  toFun u := HaarLoops.letterIndex (lettersByGroup g r (a,finSumFinEquiv.symm u))
  inj' := by
    intro i j h
    exact finSumFinEquiv.symm.injective (Prod.mk.inj ((lettersByGroup g r).injective
      ((HaarExpand.alphabet g r).injective h))).2

theorem letters_apply (a : Fin g) (i : Row r) :
    letters r a (finSumFinEquiv i) = letterIndex (lettersByGroup g r (a,i)) := by sorry

theorem in_group (a : Fin g) (i : Fin (2*(g*r))) :
    i ∈ Set.range (letters r a) ↔ ((HaarExpand.alphabet g r).symm i).2.1 = a := by sorry

abbrev Data (k l g r m : ℕ) :=
  States k l g r →ₗ[ℂ] (Word m (r+r) → ℂ)

def takeL (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (y : Word l (2*(g*r))) : Data k l g r s.card :=
  (view (letters r a) s x).comp ((HaarPair.first y).comp
    (HaarPair.space k l (2*(g*r)) (g*r)).subtype)

def takeR (a : Fin g) (s : Finset (Fin l)) (x : Outside s (2*(g*r)))
    (y : Word k (2*(g*r))) : Data k l g r s.card :=
  (view (letters r a) s x).comp ((HaarPair.second y).comp
    (HaarPair.space k l (2*(g*r)) (g*r)).subtype)

def Clause (a : Fin g) (w : Bool) (T : Data k l g r m) : Prop :=
  ∀ (i j : Row r) (v : States k l g r),
  T (HaarPulse.collective k l g r false w (letterIndex (lettersByGroup g r (a,i)))
    (letterIndex (lettersByGroup g r (a,j))) v) =
    unitMatrix m (finSumFinEquiv i) (finSumFinEquiv j) *ᵥ T v

theorem clauseL (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (hx : OutsideOnly (letters r a) s x) (y : Word l (2*(g*r))) :
    Clause a false (takeL a s x y) := by sorry

theorem clauseR (a : Fin g) (s : Finset (Fin l)) (x : Outside s (2*(g*r)))
    (hx : OutsideOnly (letters r a) s x) (y : Word k (2*(g*r))) :
    Clause a true (takeR a s x y) := by sorry

end FourierSchur.ExteriorTint.Local

end
end
