import Reference.PulseCircuits.PortIntro
import Reference.QueryCircuits.QueryKeyCost
import Reference.PulseCircuits.BankJoinMirror
import Reference.AlphabetCircuits.DensePair
import Reference.SchurTransform.RefinementCircuit
import Reference.PulseCircuits.RegisterLoadingFrontTM
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.AlphabetCircuits.ActiveKeysJoint
import Reference.PulseCircuits.VacuaSockets
import Reference.PulseCircuits.PortSparseShape
import Reference.PulseCircuits.VacuumCapacity
import Reference.PulseCircuits.SparseCapSeedAction
import Reference.PulseCircuits.WireRows
import Reference.AlphabetCircuits.SparseFeesDigitalCost
import Reference.AlphabetCircuits.ActiveKeysAmplitude
import Reference.PulseCircuits.WireSparsePhysical

-- Pulse Slot Bank Join Cert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Common digital-slot certificate. It retains the concrete gate list,
the same transcript in both directions and the ambient D in the
dimension cap. Each size and alphabet refers to the same printer. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (closesUnderWires budget)
variable {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ} {u d : ℕ}

abbrev bitsAt (A : ℝ) (r L : ℕ) := callBits L (A+4+6) 1 r
abbrev precisionAt (A : ℝ) (r L : ℕ) := Real.exp (-(budget A r)*L)

def callsAt (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  List.replicate (uses A r a z) (sizeCall z)

def Receipt (lib : Library) (v : Σ n, Circuit n) (A : ℝ) (r : ℕ) (a : ℝ)
    (L K j D : ℕ) (G : Polynomial ℕ) : Prop :=
  recorded lib v.2 (bitsAt A r L) K j D (G.eval L) (precisionAt A r L)
    (callsAt A r a (request L K D j))

structure Certified (lib : Library) (V : ℕ → Σ n, Circuit n) (A : ℝ) (r : ℕ) (a : ℝ)
    (L M D : ℕ) (G R : Polynomial ℕ) : Prop where
  closed : closesUnderWires lib
  priced : ∀ u : ℕ, 1 ≤ u → M ≤ D*u → Priced lib (u^3*R.eval L)
  records : ∀ K j : ℕ, 0 < K → K ≤ M → j ≤ D →
    Receipt lib (V (request L K D j)) A r a L K j D G

theorem Certified.slot (h : Certified lib V A r a L M D G R)
    (hk : 0 < K) (hm : K ≤ M) (hj : j ≤ D) :
    Compiles lib (digitalStep (bitsAt A r L) K j D)
      (K*G.eval L) (max 1 ((K:ℝ)/D)*G.eval L) (precisionAt A r L) := by sorry

theorem Certified.bank (h : Certified lib V A r a L M D G R)
    (hM : 0 < M) (hu : 1 ≤ u) (hm : M ≤ D*u) (hd : 0 < d) (hD : d ≤ D) :
    QuerySegmentsBank.Bank lib (bitsAt A r L) M d D (G.eval L)
      (u^3*R.eval L) (precisionAt A r L) := by sorry

theorem Certified.total (h : Certified lib V A r a L M D G R)
    (hu : 1 ≤ u) (hm : M ≤ D*u) (hk : 0 < K) (hk' : K ≤ M) (hj : j ≤ D) :
    let S := V (request L K D j)
    S.1 + S.2.length + (dagger S.2).length ≤ K * (u^3*(G+2*(G+G*R)).eval L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Compile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Join two output-sensitive slot printers under a common price
polynomial without padding the chosen device. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (closesUnderWires)
open HaarFinalParam (bits)
variable {Y : Library} {G₁ G₂ R₁ R₂ : Polynomial ℕ}

def Fragment (lib : Library) (V : ∀ z, Circuit (W z)) (A : ℝ) (r : ℕ) (a : ℝ)
    (L M D : ℕ) (G : Polynomial ℕ) (ok : ℕ → Prop) : Prop :=
  ∀ K j : ℕ, 0 < K → K ≤ M → j ≤ D → ok K →
    recorded lib (V (request L K D j)) (bitsAt A r L) K j D (G.eval L)
      (precisionAt A r L) (callsAt A r a (request L K D j))

theorem join_records (hL : 1 ≤ L)
    (hs : Fragment lib S A r a L M D G₁ (fun K => K < 2^bits L countPower D))
    (hf : Fragment Y F A r a L M D G₂ (fun K => 2^bits L countPower D ≤ K))
    (hk : 0 < K) (hm : K ≤ M) (hj : j ≤ D) :
    Receipt (combined lib Y) (chosen S F (request L K D j)) A r a L K j D (G₁ + G₂) := by sorry

theorem compile (hL : 1 ≤ L)
    (cs : closesUnderWires lib) (cf : closesUnderWires Y)
    (ps : Priced lib (R₁.eval L)) (pf : ∀ u : ℕ, M ≤ D*u → Priced Y (u^3*R₂.eval L))
    (hs : Fragment lib S A r a L M D G₁ (fun K => K < 2^bits L countPower D))
    (hf : Fragment Y F A r a L M D G₂ (fun K => 2^bits L countPower D ≤ K)) :
    Certified (combined lib Y) (chosen S F) A r a L M D (G₁+G₂) (R₁+R₂) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The numerical transcript fields are available on the binary request
without generating or traversing the gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open GridPrinter (fadd fmul)
open Query.Wire (fanAccuracy fan_fast precision_fast)
open Vacua (precisionFactor)
open ActiveKeys (callsPerSegment invocations)

theorem segment_fast (A a : ℝ) : Fast (callsPerSegment A a) := by sorry

theorem invocations_fast (A C a : ℝ) (dual : Bool) : Fast (invocations A C a dual) := by sorry

theorem calls_fast (A : ℝ) (r : ℕ) (a : ℝ) (dual : Bool) :
    Fast (fun z => calls A r a z dual) := by sorry

theorem uses_fast (A : ℝ) (r : ℕ) (a : ℝ) : Fast (uses A r a) := by sorry

theorem size_fast : Fast sizeCall := by sorry

theorem transcript_fast (A : ℝ) (r : ℕ) (a : ℝ) :
    Fast (fun z => (callsAt A r a z).length) ∧
    Fast sizeCall ∧ ∀ z i, (callsAt A r a z)[i]? =
      if i < (callsAt A r a z).length then some (sizeCall z) else none := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Ticket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Real time at a single ticket. The ticket contains the same generated
gates after naming the external wires. Both orientations are billed against
the exact printed transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (nativeWidth closesUnderWires reindexLabels relabel_trace route_reverse)
open PulseRoutePlace (relabel relabel_length)
open RowRecursionPrice (Slots Ticket)
open QueryPhysical (wiresCount pulse digital rounding roundoff Suitable)
open PulseCompact (defect)
variable {m : ℕ} {qs : List ℕ} {C : Circuit n}

/-- The abstract external wire names have no gate or time cost. -/
def withNames (b K j : ℕ) (v : Σ n, Circuit n) : Σ n, Circuit n :=
  if h : nativeWidth b K j ≤ v.1 then ⟨v.1,relabel (reindexLabels h) v.2⟩ else v

def display (t : Ticket lib b D H ε) : Σ n, Circuit n := ⟨_,t.code⟩

theorem withNames_length (b K j : ℕ) (v : Σ n, Circuit n) :
    (withNames b K j v).2.length = v.2.length := by sorry

theorem real_lift {f : Model.Space (wiresCount b K j) → Model.Space n}
    (hd : 0 < D) {P : Model.Space (wiresCount b K j) →ₗᵢ[ℂ] Model.Space n}
    (h : ∀ x y, digitalStep b K j D x y → ‖f x - P y‖ ≤ ε*‖x‖) :
    ∀ x y, QueryPhysical.idealStep b K j D x y →
      ‖f x - P y‖ ≤ (ε + roundoff b K j D) * ‖x‖ := by sorry

theorem ideal_time {C : Circuit (wiresCount b K j + m)} (hd : 0 < D)
    (he : Query.Wire.implements C b K j D ε) :
    ∀ x y, QueryPhysical.idealStep b K j D x y →
      ‖run C (Model.clean _ m x) - Model.clean _ m y‖ ≤ (ε + roundoff b K j D) * ‖x‖ := by sorry

theorem logical_ticket (hd : 0 < D) (h : Query.Wire.implements C b K j D ε)
    (hw : n ≤ K*H) (hg : g ≤ K*H) (hs : squares qs ≤ K*H)
    (hm : ∀ t ∈ qs, (t:ℝ) ≤ max 1 ((K:ℝ)/D)*H)
    (hf : Billed lib C g qs) (hr : Billed lib (dagger C) g qs) :
    ∃ t : Ticket lib b D H ε, t.key = (K,j) ∧ t.calls = qs ∧
      display t = ⟨n,C⟩ ∧ Billed lib (dagger t.code) t.ordinary t.calls := by sorry

theorem issue_ticket (hd : 0 < D) (hc : closesUnderWires lib)
    (h : recorded lib C b K j D H ε qs) :
    ∃ t : Ticket lib b D H ε, t.key = (K,j) ∧ t.calls = qs ∧
      display t = withNames b K j ⟨n,C⟩ ∧ Billed lib (dagger t.code) t.ordinary t.calls := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Flags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two independent classical output flags select complex conjugation
and reversal. Both bits may vary with the binary request. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open QuerySegmentsConjugate (bar gate)
open QuerySegmentsConjugate.Print (uniform_bar)
open QueryPhysical (Extended)
variable {V : ℕ → Σ n, Circuit n} {E : ∀ z, Circuit (W z)} {C : Circuit n}
variable {c i : ℕ → Bool} {l : List ℕ}

theorem uniform_choice (hw : Fast W) (hc : Fast c)
    (hs : Uniform parameters _ S) (he : Uniform parameters _ E) :
    Uniform parameters _ (fun z => if c z then S z else E z) := by sorry

def facing (c i : Bool) (C : Circuit n) : Circuit n :=
  if i then dagger (oriented c C) else oriented c C

theorem facing_length (c i : Bool) (C : Circuit n) : (facing c i C).length = C.length := by sorry

theorem facing_uniform (hw : Fast W) (hc : Fast c) (hi : Fast i)
    (hs : Uniform parameters _ S) :
    Uniform parameters _ (fun z => facing (c z) (i z) (S z)) := by sorry

theorem Generated.facing (hv : Generated V) (hc : Fast c) (hi : Fast i) :
    Generated (fun z => ⟨(V z).1,Unified.facing (c z) (i z) (V z).2⟩) := by sorry

theorem facing_bill (h : Billed lib C g l) (c i : Bool) :
    Billed (Extended lib) (facing c i C) g (if i then l.reverse else l) := by sorry

theorem facing_calls {z : ℕ} (h : Billed lib C g (callsAt A r a z)) (c i : Bool) :
    Billed (Extended lib) (facing c i C) g (callsAt A r a z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The dense half uses the actual generated family, with its own
width, operating threshold and shared menu. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (machineSize closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSize floorLevel HaarFinalParam.bits

def Range (A : ℝ) (r : ℕ) (a : ℝ) (L M D : ℕ) :=
  floorLevel A r a ≤ L ∧ 1 ≤ D ∧ (D:ℝ) ≤ Real.exp (a*L) ∧ (M:ℝ) ≤ Real.exp (a*L)

def Issued (A : ℝ) (r : ℕ) (a : ℝ) (W : ℕ → ℕ) (lib : ℕ → ℕ → ℕ → Library)
    (ok : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ V : ∀ z, Circuit (W z), ∃ G R : Polynomial ℕ,
    Fast W ∧ Uniform parameters _ V ∧
    ∀ M D L, Range A r a L M D →
      (∀ u : ℕ, M ≤ D*u → Priced (lib M D L) (u^3*R.eval L)) ∧
      Fragment (lib M D L) V A r a L M D G (ok L D)

def band (L D : ℕ) := 2^bits L countPower D

theorem dense_issued (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    Issued A r a (machineSize A r a T) (menu A r a) (fun L D K => band L D ≤ K) := by sorry

theorem level_one (h : Range A r a L M D) : 1 ≤ L := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Banks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary slot generator serves all M, D, L, K and j. The
library for a given (M,D,L) is independent of the cutoff. The common
per-call charge is polynomial in the level and the factor u in M ≤ D u. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (machineSize closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSize floorLevel HaarFinalParam.bits
variable {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ} {u d : ℕ}

structure Published (A : ℝ) (r : ℕ) (a : ℝ) (V : ℕ → Σ n, Circuit n)
    (G R : Polynomial ℕ) (pool : ℕ → ℕ → ℕ → Library) : Prop where
  generated : Generated V
  certify : ∀ M D L, Range A r a L M D → Certified (pool M D L) V A r a L M D G R

theorem publish {X : Polynomial ℕ}
    (cs : ∀ M D L, closesUnderWires (lib₁ M D L))
    (cf : ∀ M D L, closesUnderWires (lib₂ M D L))
    (ps : ∀ M D L, Priced (lib₁ M D L) (X.eval L))
    (hs : Issued A r a W lib₁ (fun L D K => K < band L D))
    (hf : Issued A r a U lib₂ (fun L D K => band L D ≤ K)) :
    ∃ V G R, Published A r a V G R (fun M D L => combined (lib₁ M D L) (lib₂ M D L)) := by sorry

theorem Published.for_requests (h : Published A r a V G R lib₁)
    {X Y D₀ J : ℕ → ℕ} (hx : Fast X) (hy : Fast Y) (hd : Fast D₀) (hj : Fast J) :
    Generated (fun z => V (request (X z) (Y z) (D₀ z) (J z))) := by sorry

theorem Published.banks (h : Published A r a V G R lib₁) (hr : Range A r a L M D)
    (hM : 0 < M) (hu : 1 ≤ u) (hm : M ≤ D*u) :
    let δ := precisionAt A r L
    let b := bitsAt A r L
    let lib := lib₁ M D L
    δ ≤ Real.exp (-QueryPulseThreshold.callExponent (A+4+6) 1 r * L) ∧
    (∀ d, 0 < d → d ≤ D → QuerySegmentsBank.Bank lib b M d D (G.eval L) (u^3*R.eval L) δ) ∧
    ∀ K j, 0 < K → K ≤ M → j ≤ D →
      let z := request L K D j
      let S := V z
      recorded lib S.2 b K j D (G.eval L) δ (callsAt A r a z) ∧
      S.1 + S.2.length + (dagger S.2).length ≤ K * (u^3*(G+2*(G+G*R)).eval L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Narrow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover a single degree for the two prices when M/D has the local polynomial
bound used in the narrow session. The unrestricted price remains available in
`Published.banks`. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (machineSize closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSize floorLevel HaarFinalParam.bits
variable {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ} {u d : ℕ}

def Narrow (A : ℝ) (r : ℕ) (a : ℝ) (V : ℕ → Σ n, Circuit n)
    (G R : Polynomial ℕ) (pool : ℕ → ℕ → ℕ → Library) (u : ℕ) : Prop :=
  ∃ l t : ℕ, 2 ≤ t ∧ ∀ L ≥ l,
    QueryPulseThreshold.threshold (A+4+6) 1 r ≤ L ∧
    G.eval L ≤ L^t ∧ (L^u)^3 * R.eval L ≤ L^t ∧
    precisionAt A r L ≤ Real.exp (-QueryPulseThreshold.callExponent (A+4+6) 1 r * L) ∧
    ∀ M D : ℕ, 0 < M → 1 ≤ D → (D:ℝ) ≤ Real.exp L → (M:ℝ) ≤ Real.exp L → M ≤ D*L^u →
      (∀ d, 0 < d → d ≤ D → QuerySegmentsBank.Bank (pool M D L)
        (bitsAt A r L) M d D (G.eval L) ((L^u)^3*R.eval L) (precisionAt A r L)) ∧
      ∀ K j, 0 < K → K ≤ M → j ≤ D →
        let z := request L K D j
        Receipt (pool M D L) (V z) A r a L K j D G

theorem Published.narrow (h : Published A r a V G R lib₁)
    (ha : 1 ≤ a) (u : ℕ) : Narrow A r a V G R lib₁ u := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Ratio
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary computable capacity ratio. Its use is restricted to the
expanded gate count. The degree of the other gates is independent of it. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (machineSize closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSize floorLevel HaarFinalParam.bits
variable {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ} {u d : ℕ}

def ratio (M D : ℕ) := M/D+1

theorem ratio_pos (M D : ℕ) : 1 ≤ ratio M D := by sorry

theorem ratio_room (M : ℕ) (hd : 0 < D) : M ≤ D*ratio M D := by sorry

theorem ratio_bound (M D : ℕ) :
    (ratio M D : ℝ) ≤ 2 * max 1 ((M:ℝ)/D) := by sorry

theorem ratio_fast {X Y : ℕ → ℕ} (hx : Fast X) (hy : Fast Y) :
    Fast (fun z => ratio (X z) (Y z)) := by sorry

def Wide (V : ℕ → Σ n, Circuit n) (pool : ℕ → ℕ → ℕ → Library)
    (A : ℝ) (r : ℕ) (a : ℝ) (G R : Polynomial ℕ) (L t : ℕ) : Prop :=
  QueryPulseThreshold.threshold (A+4+6) 1 r ≤ L ∧
  2 ≤ t ∧ G.eval L ≤ L^t ∧ R.eval L ≤ L^t ∧
  ∀ M D : ℕ, 1 ≤ D → (D:ℝ) ≤ Real.exp L → (M:ℝ) ≤ Real.exp L →
    Certified (pool M D L) V A r a L M D G R

theorem Published.wide (h : Published A r a V G R lib₁) (ha : 1 ≤ a) :
    ∃ l t : ℕ, ∀ L ≥ l, Wide V lib₁ A r a G R L t := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Supply concrete tickets for a whole request script, with repeated
requests preserved in the same order, as well as its call transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (nativeWidth closesUnderWires reindexLabels relabel_trace route_reverse)
open PulseRoutePlace (relabel relabel_length)
open RowRecursionPrice (Slots Ticket)
open QueryPhysical (wiresCount pulse state digital rounding roundoff Suitable)
open PulseCompact (defect)
variable {m : ℕ} {qs : List ℕ} {C : Circuit n}
variable {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ} {u d : ℕ}

def namesOn (V : ℕ → Σ n, Circuit n) (b L D : ℕ) (key : ℕ × ℕ) :=
  withNames b key.1 key.2 (V (request L key.1 D key.2))

def callsOn (A : ℝ) (r : ℕ) (a : ℝ) (L D : ℕ) (key : ℕ × ℕ) :=
  callsAt A r a (request L key.1 D key.2)

def Matches (V : ℕ → Σ n, Circuit n) (A : ℝ) (r : ℕ) (a : ℝ) (L : ℕ)
    (q : Slots) (l : List (Ticket lib b D H ε)) :=
  l.map Ticket.key = q ∧
  l.map display = q.map (namesOn V b L D) ∧
  l.map Ticket.calls = q.map (callsOn A r a L D) ∧
  ∀ t ∈ l, Billed lib (dagger t.code) t.ordinary t.calls

theorem Certified.tickets (h : Certified lib V A r a L M D G R)
    (hd : 0 < D) {q : Slots} (hq : Suitable M D q) :
    ∃ l : List (Ticket lib (bitsAt A r L) D (G.eval L) (precisionAt A r L)),
      Matches V A r a L q l := by sorry

theorem Matches.lengths {q : Slots} {l : List (Ticket lib b D H ε)}
    (h : Matches V A r a L q l) :
    l.map (fun t => t.code.length) =
      q.map (fun key => (V (request L key.1 D key.2)).2.length) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The slot family supplies both orientations and both price components
at every size, including M/D beyond polynomial size. A common phase
script works before the choice of ranks, controls and reference system. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsSession
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse
open InteractionLayerPrice (Paid peak Active)
open QuerySegmentsBudget (programCap)
open PulseSlot.Variable.Physical.Digit.Unified

def ReadyBank (A : ℝ) (r : ℕ) (a : ℝ) (V : ℕ → Σ n, Circuit n)
    (G R : Polynomial ℕ) (pool : ℕ → ℕ → ℕ → Library) : Prop :=
  Generated V ∧ ∃ l₀ t₀ : ℕ, 4 < t₀ ∧ ∀ L ≥ l₀,
    Wide V pool A r a G R L t₀ ∧
    ∃ l : List Query, l.length ≤ L^3 ∧ Inside (-1) l ∧
      ∀ {J X : Type} [Fintype J] [Nonempty J] {k d w n M D : ℕ} [Nonempty (Fin d)]
        (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n), RealEncoding P →
      0 < k → k ≤ M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
      ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
      0 < d → d ≤ D →
      ∃ ys : Query → Layers J k d w L r (A+4),
      (∀ q ∈ l, WellFormed P X D L r (A+4) (ys q)) ∧
      ∀ t z : ℕ, t₀ ≤ t → z < t →
        (∀ q ∈ l, ∀ y ∈ ys q, Active P X (bitsAt A r L) M D (M*L^z) y) →
        ∀ x : X → Coeff J k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        Paid (pool M D L) (fun i => pack P (data (fun _ => 0) (x i))) (fun i => pack P (data h (x i)))
          (programCap M L r t A) (programCap M L r t A) (peak M D (G.eval L)) (Real.exp (-A*L))

theorem ready_bank {A a : ℝ} {r : ℕ} {V : ℕ → Σ n, Circuit n}
    {G R : Polynomial ℕ} {pool : ℕ → ℕ → ℕ → Library}
    (hA : 0 ≤ A) (ha : 1 ≤ a) (hs : Published A r a V G R pool) :
    ReadyBank A r a V G R pool := by sorry

end FourierSchur.QuerySegmentsSession

end
end

-- Pulse Slot Wire Sparse Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same physical wiring preserves coherent branch errors, including spectator superpositions and the inverse circuit. -/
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

open Interlock.Packet (ClockInput Times)
open Interlock (Writes patch takeWord)
open Basis.SparseBoundary (residue free free_writes clock_room free_zero slot_side zero_slot)
variable {θ : Times A C a₁ dual (Fan.Request.input z)}
variable {Q : Tape.Loader A C a₁ dual}

theorem sparseKept_injective (θ : Times A C a₁ dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z) :
    Function.Injective (fun u : Bits (M z) => sparseKept (M:=M) θ u t h o) := by sorry

theorem sparseClocked_mass (T : ℕ → ℕ) (hQ : ActiveKeys.Supplied Q z θ)
    (u : Fin d → Bits (M z)) (hu : Function.Injective u)
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (V : Circuit (sparseWidth A a₁ T z)) (x y : Fin d → Space (sparseData z)) :
    let W := sparseClocked A C a₁ dual M T Q z h.val o.val V
    let X := ∑ j, sparseInlet A C a₁ dual M T z (u j) t (x j)
    let Y := ∑ j, sparseInlet A C a₁ dual M T z (u j) t (y j)
    let L := sparseState A a₁ T z (sparseBank θ t h o)
    let δ := ∑ j, ‖run V (L (x j)) - L (y j)‖^2
    ‖run W X - Y‖^2 = δ ∧ ‖run (dagger W) Y - X‖^2 = δ := by sorry

theorem sparseClocked_bound {I : Type*} (T : ℕ → ℕ) (hQ : ActiveKeys.Supplied Q z θ)
    (u : I → Fin d → Bits (M z)) (hu : ∀ i, Function.Injective (u i))
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (V : Circuit (sparseWidth A a₁ T z)) (x y : I → Fin d → Space (sparseData z))
    {ε : ℝ}
    (hv : let L := sparseState A a₁ T z (sparseBank θ t h o)
          PulseGrid.CircuitBound V (fun i j => L (x i j)) (fun i j => L (y i j)) ε) :
    let W := sparseClocked A C a₁ dual M T Q z h.val o.val V
    let X := fun i => ∑ j, sparseInlet A C a₁ dual M T z (u i j) t (x i j)
    let Y := fun i => ∑ j, sparseInlet A C a₁ dual M T z (u i j) t (y i j)
    let E := fun i => ‖run W (X i) - Y i‖^2
    let E' := fun i => ‖run (dagger W) (Y i) - X i‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ ε) ∧
    (Summable E' ∧ Real.sqrt (∑' i, E' i) ≤ ε) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Sparse Params
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse digital counters and the sampled-design accuracy on every request. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.level Fan.Request.exponent Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds sparseCount

theorem sparse_params (hs : Fan.Request.limit z < 2^Fan.Request.exponent z) :
    ClockLift.Request.capacity z = HaarTail.capacity 1 (Fan.Request.level z) countPower ∧
    Fan.Request.limit z ≤ Fan.Request.slots z := by sorry

theorem amplitude (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a dual z)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    |Select.chosenTime A C a dual (Fan.Request.input z) t h o| ≤
      ((2^Fan.Request.exponent z*1:ℕ):ℝ) / Fan.Request.dim z := by sorry

theorem calibrated_at (hL : 240 ≤ Fan.Request.level z) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c)) :
    calibrated (depth A a z) (T (depth A a z)) (Z (depth A a z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Pulse Slot Port Sparse Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual sparse, sentinel-wrapped segment, for the bank extracted from a binary clock. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

def branches (A a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z)
    (w : Bits (sparseBlock A a z))
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (x : States k l (2^Fan.Request.exponent z) 1) (j : Fin (seedDesign a z hL).n) :=
  sparseState A a T z w (Masked.loaded (Fan.Request.limit z) (Fan.Request.exponent z) 0
    (registerPair f g (PulseGrid.rotated dual (seedDesign a z hL) x j)))

theorem phase
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a dual z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (x : I → States k l (2^Fan.Request.exponent z) 1)
    (hx : ∀ i, SetZero (x i)) (hv : HasSum (fun i => ‖x i‖^2) 1) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let W := equipped A a T Z z
    let E := branches A a dual T z H.1 (sparseBank θ t h o) f g
    let Y := QueryPrecision.evolution (blockHamiltonian k l (2^Fan.Request.exponent z*1) dual)
      (2^Fan.Request.exponent z*1:ℕ) y
    let ε := Real.exp (-(ClockLift.Request.target A a)*Fan.Request.level z)
    CircuitBound W (fun i => E (x i)) (fun i => E (Y (x i))) ε ∧
      CircuitBound (dagger W) (fun i => E (Y (x i))) (fun i => E (x i)) ε := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Pulse Slot Port Sparse Evolve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Time-bank selection and uncomputation, including both directions on coherent seeds. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent

theorem pulses
    (hQ : ActiveKeys.Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a dual z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : States k l (2^Fan.Request.exponent z) 1)
    (hx : SetZero x) (hn : ‖x‖ = 1) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let U := sparseClocked A C a dual (seedMemory a) T Q z h.val o.val (equipped A a T Z z)
    let V := Interlock.close (seedCap A C a dual ha₀ T z) U
    let E := Query.Wire.seedStart A C a dual T z t f g
    let Y := QueryPrecision.evolution (blockHamiltonian k l (2^Fan.Request.exponent z*1) dual)
      (2^Fan.Request.exponent z*1:ℕ) y
    let ε := Real.exp (-(ClockLift.Request.target A a)*Fan.Request.level z)
    ‖run V (E x) - E (Y x)‖ ≤ ε ∧ ‖run (dagger V) (E (Y x)) - E x‖ ≤ ε := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Pulse Slot Port Sparse Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For swaps the digit has just one subinterval, with no parity conjugation. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

theorem straight (A C a : ℝ) (F : Tape.Loader A C a false)
    (z j h : ℕ) (V : Circuit (sparseExtent A C a false M T z))
    (Z : ∀ c, Circuit (2*c+T c)) :
    SparseFees.digit A C a false M T F z j V Z h =
    Interlock.close V (sparseClocked A C a false M T F z h 0 (equipped A a T Z z)) := by sorry

theorem loosen (A a : ℝ) (n : ℕ) :
    Real.exp (-(ClockLift.Request.target A a)*n) ≤
      Real.exp (-(Tape.outer A a+1+1)*n) := by sorry

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

theorem swap
    {F : Tape.Loader A C a false} {θ' : Times A C a false (Fan.Request.input z)}
    (hQ : ActiveKeys.Supplied F z θ')
    (hr : Commands.Records A C a false (Fan.Request.input z) θ')
    (hs : Select.Controls A C a false (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : States k l (2^Fan.Request.exponent z) 1) (hx : SetZero x) (hn : ‖x‖ = 1)
    (hj : j ≤ 2^Fan.Request.exponent z * 1) :
    let y := ActiveKeys.selected A C (Fan.Request.input z) t h
    let B := Query.Wire.seedStart A C a false T z t f g
    let V := seedCap A C a false ha₀ T z
    let U := SparseFees.digit A C a false (seedMemory a) T F z j V Z h.val
    ‖run U (B x) - B (QueryPrecision.evolution (restricted k l hj false)
      (2^Fan.Request.exponent z*1:ℕ) y x)‖ ≤ Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Pulse Slot Port Sparse Parity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conjugating the contraction segments by the physical parity gates. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

theorem branch
    {F : Tape.Loader A C a true} {θ' : Times A C a true (Fan.Request.input z)}
    (hQ : ActiveKeys.Supplied F z θ')
    (hr : Commands.Records A C a true (Fan.Request.input z) θ')
    (hs : Select.Controls A C a true (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : States k l (2^Fan.Request.exponent z) 1) (hx : SetZero x) (hn : ‖x‖ = 1)
    (hj : j ≤ 2^Fan.Request.exponent z * 1)
    (o : sparseOuter A a true z) :
    let r := ActiveKeys.selected A C (Fan.Request.input z) t h
    let y := PulseAddress.Outer.time (Fan.Request.level z) (Tape.outer A a+1) (a+1) r o.val
    let b := PulseAddress.Outer.label (PulseAddress.Outer.switch (Fan.Request.level z) o.val)
    let B := Query.Wire.seedStart A C a true T z t f g
    let V := seedCap A C a true ha₀ T z
    let U := SparseFees.switched A C a true (seedMemory a) T F z j V Z h.val o.val
    ‖run U (B x) - B ((pulseFlow k l hj).P b y x)‖ ≤
      Real.exp (-(Tape.outer A a+1+1)*Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Pulse Slot Port Sparse Contraction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Contraction on the sparse register in the order printed by the outer clock. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

theorem contraction
    {F : Tape.Loader A C a true} {θ' : Times A C a true (Fan.Request.input z)}
    (hQ : ActiveKeys.Supplied F z θ')
    (hr : Commands.Records A C a true (Fan.Request.input z) θ')
    (hs : Select.Controls A C a true (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : States k l (2^Fan.Request.exponent z) 1) (hx : SetZero x) (hn : ‖x‖ = 1)
    (hj : j ≤ 2^Fan.Request.exponent z * 1) :
    let y := ActiveKeys.selected A C (Fan.Request.input z) t h
    let B := Query.Wire.seedStart A C a true T z t f g
    let V := seedCap A C a true ha₀ T z
    let U := SparseFees.digit A C a true (seedMemory a) T F z j V Z h.val
    let p := sequence (Fan.Request.level z) (Tape.outer A a+1) (a+1) y
    ‖run U (B x) - B (Duhamel.evolve (pulseFlow k l hj) p 1 x)‖ ≤
      p.length * Real.exp (-(Tape.outer A a+1+1)*Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Original Alphabet Sparse Fees Protected
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The protected execution contains exactly the original sparse boxes, with two copies of the annotation circuit charged as ordinary gates. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

theorem Summary.protect (h : Summary F U b n k L X E S B D)
    (v : Stamp M m) (hm : m ≤ M) :
    Summary F (v.protect U) b n k L (X+X) (E+12*X) S B D := by sorry

theorem machine_summary (ha₀ : 0 ≤ a₀) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z)
    (hq : Tape.Runs A C a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) (J : ℕ → ℕ) :
    let R := address A a₀ P
    let Y := Commands.polynomial A C a₀ dual
    let G := samplerRule a₀
    let H := tariff A C a₀ dual
    let W := widthRule volumeRule R + (G + (clockRule A C a₀ dual + Y))
    let E := H*(cycles A a₀ * plain volumeRule pulses R + 2*volumeRule + 2*Y + G + 2*ActiveKeys.parityRule)
    Summary (box A a₀ z)
      (machine A C a₀ dual ha₀ T Z Q J z)
      (capacity z) (invocations A C a₀ dual z) (Fan.Request.limit z) (Fan.Request.level z)
      (W+W) (E+12*W)
      (H*(cycles A a₀ * recur volumeRule pulses groupScale)) groupScale (priceRule groupScale R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Port Sparse Restricted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Product-formula error and hardware error on the sparse contraction register. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

theorem true_digit
    {F : Tape.Loader A C a true} {θ' : Times A C a true (Fan.Request.input z)}
    (hQ : ActiveKeys.Supplied F z θ')
    (hr : Commands.Records A C a true (Fan.Request.input z) θ')
    (hs : Select.Controls A C a true (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : States k l (2^Fan.Request.exponent z) 1) (hx : SetZero x) (hn : ‖x‖ = 1)
    (hj : j ≤ 2^Fan.Request.exponent z * 1)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let y := ActiveKeys.selected A C (Fan.Request.input z) t h
    let B := Query.Wire.seedStart A C a true T z t f g
    let V := seedCap A C a true ha₀ T z
    let U := SparseFees.digit A C a true (seedMemory a) T F z j V Z h.val
    ‖run U (B x) - B (QueryPrecision.evolution (restricted k l hj true)
      (2^Fan.Request.exponent z*1:ℕ) y x)‖ ≤ Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Original Alphabet Sparse Fees Execution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single clock tape algorithm and a single list of polynomials certify both orientations for every printable parity input. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

theorem Summary.complete (h : Summary F U b n k L X E S B D) (m : ℕ) :
    PulseSlot.Visit.budget F 0 U n (k*E.eval L) ∧
    PulseSlot.Visit.budget (dagger F) 0 (dagger U) n (k*E.eval L) ∧
      Report F U b n k L m X E S B D := by sorry

theorem certify_machine (ha₀ : 0 ≤ a₀)
    (ht : Fast T) (hg : Uniform parameters _ Z)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hr : ∀ z, ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        Tape.Runs A C a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (h : ∀ J, ∀ z, ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        (Fan.Request.input z).1 ≤ Fan.Request.limit z →
        (Fan.Request.input z).2.1 ≤ Fan.Request.limit z →
        (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
        (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
        Fan.Request.limit z < 2 ^ Fan.Request.exponent z →
      Summary (box A a₀ z) (machine A C a₀ dual ha₀ T Z Q J z)
        (capacity z) (invocations A C a₀ dual z) (Fan.Request.limit z) (Fan.Request.level z)
        X E S B D) :
    let W := machineWidth A C a₀ dual T
    ∃ (Q : Tape.Loader A C a₀ dual) (X E S B D : Polynomial ℕ),
      Uniform GridPrinter.Request.parameters _ Q ∧ Fast W ∧
      (∀ z, ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        Tape.Runs A C a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z))) ∧
      ∀ J : ℕ → ℕ, Fast J →
      let U := machine A C a₀ dual ha₀ T Z Q J
      Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z, ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        (Fan.Request.input z).1 ≤ Fan.Request.limit z →
        (Fan.Request.input z).2.1 ≤ Fan.Request.limit z →
        (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
        (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
        Fan.Request.limit z < 2 ^ Fan.Request.exponent z →
        let F := box A a₀ z
        let n := invocations A C a₀ dual z
        let g := Fan.Request.limit z * E.eval (Fan.Request.level z)
        PulseSlot.Visit.budget F 0 (U z) n g ∧
          PulseSlot.Visit.budget (dagger F) 0 (dagger (U z)) n g ∧
          Report F (U z) (capacity z) n (Fan.Request.limit z)
            (Fan.Request.level z) (Fan.Request.dim z) X E S B D := by sorry

theorem machine_certificate (A C : ℝ) (dual : Bool)
    (ha₀ : 0 ≤ a₀) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (ht : Fast T) (hg : Uniform parameters _ Z)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let W := machineWidth A C a₀ dual T
    ∃ (Q : Tape.Loader A C a₀ dual) (X E S B D : Polynomial ℕ),
      Uniform GridPrinter.Request.parameters _ Q ∧ Fast W ∧
      (∀ z, ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        Tape.Runs A C a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z))) ∧
      ∀ J : ℕ → ℕ, Fast J →
      let U := machine A C a₀ dual ha₀ T Z Q J
      Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z, ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        (Fan.Request.input z).1 ≤ Fan.Request.limit z →
        (Fan.Request.input z).2.1 ≤ Fan.Request.limit z →
        (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
        (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
        Fan.Request.limit z < 2 ^ Fan.Request.exponent z →
        let F := box A a₀ z
        let n := invocations A C a₀ dual z
        let g := Fan.Request.limit z * E.eval (Fan.Request.level z)
        PulseSlot.Visit.budget F 0 (U z) n g ∧
          PulseSlot.Visit.budget (dagger F) 0 (dagger (U z)) n g ∧
          Report F (U z) (capacity z) n (Fan.Request.limit z)
            (Fan.Request.level z) (Fan.Request.dim z) X E S B D := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Port Sparse Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse physical digit implements either choice of generator. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

theorem digit_step
    (hQ : ActiveKeys.Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : States k l (2^Fan.Request.exponent z) 1) (hx : SetZero x) (hn : ‖x‖ = 1)
    (hj : j ≤ 2^Fan.Request.exponent z * 1)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let y := ActiveKeys.selected A C (Fan.Request.input z) t h
    let B := Query.Wire.seedStart A C a dual T z t f g
    let V := seedCap A C a dual ha₀ T z
    let U := SparseFees.digit A C a dual (seedMemory a) T Q z j V Z h.val
    ‖run U (B x) - B (QueryPrecision.evolution (restricted k l hj dual)
      (2^Fan.Request.exponent z*1:ℕ) y x)‖ ≤ Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Original Alphabet Sparse Fees Fan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Public fan requests use the same sparse guarded matrix box, regardless of time and orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

def fanBox (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) := box (fanAccuracy A r) a (fan z)

def fanPrice (A : ℝ) (r : ℕ) (a : ℝ) :=
  priceRule groupScale (address (fanAccuracy A r) a 0)

theorem sparse_key (hs : sites z < 2 ^ Physical.field z.unpair.1) :
    Fan.Request.limit (fan z) < 2 ^ Fan.Request.exponent (fan z) := by sorry

theorem size_key (hs : sites z < 2 ^ Physical.field z.unpair.1) :
    sizeCall z = groupScale.eval (height z) := by sorry

theorem box_price (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    Priced (PulseSlot.Visit.parts (box A a₀ z) (capacity z) 0)
      ((priceRule groupScale (address A a₀ 0)).eval (Fan.Request.level z)) := by sorry

theorem fan_price (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a₀)
    (hL : floorLevel A r a₀ ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a₀ * height z))
    (hK : (sites z:ℝ) ≤ Real.exp (a₀ * height z))
    (hs : sites z < 2 ^ Physical.field z.unpair.1) :
    Priced (PulseSlot.Visit.parts (fanBox A r a₀ z) (sizeCall z) 0)
      ((fanPrice A r a₀).eval (height z)) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Port Sparse Encoded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Restrict each padded sparse digit to the original letter space. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

open Retained (State evolution)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open OriginalAlphabet.ActiveKeys (angleAt)

def encoded (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z))
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hj : j ≤ 2^Fan.Request.exponent z * 1) (hw : Fan.Request.dim z ≤ 2^Fan.Request.exponent z * 1)
    (x : State k l j (Fan.Request.dim z)) :=
  Query.Wire.seedStart A C a dual T z t f g (pad k l (inside hj) hw x)

theorem encoded_digit
    (hQ : ActiveKeys.Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : State k l j (Fan.Request.dim z)) (hn : ‖x‖ = 1)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ 2^Fan.Request.exponent z * 1)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let B := encoded A C a dual T z t f g (hj.trans hw) hw
    let y := angleAt A C (Fan.Request.input z) t h
    let V := seedCap A C a dual ha₀ T z
    let U := SparseFees.digit A C a dual (seedMemory a) T Q z j V Z h.val
    ‖run U (B x) - B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Original Alphabet Sparse Fees Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every marked sparse invocation, in either orientation, uses the single physical guarded box selected at the public fan key. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

theorem billed (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a₀)
    (hl : floorLevel A r a₀ ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a₀*height z))
    (R : Bool → Polynomial ℕ) {F : Circuit N}
    (hs : sides (fun _ => fanBox A r a₀ z) (fun _ => 0)
      (inUse A r a₀ z) (spent A r z R) F) :
    let l := List.replicate (uses A r a₀ z) (sizeCall z)
    let lib := PulseSlot.Visit.parts (fanBox A r a₀ z) (sizeCall z) 0
    ∃ g ≤ sites z * (Query.Wire.halfRule (R true)+Query.Wire.halfRule (R false)).eval (height z),
      Billed lib F g l ∧ Billed lib (dagger F) g l := by sorry

theorem sites_radius (hs : sites z < 2 ^ Physical.field z.unpair.1) :
    ambient z * sizeCall z ≤ max (ambient z) (sites z) * groupScale.eval (height z) := by sorry

theorem letters (hs : sites z < 2 ^ Physical.field z.unpair.1)
    {G : ℕ} (h : groupScale.eval (height z) ≤ G) (q : ℕ) :
    ∀ b ∈ List.replicate q (sizeCall z), (b:ℝ) ≤ max 1 ((sites z:ℝ)/ambient z)*G := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Port Sparse Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decode every digit of the signed clock on a fixed sparse branch. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

open Retained (State evolution)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open OriginalAlphabet.ActiveKeys (angleAt)

theorem digital_unit
    (hQ : ActiveKeys.Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : State k l j (Fan.Request.dim z))
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ 2^Fan.Request.exponent z * 1)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (hn : ‖x‖ = 1)
    (ht : |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encoded A C a dual T z t f g (hj.trans hw) hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    let V := seedCap A C a dual ha₀ T z
    let U := SparseFees.digital A C a dual (seedMemory a) T Q z j V Z
    ‖run U (B x) - B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤
      Real.exp (-A*Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Original Alphabet Sparse Fees Write
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both traversals of the physical time register are charged using its actual number of wires. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

theorem Summary.timed (h : Summary F U b n k L X E S B D)
    (V : Circuit M) (hv : V.length ≤ M) :
    Summary F (Interlock.close V U) b n k L X (E+2*X) S B D := by sorry

theorem write_summary (ha₀ : 0 ≤ a₀) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z)
    (hq : Tape.Runs A C a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) (J B₀ : ℕ → ℕ) (i : ℕ) :
    let R := address A a₀ P
    let Y := Commands.polynomial A C a₀ dual
    let G := samplerRule a₀
    let H := tariff A C a₀ dual
    let W := widthRule volumeRule R + (G + (clockRule A C a₀ dual + Y))
    let E := H*(cycles A a₀ * plain volumeRule pulses R + 2*volumeRule + 2*Y + G + 2*ActiveKeys.parityRule)
    Summary (box A a₀ z)
      (Query.Wire.sparsePhysical A C a₀ dual ha₀ T Z Q J B₀ z i)
      (capacity z) (invocations A C a₀ dual z) (Fan.Request.limit z) (Fan.Request.level z)
      (W+W) (E+12*W+2*(W+W))
      (H*(cycles A a₀ * recur volumeRule pulses groupScale)) groupScale (priceRule groupScale R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Menu
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All eligible sparse queries share one library closed under wire placement. The matrix gate price is independent of the request size. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
def active (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L z : ℕ) : Prop :=
  height z = L ∧ ambient z = D ∧ sites z ≤ M₀ ∧ floorLevel A r a ≤ L ∧ 1 ≤ D ∧
  (D:ℝ) ≤ Real.exp (a*L) ∧ (M₀:ℝ) ≤ Real.exp (a*L) ∧
  sites z < 2 ^ Physical.field z.unpair.1

theorem inputs (h : active A r a₀ M₁ D₀ L z) :
    floorLevel A r a₀ ≤ height z ∧ 1 ≤ ambient z ∧
    (ambient z:ℝ) ≤ Real.exp (a₀*height z) ∧ (sites z:ℝ) ≤ Real.exp (a₀*height z) ∧
    sites z < 2^Physical.field z.unpair.1 := by sorry

def menu (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L : ℕ) : Library :=
  fun n b U => ∃ z, active A r a M₀ D L z ∧ PulseSlot.Visit.parts (fanBox A r a z) (sizeCall z) 0 n b U

theorem menu_closed (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L : ℕ) :
    closesUnderWires (menu A r a M₀ D L) := by sorry

theorem transfer {n g : ℕ} {V : Circuit n} {l : List ℕ}
    (h : active A r a₀ M₁ D₀ L z)
    (hb : Billed (PulseSlot.Visit.parts (fanBox A r a₀ z) (sizeCall z) 0) V g l) :
    Billed (menu A r a₀ M₁ D₀ L) V g l := by sorry

theorem price_menu (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a₀)
    (M₀ D L : ℕ) :
    Priced (menu A r a₀ M₀ D L) ((fanPrice A r a₀).eval L) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Port Sparse Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both directions for arbitrary norm on the sparse word register. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] seedBranches seedCap sparseClocked sparseExtent
  sparseState seedDesign equipped Fan.Request.exponent
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

open Retained (State evolution)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open OriginalAlphabet.ActiveKeys (angleAt)

theorem digital_bound
    (hQ : ActiveKeys.Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : State k l j (Fan.Request.dim z))
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ 2^Fan.Request.exponent z * 1)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : x ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encoded A C a dual T z t f g (hj.trans hw) hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    let V := seedCap A C a dual ha₀ T z
    let U := SparseFees.digital A C a dual (seedMemory a) T Q z j V Z
    let Y := evolution k l j (Fan.Request.dim z) dual y x
    ‖run U (B x) - B Y‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) ∧
      ‖run (dagger U) (B Y) - B x‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Original Alphabet Sparse Fees Marked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common pair of polynomial bounds works for every physical clock row in each orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

theorem Summary.wires (h : Summary F U b n k L X E S B D) : M ≤ k*X.eval L := by sorry

theorem with_rows (A : ℝ) (r : ℕ) (ha₀ : 0 ≤ a₀)
    (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c))
    {X E S : Bool → Polynomial ℕ} {B D : Polynomial ℕ}
    (h : ∀ z, floorLevel A r a₀ ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a₀ * height z) → (sites z:ℝ) ≤ Real.exp (a₀ * height z) →
      sites z < 2 ^ Physical.field z.unpair.1 →
      ∀ d (Q : Loaders A r a₀), Tape.Runs (fanAccuracy A r) (precisionFactor a₀) a₀ d
          (Fan.Request.input (fan z)) (Q d (Fan.Request.input (fan z))) →
        ∀ i,
        let V := Query.Wire.sparsePhysical (fanAccuracy A r) (precisionFactor a₀) a₀ d
          ha₀ T Z (Q d) alphabet (fraction A r) (fan z) i
        Summary (box (fanAccuracy A r) a₀ (fan z)) V (ClockLift.Request.capacity (fan z))
          (invocations (fanAccuracy A r) (precisionFactor a₀) a₀ d (fan z))
          (Fan.Request.limit (fan z)) (Fan.Request.level (fan z)) (X d) (E d) (S d) B D) :
    ∃ X E : Bool → Polynomial ℕ, ∀ z, floorLevel A r a₀ ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a₀ * height z) → (sites z:ℝ) ≤ Real.exp (a₀ * height z) →
      sites z < 2 ^ Physical.field z.unpair.1 →
      ∀ d,
        machineWidth (fanAccuracy A r) (precisionFactor a₀) a₀ d T (fan z) ≤
          sites z * (X d).eval (height z) ∧
        ∀ (Q : Loaders A r a₀), Tape.Runs (fanAccuracy A r) (precisionFactor a₀) a₀ d
          (Fan.Request.input (fan z)) (Q d (Fan.Request.input (fan z))) →
        ∀ i,
        let V := Query.Wire.sparsePhysical (fanAccuracy A r) (precisionFactor a₀) a₀ d
          ha₀ T Z (Q d) alphabet (fraction A r) (fan z) i
        let F := fanBox A r a₀ z
        let n := Digit.calls A r a₀ z d
        let g := sites z * (E d).eval (height z)
        PulseSlot.Visit.budget F 0 V n g ∧
          PulseSlot.Visit.budget (dagger F) 0 (dagger V) n g := by sorry

theorem marked (hA : 0 ≤ A) (r : ℕ) (ha₀ : 0 ≤ a₀)
    (ha : (power countPower:ℝ) ≤ a₀)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ X E : Bool → Polynomial ℕ, ∀ z, floorLevel A r a₀ ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a₀ * height z) → (sites z:ℝ) ≤ Real.exp (a₀ * height z) →
      sites z < 2 ^ Physical.field z.unpair.1 →
      ∀ d,
        machineWidth (fanAccuracy A r) (precisionFactor a₀) a₀ d T (fan z) ≤
          sites z * (X d).eval (height z) ∧
        ∀ (Q : Loaders A r a₀), Tape.Runs (fanAccuracy A r) (precisionFactor a₀) a₀ d
          (Fan.Request.input (fan z)) (Q d (Fan.Request.input (fan z))) →
        ∀ i,
        let V := Query.Wire.sparsePhysical (fanAccuracy A r) (precisionFactor a₀) a₀ d
          ha₀ T Z (Q d) alphabet (fraction A r) (fan z) i
        let F := fanBox A r a₀ z
        let n := Digit.calls A r a₀ z d
        let g := sites z * (E d).eval (height z)
        PulseSlot.Visit.budget F 0 V n g ∧
          PulseSlot.Visit.budget (dagger F) 0 (dagger V) n g := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Section
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact request decoding and public compilation charges for the sparse branch. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
variable {δ : ℝ}

theorem encode (h₁ : 1 ≤ L) (hd : 1 ≤ D₀) (hk : 0 < K)
    (hk₀ : K ≤ M₁) (hj : j ≤ D₀)
    (hD : (D₀:ℝ) ≤ Real.exp (a₀*L)) (hM : (M₁:ℝ) ≤ Real.exp (a₀*L))
    (hs : K < 2^HaarFinalParam.bits L countPower D₀) (ht : floorLevel A r a₀ ≤ L) :
    active A r a₀ M₁ D₀ L (request L K D₀ j) := by sorry

theorem raw_width {z : ℕ} (h : active A r a₀ M₁ D₀ L z) :
    Query.Wire.precision A r z = callBits L (A+4+6) 1 r := by sorry

theorem decode {z N : ℕ} {V : Circuit N} (h : active A r a₀ M₁ D₀ L z)
    (e : arrived V (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    arrived V (callBits L (A+4+6) 1 r) (sites z) D₀ (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*L)) := by sorry

theorem enroll {N B : ℕ} {H : ℝ} {spec : Space N → Space N → Prop}
    (h : active A r a₀ M₁ D₀ L z)
    (hc : Compiles (PulseSlot.Visit.parts (fanBox A r a₀ z) (sizeCall z) 0) spec B H δ) :
    Compiles (menu A r a₀ M₁ D₀ L) spec B H δ := by sorry

theorem section_step {N g : ℕ} {U : Circuit N} (X F S : Polynomial ℕ)
    (h : active A r a₀ M₁ D₀ L z)
    (hx : N ≤ sites z * X.eval (height z)) (hg : g ≤ sites z * F.eval (height z))
    (hs : squares (List.replicate (uses A r a₀ z) (sizeCall z)) ≤ sites z * S.eval (height z))
    (hf : Billed (PulseSlot.Visit.parts (fanBox A r a₀ z) (sizeCall z) 0) U g
      (List.replicate (uses A r a₀ z) (sizeCall z)))
    (hi : Billed (PulseSlot.Visit.parts (fanBox A r a₀ z) (sizeCall z) 0) (dagger U) g
      (List.replicate (uses A r a₀ z) (sizeCall z)))
    (he : arrived U (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    let G := (X+F+S+groupScale).eval L
    Compiles (menu A r a₀ M₁ D₀ L) (digitalStep (callBits L (A+4+6) 1 r) (sites z) (cutoff z) D₀)
      (sites z*G) (max 1 ((sites z:ℝ)/D₀)*G) (Real.exp (-(Query.Wire.budget A r)*L)) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete sparse two-way driver fits a constant multiple of both physical row allocations. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
open Query.Wire (sparseFanWidth sparseSize sparseWork sparseDevices sparseCircuit sparsePrinted
  sparse_split sparseFan_labels fanBits_strict fanData)
attribute [local irreducible] sparseWork Physical.dataWidth Query.Wire.precision
  Query.Wire.high Query.Wire.low sparseSize

theorem sparseSize_eq (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    sparseSize A r u T z =
      1+4*(fanData z+(2*Query.Wire.precision A r z+4)) +
        sparseFanWidth A r u T true z + sparseFanWidth A r u T false z := by sorry

theorem sparseSize_le (hA : 0 ≤ A) (hu : 0 ≤ a₀) (r : ℕ) (T : ℕ → ℕ) (z : ℕ) :
    sparseSize A r a₀ T z ≤ 7*sparseFanWidth A r a₀ T true z + 2*sparseFanWidth A r a₀ T false z := by sorry

theorem at_keys (hA : 0 ≤ A) (r : ℕ) (ha₀ : 0 ≤ a₀)
    (ha : (power countPower:ℝ) ≤ a₀)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ (X : Polynomial ℕ) (E : Bool → Polynomial ℕ), ∀ z, floorLevel A r a₀ ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a₀ * height z) → (sites z:ℝ) ≤ Real.exp (a₀ * height z) →
      sites z < 2 ^ Physical.field z.unpair.1 →
      sparseSize A r a₀ T z ≤ sites z * X.eval (height z) ∧
      ∀ (Q : Loaders A r a₀) d, Tape.Runs (fanAccuracy A r) (precisionFactor a₀) a₀ d
        (Fan.Request.input (fan z)) (Q d (Fan.Request.input (fan z))) → ∀ i,
        PulseSlot.Visit.budget (fanBox A r a₀ z) 0 (sparseDevices A r a₀ ha₀ T Z Q d (fan z) i)
          (Digit.calls A r a₀ z d) (sites z * (E d).eval (height z)) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Sides
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact sparse gate list splits into the routed positive and negative traversals. No accuracy assumption is used for this accounting. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
open Query.Wire (sparseFanWidth sparseSize sparseWork sparseDevices sparseCircuit sparsePrinted
  sparse_split sparseFan_labels fanBits_strict fanData)
attribute [local irreducible] sparseWork Physical.dataWidth Query.Wire.precision
  Query.Wire.high Query.Wire.low sparseSize

open Query.Wire (sparseRowsType sparseRow sides_route split_combine precision_lt sites_pos
  nativeOrder nativeWorks generated_order parts_close)
open Digit (recorded)
variable {Q₀ : Loaders A r a₀} {E₀ : Bool → Polynomial ℕ}

theorem budget_relocate {q g : ℕ}
    (h : PulseSlot.Visit.budget F 0 U q g) (e : M = w) :
    PulseSlot.Visit.budget F 0 (ActiveKeys.relocate e U) q g := by sorry

theorem visits_split (hA : 0 ≤ A) (z : ℕ)
    (V : sparseRowsType A r a₀ T)
    (h : ∀ d j, PulseSlot.Visit.budget (fanBox A r a₀ z) 0 (V d (fan z) j)
      (Digit.calls A r a₀ z d) (sites z * (E₀ d).eval (height z))) :
    sides (fun _ => fanBox A r a₀ z) (fun _ => 0)
      (inUse A r a₀ z) (spent A r z E₀) (sparseCircuit hA r a₀ T V z) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Paid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical accounting for the entire two-way sparse driver at every admissible fan request, including the inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
open Query.Wire (sparseFanWidth sparseSize sparseWork sparseDevices sparseCircuit sparsePrinted
  sparse_split sparseFan_labels fanBits_strict fanData)
attribute [local irreducible] sparseWork Physical.dataWidth Query.Wire.precision
  Query.Wire.high Query.Wire.low

open Query.Wire (sparseRowsType sparseRow sides_route split_combine precision_lt sites_pos
  nativeOrder nativeWorks generated_order parts_close)
open Digit (recorded)
variable {Q₀ : Loaders A r a₀} {E₀ : Bool → Polynomial ℕ}

theorem paid (hA : 0 ≤ A) (r : ℕ) (ha₀ : 0 ≤ a₀)
    (ha : (power countPower:ℝ) ≤ a₀)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ X E S : Polynomial ℕ, ∀ z, floorLevel A r a₀ ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a₀ * height z) → (sites z:ℝ) ≤ Real.exp (a₀ * height z) →
      sites z < 2 ^ Physical.field z.unpair.1 →
      ∀ Q : Loaders A r a₀, (∀ d, Tape.Runs (fanAccuracy A r) (precisionFactor a₀) a₀ d
        (Fan.Request.input (fan z)) (Q d (Fan.Request.input (fan z)))) →
      let V := sparseCircuit hA r a₀ T (sparseDevices A r a₀ ha₀ T Z Q)
      let L := height z
      let K := sites z
      let b := sizeCall z
      let lib := PulseSlot.Visit.parts (fanBox A r a₀ z) b 0
      let l := List.replicate (uses A r a₀ z) b
      sparseSize A r a₀ T z ≤ K*X.eval L ∧
      ambient z * b ≤ max (ambient z) K * groupScale.eval L ∧
      squares l ≤ K*S.eval L ∧
      (∃ g ≤ K * E.eval L, Billed lib (V z) g l ∧ Billed lib (dagger (V z)) g l) ∧
      Priced lib ((fanPrice A r a₀).eval L) ∧
      sparseSize A r a₀ T z + (V z).length + (dagger (V z)).length ≤
        K * (X+2*(E+S*fanPrice A r a₀)).eval L := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordering the physical registers retains the entire transcript and a common, polynomial price for all public sparse keys. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
open Query.Wire (sparseFanWidth sparseSize sparseWork sparseDevices sparseCircuit sparsePrinted
  sparse_split sparseFan_labels fanBits_strict fanData)
attribute [local irreducible] sparseWork Physical.dataWidth Query.Wire.precision
  Query.Wire.high Query.Wire.low sparseSize

open Query.Wire (sparseRowsType sparseRow sides_route split_combine precision_lt sites_pos
  nativeOrder nativeWorks generated_order parts_close)
open Digit (recorded)
variable {Q₀ : Loaders A r a₀} {E₀ : Bool → Polynomial ℕ}

theorem record_step {n g : ℕ} {V : Circuit n} (X F S : Polynomial ℕ)
    (h : active A r a₀ M₁ D₀ L z)
    (hx : n ≤ sites z*X.eval (height z))
    (hg : g ≤ sites z*F.eval (height z))
    (hs : squares (List.replicate (uses A r a₀ z) (sizeCall z)) ≤ sites z*S.eval (height z))
    (hf : Billed (PulseSlot.Visit.parts (fanBox A r a₀ z) (sizeCall z) 0) V g
      (List.replicate (uses A r a₀ z) (sizeCall z)))
    (hi : Billed (PulseSlot.Visit.parts (fanBox A r a₀ z) (sizeCall z) 0) (dagger V) g
      (List.replicate (uses A r a₀ z) (sizeCall z)))
    (he : nativeWorks V (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    Digit.recorded (menu A r a₀ M₁ D₀ L) V (callBits L (A+4+6) 1 r) (sites z) (cutoff z) D₀
      ((X+F+S+groupScale).eval L)
      (Real.exp (-(Query.Wire.budget A r)*L)) (List.replicate (uses A r a₀ z) (sizeCall z)) := by sorry

theorem price_menu_scaled (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a₀)
    (M₀ D L u : ℕ) (hu : M₀ ≤ D*u) :
    Priced (menu A r a₀ M₀ D L) (u^3 * (fanPrice A r a₀).eval L) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Valid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specializing the word defects and invocation budget to the public sparse request, with no fresh circuit choices. -/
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

open Interlock.Packet (ClockInput)
open Vacua.Print (clockTape clockTape_length clockTape_uniform clockTape_action clock_left clock_right)
open OriginalAlphabet.SparseFees (labels)
open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate)
open Vacua (precisionFactor)
open PulseCompact (defect)
variable {J B : ℕ → ℕ} {Q : Tape.Loader A C a₁ dual}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level
  Fan.Request.limit Fan.Request.exponent Fan.Request.slots Fan.Request.depth
  Commands.size Masked.total

variable {u δ : ℝ} {N cost : ℕ} {D : Circuit N}

theorem sparseLow_eq (hs : Fan.Request.limit z < 2^Fan.Request.exponent z) :
    Rack.localBits z = 0 := by sorry

theorem sparseHigh_eq (hs : Fan.Request.limit z < 2^Fan.Request.exponent z) :
    Rack.groupBits z = Fan.Request.exponent z := by sorry

theorem sparseDim_room (hs : Fan.Request.limit z < 2^Fan.Request.exponent z) :
    Fan.Request.dim z ≤ sparseDim z := by sorry

theorem sparseFits_of_limit (hs : Fan.Request.limit z < 2^Fan.Request.exponent z) (j : ℕ) :
    sparseFits z j := by sorry

theorem sparseFan_sparse (hs : sites z < 2^Physical.field z.unpair.1) :
    Fan.Request.limit (fan z) < 2^Fan.Request.exponent (fan z) := by sorry

theorem sparseFan_dims (hs : sites z < 2^Physical.field z.unpair.1) :
    Fan.Request.exponent (fan z) = high z ∧ 0 = low z := by sorry

theorem sparseFan_fit (hs : sites z < 2^Physical.field z.unpair.1) :
    Restrict.Fits (high z) (low z) (sites z) (cutoff z) (ambient z) := by sorry

theorem sparsePacket_room (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    dataWidth (Fan.Request.limit z) (Fan.Request.exponent z) 0 ≤
      SparseFees.machineWidth A C a dual T z := by sorry

attribute [local irreducible] sparseWork dataWidth high low precision sites fanAccuracy

theorem sparseRow_valid (V : sparseRowsType A r u T) (z : ℕ) (dual : Bool)
    (hs : sites z < 2^Physical.field z.unpair.1)
    (ej : j = cutoff z) (eb : b = supplyBits A r z)
    (hj : j ≤ Fan.Request.dim (fan z))
    (hc : Restrict.Fits (high z) (low z) (sites z) (cutoff z) (ambient z))
    (hp : ∀ i : Fin (b+2), Visit.budget D d (V dual (fan z) i.val) q cost)
    (hv : ∀ (i : Fin (b+2)) (v : sparseRaw (fan z) j),
      let hd := sparseFan_sparse hs
      let E := packet (hj.trans (sparseDim_room hd)) (sparseDim_room hd) (sparseFits_of_limit hd j)
      let h := sparsePacket_room (fanAccuracy A r) (precisionFactor u) u dual T (fan z)
      ‖defect (V dual (fan z) i.val) h (E v)
        (E (Restrict.act dual (Retained.weight b i) v))‖ ≤ ‖v‖*δ) :
    valid (u:=sparseWork A r u T dual z) (b:=supplyBits A r z) D d q cost
      (cutoff_fits z) (ambient_fits z) hc dual δ (fun i => sparseRow A r u T V dual z i.val) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
