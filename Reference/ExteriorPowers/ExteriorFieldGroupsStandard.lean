import Reference.ExteriorPowers.ExteriorFlowFlags
import Reference.ExteriorPowers.ExteriorFlow
import Reference.PulseCircuits.VisitPayment
import Reference.Encodings.RectCreateRoute
import Reference.AlphabetCircuits.DensePair
import Reference.RowOperations.RowRecursionPathRead
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.Interactions.LedgerChosen
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.ExteriorPowers.ExteriorFlowAdjoint
import Reference.PulseGeneration.RouteStandalone
import Reference.AlphabetCircuits.ClockStamped

-- Exterior Field Groups Standard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The collective local operators in the computational basis, before
the exterior complement on the dual branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open HaarPulse (Pulse)
open ExteriorFlow (phase Choice install mix)

def standardHamilton (k l r : ℕ) (d w q : Bool) (γ : Fin g) : Op (W k l g r) :=
  continuousEnd (W k l g r) (groupTerm (standardData k l g r d w) q γ)

theorem standard_dual (k l g r : ℕ) :
    standardData k l g r true true = dual (standardData k l g r false true) := by sorry

theorem standard_form (k l r : ℕ) (d w q : Bool) (γ : Fin g) :
    standardHamilton k l r d w q γ = continuousEnd (W k l g r)
      (if w && d then
        -(r:ℂ)⁻¹ • contractSum (localData (standardData k l g r false w) γ)
          (localField k l r q γ)
      else (r:ℂ)⁻¹ • swapSum (localData (standardData k l g r false w) γ)
          (localField k l r q γ)) := by sorry

theorem standard_intertwine (p : Pulse g r) (γ : Fin g) (x : W k l g r) :
    standardHamilton k l r p.dual p.which p.array γ (route k l p x) =
      route k l p (groupHamilton k l p.dual p.which p.array p.change γ x) := by sorry

theorem standard_phase (p : Pulse g r) (γ : Fin g) (t : ℝ) (x : W k l g r) :
    phase (standardHamilton k l r p.dual p.which p.array γ) (-t) (route k l p x) =
      route k l p (phase (groupHamilton k l p.dual p.which p.array p.change γ) (-t) x) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Rotated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All four phases and both exterior banks act through this
intertwiner. No eigenvector or extension assumptions are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open ExteriorPulse (Bank)
open PaddedPhysical (Sites DataWord joined wordsIn site_coord join_updateL join_updateR
  sitesL sitesR sites_disjoint allSites full)
open Fock (Vec act basis act_sum act_neg)
open FockWords (wordUnits)
open Tableaux WordCasimir Collective

open Fock (act_smul act_zero act_mul)
open ExteriorPulse (turn)
open FockBasis (change)
open scoped Matrix

theorem split_row (i : Alphabet g r) : split i = FockLie.row (flag i.1) i.2 := by sorry

theorem merge_field (a : Bool) (i j : Alphabet g r) (v : W k l g r) :
    merge k l g r (fieldWord k l g r a i j v) =
      act (ExteriorPulse.full (Sites k l) g r a (split i) (split j)) (merge k l g r v) := by sorry

theorem rotated_entry (a : Choice) (i j : Alphabet g r) :
    let U := letterM g r a
    change (M k l g r a) (fieldWord k l g r a.2.1) i j =
      ∑ x, ∑ y, (star (U (split x) (split i)) * U (split y) (split j)) •
        fieldWord k l g r a.2.1 x y := by sorry

theorem merge_rotated (a : Choice) (i j : FockBasis.Alphabet g r) (v : W k l g r) :
    merge k l g r (change (M k l g r a) (fieldWord k l g r a.2.1)
      (split.symm i) (split.symm j) v) =
      act (change (ExteriorPulse.M (Sites k l) g r a.2.1 (turn a.2.2))
        (ExteriorPulse.full (Sites k l) g r a.2.1) i j) (merge k l g r v) := by sorry

theorem merge_H (d : Bool) (a : Choice) (v : W k l g r) :
    merge k l g r (H k l g r d a v) =
      act (ExteriorPulse.H (if a.1 then ExteriorPulse.representation g r (sitesR k l) d
        else ExteriorPulse.representation g r (sitesL k l) false) a.2.1 (turn a.2.2))
        (merge k l g r v) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Field Groups Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single forward word basis change, all raw group evolutions, and
its inverse. This realizes each physical prefix step at the retained t. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open HaarPulse (Pulse)
open ExteriorFlow (phase Choice install mix)

theorem route_product (p : Pulse g r) (L : List (Fin g)) (t : ℝ) (x : W k l g r) :
    ((L.map fun γ : Fin g => phase (standardHamilton (g:=g) k l r p.dual p.which p.array γ) (-t)).prod)
      (route k l p x) =
    route k l p ((L.map fun γ : Fin g =>
      phase (groupHamilton k l p.dual p.which p.array p.change γ) (-t)).prod x) := by sorry

def rawGroups (k l r : ℕ) (d : Bool) (v : Choice)
    (L : List (Fin g)) (t : ℝ) :=
  (L.map fun γ : Fin g => phase (standardHamilton (g:=g) k l r d v.1 v.2.1 γ) (-t)).prod

theorem concrete_phase (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Choice)
    (L : List (Fin g)) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ) (x : W k l g r) :
    let p := routing r hg d v
    unroute k l p (rawGroups k l r d v L t (route k l p x)) =
      phase (install k l r hg d v).hamilton (-t) x := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Restored
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equality of the two vacuum encodings on every legal input. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open ExteriorPulse (Bank)
open PaddedPhysical (Sites DataWord joined wordsIn site_coord join_updateL join_updateR
  sitesL sitesR sites_disjoint allSites full)
open Fock (Vec act basis act_sum act_neg)
open FockWords (wordUnits)
open Tableaux WordCasimir Collective

open FockWords (embed embed_ket embed_ext)
open FockCoupling (Occupation)
open PaddedPhysical (injectData)
open scoped TensorProduct

theorem embed_coord {X I B : Type} (w : WordSpace X I)
    (x : X → I ⊕ I) (a b : B) {Y : Type} (y : Y) :
    embed a w (x,b) = (if a = b then (1:ℂ) else 0) * embed y w (x,y) := by sorry

theorem inject_eval (x : States k l g r) (a : DataWord k l g r) :
    injectData k l g r x (a,0) = x.val ((joined k l g r).symm a) := by sorry

theorem merge_initial (x : States k l g r)
    (v : WordSpace (Sites k l) (Letters g r))
    (hv : injectData k l g r x = embed (0:Occupation g r) v) :
    merge k l g r (ExteriorHaar.initial x) = ExteriorPulse.initial g r v := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Quartic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same signed quarter-pulse Lie polynomial on the full
width-constrained state, the product vacuum and the retained seed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open ExteriorPulse (Bank)
open PaddedPhysical (Sites DataWord joined wordsIn site_coord join_updateL join_updateR
  sitesL sitesR sites_disjoint allSites full)
open Fock (Vec act basis act_sum act_neg)
open FockWords (wordUnits)
open Tableaux WordCasimir Collective

open Fock (act_smul act_neg)
open PaddedPhysical (quartic_intertwine Terms invert act_quartic skewBlock
  zero_embedding injectData inject_skew block_move SetZero)
open GridSymbol (quarticEval)

theorem merge_pulse (d : Bool) (q : PulseChoice) (v : W k l g r) :
    merge k l g r (gen k l g r d q v) =
      act (fields g r (sitesL k l) (sitesR k l) d q) (merge k l g r v) := by sorry

theorem merge_quartic (d : Bool) (v : Terms) (x : W k l g r) :
    merge k l g r (quarticEval v (gen k l g r d) x) =
      act (quarticEval v (fields g r (sitesL k l) (sitesR k l) d)) (merge k l g r x) := by sorry

theorem vacuum_action (hr : r ≠ 0) (dual : Bool) (y : ℝ)
    (x : States k l g r) (hx : SetZero x) :
    quarticEval (PaddedPhysical.terms (invert dual y)) (gen k l g r dual)
      (ExteriorHaar.initial x) =
    ExteriorHaar.initial ((4:ℂ) • skewBlock k l (g*r) dual y x) := by sorry

theorem quartic_eval_at (dual : Bool) (v : Terms) (x : Total k l g r n) (z : Fin n) :
    quarticEval v (multiGen k l g r n dual) x z =
      quarticEval v (gen k l g r dual) (x z) := by sorry

open HaarPair (basisChange)

theorem prepared_quartic [NeZero r] (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (x : States k l g r) (hx : SetZero x) :
    quarticEval (PaddedPhysical.terms (invert dual y)) (multiGen k l g r D.n dual)
        (ready dual D x) =
      ready dual D ((4:ℂ) • skewBlock k l (g*r) dual y x) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Continuous
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One complete continuous Lie word on the exterior space, including
G.1 applied to the real orbit of the target block Hamiltonian. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open PaddedPhysical (orbit orbit_norm SetZero terms_budget schedule invert)
open GridSymbol (quarticEval theorem_G_1_quartic)

variable [NeZero g] [NeZero r]
theorem continuous_step (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (x : States k l g r) (hx : SetZero x)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖x‖ = 1)
    (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹) :
    ‖Duhamel.evolve (E:=Total k l g r D.n) (grid k l r D.n hg dual) (PaddedPhysical.schedule L dual y) σ
      (ready dual D x) -
      ready dual D (orbit dual y x (4*σ^4))‖ ≤
      Real.exp (-A*L) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compact arbitrary ancillary labels in polynomial time in the printed circuit.
An address is ranked with multiplicity. No enumeration of unused wires occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}

def names (U : Circuit n) : List ℕ :=
  (U.map fun g => TMParse.wire g 0) ++ (U.map fun g => TMParse.wire g 1)

theorem names_length (U : Circuit n) : (names U).length = 2*U.length := by sorry

theorem named (g : Gate n) (hg : g ∈ U) (i : Fin g.active) :
    (g.wires (.inl i)).val ∈ names U := by sorry

def rank (xs : List ℕ) (i : ℕ) := (xs.filter (fun x => decide (x < i))).length

theorem rank_mono (xs : List ℕ) (h : i ≤ j) : rank xs i ≤ rank xs j := by sorry

theorem rank_strict (h : i < j) (hi : i ∈ xs) : rank xs i < rank xs j := by sorry

theorem rank_lt (hi : i ∈ xs) : rank xs i < xs.length := by sorry

theorem rank_injective (hi : i ∈ xs) (hj : j ∈ xs) (h : rank xs i = rank xs j) : i = j := by sorry

def position (k : ℕ) (xs : List ℕ) (i : ℕ) :=
  if i < k then i else k + rank xs i

end FourierSchur.MainSwap

end
end

-- Main Swap Directory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Embed the compressed wires in an extension of the original register.
The old first k wires stay fixed. Spare positions in the new register
are mapped to fresh zero wires. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}

def active (k : ℕ) (xs : List ℕ) (i : ℕ) := i < k ∨ i ∈ xs

theorem position_inj (hi : active k xs i) (hj : active k xs j)
    (h : position k xs i = position k xs j) : i = j := by sorry

def locate (n k : ℕ) (xs : List ℕ) (j : ℕ) :=
  ∃ i : Fin n, active k xs i.val ∧ position k xs i.val = j

def liftName (n k : ℕ) (xs : List ℕ) (j : Fin m) : Fin (n+m) :=
  if h : locate n k xs j.val then Fin.castAdd m h.choose else Fin.natAdd n j

theorem lift_value (i : Fin n) (j : Fin m) (hi : active k xs i.val)
    (h : position k xs i.val = j.val) :
    liftName n k xs j = Fin.castAdd m i := by sorry

theorem lift_injective (n k : ℕ) (xs : List ℕ) :
    Function.Injective (liftName (m:=m) n k xs) := by sorry

def embed (U : Circuit n) (k m : ℕ) := place (flat n (k+m)) U

def Indexed (k : ℕ) (U : Circuit n) (e : Layout (n+(k+m)) (k+m) a) : Prop :=
  ∀ g ∈ U, ∀ i : Fin g.active, ∃ j : Fin (k+m),
    e (.inl j) = Fin.castAdd (k+m) (g.wires (.inl i)) ∧
    j.val = position k (names U) (g.wires (.inl i)).val

theorem directory (hk : k ≤ n) (hm : 2*U.length ≤ m) :
    ∃ a, ∃ e : Layout (n+(k+m)) (k+m) a,
      keeps (hk.trans (Nat.le_add_right n (k+m))) e ∧ Indexed k U e := by sorry

theorem covers_embed {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e) :
    covers e (embed U k m) := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Rename
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read both address fields of each gate, compute ranks by filtering the
whole list, and reissue the original matrix entries on compact addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform

theorem rowsLength : Fast (fun r : Rows ℕ => r.vals.length) := by sorry

theorem rank_fast : Fast (fun z : ℕ × Rows ℕ => rank z.2.vals z.1) := by sorry

def addresses (r : Rows Entry) : Rows ℕ :=
  ⟨(r.vals.map fun e => TMParse.wire e.g 0) ++ (r.vals.map fun e => TMParse.wire e.g 1)⟩

theorem addresses_fast : Fast addresses := by sorry

theorem addresses_eq (S : List (Slot n)) (p : ℕ) :
    (addresses (TMAdjoint.rows S p).2).vals = names (S.map Slot.g) := by sorry

def send (r : ℕ × Rows ℕ) (i : ℕ) := position r.1 r.2.vals i

theorem send_fast : Fast (fun z : (ℕ × Rows ℕ) × ℕ => send z.1 z.2) := by sorry

def tape (k : ℕ) (r : Rows Entry) :=
  r.vals.flatMap (reroute (send (k,addresses r)))

theorem tape_fast : Fast (fun z : ℕ × Rows Entry => tape z.1 z.2) := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Compact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Trace each ordered one- or two-wire matrix to its new addresses.
Defects with respect to any pair of logical states agree identically. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}

inductive Redirect (f : ℕ → ℕ) : Gate n → Gate m → Prop
  | gate {s d b : ℕ} (h : s = 1 ∨ s = 2) (u : Layout n s d) (v : Layout m s b)
      (A : UnitaryOn s) (hw : ∀ i, (v (.inl i)).val = f (u (.inl i)).val) :
      Redirect f ⟨s,h,d,u,A⟩ ⟨s,h,b,v,A⟩

theorem redirected {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e)
    {g : Gate n} (hg : g ∈ U) {p : Gate (k+m)}
    (hc : Connection e (placeGate (flat n (k+m)) g) p) :
    Redirect (position k (names U)) g p := by sorry

theorem redirect_list {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e)
    {P : Circuit n} (hp : ∀ g ∈ P, g ∈ U) (hw : Wiring e (embed P k m) V) :
    List.Forall₂ (Redirect (position k (names U))) P V := by sorry

theorem embed_norm (U : Circuit n) (h : k ≤ n) (m : ℕ) (x y : Space k) :
    ‖defect (embed U k m) (h.trans (Nat.le_add_right n (k+m))) x y‖ =
    ‖defect U h x y‖ := by sorry

theorem compact (hk : k ≤ n) (hm : 2*U.length ≤ m) :
    ∃ V : Circuit (k+m),
      List.Forall₂ (Redirect (position k (names U))) U V ∧
      ∀ x y : Space k, ‖run V (clean k m x) - clean k m y‖ = ‖defect U hk x y‖ := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Records
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Soundness of the rank-address gate stream, for every requested precision. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
variable {p : ℕ} {f : ℕ → ℕ}

theorem record_redirect (s : Slot n) (u : Gate m) (h : Redirect f s.g u) :
    Describes p u (reroute f (TMAdjoint.packet s p)) := by sorry

theorem records (S : List (Slot n)) (p : ℕ) {P : Circuit m}
    (h : List.Forall₂ (Redirect f) (S.map Slot.g) P) :
    List.Forall₂ (Describes p) P ((TMAdjoint.rows S p).2.vals.map (reroute f)) := by sorry

theorem tape_sound (S : List (Slot n)) (p : ℕ) {U : Circuit m} (k : ℕ)
    (h : List.Forall₂ (Redirect (position k (names (S.map Slot.g)))) (S.map Slot.g) U) :
    ∃ ts : List Tape, List.Forall₂ (Describes p) U ts ∧
      unsigned m ++ tape k (TMAdjoint.rows S p).2 = unsigned m ++ ts.flatten := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A family with an arbitrary auxiliary width is normalized to a chosen
binary-computable width without changing a gate or any clean-state defect. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
variable {w u v : ℕ → ℕ} {C : ∀ x, Circuit (w x)} {D : ∀ x, Circuit (u x)}

theorem translated_uniform (hC : Generation.Uniform parameters w C)
    (hu : Fast u) (hv : Fast v)
    (h : ∀ x, List.Forall₂ (Redirect (position (v x) (names (C x)))) (C x) (D x)) :
    Generation.Uniform parameters u D := by sorry

theorem compact_uniform (hC : Generation.Uniform parameters w C)
    (hv : Fast v) (hu : Fast u)
    (hw : ∀ x, v x ≤ w x) (hm : ∀ x, 2*(C x).length ≤ u x) :
    let z := fun x => v x + u x
    ∃ D : ∀ x, Circuit (z x), Fast z ∧ Generation.Uniform parameters z D ∧
      Generation.Uniform parameters z (fun x => dagger (D x)) ∧
      ∀ x, (D x).length = (C x).length ∧
        ∀ y t : Space (v x), ‖defect (D x) (Nat.le_add_right _ _) y t‖ =
          ‖defect (C x) (hw x) y t‖ := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pay explicitly for expanding a binary precision index into the binary
reciprocal 4^T. Two NOT gates cancel exactly, including global phase. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
open Toffoli SmallEraseTM NandCompiler
open TMPlaceCore (fast_unsigned)
variable {w J F : ℕ → ℕ} {C : ∀ x, Circuit (w x)}

def clockPad (h : 0 < n) (t : ℕ) : Circuit n := List.replicate (2*t) (bitNot ⟨0,h⟩)

theorem clockPad_length (h : 0 < n) (t : ℕ) : (clockPad h t).length = 2*t := by sorry

theorem clockPad_run (h : 0 < n) (t : ℕ) (v : Space n) : run (clockPad h t) v = v := by sorry

theorem clockPad_describes :
    ∃ f : Ix × Ix → Tape, Fast f ∧
      ∀ n : ℕ, ∀ h : 0 < n, ∀ t p : ℕ, Stream p (clockPad h t) (f (⟨t⟩,⟨p⟩)) := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary precision requests to a printer specified at reciprocal accuracy.
Generating 4^T takes time polynomial in T. The extra 2T gates pay for this
operation even when the original printer returns very few gates. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
open Toffoli SmallEraseTM NandCompiler
open TMPlaceCore (fast_unsigned)
variable {w J F : ℕ → ℕ} {C : ∀ x, Circuit (w x)}

def key (a t : ℕ) := Nat.pair a (2^(2*t))

theorem key_fast : Fast (fun z : ℕ × Ix => key z.1 z.2.val) := by sorry

def paid (C : ∀ z, Circuit (w z)) (F J : ℕ → ℕ)
    (hn : ∀ z, 0 < w (key (F z) (J z))) (z : ℕ) :=
  C (key (F z) (J z)) ++ clockPad (hn z) (J z)

theorem paid_print (hC : Generation.Uniform parameters w C) (hF : Fast F) (hJ : Fast J)
    (hn : ∀ z, 0 < w (key (F z) (J z))) :
    Generation.Uniform parameters (fun z => w (key (F z) (J z))) (paid C F J hn) := by sorry

end FourierSchur.MainSwap

end
end

-- Exterior Tint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact high-bit phase of the ordinary and conjugate letter
matrices is a positive sequence of at most seven fixed quarter turns. -/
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

def times (dual : Bool) (u : Fin 4) := if dual then 4-u.val else 4+u.val

theorem times_range (dual : Bool) (u : Fin 4) :
    1 ≤ times dual u ∧ times dual u ≤ 7 := by sorry

theorem times_factor (dual : Bool) (u : Fin 4) :
    Complex.I^times dual u = if dual then star (turn u) else turn u := by sorry

def flashes (n m : ℕ) : Circuit (n+1) :=
  List.replicate m (turnI (Fin.last n))

theorem flashes_at (m : ℕ) (x : Bits (n+1)) (v : Space (n+1)) :
    run (flashes n m) v x = (if x (Fin.last n) then Complex.I^m else 1)*v x := by sorry

theorem set_bit (x : Alphabet (2^p) (2^w)) :
    Ma.atLetter (letterIndex x) (Fin.last (p+w)) = decide (x.1 = 1) := by sorry

def choice (v : Choice) : HaarDynamics.PulseChoice := (v.1,v.2.1,false,false)

theorem phase_row (hg : ∃ b : ℕ, g = 2^b) (v : Choice) (x y : Alphabet g r) :
    (mix r hg v).val (letterIndex y) (letterIndex x) =
      (if y.1 = 1 then turn v.2.2 else 1) *
      (HaarDynamics.chosen r hg false (choice v)).change.val (letterIndex y) (letterIndex x) := by sorry

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact tensor action at consecutive, arithmetically addressed letters. -/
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

open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state_at)
open HighestWeight (powerMatrix)
open HaarPair (secondUnitary)

def letter (p w : ℕ) (rev : Bool) (v : Choice) : Circuit (p+w+1) :=
  Ma.letter p w v.2.1 ++ flashes (p+w) (times rev v.2.2)

def matrix (p w : ℕ) (rev : Bool) (v : Choice) :=
  secondUnitary (mix (2^w) (g:=2^p) ⟨p,rfl⟩ v) rev

theorem letter_entry (rev : Bool) (v : Choice) (x y : Ma.alphabet p w) :
    run (letter p w rev v) (ket (Ma.atLetter x)) (Ma.atLetter y) =
      matrix p w rev v y x := by sorry

def colors (k p w m : ℕ) : Circuit (raw k p w) :=
  bank (fun _ : Fin k => flashes (p+w) m)

def word (k p w : ℕ) (rev : Bool) (v : Choice) : Circuit (raw k p w) :=
  Ma.gates k p w v.2.1 ++ colors k p w (times rev v.2.2)

theorem colors_length (k p w m : ℕ) : (colors k p w m).length = k*m := by sorry

theorem word_length (k p w : ℕ) (rev : Bool) (v : Choice) :
    (word k p w rev v).length = k*((if v.2.1 then p else 1)+times rev v.2.2) := by sorry

theorem word_entry (rev : Bool) (v : Choice) (x y : Source p w k) :
    run (word k p w rev v) (ket (plain x)) (plain y) = powerMatrix k (matrix p w rev v) y x := by sorry

theorem word_apply (rev : Bool) (v : Choice) (x : Source p w k) :
    run (word k p w rev v) (ket (plain x)) =
      ∑ y : Source p w k, powerMatrix k (matrix p w rev v) y x • ket (plain y) := by sorry

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact phase records printed using arithmetic wire addresses, including
the empty word. Only the set wire enters a quarter-turn record. -/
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

def one (n : ℕ) (i : Fin k) :=
  placeGate (bankLayout (rows k (n+1)) i) (turnI (Fin.last n))

theorem printed_one (n : ℕ) (i : Fin k) (A : Numerators 1) {d : ℕ} (h : Accurate localI A d) :
    Describes d (one n i) (recordOne (n + (n+1)*i.val) A) := by sorry

def row (n m i : ℕ) (A : Numerators 1) :=
  (List.range m).flatMap (fun _ => recordOne (n+(n+1)*i) A)

theorem printed_row (n m : ℕ) (i : Fin k) (A : Numerators 1) {d : ℕ} (h : Accurate localI A d) :
    Stream d (place (bankLayout (rows k (n+1)) i) (flashes n m)) (row n m i.val A) := by sorry

def tape (k n m : ℕ) (A : Numerators 1) :=
  (List.range k).flatMap (fun i => row n m i A)

theorem printed_tape (k p w m : ℕ) (A : Numerators 1) {d : ℕ} (h : Accurate localI A d) :
    Stream d (colors k p w m) (tape k (p+w) m A) := by sorry

abbrev Query := Ix × ℕ × Ix × Ix

def text (A : Ix → Numerators 1) (q : Query) :=
  tape q.1.val q.2.1 q.2.2.1.val (A q.2.2.2)

theorem quick {A : Ix → Numerators 1} (ha : Fast A) : Fast (text A) := by sorry

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The input to the phase printer is the original binary request. It
only unpacks loop lengths that are bounded by the printed transcript. -/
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

def item (S P W M : ℕ → ℕ) (q : ℕ × ℕ) : Query :=
  (⟨S q.1⟩,P q.1+W q.1,⟨M q.1⟩,⟨q.2⟩)

theorem colors_uniform (hs : Fast S) (hp : Fast P) (hw : Fast W) (hm : Fast M)
    (hm₁ : ∀ z, 1 ≤ M z) (hm₂ : ∀ z, M z ≤ 7) :
    Uniform parameters (fun z => raw (S z) (P z) (W z))
      (fun z => colors (S z) (P z) (W z) (M z)) := by sorry

variable {rev : ℕ → Bool} {v : ℕ → Choice}

theorem word_uniform (hs : Fast S) (hp : Fast P) (hw : Fast W) (hr : Fast rev)
    (ha : Fast (fun z => (v z).2.1)) (hu : Fast (fun z => (v z).2.2.val)) :
    Uniform parameters (fun z => raw (S z) (P z) (W z))
      (fun z => word (S z) (P z) (W z) (rev z) (v z)) := by sorry

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Applying the printed change on the chosen word. Input amplitudes
need not be separable across the two words. -/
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

open Control (place flat)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_ket slot_run)
open HaarTail (PairWords routeBasis)
open ExteriorHaar (routing)
open HighestWeight (powerMatrix powerMatrix_one)
open Finset (sum_congr sum_comm)

abbrev width (k l p w : ℕ) := raw k p w + raw l p w

def data (k l p w : ℕ) (dual : Bool) (v : Choice) : Circuit (width k l p w) :=
  let e := flat (raw k p w) (raw l p w)
  if v.1 then place (GridFlagAux.turn e) (word l p w dual v)
  else place e (word k p w false v)

theorem data_length (k l p w : ℕ) (dual : Bool) (v : Choice) :
    (data k l p w dual v).length =
      (if v.1 then l else k)*((if v.2.1 then p else 1) + times (v.1 && dual) v.2.2) := by sorry

def encode (x : PairWords k l (2^p) (2^w)) : Bits (width k l p w) :=
  join (plain x.1) (plain x.2)

theorem encode_inj : Function.Injective (@encode k l p w) := by sorry

theorem left_entry (v : Choice) (hv : v.1 = false) (dual : Bool)
    (x : Source p w k) (y : Source p w l) :
    run (data k l p w dual v) (ket (encode (x,y))) =
      ∑ z : Source p w k, powerMatrix k (matrix p w false v) z x • ket (encode (z,y)) := by sorry

theorem right_entry (v : Choice) (hv : v.1 = true) (dual : Bool)
    (x : Source p w k) (y : Source p w l) :
    run (data k l p w dual v) (ket (encode (x,y))) =
      ∑ z : Source p w l, powerMatrix l (matrix p w dual v) z y • ket (encode (x,z)) := by sorry

def amplitudes (x : States k l (2^p) (2^w)) : Space (width k l p w) :=
  ∑ z, x.val z • ket (encode z)

theorem amplitudes_norm (x : States k l (2^p) (2^w)) :
    ‖amplitudes x‖ = ‖x‖ := by sorry

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact conjugation on the two-word physical register. The inactive
word is retained and the second word uses the conjugate when dual. -/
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

open Control (place flat)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_ket slot_run)
open HaarTail (PairWords routeBasis)
open ExteriorHaar (routing)
open HighestWeight (powerMatrix powerMatrix_one)
open Finset (sum_congr sum_comm)

def basis (p w : ℕ) (dual : Bool) (v : Choice) :=
  routing (2^w) (g:=2^p) ⟨p,rfl⟩ dual v

def left (p w : ℕ) (v : Choice) : Haar.Mat (2*((2^p)*(2^w))) :=
  if v.1 then 1 else matrix p w false v

def right (p w : ℕ) (dual : Bool) (v : Choice) : Haar.Mat (2*((2^p)*(2^w))) :=
  if v.1 then matrix p w dual v else 1

theorem pair_entry (dual : Bool) (v : Choice) (x : PairWords k l (2^p) (2^w)) :
    run (data k l p w dual v) (ket (encode x)) =
      ∑ y : PairWords k l (2^p) (2^w), (powerMatrix k (left p w v) y.1 x.1 *
        powerMatrix l (right p w dual v) y.2 x.2) • ket (encode y) := by sorry

theorem data_run (dual : Bool) (v : Choice) (x : States k l (2^p) (2^w)) :
    run (data k l p w dual v) (amplitudes x) =
    amplitudes (routeBasis k l (basis p w dual v) x) := by sorry

theorem data_inverse (dual : Bool) (v : Choice) (x : States k l (2^p) (2^w)) :
    run (dagger (data k l p w dual v)) (amplitudes x) =
    amplitudes (PulseGrid.backBasis k l (basis p w dual v) x) := by sorry

end FourierSchur.ExteriorTint

end
end
