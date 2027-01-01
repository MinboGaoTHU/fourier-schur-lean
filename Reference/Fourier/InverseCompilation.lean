import Reference.Recursion.RollLarge

-- Recursive Compiler Roll Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For binary capacities and widths the time polynomial depends on the size of the actual, unpadded output. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Roll
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place placeGate flat)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i j a b o : ℕ}
variable {E F : Cell} {U V T : Machine} {f g : ℕ → ℕ} {xs ys : List ℕ}
variable {c : Circuit n} {x y : Tape}

open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open RowHalvingPrint (small_clog binaryPair_fast)
open Polynomial (X eval_X eval_add)
open TMPlaceCore (fast_unsigned)
variable {l z b : ℕ → ℕ}

def emitted (T : Machine) (l b f g : ℕ → ℕ) : Machine :=
  fun x => inner T (code4 (l x) (b x) (f x) (g x))

theorem at_input (T : Machine) (l b f g : ℕ → ℕ) (x : ℕ) :
    emitted T l b f g x = chosen T (l x) (f x) (g x) (b x) := by sorry

def Generated (U : Machine) :=
  Uniform parameters (fun q => (U q).1) (fun q => (U q).2) ∧
  Uniform parameters (fun q => (U q).1) (fun q => dagger (U q).2)

theorem marshal {w : ℕ → ℕ} (C : ∀ x, Circuit (w x))
    {pack : Ix × Ix × Ix × Ix → ℕ} (hp : Fast pack)
    (hl : Small l) (ha : Small b) (hm : Fast f) (hd : Fast g)
    (hh : ∀ x, f x ≤ (l x^5)^4 + (C x).length ∧ g x ≤ f x) :
    Writes (charge parameters C) (query parameters)
      (fun x => code (pack (⟨l x.1⟩,⟨b x.1⟩,⟨f x.1⟩,⟨g x.1⟩))) := by sorry

theorem binary_pull (hu : Printed U) (hl : Small l) (ha : Small b) (hm : Fast f) (hd : Fast g)
    (hh : ∀ x, f x ≤ (l x^5)^4 + (U (code4 (l x) (b x) (f x) (g x))).2.length ∧ g x ≤ f x) :
    Generated (fun x => U (code4 (l x) (b x) (f x) (g x))) := by sorry

theorem binary (ht : Printed T) (hl : Small l) (ha : Small b) (hm : Fast f) (hd : Fast g)
    (h : ∀ x, f x = 0 ∧ g x = 0 ∨ usable (l x) (f x) (g x)) :
    Generated (emitted T l b f g) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On malformed requests use a zero-capacity fallback. The public index keeps both dimensions in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Roll
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place placeGate flat)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i j a b o : ℕ}
variable {E F : Cell} {U V T : Machine} {f g : ℕ → ℕ} {xs ys : List ℕ}
variable {c : Circuit n} {x y : Tape}

open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open RowHalvingPrint (small_clog binaryPair_fast)
open Polynomial (X eval_X eval_add)
open TMPlaceCore (fast_unsigned)
variable {l z b : ℕ → ℕ}

def scale (x : ℕ) := Nat.clog 2 x.unpair.1.unpair.1
def power (x : ℕ) := Nat.clog 2 x.unpair.1.unpair.2
def capacity (x : ℕ) := x.unpair.2.unpair.1
def narrow (x : ℕ) := x.unpair.2.unpair.2.unpair.2.unpair.1
def ok (x : ℕ) := usable (scale x) (capacity x) (narrow x)
def safe (f : ℕ → ℕ) (x : ℕ) := if ok x then f x else 0
def publicCircuit (T : Machine) := emitted T scale power (safe capacity) (safe narrow)

theorem public_generated (ht : Printed T) : Generated (publicCircuit T) := by sorry

theorem public_at (T : Machine) (A : ℕ) (h : usable L m d) :
    publicCircuit T (job L m m d A 0) = Tree.circuit T L m d A := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Final
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1. A single generator supplies the same two concrete gate lists used for the action and the budget. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Roll
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place placeGate flat)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i j a b o : ℕ}
variable {E F : Cell} {U V T : Machine} {f g : ℕ → ℕ} {xs ys : List ℕ}
variable {c : Circuit n} {x y : Tape}

open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open RowHalvingPrint (small_clog binaryPair_fast)
open Polynomial (X eval_X eval_add)
open TMPlaceCore (fast_unsigned)
variable {l z b : ℕ → ℕ}
open QueryPhysical (Library)

theorem algorithm_5_1 :
    ∃ (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e P g : ℕ),
      Printed V ∧ Printed T ∧ MainPhysical.access V table t K ∧
      MainPhysical.Digital.row_program V T t K e ∧ 0<P ∧ 0<g ∧
      Generated (publicCircuit T) ∧
      ∀ α : ℝ, 0<α → ∀ {L m d : ℕ}, Tree.threshold K α ≤ L → 1≤d → d≤m →
        (m:ℝ)≤Real.exp L →
        publicCircuit T (job L m m d ⌈α+4⌉₊ 0) = Tree.circuit T L m d ⌈α+4⌉₊ ∧
        Tree.outcome T table e P g L m d α := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end
