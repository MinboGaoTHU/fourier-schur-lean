import Reference.Recursion.TreeClosing

-- Recursive Compiler Roll Start
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A gate record contains only active wire addresses. The same description survives different spectator layouts. -/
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

def lift (a : ℕ) (g : Gate n) := placeGate (GridFlagAux.turn (flat a n)) g

theorem stream_map {f : Gate n → Gate m} {g : Gate n → Gate k}
    (h : ∀ a z, Describes p (f a) z → Describes p (g a) z)
    (v : Stream p (c.map f) x) : Stream p (c.map g) x := by sorry

theorem wider (h : n≤N) (a : ℕ) (v : Stream p (SchurControl.carry a c) x) :
    Stream p (SchurControl.carry a (widen h c)) x := by sorry

theorem same {A : ℕ} {a b : ℕ} (ar : A=1 ∨ A=2)
    (f : Layout n A a) (g : Layout m A b) (z : UnitaryOn A) (P : Numerators A)
    (h : ∀ i, (f (.inl i)).val = (g (.inl i)).val) :
    record (⟨A,ar,a,f,z⟩ : Gate n) P = record (⟨A,ar,b,g,z⟩ : Gate m) P := by sorry

theorem carried (h : a+b=o) (v : Stream p (SchurControl.carry o c) x) :
    Stream p (SchurControl.carry a (SchurControl.carry b c)) x := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Composition of gate records is stable under widening and inactive front registers. -/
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

theorem serial (a : ℕ)
    (hx : Stream p (SchurControl.carry a E.2) x)
    (hy : Stream p (SchurControl.carry a F.2) y) :
    Stream p (SchurControl.carry a (chain E F).2) (x++y) := by sorry

theorem first (v : Stream p (SchurControl.carry 0 c) x) :
    Stream p c x := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Serial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A certificate for flattening one concrete circuit, including width, length and every description bit. -/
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

def jobs (T : Machine) (xs : List ℕ) := (xs.map (fun i => (T i).2.length)).sum

def Feeds (T : Machine) (xs : List ℕ) (o : ℕ) (E : Cell) :=
  (∃ i ∈ xs, (T i).1 = o + E.1) ∧
  (∀ i ∈ xs, (T i).1 ≤ o + E.1) ∧
  jobs T xs = E.2.length ∧
  ∀ (p : ℕ) (f : ℕ → Tape), (∀ i, Stream p (T i).2 (f i)) →
    Stream p (SchurControl.carry o E.2) (xs.flatMap f)

namespace Feeds

theorem single (h : T i = leave o E) : Feeds T [i] o E := by sorry

theorem shift (h : Feeds T xs (a+b) E) : Feeds T xs a (leave b E) := by sorry

end Feeds

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Stack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assembly by chronological concatenation and the maximum simultaneous register width. -/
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

namespace Feeds

theorem seq (g : Feeds T xs o E) (h : Feeds T ys o F) :
    Feeds T (xs++ys) o (chain E F) := by sorry

end Feeds

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Undo
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pushing adjoints through the two placements preserves the active wires and reverses chronological order. -/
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

theorem inverse_place {a : ℕ} (e : Layout N n a) (c : Circuit n) :
    dagger (place e c) = place e (dagger c) := by sorry

theorem inverse_width (h : n≤N) (c : Circuit n) :
    dagger (widen h c) = widen h (dagger c) := by sorry

theorem inverse_chain (E F : Cell) :
    undo (chain E F) = chain (undo F) (undo E) := by sorry

theorem inverse_leave (p : ℕ) (E : Cell) : undo (leave p E) = leave p (undo E) := by sorry

theorem inverse_twice (E : Cell) : undo (undo E) = E := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end
