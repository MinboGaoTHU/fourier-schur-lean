import FourierSchur.Recursion.TreeClosing

-- Recursive Compiler Roll Start
section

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
    (v : Stream p (c.map f) x) : Stream p (c.map g) x := by
  obtain ⟨ts,b,rfl⟩ := v
  refine ⟨ts,?_,rfl⟩
  induction c generalizing ts with
  | nil =>
    cases b
    exact .nil
  | cons a t ih =>
    cases b with
    | cons e r => exact .cons (h a _ e) (ih _ r)

theorem wider (h : n≤N) (a : ℕ) (v : Stream p (SchurControl.carry a c) x) :
    Stream p (SchurControl.carry a (widen h c)) x := by
  change Stream p ((c.map (placeGate (widenLayout h))).map (lift a)) x
  rw [List.map_map]
  refine stream_map (c:=c) (f:=lift a) ?_ v
  intro u z e
  obtain ⟨P,hP,hz⟩ := e
  exact ⟨P,hP,hz⟩

theorem same {A : ℕ} {a b : ℕ} (ar : A=1 ∨ A=2)
    (f : Layout n A a) (g : Layout m A b) (z : UnitaryOn A) (P : Numerators A)
    (h : ∀ i, (f (.inl i)).val = (g (.inl i)).val) :
    record (⟨A,ar,a,f,z⟩ : Gate n) P = record (⟨A,ar,b,g,z⟩ : Gate m) P := by
  simp only [record,h]

theorem carried (h : a+b=o) (v : Stream p (SchurControl.carry o c) x) :
    Stream p (SchurControl.carry a (SchurControl.carry b c)) x := by
  subst o
  change Stream p ((c.map (lift b)).map (lift a)) x
  rw [List.map_map]
  refine stream_map (c:=c) (f:=lift (a+b)) ?_ v
  intro u z e
  obtain ⟨P,hP,hz⟩ := e
  refine ⟨P,hP,hz.trans ?_⟩
  refine same u.arity _ _ u.U P ?_
  intro i
  change a+b+(u.wires (.inl i)).val = a+(b+(u.wires (.inl i)).val)
  exact Nat.add_assoc ..

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Pair
section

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
    Stream p (SchurControl.carry a (chain E F).2) (x++y) := by
  have q := (wider (le_max_left E.1 F.1) a hx).append (wider (le_max_right E.1 F.1) a hy)
  simpa only [chain,SchurControl.carry,place,List.map_append] using q

theorem first (v : Stream p (SchurControl.carry 0 c) x) :
    Stream p c x := by
  have q : Stream p (c.map id) x := by
    refine stream_map (c:=c) (f:=lift 0) ?_ v
    intro u z w
    obtain ⟨P,hP,hz⟩ := w
    refine ⟨P,hP,hz.trans ?_⟩
    exact same u.arity _ _ u.U P (fun i => Nat.zero_add _)
  simpa using q

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Serial
section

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

theorem single (h : T i = leave o E) : Feeds T [i] o E := by
  refine ⟨⟨i,by simp,by rw [h];rfl⟩,?_,?_,?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    rw [h]
    exact le_rfl
  · simp only [jobs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [h,leave_length]
  · intro p f hf
    have v := hf i
    rw [h] at v
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact v

theorem shift (h : Feeds T xs (a+b) E) : Feeds T xs a (leave b E) := by
  obtain ⟨⟨i,hi,hg⟩,hw,hc,ht⟩ := h
  refine ⟨⟨i,hi,hg.trans (Nat.add_assoc ..)⟩,?_,?_,?_⟩
  · exact fun j hj => (hw j hj).trans_eq (Nat.add_assoc ..)
  · rw [leave_length,hc]
  · intro p f hf
    exact carried rfl (ht p f hf)

end Feeds

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Stack
section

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
    Feeds T (xs++ys) o (chain E F) := by
  obtain ⟨⟨i,hi,hg⟩,wa,ca,ta⟩ := g
  obtain ⟨⟨j,hj,hh⟩,wb,cb,tb⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · rw [chain_width]
    rcases le_total E.1 F.1 with e|e
    · rw [max_eq_right e]
      exact ⟨j,List.mem_append_right _ hj,hh⟩
    · rw [max_eq_left e]
      exact ⟨i,List.mem_append_left _ hi,hg⟩
  · intro k hk
    rw [chain_width]
    rcases List.mem_append.mp hk with h|h
    · exact (wa k h).trans (Nat.add_le_add_left (le_max_left _ _) _)
    · exact (wb k h).trans (Nat.add_le_add_left (le_max_right _ _) _)
  · rw [chain_length,← ca,← cb,jobs,List.map_append,List.sum_append]
    rfl
  · intro p f hf
    rw [List.flatMap_append]
    exact serial o (E:=E) (F:=F) (ta p f hf) (tb p f hf)

end Feeds

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Undo
section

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
    dagger (place e c) = place e (dagger c) := by
  simp only [place,dagger,List.map_reverse,List.map_map]
  rfl

theorem inverse_width (h : n≤N) (c : Circuit n) :
    dagger (widen h c) = widen h (dagger c) :=
  inverse_place _ _

theorem inverse_chain (E F : Cell) :
    undo (chain E F) = chain (undo F) (undo E) := by
  have g (N : ℕ) (h : E.1≤N) (k : F.1≤N) (a : N=max F.1 E.1) :
      (⟨N,dagger (widen h E.2 ++ widen k F.2)⟩ : Cell) = chain (undo F) (undo E) := by
    subst N
    have rev {n : ℕ} (c d : Circuit n) : dagger (c++d) = dagger d ++ dagger c := by
      simp only [dagger,List.reverse_append,List.map_append]
    rw [rev,inverse_width,inverse_width]
    rfl
  exact g _ (le_max_left ..) (le_max_right ..) (max_comm ..)

theorem inverse_leave (p : ℕ) (E : Cell) : undo (leave p E) = leave p (undo E) := by
  simp only [undo,leave,SchurControl.carry,inverse_place]

theorem inverse_twice (E : Cell) : undo (undo E) = E := by
  simp only [undo,TMAdjoint.involutive]

end FourierSchur.RecursiveCompiler.Roll

end
end
