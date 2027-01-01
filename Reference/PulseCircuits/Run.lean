import Reference.SparsePulses.PlaceProgram
import Reference.AlphabetCircuits.GridSurround
import Reference.AlphabetCircuits.HotControl
import Reference.CircuitPrimitives.SmallUniformBlockAddress

-- Pulse Slot Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact routing into one shared table, in both word orientations -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

theorem runLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) k l p w b κ τ + 2^p*V.length) := by sorry

theorem runRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) l k p w b κ τ + 2^p*V.length) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Verify
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Joint changes of one compact subword and one block of four mode digits

The bounds and spectator identities include the transition between an
empty and a nonempty mode at an occupied group. Padding beyond the
actual subword is zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit RoutingRecord SiteWidth
open PulseRoute (slots slots_iff sparse header family Source)
open PulseSparse (Frame frame opened selected blocked)
open PulseSlot (Header)
open PulseCompact (letters OutsideOnly)
open scoped Classical
variable {k l K p m B κ τ : ℕ}

def wired (B : ℕ) (c : Header τ) (q : Frame p (4*κ) m K) (v : Spare p l) (x : Source p 0 k) :
    Register p m k l B κ τ :=
  pack (c,(header q,sparse B q x),v)

theorem first_wired (K B : ℕ) (x : Input p m k l κ τ) :
    first K B x = wired B x.1 (frame K x.2) (x.2.data.1,x.2.data.2.2) x.2.data.2.1 := by sorry

theorem second_wired (K B : ℕ) (x : Input p m k l κ τ) :
    second K B x = wired B x.1 (frame K x.2) (x.2.data.1,x.2.data.2.1) x.2.data.2.2 := by sorry

theorem current (B : ℕ) (c : Header τ) (q : Frame p (4*κ) m K) (v : Spare p l) (x : Source p 0 k)
    (t : Fin m) (a : Word p) (ht : slots q t = some a) :
    (wired B c q v x).1.1.1 t = true ∧
    (port t (wired B c q v x)).1 = signal c (q.x a) ∧
    (port t (wired B c q v x)).2.1.val = (PulseRoute.packed a x).1.card ∧
    ∀ j : Fin B, ((port t (wired B c q v x)).2.2 j).val =
      if h : (PulseRoute.packed a x).1.card ≤ B ∧ j.val < (PulseRoute.packed a x).1.card then
        ((PulseRoute.packed a x).2.2 ⟨j.val,h.2⟩).val else 0 := by sorry

theorem joint_rest (c : Header τ) (v : Spare p l) (a : Word p) (s : Finset (Fin k))
    (x : Outside s (2*(2^p*1))) (hx : OutsideOnly (letters 1 a) s x)
    (q r : Frame p (4*κ) m K) (t : Fin m) (ht : slots q t = some a) (hq : q.q = r.q)
    (ha : ∀ b, b ≠ a → q.x b = r.x b) (hs : s.card ≤ B)
    (d e : Tableaux.Word s.card (2*1)) :
    rest t (wired B c q v (family (w:=0) a s x d)) =
      rest t (wired B c r v (family (w:=0) a s x e)) := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact routing into one shared table, in both word orientations -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

def densePrice (K k l p w b κ τ n : ℕ) :=
  2*loadCost (Words k l p w) k l p w b κ τ +
    2^p*(fullPrice K (2^widthN (k+2^p)) (2^(w+1)) (2^w) b κ τ + n)

def bundlePrice (K k l p w b κ τ n : ℕ) :=
  max (densePrice K k l p w b κ τ n) (densePrice K l k p w b κ τ n)

theorem dense_run (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (bundlePrice K k l p w b κ τ U.length) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Chain Endpoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reusing one finite gate list for the entire coherent seed trajectory -/
set_option autoImplicit false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe w
variable {N price : ℕ}

theorem finite_trajectory
    (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD₁ : 1 ≤ D) (dual d : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D)
    (hs : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (hf : ∀ (h : ℕ), h ≤ cap L countPower →
      ∀ (p : ℕ → PulseChoice) (t : ℕ → ℝ), (∀ i < h, |t i| ≤ duration L countPower) →
        finiteWordInput.{w} hg hr k l a ((A+1)+1) C h price dual d p t) :
    finiteTrajectory.{w} hg hr k l a A C price dual d y := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Sparse Place Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Compatibility with the existing digital pulse compiler at r = 1

The four local coordinates use exactly the same axis and sign order as
the dense digital gate. This identifies the encoding *in the coordinate
basis*. It does not identify a vacuum digit with the coordinate origin.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit RoutingRecord HaarDynamics PulseCoordinate
open DigitalPulse.Arithmetic (axesOf)
open PulseCompact (totalWidth)
open PulseSparse (Quad fuse unfuse axis)
open ShearGatesDigits (toMod)
open scoped Classical
variable {k l K p m b κ τ M N : ℕ}

def cellDigits (a : Word p) (z : Axis (2^p) 1 → ZMod (2^κ)) : Quad κ :=
  fun u => LabelRankBits.toWord ((toMod κ).symm (z (axis a u)))

theorem cell_fields (a : Word p) (z : Axis (2^p) 1 → ZMod (2^κ)) (q : Bool) :
    fields (cellDigits a z) q = axesOf a z q := by sorry

theorem cell_signal (a : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) 1 → ZMod (2^κ)) :
    signal (PulseSlot.header dual y v) (fuse (cellDigits a z)) =
      PulseSlot.signals (w:=0) a dual y v z := by sorry

abbrev localPrice (k m K b κ τ : ℕ) :=
  PulseSlot.fullPrice K (2^PulseRoute.widthN (k+m)) 2 1 b κ τ

theorem digital (k m : ℕ) (hb : 2 ≤ b) (h : totalWidth K 1 b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m (b^2) κ τ ≤ M, ∃ V : Circuit M,
      V.length ≤ localPrice k m K b κ τ + U.length ∧
      PulseSlot.faithful (k:=k) (m:=m) (w:=0) (by simpa) hb h U e V := by sorry

theorem digital_first (p l : ℕ) (k m : ℕ) (hb : 2 ≤ b)
    (h : totalWidth K 1 b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m (b^2) κ τ ≤ M, ∃ V : Circuit M,
      PulseSlot.faithful (k:=k) (m:=m) (w:=0) (by simpa) hb h U e V ∧
      ∃ W, ∃ j : width (Raw p m k l κ τ) ≤ W, ∃ C : Circuit W,
        C.length ≤ charge (price K p m k l (b^2) κ τ) m (localPrice k m K b κ τ + U.length) ∧
        Executes (start (p:=p) (k:=k) (l:=l)) (first K (b^2)) e V j C := by sorry

theorem digital_second (p k : ℕ) (l m : ℕ) (hb : 2 ≤ b)
    (h : totalWidth K 1 b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth l m (b^2) κ τ ≤ M, ∃ V : Circuit M,
      PulseSlot.faithful (k:=l) (m:=m) (w:=0) (by simpa) hb h U e V ∧
      ∃ W, ∃ j : width (Raw p m k l κ τ) ≤ W, ∃ C : Circuit W,
        C.length ≤ charge (price K p m l k (b^2) κ τ) m (localPrice l m K b κ τ + U.length) ∧
        Executes (start (p:=p) (k:=k) (l:=l)) (second K (b^2)) e V j C := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The table circuit on the actual prefix, with coherent seed and arbitrary reference -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

def routingPrice (K k l L c D b κ τ n : ℕ) :=
  let w := Moments.groupBits K (bits L c D)
  bundlePrice K k l (bits L c D - w) w b κ τ n

theorem table_run (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (dual : Bool) (y : PulseChoice) (t : ℝ) :
    let op := chosen r (chosen_count hg) dual y
    let T := guardedBlock k l op b t
    let E := fun j as v => groupCost hrb hb hw U (chosen_count hg) j dual y hk hl t (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b t x)
      E g (routingPrice K k l L c D b κ τ U.length) := by sorry

theorem table_prefix (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (dual : Bool) (y : PulseChoice) (s : ℝ) :
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ routingPrice K k l L c D b κ τ U.length ∧
      ∀ (_ : |s| ≤ 1) {A C : ℝ}, achieved.{u} hg hr hrb hb hw U A C →
      ∀ {I : Type u} {h : ℕ} (dist : Haar.Design (g*r)) (x : I → States k l g r)
        (p : ℕ → PulseChoice) (t : ℕ → ℝ),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      h ≤ cap L c → k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      (∀ i < h, |t i| ≤ duration L c) →
      let op := chosen r (chosen_count hg) dual
      let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
      let f := inBasisCells κ k l (op y)
      let R := groupedPulse k l (op y) b s
      CoherentBound (fun i z => defect V e (f (v i z)) (f (R (v i z)))) (g*Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single size threshold for every finite word of Algorithm 7.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseGrid
open PaddedPhysical HaarFinalParam HaarDynamics HaarTail
open scoped Classical Real
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

open Filter

def evolutionThreshold (a A : ℝ) : ℕ :=
  let A' := (A+1)+1
  let B' := quality A' a countPower
  max 240 (max ⌈80*(a+1)+1⌉₊ (max ⌈Real.exp (B'+1+4*(a+1))⌉₊
    (max ⌈6*clockFactor a B' countPower⌉₊
      ((2*(countPower+4+smallPower A' (a+1)*4))^2))))

def evolutionReady (a A : ℝ) (L : ℕ) : Prop :=
  let A' := (A+1)+1
  let B' := quality A' a countPower
  let d := a + (degree countPower:ℝ) + 2
  240 ≤ L ∧ 80*(a+1)+1 ≤ (L:ℝ) ∧ Real.exp (B'+1+4*(a+1)) ≤ L ∧
    6*((B'+1+2+4*d+2)/Real.log 2 + 4) ≤ (L:ℝ) ∧
    (2*(countPower+4+smallPower A' (a+1)*4))^2 ≤ L

theorem evolution_bounds (a A : ℝ) (L : ℕ) :
    evolutionThreshold a A ≤ L ↔ evolutionReady a A L := by sorry

theorem eventually_ready (a A : ℝ) :
    ∀ᶠ L in atTop, evolutionReady a A L := by sorry

theorem size_parameters (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (h : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : (K:ℝ) ≤ Real.exp (a*L)) :
    let B' := quality ((A+1)+1) a countPower
    let t := clockDepth a B' L countPower
    bits L countPower D ≤ L^2 ∧ Nat.clog 2 K ≤ L^2 ∧ 2 ≤ t ∧
      6*(t+3) ≤ L^2 ∧ wordBits a ((A+1)+1) L ≤ L^2 := by sorry

open OriginalAlphabet

def alphabetThreshold (A C : ℝ) : ℕ :=
  max (designThreshold fixedLibrary (A+1+1) C)
    (evolutionThreshold (growth C) (A+1+1+1))

theorem alphabet_ready (h : alphabetThreshold A C ≤ L) :
    designThreshold fixedLibrary (A+1+1) C ≤ L ∧
    evolutionReady (growth C) (A+1+1+1) L := by sorry

theorem eventually_alphabet (A C : ℝ) :
    ∀ᶠ L in atTop, designThreshold fixedLibrary (A+1+1) C ≤ L ∧
      evolutionReady (growth C) (A+1+1+1) L ∧
      ∀ K D : ℕ, (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        (K:ℝ) ≤ Real.exp (growth C*L) ∧ (D:ℝ) ≤ Real.exp (growth C*L) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Sparse Place Axes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Static wires for one four-axis oscillator register -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit RoutingRecord PulseCoordinate
open PulseCompact (gridBits gridCode)
open ShearGatesWords (Block)
open DigitalPulse.Arithmetic (axesOf)
open PulseRoutePlace (transport transport_ket)
open scoped Classical
variable {κ : ℕ}

abbrev Planes (κ : ℕ) := Block 1 κ × Block 1 κ
abbrev Line (κ : ℕ) := Fin 1 → Fin 1 → BitVec κ

def two (n : ℕ) : Bool × Fin n ≃ Fin (n+n) where
  toFun x := if x.1 then Control.flat n n (.inr x.2) else Control.flat n n (.inl x.2)
  invFun i := ((Control.flat n n).symm i).elim (fun j => (false,j)) (fun j => (true,j))
  left_inv := by rintro ⟨_|_,i⟩ <;> simp
  right_inv := by
    intro i
    obtain ⟨j,rfl⟩ := (Control.flat n n).surjective i
    cases j <;> simp

theorem two_read {A : Type} [Encoding A] (x y : A) (q : Bool) (j : Fin (width A)) :
    code (x,y) (two (width A) (q,j)) = code (if q then y else x) j := by sorry

def axisSplit (κ : ℕ) :
    Axis 1 1 × Fin κ ≃ Bool × Bool × Fin 1 × Fin 1 × Fin κ where
  toFun x := (x.1.1.1,x.1.2,x.1.1.2.2.1,x.1.1.2.2.2,x.2)
  invFun x := (((x.1,0,x.2.2.1,x.2.2.2.1),x.2.1),x.2.2.2.2)
  left_inv := by
    rintro ⟨⟨⟨a,g,i,j⟩,b⟩,k⟩
    fin_cases g
    rfl
  right_inv _ := rfl

def lineWires (κ : ℕ) : Fin 1 × Fin 1 × Fin κ ≃ Fin (width (Line κ)) :=
  (Equiv.prodCongr (Equiv.refl _) (loc (Fin 1) κ)).trans
    (loc (Fin 1) (width (Fin 1 → BitVec κ)))

def blockWires (κ : ℕ) : Bool × Fin 1 × Fin 1 × Fin κ ≃ Fin (width (Block 1 κ)) :=
  (Equiv.prodCongr (Equiv.refl _) (lineWires κ)).trans (two (width (Line κ)))

def lanes (κ : ℕ) : Fin (gridBits 1 1 κ) ≃ Fin (width (Planes κ)) :=
  (loc (Axis 1 1) κ).symm.trans ((axisSplit κ).trans
    ((Equiv.prodCongr (Equiv.refl _) (blockWires κ)).trans (two (width (Block 1 κ)))))

theorem line_read (x : Line κ) (i j : Fin 1) (u : Fin κ) :
    code x (lineWires κ (i,j,u)) = code (x i j) u := by sorry

theorem block_read (x : Block 1 κ) (q : Bool) (i j : Fin 1) (u : Fin κ) :
    code x (blockWires κ (q,i,j,u)) = code ((if q then x.2 else x.1) i j) u := by sorry

def planes (z : Axis 1 1 → ZMod (2^κ)) : Planes κ := (axesOf 0 z false,axesOf 0 z true)

theorem lane_read (z : Axis 1 1 → ZMod (2^κ)) (v : Fin (gridBits 1 1 κ)) :
    code (planes z) (lanes κ v) = gridCode z v := by sorry

theorem lanes_grid (z : Axis 1 1 → ZMod (2^κ)) :
    transport (lanes κ) (NandCompiler.ket (gridCode z)) = NandCompiler.ket (code (planes z)) := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A complete dense table at every scheduled pulse on the same digital oscillator grid -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open DigitalPulse HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

def perPulse (K k l g r L c D κ τ n : ℕ) :=
  2*basisCharge κ k l g r (bits L c D - Moments.groupBits K (bits L c D)) +
    routingPrice K k l L c D (capacity r L c) κ τ n

theorem dense_track [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (haL : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L)
    (hw : totalWidth K r (capacity r L c) (2*clockDepth a A L c) τ ≤ N) (U : Circuit N)
    (hU : achieved.{u} hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C)
    (dual d : Bool) (p : ℕ → PulseChoice) (t : ℕ → ℝ) (hh : h ≤ cap L c)
    (ht : ∀ i < h, |t i| ≤ duration L c) :
    let κ := 2*clockDepth a A L c
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      (V.length:ℝ) ≤ h*(perPulse K k l g r L c D κ τ U.length:ℝ) ∧
      ∀ {I : Type u} (dist : Haar.Design (g*r)) (x : I → States k l g r),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      let op := chosen r (chosen_count hg) dual
      let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
      let X := fun j i z => initialGrid κ k l g r d (v j i z)
      CoherentBound (fun i z => defect V e (X 0 i z) (X h i z))
        (h*(4*Real.exp (-(A*L)) + g*Real.exp (-(A*L)))) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The all-zero sparse digit prepares the four-axis Gaussian in its row

The local map is a full unitary on four finite digits, so its adjoint
also defines the return convention for every nonvacuum output.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit PulseCoordinate
open PulseCompact (gridBits gridCode beside beside_length)
open PulseRoutePlace (transport relabel run_relabel relabel_length DataRow)
open PulseSlot (Header Signals)
open Control (place flat)
open GridFlagAux (turn)
open ShuffleLift (slot slot_run slot_ket)
open NandCompiler (ket zeros)
open OriginalAlphabet.VacuumGrid (bank prepPrice prepError prepare_bank)
open scoped Classical
variable {k m B κ τ : ℕ}

def withRow (c : Header τ) (x : DataRow 0 k m B) :
    Space (gridBits 1 1 κ) →ₗᵢ[ℂ] Space (rowWidth k m B κ τ) :=
  ((slot (flat (width (Signals 1 κ τ)) (width (DataRow 0 k m B))) (code x)).comp
    (slot (turn (flat (width (Header τ)) (width (Planes κ)))) (code c))).comp
      (transport (lanes κ)).toLinearIsometry

theorem withRow_apply (c : Header τ) (x : DataRow 0 k m B) (v : Space (gridBits 1 1 κ)) :
    withRow (κ:=κ) c x v =
      slot (flat (width (Signals 1 κ τ)) (width (DataRow 0 k m B))) (code x)
        (slot (turn (flat (width (Header τ)) (width (Planes κ)))) (code c)
          (transport (lanes κ) v)) := by sorry

theorem withRow_grid (c : Header τ) (x : DataRow 0 k m B) (z : Axis 1 1 → ZMod (2^κ)) :
    withRow (κ:=κ) c x (ket (gridCode z)) = ket (code ((c,planes z),x)) := by sorry

theorem signal_zero (κ : ℕ) (c : Header τ) :
    signal (κ:=κ) c 0 = (c,planes (κ:=κ) 0) := by sorry

theorem grid_zero (κ : ℕ) :
    gridCode (g:=1) (r:=1) (κ:=κ) 0 = zeros (gridBits 1 1 κ) := by sorry

theorem withRow_zero (κ : ℕ) (c : Header τ) (x : DataRow 0 k m B) :
    withRow (κ:=κ) c x (ket (zeros _)) = ket (code (signal (κ:=κ) c 0,x)) := by sorry

def rotate (k m B κ τ : ℕ) (C : Circuit (gridBits 1 1 κ)) : Circuit (rowWidth k m B κ τ) :=
  place (flat (width (Signals 1 κ τ)) (width (DataRow 0 k m B)))
    (beside (width (Header τ)) (relabel (lanes κ) C))

theorem rotate_length (k m B κ τ : ℕ) (C : Circuit (gridBits 1 1 κ)) :
    (rotate k m B κ τ C).length = C.length := by sorry

theorem rotate_run (C : Circuit (gridBits 1 1 κ)) (c : Header τ) (x : DataRow 0 k m B)
    (v : Space (gridBits 1 1 κ)) :
    run (rotate k m B κ τ C) (withRow (κ:=κ) c x v) = withRow (κ:=κ) c x (run C v) := by sorry

theorem vacuum (k m B τ u : ℕ) (hu : 2 ≤ u) :
    ∃ C : Circuit (rowWidth k m B (2*u) τ), C.length ≤ prepPrice u 1 1 ∧
      ∀ (c : Header τ) (x : DataRow 0 k m B),
      ‖run C (ket (code (signal (κ:=2*u) c 0,x))) - withRow (κ:=2*u) c x (bank (2*u) 1 1)‖ ≤
        prepError u 1 1 := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Finite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A gate list on the original pair of words and the finite oscillator grid -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

open DigitalPulse SmallCycleControl DigitalPulse.Arithmetic

def pulseLimit (K k l g r L c D : ℕ) (a A σ F B : ℝ) (s E : ℕ) :=
  let A' := quality A a c
  let d := a + (degree c:ℝ) + 2
  let τ := clockDepth a A' L c
  let b := capacity r L c
  let n := ⌈guardedCost (K+b^2) (Price r b (repeats L (degree c)) τ τ
    (directCharge F B s E b σ (A'+1) d L))⌉₊
  perPulse K k l g r L c D (2*τ) τ n

theorem perPulse_mono {n m : ℕ} (h : n ≤ m) :
    perPulse K k l g r L c D κ τ n ≤ perPulse K k l g r L c D κ τ m := by sorry

variable {σ : ℝ}

theorem finite_schedule (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power c:ℝ) ≤ a) :
    let A' := quality A a c
    let d := a + (degree c:ℝ) + 2
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K D L g r : ℕ) [NeZero r] (hL : 240 ≤ L)
        (hg : g = Moments.groupCount K (bits L c D))
        (hr : r = Moments.groupSize K (bits L c D)),
      80*(a+1)+1 ≤ (L:ℝ) → (D:ℝ) ≤ Real.exp (a*L) →
      Real.exp (A'+1+4*(a+1)) ≤ L → 6*((A'+1+2+4*d+2)/Real.log 2 + 4) ≤ (L:ℝ) →
      ∀ (C : ℝ), 128*(a+1) ≤ C →
      ∀ (k l h : ℕ), k ≤ K → l ≤ K → h ≤ cap L c →
      ∀ (dual grid : Bool) (p : ℕ → PulseChoice) (t : ℕ → ℝ),
      (∀ i < h, |t i| ≤ duration L c) →
      finiteWordInput.{u} hg hr k l a A C h (pulseLimit K k l g r L c D a A σ F B s E)
        dual grid p t := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A local coordinate basis and its exact adjoint

The position/momentum choice is common to the pulse. Only the four
physical digits in the selected row receive a transform. All other
finite labels use the same unitary convention on subsequent pulses.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit PulseCoordinate
open PulseCompact (gridBits gridCode defect)
open PulseRoutePlace (DataRow)
open PulseSlot (Header Signals)
open PulseGrid (gridSequence)
open NandCompiler (ket)
open OriginalAlphabet.VacuumGrid (bank prepPrice prepError prepare_bank)
open scoped Classical
variable {k m B κ τ M n u : ℕ}

def order : List (Axis 1 1) := (Finset.univ : Finset (Axis 1 1)).toList

theorem order_length : order.length = 4 := by sorry

def fourier (κ : ℕ) (q : Bool) : Circuit (gridBits 1 1 κ) :=
  if q then gridSequence κ order else []

theorem fourier_cost (κ : ℕ) (q : Bool) :
    (fourier κ q).length ≤ 4*(κ^2+3*κ+2) := by sorry

def localVacuum (κ : ℕ) (q : Bool) := run (fourier κ q) (bank κ 1 1)

def localCost (u : ℕ) := prepPrice u 1 1 + 4*((2*u)^2+3*(2*u)+2)

def Prepared (q : Bool) (C : Circuit (rowWidth k m B (2*u) τ)) : Prop :=
  ∀ (c : Header τ) (x : DataRow 0 k m B),
    ‖run C (ket (code (signal (κ:=2*u) c 0,x))) -
      withRow (κ:=2*u) c x (localVacuum (2*u) q)‖ ≤ prepError u 1 1

theorem prepare (k m B τ u : ℕ) (hu : 2 ≤ u) (q : Bool) :
    ∃ C : Circuit (rowWidth k m B (2*u) τ), C.length ≤ localCost u ∧
      Prepared (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q C := by sorry

def InBasis (P : Circuit n) (h : n ≤ M) (U V : Circuit M) : Prop :=
  ∀ x y : Space n, ‖defect V h x y‖ = ‖defect U h (run P x) (run P y)‖

theorem conjugate (P : Circuit n) (h : n ≤ M) (U : Circuit M) :
    ∃ V : Circuit M, V.length = 2*P.length + U.length ∧ InBasis P h U V := by sorry

theorem return_error (P : Circuit n) (x y : Space n) :
    ‖run (dagger P) y - x‖ = ‖run P x - y‖ := by sorry

theorem unprepare (q : Bool) (P : Circuit (rowWidth k m B (2*u) τ))
    (hp : Prepared (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P)
    (c : Header τ) (x : DataRow 0 k m B) :
    ‖run (dagger P) (withRow (κ:=2*u) c x (localVacuum (2*u) q)) -
      ket (code (signal (κ:=2*u) c 0,x))‖ ≤ prepError u 1 1 := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Evolution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Finite-grid evolution including the time subdivision and every scheduled group -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

open DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
open PaddedPhysical
variable {σ : ℝ}

theorem grid_evolution (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a) :
    let A' := (A+1)+1
    let B' := quality A' a countPower
    let d := a + (degree countPower:ℝ) + 2
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K D L g r : ℕ) (hL : 240 ≤ L)
        (hg : g = Moments.groupCount K (bits L countPower D))
        (hr : r = Moments.groupSize K (bits L countPower D)),
      80*(a+1)+1 ≤ (L:ℝ) → (D:ℝ) ≤ Real.exp (a*L) →
      Real.exp (B'+1+4*(a+1)) ≤ L → 6*((B'+1+2+4*d+2)/Real.log 2 + 4) ≤ (L:ℝ) →
      1 ≤ D → (2*(countPower+4+smallPower A' (a+1)*4))^2 ≤ L →
      ∀ (C : ℝ), 128*(a+1) ≤ C →
      ∀ (k l : ℕ), k ≤ K → l ≤ K →
      ∀ (dual grid : Bool) (y : ℝ), |y| ≤ ((g*r:ℕ):ℝ)/D →
      finiteTrajectory.{u} hg hr k l a A C (pulseLimit K k l g r L countPower D a A' σ F B s E)
        dual grid y := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Preparing and returning the four-axis vacuum on arbitrary row amplitudes

Errors scale with the two-norm of the data amplitudes. There is no factor
from the dimension of the compact data register.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit
open PulseCompact (gridBits defect)
open PulseRoutePlace (DataRow)
open PulseSlot (Header Signals)
open NandCompiler (ket)
open OriginalAlphabet.VacuumGrid (bank prepPrice prepError prepare_bank)
open scoped Classical InnerProductSpace
variable {k m B τ M n u κ : ℕ}

def Aligned (q : Bool) (P : Circuit (rowWidth k m B (2*u) τ)) : Prop :=
  ∃ v : Space (gridBits 1 1 (2*u)), ‖v - localVacuum (2*u) q‖ ≤ prepError u 1 1 ∧
    ∀ (c : Header τ) (x : DataRow 0 k m B),
      run P (ket (code (signal (κ:=2*u) c 0,x))) = withRow (κ:=2*u) c x v

theorem aligned (k m B τ u : ℕ) (hu : 2 ≤ u) (q : Bool) :
    ∃ P : Circuit (rowWidth k m B (2*u) τ), P.length ≤ localCost u ∧
      Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P := by sorry

abbrev Amps (k m B : ℕ) := EuclideanSpace ℂ (DataRow 0 k m B)

def inserted (κ : ℕ) (c : Header τ) (x : Amps k m B) :=
  ∑ i, x i • ket (code (signal (κ:=κ) c 0,i))

def ideal (κ : ℕ) (q : Bool) (c : Header τ) (x : Amps k m B) :=
  ∑ i, x i • withRow (κ:=κ) c i (localVacuum κ q)

theorem orthogonal (c : Header τ) (x : Amps k m B) (z : Space (gridBits 1 1 κ)) :
    ‖∑ i, x i • withRow (κ:=κ) c i z‖ = ‖x‖ * ‖z‖ := by sorry

theorem prepare_amplitudes (q : Bool) (P : Circuit (rowWidth k m B (2*u) τ))
    (hp : Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P) (c : Header τ) (x : Amps k m B) :
    ‖run P (inserted (2*u) c x) - ideal (2*u) q c x‖ ≤ ‖x‖ * prepError u 1 1 := by sorry

theorem return_amplitudes (q : Bool) (P : Circuit (rowWidth k m B (2*u) τ))
    (hp : Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P) (c : Header τ) (x : Amps k m B) :
    ‖run (dagger P) (ideal (2*u) q c x) - inserted (2*u) c x‖ ≤ ‖x‖ * prepError u 1 1 := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Grid Eventually
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The same precision threshold and constants work for the entire range of input sizes -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseGrid
open PaddedPhysical HaarFinalParam HaarDynamics HaarTail
open scoped Classical Real
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

open Filter PulseSlot OriginalAlphabet
universe u
variable {σ : ℝ}

def evolutionFamily (a A σ F B : ℝ) (s E L : ℕ) : Prop :=
  ∀ (K D g r : ℕ)
    (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)),
    (D:ℝ) ≤ Real.exp (a*L) → 1 ≤ D →
    ∀ (C : ℝ), 128*(a+1) ≤ C →
    ∀ (k l : ℕ), k ≤ K → l ≤ K →
    ∀ (dual grid : Bool) (y : ℝ), |y| ≤ ((g*r:ℕ):ℝ)/D →
    finiteTrajectory.{u} hg hr k l a A C
      (pulseLimit K k l g r L countPower D a ((A+1)+1) σ F B s E) dual grid y

theorem uniform_evolution (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ evolutionThreshold a A, evolutionFamily.{u} a A σ F B s E L := by sorry

theorem eventually_evolution (hσ : Rank.omega < σ) (hA : 0 < A)
    (ha : (power countPower:ℝ) ≤ a) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ᶠ L in atTop, evolutionFamily.{u} a A σ F B s E L := by sorry

theorem alphabet_evolution (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    let a := growth C
    let A' := A+1+1+1
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ alphabetThreshold A C,
        designThreshold fixedLibrary (A+1+1) C ≤ L ∧
        ∀ (K D g r : ℕ)
          (hg : g = Moments.groupCount K (bits L countPower D))
          (hr : r = Moments.groupSize K (bits L countPower D)),
          (D:ℝ) ≤ Real.exp (C*L) → 1 ≤ D →
          ∀ (k l : ℕ), k ≤ K → l ≤ K →
          ∀ (dual grid : Bool) (y : ℝ), |y| ≤ ((g*r:ℕ):ℝ)/D →
          finiteTrajectory.{u} hg hr k l a A' (designCoefficient a)
            (pulseLimit K k l g r L countPower D a ((A'+1)+1) σ F B s E) dual grid y := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Time Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The retained time is a physical register of the circuit, including all its low bits -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model Control PulseGrid PulseCompact
open GridFlagAux (turn)
open ShuffleLift (slot slot_block)
open scoped Classical Real
variable {E : Type} [NormedAddCommGroup E] {p n N B : ℕ} {δ : ℝ}

def input (f : E → Space n) (x : Bits p → E) :=
  PulseCompact.join id (fun t => f (x t))

theorem split_input (f : E → Space n) (x : Bits p → E) (hw : n ≤ N) (t : Bits p) :
    split (front p N) (ReachPad (Nat.add_le_add_left hw p) (input f x)) t =
      ReachPad hw (f (x t)) := by sorry

theorem fixed_digits (p : ℕ) (f : E → Space n) (T : ℝ → E → E)
    (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (hδ : 0 ≤ δ)
    (h : ∀ s : ℝ, |s| ≤ 1 → ∃ M, ∃ hw : n ≤ M, ∃ V : Circuit M,
      V.length ≤ B ∧ ∀ v, ‖defect V hw (f v) (f (T s v))‖ ≤ ‖v‖*δ) :
    ∃ M, ∃ hw : n ≤ M, ∃ C : Circuit (p+2+M), C.length ≤ (p+2)*(22*B) ∧
      ∀ (u : Bits (p+2)) (v : E) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (f v) →
      ‖split (front (p+2) M) (run C ψ) u - ReachPad hw (f (T (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by sorry

theorem coherent {q : ℕ} (f : E → Space n) (hw : n ≤ N) (C : Circuit (q+N))
    (x y : Bits q → E) (hδ : 0 ≤ δ)
    (he : ∀ (u : Bits q) (ψ : Space (q+N)),
      split (front q N) ψ u = ReachPad hw (f (x u)) →
      ‖split (front q N) (run C ψ) u - ReachPad hw (f (y u))‖ ≤ ‖x u‖ * δ) :
    ‖defect C (Nat.add_le_add_left hw q) (input f x) (input f y)‖ ≤
      √(∑ u, ‖x u‖^2) * δ := by sorry

theorem coherent_reference {I : Type*} {q : ℕ} (f : E → Space n) (hw : n ≤ N)
    (C : Circuit (q+N)) (x y : I → Bits q → E) (hδ : 0 ≤ δ)
    (hx : HasSum (fun i => ∑ u, ‖x i u‖^2) 1)
    (he : ∀ i (u : Bits q) (ψ : Space (q+N)),
      split (front q N) ψ u = ReachPad hw (f (x i u)) →
      ‖split (front q N) (run C ψ) u - ReachPad hw (f (y i u))‖ ≤ ‖x i u‖ * δ) :
    let e := fun i => ‖defect C (Nat.add_le_add_left hw q) (input f (x i)) (input f (y i))‖^2
    Summable e ∧ √(∑' i, e i) ≤ δ := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Sparse Place Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Returning to sparse occupation digits after a digital group operation

The local Fourier switch and Gaussian preparation are both inside the
selection control. The two adjoints return to a single common digit
convention for all pulses. Only the compressed table is exposed outside.
-/
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 245000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit
open PulseCompact (totalWidth defect)
open PulseSlot (Header)
open OriginalAlphabet.VacuumGrid (prepError)
open scoped Classical
variable {k l p K h m b τ M N n u T : ℕ}

def groupCost (k m K b u τ r : ℕ) := 2*localCost u + (localPrice k m K b (2*u) τ + r)

def Local (k m : ℕ) (hb : 2 ≤ b) (q : Bool)
    (h : totalWidth K 1 b (2*u) τ ≤ N) (U : Circuit N)
    (e : rowWidth k m (b^2) (2*u) τ ≤ M) (W : Circuit M) : Prop :=
  ∃ P : Circuit (rowWidth k m (b^2) (2*u) τ), ∃ V : Circuit M,
    Aligned (k:=k) (m:=m) (B:=b^2) (τ:=τ) (u:=u) q P ∧ InBasis P e V W ∧
    PulseSlot.faithful (k:=k) (m:=m) (w:=0) (by simpa) hb h U e V

theorem local_circuit (k m : ℕ) (hb : 2 ≤ b) (hu : 2 ≤ u) (q : Bool)
    (h : totalWidth K 1 b (2*u) τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m (b^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      W.length ≤ groupCost k m K b u τ U.length ∧ Local k m hb q h U e W := by sorry

theorem lift_error (e : n ≤ M) (V : Circuit M) (v w x y : Space n) :
    ‖defect V e v w‖ ≤ ‖v-x‖ + ‖defect V e x y‖ + ‖y-w‖ := by sorry

theorem vacuum_error {B : ℕ} (q : Bool) (P : Circuit (rowWidth k m B (2*u) τ))
    (hp : Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P)
    (e : rowWidth k m B (2*u) τ ≤ M) (V W : Circuit M) (hw : InBasis P e V W)
    (c : Header τ) (x y : Amps k m B) :
    ‖defect W e (inserted (2*u) c x) (inserted (2*u) c y)‖ ≤
      ‖defect V e (ideal (2*u) q c x) (ideal (2*u) q c y)‖ +
        (‖x‖+‖y‖)*prepError u 1 1 := by sorry

theorem rate_mono (p d h T κ τ : ℕ) {r r' : ℕ} (h₀ : r ≤ r') :
    rate p d h T κ τ r ≤ rate p d h T κ τ r' := by sorry

theorem pulse_first (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h) (hk : k ≤ K)
    (hl : l ≤ K) (hT : 0 < T) (hu : 2 ≤ u) (q : Bool)
    (f : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k (h*K) ((2*T)^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      Local k (h*K) (by omega) q f U e W ∧
      ∃ A, ∃ j : width (Raw p (h*K) k l (2*u) τ) ≤ A, ∃ C : Circuit A,
        C.length ≤ K * rate p (Nat.clog 2 K) h T (2*u) τ
          (groupCost k (h*K) K (2*T) u τ U.length) ∧
        Executes (start (p:=p) (k:=k) (l:=l)) (first K ((2*T)^2)) e W j C := by sorry

theorem pulse_second (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h) (hk : k ≤ K)
    (hl : l ≤ K) (hT : 0 < T) (hu : 2 ≤ u) (q : Bool)
    (f : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth l (h*K) ((2*T)^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      Local l (h*K) (by omega) q f U e W ∧
      ∃ A, ∃ j : width (Raw p (h*K) k l (2*u) τ) ≤ A, ∃ C : Circuit A,
        C.length ≤ K * rate p (Nat.clog 2 K) h T (2*u) τ
          (groupCost l (h*K) K (2*T) u τ U.length) ∧
        Executes (start (p:=p) (k:=k) (l:=l)) (second K ((2*T)^2)) e W j C := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Padded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Padded evolution with the vacuum, the design and all work registers cleaned -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact PulseCoordinate HaarDynamics HaarFinalParam HaarTail
open HaarLoops HaarPulse FockUnitary OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {σ A : ℝ}

theorem padded_evolution (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K D L g r : ℕ) (hg : g = Moments.groupCount K (bits L countPower D))
        (hr : r = Moments.groupSize K (bits L countPower D)),
      evolutionThreshold (growth C) (A+1) ≤ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (C*L) →
      ∀ (k l : ℕ), k ≤ K → l ≤ K → k ≤ g*r*r → l ≤ g*r*r →
      ∀ (dual : Bool) (y : ℝ), |y| ≤ ((g*r:ℕ):ℝ)/D →
      let e := size_eq hg hr
      let P := pulseLimit K k l g r L countPower D (growth C) (A+1+1+1) σ F B s E
      ∃ M, ∃ h : dataSize k l (bits L countPower D) ≤ M, ∃ V : Circuit M,
        V.length ≤ blockPrice k l g r L D P (growth C) A ∧
        ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
          ‖defect V h (data k l e x) (data k l e (target k l g r dual y x))‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Arbitrary scratch strings during a sweep of the sparse table -/
set_option autoImplicit false
set_option maxHeartbeats 670000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model NandCompiler BitCircuit
open PulseRoutePlace (transport transport_ket lift_join padWires Wiring)
variable {m n a b N : ℕ}

def tailBits (h : n+a = N) (x : Bits n) (s : Bits a) : Bits N :=
  join x s ∘ (finCongr h).symm

theorem tail_left (h : n+a = N) (x : Bits n) (s : Bits a) (i : Fin n) :
    tailBits h x s ⟨i.val,by omega⟩ = x i := by sorry

theorem tail_right (h : n+a = N) (x : Bits n) (s : Bits a) (i : Fin a) :
    tailBits h x s ⟨n+i.val,by omega⟩ = s i := by sorry

theorem join_left_at (x : Bits m) (y : Bits n) (i : Fin m) :
    join x y ⟨i.val,by omega⟩ = x i := by sorry

theorem join_right_at (x : Bits m) (y : Bits n) (i : Fin n) :
    join x y ⟨m+i.val,by omega⟩ = y i := by sorry

theorem tail_pair (h : n+a = N) (j : (m+n)+a = m+N) (v : Bits m) (x : Bits n) (s : Bits a) :
    tailBits j (join v x) s = join v (tailBits h x s) := by sorry

theorem tail_transport (e : Fin n ≃ Fin m) (h : n+a = N) (x : Bits n) (s : Bits a) :
    transport (padWires e a h rfl) (ket (tailBits h x s)) =
      ket (join (x ∘ e.symm) s) := by sorry

theorem tail_wiring {X A B : Type} [Encoding A] [Encoding B] {f : X → A} {g : X → B}
    (w : Wiring f g) (h : width B + a = N) (x : X) (s : Bits a) :
    transport (padWires w.wires a h rfl) (ket (tailBits h (code (g x)) s)) =
      ket (join (code (f x)) s) := by sorry

theorem tail_surj (h : n+a = N) (v : Bits N) :
    ∃ x : Bits n, ∃ s : Bits a, tailBits h x s = v := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Original
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Original binary words at a specified real time, with every workspace charged -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact PulseCoordinate HaarDynamics HaarFinalParam HaarTail
open HaarLoops HaarPulse FockUnitary OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {σ A C : ℝ} {K k l g r j D L : ℕ}

def originalThreshold (A C : ℝ) := max (alphabetThreshold A C) ((2*bill A (growth C))^2)

def originalPrice (K k l g r L D : ℕ) (A C σ F B : ℝ) (s E : ℕ) :=
  let a := growth C
  let P := pulseLimit K k l g r L countPower D a (A+1+1+1+1+1) σ F B s E
  restrictedPrice k l g r L D P a A

def specific (k l j D : ℕ) (dual : Bool) (x : ℝ) (price : ℕ) (δ : ℝ) : Prop :=
  ∃ M, ∃ h : rawBits k l j ≤ M, ∃ V : Circuit M, V.length ≤ price ∧
    ∀ v : HaarPair.Space k l j D, ‖v‖ = 1 →
      ‖defect V h (raw k l j v.val)
        (raw k l j (QueryPrecision.evolution (interaction k l j D dual) D x v).val)‖ ≤ δ

theorem original_circuits (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ originalThreshold A C, ∀ (K D g r : ℕ),
        g = Moments.groupCount K (bits L countPower D) →
        r = Moments.groupSize K (bits L countPower D) →
        (D:ℝ) ≤ Real.exp (C*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (x : ℝ), |x| ≤ 1 →
          specific k l j D dual x (originalPrice K k l g r L D A C σ F B s E) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact row action without any assumption on the incoming auxiliary wires -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model NandCompiler BitCircuit
open PulseRoutePlace (transport padWires rowWiring common tail_eq Full Front Idle
  Sliced label idle slice)
open Control (flat)
open GridFlagAux (turn)
open ShuffleLift (slot)
open scoped Classical
variable {m M : ℕ}
variable {E S V A R : Type} [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

abbrev Live (E S V A R : Type) (m : ℕ) := Full (Flags E m) S V A R m

def emit (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m) :
    Space M →ₗᵢ[ℂ] Space (common (Flags E m) S V A R m M) :=
  let r := rowWiring (Flags E m) S V A R t
  let a := width (Front (Flags E m) S t)
  let b := width (Idle V A R t)
  let W := padWires r.wires (M-width (S × R)) (tail_eq (Flags E m) S V A R t h)
    (rfl : width (Live E S V A R m) + _ = _)
  (transport W).toLinearIsometry.comp
    ((slot (turn (flat a (b+M))) (code (label t v.1.1 v.1.2))).comp
      (slot (turn (flat b M)) (code (idle t v.2))))

theorem emit_apply (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m) (x : Space M) :
    emit t h v x = transport (padWires (rowWiring (Flags E m) S V A R t).wires
      (M-width (S × R)) (tail_eq (Flags E m) S V A R t h) rfl)
      (slot (turn (flat (width (Front (Flags E m) S t)) (width (Idle V A R t)+M)))
        (code (label t v.1.1 v.1.2))
        (slot (turn (flat (width (Idle V A R t)) M)) (code (idle t v.2)) x)) := by sorry

def portBits (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (s : Bits (M-width (S × R))) := tailBits (Nat.add_sub_of_le h) (code (v.1.2 t,v.2.2.2 t)) s

theorem tail_code {L J : Type} [Encoding L] [Encoding J] {a N : ℕ} (h : width J+a = N)
    (j : width (L × J)+a = width L+N) (x : L) (y : J) (s : Bits a) :
    Control.pack (turn (flat (width L) N)) (code x) (tailBits h (code y) s) =
      tailBits j (code (x,y)) s := by sorry

theorem emit_port (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (s : Bits (M-width (S × R))) :
    emit t h v (ket (portBits t h v s)) = ket (join (code v) s) := by sorry

theorem emit_run (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D) (x : Space M) :
    run (atSlot E S V A R t h D) (emit t h v x) =
      emit t h v (if v.1.1.1 t then run U x else x) := by sorry

theorem dirty_run (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D) (s : Bits (M-width (S × R))) :
    run (atSlot E S V A R t h D) (ket (join (code v) s)) =
      if v.1.1.1 t then emit t h v (run U (ket (portBits t h v s))) else ket (join (code v) s) := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Original Alphabet Time Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Time addition and the amplitude estimate for each physical controlled circuit -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model PulseGrid PulseCompact PulseSlot VacuumGrid NormedSpace
open scoped Classical Real
variable {k l j d p M L B : ℕ} {A C δ : ℝ}

abbrev State (k l j d : ℕ) := HaarPair.Space k l j d
def data (v : State k l j d) := raw k l j v.val

def evolution (k l j d : ℕ) (dual : Bool) (x : ℝ) :=
  QueryPrecision.evolution (interaction k l j d dual) d x

theorem evolution_zero (dual : Bool) (x : State k l j d) :
    evolution k l j d dual 0 x = x := by sorry

theorem pulse_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) (s t : ℝ) (v : E) :
    QueryFlow.pulse X (s+t) v = QueryFlow.pulse X s (QueryFlow.pulse X t v) := by sorry

theorem evolution_add (dual : Bool) (s t : ℝ) (x : State k l j d) :
    evolution k l j d dual (s+t) x =
      evolution k l j d dual s (evolution k l j d dual t x) := by sorry

theorem evolution_norm (dual : Bool) (t : ℝ) (x : State k l j d) :
    ‖evolution k l j d dual t x‖ = ‖x‖ := by sorry

theorem evolution_raw (dual : Bool) (t : ℝ) (v : State k l j d) :
    data (evolution k l j d dual t v) =
      raw k l j (QueryPrecision.evolution (fullHamiltonian k l j dual) d t v.val) := by sorry

theorem data_distance (v u : State k l j d) : ‖data v - data u‖ = ‖v-u‖ := by sorry

theorem arbitrary_norm (dual : Bool) (t : ℝ) (V : Circuit M) (hw : rawBits k l j ≤ M)
    (h : ∀ v : State k l j d, ‖v‖ = 1 →
      ‖defect V hw (data v) (data (evolution k l j d dual t v))‖ ≤ δ)
    (v : State k l j d) :
    ‖defect V hw (data v) (data (evolution k l j d dual t v))‖ ≤ ‖v‖ * δ := by sorry

theorem simultaneous (p : ℕ) (dual : Bool) (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |t| ≤ 1 → specific k l j d dual t B δ) :
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M), V.length ≤ (p+2)*(22*B) ∧
      ∀ (u : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (data v) →
      ‖split (front (p+2) M) (run V ψ) u -
        ReachPad hw (data (evolution k l j d dual (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Sparse Place Hold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single marked slot can only change its own row and the shared scratch -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model NandCompiler BitCircuit
open PulseRoutePlace (label idle without)
open scoped Classical
variable {m M : ℕ}
variable {E S V A R : Type} [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

def replace (t : Fin m) (v : Live E S V A R m) (p : S × R) : Live E S V A R m :=
  ((v.1.1,Function.update v.1.2 t p.1),v.2.1,v.2.2.1,Function.update v.2.2.2 t p.2)

theorem other_update {X : Type} (t : Fin m) (f : Fin m → X) (x : X) :
    without t (Function.update f t x) = without t f := by sorry

theorem replace_emit (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (p : S × R) (x : Space M) : emit t h (replace t v p) x = emit t h v x := by sorry

omit [Encoding E] [Encoding V] [Encoding A] in
theorem replace_port (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (p : S × R) (s : Bits (M-width (S × R))) :
    portBits t h (replace t v p) s = tailBits (Nat.add_sub_of_le h) (code p) s := by sorry

theorem emit_word (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (p : S × R) (s : Bits (M-width (S × R))) :
    emit t h v (ket (tailBits (Nat.add_sub_of_le h) (code p) s)) =
      ket (join (code (replace t v p)) s) := by sorry

def frozen (t : Fin m) (v : Live E S V A R m) :=
  (v.1.1,v.2.1,v.2.2.1,v.1.2 t,v.2.2.2 t)

omit [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R] in
theorem frozen_replace (t j : Fin m) (v : Live E S V A R m) (z : S × R) (hne : t ≠ j) :
    frozen t (replace j v z) = frozen t v := by sorry

theorem complete (X : Type) [Encoding X] [Fintype X] (h : Fintype.card X = 2^width X) :
    Function.Surjective (fun x : X => code x) := by sorry

theorem full_row (k m B κ τ : ℕ) :
    Function.Surjective (fun x : PulseSlot.Signals 1 κ τ × PulseRoutePlace.DataRow 0 k m B =>
      code x) := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Original Alphabet Time Retained
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single query circuit, on arbitrary superpositions of all retained times

The error is the norm in the complete physical workspace. A reference can
have any dimension. For a nonzero amplitude, the time word is the fixed
floor quantization of the requested real time. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model PulseGrid PulseCompact PulseSlot VacuumGrid
open scoped Classical Real
universe u
variable {k l j d p M L B : ℕ} {A C δ : ℝ}

theorem adjust_time (hj : j ≤ d) (hd : 1 ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hD : (d:ℝ) ≤ Real.exp (C*L)) (A : ℝ) (hw : rawBits k l j ≤ M)
    (u : Bits (timePrecision L A C+2)) (v : State k l j d) (x : ℝ)
    (hx : v ≠ 0 → |x| ≤ 1 ∧ bits (timePrecision L A C) x = u)
    (z : Space M)
    (hz : ‖z - ReachPad hw (data (evolution k l j d dual (value (timePrecision L A C) u) v))‖ ≤
      ‖v‖ * Real.exp (-(A+1)*L)) :
    ‖z - ReachPad hw (data (evolution k l j d dual x v))‖ ≤ ‖v‖ * Real.exp (-A*L) := by sorry

def correct (k l j d L : ℕ) (A C : ℝ) (dual : Bool) (hw : rawBits k l j ≤ M)
    (V : Circuit (timePrecision L A C+2+M)) : Prop :=
  let p := timePrecision L A C
  let W := State k l j d
  ∀ (I : Type u) (x : I → Bits (p+2) → ℝ) (v : I → Bits (p+2) → W),
    (∀ i b, v i b ≠ 0 → |x i b| ≤ 1 ∧ bits p (x i b) = b) →
    HasSum (fun i => ∑ b, ‖v i b‖^2) 1 →
    let y := fun i b => evolution k l j d dual (x i b) (v i b)
    let e := fun i => ‖defect V (Nat.add_le_add_left hw (p+2)) (input data (v i))
      (input data (y i))‖^2
    Summable e ∧ √(∑' i, e i) ≤ Real.exp (-A*L)

theorem physical (hj : j ≤ d) (hd : 1 ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hD : (d:ℝ) ≤ Real.exp (C*L)) (hp : coefficient A C ≤ L)
    (h : ∀ t : ℝ, |t| ≤ 1 → specific k l j d dual t B (Real.exp (-(A+1+1)*L))) :
    let p := timePrecision L A C
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      V.length ≤ (p+2)*(22*B) ∧ correct.{u} k l j d L A C dual hw V ∧
      ∀ (b : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
        split (front (p+2) M) ψ b = ReachPad hw (data v) →
        ‖split (front (p+2) M) (run V ψ) b -
          ReachPad hw (data (evolution k l j d dual (value p b) v))‖ ≤
          ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Sparse Place Keep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact normalized matrix entries at a dormant physical slot -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model NandCompiler BitCircuit
open PulseRoutePlace (common)
open scoped Classical
variable {m M a : ℕ}
variable {E S V A R : Type} [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

section
omit [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

def read (t : Fin m) (v : Live E S V A R m) := (v.1.2 t,v.2.2.2 t)

theorem read_frozen (t : Fin m) {v w : Live E S V A R m} (h : frozen t v = frozen t w) :
    read t v = read t w := by sorry

theorem replace_restore (t : Fin m) (v : Live E S V A R m) (x : S × R) :
    replace t (replace t v x) (read t v) = v := by sorry

theorem replace_distinct (t : Fin m) (v w : Live E S V A R m) (x : S × R)
    (h : frozen t v = frozen t w) :
    replace t v x = replace t w x ↔ v = w := by sorry

theorem commute (t j : Fin m) (v : Live E S V A R m) (x y : S × R) (hne : t ≠ j) :
    replace t (replace j v y) x = replace j (replace t v x) y := by sorry

end

omit [Encoding E] [Encoding V] [Encoding A] in
theorem port_unchanged (t j : Fin m) (e : width (S × R) ≤ M) (v : Live E S V A R m)
    (x : S × R) (s : Bits (M-width (S × R))) (hne : t ≠ j) :
    portBits j e (replace t v x) s = portBits j e v s := by sorry

theorem complete_port (hc : Function.Surjective (fun x : S × R => code x))
    (e : width (S × R) ≤ M) (z : Bits M) :
    ∃ x : S × R, ∃ s : Bits (M-width (S × R)), tailBits (Nat.add_sub_of_le e) (code x) s = z := by sorry

theorem joined_eq {X : Type} [Encoding X] (v w : X) (s u : Bits a) :
    join (code v) s = join (code w) u ↔ s = u ∧ v = w := by sorry

theorem idle_kernel (t : Fin m) (v w : Live E S V A R m) (s u : Bits a) (x : S × R) :
    ket (join (code v) s) (join (code w) u) =
      if frozen t v = frozen t w then
        ket (join (code (replace t v x)) s) (join (code (replace t w x)) u) else 0 := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Original Alphabet Time Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Proposition 7.1, the physical two-word circuit with a common retained time

All control bits are physical wires. The gate count includes the factor
22 for each control, with every fixed-time subroutine called at most once
per digit. The ideal evolution is the full swap or contraction sum, on
the two specified word-width subspaces. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model PulseGrid PulseCompact PulseSlot VacuumGrid
open PaddedPhysical (countPower)
open scoped Classical Real
universe u
variable {k l j d p M L B : ℕ} {A C σ : ℝ}

def threshold (A C : ℝ) := max (coefficient A C) (originalThreshold (A+1+1) C)

def price (K k l g r L d : ℕ) (A C σ F B : ℝ) (s E : ℕ) :=
  (timePrecision L A C+2)*(22*originalPrice K k l g r L d (A+1+1) C σ F B s E)

theorem charged (hL : 1 ≤ L) (K k l g r d : ℕ) (A C σ F B : ℝ) (s E : ℕ) :
    price K k l g r L d A C σ F B s E ≤
      coefficient A C * L * (22*originalPrice K k l g r L d (A+1+1) C σ F B s E) := by sorry

theorem circuit (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ threshold A C, ∀ (K d g r : ℕ),
        g = Moments.groupCount K (HaarFinalParam.bits L countPower d) →
        r = Moments.groupSize K (HaarFinalParam.bits L countPower d) →
        (d:ℝ) ≤ Real.exp (C*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ d →
        ∀ dual : Bool, let p := timePrecision L A C
        ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
          V.length ≤ price K k l g r L d A C σ F B s E ∧
          correct.{u} k l j d L A C dual hw V ∧
          ∀ (b : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
            split (front (p+2) M) ψ b = ReachPad hw (data v) →
            ‖split (front (p+2) M) (run V ψ) b - ReachPad hw
              (raw k l j (QueryPrecision.evolution (fullHamiltonian k l j dual) d (value p b) v.val))‖ ≤
              ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Sparse Place Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# No phase or amplitude dependence on an unselected row in the entire sweep

On the inactive sector the full matrix is the identity on this row
tensored with a common matrix on everything else. The scratch input
and output are arbitrary, and no cleanup promise for the local gate
is required. The other rows may be selected in superposition.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model NandCompiler BitCircuit
open PulseRoutePlace (common)
open scoped Classical
variable {m M n : ℕ}
variable {E S V A R : Type} [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

def Isolated (t : Fin m) (_h : width (S × R) ≤ M) (x : S × R)
    (C : Circuit (common (Flags E m) S V A R m M)) : Prop :=
  ∀ (v w : Live E S V A R m) (s u : Bits (M-width (S × R))), v.1.1.1 t = false →
    run C (ket (join (code v) s)) (join (code w) u) =
      if frozen t v = frozen t w then
        run C (ket (join (code (replace t v x)) s)) (join (code (replace t w x)) u) else 0

theorem coordinate_sum {I : Type} [Fintype I] (z : I → Space n) (v : Bits n) :
    (∑ i, z i) v = ∑ i, z i v := by sorry

theorem isolated_branch (hc : Function.Surjective (fun x : S × R => code x))
    (t j : Fin m) (hne : t ≠ j) (h : width (S × R) ≤ M) (x : S × R)
    (C : Circuit (common (Flags E m) S V A R m M))
    (hi : Isolated (E:=E) (V:=V) (A:=A) t h x C)
    (v w : Live E S V A R m) (u : Bits (M-width (S × R))) (ho : v.1.1.1 t = false)
    (z : Space M) :
    run C (emit j h v z) (join (code w) u) =
      if frozen t v = frozen t w then
        run C (emit j h (replace t v x) z) (join (code (replace t w x)) u) else 0 := by sorry

theorem isolated (hc : Function.Surjective (fun x : S × R => code x))
    (t : Fin m) (h : width (S × R) ≤ M) (x : S × R)
    (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D) (ts : List (Fin m)) :
    Isolated (E:=E) (V:=V) (A:=A) t h x (sweep E S V A R h D ts) := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read a two's-complement time register in place. Its sign is
used twice so that all fixed angles stay in the closed unit interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.PulseSlot.Signed
open Model Control ElementaryFixed BitCircuit OriginalAlphabet.Retained
variable {p : ℕ} {x : ℝ}

def addresses (p : ℕ) : Fin (p+1+2) → Fin (2*p+4) :=
  Fin.append (fun i : Fin (p+1) => ⟨i.val,by omega⟩) (fun _ : Fin 2 => Fin.last (2*p+3))

def weights (p : ℕ) : Fin (p+1+2) → ℝ :=
  Fin.append (fun i : Fin (p+1) => (2:ℝ)^i.val / 2^p) (fun _ : Fin 2 => -1)

theorem bounded (p : ℕ) (i : Fin (p+1+2)) : |weights p i| ≤ 1 := by sorry

def decode (p : ℕ) (b : Bits (2*p+4)) :=
  ∑ i, if b (addresses p i) then weights p i else 0

theorem decode_code (w : W p) :
    decode p (code w) =
      (((w.setWidth (p+1)).toNat:ℝ) / 2^p) - if w.msb then 2 else 0 := by sorry

theorem decode_quant (p : ℕ) (hx : |x| ≤ 1) :
    decode p (code (quant p x)) = QueryPrecision.time p x := by sorry

theorem quant_exact (w : W p) : quant p (val w) = w := by sorry

theorem decode_fixed (w : W p) (hw : |val w| ≤ 1) :
    decode p (code w) = val w := by sorry

end FourierSchur.PulseSlot.Signed

end
end

-- Pulse Sparse Place Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Dormant four-axis blocks throughout a real hK-slot circuit -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model NandCompiler BitCircuit
open PulseRoutePlace (Meta DataRow)
open PulseSlot (Signals)
open PulseSparse (frame)
open PulseRoute (slots)
open scoped Classical
variable {p k l m B κ τ M K : ℕ}

theorem program_isolated (p l : ℕ) (h : rowWidth k m B κ τ ≤ M)
    (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (x : Signals 1 κ τ × DataRow 0 k m B) :
    Isolated (E:=Context p m τ) (V:=Spare p l) (A:=Meta p 0 k m)
      t h x (program p l h D) := by sorry

theorem inactive_entry (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (x : Signals 1 κ τ × DataRow 0 k m B) (v w : Register p m k l B κ τ)
    (s u : Bits (M-rowWidth k m B κ τ)) (ho : v.1.1.1 t = false) :
    run (program p l h D) (ket (join (code v) s)) (join (code w) u) =
      if frozen t v = frozen t w then
        run (program p l h D) (ket (join (code (replace t v x)) s))
          (join (code (replace t w x)) u) else 0 := by sorry

theorem unequal {E S V A R X : Type} (t : Fin m) (v w : Live E S V A R m)
    (g : S → X) (h : g (v.1.2 t) ≠ g (w.1.2 t)) : frozen t v ≠ frozen t w := by sorry

theorem no_leak (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (v w : Register p m k l B κ τ) (s u : Bits (M-rowWidth k m B κ τ))
    (ho : v.1.1.1 t = false) (hne : recover (v.1.2 t) ≠ recover (w.1.2 t)) :
    run (program p l h D) (ket (join (code v) s)) (join (code w) u) = 0 := by sorry

theorem first_no_leak (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (i : Input p m k l κ τ) (w : Register p m k l B κ τ) (u : Bits (M-rowWidth k m B κ τ))
    (ho : slots (frame K i.2) t = none)
    (hne : recover ((first K B i).1.2 t) ≠ recover (w.1.2 t)) :
    run (program p l h D) (padded M (first K B i)) (join (code w) u) = 0 := by sorry

theorem second_no_leak (K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (i : Input p m k l κ τ) (w : Register p m l k B κ τ) (u : Bits (M-rowWidth l m B κ τ))
    (ho : slots (frame K i.2) t = none)
    (hne : recover ((second K B i).1.2 t) ≠ recover (w.1.2 t)) :
    run (program p k h D) (padded M (second K B i)) (join (code w) u) = 0 := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Signed Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Controls can occur repeatedly. Each occurrence uses one promoted
circuit, also when two occurrences read the same physical wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Signed
open Model Control ElementaryFixed BitCircuit OriginalAlphabet OriginalAlphabet.Retained
open PulseGrid PulseCompact OriginalAlphabet.VacuumGrid
open scoped Classical Real
variable {p q n M B k l j d : ℕ} {δ : ℝ}

theorem read_list (a : Fin q → Fin p) (V : Fin q → Circuit M)
    (hV : ∀ i, (V i).length ≤ B) (is : List (Fin q)) :
    ∃ C : Circuit (p+M), C.length ≤ is.length * (22*B) ∧
      ∀ ψ t, split (front p M) (run C ψ) t =
        run (selected V (t ∘ a) is) (split (front p M) ψ t) := by sorry

theorem signed_controls (p : ℕ) (dual : Bool) (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |t| ≤ 1 → specific k l j d dual t B δ) :
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ C : Circuit (2*p+4+M), C.length ≤ (p+3)*(22*B) ∧
      ∀ (u : Bits (2*p+4)) (v : State k l j d) (ψ : Space (2*p+4+M)),
      split (front (2*p+4) M) ψ u = ReachPad hw (data v) →
      ‖split (front (2*p+4) M) (run C ψ) u -
        ReachPad hw (data (evolution k l j d dual (decode p u) v))‖ ≤
        ‖v‖ * (((p+3:ℕ):ℝ)*δ) := by sorry

end FourierSchur.PulseSlot.Signed

end
end

-- Pulse Sparse Bridge Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Matrix of an ordered sweep of physical rows

The auxiliary bits are propagated, not reset between calls. The transfer
matrix depends only on the active input/output pairs, in their actual
order, with the common gate U. Vacant rows have no matrix factor.
-/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit
open PulseSparsePlace (Live tailBits replace read)
open scoped Classical
variable {E S V A R : Type} {m M : ℕ}

def untouched (v : Live E S V A R m) := (v.1.1,v.2.1,v.2.2.1)

def Fits (ts : List (Fin m)) (v w : Live E S V A R m) : Prop :=
  untouched v = untouched w ∧ ∀ i, (i ∉ ts ∨ v.1.1.1 i = false) → read i v = read i w

def trace (v w : Live E S V A R m) (ts : List (Fin m)) :=
  ts.filterMap fun t => if v.1.1.1 t then some (read t v,read t w) else none

theorem trace_nil (v w : Live E S V A R m) : trace v w [] = [] := by sorry

theorem trace_cons (t : Fin m) (ts : List (Fin m)) (v w : Live E S V A R m) :
    trace v w (t::ts) =
      if v.1.1.1 t then (read t v,read t w)::trace v w ts else trace v w ts := by sorry

theorem fits_nil (v w : Live E S V A R m) : Fits [] v w ↔ v = w := by sorry

theorem fits_skip (t : Fin m) (ts : List (Fin m)) (v w : Live E S V A R m)
    (h : v.1.1.1 t = false) : Fits (t::ts) v w ↔ Fits ts v w := by sorry

theorem replace_read (j t : Fin m) (v : Live E S V A R m) (x : S × R) (h : j ≠ t) :
    read j (replace t v x) = read j v := by sorry

theorem trace_replace (t : Fin m) (ts : List (Fin m)) (v w : Live E S V A R m)
    (x : S × R) (hn : t ∉ ts) : trace (replace t v x) w ts = trace v w ts := by sorry

theorem fits_replace (t : Fin m) (ts : List (Fin m)) (v w : Live E S V A R m)
    (x : S × R) (hn : t ∉ ts) (ht : v.1.1.1 t = true) :
    Fits ts (replace t v x) w ↔ x = read t w ∧ Fits (t::ts) v w := by sorry

variable [Encoding S] [Encoding R]

noncomputable def transfer (h : width (S × R) ≤ M) (U : Circuit M) :
    List ((S × R) × (S × R)) → Bits (M-width (S × R)) → Bits (M-width (S × R)) → ℂ
  | [],s,u => if u = s then 1 else 0
  | (v,w)::ts,s,u =>
    ∑ z, run U (ket (tailBits (Nat.add_sub_of_le h) (code v) s))
      (tailBits (Nat.add_sub_of_le h) (code w) z) * transfer h U ts z u

end FourierSchur.PulseSparseBridge

end
end

-- Pulse Slot Signed Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common signed time, read directly in the query representation.
The bit precision in the digital result can be chosen independently of
the error budget. This is useful for slots with a common register size. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.PulseSlot.Signed
open Model Control ElementaryFixed BitCircuit OriginalAlphabet OriginalAlphabet.Retained
open PulseGrid PulseCompact OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower)
open scoped Classical Real
variable {p M B k l j d L : ℕ} {A C σ : ℝ}

def duration (p : ℕ) (b : Bits (2*p+4)) := val (GridFlagAux.bitvec _ b)

theorem duration_code (w : W p) : duration p (code w) = val w := by sorry

theorem decoded (b : Bits (2*p+4)) (h : |duration p b| ≤ 1) :
    decode p b = duration p b := by sorry

theorem digits (hL : 240 ≤ L) (hp : p+3 ≤ L^2) (A : ℝ) :
    ((p+3:ℕ):ℝ)*Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

def query (p k l j d : ℕ) (dual : Bool) (hw : rawBits k l j ≤ M)
    (V : Circuit (2*p+4+M)) (δ : ℝ) : Prop :=
  ∀ (u : Bits (2*p+4)) (v : State k l j d) (ψ : Space (2*p+4+M)),
    (v ≠ 0 → |duration p u| ≤ 1) →
    split (front (2*p+4) M) ψ u = ReachPad hw (data v) →
    ‖split (front (2*p+4) M) (run V ψ) u -
      ReachPad hw (data (evolution k l j d dual (duration p u) v))‖ ≤ ‖v‖ * δ

theorem digital (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ originalThreshold (A+1) C, ∀ p : ℕ, p+3 ≤ L^2 →
      ∀ (K d g r : ℕ),
        g = Moments.groupCount K (HaarFinalParam.bits L countPower d) →
        r = Moments.groupSize K (HaarFinalParam.bits L countPower d) →
        (d:ℝ) ≤ Real.exp (C*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ d →
        ∀ dual : Bool, ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (2*p+4+M),
          V.length ≤ (p+3)*(22*originalPrice K k l g r L d (A+1) C σ F B s E) ∧
          query p k l j d dual hw V (Real.exp (-A*L)) := by sorry

universe u
theorem digital_reference (dual : Bool) (hw : rawBits k l j ≤ M)
    (V : Circuit (2*p+4+M)) {δ : ℝ} (hδ : 0 ≤ δ) (h : query p k l j d dual hw V δ)
    (I : Type u) (v : I → Bits (2*p+4) → State k l j d)
    (hv : ∀ i b, v i b ≠ 0 → |duration p b| ≤ 1)
    (hn : HasSum (fun i => ∑ b, ‖v i b‖^2) 1) :
    let y := fun i b => evolution k l j d dual (duration p b) (v i b)
    let e := fun i => ‖defect V (Nat.add_le_add_left hw (2*p+4))
      (input data (v i)) (input data (y i))‖^2
    Summable e ∧ √(∑' i, e i) ≤ δ := by sorry

end FourierSchur.PulseSlot.Signed

end
end

-- Pulse Sparse Bridge Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Eliminating the live row from a matrix element, retaining all work bits -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit
open PulseSparsePlace (Live tailBits replace read emit emit_word portBits coordinate_sum)
open PulseRoutePlace (common)
open scoped Classical
variable {E S V A R X : Type} {m M n : ℕ}
variable [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R] [Encoding X]

theorem tail_bijective (hc : Function.Surjective (fun x : X => code x))
    (h : width X+n = M) : Function.Bijective
      (fun i : X × Bits n => tailBits h (code i.1) i.2) := by sorry

theorem tail_sum [Fintype X] (hc : Function.Surjective (fun x : X => code x))
    (h : width X+n = M) (f : Bits M → ℂ) :
    ∑ z, f z = ∑ x : X, ∑ s : Bits n, f (tailBits h (code x) s) := by sorry

variable [Fintype (S × R)]

theorem emit_sum (hc : Function.Surjective (fun x : S × R => code x))
    (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (C : Circuit (common (PulseSparsePlace.Flags E m) S V A R m M))
    (y : Bits (common (PulseSparsePlace.Flags E m) S V A R m M)) (z : Space M) :
    run C (emit t h v z) y =
      ∑ x : S × R, ∑ s : Bits (M-width (S × R)),
        z (tailBits (Nat.add_sub_of_le h) (code x) s) *
        run C (ket (join (code (replace t v x)) s)) y := by sorry

theorem reduce_active (hc : Function.Surjective (fun x : S × R => code x))
    (t : Fin m) (ts : List (Fin m)) (hn : t ∉ ts) (h : width (S × R) ≤ M)
    (U : Circuit M) (C : Circuit (common (PulseSparsePlace.Flags E m) S V A R m M))
    (v w : Live E S V A R m) (ht : v.1.1.1 t = true)
    (s u : Bits (M-width (S × R)))
    (ih : ∀ (v' : Live E S V A R m) (s' : Bits (M-width (S × R))),
      run C (ket (join (code v') s')) (join (code w) u) =
      if Fits ts v' w then transfer h U (trace v' w ts) s' u else 0) :
    run C (emit t h v (run U (ket (portBits t h v s)))) (join (code w) u) =
      if Fits (t::ts) v w then transfer h U (trace v w (t::ts)) s u else 0 := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Pulse Sparse Bridge Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact contraction of arbitrary work paths in the physical sparse program -/
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 5900
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit
open PulseSparsePlace (Live Controls Register rowWidth sweep atSlot program)
open PulseRoutePlace (common DataRow)
open PulseSlot (Signals)
open scoped Classical
variable {E S V A R : Type} {m M n p k l B κ τ : ℕ}
variable [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

theorem sweep_entry [Fintype (S × R)] (hc : Function.Surjective (fun x : S × R => code x))
    (h : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D)
    (ts : List (Fin m)) (hn : ts.Nodup) (v w : Live E S V A R m)
    (s u : Bits (M-width (S × R))) :
    run (sweep E S V A R h D ts) (ket (join (code v) s)) (join (code w) u) =
      if Fits ts v w then transfer h U (trace v w ts) s u else 0 := by sorry

def Agree (v w : Live E S V A R m) : Prop :=
  untouched v = untouched w ∧ ∀ t, v.1.1.1 t = false → PulseSparsePlace.read t v = PulseSparsePlace.read t w

omit [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R] in
theorem fits_all (v w : Live E S V A R m) : Fits (List.finRange m) v w ↔ Agree v w := by sorry

theorem program_entry (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (v w : Register p m k l B κ τ)
    (s u : Bits (M-rowWidth k m B κ τ)) :
    run (program p l h D) (ket (join (code v) s)) (join (code w) u) =
      if Agree v w then transfer h U (trace v w (List.finRange m)) s u else 0 := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Pulse Sparse Bridge Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From norm comparison to the complex matrix of the actual compressed pulse -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit
open PulseSparsePlace (Matches SameError state basis_matches)
open PulseCompact (defect)
open scoped Classical InnerProductSpace
variable {X L R : Type} [Encoding L] [Encoding R] {x : X → L} {y : X → R}
variable {n m N M : ℕ}

def coeff (h : n ≤ N) (U : Circuit N) (x y : Space n) :=
  ⟪ReachPad h y,run U (ReachPad h x)⟫_ℂ

theorem defect_square (h : n ≤ N) (U : Circuit N) (x y : Space n) :
    ‖defect U h x y‖^2 = ‖y‖^2 - 2 * (coeff h U x y).re + ‖x‖^2 := by sorry

theorem scaled {u : Space (width L)} {v : Space (width R)}
    (h : Matches x y u v) (a : ℂ) : Matches x y (a • u) (a • v) := by sorry

theorem matches_zero (x : X → L) (y : X → R) : Matches x y 0 0 := by sorry

variable {h : width R ≤ M} {e : width L ≤ N} {D : Circuit M} {C : Circuit N}

theorem matches_norm (hc : SameError x y h D e C) {u : Space (width L)} {v : Space (width R)}
    (hm : Matches x y u v) : ‖u‖ = ‖v‖ := by sorry

theorem coeff_re (hc : SameError x y h D e C) {u u' : Space (width L)} {v v' : Space (width R)}
    (hu : Matches x y u v) (hv : Matches x y u' v') :
    (coeff e C u u').re = (coeff h D v v').re := by sorry

theorem coeff_im (h : n ≤ N) (C : Circuit N) (u v : Space n) :
    (coeff h C u (Complex.I • v)).re = (coeff h C u v).im := by sorry

theorem matches_coeff (hc : SameError x y h D e C)
    {u u' : Space (width L)} {v v' : Space (width R)}
    (hu : Matches x y u v) (hv : Matches x y u' v') :
    coeff e C u u' = coeff h D v v' := by sorry

def entry {A : Type} [Encoding A] (h : width A ≤ N) (U : Circuit N) (x y : A) :=
  coeff h U (ket (code x)) (ket (code y))

theorem entry_eq (hc : SameError x y h D e C) (i j : X) :
    entry e C (x i) (x j) = entry h D (y i) (y j) := by sorry

theorem entry_tail {A : Type} [Encoding A] (U : Circuit (width A + n)) (x y : A) :
    entry (Nat.le_add_right (width A) n) U x y =
      run U (ket (join (code x) (zeros n))) (join (code y) (zeros n)) := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Pulse Sparse Bridge Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical matrix and exact conservation outside the occupied set -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (Executes Register rowWidth wired Spare read signal recover recover_signal)
open PulseSparse (Frame opened selected selected_iff key key_inj occupied support domain
  opened_rep visible_ok acquired domain_le mem_support)
open PulseSlot (Header)
open PulseRoute (Source)
variable {X L : Type} [Encoding L] {p m k l K B κ τ M N : ℕ}

def formula (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (v w : Register p m k l B κ τ) : ℂ :=
  if Agree v w then transfer h U (trace v w (List.finRange m)) (zeros _) (zeros _) else 0

theorem compiled {x : X → L} {y : X → Register p m k l B κ τ}
    {h : rowWidth k m B κ τ ≤ M} {U : Circuit M} {e : width L ≤ N} {C : Circuit N}
    (hc : Executes x y h U e C) (i j : X) :
    entry e C (x i) (x j) = formula h U (y i) (y j) := by sorry

theorem agree_of_ne {h : rowWidth k m B κ τ ≤ M} {U : Circuit M}
    {v w : Register p m k l B κ τ} (hn : formula h U v w ≠ 0) :
    Agree v w := by sorry

variable {c d : Header τ} {q r : Frame p (4*κ) m K} {v w : Spare p l} {x y : Source p 0 k}

theorem keys_agree (ha : Agree (wired B c q v x) (wired B d r w y)) (t : Fin m) :
    ((opened q).2.1 t).1 = ((opened r).2.1 t).1 := by sorry

theorem passive_equal (ha : Agree (wired B c q v x) (wired B d r w y))
    (a : Word p) (ho : a ∉ occupied q.q)
    (t : Fin m) (hk : ((opened q).2.1 t).1 = key a) : q.x a = r.x a := by sorry

theorem outside (ha : Agree (wired B c q v x) (wired B d r w y)) :
    ∀ a, a ∉ occupied q.q → q.x a = r.x a := by sorry

theorem growth (ha : Agree (wired B c q v x) (wired B d r w y)) :
    (support r.x).card ≤ (support q.x).card + K := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Pulse Sparse Bridge Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact active addresses in strictly increasing logical order -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (Frame occupied blocked selected opened opened_rep key key_inj selected_iff
  Requests Modes)
open PulseSparsePlace (wired Spare signal read current)
open PulseSlot (Header Signals)
open PulseRoutePlace (DataRow)
open PulseRoute (Source slots slots_iff slots_complete packed)
variable {p m k l K B κ τ u : ℕ}

def addresses (q : Requests p K) := (occupied q).sort (· ≤ ·)

theorem chronological (z : Frame p u m K) (hz : blocked z = false) :
    (List.finRange m).filterMap (slots z) = addresses z.q := by sorry

def subword (m B : ℕ) (a : Word p) (x : Source p 0 k) : DataRow 0 k m B :=
  (PulseRoute.num (k+m) (packed a x).1.card, fun j =>
    if h : (packed a x).1.card ≤ B ∧ j.val < (packed a x).1.card then
      Fin.cast (pow_succ' 2 0).symm ((packed a x).2.2 ⟨j.val,h.2⟩) else 0)

def addressPort (m B : ℕ) (c : Header τ) (z : Modes p (4*κ)) (x : Source p 0 k)
    (a : Word p) : Signals 1 κ τ × DataRow 0 k m B :=
  (signal c (z a),subword m B a x)

theorem read_port (B : ℕ) (c : Header τ) (z : Frame p (4*κ) m K) (v : Spare p l)
    (x : Source p 0 k) (t : Fin m) (a : Word p) (ht : slots z t = some a) :
    read t (wired B c z v x) = addressPort m B c z.x x a := by sorry

theorem trace_ordered (B : ℕ) (c d : Header τ) (z w : Frame p (4*κ) m K)
    (v v' : Spare p l) (x y : Source p 0 k)
    (hz : blocked z = false) (he : slots z = slots w) :
    trace (wired B c z v x) (wired B d w v' y) (List.finRange m) =
      (addresses z.q).map (fun a =>
        (addressPort m B c z.x x a,addressPort m B d w.x y a)) := by sorry

end FourierSchur.PulseSparseBridge

end
end
