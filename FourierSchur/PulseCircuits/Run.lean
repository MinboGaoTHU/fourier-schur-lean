import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress

-- Pulse Slot Run
section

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
      D (2^p) (2*loadCost (Words k l p w) k l p w b κ τ + 2^p*V.length) := by
  intro op T D
  let f := stageLeft (k:=k) (l:=l) (w:=w) b κ τ hg dual y u
  let G := fun j => PulseCompact.groupCost hr hb h U hg j dual y hk hl u
  let c := put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) (p:=p) l e V
  have hc (j : Word p) : (c j).length ≤ V.length :=
    le_of_eq (put_length (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V j)
  exact run_all.{u} f T G (Nat.le_add_right _ _) c hc
    (stepLeft (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy u)
    (inBasisCells κ k l op) (beforeLeft k l p w b κ τ hg dual y u)

theorem runRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) l k p w b κ τ + 2^p*V.length) := by
  intro op T D
  let f := stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y u
  let G := fun j => PulseCompact.groupCost hr hb h U hg j dual y hk hl u
  let c := put (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) (p:=p) k e V
  have hc (j : Word p) : (c j).length ≤ V.length :=
    le_of_eq (put_length (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) k e V j)
  exact run_all.{u} f T G (Nat.le_add_right _ _) c hc
    (stepRight (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy u)
    (inBasisCells κ k l op) (beforeRight k l p w b κ τ hg dual y u)

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Verify
section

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
    first K B x = wired B x.1 (frame K x.2) (x.2.data.1,x.2.data.2.2) x.2.data.2.1 := rfl

theorem second_wired (K B : ℕ) (x : Input p m k l κ τ) :
    second K B x = wired B x.1 (frame K x.2) (x.2.data.1,x.2.data.2.1) x.2.data.2.2 := rfl

theorem current (B : ℕ) (c : Header τ) (q : Frame p (4*κ) m K) (v : Spare p l) (x : Source p 0 k)
    (t : Fin m) (a : Word p) (ht : slots q t = some a) :
    (wired B c q v x).1.1.1 t = true ∧
    (port t (wired B c q v x)).1 = signal c (q.x a) ∧
    (port t (wired B c q v x)).2.1.val = (PulseRoute.packed a x).1.card ∧
    ∀ j : Fin B, ((port t (wired B c q v x)).2.2 j).val =
      if h : (PulseRoute.packed a x).1.card ≤ B ∧ j.val < (PulseRoute.packed a x).1.card then
        ((PulseRoute.packed a x).2.2 ⟨j.val,h.2⟩).val else 0 := by
  obtain ⟨he,hk⟩ := (slots_iff q t a).mp ht
  exact ⟨he,congrArg (signal c) ((PulseSparse.opened_rep q).value t a hk).2,
    PulseRoute.sparse_length _ _ _ _ _ ht,PulseRoute.sparse_body _ _ _ _ ht⟩

theorem joint_rest (c : Header τ) (v : Spare p l) (a : Word p) (s : Finset (Fin k))
    (x : Outside s (2*(2^p*1))) (hx : OutsideOnly (letters 1 a) s x)
    (q r : Frame p (4*κ) m K) (t : Fin m) (ht : slots q t = some a) (hq : q.q = r.q)
    (ha : ∀ b, b ≠ a → q.x b = r.x b) (hs : s.card ≤ B)
    (d e : Tableaux.Word s.card (2*1)) :
    rest t (wired B c q v (family (w:=0) a s x d)) =
      rest t (wired B c r v (family (w:=0) a s x e)) := by
  obtain ⟨hf,hm,hr,ho⟩ := PulseRoute.label_stable a t ht hq ha
  have ht' : slots r t = some a := by rw [← hr,ht]
  have he (j : Fin m) : ((opened q).2.1 j).1 = ((opened r).2.1 j).1 := by
    by_cases hj : j = t
    · subst j
      exact ((slots_iff _ _ _).mp ht).2.trans ((slots_iff _ _ _).mp ht').2.symm
    · exact congrArg Prod.fst (ho j hj)
  obtain ⟨_,_,_,h₁,h₂,_⟩ := PulseRoute.joint_spectators (w:=0) a s x hx q r t ht hq ha hs d e
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl (Prod.ext h₁ ?_))
  · exact Prod.ext hm (Prod.ext rfl (Prod.ext hf (funext he)))
  · exact funext (fun j => congrArg (signal c) (congrArg Prod.snd (ho j.val j.property)))
  · exact funext (fun j => h₂ j.val j.property)

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Dense
section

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
      D (2^p) (bundlePrice K k l p w b κ τ U.length) := by
  intro op T D
  cases hy : y.1
  · obtain ⟨M,e,V,hV,hf⟩ := compile (w:=w) k (2^p) hr hb h U
    apply (runLeft.{u} (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy u).weaken
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hV) _).trans (le_max_left _ _)
  · obtain ⟨M,e,V,hV,hf⟩ := compile (w:=w) l (2^p) hr hb h U
    apply (runRight.{u} (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy u).weaken
    have e₁ : loadCost (Words k l p w) l k p w b κ τ =
        loadCost (Words l k p w) l k p w b κ τ := by
      let a := width (Source p w k)
      let d := width (Source p w l)
      have hw : width (Words k l p w) = width (Words l k p w) := Nat.add_comm a d
      have ht : width (Tape p w κ × Words k l p w) =
          width (Tape p w κ × Words l k p w) := congrArg (width (Tape p w κ) + ·) hw
      unfold loadCost
      rw [ht]
    rw [e₁]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hV) _).trans (le_max_right _ _)

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Chain Endpoint
section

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
    finiteTrajectory.{w} hg hr k l a A C price dual d y := by
  letI : NeZero g := ⟨by rw [hg,Moments.groupCount]; positivity⟩
  letI : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  let n := repetitions L (A+1) a
  let u := PaddedTime.scale y n
  let κ := wordBits a ((A+1)+1) L
  let m := (schedule L dual y).length
  have hgr : g*r = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hu : |u| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  have ht : ∀ i < m, |traceTimes L dual y u i| ≤ duration L countPower :=
    fun i _ => traceTimes_bound hL hu dual y i
  obtain ⟨M,e,V,hV,hv⟩ := hf m (schedule_budget hL dual y).1
    (traceLabels L dual y) (traceTimes L dual y u) ht
  refine ⟨M,e,repetition V n,repeat_charge hL A a dual y V hV,?_⟩
  intro I dist x hd hk hk' hx hn Y
  let op := chosen r (chosen_count hg) dual
  have h₁ (w : I → States k l g r) (hw : ∀ i, SetZero (w i)) (hn' : HasSum (fun i => ‖w i‖^2) 1) :
      CoherentBound (fun i z => defect V e
        (samplePrepared κ k l g r d dual dist (w i) z)
        (samplePrepared κ k l g r d dual dist (orbit dual y (w i) (u^4)) z))
        (2*Real.exp (-((A+1)+1)*L)) := by
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (w i)
      (op ∘ traceLabels L dual y) (traceTimes L dual y u) m
    have h₀ := hv dist w hd hk hk' hn'
    have h₂ := orbit_reference (k:=k) (l:=l) (A:=(A+1)+1) κ d hg hr dual dist w hw hn' hL ha hl
      hD hC hd hk hk' y u hu
    rw [two_mul (Real.exp (-((A+1)+1)*L))]
    exact defect_trans (I:=I) (n:=dist.n) V e
      (fun i z => samplePrepared κ k l g r d dual dist (w i) z)
      (fun i z => initialGrid κ k l g r d (v i z))
      (fun i z => samplePrepared κ k l g r d dual dist (orbit dual y (w i) (u^4)) z)
      h₀ h₂
  have h₂ := seeded_repeat (k:=k) (l:=l) (g:=g) (r:=r) κ d dual dist V e y n hN.1 x hx hn h₁
  exact ⟨h₂.1,h₂.2.trans (groupLoop_budget hL A a hs)⟩

end FourierSchur.PulseGrid

end
end

-- Pulse Sparse Place Grid
section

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
    fields (cellDigits a z) q = axesOf a z q := by
  apply Prod.ext <;> funext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem cell_signal (a : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) 1 → ZMod (2^κ)) :
    signal (PulseSlot.header dual y v) (fuse (cellDigits a z)) =
      PulseSlot.signals (w:=0) a dual y v z := by
  rw [signal,PulseSparse.unfuse_fuse,cell_fields,cell_fields]
  rfl

abbrev localPrice (k m K b κ τ : ℕ) :=
  PulseSlot.fullPrice K (2^PulseRoute.widthN (k+m)) 2 1 b κ τ

theorem digital (k m : ℕ) (hb : 2 ≤ b) (h : totalWidth K 1 b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m (b^2) κ τ ≤ M, ∃ V : Circuit M,
      V.length ≤ localPrice k m K b κ τ + U.length ∧
      PulseSlot.faithful (k:=k) (m:=m) (w:=0) (by simpa) hb h U e V :=
  PulseSlot.compile (w:=0) k m (by simpa) hb h U

theorem digital_first (p l : ℕ) (k m : ℕ) (hb : 2 ≤ b)
    (h : totalWidth K 1 b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m (b^2) κ τ ≤ M, ∃ V : Circuit M,
      PulseSlot.faithful (k:=k) (m:=m) (w:=0) (by simpa) hb h U e V ∧
      ∃ W, ∃ j : width (Raw p m k l κ τ) ≤ W, ∃ C : Circuit W,
        C.length ≤ charge (price K p m k l (b^2) κ τ) m (localPrice k m K b κ τ + U.length) ∧
        Executes (start (p:=p) (k:=k) (l:=l)) (first K (b^2)) e V j C := by
  obtain ⟨M,e,V,hv,hf⟩ := digital k m hb h U
  obtain ⟨W,j,C,hc,he⟩ := first_call K p l e V
  exact ⟨M,e,V,hf,W,j,C,hc.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left m (Nat.mul_le_mul_left 22 hv)) _),he⟩

theorem digital_second (p k : ℕ) (l m : ℕ) (hb : 2 ≤ b)
    (h : totalWidth K 1 b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth l m (b^2) κ τ ≤ M, ∃ V : Circuit M,
      PulseSlot.faithful (k:=l) (m:=m) (w:=0) (by simpa) hb h U e V ∧
      ∃ W, ∃ j : width (Raw p m k l κ τ) ≤ W, ∃ C : Circuit W,
        C.length ≤ charge (price K p m l k (b^2) κ τ) m (localPrice l m K b κ τ + U.length) ∧
        Executes (start (p:=p) (k:=k) (l:=l)) (second K (b^2)) e V j C := by
  obtain ⟨M,e,V,hv,hf⟩ := digital l m hb h U
  obtain ⟨W,j,C,hc,he⟩ := second_call K p k e V
  exact ⟨M,e,V,hf,W,j,C,hc.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left m (Nat.mul_le_mul_left 22 hv)) _),he⟩

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Trajectory
section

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
      E g (routingPrice K k l L c D b κ τ U.length) := by
  subst g r
  exact dense_run.{u} (p:=bits L c D - Moments.groupBits K (bits L c D))
    (w:=Moments.groupBits K (bits L c D)) hk hl hrb hb hw U (chosen_count (K:=K) (L:=L) (c:=c) (D:=D) rfl) dual y t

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
      CoherentBound (fun i z => defect V e (f (v i z)) (f (R (v i z)))) (g*Real.exp (-(A*L))) := by
  obtain ⟨M,e,V,hV,H⟩ := table_run.{u} hg hr hk hl hrb hb hw U dual y s
  refine ⟨M,e,V,hV,?_⟩
  intro hs A C ha I h dist x p t hd hh hk' hl' hx ht op v f R
  rw [← neg_mul]
  exact H (fun i z => v i z) (Real.exp (-A*L))
    (fun j as => ha (k:=k) (l:=l) (h:=h) dual dist x p t hd hh hk' hl' hx ht y j s as hk hl hs)

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Threshold
section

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
    evolutionThreshold a A ≤ L ↔ evolutionReady a A L := by
  simp only [evolutionThreshold,evolutionReady,clockFactor,max_le_iff,Nat.ceil_le]

theorem eventually_ready (a A : ℝ) :
    ∀ᶠ L in atTop, evolutionReady a A L :=
  (eventually_ge_atTop (evolutionThreshold a A)).mono fun L h => (evolution_bounds a A L).mp h

theorem size_parameters (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (h : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : (K:ℝ) ≤ Real.exp (a*L)) :
    let B' := quality ((A+1)+1) a countPower
    let t := clockDepth a B' L countPower
    bits L countPower D ≤ L^2 ∧ Nat.clog 2 K ≤ L^2 ∧ 2 ≤ t ∧
      6*(t+3) ≤ L^2 ∧ wordBits a ((A+1)+1) L ≤ L^2 := by
  intro B' t
  obtain ⟨hL,hl,_,hp,_⟩ := h
  have hm : 0 < B' := quality_pos (by linarith : 0 < (A+1)+1) ha
  have hb : Nat.clog 2 K ≤ bits L countPower K :=
    Nat.clog_mono_right 2 (le_max_left K _)
  have ht := clock_upper hL ha hm
  have ht' : 6*(t+3) ≤ L^2 := by
    have he : (6:ℝ)*((t+3:ℕ):ℝ) ≤ (L:ℝ)^2 := by
      refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 6)).trans ?_
      rw [← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
    exact_mod_cast he
  exact ⟨OriginalAlphabet.bits_upper hL ha hl hD,hb.trans (OriginalAlphabet.bits_upper hL ha hl hK),
    (clock_bounds hL ha hm).1,ht',show 2*t ≤ L^2 by omega⟩

open OriginalAlphabet

def alphabetThreshold (A C : ℝ) : ℕ :=
  max (designThreshold fixedLibrary (A+1+1) C)
    (evolutionThreshold (growth C) (A+1+1+1))

theorem alphabet_ready (h : alphabetThreshold A C ≤ L) :
    designThreshold fixedLibrary (A+1+1) C ≤ L ∧
    evolutionReady (growth C) (A+1+1+1) L :=
  ⟨(max_le_iff.mp h).1,(evolution_bounds _ _ _).mp (max_le_iff.mp h).2⟩

theorem eventually_alphabet (A C : ℝ) :
    ∀ᶠ L in atTop, designThreshold fixedLibrary (A+1+1) C ≤ L ∧
      evolutionReady (growth C) (A+1+1+1) L ∧
      ∀ K D : ℕ, (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        (K:ℝ) ≤ Real.exp (growth C*L) ∧ (D:ℝ) ≤ Real.exp (growth C*L) :=
  (eventually_ge_atTop (alphabetThreshold A C)).mono fun _ h =>
    ⟨(alphabet_ready h).1,(alphabet_ready h).2,fun _ _ hk hd => ⟨growth_bound hk,growth_bound hd⟩⟩

end FourierSchur.PulseGrid

end
end

-- Pulse Sparse Place Axes
section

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
    code (x,y) (two (width A) (q,j)) = code (if q then y else x) j := by
  rw [GridFlagAux.code_pair]
  cases q
  · exact Control.pack_left _ _ _ j
  · exact Control.pack_right _ _ _ j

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
    code x (lineWires κ (i,j,u)) = code (x i j) u :=
  (code_loc x i (loc (Fin 1) κ (j,u))).trans (code_loc (x i) j u)

theorem block_read (x : Block 1 κ) (q : Bool) (i j : Fin 1) (u : Fin κ) :
    code x (blockWires κ (q,i,j,u)) = code ((if q then x.2 else x.1) i j) u :=
  (two_read x.1 x.2 q (lineWires κ (i,j,u))).trans (line_read _ i j u)

def planes (z : Axis 1 1 → ZMod (2^κ)) : Planes κ := (axesOf 0 z false,axesOf 0 z true)

theorem lane_read (z : Axis 1 1 → ZMod (2^κ)) (v : Fin (gridBits 1 1 κ)) :
    code (planes z) (lanes κ v) = gridCode z v := by
  obtain ⟨⟨⟨⟨a,g,i,j⟩,q⟩,u⟩,rfl⟩ := (loc (Axis 1 1) κ).surjective v
  refine Eq.trans ?_ (code_loc (fun i => (ShearGatesDigits.toMod κ).symm (z i)) ((a,g,i,j),q) u).symm
  simp only [lanes,Equiv.trans_apply,Equiv.symm_apply_apply]
  change code (planes z) (two (width (Block 1 κ)) (a,blockWires κ (q,i,j,u))) = _
  rw [planes,two_read,block_read]
  fin_cases g
  cases a <;> cases q <;> rfl

theorem lanes_grid (z : Axis 1 1 → ZMod (2^κ)) :
    transport (lanes κ) (NandCompiler.ket (gridCode z)) = NandCompiler.ket (code (planes z)) := by
  rw [transport_ket]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := (lanes κ).surjective i
  rw [Function.comp_apply,Equiv.symm_apply_apply,lane_read]

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Schedule
section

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
        (h*(4*Real.exp (-(A*L)) + g*Real.exp (-(A*L)))) := by
  intro κ
  choose W e V H using fun s : ℕ =>
    table_prefix.{u} hg hr hk hl (capacity_room r hL c) (capacity_two hL c) hw U dual (p s) (t s)
  let b := bits L c D - Moments.groupBits K (bits L c D)
  let w := Moments.groupBits K (bits L c D)
  let B := fun s => physicalStep κ k l (b:=b) (t:=w) hg hr (p s) d
  let Q := fun s => wrap (e s) (B s) (V s)
  let n := basisWidth κ k l g r
  refine ⟨trackWidth n h W,track_base n h W,timeCircuit n h Q,?_,?_⟩
  · apply time_price
    intro s _
    exact Nat.cast_le.mpr (show (Q s).length ≤ perPulse K k l g r L c D κ τ U.length by
      rw [show Q s = wrap (e s) (B s) (V s) from rfl,wrap_length]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2
        (physical_charge κ k l (b:=b) (u:=w) hg hr (p s) d)) (H s).1)
  intro I dist x hd hk' hl' hx op v X
  refine time_error Q (fun j _ => e j) X ?_
  intro j hj
  have hj' := Nat.le_of_lt hj
  have hf := (H j).2 ((ht j hj).trans (duration_range hL c).2) hU
    (h:=j) dist x p t hd (hj'.trans hh) hk' hl' hx (fun i hi => ht i (hi.trans hj))
  exact transition (k:=k) (l:=l) (h:=j) hg hr dual dist x p t hL ha haL hD hC hd
    (Nat.le_trans hj hh) hk' hl' hx (fun i hi => ht i (Nat.lt_of_lt_of_le hi hj)) hA he d (V j) (e j) hf

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Vacuum
section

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
          (transport (lanes κ) v)) := rfl

theorem withRow_grid (c : Header τ) (x : DataRow 0 k m B) (z : Axis 1 1 → ZMod (2^κ)) :
    withRow (κ:=κ) c x (ket (gridCode z)) = ket (code ((c,planes z),x)) := by
  rw [withRow_apply,lanes_grid,slot_ket,GridFlagAux.pack_turn,← GridFlagAux.code_pair,slot_ket]
  exact congrArg ket (GridFlagAux.code_pair (c,planes z) x).symm

theorem signal_zero (κ : ℕ) (c : Header τ) :
    signal (κ:=κ) c 0 = (c,planes (κ:=κ) 0) := by
  have e : PulseSparse.unfuse (w:=κ) 0 = 0 := by
    simpa only [PulseSparse.fuse_zero] using PulseSparse.unfuse_fuse (0 : PulseSparse.Quad κ)
  rw [signal,e]
  refine Prod.ext rfl ?_
  apply Prod.ext <;> apply Prod.ext <;> funext i j <;>
    simp only [fields,planes,DigitalPulse.Arithmetic.axesOf,Pi.zero_apply,map_zero] <;> rfl

theorem grid_zero (κ : ℕ) :
    gridCode (g:=1) (r:=1) (κ:=κ) 0 = zeros (gridBits 1 1 κ) := by
  simp only [gridCode,Pi.zero_apply,map_zero]
  exact PulseSlot.Blank.exact_code (A:=Axis 1 1 → BitVec κ)

theorem withRow_zero (κ : ℕ) (c : Header τ) (x : DataRow 0 k m B) :
    withRow (κ:=κ) c x (ket (zeros _)) = ket (code (signal (κ:=κ) c 0,x)) := by
  rw [← grid_zero κ,withRow_grid,signal_zero]

def rotate (k m B κ τ : ℕ) (C : Circuit (gridBits 1 1 κ)) : Circuit (rowWidth k m B κ τ) :=
  place (flat (width (Signals 1 κ τ)) (width (DataRow 0 k m B)))
    (beside (width (Header τ)) (relabel (lanes κ) C))

theorem rotate_length (k m B κ τ : ℕ) (C : Circuit (gridBits 1 1 κ)) :
    (rotate k m B κ τ C).length = C.length := by
  rw [rotate,Control.place_length,beside_length,relabel_length]

theorem rotate_run (C : Circuit (gridBits 1 1 κ)) (c : Header τ) (x : DataRow 0 k m B)
    (v : Space (gridBits 1 1 κ)) :
    run (rotate k m B κ τ C) (withRow (κ:=κ) c x v) = withRow (κ:=κ) c x (run C v) := by
  rw [rotate,withRow_apply,ShuffleLift.slot_run,beside,ShuffleLift.slot_run,run_relabel,withRow_apply]

theorem vacuum (k m B τ u : ℕ) (hu : 2 ≤ u) :
    ∃ C : Circuit (rowWidth k m B (2*u) τ), C.length ≤ prepPrice u 1 1 ∧
      ∀ (c : Header τ) (x : DataRow 0 k m B),
      ‖run C (ket (code (signal (κ:=2*u) c 0,x))) - withRow (κ:=2*u) c x (bank (2*u) 1 1)‖ ≤
        prepError u 1 1 := by
  obtain ⟨C,hc,he⟩ := prepare_bank u 1 1 hu
  refine ⟨rotate k m B (2*u) τ C,(rotate_length _ _ _ _ _ _).trans_le hc,?_⟩
  intro c x
  rw [← withRow_zero,rotate_run,← map_sub,LinearIsometry.norm_map]
  exact he

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Finite
section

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
    perPulse K k l g r L c D κ τ n ≤ perPulse K k l g r L c D κ τ m := by
  unfold perPulse routingPrice bundlePrice densePrice
  dsimp only
  exact Nat.add_le_add_left (max_le_max
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)) _)) _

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
        dual grid p t := by
  intro A' d
  have hp : 0 < A' := quality_pos hA ha
  obtain ⟨F,B,s,E,hF,hB,H⟩ := circuit_schedule.{u} hσ hp ha
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K D L g r inst hL hg hr haL hD he hprec C hC k l h hk hl hh dual grid p t ht
  have hex : Real.exp (A'+4*(a+1)) ≤ L := (Real.exp_le_exp.mpr (by linarith)).trans he
  obtain ⟨N,hw,U,hu,_,hU⟩ := H K D L g r hL hg hr haL hD he hprec
  obtain ⟨M,e,V,hV,hv⟩ := dense_track.{u} hg hr hk hl hL ha haL hD hC hp hex hw U
    (hU C hC) dual grid p t hh ht
  refine ⟨M,e,V,hV.trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
    apply Nat.cast_le.mpr
    exact perPulse_mono (Nat.cast_le.mp (hu.trans (Nat.le_ceil _)))
  intro I dist x hd hk' hl' hx op v X
  have Hx := hv dist x hd hk' hl' hx
  exact ⟨Hx.1,Hx.2.trans (track_budget hg hr hL ha hD hh A)⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Basis
section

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

theorem order_length : order.length = 4 := by
  simp only [order,Finset.length_toList,Finset.card_univ,PulseGrid.axes]

def fourier (κ : ℕ) (q : Bool) : Circuit (gridBits 1 1 κ) :=
  if q then gridSequence κ order else []

theorem fourier_cost (κ : ℕ) (q : Bool) :
    (fourier κ q).length ≤ 4*(κ^2+3*κ+2) := by
  have h := PulseGrid.sequence_length κ order
  rw [order_length] at h
  cases q
  · exact Nat.zero_le _
  · exact h

def localVacuum (κ : ℕ) (q : Bool) := run (fourier κ q) (bank κ 1 1)

def localCost (u : ℕ) := prepPrice u 1 1 + 4*((2*u)^2+3*(2*u)+2)

def Prepared (q : Bool) (C : Circuit (rowWidth k m B (2*u) τ)) : Prop :=
  ∀ (c : Header τ) (x : DataRow 0 k m B),
    ‖run C (ket (code (signal (κ:=2*u) c 0,x))) -
      withRow (κ:=2*u) c x (localVacuum (2*u) q)‖ ≤ prepError u 1 1

theorem prepare (k m B τ u : ℕ) (hu : 2 ≤ u) (q : Bool) :
    ∃ C : Circuit (rowWidth k m B (2*u) τ), C.length ≤ localCost u ∧
      Prepared (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q C := by
  obtain ⟨P,hp,he⟩ := prepare_bank u 1 1 hu
  let R := P ++ fourier (2*u) q
  refine ⟨rotate k m B (2*u) τ R,?_,?_⟩
  · unfold R
    rw [rotate_length,append_cost]
    exact Nat.add_le_add hp (fourier_cost _ _)
  intro c x
  rw [← withRow_zero,rotate_run,localVacuum,← map_sub,LinearIsometry.norm_map]
  unfold R
  rw [run_append,← map_sub,LinearIsometryEquiv.norm_map]
  exact he

def InBasis (P : Circuit n) (h : n ≤ M) (U V : Circuit M) : Prop :=
  ∀ x y : Space n, ‖defect V h x y‖ = ‖defect U h (run P x) (run P y)‖

theorem conjugate (P : Circuit n) (h : n ≤ M) (U : Circuit M) :
    ∃ V : Circuit M, V.length = 2*P.length + U.length ∧ InBasis P h U V := by
  obtain ⟨Q,hq,he⟩ := ReachPad_place h P
  refine ⟨Q ++ U ++ dagger Q,?_,?_⟩
  · rw [append_cost,append_cost,dagger_cost,hq]
    omega
  intro x y
  rw [defect,defect,run_append,run_append,run_dagger,← (run Q).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,he,he]

theorem return_error (P : Circuit n) (x y : Space n) :
    ‖run (dagger P) y - x‖ = ‖run P x - y‖ := by
  rw [run_dagger,← (run P).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

theorem unprepare (q : Bool) (P : Circuit (rowWidth k m B (2*u) τ))
    (hp : Prepared (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P)
    (c : Header τ) (x : DataRow 0 k m B) :
    ‖run (dagger P) (withRow (κ:=2*u) c x (localVacuum (2*u) q)) -
      ket (code (signal (κ:=2*u) c 0,x))‖ ≤ prepError u 1 1 := by
  rw [return_error]
  exact hp c x

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Evolution
section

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
        dual grid y := by
  intro A' B' d
  have hp : 0 < A' := by unfold A'; linarith
  obtain ⟨F,B,s,E,hF,hB,H⟩ := finite_schedule.{u} hσ hp ha
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K D L g r hL hg hr haL hD he hprec hD₁ hs C hC k l hk hl dual grid y hy
  letI : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  refine finite_trajectory.{u} (A:=A) hg hr hL ha haL hD hC hD₁ dual grid y hy hs ?_
  intro h hh p t ht
  exact H K D L g r hL hg hr haL hD he hprec C hC k l h hk hl hh dual grid p t ht

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Restore
section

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
      Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P := by
  obtain ⟨C,hc,he⟩ := prepare_bank u 1 1 hu
  let R := C ++ fourier (2*u) q
  refine ⟨rotate k m B (2*u) τ R,?_,run R (ket (NandCompiler.zeros _)),?_,?_⟩
  · unfold R
    rw [rotate_length,append_cost]
    exact Nat.add_le_add hc (fourier_cost _ _)
  · unfold R localVacuum
    rw [run_append,← map_sub,LinearIsometryEquiv.norm_map]
    exact he
  · intro c x
    rw [← withRow_zero,rotate_run]

abbrev Amps (k m B : ℕ) := EuclideanSpace ℂ (DataRow 0 k m B)

def inserted (κ : ℕ) (c : Header τ) (x : Amps k m B) :=
  ∑ i, x i • ket (code (signal (κ:=κ) c 0,i))

def ideal (κ : ℕ) (q : Bool) (c : Header τ) (x : Amps k m B) :=
  ∑ i, x i • withRow (κ:=κ) c i (localVacuum κ q)

theorem orthogonal (c : Header τ) (x : Amps k m B) (z : Space (gridBits 1 1 κ)) :
    ‖∑ i, x i • withRow (κ:=κ) c i z‖ = ‖x‖ * ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [UniformDigit.pythagoras,mul_pow,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  · simp only [norm_smul,LinearIsometry.norm_map,mul_pow]
  intro i j hij
  have h : code i ≠ code j := fun e => hij (Encoding.inj e)
  rw [inner_smul_left,inner_smul_right,withRow_apply,withRow_apply,ShuffleLift.slot_inner,
    if_neg h,mul_zero,mul_zero]

theorem prepare_amplitudes (q : Bool) (P : Circuit (rowWidth k m B (2*u) τ))
    (hp : Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P) (c : Header τ) (x : Amps k m B) :
    ‖run P (inserted (2*u) c x) - ideal (2*u) q c x‖ ≤ ‖x‖ * prepError u 1 1 := by
  obtain ⟨v,hv,he⟩ := hp
  have h : run P (inserted (2*u) c x) - ideal (2*u) q c x =
      ∑ i, x i • withRow (κ:=2*u) c i (v-localVacuum (2*u) q) := by
    simp only [inserted,ideal,map_sum,map_smul,he,map_sub,smul_sub,Finset.sum_sub_distrib]
  rw [h,orthogonal]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

theorem return_amplitudes (q : Bool) (P : Circuit (rowWidth k m B (2*u) τ))
    (hp : Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P) (c : Header τ) (x : Amps k m B) :
    ‖run (dagger P) (ideal (2*u) q c x) - inserted (2*u) c x‖ ≤ ‖x‖ * prepError u 1 1 := by
  rw [return_error]
  exact prepare_amplitudes q P hp c x

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Grid Eventually
section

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
      ∀ L ≥ evolutionThreshold a A, evolutionFamily.{u} a A σ F B s E L := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := grid_evolution.{u} hσ hA ha
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L h K D g r hg hr hd hd'
  obtain ⟨hL,haL,he,hp,hs⟩ := (evolution_bounds a A L).mp h
  exact H K D L g r hL hg hr haL hd he hp hd' hs

theorem eventually_evolution (hσ : Rank.omega < σ) (hA : 0 < A)
    (ha : (power countPower:ℝ) ≤ a) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ᶠ L in atTop, evolutionFamily.{u} a A σ F B s E L := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := uniform_evolution.{u} hσ hA ha
  exact ⟨F,B,s,E,hF,hB,(eventually_ge_atTop _).mono H⟩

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
            (pulseLimit K k l g r L countPower D a ((A'+1)+1) σ F B s E) dual grid y := by
  intro a A'
  obtain ⟨F,B,s,E,hF,hB,H⟩ := uniform_evolution.{u} hσ
    (show 0 < A' by unfold A'; linarith) (show (power countPower:ℝ) ≤ a from le_max_right ..)
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L h
  refine ⟨(alphabet_ready h).1,?_⟩
  intro K D g r hg hr hd hd'
  exact H L (max_le_iff.mp h).2 K D g r hg hr (growth_bound hd) hd'
    (designCoefficient a) (coefficient_lower a)

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Time Control
section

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
      ReachPad hw (f (x t)) := by
  simp only [input,PulseCompact.join,TensorCall.controlled,one_smul,map_sum,id_eq,Reach.pad_front hw]
  have ht (v : Bits p → Blocks N p) :
      (∑ i, v i) t = ∑ i, v i t :=
    map_sum (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Bits p => Space N) t) v Finset.univ
  simp only [ht,front,Reach.pad_front hw,slot_block]
  simp

theorem fixed_digits (p : ℕ) (f : E → Space n) (T : ℝ → E → E)
    (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (hδ : 0 ≤ δ)
    (h : ∀ s : ℝ, |s| ≤ 1 → ∃ M, ∃ hw : n ≤ M, ∃ V : Circuit M,
      V.length ≤ B ∧ ∀ v, ‖defect V hw (f v) (f (T s v))‖ ≤ ‖v‖*δ) :
    ∃ M, ∃ hw : n ≤ M, ∃ C : Circuit (p+2+M), C.length ≤ (p+2)*(22*B) ∧
      ∀ (u : Bits (p+2)) (v : E) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (f v) →
      ‖split (front (p+2) M) (run C ψ) u - ReachPad hw (f (T (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by
  obtain ⟨M,hw,V,hV⟩ := common_width (weight p) f T (fun i => h _ (weight_bound p i))
  obtain ⟨C,hC,hc⟩ := controlled_list V (fun i => (hV i).1) (List.finRange (p+2))
  rw [List.length_finRange] at hC
  refine ⟨M,hw,C,hC,?_⟩
  intro u v ψ hψ
  have he := selected_error (weight p) T h₀ hadd hn f hw V hδ (fun i => (hV i).2)
    u (List.finRange (p+2)) v
  have hu : angle (weight p) u (List.finRange (p+2)) = value p u := (Fin.sum_univ_def _).symm
  rw [List.length_finRange,hu] at he
  rw [hc,hψ]
  exact he

theorem coherent {q : ℕ} (f : E → Space n) (hw : n ≤ N) (C : Circuit (q+N))
    (x y : Bits q → E) (hδ : 0 ≤ δ)
    (he : ∀ (u : Bits q) (ψ : Space (q+N)),
      split (front q N) ψ u = ReachPad hw (f (x u)) →
      ‖split (front q N) (run C ψ) u - ReachPad hw (f (y u))‖ ≤ ‖x u‖ * δ) :
    ‖defect C (Nat.add_le_add_left hw q) (input f x) (input f y)‖ ≤
      √(∑ u, ‖x u‖^2) * δ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (split (front q N)).norm_map,defect,map_sub,PiLp.norm_sq_eq_of_L2,mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  rw [PiLp.sub_apply,split_input,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (he u _ (split_input f x hw u)) _

theorem coherent_reference {I : Type*} {q : ℕ} (f : E → Space n) (hw : n ≤ N)
    (C : Circuit (q+N)) (x y : I → Bits q → E) (hδ : 0 ≤ δ)
    (hx : HasSum (fun i => ∑ u, ‖x i u‖^2) 1)
    (he : ∀ i (u : Bits q) (ψ : Space (q+N)),
      split (front q N) ψ u = ReachPad hw (f (x i u)) →
      ‖split (front q N) (run C ψ) u - ReachPad hw (f (y i u))‖ ≤ ‖x i u‖ * δ) :
    let e := fun i => ‖defect C (Nat.add_le_add_left hw q) (input f (x i)) (input f (y i))‖^2
    Summable e ∧ √(∑' i, e i) ≤ δ := by
  intro e
  have h : HasSum (fun i => (√(∑ u, ‖x i u‖^2))^2) 1 := by
    simp only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hx
  exact PaddedPhysical.sum_control
    (fun i => ‖defect C (Nat.add_le_add_left hw q) (input f (x i)) (input f (y i))‖)
    (fun i => √(∑ u, ‖x i u‖^2)) h hδ
    (fun i => ⟨norm_nonneg _,coherent f hw C (x i) (y i) hδ (he i)⟩)

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Sparse Place Pulse
section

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
      W.length ≤ groupCost k m K b u τ U.length ∧ Local k m hb q h U e W := by
  obtain ⟨P,hp,ha⟩ := aligned k m (b^2) τ u hu q
  obtain ⟨M,e,V,hv,he⟩ := digital k m hb h U
  obtain ⟨W,hw,hr⟩ := conjugate P e V
  exact ⟨M,e,W,hw.trans_le (Nat.add_le_add (Nat.mul_le_mul_left 2 hp) hv),P,V,ha,hr,he⟩

theorem lift_error (e : n ≤ M) (V : Circuit M) (v w x y : Space n) :
    ‖defect V e v w‖ ≤ ‖v-x‖ + ‖defect V e x y‖ + ‖y-w‖ := by
  have ht : defect V e v w = run V (ReachPad e (v-x)) + defect V e x y + ReachPad e (y-w) := by
    simp only [defect,map_sub]
    abel
  rw [ht]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl |>.trans ?_)
  rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map]

theorem vacuum_error {B : ℕ} (q : Bool) (P : Circuit (rowWidth k m B (2*u) τ))
    (hp : Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q P)
    (e : rowWidth k m B (2*u) τ ≤ M) (V W : Circuit M) (hw : InBasis P e V W)
    (c : Header τ) (x y : Amps k m B) :
    ‖defect W e (inserted (2*u) c x) (inserted (2*u) c y)‖ ≤
      ‖defect V e (ideal (2*u) q c x) (ideal (2*u) q c y)‖ +
        (‖x‖+‖y‖)*prepError u 1 1 := by
  rw [hw _ _]
  refine (lift_error e V _ _ (ideal (2*u) q c x) (ideal (2*u) q c y)).trans ?_
  rw [norm_sub_rev (ideal (2*u) q c y)]
  linarith [prepare_amplitudes q P hp c x,prepare_amplitudes q P hp c y]

theorem rate_mono (p d h T κ τ : ℕ) {r r' : ℕ} (h₀ : r ≤ r') :
    rate p d h T κ τ r ≤ rate p d h T κ τ r' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₀)) _

theorem pulse_first (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h) (hk : k ≤ K)
    (hl : l ≤ K) (hT : 0 < T) (hu : 2 ≤ u) (q : Bool)
    (f : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k (h*K) ((2*T)^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      Local k (h*K) (by omega) q f U e W ∧
      ∃ A, ∃ j : width (Raw p (h*K) k l (2*u) τ) ≤ A, ∃ C : Circuit A,
        C.length ≤ K * rate p (Nat.clog 2 K) h T (2*u) τ
          (groupCost k (h*K) K (2*T) u τ U.length) ∧
        Executes (start (p:=p) (k:=k) (l:=l)) (first K ((2*T)^2)) e W j C := by
  obtain ⟨M,e,W,hw,he⟩ := local_circuit k (h*K) (show 2 ≤ 2*T by omega) hu q f U
  obtain ⟨A,j,C,hc,hr,_⟩ := first_sparse hs hK hh hk hl hT e W
  exact ⟨M,e,W,he,A,j,C,hc.trans (Nat.mul_le_mul_left K (rate_mono _ _ _ _ _ _ hw)),hr⟩

theorem pulse_second (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h) (hk : k ≤ K)
    (hl : l ≤ K) (hT : 0 < T) (hu : 2 ≤ u) (q : Bool)
    (f : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth l (h*K) ((2*T)^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      Local l (h*K) (by omega) q f U e W ∧
      ∃ A, ∃ j : width (Raw p (h*K) k l (2*u) τ) ≤ A, ∃ C : Circuit A,
        C.length ≤ K * rate p (Nat.clog 2 K) h T (2*u) τ
          (groupCost l (h*K) K (2*T) u τ U.length) ∧
        Executes (start (p:=p) (k:=k) (l:=l)) (second K ((2*T)^2)) e W j C := by
  obtain ⟨M,e,W,hw,he⟩ := local_circuit l (h*K) (show 2 ≤ 2*T by omega) hu q f U
  obtain ⟨A,j,C,hc,hr,_⟩ := second_sparse hs hK hh hk hl hT e W
  exact ⟨M,e,W,he,A,j,C,hc.trans (Nat.mul_le_mul_left K (rate_mono _ _ _ _ _ _ hw)),hr⟩

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Padded
section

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
          ‖defect V h (data k l e x) (data k l e (target k l g r dual y x))‖ ≤ Real.exp (-A*L) := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := uniform_evolution.{0} hσ (by linarith : 0 < A+1) (le_max_right C _)
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K D L g r hg hr ht hD hd k l hk hl hk' hl' dual y hy e P
  have h := (evolution_bounds _ _ _).mp ht
  exact finite_block (price:=P) (k:=k) (l:=l) hg hr h.1 (le_max_right C _) hA
    (growth_bound hd) hk' hl' dual y
    (H L ht K D g r hg hr (growth_bound hd) hD _ (coefficient_lower _) k l hk hl dual false y hy)

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Tail
section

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
    tailBits h x s ⟨i.val,by omega⟩ = x i := join_left _ _ i

theorem tail_right (h : n+a = N) (x : Bits n) (s : Bits a) (i : Fin a) :
    tailBits h x s ⟨n+i.val,by omega⟩ = s i := join_right _ _ i

theorem join_left_at (x : Bits m) (y : Bits n) (i : Fin m) :
    join x y ⟨i.val,by omega⟩ = x i := join_left x y i

theorem join_right_at (x : Bits m) (y : Bits n) (i : Fin n) :
    join x y ⟨m+i.val,by omega⟩ = y i := join_right x y i

theorem tail_pair (h : n+a = N) (j : (m+n)+a = m+N) (v : Bits m) (x : Bits n) (s : Bits a) :
    tailBits j (join v x) s = join v (tailBits h x s) := by
  apply bits_ext
  · intro i
    exact (tail_left j _ _ (left m n i)).trans ((join_left v x i).trans (join_left _ _ i).symm)
  · intro i
    rw [join_right]
    obtain ⟨u,rfl⟩ := ((Control.flat n a).trans (finCongr h)).surjective i
    cases u with
    | inl i =>
      exact (tail_left j _ _ (right m n i)).trans
        ((join_right v x i).trans (tail_left h x s i).symm)
    | inr i =>
      have hv : right m N (((Control.flat n a).trans (finCongr h)) (.inr i)) =
          (⟨m+n+i.val,by omega⟩ : Fin (m+N)) := by
        apply Fin.ext
        exact (Nat.add_assoc _ _ _).symm
      rw [hv]
      exact (tail_right j _ _ i).trans (tail_right h x s i).symm

theorem tail_transport (e : Fin n ≃ Fin m) (h : n+a = N) (x : Bits n) (s : Bits a) :
    transport (padWires e a h rfl) (ket (tailBits h x s)) =
      ket (join (x ∘ e.symm) s) := by
  subst N
  rw [transport_ket]
  exact congrArg ket (lift_join e a x s)

theorem tail_wiring {X A B : Type} [Encoding A] [Encoding B] {f : X → A} {g : X → B}
    (w : Wiring f g) (h : width B + a = N) (x : X) (s : Bits a) :
    transport (padWires w.wires a h rfl) (ket (tailBits h (code (g x)) s)) =
      ket (join (code (f x)) s) := by
  have hv : code (g x) ∘ w.wires.symm = code (f x) := by
    funext i
    obtain ⟨j,rfl⟩ := w.wires.surjective i
    rw [Function.comp_apply,Equiv.symm_apply_apply,w.read]
  rw [tail_transport,hv]

theorem tail_surj (h : n+a = N) (v : Bits N) :
    ∃ x : Bits n, ∃ s : Bits a, tailBits h x s = v := by
  subst N
  obtain ⟨s,x,hx⟩ := GridFlagAux.pack_surj (Control.flat n a) v
  exact ⟨x,s,hx.symm⟩

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Original
section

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
          specific k l j D dual x (originalPrice K k l g r L D A C σ F B s E) (Real.exp (-A*L)) := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := alphabet_evolution.{0} hσ hA C
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L hT K D g r hg hr hd k l j hk hl hj hj' dual x hx
  obtain ⟨hT',he⟩ := max_le_iff.mp hT
  obtain ⟨hstart,hf⟩ := H L hT'
  have hD := hj.trans hj'
  by_cases hv : ∃ v : HaarPair.Space k l j D, ‖v‖ = 1
  · obtain ⟨v,hv⟩ := hv
    have limits := lengths v (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
    have hc := (chosen_regime (threshold_start hstart) (le_max_right C _) (growth_bound hd) hg hr).2.2
    let P := pulseLimit K k l g r L countPower D (growth C) (A+1+1+1+1+1) σ F B s E
    obtain ⟨M,h,V,hV,herr⟩ := finite_original (price:=P) (k:=k) (l:=l)
      hg hr (threshold_start hstart) (le_max_right C _) hA hD (growth_bound hd)
      (hc k j hj' hk limits.1) (hc l j hj' hl limits.2) he hj hj' dual hx
      (hf K D g r hg hr hd hD k l hk hl dual false)
    let e := size_eq hg hr
    let hi := hj'.trans (width_le hg hr)
    refine ⟨M,original_room e hi h,unpadCircuit e hi h V,?_,?_⟩
    · rw [unpad_length]
      exact hV
    intro w hw
    rw [unpad_norm]
    exact herr w hw
  · exact ⟨rawBits k l j,le_rfl,[],Nat.zero_le _,fun w hw => (hv ⟨w,hw⟩).elim⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Stage
section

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
        (slot (turn (flat (width (Idle V A R t)) M)) (code (idle t v.2)) x)) := rfl

def portBits (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (s : Bits (M-width (S × R))) := tailBits (Nat.add_sub_of_le h) (code (v.1.2 t,v.2.2.2 t)) s

theorem tail_code {L J : Type} [Encoding L] [Encoding J] {a N : ℕ} (h : width J+a = N)
    (j : width (L × J)+a = width L+N) (x : L) (y : J) (s : Bits a) :
    Control.pack (turn (flat (width L) N)) (code x) (tailBits h (code y) s) =
      tailBits j (code (x,y)) s := by
  rw [GridFlagAux.pack_turn,GridFlagAux.code_pair]
  exact (tail_pair h j _ _ _).symm

theorem emit_port (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (s : Bits (M-width (S × R))) :
    emit t h v (ket (portBits t h v s)) = ket (join (code v) s) := by
  have h₁ : width (Idle V A R t × S × R) + (M-width (S × R)) = width (Idle V A R t) + M := by
    rw [width_product,Nat.add_assoc,Nat.add_sub_of_le h]
  rw [emit_apply,portBits,ShuffleLift.slot_ket,ShuffleLift.slot_ket,
    tail_code (Nat.add_sub_of_le h) h₁,tail_code h₁ (tail_eq (Flags E m) S V A R t h)]
  exact tail_wiring (rowWiring (Flags E m) S V A R t) _ v s

theorem emit_run (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D) (x : Space M) :
    run (atSlot E S V A R t h D) (emit t h v x) =
      emit t h v (if v.1.1.1 t then run U x else x) := by
  rw [emit_apply,atSlot,PulseRoutePlace.run_relabel,armed_run _ _ U D hd,read_index,
    emit_apply]
  have he : (label t v.1.1 v.1.2).1.1 t = v.1.1.1 t := rfl
  rw [he]
  split
  · rw [PulseCompact.beside,ShuffleLift.slot_run]
  · rfl

theorem dirty_run (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D) (s : Bits (M-width (S × R))) :
    run (atSlot E S V A R t h D) (ket (join (code v) s)) =
      if v.1.1.1 t then emit t h v (run U (ket (portBits t h v s))) else ket (join (code v) s) := by
  rw [← emit_port t h v s,emit_run t h v U D hd]
  split <;> rfl

end FourierSchur.PulseSparsePlace

end
end

-- Original Alphabet Time Physical
section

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
    evolution k l j d dual 0 x = x := by
  simp [evolution,QueryPrecision.evolution,ModeDecomposition.rotation]

theorem pulse_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) (s t : ℝ) (v : E) :
    QueryFlow.pulse X (s+t) v = QueryFlow.pulse X s (QueryFlow.pulse X t v) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have he : exp ((s+t) • X) = exp (s • X) * exp (t • X) := by
    rw [add_smul,exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)]
  unfold QueryFlow.pulse
  rw [he]
  rfl

theorem evolution_add (dual : Bool) (s t : ℝ) (x : State k l j d) :
    evolution k l j d dual (s+t) x =
      evolution k l j d dual s (evolution k l j d dual t x) := by
  let H := interaction k l j d dual
  have h := pulse_add (skew d H) s t x
  simp only [pulse_evolution] at h
  exact h

theorem evolution_norm (dual : Bool) (t : ℝ) (x : State k l j d) :
    ‖evolution k l j d dual t x‖ = ‖x‖ := interaction_norm dual t x

theorem evolution_raw (dual : Bool) (t : ℝ) (v : State k l j d) :
    data (evolution k l j d dual t v) =
      raw k l j (QueryPrecision.evolution (fullHamiltonian k l j dual) d t v.val) := by
  rw [full_evolution]; rfl

theorem data_distance (v u : State k l j d) : ‖data v - data u‖ = ‖v-u‖ := by
  rw [data,data,raw,raw,← map_sub,LinearIsometry.norm_map]
  rfl

theorem arbitrary_norm (dual : Bool) (t : ℝ) (V : Circuit M) (hw : rawBits k l j ≤ M)
    (h : ∀ v : State k l j d, ‖v‖ = 1 →
      ‖defect V hw (data v) (data (evolution k l j d dual t v))‖ ≤ δ)
    (v : State k l j d) :
    ‖defect V hw (data v) (data (evolution k l j d dual t v))‖ ≤ ‖v‖ * δ := by
  by_cases hz : v = 0
  · simp [hz,defect,data,raw]
  let c := (‖v‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖v‖⁻¹ := by
    rw [show c = (‖v‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hu : ‖c • v‖ = 1 := by rw [norm_smul,hc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hb := h _ hu
  simp only [defect,data,raw,map_smul,Submodule.coe_smul_of_tower,← smul_sub,norm_smul,hc] at hb
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mp hb

theorem simultaneous (p : ℕ) (dual : Bool) (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |t| ≤ 1 → specific k l j d dual t B δ) :
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M), V.length ≤ (p+2)*(22*B) ∧
      ∀ (u : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (data v) →
      ‖split (front (p+2) M) (run V ψ) u -
        ReachPad hw (data (evolution k l j d dual (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by
  refine fixed_digits p data (fun t v => evolution k l j d dual t v) (evolution_zero dual)
    (evolution_add dual) (evolution_norm dual) hδ ?_
  intro t ht
  obtain ⟨M,hw,V,hV,hv⟩ := h t ht
  exact ⟨M,hw,V,hV,arbitrary_norm dual t V hw hv⟩

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Sparse Place Hold
section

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
    without t (Function.update f t x) = without t f :=
  funext (fun j => Function.update_of_ne j.property _ _)

theorem replace_emit (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (p : S × R) (x : Space M) : emit t h (replace t v p) x = emit t h v x := by
  rw [emit_apply,emit_apply]
  simp only [replace,label,idle,other_update]

omit [Encoding E] [Encoding V] [Encoding A] in
theorem replace_port (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (p : S × R) (s : Bits (M-width (S × R))) :
    portBits t h (replace t v p) s = tailBits (Nat.add_sub_of_le h) (code p) s := by
  simp only [portBits,replace,Function.update_self,Prod.mk.eta]

theorem emit_word (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (p : S × R) (s : Bits (M-width (S × R))) :
    emit t h v (ket (tailBits (Nat.add_sub_of_le h) (code p) s)) =
      ket (join (code (replace t v p)) s) := by
  rw [← replace_port t h v p s,← replace_emit t h v p,emit_port]

def frozen (t : Fin m) (v : Live E S V A R m) :=
  (v.1.1,v.2.1,v.2.2.1,v.1.2 t,v.2.2.2 t)

omit [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R] in
theorem frozen_replace (t j : Fin m) (v : Live E S V A R m) (z : S × R) (hne : t ≠ j) :
    frozen t (replace j v z) = frozen t v := by
  simp only [frozen,replace,Function.update_of_ne hne]

theorem complete (X : Type) [Encoding X] [Fintype X] (h : Fintype.card X = 2^width X) :
    Function.Surjective (fun x : X => code x) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj,?_⟩).surjective
  simp [Bits,h]

theorem full_row (k m B κ τ : ℕ) :
    Function.Surjective (fun x : PulseSlot.Signals 1 κ τ × PulseRoutePlace.DataRow 0 k m B =>
      code x) := by
  let _ : ∀ n : ℕ, Fintype (BitVec n) := fun n =>
    Fintype.ofEquiv _ (BitVec.equivFin (m:=n)).toEquiv.symm
  have hb (n : ℕ) : Fintype.card (BitVec n) = 2^n := by
    simpa using Fintype.card_congr (BitVec.equivFin (m:=n)).toEquiv
  apply complete
  rw [width_product,signal_width]
  have he : width (PulseRoutePlace.DataRow 0 k m B) = PulseRoute.widthN (k+m) + B := by
    simp [PulseRoutePlace.DataRow,PulseRoute.Count,SortedJoin.width_word]
  rw [he]
  have hs : Fintype.card (PulseSlot.Signals 1 κ τ) = 2^(τ+6+4*κ) := by
    change Fintype.card (PulseSlot.Header τ × Planes κ) = _
    have h₁ : Fintype.card (PulseSlot.Header τ) = 2^(τ+6) := by
      simp [PulseSlot.Header,pow_add,hb]
      ring
    have h₂ : Fintype.card (Line κ) = 2^κ := by simp [Line,hb]
    change Fintype.card (PulseSlot.Header τ × (Line κ × Line κ) × Line κ × Line κ) = _
    simp only [Fintype.card_prod,h₁,h₂,← pow_add]
    congr 1
    ring
  rw [Fintype.card_prod,hs]
  simp [PulseRoutePlace.DataRow,PulseRoute.Count,RoutingRecord.Word,pow_add]

end FourierSchur.PulseSparsePlace

end
end

-- Original Alphabet Time Retained
section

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
    ‖z - ReachPad hw (data (evolution k l j d dual x v))‖ ≤ ‖v‖ * Real.exp (-A*L) := by
  by_cases hv : v = 0
  · simp only [hv,map_zero] at hz ⊢
    simpa only [norm_zero,zero_mul] using hz
  obtain ⟨h₁,h₂⟩ := hx hv
  have ht := original_time_error hj hd hL dual hD A h₁ v
  rw [← h₂,bits_exact _ h₁] at hz
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ReachPad hw (data (evolution k l j d dual (digitalTime L A C x) v))) _).trans ?_
  rw [← map_sub,LinearIsometry.norm_map,data_distance]
  refine (add_le_add hz ht).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (rounding_charge hL A) (norm_nonneg v)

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
          ‖v‖ * Real.exp (-(A+1)*L) := by
  intro p
  obtain ⟨M,hw,V,hV,hv⟩ := simultaneous p dual (Real.exp_pos _).le h
  have he (b : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M))
      (hb : split (front (p+2) M) ψ b = ReachPad hw (data v)) :
      ‖split (front (p+2) M) (run V ψ) b -
        ReachPad hw (data (evolution k l j d dual (value p b) v))‖ ≤
        ‖v‖ * Real.exp (-(A+1)*L) :=
    (hv b v ψ hb).trans (mul_le_mul_of_nonneg_left (bits_charge hL hp) (norm_nonneg v))
  refine ⟨M,hw,V,hV,?_,he⟩
  intro I x v hx hn y e
  apply coherent_reference data hw V v y (Real.exp_pos _).le hn
  intro i b ψ hψ
  exact adjust_time hj hd hL dual hD A hw b (v i b) (x i b) (hx i b) _ (he b (v i b) ψ hψ)

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Sparse Place Keep
section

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
    read t v = read t w := congrArg (fun z => z.2.2.2) h

theorem replace_restore (t : Fin m) (v : Live E S V A R m) (x : S × R) :
    replace t (replace t v x) (read t v) = v := by
  simp [replace,read]

theorem replace_distinct (t : Fin m) (v w : Live E S V A R m) (x : S × R)
    (h : frozen t v = frozen t w) :
    replace t v x = replace t w x ↔ v = w := by
  constructor
  · intro e
    have g := congrArg (fun r => replace t r (read t v)) e
    rw [replace_restore,read_frozen t h,replace_restore] at g
    exact g
  · rintro rfl
    rfl

theorem commute (t j : Fin m) (v : Live E S V A R m) (x y : S × R) (hne : t ≠ j) :
    replace t (replace j v y) x = replace j (replace t v x) y := by
  simp only [replace,Function.update_comm hne]

end

omit [Encoding E] [Encoding V] [Encoding A] in
theorem port_unchanged (t j : Fin m) (e : width (S × R) ≤ M) (v : Live E S V A R m)
    (x : S × R) (s : Bits (M-width (S × R))) (hne : t ≠ j) :
    portBits j e (replace t v x) s = portBits j e v s := by
  simp only [portBits,replace,Function.update_of_ne hne.symm]

theorem complete_port (hc : Function.Surjective (fun x : S × R => code x))
    (e : width (S × R) ≤ M) (z : Bits M) :
    ∃ x : S × R, ∃ s : Bits (M-width (S × R)), tailBits (Nat.add_sub_of_le e) (code x) s = z := by
  obtain ⟨r,s,hr⟩ := tail_surj (Nat.add_sub_of_le e) z
  obtain ⟨x,rfl⟩ := hc r
  exact ⟨x,s,hr⟩

theorem joined_eq {X : Type} [Encoding X] (v w : X) (s u : Bits a) :
    join (code v) s = join (code w) u ↔ s = u ∧ v = w := by
  exact (GridFlagAux.pack_eq (Control.flat (width X) a) s u (code v) (code w)).trans
    (and_congr_right (fun _ => Encoding.inj.eq_iff))

theorem idle_kernel (t : Fin m) (v w : Live E S V A R m) (s u : Bits a) (x : S × R) :
    ket (join (code v) s) (join (code w) u) =
      if frozen t v = frozen t w then
        ket (join (code (replace t v x)) s) (join (code (replace t w x)) u) else 0 := by
  simp only [ket,EuclideanSpace.single,PiLp.single_apply,joined_eq]
  by_cases h : frozen t v = frozen t w
  · simp only [if_pos h,replace_distinct t w v x h.symm]
  · have hn : v ≠ w := fun e => h (congrArg (frozen t) e)
    simp [h,Ne.symm hn]

end FourierSchur.PulseSparsePlace

end
end

-- Original Alphabet Time Result
section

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
      coefficient A C * L * (22*originalPrice K k l g r L d (A+1+1) C σ F B s E) :=
  Nat.mul_le_mul_right _ (digits_linear hL A C)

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
              ‖v‖ * Real.exp (-(A+1)*L) := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := original_circuits hσ (by linarith : 0 < A+1+1) C
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L hT K d g r hg hr hD k l j hk hl hj hj' dual p
  obtain ⟨hp,ht⟩ := max_le_iff.mp hT
  have hL := threshold_start (alphabet_ready (max_le_iff.mp ht).1).1
  have h := H L ht K d g r hg hr hD k l j hk hl hj hj' dual
  obtain ⟨M,hw,V,hV,hv,he⟩ := physical.{u} hj' (hj.trans hj') hL dual hD hp h
  refine ⟨M,hw,V,hV,hv,?_⟩
  intro b v ψ hψ
  rw [← evolution_raw]
  exact he b v ψ hψ

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Sparse Place Sweep
section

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
    (∑ i, z i) v = ∑ i, z i v :=
  map_sum (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Bits n => ℂ) v) z Finset.univ

theorem isolated_branch (hc : Function.Surjective (fun x : S × R => code x))
    (t j : Fin m) (hne : t ≠ j) (h : width (S × R) ≤ M) (x : S × R)
    (C : Circuit (common (Flags E m) S V A R m M))
    (hi : Isolated (E:=E) (V:=V) (A:=A) t h x C)
    (v w : Live E S V A R m) (u : Bits (M-width (S × R))) (ho : v.1.1.1 t = false)
    (z : Space M) :
    run C (emit j h v z) (join (code w) u) =
      if frozen t v = frozen t w then
        run C (emit j h (replace t v x) z) (join (code (replace t w x)) u) else 0 := by
  have he (b : Bits M) :
      run C (emit j h v (ket b)) (join (code w) u) =
      if frozen t v = frozen t w then
        run C (emit j h (replace t v x) (ket b)) (join (code (replace t w x)) u) else 0 := by
    obtain ⟨p,s,rfl⟩ := complete_port hc h b
    rw [emit_word,emit_word,hi (replace j v p) w s u ho,frozen_replace _ _ _ _ hne,commute _ _ _ _ _ hne]
  rw [← expand z]
  simp only [map_sum,map_smul,coordinate_sum,PiLp.smul_apply,he]
  split <;> simp_all only [if_true,if_false,smul_zero,Finset.sum_const_zero]

theorem isolated (hc : Function.Surjective (fun x : S × R => code x))
    (t : Fin m) (h : width (S × R) ≤ M) (x : S × R)
    (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D) (ts : List (Fin m)) :
    Isolated (E:=E) (V:=V) (A:=A) t h x (sweep E S V A R h D ts) := by
  induction ts with
  | nil => exact fun v w s u _ => idle_kernel t v w s u x
  | cons j ts ih =>
    intro v w s u ho
    have hp : sweep E S V A R h D (j::ts) =
        atSlot E S V A R j h D ++ sweep E S V A R h D ts := List.flatMap_cons
    rw [hp,run_append,run_append,dirty_run j h v U D hd,dirty_run j h (replace t v x) U D hd]
    have ha : (replace t v x).1.1.1 j = v.1.1.1 j := rfl
    rw [ha]
    by_cases he : v.1.1.1 j = true
    · have hne : t ≠ j := by rintro rfl; simp [ho] at he
      rw [if_pos he,if_pos he,port_unchanged _ _ _ _ _ _ hne]
      exact isolated_branch hc t j hne h x _ ih v w u ho _
    · rw [if_neg he,if_neg he]
      exact ih v w s u ho

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Signed
section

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

theorem bounded (p : ℕ) (i : Fin (p+1+2)) : |weights p i| ≤ 1 := by
  cases i using Fin.addCases (m:=p+1) (n:=2) with
  | left j =>
    rw [weights,Fin.append_left,abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  | right j => simp [weights]

def decode (p : ℕ) (b : Bits (2*p+4)) :=
  ∑ i, if b (addresses p i) then weights p i else 0

theorem decode_code (w : W p) :
    decode p (code w) =
      (((w.setWidth (p+1)).toNat:ℝ) / 2^p) - if w.msb then 2 else 0 := by
  have he (i : Fin (p+1)) :
      code w (addresses p (i.castAdd 2)) = code (w.setWidth (p+1)) i := by
    rw [addresses,Fin.append_left]
    change w.getLsbD i.val = (w.setWidth (p+1)).getLsbD i.val
    rw [BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and]
  have hs (j : Fin 2) : code w (addresses p (j.natAdd (p+1))) = w.msb := by
    rw [addresses,Fin.append_right,BitVec.msb_eq_getLsbD_last]
    rfl
  rw [decode,Fin.sum_univ_add,← LinearOccupationOracle.number_code,
    MPSCoordinates.number_sum,Nat.cast_sum,Finset.sum_div,sub_eq_add_neg]
  simp only [weights,he,hs,Fin.append_left,Fin.append_right,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    cases code (w.setWidth (p+1)) i <;> simp
  · cases w.msb <;> norm_num

theorem decode_quant (p : ℕ) (hx : |x| ≤ 1) :
    decode p (code (quant p x)) = QueryPrecision.time p x := by
  rw [decode_code,time_sign p hx,← bits_exact p hx,value_bits p hx]
  change ((((BitVec.ofInt (2*p+4) (numer p x)).setWidth (p+1)).toNat:ℝ) / 2^p) -
    (if decide (numer p x < 0) then 2 else 0) = _
  rw [residue (by omega)]
  simp only [decide_eq_true_eq]
  obtain ⟨hl,hu⟩ := numer_range p hx
  have hp : (0:ℤ) < 2^p := by positivity
  split_ifs with hn
  · have he : numer p x % (2:ℤ)^(p+1) = numer p x + 2^(p+1) := by
      have hh : (numer p x + 2^(p+1)) % (2:ℤ)^(p+1) = numer p x % 2^(p+1) := by
        rw [Int.add_emod]; simp
      rw [← hh,Int.emod_eq_of_lt (by rw [pow_succ]; omega) (by omega)]
    rw [he,← Int.cast_natCast,Int.toNat_of_nonneg (by rw [pow_succ]; omega)]
    push_cast
    rw [pow_succ,add_div,mul_div_cancel_left₀ _ (by positivity),add_sub_cancel_right]
  · rw [Int.emod_eq_of_lt (by omega) (by rw [pow_succ]; omega),← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega),sub_zero]

theorem quant_exact (w : W p) : quant p (val w) = w := by
  rw [quant,val,div_mul_cancel₀ _ (by positivity),Int.floor_intCast,BitVec.ofInt_toInt]

theorem decode_fixed (w : W p) (hw : |val w| ≤ 1) :
    decode p (code w) = val w := by
  have h := decode_quant p hw
  rw [QueryPrecision.time,quant_exact] at h
  exact h

end FourierSchur.PulseSlot.Signed

end
end

-- Pulse Sparse Place Matrix
section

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
      t h x (program p l h D) :=
  isolated (full_row k m B κ τ) t h x U D hd (List.finRange m)

theorem inactive_entry (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (x : Signals 1 κ τ × DataRow 0 k m B) (v w : Register p m k l B κ τ)
    (s u : Bits (M-rowWidth k m B κ τ)) (ho : v.1.1.1 t = false) :
    run (program p l h D) (ket (join (code v) s)) (join (code w) u) =
      if frozen t v = frozen t w then
        run (program p l h D) (ket (join (code (replace t v x)) s))
          (join (code (replace t w x)) u) else 0 :=
  by
    have e := program_isolated p l h U D hd t x v w s u ho
    by_cases he : frozen t v = frozen t w
    · simp only [if_pos he] at e ⊢
      exact e
    · simp only [if_neg he] at e ⊢
      exact e

theorem unequal {E S V A R X : Type} (t : Fin m) (v w : Live E S V A R m)
    (g : S → X) (h : g (v.1.2 t) ≠ g (w.1.2 t)) : frozen t v ≠ frozen t w := by
  intro e
  apply h
  exact congrArg g (congrArg Prod.fst (read_frozen t e))

theorem no_leak (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (v w : Register p m k l B κ τ) (s u : Bits (M-rowWidth k m B κ τ))
    (ho : v.1.1.1 t = false) (hne : recover (v.1.2 t) ≠ recover (w.1.2 t)) :
    run (program p l h D) (ket (join (code v) s)) (join (code w) u) = 0 := by
  have hn : frozen t v ≠ frozen t w := unequal t v w recover hne
  rw [inactive_entry h U D hd t (read t v) v w s u ho,if_neg hn]

theorem first_no_leak (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (i : Input p m k l κ τ) (w : Register p m k l B κ τ) (u : Bits (M-rowWidth k m B κ τ))
    (ho : slots (frame K i.2) t = none)
    (hne : recover ((first K B i).1.2 t) ≠ recover (w.1.2 t)) :
    run (program p l h D) (padded M (first K B i)) (join (code w) u) = 0 := by
  rw [padded,ReachPad_add,clean_ket]
  exact no_leak h U D hd t (first K B i) w _ u
    (inactive _ _ (fun a ha => by rw [ho] at ha; contradiction)) hne

theorem second_no_leak (K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (i : Input p m k l κ τ) (w : Register p m l k B κ τ) (u : Bits (M-rowWidth l m B κ τ))
    (ho : slots (frame K i.2) t = none)
    (hne : recover ((second K B i).1.2 t) ≠ recover (w.1.2 t)) :
    run (program p k h D) (padded M (second K B i)) (join (code w) u) = 0 := by
  rw [padded,ReachPad_add,clean_ket]
  exact no_leak h U D hd t (second K B i) w _ u
    (inactive _ _ (fun a ha => by rw [ho] at ha; contradiction)) hne

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Signed Schedule
section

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
        run (selected V (t ∘ a) is) (split (front p M) ψ t) := by
  induction is with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := controlled_digit (a i) (V i)
    refine ⟨D++C,?_,?_⟩
    · rw [append_cost,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add hC (hD.trans (Nat.mul_le_mul_left 22 (hV i)))
    · intro ψ t
      rw [run_append,hc,hd,selected_cons,run_append]
      rfl

theorem signed_controls (p : ℕ) (dual : Bool) (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |t| ≤ 1 → specific k l j d dual t B δ) :
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ C : Circuit (2*p+4+M), C.length ≤ (p+3)*(22*B) ∧
      ∀ (u : Bits (2*p+4)) (v : State k l j d) (ψ : Space (2*p+4+M)),
      split (front (2*p+4) M) ψ u = ReachPad hw (data v) →
      ‖split (front (2*p+4) M) (run C ψ) u -
        ReachPad hw (data (evolution k l j d dual (decode p u) v))‖ ≤
        ‖v‖ * (((p+3:ℕ):ℝ)*δ) := by
  have ht (i : Fin (p+1+2)) :
      ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit M,
        V.length ≤ B ∧ ∀ v : State k l j d,
          ‖defect V hw (data v) (data (evolution k l j d dual (weights p i) v))‖ ≤ ‖v‖*δ := by
    obtain ⟨M,hw,V,hV,hv⟩ := h _ (bounded p i)
    exact ⟨M,hw,V,hV,arbitrary_norm dual _ V hw hv⟩
  obtain ⟨M,hw,V,hV⟩ := common_width (weights p) data
    (fun t v => evolution k l j d dual t v) ht
  obtain ⟨C,hC,hc⟩ := read_list (addresses p) V (fun i => (hV i).1) (List.finRange (p+1+2))
  rw [List.length_finRange] at hC
  refine ⟨M,hw,C,hC,?_⟩
  intro u v ψ hψ
  have he := selected_error (weights p) (fun t v => evolution k l j d dual t v)
    (evolution_zero dual) (evolution_add dual) (evolution_norm dual) data hw V hδ
    (fun i => (hV i).2) (u ∘ addresses p) (List.finRange (p+1+2)) v
  have hu : angle (weights p) (u ∘ addresses p) (List.finRange (p+1+2)) = decode p u :=
    (Fin.sum_univ_def _).symm
  rw [List.length_finRange,hu] at he
  rw [hc,hψ]
  exact he

end FourierSchur.PulseSlot.Signed

end
end

-- Pulse Sparse Bridge Kernel
section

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

theorem trace_nil (v w : Live E S V A R m) : trace v w [] = [] := rfl

theorem trace_cons (t : Fin m) (ts : List (Fin m)) (v w : Live E S V A R m) :
    trace v w (t::ts) =
      if v.1.1.1 t then (read t v,read t w)::trace v w ts else trace v w ts := by
  unfold trace
  rw [List.filterMap_cons]
  cases h : v.1.1.1 t <;> rfl

theorem fits_nil (v w : Live E S V A R m) : Fits [] v w ↔ v = w := by
  constructor
  · rintro ⟨h,f⟩
    have g (i : Fin m) := f i (Or.inl (List.not_mem_nil))
    obtain ⟨h₀,h₁,h₂⟩ := (show v.1.1 = w.1.1 ∧ v.2.1 = w.2.1 ∧ v.2.2.1 = w.2.2.1 by simpa only [untouched,Prod.mk.injEq] using h)
    refine Prod.ext (Prod.ext h₀ ?_) (Prod.ext h₁ (Prod.ext h₂ ?_))
    · exact funext (fun i => congrArg Prod.fst (g i))
    · exact funext (fun i => congrArg Prod.snd (g i))
  · rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩

theorem fits_skip (t : Fin m) (ts : List (Fin m)) (v w : Live E S V A R m)
    (h : v.1.1.1 t = false) : Fits (t::ts) v w ↔ Fits ts v w := by
  unfold Fits
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases hi : i = t <;> simp [hi,h]

theorem replace_read (j t : Fin m) (v : Live E S V A R m) (x : S × R) (h : j ≠ t) :
    read j (replace t v x) = read j v := by
  simp only [PulseSparsePlace.read,replace,Function.update_of_ne h]

theorem trace_replace (t : Fin m) (ts : List (Fin m)) (v w : Live E S V A R m)
    (x : S × R) (hn : t ∉ ts) : trace (replace t v x) w ts = trace v w ts := by
  apply List.filterMap_congr
  intro j hj
  have he : j ≠ t := fun h => hn (h ▸ hj)
  rw [replace_read _ _ _ _ he]
  rfl

theorem fits_replace (t : Fin m) (ts : List (Fin m)) (v w : Live E S V A R m)
    (x : S × R) (hn : t ∉ ts) (ht : v.1.1.1 t = true) :
    Fits ts (replace t v x) w ↔ x = read t w ∧ Fits (t::ts) v w := by
  constructor
  · rintro ⟨he,h⟩
    have hx := h t (.inl hn)
    simp only [PulseSparsePlace.read,replace,Function.update_self,Prod.mk.eta] at hx
    refine ⟨hx,he,?_⟩
    intro j hj
    have ha : j ≠ t := by
      rintro rfl
      simp [ht] at hj
    rw [← replace_read j t v x ha]
    exact h j (hj.imp_left (fun h₀ g => h₀ (List.mem_cons_of_mem _ g)))
  · rintro ⟨rfl,he,h⟩
    refine ⟨he,?_⟩
    intro j hj
    by_cases ha : j = t
    · subst j
      simp [PulseSparsePlace.read,replace]
    rw [replace_read _ _ _ _ ha]
    exact h j (hj.imp_left (fun h₀ g => h₀ ((List.mem_cons.mp g).resolve_left ha)))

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

theorem duration_code (w : W p) : duration p (code w) = val w := by
  rw [duration,GridFlagAux.bitvec_code]

theorem decoded (b : Bits (2*p+4)) (h : |duration p b| ≤ 1) :
    decode p b = duration p b := by
  have h' := decode_fixed (GridFlagAux.bitvec _ b) h
  rwa [GridFlagAux.code_bitvec] at h'

theorem digits (hL : 240 ≤ L) (hp : p+3 ≤ L^2) (A : ℝ) :
    ((p+3:ℕ):ℝ)*Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have h : ((p+3:ℕ):ℝ) ≤ Real.exp L :=
    (show ((p+3:ℕ):ℝ) ≤ (L:ℝ)^2 by exact_mod_cast hp).trans
      (PaddedTime.power_exp (by omega : 1 ≤ L) (by omega : (2*2)^2 ≤ L))
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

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
          query p k l j d dual hw V (Real.exp (-A*L)) := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := original_circuits hσ (by linarith : 0 < A+1) C
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L ht p hp K d g r hg hr hd k l j hk hl hj hj' dual
  have hL := threshold_start (alphabet_ready (max_le_iff.mp ht).1).1
  obtain ⟨M,hw,V,hV,hv⟩ := signed_controls p dual (Real.exp_pos _).le
    (H L ht K d g r hg hr hd k l j hk hl hj hj' dual)
  refine ⟨M,hw,V,hV,?_⟩
  intro u v ψ hu hψ
  have he := (hv u v ψ hψ).trans (mul_le_mul_of_nonneg_left (digits hL hp A) (norm_nonneg v))
  by_cases hz : v = 0
  · simpa only [hz,map_zero] using he
  rw [decoded u (hu hz)] at he
  exact he

universe u
theorem digital_reference (dual : Bool) (hw : rawBits k l j ≤ M)
    (V : Circuit (2*p+4+M)) {δ : ℝ} (hδ : 0 ≤ δ) (h : query p k l j d dual hw V δ)
    (I : Type u) (v : I → Bits (2*p+4) → State k l j d)
    (hv : ∀ i b, v i b ≠ 0 → |duration p b| ≤ 1)
    (hn : HasSum (fun i => ∑ b, ‖v i b‖^2) 1) :
    let y := fun i b => evolution k l j d dual (duration p b) (v i b)
    let e := fun i => ‖defect V (Nat.add_le_add_left hw (2*p+4))
      (input data (v i)) (input data (y i))‖^2
    Summable e ∧ √(∑' i, e i) ≤ δ := by
  intro y e
  exact coherent_reference data hw V v y hδ hn
    (fun i b ψ hψ => h b (v i b) ψ (hv i b) hψ)

end FourierSchur.PulseSlot.Signed

end
end

-- Pulse Sparse Bridge Entry
section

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
      (fun i : X × Bits n => tailBits h (code i.1) i.2) := by
  subst M
  constructor
  · rintro ⟨x,s⟩ ⟨y,u⟩ he
    obtain ⟨rfl,rfl⟩ := (PulseSparsePlace.joined_eq x y s u).mp he
    rfl
  · intro z
    obtain ⟨v,s,rfl⟩ := PulseSparsePlace.tail_surj (rfl : width X+n = _) z
    obtain ⟨x,rfl⟩ := hc v
    exact ⟨⟨x,s⟩,rfl⟩

theorem tail_sum [Fintype X] (hc : Function.Surjective (fun x : X => code x))
    (h : width X+n = M) (f : Bits M → ℂ) :
    ∑ z, f z = ∑ x : X, ∑ s : Bits n, f (tailBits h (code x) s) := by
  rw [← Fintype.sum_prod_type' (f:=fun x s => f (tailBits h (code x) s))]
  exact (Equiv.sum_comp (Equiv.ofBijective _ (tail_bijective hc h)) f).symm

variable [Fintype (S × R)]

theorem emit_sum (hc : Function.Surjective (fun x : S × R => code x))
    (t : Fin m) (h : width (S × R) ≤ M) (v : Live E S V A R m)
    (C : Circuit (common (PulseSparsePlace.Flags E m) S V A R m M))
    (y : Bits (common (PulseSparsePlace.Flags E m) S V A R m M)) (z : Space M) :
    run C (emit t h v z) y =
      ∑ x : S × R, ∑ s : Bits (M-width (S × R)),
        z (tailBits (Nat.add_sub_of_le h) (code x) s) *
        run C (ket (join (code (replace t v x)) s)) y := by
  conv_lhs => rw [← expand z]
  simp only [map_sum,map_smul,coordinate_sum,PiLp.smul_apply,smul_eq_mul]
  rw [tail_sum hc (Nat.add_sub_of_le h)]
  simp only [emit_word]

theorem reduce_active (hc : Function.Surjective (fun x : S × R => code x))
    (t : Fin m) (ts : List (Fin m)) (hn : t ∉ ts) (h : width (S × R) ≤ M)
    (U : Circuit M) (C : Circuit (common (PulseSparsePlace.Flags E m) S V A R m M))
    (v w : Live E S V A R m) (ht : v.1.1.1 t = true)
    (s u : Bits (M-width (S × R)))
    (ih : ∀ (v' : Live E S V A R m) (s' : Bits (M-width (S × R))),
      run C (ket (join (code v') s')) (join (code w) u) =
      if Fits ts v' w then transfer h U (trace v' w ts) s' u else 0) :
    run C (emit t h v (run U (ket (portBits t h v s)))) (join (code w) u) =
      if Fits (t::ts) v w then transfer h U (trace v w (t::ts)) s u else 0 := by
  rw [emit_sum hc,trace_cons,if_pos ht,transfer]
  simp only [ih,fits_replace t ts v w _ hn ht,trace_replace t ts v w _ hn]
  by_cases he : Fits (t::ts) v w
  · rw [if_pos he,Finset.sum_eq_single (read t w)]
    · simp only [he,and_self,if_true,portBits,PulseSparsePlace.read]
    · intro x _ hx
      simp [hx]
    · simp
  · simp [he]

end FourierSchur.PulseSparseBridge

end
end

-- Pulse Sparse Bridge Sweep
section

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
      if Fits ts v w then transfer h U (trace v w ts) s u else 0 := by
  induction ts generalizing v s with
  | nil =>
    change ket (join (code v) s) (join (code w) u) = _
    rw [fits_nil,trace_nil,transfer]
    simp only [ket,EuclideanSpace.single,PiLp.single_apply,PulseSparsePlace.joined_eq]
    by_cases he : v = w
    · subst v
      simp
    · simp [he,Ne.symm he]
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := List.nodup_cons.mp hn
    have hp : sweep E S V A R h D (t::ts) =
        atSlot E S V A R t h D ++ sweep E S V A R h D ts := List.flatMap_cons
    rw [hp,run_append,PulseSparsePlace.dirty_run t h v U D hd]
    cases hh : v.1.1.1 t with
    | true =>
      rw [if_pos rfl]
      exact reduce_active hc t ts ht h U _ v w hh s u (ih hs)
    | false =>
      rw [if_neg (by decide),fits_skip t ts v w hh,trace_cons,if_neg (show v.1.1.1 t ≠ true by simp [hh])]
      exact ih hs v s

def Agree (v w : Live E S V A R m) : Prop :=
  untouched v = untouched w ∧ ∀ t, v.1.1.1 t = false → PulseSparsePlace.read t v = PulseSparsePlace.read t w

omit [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R] in
theorem fits_all (v w : Live E S V A R m) : Fits (List.finRange m) v w ↔ Agree v w := by
  simp [Fits,Agree]

theorem program_entry (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (v w : Register p m k l B κ τ)
    (s u : Bits (M-rowWidth k m B κ τ)) :
    run (program p l h D) (ket (join (code v) s)) (join (code w) u) =
      if Agree v w then transfer h U (trace v w (List.finRange m)) s u else 0 := by
  let _ : ∀ n : ℕ, Fintype (BitVec n) := fun n =>
    Fintype.ofEquiv _ (BitVec.equivFin (m:=n)).toEquiv.symm
  have he := sweep_entry (PulseSparsePlace.full_row k m B κ τ) h U D hd (List.finRange m)
    (List.nodup_finRange m) v w s u
  rw [fits_all] at he
  exact he

end FourierSchur.PulseSparseBridge

end
end

-- Pulse Sparse Bridge Action
section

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
    ‖defect U h x y‖^2 = ‖y‖^2 - 2 * (coeff h U x y).re + ‖x‖^2 := by
  rw [defect,norm_sub_rev,norm_sub_sq (𝕜:=ℂ),LinearIsometryEquiv.norm_map,
    LinearIsometry.norm_map,LinearIsometry.norm_map,RCLike.re_to_complex]
  rfl

theorem scaled {u : Space (width L)} {v : Space (width R)}
    (h : Matches x y u v) (a : ℂ) : Matches x y (a • u) (a • v) := by
  obtain ⟨I,fi,f,z,rfl,rfl⟩ := h
  exact ⟨I,fi,f,fun i => a * z i,by simp only [state,Finset.smul_sum,mul_smul]; simp⟩

theorem matches_zero (x : X → L) (y : X → R) : Matches x y 0 0 :=
  ⟨Empty,inferInstance,Empty.elim,fun _ => 0,by simp [state]⟩

variable {h : width R ≤ M} {e : width L ≤ N} {D : Circuit M} {C : Circuit N}

theorem matches_norm (hc : SameError x y h D e C) {u : Space (width L)} {v : Space (width R)}
    (hm : Matches x y u v) : ‖u‖ = ‖v‖ := by
  have g := hc _ _ _ _ hm (matches_zero x y)
  simpa only [defect,map_zero,sub_zero,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map] using g

theorem coeff_re (hc : SameError x y h D e C) {u u' : Space (width L)} {v v' : Space (width R)}
    (hu : Matches x y u v) (hv : Matches x y u' v') :
    (coeff e C u u').re = (coeff h D v v').re := by
  have g := congrArg (fun z : ℝ => z^2) (hc _ _ _ _ hu hv)
  rw [defect_square,defect_square,matches_norm hc hu,matches_norm hc hv] at g
  linarith

theorem coeff_im (h : n ≤ N) (C : Circuit N) (u v : Space n) :
    (coeff h C u (Complex.I • v)).re = (coeff h C u v).im := by
  simp [coeff,map_smul,inner_smul_left]

theorem matches_coeff (hc : SameError x y h D e C)
    {u u' : Space (width L)} {v v' : Space (width R)}
    (hu : Matches x y u v) (hv : Matches x y u' v') :
    coeff e C u u' = coeff h D v v' := by
  refine Complex.ext (coeff_re hc hu hv) ?_
  rw [← coeff_im,← coeff_im]
  exact coeff_re hc hu (scaled hv Complex.I)

def entry {A : Type} [Encoding A] (h : width A ≤ N) (U : Circuit N) (x y : A) :=
  coeff h U (ket (code x)) (ket (code y))

theorem entry_eq (hc : SameError x y h D e C) (i j : X) :
    entry e C (x i) (x j) = entry h D (y i) (y j) :=
  matches_coeff hc (basis_matches x y i) (basis_matches x y j)

theorem entry_tail {A : Type} [Encoding A] (U : Circuit (width A + n)) (x y : A) :
    entry (Nat.le_add_right (width A) n) U x y =
      run U (ket (join (code x) (zeros n))) (join (code y) (zeros n)) := by
  rw [entry,coeff,ReachPad_add,clean_ket,clean_ket]
  exact ExactThree.ket_inner _ _

end FourierSchur.PulseSparseBridge

end
end

-- Pulse Sparse Bridge Support
section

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
    entry e C (x i) (x j) = formula h U (y i) (y j) := by
  obtain ⟨D,_,hd,he⟩ := hc
  rw [entry_eq he i j,entry_tail]
  exact program_entry h U D hd (y i) (y j) (zeros _) (zeros _)

theorem agree_of_ne {h : rowWidth k m B κ τ ≤ M} {U : Circuit M}
    {v w : Register p m k l B κ τ} (hn : formula h U v w ≠ 0) :
    Agree v w := by
  by_contra he
  exact hn (if_neg he)

variable {c d : Header τ} {q r : Frame p (4*κ) m K} {v w : Spare p l} {x y : Source p 0 k}

theorem keys_agree (ha : Agree (wired B c q v x) (wired B d r w y)) (t : Fin m) :
    ((opened q).2.1 t).1 = ((opened r).2.1 t).1 :=
  congrFun (congrArg (fun z => z.1.2.2.2) ha.1) t

theorem passive_equal (ha : Agree (wired B c q v x) (wired B d r w y))
    (a : Word p) (ho : a ∉ occupied q.q)
    (t : Fin m) (hk : ((opened q).2.1 t).1 = key a) : q.x a = r.x a := by
  have ht : selected q t = false := by
    by_contra! he
    obtain ⟨_,b,hb,hk'⟩ := (selected_iff _ _).mp (Bool.eq_true_of_not_eq_false he)
    exact ho (key_inj (hk'.symm.trans hk) ▸ hb)
  have ht' := (keys_agree ha t).symm.trans hk
  have hz : signal c ((opened q).2.1 t).2 = signal d ((opened r).2.1 t).2 :=
    congrArg Prod.fst (ha.2 t ht)
  have hh := congrArg recover hz
  rwa [recover_signal,recover_signal,((opened_rep q).value t a hk).2,
    ((opened_rep r).value t a ht').2] at hh

theorem outside (ha : Agree (wired B c q v x) (wired B d r w y)) :
    ∀ a, a ∉ occupied q.q → q.x a = r.x a := by
  intro a ho
  by_cases hq : q.x a = 0
  · by_cases hr : r.x a = 0
    · exact hq.trans hr.symm
    obtain ⟨t,ht⟩ := (opened_rep r).hit a ((visible_ok r).1 ((mem_support _ _).mpr hr))
    exact passive_equal ha a ho t ((keys_agree ha t).trans (congrArg Prod.fst ht))
  · obtain ⟨t,ht⟩ := (opened_rep q).hit a ((visible_ok q).1 ((mem_support _ _).mpr hq))
    exact passive_equal ha a ho t (congrArg Prod.fst ht)

theorem growth (ha : Agree (wired B c q v x) (wired B d r w y)) :
    (support r.x).card ≤ (support q.x).card + K :=
  (Finset.card_le_card (acquired _ _ _ (outside ha))).trans (domain_le _ _)

end FourierSchur.PulseSparseBridge

end
end

-- Pulse Sparse Bridge Order
section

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
    (List.finRange m).filterMap (slots z) = addresses z.q := by
  have hs : ((List.finRange m).filterMap (slots z)).Pairwise (· < ·) := by
    refine (List.sortedLT_finRange m).pairwise.filterMap (slots z) ?_
    intro i j hij a hi b hj
    have ha := ((slots_iff _ _ _).mp hi).2
    have hb := ((slots_iff _ _ _).mp hj).2
    have he : key a ≤ key b := ha ▸ hb ▸ (opened_rep z).sorted hij.le
    have hn : a ≠ b := fun h => hij.ne ((opened_rep z).unique i j a ha (h ▸ hb))
    exact lt_of_le_of_ne he hn
  apply hs.eq_of_mem_iff (occupied z.q).sortedLT_sort.pairwise
  intro a
  rw [List.mem_filterMap,Finset.mem_sort]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨h,hk⟩ := (slots_iff _ _ _).mp hi
    obtain ⟨_,b,hb,he⟩ := (selected_iff _ _).mp h
    exact key_inj (he.symm.trans hk) ▸ hb
  · intro ha
    obtain ⟨i,hi,_⟩ := slots_complete z hz a ha
    exact ⟨i,List.mem_finRange i,hi⟩

def subword (m B : ℕ) (a : Word p) (x : Source p 0 k) : DataRow 0 k m B :=
  (PulseRoute.num (k+m) (packed a x).1.card, fun j =>
    if h : (packed a x).1.card ≤ B ∧ j.val < (packed a x).1.card then
      Fin.cast (pow_succ' 2 0).symm ((packed a x).2.2 ⟨j.val,h.2⟩) else 0)

def addressPort (m B : ℕ) (c : Header τ) (z : Modes p (4*κ)) (x : Source p 0 k)
    (a : Word p) : Signals 1 κ τ × DataRow 0 k m B :=
  (signal c (z a),subword m B a x)

theorem read_port (B : ℕ) (c : Header τ) (z : Frame p (4*κ) m K) (v : Spare p l)
    (x : Source p 0 k) (t : Fin m) (a : Word p) (ht : slots z t = some a) :
    read t (wired B c z v x) = addressPort m B c z.x x a := by
  obtain ⟨_,hs,hl,hb⟩ := current B c z v x t a ht
  refine Prod.ext hs (Prod.ext (Fin.ext ?_) (funext (fun j => Fin.ext ?_)))
  · have hk : (packed a x).1.card ≤ k + m :=
      (by simpa using (Finset.card_le_univ (packed a x).1) :
        (packed a x).1.card ≤ k).trans (Nat.le_add_right _ _)
    exact hl.trans (min_eq_left hk).symm
  · refine (hb j).trans ?_
    simp only [addressPort,subword]
    split <;> rfl

theorem trace_ordered (B : ℕ) (c d : Header τ) (z w : Frame p (4*κ) m K)
    (v v' : Spare p l) (x y : Source p 0 k)
    (hz : blocked z = false) (he : slots z = slots w) :
    trace (wired B c z v x) (wired B d w v' y) (List.finRange m) =
      (addresses z.q).map (fun a =>
        (addressPort m B c z.x x a,addressPort m B d w.x y a)) := by
  rw [← chronological _ hz,List.map_filterMap]
  unfold trace
  apply congrArg (fun f => (List.finRange m).filterMap f)
  funext t
  change (if selected z t then _ else _) = _
  cases h : slots z t with
  | none =>
    have hn : selected z t ≠ true := by
      intro ht
      simp [slots,ht] at h
    rw [if_neg hn]
    rfl
  | some a =>
    have ht := ((slots_iff _ _ _).mp h).1
    rw [if_pos ht,read_port B c z v x t a h,read_port B d w v' y t a (he ▸ h)]
    rfl

end FourierSchur.PulseSparseBridge

end
end
