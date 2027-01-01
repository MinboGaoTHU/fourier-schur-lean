import FourierSchur.PulseGeneration.GuardBank
import FourierSchur.SparsePulses.SampleFull

-- Digital Pulse Edge TM Trace
section

/-! A derivation records the literal sublists substituted for calls.
Only physical placement, permutation and sequential composition can
move a call. All remaining leaves are individual one- or two-wire gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 930
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Control
open PulseRoutePlace (relabel relabel_length)
open PulseCompact (beside defect)
open SmallAmplifyTM (copies copies_succ)
open scoped Classical
variable {n m N k K b q a u : ℕ} {T : Circuit n} {U V : Circuit N}

inductive Trace {n : ℕ} (T : Circuit n) : {M : ℕ} → Circuit M → ℕ → Prop
  | empty {M : ℕ} : Trace T ([] : Circuit M) 0
  | elementary {M : ℕ} (g : Gate M) : Trace T [g] 0
  | call : Trace T T 1
  | join {M i j : ℕ} {U V : Circuit M} :
      Trace T U i → Trace T V j → Trace T (U ++ V) (i+j)
  | atWires {M H a i : ℕ} {U : Circuit M} (e : Layout H M a) :
      Trace T U i → Trace T (place e U) i
  | permute {M H i : ℕ} {U : Circuit M} (e : Fin M ≃ Fin H) :
      Trace T U i → Trace T (relabel e U) i

theorem primitive (T : Circuit n) (U : Circuit N) : Trace T U 0 := by
  induction U with
  | nil => exact .empty
  | cons g l ih => exact Trace.join (.elementary g) ih

theorem charged (h : Trace T U q) : q*T.length ≤ U.length := by
  induction h with
  | empty => simp
  | elementary => simp
  | call => simp
  | join _ _ hi hj => rw [Nat.add_mul,append_cost]; exact Nat.add_le_add hi hj
  | atWires _ _ hi => rw [place_length]; exact hi
  | permute _ _ hi => rw [relabel_length]; exact hi

theorem unmarked (h : Trace T U q) (hp : U.length ≤ k+q*T.length) :
    ∃ m ≤ k, U.length = m + q*T.length := by
  have := charged h
  exact ⟨U.length-q*T.length,by omega,by omega⟩

theorem inverted (h : Trace T U q) : Trace (dagger T) (dagger U) q := by
  induction h with
  | empty => exact .empty
  | elementary g => exact .elementary g.dagger
  | call => exact .call
  | join _ _ hi hj =>
    unfold dagger
    rw [List.reverse_append,List.map_append,Nat.add_comm]
    exact .join hj hi
  | atWires e _ hi =>
    have he {m N a : ℕ} (L : Layout m N a) (W : Circuit N) :
        dagger (place L W) = place L (dagger W) := by
      simp only [dagger,place,← List.map_reverse,List.map_map]
      rfl
    rw [he]
    exact .atWires e hi
  | permute e _ hi =>
    have he {m N : ℕ} (L : Fin N ≃ Fin m) (W : Circuit N) :
        dagger (relabel L W) = relabel L (dagger W) := by
      simp only [dagger,relabel,← List.map_reverse,List.map_map]
      rfl
    rw [he]
    exact .permute e hi

theorem replicate (h : Trace T U k) (q : ℕ) : Trace T (copies U q) (q*k) := by
  induction q with
  | zero => rw [Nat.zero_mul]; exact .empty
  | succ q ih => rw [copies_succ,Nat.succ_mul]; exact .join ih h

theorem both_sides (P : Circuit N) (h : Trace T U q) : Trace T (P ++ U ++ dagger P) q := by
  simpa only [Nat.zero_add,Nat.add_zero] using
    Trace.join (Trace.join (primitive T P) h) (primitive T (dagger P))

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Trace Device
section

/-! Recover the q calls inside the printed device and preserve them through clean conjugations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 930
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Control
open PulseRoutePlace (relabel relabel_length)
open PulseCompact (beside defect)
open SmallAmplifyTM (copies copies_succ)
open scoped Classical
variable {n m N k K b q a u : ℕ} {T : Circuit n} {U V : Circuit N}
open SmallUniform (widen widen_run widen_length)
variable {H M B : ℕ} {X : Type}

theorem shifted (h : Trace T U q) (e : N ≤ M) : Trace T (widen e U) q :=
  Trace.atWires _ h

theorem chained {α : Type} {D : α → Circuit N} (h : ∀ j, Trace T (D j) q)
    (l : List α) : Trace T (PulseGrid.chain D l) (l.length*q) := by
  induction l with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact .empty
  | cons j l ih =>
    rw [List.length_cons,Nat.succ_mul,PulseGrid.chain]
    exact .join ih (h j)

theorem surrounding (D : Circuit N) {F : Circuit (N+1)} (h : Trace T F q) :
    Trace T (controlledAround D F) q := by
  simpa only [Nat.zero_add,Nat.add_zero,controlledAround] using
    Trace.join (Trace.join (primitive T (place (flat N 1) D)) h)
      (primitive T (place (flat N 1) (dagger D)))

theorem selected_calls (a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Trace F (selected a q P F) q := by
  have ht : Trace F (copies F q) q := by simpa only [Nat.mul_one] using replicate (Trace.call (T:=F)) q
  exact surrounding _ (Trace.atWires _ ht)

theorem device_calls (K b a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    Trace F (device K b a q P F) q := by
  have h : Trace F (copies (selected a q P F) 1) q := by
    simpa only [Nat.one_mul] using replicate (selected_calls a q P F) 1
  exact both_sides (test (K+b^2) (b^2+1) (span a H N))
    (shifted (Trace.atWires (select _ _) h) (fits _ _))

theorem conjugate {x : X → Space k} {y : X → Space m}
    (pre : Reach x y B) (h : m ≤ N) (ht : Trace T U q) :
    ∃ M, ∃ e : k ≤ M, ∃ V : Circuit M, V.length ≤ 2*B + U.length ∧ Trace T V q ∧
      ∀ i j, ‖defect V e (x i) (x j)‖ = ‖defect U h (y i) (y j)‖ := by
  obtain ⟨W,hx,hy,_,_,c,hc,he⟩ := pre
  have hw : W ≤ max W N := le_max_left _ _
  have hu : N ≤ max W N := le_max_right _ _
  let p := widen hw c
  let v := widen hu U
  refine ⟨max W N,hx.trans hw,p ++ v ++ dagger p,?_,both_sides p (shifted ht hu),?_⟩
  · rw [append_cost,append_cost,dagger_cost]
    dsimp only [p,v]
    rw [widen_length,widen_length]
    omega
  have hprep (i) : run p (ReachPad (hx.trans hw) (x i)) = ReachPad (h.trans hu) (y i) := by
    rw [← ReachPad_comp hx hw,show p = widen hw c by rfl,widen_run,he,ReachPad_comp hy hw]
  intro i j
  rw [defect,defect,run_append,run_append,run_dagger,
    ← (run p).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,hprep,hprep,
    ← ReachPad_comp h hu,show v = widen hu U by rfl,widen_run,
    ← ReachPad_comp h hu,← map_sub,LinearIsometry.norm_map]

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Trace Process
section

/-! A simultaneous error estimate and a syntactic record of every marked call in the executed list. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 930
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Control
open PulseRoutePlace (relabel relabel_length)
open PulseCompact (beside defect)
open SmallAmplifyTM (copies copies_succ)
open scoped Classical
open HaarTail PulseCompact PulseGrid
open scoped Real
universe ι
variable {n m M B P j q : ℕ} {α X : Type} {R₀ : Circuit j}
def Certified (R₀ : Circuit j) (q : ℕ) (f : X → Space n) (R : X → X) (D : α → List α → X → ℝ)
    (steps P : ℕ) : Prop :=
  ∃ M, ∃ e : n ≤ M, ∃ U : Circuit M, U.length ≤ P ∧ Trace R₀ U (steps*q) ∧
    ∀ {I : Type ι} {d : ℕ} (x : I → Fin d → X) (ε : ℝ),
      (∀ (a : α) (as : List α), let E := fun i => ∑ z, (D a as (x i z))^2
        Summable E ∧ √(∑' i, E i) ≤ ε) →
      CoherentBound (fun i z => defect U e (f (x i z)) (f (R (x i z)))) (steps*ε)

theorem Certified.conjugate {f : X → Space n} {g : X → Space m} {R : X → X}
    {D : α → List α → X → ℝ} {s : ℕ} (h : Certified.{ι} R₀ q g R D s P) (pre : Reach f g B) :
    Certified.{ι} R₀ q f R D s (2*B+P) := by
  obtain ⟨W,e,U,hU,tr,H⟩ := h
  obtain ⟨V,j,C,hC,tr',he⟩ := Guard.conjugate pre e tr
  refine ⟨V,j,C,hC.trans (Nat.add_le_add_left hU _),tr',?_⟩
  intro I d x ε hx
  simp only [CoherentBound,he]
  exact H x ε hx

theorem Certified.weaken {f : X → Space n} {R : X → X}
    {D : α → List α → X → ℝ} {s P' : ℕ} (h : Certified.{ι} R₀ q f R D s P) (hP : P ≤ P') :
    Certified.{ι} R₀ q f R D s P' := by
  obtain ⟨W,e,U,hU,tr,H⟩ := h
  exact ⟨W,e,U,hU.trans hP,tr,H⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sequence_calls (f : E → Space n) (T : α → E ≃ₗᵢ[ℂ] E) (D : α → E → ℝ)
    (as : List α) (e : n ≤ M) (U : α → Circuit M) (hc : ∀ a, (U a).length ≤ P)
    (h : ∀ a v, ‖defect (U a) e (f v) (f (T a v))‖ = D a v) (tr : ∀ a, Trace R₀ (U a) q) :
    Certified.{ι} R₀ q f (fun x => groupProduct T as x) (fun a l x => D a (groupProduct T l x))
      as.length (as.length*P) := by
  refine ⟨M,e,chain U as,chain_cost U as hc,chained tr as,?_⟩
  intro I d x ε hx
  let v := fun (l : List α) (i : I) (z : Fin d) => ReachPad e (f (groupProduct T l (x i z)))
  have H (l : List α) (a : α) : CircuitBound (U a) (v l) (v (a::l)) ε := by
    change CoherentBound (fun i z => defect (U a) e (f (groupProduct T l (x i z)))
      (f (T a (groupProduct T l (x i z))))) ε
    simp only [CoherentBound,h]
    exact hx a l
  exact chain_error U as v H

variable {g : ℕ}

theorem all_calls (f : E → Space n) (T : Fin g → E ≃ₗᵢ[ℂ] E) (D : Fin g → E → ℝ)
    (e : n ≤ M) (U : Fin g → Circuit M) (hc : ∀ a, (U a).length ≤ P)
    (h : ∀ a v, ‖defect (U a) e (f v) (f (T a v))‖ = D a v)
    (tr : ∀ a, Trace R₀ (U a) q) (y : E → Space m) (pre : Reach y f B) :
    Certified.{ι} R₀ q y (fun x => groupProduct T Finset.univ.toList x) (fun a l x => D a (groupProduct T l x))
      g (2*B+g*P) := by
  have hs := sequence_calls.{ι} f T D Finset.univ.toList e U hc h tr
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_fin] at hs
  exact hs.conjugate pre

theorem Certified.pointwise {f : X → Space n} {s : ℕ} {R : X → X} {D : α → List α → X → ℝ}
    (h : Certified.{0} R₀ q f R D s P) (budget : X → ℝ)
    (hb : ∀ x, 0 ≤ budget x) (he : ∀ a as x, (D a as x)^2 ≤ (budget x)^2) :
    ∃ M, ∃ e : n ≤ M, ∃ V : Circuit M, V.length ≤ P ∧ Trace R₀ V (s*q) ∧
      ∀ x, ‖defect V e (f x) (f (R x))‖ ≤ s * budget x := by
  obtain ⟨M,e,V,hV,tr,H⟩ := h
  refine ⟨M,e,V,hV,tr,?_⟩
  intro x
  have h₁ (a : α) (as : List α) :
      let E := fun _ : Unit => ∑ _z : Fin 1, (D a as x)^2
      Summable E ∧ √(∑' i, E i) ≤ budget x := by
    intro E
    refine ⟨(hasSum_fintype _).summable,?_⟩
    simp only [E,tsum_fintype,Fintype.sum_unique]
    exact (Real.sqrt_le_iff.mpr ⟨hb x,he a as x⟩)
  have h₂ := (H (fun _ : Unit => fun _ : Fin 1 => x) (budget x) h₁).2
  simpa only [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] using h₂

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Trace Row
section

/-! Track the actual controlled block through raw compaction and the empty-row flag. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 930
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Control
open PulseRoutePlace (relabel relabel_length)
open PulseCompact (beside defect)
open SmallAmplifyTM (copies copies_succ)
open scoped Classical
variable {n m N k K b q a u : ℕ} {T : Circuit n} {U V : Circuit N}
open BitCircuit PulseSlot PulseCompact RoutingRecord
open SmallCycleControl (tagged)
open PulseRoute RoutingCircuit
variable {d r κ τ w p M : ℕ}
theorem row_payload (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K r b κ τ ≤ N) (U : Circuit N) (tr : Trace T U q) :
    ∃ M, ∃ e : width (Raw d u r b κ τ) ≤ M, ∃ V : Circuit M,
      V.length ≤ 2 * PulseSlot.price K d u r b κ τ + U.length ∧ Trace T V q ∧
      ∀ x y : Slice K d r κ τ, x.control = y.control →
        ‖defect V e (x.source b hu hp) (y.source b hu hp)‖ =
          ‖defect U h (x.target hr hb) (y.target hr hb)‖ := by
  let m := width (Arithmetic.Input r κ τ)
  obtain ⟨M,e,V,hv,tv,he⟩ := conjugate (Slice.prepare hd hu hp hr hb)
    (Nat.add_le_add_left h m) (show Trace T (beside m U) q from Trace.atWires _ tr)
  rw [beside_length] at hv
  refine ⟨M,e,V,hv,tv,?_⟩
  intro x y hxy
  rw [he,hxy]
  unfold defect beside tagged
  rw [Reach.pad_front h,Reach.pad_front h,ShuffleLift.slot_run,← map_sub,
    LinearIsometry.norm_map]

theorem row_complete (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b)
    (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N) (U : Circuit N) (tr : Trace T U q) :
    ∃ M, ∃ e : width (Port d u r b κ τ) ≤ M, ∃ V : Circuit M,
      V.length ≤ fullPrice K d u r b κ τ + U.length ∧ Trace T V q ∧
      ∀ x y : Slice K d r κ τ, x.actual → y.actual → x.control = y.control →
        ‖defect V e (x.start b hu hp) (y.start b hu hp)‖ =
          ‖defect U h (x.target hr hb) (y.target hr hb)‖ := by
  obtain ⟨M,hM,W₀,hT,tw,ht⟩ := row_payload hd hu hp hr hb h U tr
  obtain ⟨W,e,V,hv,tv,he⟩ := conjugate (Slice.setup_all (K:=K) b hu hp) hM tw
  refine ⟨W,e,V,by unfold fullPrice; omega,tv,?_⟩
  intro x y hx hy hxy
  exact (he ⟨x,hx⟩ ⟨y,hy⟩).trans (ht x y hxy)

theorem row_compile (k m : ℕ) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N) (tr : Trace T U q) :
    ∃ M, ∃ e : rowWidth k m b w κ τ ≤ M, ∃ V : Circuit M,
      V.length ≤ fullPrice K (2^widthN (k+m)) (2^(w+1)) (2^w) b κ τ + U.length ∧ Trace T V q ∧
      faithful hr hb h U e V :=
  row_complete (d:=2^widthN (k+m)) (by positivity) (cap_letters w) (by positivity) hr hb h U tr

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Trace Routing
section

/-! Actual row locations in both left-to-right and right-to-left routing. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Actual
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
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

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem put_trace (l : ℕ) (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M)
    (hv : Trace R₀ V q₀) (t : Word p) :
    Trace R₀ (put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V t) q₀ := by
  unfold put callOn PulseRoutePlace.placed
  apply Trace.permute
  unfold beside
  exact Trace.atWires _ (Trace.atWires _ hv)

theorem runLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) (tv : Trace R₀ V q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) k l p w b κ τ + 2^p*V.length) := by
  intro op T D
  let f := stageLeft (k:=k) (l:=l) (w:=w) b κ τ hg dual y u
  let G := fun j => PulseCompact.groupCost hr hb h U hg j dual y hk hl u
  let c := put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) (p:=p) l e V
  have hc (j : Word p) : (c j).length ≤ V.length :=
    le_of_eq (put_length (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V j)
  exact all_calls.{u} f T G (Nat.le_add_right _ _) c hc
    (stepLeft (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy u)
    (put_trace (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V tv)
    (inBasisCells κ k l op) (beforeLeft k l p w b κ τ hg dual y u)

theorem runRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) (tv : Trace R₀ V q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) l k p w b κ τ + 2^p*V.length) := by
  intro op T D
  let f := stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y u
  let G := fun j => PulseCompact.groupCost hr hb h U hg j dual y hk hl u
  let c := put (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) (p:=p) k e V
  have hc (j : Word p) : (c j).length ≤ V.length :=
    le_of_eq (put_length (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) k e V j)
  exact all_calls.{u} f T G (Nat.le_add_right _ _) c hc
    (stepRight (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy u)
    (put_trace (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) k e V tv)
    (inBasisCells κ k l op) (beforeRight k l p w b κ τ hg dual y u)

end FourierSchur.PulseSlot.Actual

end
end

-- Digital Pulse Edge TM Trace Dense
section

/-! Actual row locations in both left-to-right and right-to-left routing over all allocated slots. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Actual
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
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

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem dense_run (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N) (tu : Trace R₀ U q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.groupCost hr hb h U hg j dual y hk hl u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (bundlePrice K k l p w b κ τ U.length) := by
  intro op T D
  cases hy : y.1
  · obtain ⟨M,e,V,hV,tv,hf⟩ := row_compile (w:=w) k (2^p) hr hb h U tu
    apply (runLeft.{u} (w:=w) (p:=p) hk hl hr hb h U e V hf tv hg dual y hy u).weaken
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hV) _).trans (le_max_left _ _)
  · obtain ⟨M,e,V,hV,tv,hf⟩ := row_compile (w:=w) l (2^p) hr hb h U tu
    apply (runRight.{u} (w:=w) (p:=p) hk hl hr hb h U e V hf tv hg dual y hy u).weaken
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

end FourierSchur.PulseSlot.Actual

end
end

-- Digital Pulse Edge TM Trace Physical
section

/-! Preserve the exact row list in the basis change and quantify over arbitrary physical vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Scanned
open Guard (Trace Certified both_sides)
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

variable {j₀ : ℕ} {R₀ : Circuit j₀}
theorem dense_table (hg : g = 2^p) (hrg : r = 2^w) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hr hb hw U g q δ)
    (tr : Trace R₀ U q) (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := inBasisCells κ k l op
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ bundlePrice K k l p w b κ τ U.length ∧ Trace R₀ V (g*q) ∧
        ∀ v : W k l g r, ‖defect V e (f v) (f (groupedPulse k l op b t v))‖ ≤
          g * rowBound k l hr op q (frac κ τ) t δ v := by
  intro op f
  let _ : NeZero r := ⟨by rw [hrg]; positivity⟩
  have hg' : ∃ i : ℕ, g = 2^i := ⟨p,hg⟩
  let T := guardedBlock k l op b t
  let D := fun j as v => groupCost hr hb hw U hg' j dual y hk hl t (groupProduct T as v)
  have H : Certified.{0} R₀ q f (fun v => groupedPulse k l op b t v) D g
      (bundlePrice K k l p w b κ τ U.length) := by
    subst g r
    exact PulseSlot.Actual.dense_run.{0} (w:=w) (p:=p) hk hl hr hb hw U tr hg' dual y t
  exact Certified.pointwise H (rowBound k l hr op q (frac κ τ) t δ)
    (row_nonneg (k:=k) (l:=l) hr op q (frac κ τ) t hδ)
    (row_prefix hg' hk hl hr hb hw U hu dual y ht hδ)

theorem physical_table (hg : g = 2^p) (hr : r = 2^w)
    (hk : k ≤ K) (hl : l ≤ K) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hrb hb hw U g q δ)
    (tr : Trace R₀ U q) (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := initialGrid κ k l g r y.2.2.1
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ C : Circuit M,
      C.length ≤ 2*letterCharge k l p y + bundlePrice K k l p w b κ τ U.length ∧ Trace R₀ C (g*q) ∧
        ∀ v : W k l g r, ‖defect C e (f v) (f ((op.groupH k l).U t v))‖ ≤
          totalBound k l hrb op q (frac κ τ) t δ v := by
  intro op f
  obtain ⟨M,e,V,hV,tv,hv⟩ :=
    dense_table hg hr hk hl hrb hb hw U hu tr dual y ht hδ
  let B := letterStep k l κ hg hr y
  refine ⟨M,e,wrap e B V,?_,both_sides _ tv,?_⟩
  · rw [wrap_length,show B.length = _ from letterStep_charge k l κ hg hr y]
    exact Nat.add_le_add_left hV _
  · intro v
    exact (grid_step hg hr dual y t b e V v).trans
      (add_le_add (hv v) le_rfl)

end FourierSchur.DigitalPulse.Edge.Scanned

end
end

-- Digital Pulse Edge TM Trace Price
section

/-! Separate the length of the marked sublists from all auxiliary physical gates. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Scanned
open Guard (Trace Certified both_sides)
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

variable {j₀ : ℕ} {R₀ : Circuit j₀}
open Arithmetic (work digits stageLoad)
open Guard (device device_cost device_length)
variable {H d : ℕ}
theorem aux_charge (K k l p w b q d : ℕ) (y : PulseChoice) {a : ℕ}
    {T : Circuit (N+1)} {P : Circuit H}
    (hp : P.length ≤ stageLoad (2^w) b (2*d) (ticks d) (work d)) :
    2*letterCharge k l p y +
      bundlePrice K k l p w b (2*d) (ticks d) (device K b a q P T).length ≤
        Edge.overhead K k l p w b q d y + (2^p*q)*T.length := by
  have hu : ((device K b a q P ([] : Circuit (0+1))).length:ℝ) ≤
      rowCharge K (2^w) b q d 0 :=
    device_cost K b a q (C:=([] : Circuit 0)) (F:=([] : Circuit (0+1))) hp
      (by simp) (by simp)
  have hs := Nat.cast_le.mp (hu.trans (Nat.le_ceil _))
  rw [device_length,List.length_nil,mul_zero,add_zero] at hs
  rw [bundle_calls,← add_assoc,device_length]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (2^p) (Nat.add_le_add_right hs _)) _).trans_eq
    (by unfold Edge.overhead; ring)

theorem multiplied {A : ℝ} {T : Circuit N} {F : Circuit (N+1)}
    (ht : (T.length:ℝ) ≤ A) (hf : F.length ≤ 22*T.length) (g q : ℕ) :
    g*q*F.length ≤ 22*g*q*⌈A⌉₊ := by
  have hs := Nat.cast_le.mp (ht.trans (Nat.le_ceil _))
  exact (Nat.mul_le_mul_left (g*q) (hf.trans (Nat.mul_le_mul_left _ hs))).trans_eq (by ring)

end FourierSchur.DigitalPulse.Edge.Scanned

end
end
