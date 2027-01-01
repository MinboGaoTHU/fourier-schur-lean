import FourierSchur.PulseGeneration.MatrixInterface
import FourierSchur.PulseGeneration.MatrixOutside
import FourierSchur.PulseGeneration.Trace

-- Digital Pulse Edge TM Matrix Cell
section

/-! Specialize the real-duration error theorem to the generated integer matrix circuit and the actual ordered tensor power. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

open SmallCycleControl (tagged)
open PulseRoutePlace (transport)
open RowMove (combine tagged_order)
open TensorCall (InputWidth)
variable {e a p N : ℕ}

open SmallAmplifyTM (copies copies_succ)
open PulseRoutePlace (relabel padWires defect_norm)
open PulseCompact (defect)
open Arithmetic (Request)
variable {M : ℕ}

open Arithmetic (output gain work bankWord key)
open Requests (index loader)
variable {q g : ℕ} {Z : Arithmetic.Request → ℤ} {P : Circuit M}

open SmallCycleControl (registers Digit)
open PulseCompact (payloadWidth totalWidth)
open PulseSparsePlace (Controls)
open Guard (port machine device selected_controls guarded_error span)
open scoped ShearGatesPhysical
variable {K : ℕ} {δ ε : ℝ} {C : Circuit N} {F : Circuit (N+1)}

abbrev cellOrder (K r b d : ℕ) := enclosing K b (payloadOrder r (2*d) (ticks d) b)
abbrev packet (r b d : ℕ) := inSize r (2*d) (ticks d) b
abbrev inletCount (r d : ℕ) := source r (2*d) (ticks d)
abbrev tensorCount (d : ℕ) := Arithmetic.work d+ticks d+3
abbrev tensor (b d : ℕ) := tensorOrder b (tensorCount d)

theorem timed (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1) {z : ℤ}
    (ha : |gain r q (2*d) (Arithmetic.work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    {hi : packet r b d ≤ M} {ho : inletCount r d + outSize b (tensorCount d) ≤ M}
    {hw : Guard.packetBits b d ≤ N}
    (hp : ∀ (x : Input r (2*d) (ticks d)) (v : Space (letters b)),
      run P (ReachPad hi (tagged (inlet x) v)) =
        ReachPad ho (tagged (inlet x) (tagged (matrix (Guard.table r b d z x)) v)))
    (hc : Guard.Solves hb hw C δ) (x : Timed g r b q d) :
    let T := ordered (tensor b d) hw C
    let W := machine (inletCount r d) q P T
    let h := hi.trans (Nat.le_max_left M (inletCount r d+N))
    let E := payloadState r (2*d) (ticks d) b
    ‖defect W h (E (timedSrc hb x)) (E (timedDst hb x))‖ ≤ margin r b q d δ := by
  let _ : NeZero r := ⟨hr.ne'⟩
  refine (interface_error P hi ho x.reg (Guard.table r b d z x.reg)
    (x.group.initial hb) (x.group.final hb) (hp x.reg) hw C q).trans_le ?_
  exact Guard.solve_word hc hq x.group (x.safe hr hq hd hbd hm ha) (by unfold slack; positivity)

theorem cell (g : ℕ) (hK : 0 < K) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    {z : ℤ} (ha : |gain r q (2*d) (Arithmetic.work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    {hw : Guard.packetBits b d ≤ N}
    (hp : Computes r b (2*d) (ticks d) (Arithmetic.work d) z P)
    (hc : Guard.Solves hb hw C δ) (hf : Controls (ordered (tensor b d) hw C) F)
    (hε : 0 ≤ ε) (he : margin r b q d δ ≤ ε) :
    let U := device K b (inletCount r d) q P F
    let e := cellOrder K r b d
    ∃ h, CellWorks hrb hb (physical_room e.symm h) (logical e h U) g q ε := by
  obtain ⟨hi,ho,ha'⟩ := hp
  let pad := hi.trans (Nat.le_max_left M (inletCount r d+N))
  refine ⟨port K b pad,?_⟩
  apply cell_gate
  intro t
  exact selected (payloadOrder r (2*d) (ticks d) b) Timed.k (timedSrc hb) (timedDst hb)
    hK hε pad (selected_controls (inletCount r d) q P hf)
    (fun x => (timed hr hq hd hb hbd hm ha ha' hc x).trans he) t

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Cells
section

/-! The generated loader, the exact same q ordered controlled tensor sublists and the original real-time CellWorks guarantee. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open scoped Classical
variable {n w j k : ℕ}

open Arithmetic (Input Params)
open ShearGatesWords (Block)
open OriginalAlphabet
open BitCircuit (width code loc code_loc)
open NandCompiler (join left right join_left join_right bits_ext)
variable {r b τ d m : ℕ}
namespace Order

open SmallCycleControl (tagged)
open PulseRoutePlace (transport)
open RowMove (combine tagged_order)
open TensorCall (InputWidth)
variable {e a p N : ℕ}

open SmallAmplifyTM (copies copies_succ)
open PulseRoutePlace (relabel padWires defect_norm)
open PulseCompact (defect)
open Arithmetic (Request)
variable {M : ℕ}

open Arithmetic (output gain work bankWord key)
open Requests (index loader)
variable {q g : ℕ} {Z : Arithmetic.Request → ℤ} {P : Circuit M}

open SmallCycleControl (registers Digit)
open PulseCompact (payloadWidth totalWidth)
open PulseSparsePlace (Controls)
open Guard (port machine device selected_controls guarded_error span)
open scoped ShearGatesPhysical
variable {K : ℕ} {δ ε : ℝ} {C : Circuit N} {F : Circuit (N+1)}

open Arithmetic (digits stageLoad)
open Guard (Trace Solves)
open Requests (shape)

def physical (Z : Arithmetic.Request → ℤ) (K g q d : ℕ) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (cost δ ε : ℝ) : Prop :=
  ∃ N, ∃ C : Circuit N, ∃ F : Circuit (N+1), ∃ hw : Guard.packetBits b d ≤ N,
    let P := loader Z (index r b q d)
    let T := ordered (tensor b d) hw C
    let U := device K b (inletCount r d) q P F
    let e := cellOrder K r b d
    P.length ≤ stageLoad r b (2*d) (ticks d) (Arithmetic.work d) ∧
    (C.length:ℝ) ≤ cost ∧ Solves hb hw C δ ∧ T.length = C.length ∧
    Controls T F ∧ F.length ≤ 22*C.length ∧
    U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length + 2*P.length + q*F.length ∧
    (U.length:ℝ) ≤ rowCharge K r b q d cost ∧
    Trace F U q ∧ Trace (dagger F) (dagger U) q ∧
    ∃ h, Trace F (logical e h U) q ∧
      CellWorks hrb hb (physical_room e.symm h) (logical e h U) g q ε

theorem algorithm_cells {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q : ℕ) (L : ℝ) (hrb : 2*r ≤ b) (hb : 2 ≤ b),
      0 < K → 0 < r → 0 < q → 1 ≤ L → 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := digits A c L
      physical Z K g q d hrb hb (directCharge F B s E b σ A c L)
        (Real.exp (-(A+c+2)*L)) (Real.exp (-A*L)) := by
  obtain ⟨Z,hZ,_,_,hg⟩ := coefficient_plan
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_accepts hσ hA (by linarith : 0 < c)
  refine ⟨Z,hZ,Requests.uniform hZ,Requests.inverse hZ,F,B,s,E,hF,hB,?_⟩
  intro K g r b q L hrb hb hK hr hq hL hL' he hq' d
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hu : 0 < (A+2+4*c+2)/Real.log 2 := by positivity
  obtain ⟨hd,hrd,hbd,hqd,hm,hδ⟩ := fractional hA hc hL (by linarith) hrb hb hq he hq'
  have hz := hg r q d hr hq hrd hqd
  obtain ⟨N,hw,_,C,hc',hc₀⟩ := h b (Arithmetic.work d+ticks d) L hb hL he
    (clock_bound_width hA hc hL hL')
  have hs : Solves hb hw C (Real.exp (-(A+c+2)*L)) := fun x => (hc₀ x).1
  obtain ⟨R,hR,hf⟩ := PulseSparsePlace.control (ordered (tensor b d) hw C)
  rw [ordered_length] at hR
  obtain ⟨hp,hp'⟩ := at_request Z hr hrb hq hd
  obtain ⟨hpad,hcell⟩ := cell g hK hr hq hd hrb hb hbd hm hz hp hs hf (Real.exp_pos _).le hδ
  have ht := Guard.device_calls K b (inletCount r d) q (loader Z (index r b q d)) R
  exact ⟨N,C,R,hw,hp',hc',hs,ordered_length _ _ _,hf,hR,Guard.device_length _ _ _ _ _ _,
    Guard.device_cost K b (inletCount r d) q hp' hc' hR,ht,Guard.inverted ht,hpad,
    Trace.permute _ ht,hcell⟩

end Order

end FourierSchur.DigitalPulse.Edge.Binary

end
end

-- Digital Pulse Edge TM Matrix Physical
section

/-! A second marking counts the whole device as a single unit. Substituting the internal trace counts both marked layers on one and the same physical list. -/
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

variable {j₀ i₀ : ℕ} {R₀ : Circuit j₀}
theorem substitute {U : Circuit N} (h : Trace R₀ U q)
    {V : Circuit M} (hv : Trace U V g) : Trace R₀ V (g*q) := by
  induction hv with
  | empty => rw [Nat.zero_mul]; exact .empty
  | elementary f => rw [Nat.zero_mul]; exact .elementary f
  | call => rw [Nat.one_mul]; exact h
  | join _ _ ha hb => rw [Nat.add_mul]; exact .join ha hb
  | atWires e _ ha => exact .atWires e ha
  | permute e _ ha => exact .permute e ha

theorem dense_marks (hg : g = 2^p) (hrg : r = 2^w) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hr hb hw U g q δ)
    (tr : Trace R₀ U i₀) (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := inBasisCells κ k l op
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ bundlePrice K k l p w b κ τ U.length ∧ Trace R₀ V (g*i₀) ∧
        ∀ v : W k l g r, ‖defect V e (f v) (f (groupedPulse k l op b t v))‖ ≤
          g * rowBound k l hr op q (frac κ τ) t δ v := by
  intro op f
  let _ : NeZero r := ⟨by rw [hrg]; positivity⟩
  have hg' : ∃ i : ℕ, g = 2^i := ⟨p,hg⟩
  let T := guardedBlock k l op b t
  let D := fun j as v => groupCost hr hb hw U hg' j dual y hk hl t (groupProduct T as v)
  have H : Certified.{0} R₀ i₀ f (fun v => groupedPulse k l op b t v) D g
      (bundlePrice K k l p w b κ τ U.length) := by
    subst g r
    exact PulseSlot.Actual.dense_run.{0} (w:=w) (p:=p) hk hl hr hb hw U tr hg' dual y t
  exact Certified.pointwise H (rowBound k l hr op q (frac κ τ) t δ)
    (row_nonneg (k:=k) (l:=l) hr op q (frac κ τ) t hδ)
    (row_prefix hg' hk hl hr hb hw U hu dual y ht hδ)

theorem physical_marks (hg : g = 2^p) (hr : r = 2^w)
    (hk : k ≤ K) (hl : l ≤ K) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hrb hb hw U g q δ)
    (tr : Trace R₀ U i₀) (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := initialGrid κ k l g r y.2.2.1
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ C : Circuit M,
      C.length ≤ 2*letterCharge k l p y + bundlePrice K k l p w b κ τ U.length ∧ Trace R₀ C (g*i₀) ∧
        ∀ v : W k l g r, ‖defect C e (f v) (f ((op.groupH k l).U t v))‖ ≤
          totalBound k l hrb op q (frac κ τ) t δ v := by
  intro op f
  obtain ⟨M,e,V,hV,tv,hv⟩ :=
    dense_marks hg hr hk hl hrb hb hw U hu tr dual y ht hδ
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

-- Digital Pulse Edge TM Matrix Algorithm
section

/-! Matrix-aware Algorithm 7.2. Both directions and arbitrary reference systems use the same explicit row-major matrix circuit and marked sublists. -/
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
universe u
open Binary.Order (ordered tensor cellOrder logical physical_room inletCount algorithm_cells)
open Binary.Requests (shape loader index)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

theorem matrix_algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      0 < K → k ≤ K → l ≤ K → ∀ hb : 2 ≤ b, 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ N, ∃ hw : Guard.widthAt b j ≤ N, ∃ T : Circuit N, ∃ R : Circuit (N+1),
        (T.length:ℝ) ≤ P ∧ Guard.Solves hb hw T (Real.exp (-(A+c+2)*L)) ∧
        PulseSparsePlace.Controls (ordered (tensor b d) hw T) R ∧ R.length ≤ 22*T.length ∧
      let pre := loader Z (index r b q d)
      let U := device K b (inletCount r d) q pre R
      pre.length ≤ stageLoad r b (2*d) (ticks d) (work d) ∧
      U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*pre.length + q*R.length ∧
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        Trace U C g ∧ Trace (dagger U) (dagger C) g ∧
        Trace R C (g*q) ∧ Trace (dagger R) (dagger C) (g*q) ∧
        (∃ m ≤ Edge.overhead K k l p w b q d y, C.length = m + (g*q)*R.length) ∧
        C.length ≤ Edge.overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → W k l g r), Summable (fun i => ‖v i‖^2) →
          (∀ i, Promise k l hrb op q j t (v i)) →
          let x := fun i => f (v i)
          let z := fun i => f ((op.groupH k l).U t (v i))
          let η := √(∑' i, ‖v i‖^2) * (g*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by

  obtain ⟨Z,hZ,hp,hp',F,B,s,E,hF,hB,H⟩ := algorithm_cells hσ hA hc
  refine ⟨Z,hZ,hp,hp',F,B,s,E,hF,hB,?_⟩
  intro K k l g r p w b q L hg hrb hr hK hk hl hb hq hL hL' he hq' dual y t ht op d j f P
  have hr' : 0 < r := by rw [hr]; positivity
  obtain ⟨N,T,R,hw,hpre,hT,hsol,_,hctrl,hR,hsize,_,ht₀,_,hpad,_,hcell⟩ :=
    H K g r b q L hrb hb hK hr' hq hL hL' he hq'
  let pre := loader Z (index r b q d)
  let U := device K b (inletCount r d) q pre R
  let E₀ := cellOrder K r b d
  let logicalU := logical E₀ hpad U
  have hu := physical_room E₀.symm hpad
  have hmark : Trace U logicalU 1 := Trace.permute _ (Trace.call (T:=U))
  obtain ⟨M,e,C,hV,tu,hv⟩ :=
    physical_marks hg hr hk hl hrb hb hu logicalU hcell hmark dual y ht (Real.exp_pos _).le
  rw [Nat.mul_one] at tu
  have tv : Trace R C (g*q) := substitute ht₀ tu
  have hcost : C.length ≤ Edge.overhead K k l p w b q d y + g*q*R.length := by
    have ht' : logicalU.length = U.length := Binary.Order.ordered_length E₀.symm hpad U
    rw [ht'] at hV
    rw [hg]
    exact hV.trans (aux_charge K k l p w b q d y (by rw [← hr]; exact hpre))
  refine ⟨N,hw,T,R,hT,hsol,hctrl,hR,hpre,hsize,M,e,C,tu,Guard.inverted tu,
    tv,Guard.inverted tv,Guard.unmarked tv hcost,
    hcost.trans (Nat.add_le_add_left (multiplied hT hR g q) _),dagger_cost C,?_⟩
  intro I v hsum ha x z η ef er
  have hf (i : I) : ‖defect C e (x i) (z i)‖ ≤ ‖v i‖ * (g*Real.exp (-A*L)) := by
    have hs := hv (v i)
    rw [frac,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hs
    exact hs.trans_eq (total_good (k:=k) (l:=l) hrb op q j t _ (v i)
      ((promise_iff (k:=k) (l:=l) hrb op q j t (v i)).mp (ha i)))
  have hi (i : I) : ‖defect (dagger C) e (z i) (x i)‖ ≤ ‖v i‖ * (g*Real.exp (-A*L)) :=
    (reverse_defect e C (x i) (z i)).trans_le (hf i)
  exact ⟨compare_reference (v:=fun i => ‖v i‖) (D:=fun i => ‖defect C e (x i) (z i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hf i⟩),
    compare_reference (v:=fun i => ‖v i‖) (D:=fun i => ‖defect (dagger C) e (z i) (x i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hi i⟩)⟩

end FourierSchur.DigitalPulse.Edge.Scanned

end
end

-- Digital Pulse Edge TM Echo Swap
section

/-! A seven-gate conditional exchange with the control in the last wire. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

def wire (h : 0 < n) (j : ℕ) : Fin n := ⟨min j (n-1),by omega⟩

def first (i : Fin n) := left (n+n) 1 (left n n i)
def second (i : Fin n) := left (n+n) 1 (right n n i)
def flag (n : ℕ) := right (n+n) 1 0

theorem apart (i : Fin n) : first i ≠ second i :=
  fun h => separate n n i i (left_inj (n+n) 1 h)
theorem flag_first (i : Fin n) : flag n ≠ first i :=
  (separate (n+n) 1 (left n n i) 0).symm
theorem flag_second (i : Fin n) : flag n ≠ second i :=
  (separate (n+n) 1 (right n n i) 0).symm

def row (i : Fin n) : Circuit (n+n+1) :=
  [controlNot (first i) (second i) (apart i)] ++
  triple (flag n) (second i) (first i) (flag_second i) (flag_first i) (apart i).symm ++
  [controlNot (first i) (second i) (apart i)]

def changeBits {m : ℕ} (x : Bits m) (i j : Fin m) (f : Bool) : Bits m :=
  if f then Function.update (Function.update x i (x j)) j (x i) else x

theorem row_run (i : Fin n) (x : Bits (n+n+1)) :
    run (row i) (ket x) = ket (changeBits x (first i) (second i) (x (flag n))) := by
  rw [row,run_append,run_append,controlledNot_run,triple_action,controlledNot_run,
    Function.update_of_ne (apart i),Function.update_of_ne (flag_second i),
    Function.update_self,Function.update_self,Function.update_of_ne (apart i).symm,
    Function.update_self]
  congr 1
  funext u
  by_cases ha : u = first i
  · subst u
    cases hf : x (flag n) <;> cases hx : x (first i) <;> cases hy : x (second i) <;>
      simp [changeBits,apart i,hx,hy]
  by_cases hb : u = second i
  · subst u
    cases hf : x (flag n) <;> cases hx : x (first i) <;> cases hy : x (second i) <;>
      simp [changeBits,hx,hy]
  cases hf : x (flag n) <;> simp [changeBits,ha,hb]

def exchange (h : 0 < n) := (List.range n).flatMap (fun j => row (wire h j))

theorem exchange_length (h : 0 < n) : (exchange h).length = 7*n := by
  have p (k : ℕ) : ((List.range k).flatMap (fun j => row (wire h j))).length = 7*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.mul_succ]
      rfl
  exact p _

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Sweep
section

/-! Sweep the controlled exchange coherently across a pair of complete circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

def partialSwap (k : ℕ) (x y : Bits n) (f : Bool) : Bits n :=
  fun i => if f ∧ i.val < k then y i else x i

def pair (k : ℕ) (x y : Bits n) (v : Bits 1) :=
  join (join (partialSwap k x y (v 0)) (partialSwap k y x (v 0))) v

theorem one_step (h : 0 < n) (x y : Bits n) (v : Bits 1) (hk : k < n) :
    run (row (wire h k)) (ket (pair k x y v)) = ket (pair (k+1) x y v) := by
  rw [row_run]
  let i : Fin n := ⟨k,hk⟩
  have he : wire h k = i := Fin.ext (min_eq_left (by omega))
  have hf : pair k x y v (flag n) = v 0 := join_right _ _ _
  have hx (k : ℕ) (i : Fin n) : pair k x y v (first i) = partialSwap k x y (v 0) i := by
    rw [pair,first,join_left,join_left]
  have hy (k : ℕ) (i : Fin n) : pair k x y v (second i) = partialSwap k y x (v 0) i := by
    rw [pair,second,join_left,join_right]
  have h0 (k : ℕ) : pair k x y v (flag n) = v 0 := join_right _ _ _
  rw [he,hf]
  congr 1
  apply bits_ext
  · let s := changeBits (pair k x y v) (first i) (second i) (v 0)
    have hsub : (fun j => s (left (n+n) 1 j)) = (fun j => pair (k+1) x y v (left (n+n) 1 j)) := by
      apply bits_ext
      · intro j
        change changeBits _ _ _ _ (first j) = pair _ _ _ _ (first j)
        by_cases hj : j = i
        · subst j
          cases hv : v 0 <;> simp [changeBits,apart i,hx,hy,partialSwap,hv,i]
        have hne : first j ≠ first i :=
          fun h => hj (left_inj n n (left_inj (n+n) 1 h))
        have hap : first j ≠ second i :=
          fun h => separate n n j i (left_inj (n+n) 1 h)
        have hj' : j.val ≠ k := fun e => hj (Fin.ext e)
        have h₁ : j.val < k+1 ↔ j.val < k := by omega
        cases hv : v 0 <;> simp [changeBits,hne,hap,hx,partialSwap,h₁,hv]
      · intro j
        change changeBits _ _ _ _ (second j) = pair _ _ _ _ (second j)
        by_cases hj : j = i
        · subst j
          cases hv : v 0 <;> simp [changeBits,hx,hy,partialSwap,hv,i]
        have hne : second j ≠ second i :=
          fun h => hj (right_inj n n (left_inj (n+n) 1 h))
        have hap : second j ≠ first i :=
          fun h => separate n n i j (left_inj (n+n) 1 h.symm)
        have hj' : j.val ≠ k := fun e => hj (Fin.ext e)
        have h₁ : j.val < k+1 ↔ j.val < k := by omega
        cases hv : v 0 <;> simp [changeBits,hne,hap,hy,partialSwap,h₁,hv]
    exact fun j => congrFun hsub j
  · intro j
    rw [Fin.eq_zero j]
    change changeBits _ _ _ _ (flag n) = pair _ _ _ _ (flag n)
    cases hv : v 0 <;> simp [changeBits,flag_first i,flag_second i,h0,hv]

theorem exchange_run (h : 0 < n) (x y : Bits n) (v : Bits 1) :
    run (exchange h) (ket (join (join x y) v)) =
      ket (join (if v 0 then join y x else join x y) v) := by
  have p (k : ℕ) (hk : k ≤ n) :
      run ((List.range k).flatMap (fun j => row (wire h j))) (ket (join (join x y) v)) =
        ket (pair k x y v) := by
    induction k with
    | zero =>
      have hp (x y : Bits n) (f : Bool) : partialSwap 0 x y f = x := by funext i; simp [partialSwap]
      rw [pair,hp,hp]
      rfl
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,run_append,ih (by omega),List.flatMap_singleton]
      exact one_step h x y v hk
  have hp (x y : Bits n) : partialSwap n x y (v 0) = if v 0 then y else x := by
    funext i
    cases e : v 0 <;> simp [partialSwap,i.isLt]
  rw [exchange,p n le_rfl,pair,hp,hp]
  cases v 0 <;> rfl

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Blocks
section

/-! Exact splitting rules for the active and inactive branches on arbitrary superpositions. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

theorem exchange_apply (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) (x y : Bits n) :
    run (exchange h) ψ (join (join x y) v) =
      ψ (join (if v 0 then join y x else join x y) v) := by
  conv_lhs => rw [← NandCompiler.expand ψ,map_sum]
  conv_rhs => rw [← NandCompiler.expand ψ]
  simp only [WithLp.ofLp_sum,Finset.sum_apply, map_smul, PiLp.smul_apply]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨u,z,rfl⟩ := pack_surj (flat (n+n) 1) t
  obtain ⟨j,i,rfl⟩ := pack_surj (flat n n) z
  change ψ _ • run (exchange h) (ket (join (join i j) u)) _ = ψ _ • ket (join (join i j) u) _
  rw [exchange_run]
  congr 1
  have hj {a b : ℕ} (x y : Bits a) (u v : Bits b) :
      join x u = join y v ↔ u = v ∧ x = y := pack_eq (flat a b) _ _ _ _
  by_cases he : v = u
  · subst v
    cases e : u 0 <;>
      simp [ket,hj,and_comm]
  · cases e : u 0 <;> cases f : v 0 <;> simp [ket,hj,he]

theorem inactive (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) (hv : v 0 ≠ true) :
    split (flat (n+n) 1) (run (exchange h) ψ) v = split (flat (n+n) 1) ψ v := by
  apply PiLp.ext
  intro z
  obtain ⟨y,x,rfl⟩ := pack_surj (flat n n) z
  exact (exchange_apply h ψ v x y).trans (by rw [if_neg hv]; rfl)

theorem active (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) (hv : v 0 = true)
    (y : Bits n) :
    split (flat n n) (split (flat (n+n) 1) (run (exchange h) ψ) v) y =
      split (turn (flat n n)) (split (flat (n+n) 1) ψ v) y := by
  apply PiLp.ext
  intro x
  rw [split_pack (turn _),pack_turn]
  exact (exchange_apply h ψ v x y).trans (by rw [if_pos hv]; rfl)

theorem active' (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) (hv : v 0 = true)
    (x : Bits n) :
    split (turn (flat n n)) (split (flat (n+n) 1) (run (exchange h) ψ) v) x =
      split (flat n n) (split (flat (n+n) 1) ψ v) x := by
  apply PiLp.ext
  intro y
  rw [split_pack (turn _),pack_turn]
  exact (exchange_apply h ψ v x y).trans (by rw [if_pos hv]; rfl)

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Control
section

/-! Uniform control by exchanging the data with a spare around an arbitrary circuit. Cancellation on the inactive branch is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open PulseCompact (beside)
def twin (C : Circuit n) : Circuit (n+n) :=
  beside n (dagger C) ++ place (flat n n) C

def device (h : 0 < n) (C : Circuit n) : Circuit (n+n+1) :=
  place (flat (n+n) 1) (beside n (dagger C)) ++ exchange h ++
  place (flat (n+n) 1) (beside n C) ++ exchange h

theorem twin_length (C : Circuit n) : (twin C).length = 2*C.length := by
  rw [twin,beside,List.length_append,place_length,place_length,dagger_cost,two_mul]

theorem device_length (h : 0 < n) (C : Circuit n) :
    (device h C).length = 2*C.length + 14*n := by
  simp only [device,beside,List.length_append,place_length,dagger_cost,exchange_length]
  omega

theorem controls (h : 0 < n) (C : Circuit n) : PulseSparsePlace.Controls (twin C) (device h C) := by
  intro ψ v
  rw [device,twin,run_append,run_append,run_append]
  by_cases hv : v 0 = true
  · rw [if_pos hv]
    apply (split (flat n n)).injective
    apply PiLp.ext
    intro y
    rw [active h _ v hv,place_run,beside,place_run,active' h _ v hv,place_run,run_append,
      place_run,beside]
  · rw [if_neg hv,inactive h _ v hv,place_run,inactive h _ v hv,place_run]
    apply (split (turn (flat n n))).injective
    apply PiLp.ext
    intro x
    rw [beside,beside,place_run,place_run,run_dagger,LinearIsometryEquiv.apply_symm_apply]

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Print
section

/-! From any binary-indexed gate printer to a single controlled gate printer, with no spectral synthesis or eigenbasis advice. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

variable {N J : ℕ → ℕ} {C : ∀ q, Circuit (N q)}

theorem uniform_row (hn : Fast N) (hj : Fast J) (h : ∀ q, 0 < N q) :
    Uniform parameters (fun q => N q+N q+1) (fun q => row (wire (h q) (J q))) := by
  have ha : Fast (fun q => (first (wire (h q) (J q))).val) := Binary.clip_fast hn hj
  have hb : Fast (fun q => (second (wire (h q) (J q))).val) :=
    nat_add.comp (hn.pair (Binary.clip_fast hn hj))
  have hf : Fast (fun q => (flag (N q)).val) := nat_add.comp (hn.pair hn)
  have hw : Fast (fun q => N q+N q+1) := nat_add.comp (hf.pair (fast_const 1))
  have hx := Binary.cnot_uniform hw ha hb (fun q => apart _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hx
    (uniform_triple hw hf hb ha (fun q => flag_second _) (fun q => flag_first _)
      (fun q => (apart _).symm))) hx

theorem uniform_exchange (hn : Fast N) (h : ∀ q, 0 < N q) :
    Uniform parameters (fun q => N q+N q+1) (fun q => exchange (h q)) := by
  refine uniform_range (fun q j => row (wire (h q) j))
    (nat_add.comp ((nat_add.comp (hn.pair hn)).pair (fast_const 1))) hn ?_
    (uniform_row (hn.comp TMPair.unpair.fst) TMPair.unpair.snd (fun z => h z.unpair.1))
  intro q
  change N q ≤ (exchange (h q)).length
  rw [exchange_length]
  omega

theorem uniform_twin (hn : Fast N) (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q) (fun q => twin (C q)) :=
  TMAdjoint.uniform_append (carry_uniform (TMAdjoint.uniform_dagger hc) hn)
    (SmallEraseTM.uniform_flat hc N (nat_add.comp (hn.pair hn)))

theorem uniform_device (hn : Fast N) (h : ∀ q, 0 < N q) (hc : Uniform parameters N C) :
    Uniform parameters (fun q => N q+N q+1) (fun q => device (h q) (C q)) := by
  have hw : Fast (fun q => N q+N q+1) :=
    nat_add.comp ((nat_add.comp (hn.pair hn)).pair (fast_const 1))
  have h₁ := SmallEraseTM.uniform_flat (carry_uniform (TMAdjoint.uniform_dagger hc) hn)
    (fun _ => 1) hw
  have h₂ := SmallEraseTM.uniform_flat (carry_uniform hc hn) (fun _ => 1) hw
  have hs := uniform_exchange hn h
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ hs) h₂) hs

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Vacuum
section

/-! The length-zero, matrix-zero instance is literally the all-zero computational basis state, including length padding and Hamiltonian signs. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

theorem bitVec_zero (p : ℕ) : code (0 : BitVec p) = zeros p := by
  funext i
  change (0 : BitVec p).getLsbD i.val = false
  simp

theorem zero_fin {b : ℕ} (h : 0 < b) : code (⟨0,h⟩ : Fin b) = zeros (Nat.clog 2 b) :=
  bitVec_zero _

theorem zero_const {ι β : Type} [Fintype ι] [BitCircuit.Encoding β] {x : β}
    (h : code x = zeros (width β)) :
    code (fun _ : ι => x) = zeros (width (ι → β)) := by
  funext i
  obtain ⟨⟨a,t⟩,rfl⟩ := (loc ι (width β)).surjective i
  rw [code_loc,h]
  rfl

theorem zero_matrix (b p : ℕ) : code (0 : Block b p) = zeros (width (Block b p)) := by
  rw [code_pair]
  have hz : code (0 : Fin b → Fin b → BitVec p) = zeros (width (Fin b → Fin b → BitVec p)) :=
    zero_const (zero_const (bitVec_zero p))
  exact (congrArg₂ (Control.pack (flat _ _)) hz hz).trans (pack_zero _)

theorem zero_word (hb : 2 ≤ b) (l : ℕ) (x : Tableaux.Word 0 b) :
    SchurFront.variableWord hb (0 : Fin (l+1)) x = zeros (TensorCall.InputWidth l b) := by
  have he : SchurFront.zeroWord hb (0 : Fin (l+1)) x = fun _ => (⟨0,by omega⟩ : Fin b) := by
    funext i
    simp [SchurFront.zeroWord]
  unfold SchurFront.variableWord
  erw [he,zero_const (zero_fin _)]
  exact (congrArg (fun v => join v _) (zero_fin (Nat.succ_pos l))).trans (pack_zero (flat _ _))

def vac (b : ℕ) : V 0 b := WithLp.toLp 2 fun _ => 1

theorem vac_norm (b : ℕ) : ‖vac b‖ = 1 := by
  have h : ‖vac b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [vac,Tableaux.Word]
  nlinarith [norm_nonneg (vac b)]

theorem zero_packet (hb : 2 ≤ b) (l p : ℕ) :
    packet hb (0 : Fin (l+1)) (0 : Block b p) (vac b).ofLp =
      ket (zeros (width (Block b p)+TensorCall.InputWidth l b)) := by
  have hx : TensorCall.fixedSrc hb (0 : Fin (l+1)) (vac b).ofLp =
      ket (zeros (TensorCall.InputWidth l b)) := by
    unfold TensorCall.fixedSrc
    simp only [vac,WithLp.ofLp_toLp,one_smul]
    conv_lhs => enter [2,z]; rw [zero_word hb l z]
    change (∑ _ : Tableaux.Word 0 b, ket (zeros (TensorCall.InputWidth l b))) = _
    simp [Tableaux.Word]
  unfold packet
  erw [hx,zero_matrix,slot_ket,pack_zero]

end FourierSchur.DigitalPulse.Edge.Echo

end
end

-- Digital Pulse Edge TM Echo Rest
section

/-! No additional promise on the tensor implementation is required for its adjoint to restore the spare on vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Echo
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM (parameters)
open NandCompiler (ket zeros join left right left_inj right_inj separate join_left join_right bits_ext)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {n w j k : ℕ}

open BitCircuit (code width code_loc loc)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {b l p N : ℕ} {δ : ℝ}

theorem zero_decode (b p j : ℕ) : decode j (0 : Block b p) = 0 := by
  ext u v
  simp [ShearGatesNumbers.decode,ShearGatesNumbers.scaled,ShearGatesNumbers.gauss,
    ShearGatesDigits.complexInteger,ShearGatesWords.read,ModularProduct.signed]

theorem vacuum_io (hb : 2 ≤ b) (l p j : ℕ) :
    ∃ x : TensorCall.Input l b p j,
       exactInput hb x = ket (zeros (width (Block b p)+TensorCall.InputWidth l b)) ∧
       exactOutput hb x = ket (zeros (width (Block b p)+TensorCall.InputWidth l b)) := by
  let _ : NeZero b := ⟨by omega⟩
  let H : Block b p := 0
  have hH : IsSelfAdjoint (decode j H) ∧ ‖decode j H‖ ≤ 1 := by
    rw [show H = 0 from rfl,zero_decode]
    exact ⟨IsSelfAdjoint.zero _,by simp⟩
  have ht : target j H = 1 := by
    rw [target,show H = 0 from rfl,zero_decode,smul_zero,NormedSpace.exp_zero]
  let x := basisInput (0 : Fin (l+1)) H (vac b) (vac_norm b) hH
  refine ⟨x,(packet_start hb _ _ _ _ hH).trans (zero_packet hb l p),?_⟩
  have he := progress_step hb x 0
  rw [progress_start] at he
  rw [← he]
  unfold x
  erw [packet_progress,ht,one_pow,HighestWeight.tensor_one]
  exact zero_packet hb l p

theorem pad_zero (h : n ≤ N) : ReachPad h (ket (zeros n)) = ket (zeros N) := by
  rw [ReachPad_ket]
  congr 1
  funext j
  simp [zeros]

theorem restores {C : Circuit N} {hb : 2 ≤ b} {h : Guard.widthAt b j ≤ N}
    (hc : Guard.Solves hb h C δ) :
    ‖run (dagger C) (ket (zeros N)) - ket (zeros N)‖ ≤ δ := by
  obtain ⟨x,hx,hy⟩ := vacuum_io hb (b^2) (j+3) j
  have he := (Guard.solve_both h (hc x)).2
  rw [hx,hy,pad_zero] at he
  exact he

end FourierSchur.DigitalPulse.Edge.Echo

end
end
