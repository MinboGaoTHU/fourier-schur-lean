import FourierSchur.Interactions.NextBandFinish
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.Interactions.PriceChecked
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.Gaussian.Sign
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Interactions.SharePulse
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.HarmonicAnalysis.HaarDesign
import FourierSchur.Interactions.ApproximateDesigns

-- Interaction Layer Link Plan
section

/-! The actual reversible cut plan and the complete two-kind bus.
One mask panel is used throughout each side of the cut. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open QueryCutLevelRows (Cuts)
open InteractionLayerShare (Positive FullFamily stacked)
open InteractionLayerPrice (Plan)
open InteractionLayerNext.BandTree (Cut Bus)
variable {X : Type} {M d D w n i m R g : ℕ} {j : Fin 3}

def commonFee (p M d m R : ℕ) :=
  InteractionLayerCommonPhase.fee M d R + dockFee p M d m R

theorem cut (p : ℕ) (hd : 1 ≤ d) (hw : w ≤ D)
    (hp : ∀ rs : Strips M d, (∀ k, Pick n i (rs k)) → (∀ k, Cuts (rs k)) → Panels rs R)
    (hg : commonFee p M d (i % Nat.clog 2 d) R ≤ g)
    (hi : i < (Nat.clog 2 M+2)*Nat.clog 2 d) {x y : FullFamily M d X}
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Cut D w m i j (x k) (y k)) :
    Plan p M d D g (stacked hd x) (stacked hd y) := by
  obtain ⟨rs,t,ha,hr,_,hs⟩ := cut_bank p hd hw h
  have hb : 0 < Nat.clog 2 d := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hi
    omega
  have hl := fun k => (ha k).level
  have hc := hp rs ha hr
  let q := fun z : X × Positive M => stamp p t z.2

  have link (v : FullFamily M d X) : Reach (stacked hd v)
      (shortFrame p hd rs (i % Nat.clog 2 d) t q (phased rs j v)) g := by
    have hφ := InteractionLayerCommonPhase.panel_phase hd hr (Nat.mod_lt i hb).le hl hc
      (-QuerySegments.sample j) v
    exact (hφ.trans (dock p hd hl hr hc t (phased rs j v))).mono hg
  exact ⟨_,pool d (i % Nat.clog 2 d),_,_,pool_card _ _,fun _ hu => pool_ok hu,
    link x,link y,hs q⟩

theorem assemble (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    (ht : ∀ n ≤ Nat.clog 2 M, InteractionLayerDock.cost p M d n ≤ g)
    (hp : ∀ n ≤ Nat.clog 2 M, ∀ i < (Nat.clog 2 M+2)*Nat.clog 2 d,
      ∀ rs : Strips M d, (∀ k, Pick n i (rs k)) → (∀ k, Cuts (rs k)) → Panels rs R)
    (hc : ∀ l ≤ Nat.clog 2 d, commonFee p M d l R ≤ g) :
    Bus p D w m M d g X hd := by
  rintro ⟨n,⟨b,e,j⟩ | ⟨i,j⟩⟩ x y h
  · exact InteractionLayerDock.turn (b:=b) (e:=e.val) (j:=j.val) (m:=m) p hd hD hw
      (ht n.val (Nat.le_of_lt_succ n.isLt)) h
  · have hi := i.isLt
    have hpos : 0 < Nat.clog 2 d := by
      by_contra! hn
      have hq := (Nat.zero_le i.val).trans_lt hi
      rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hq
      exact (lt_irrefl 0) hq
    exact cut (j:=j) (m:=m) p hd hw (hp n.val (Nat.le_of_lt_succ n.isLt) i.val hi)
      (hc _ (Nat.mod_lt _ hpos).le) hi h

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Direct
section

/-! Uniform constants in the gate bound for coherent base capacities.
The circuit at a fixed capacity is independent of the width cut. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model GateBounds SchurSlice
open scoped Classical

theorem direct :
    ∃ C : ℝ, 0 < C ∧ ∃ s : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/10 →
    ∀ cut : Pairs n → Prop, (fourierTask YoungForm.young (FourierCode.code n) cut).both
      (C*(n:ℝ)^4*Real.log (n/δ)^s) δ := by
  obtain ⟨A,hA,s,h⟩ := SmallConvert.fixed
  refine ⟨64000000+44*A*3^s,by positivity,s,?_⟩
  intro n δ hn hd hu cut
  obtain ⟨he,he',_⟩ := adjusted hn hd hu
  obtain ⟨z,c,hc,ec⟩ := physical (by positivity) (fixed_all hA h hn he he') cut
  refine ⟨z,c,hc.trans (total_bound s hA hn hd hu),?_⟩
  intro x y hxy hx
  have hδ : ((n:ℝ)+1)*(δ/(n+1)/6) ≤ δ := by
    rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]
    linarith
  exact ⟨(ec x y hxy hx).1.trans hδ,(ec x y hxy hx).2.trans hδ⟩

theorem narrow_direct :
    ∃ C : ℝ, 0 < C ∧ ∃ s : ℕ, ∀ (n w : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/10 →
    (narrow Main.data n w).has (C*(n:ℝ)^4*Real.log (n/δ)^s) δ := by
  obtain ⟨C,hC,s,h⟩ := direct
  refine ⟨C,hC,s,?_⟩
  intro n w δ hn hd hu
  obtain ⟨z,c,hc,ec⟩ := h n δ hn hd hu (fun l => Tableaux.width l.2.1 ≤ w)
  exact ⟨z,c,hc,fun x y hxy hx => (ec x y hxy hx).1⟩

end FourierSchur.SmallCapacity

end
end

-- Recursion Node Tensor Physical
section

/-! Apply the physical four-call theorem to the positive-length rows of
the segmented list. This uses the actual coherent capacity-one identity,
rather than charging an unlisted recursive call on that sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion GateBounds
open TensorCall (Input exactInput exactOutput)
variable {m W s l : ℕ} {B p A c L X : ℝ}

def activePrice (g : ℕ → ℕ → ℝ) (l : ℕ) := if l ≤ 1 then 0 else g l l

theorem full_slot {tensors : List ℕ} {z : ℕ × ℕ} (hz : z ∈ tensorRows s tensors)
    {calls : List ℕ} (W : ℕ) (g : ℕ → ℕ → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i ∈ childList W s calls tensors, (narrow Main.data i.1 i.2).has (g i.1 i.2) ε) :
    (full Main.data z.2).has (activePrice g z.2) ε := by
  apply unrestrict
  by_cases hl : z.2 ≤ 1
  · rw [activePrice,if_pos hl]
    obtain ⟨a,C,hc,hf⟩ := SmallCapacity.skip (w:=z.2) hl
    exact ⟨a,C,hc,fun x y hxy hx => ((hf x y hxy hx).1).trans he⟩
  · rw [activePrice,if_neg hl]
    exact h _ (row_slot hz (by omega) calls W)

theorem alphabet_exp (D : Node m W B) (X : ℝ) {tensors : List ℕ}
    (ht : List.ofFn D.a = tensors) {z : ℕ × ℕ}
    (hz : z ∈ tensorRows (segmentSize (radius m W) X) tensors)
    (hw : W ≤ m) (hm : (m:ℝ) ≤ Real.exp (c*L)) (hb : B ≤ Real.exp (c*L)) :
    (z.1:ℝ) ≤ Real.exp (2*c*L) := by
  have h := (row_dims D X ht hz).2.2
  have hR : radius m W ≤ Real.exp (c*L) :=
    (min_le_left _ _).trans ((Nat.cast_le.mpr hw).trans hm)
  apply h.trans
  rw [show 2*c*L = c*L+c*L by ring,Real.exp_add]
  exact (mul_le_mul_of_nonneg_left hb (radius_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le)

/-- Each pair in the nonzero part of the actual segmented table has
a bidirectional circuit on the exact dyadic Hamiltonian inputs and outputs.
The bound uses the same per-row reserve summed in node_bill. -/
theorem physical_row (hp : Rank.omega < 2+p) (hA : 0 < A) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {m W : ℕ} {B L X : ℝ} (D : Node m W B)
      {calls tensors : List ℕ}, List.ofFn D.d = calls → List.ofFn D.a = tensors →
      W ≤ m → (m:ℝ) ≤ Real.exp (c*L) → B ≤ Real.exp (c*L) → F*L^E ≤ B → 1 ≤ L →
      ∀ g : ℕ → ℕ → ℝ,
      (∀ i ∈ childList W (segmentSize (radius m W) X) calls tensors,
        (narrow Main.data i.1 i.2).has (g i.1 i.2) (Real.exp (-(A+12)*L))) →
      ∀ z ∈ tensorRows (segmentSize (radius m W) X) tensors, ∀ ha : 2 ≤ z.1, 1 ≤ z.2 →
      ∀ b d : ℕ, 1 ≤ b → (b:ℝ) ≤ L^(2*c) → d ≤ b →
      RoutedBoth (fun x : Input z.2 z.1 b d => exactInput ha x) (fun x => exactOutput ha x)
        (reserve B p g z) (Real.exp (-A*L)) := by
  obtain ⟨F,E,hF,h⟩ := TensorFinal.lemma_3_3 hp hA (by positivity : 0 < 2*c)
  refine ⟨F,E,hF,?_⟩
  intro m W B L X D calls tensors _ ht hw hm hb hf hl g hrec z hz ha hpos b d h₁ h₂ h₃
  have hd := (row_dims D X ht hz).2.1
  have he := alphabet_exp D X ht hz hw hm hb
  have hr := full_slot hz W g (Real.exp_pos _).le hrec
  obtain ⟨N,hx,hy,C,hb',hu⟩ := h z.2 z.1 b d L (activePrice g z.2) ha hpos hd hl he
    h₁ h₂ h₃ hr
  refine ⟨N,hx,hy,C,hb'.trans ?_,hu⟩
  rw [reserve,invoice_four]
  unfold activePrice
  apply add_le_add le_rfl
  rw [mul_right_comm F]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

end FourierSchur.RecursionNode

end
end

-- Discrete Gaussian Growth
section

/-! Binary uniformity and a common polynomial accounting for the signed
Gaussian preparation, including all scratch space and amplification rounds. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.DiscreteGaussianGrowth
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_mul nat_sub)
open SmallUniform (min_fast succ_fast)
open ElementarySize (IsPolynomial const index)
open DiscreteGaussianOracle (work price work_poly price_poly)
open DiscreteGaussianArithmetic (digits)
open DiscreteGaussianMatch (rounds)
open DiscreteGaussianError (extra)
open DiscreteGaussianMain (prepareSigned scratch)

theorem extra_small : Small extra := by
  have h := fast_id (α:=ℕ)
  have hd := TMDiv.nat_div.comp (h.pair (fast_const 2))
  have hk := nat_mul.comp ((fast_const 4).pair (succ_fast.comp h))
  have hl := SmallEraseTM.bits_small.comp (nat_sub.comp (hk.pair (fast_const 1)))
  have he : (fun q => SmallCycleControl.bits (4*(q+1)-1)) =
      (fun q : ℕ => Nat.clog 2 (4*(q+1))) := by
    funext q
    change Nat.clog 2 (4*(q+1)-1+1) = _
    rw [Nat.sub_add_cancel (by omega)]
  rw [he] at hl
  have hf : Fast extra := min_fast.comp (hd.pair hl.binary)
  obtain ⟨P,hP⟩ := hl.bound
  exact EffectiveLibraryArithmetic.decode (n:=extra)
    (EffectiveLibraryInteger.unsigned_iff.mpr hf) P
    (fun a => (min_le_right _ _).trans (hP a))

theorem rounds_fast : Fast rounds := A2TMSqrt.power (extra_small.add (Small.const 1))

theorem rounds_cap (c : ℕ) : rounds c ≤ 16*(c+1) := by
  have h : 1 < 4*(c+1) := by omega
  have hp := Nat.clog_pos (b:=2) (by decide) h
  have hb := Nat.pow_pred_clog_lt_self (b:=2) (by decide) h
  rw [Nat.pred_eq_sub_one] at hb
  have he : extra c+1 ≤ Nat.clog 2 (4*(c+1))-1+1+1 := by
    unfold extra
    omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans ?_
  rw [pow_succ, pow_succ]
  omega

def aux (c : ℕ) := scratch (2*c) (digits c+1) (work c)

theorem digits_poly : IsPolynomial digits := ((const 3).mul index).add (const 10)

theorem digits_fast : Fast digits := by
  obtain ⟨P,hP⟩ := digits_poly
  rw [← funext hP]
  exact SmallUniform.polynomial_fast P

theorem aux_poly : IsPolynomial aux := by
  have hs := (((digits_poly.add (const 1)).add work_poly).add (const 1))
  exact hs.add ((const 1).add (((const 2).mul index).add hs))

theorem aux_fast : Fast aux := by
  obtain ⟨P,hP⟩ := aux_poly
  rw [← funext hP]
  exact SmallUniform.polynomial_fast P

def total (c : ℕ) : ℕ :=
  let n := 2*c
  let t := digits c+1
  let p := 16*(c+1)
  aux c + ((2*p+1)*(n^2+n+2*(t^2+t)+(2*price c+1)) +
    p*(28*(n+(t+work c+1))+6))

theorem total_poly : IsPolynomial total := by
  have hn := (const 2).mul index
  have ht := digits_poly.add (const 1)
  have hp := (const 16).mul (index.add (const 1))
  have hC := (hn.pow 2).add hn
  have hD := ((const 2).mul price_poly).add (const 1)
  have hA := (hC.add ((const 2).mul ((ht.pow 2).add ht))).add hD
  have hB := ((const 28).mul (hn.add ((ht.add work_poly).add (const 1)))).add (const 6)
  exact aux_poly.add (((((const 2).mul hp).add (const 1)).mul hA).add (hp.mul hB))

theorem bound : ∃ P : Polynomial ℕ, ∀ c, total c ≤ P.eval c := by
  obtain ⟨P,hP⟩ := total_poly
  exact ⟨P,fun c => (hP c).symm.le⟩

theorem space_bound (c : ℕ) : aux c ≤ total c := Nat.le_add_right _ _

theorem circuit_bound (c : ℕ) (C : Circuit (2*c))
    (D : Circuit (2*c+(digits c+1)+(1+work c)))
    (hc : C.length ≤ (2*c)^2+2*c) (hd : D.length ≤ price c) :
    aux c + (prepareSigned C D (rounds c)).length ≤ total c := by
  have hp := rounds_cap c
  refine Nat.add_le_add_left ((DiscreteGaussianMain.cost C D (rounds c)).trans ?_) _
  exact Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _)
      (Nat.add_le_add (Nat.add_le_add_right hc _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)))
    (Nat.mul_le_mul_right _ hp)

end FourierSchur.DiscreteGaussianGrowth

end
end

-- Discrete Gaussian Print Budget
section

/-! Work space for the printed Gaussian threshold row.  The two window
tests, selection, and final comparison fit the reversible oracle's work
allocation together with the polynomial evaluation circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace FourierSchur.DiscreteGaussianPrint
open DiscreteGaussianArithmetic (entries digits prec fee keepFee windowFee compareFee)
open DiscreteGaussianOracle (work price)

def budget (c h : ℕ) :=
  let w := 2*c
  let d := prec w c (digits c)
  let v := 2*d+4
  let s := 1+7*(w+2)+9
  2+(h+((s+(s+(4*v+4*v)))+((1+9*v)+(1+7*v+9))))

theorem row_budget (q h : ℕ)
    (he : h ≤ ElementaryPolynomial.gates (2*(q+4)) (entries (q+4)) (digits (q+4)) 2) :
    q ≤ budget (q+4) h ∧ budget (q+4) h < DiscreteGaussianOracle.work (q+4) := by
  unfold budget work fee keepFee windowFee compareFee
  dsimp only
  omega

theorem gates_price {c t : ℕ} (ht : t < DiscreteGaussianOracle.work c) :
    12*t+1 ≤ DiscreteGaussianOracle.price c := by
  unfold work at ht
  unfold price
  omega

end FourierSchur.DiscreteGaussianPrint

end

-- Small Uniform Tag
section

/-! # The paper's retained-digit comparison, including restoration of all scratch bits -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open SmallCycleControl (bits registers price Digit off mark)
open RoutingCircuit (toBits toBits_val)
open NandCompiler (separate right_inj)
variable {k : ℕ}

def flagged (x : BitVec m) (b : Bool) : Bits (m+1) :=
  join (BitCircuit.code x) (fun _ : Fin 1 => b)

theorem cmp_pad (x : BitVec (n+1)) (b : Bool) (h : n+1+1 ≤ testWidth n) :
    ReachPad h (ket (flagged x b)) =
      ket (Function.update (cmpInput x) (cmpWire n) b) := by
  rw [ReachPad_ket]
  apply congrArg ket
  apply bits_ext
  · intro i
    have hl : left (n+1) (1+(n+1)) i ≠ cmpWire n := separate _ _ _ _
    rw [Function.update_of_ne hl,cmpInput,join_left,dif_pos (show
      (left (n+1) (1+(n+1)) i).val < n+1+1 from Nat.lt_succ_of_lt i.isLt)]
    exact join_left _ (fun _ : Fin 1 => b) i
  · intro i
    by_cases hi : i.val = 0
    · have h₀ : right (n+1) (1+(n+1)) i = cmpWire n := by
        apply Fin.ext
        change n+1+i.val = n+1
        omega
      rw [h₀,Function.update_self,dif_pos (show (cmpWire n).val < n+1+1 from Nat.lt_succ_self _)]
      exact join_right _ (fun _ : Fin 1 => b) 0
    · have h₀ : right (n+1) (1+(n+1)) i ≠ cmpWire n := by
        intro e
        have hh : n+1+i.val = n+1 := congrArg Fin.val e
        omega
      rw [Function.update_of_ne h₀,cmpInput,join_right,dif_neg (show
        ¬(right (n+1) (1+(n+1)) i).val < n+1+1 by change ¬n+1+i.val < n+1+1; omega)]
      rfl

theorem cmp_padded {m : ℕ} (hm : m = n+1) (x d : BitVec m) (h : m+1 ≤ testWidth n) :
    run (cmp n d.toNat) (ReachPad h (ket (flagged x false))) =
      ReachPad h (ket (flagged x (decide (x.toNat < d.toNat)))) := by
  subst m
  have ht : cmpInput x (cmpWire n) = false := join_right _ _ _
  have he : Function.update (cmpInput x) (cmpWire n) false = cmpInput x := by
    rw [← ht,Function.update_eq_self]
  rw [cmp_pad,cmp_pad,he,cmp_action,BitVec.ult_eq_decide]

theorem off_eq (d : Digit k) : off d = flagged (toBits d) false := by
  rw [off,GridFlagAux.code_pair]
  rfl

theorem mark_eq (i d : Digit k) : mark i d = flagged (toBits d) (decide (d.val < i.val)) := by
  rw [mark,GridFlagAux.code_pair]
  rfl

def flagWidth (k : ℕ) := testWidth (bits k - 1)
def compareDigit (k d : ℕ) := cmp (bits k - 1) d

theorem flag_room (k : ℕ) : registers k ≤ flagWidth k := by
  unfold registers flagWidth testWidth
  omega

theorem compareDigit_bounds (k d : ℕ) :
    flagWidth k ≤ registers k + price k ∧ (compareDigit k d).length ≤ price k ∧
    1 ≤ (compareDigit k d).length := by
  have hh := cmp_length (bits k-1) d
  unfold compareDigit price flagWidth testWidth registers
  omega

theorem compareDigit_run (hk : 0 < k) (i d : Digit k) :
    run (compareDigit k i.val) (ReachPad (flag_room k) (ket (off d))) =
      ReachPad (flag_room k) (ket (mark i d)) := by
  have hb : 0 < bits k := by
    have hh : k+1 ≤ 2^bits k := Nat.le_pow_clog (by decide) (k+1)
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hh
    omega
  have hu := cmp_padded (n:=bits k-1) (m:=bits k) (by omega) (toBits d) (toBits i) (flag_room k)
  rw [toBits_val,toBits_val] at hu
  rw [off_eq,mark_eq]
  exact hu

theorem flagWidth_fast : Fast flagWidth :=
  testWidth_fast.comp (nat_sub.comp (bits_small.binary.pair (fast_const 1)))

theorem uniform_compareDigit {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b) :
    Uniform parameters (fun q => flagWidth (a q)) (fun q => compareDigit (a q) (b q)) :=
  uniform_cmp (nat_sub.comp ((bits_small.binary.comp ha).pair (fast_const 1))) hb

theorem uniform_compareDigit_all :
    Uniform parameters (fun q => flagWidth q.unpair.1)
      (fun q => compareDigit q.unpair.1 q.unpair.2) :=
  uniform_compareDigit TMPair.unpair.fst TMPair.unpair.snd

theorem uniform_compareDigit_inverse :
    Uniform parameters (fun q => flagWidth q.unpair.1)
      (fun q => dagger (compareDigit q.unpair.1 q.unpair.2)) :=
  TMAdjoint.uniform_dagger uniform_compareDigit_all

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Last
section

/-! Four calls of Algorithm 5.2 in the terminal adjoint. Lift the
actual tickets at retained alphabet r−2Δ and appended height Δ. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (changes delta width retained parameter_eq)
open RowHalving (loss)
open QueryPhysical (Library)
variable {L M r v J Q F : ℕ} {A δ H : ℝ} {lib : Library} {T : Call → List ℕ}

theorem terminal (h : Input L M r v) (hs : Compiled lib L M r v J Q F H δ T) :
    let t := AppendInsert.parameter L (delta L r)
    let a := retained L r
    let d := 2 * delta L r
    let p := d + delta L r
    let w := width M r v
    let pmt := last L M r v T
    (∀ hd, Shift lib M (a+d) v hd t Q δ (pmt r v false)) ∧
    (∀ hd, Shift lib M d w hd t Q δ (pmt d w true)) ∧
    (∀ hd, Shift lib M p w hd t Q δ (pmt p w false)) ∧
    (∀ hd, Shift lib M (a+p) v hd t Q δ (pmt (base L r) v true)) := by
  dsimp only
  have hm (c : RowRecursionPrice.Change) (hc : c ∈ changes L M r (base L r) v) :
      ∀ hd, Shift lib c.cap c.alphabet c.limit hd
        (AppendInsert.parameter L (delta L r)) Q δ (T (undo L r v c)) := by
    have hh : undo L r v c ∈ calls L M r v J := List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨c,List.mem_reverse.mpr hc,rfl⟩))
    intro hd
    rw [← parameter_eq]
    exact (hs _ hh).2 hd
  obtain ⟨hr,hb,hp,_⟩ := cut h
  have ht : RowRecursionPrice.rows L r (base L r) = 2*delta L r+delta L r := by omega
  rw [hr,hb]
  refine ⟨hm ⟨M,r,v,false⟩ (by simp [changes]),
    hm ⟨M,2*delta L r,width M r v,true⟩ (by simp [changes]),?_,
    hm ⟨M,base L r,v,true⟩ (by simp [changes])⟩
  exact hm ⟨M,2*delta L r+delta L r,width M r v,false⟩ (by simp [changes,ht])

def endCost (L M r v Q : ℕ) (g g' K C : ℝ) (e c : ℕ) :=
  RowRecursion.linearPrice M (2*delta L r) (delta L r) (width M r v) Q Q Q Q
    (3*g+K*(rect L M r v)*(L:ℝ)^e) g' C L c

def cost (L M r v J b Q : ℕ) (A B g g' K C : ℝ) (e c : ℕ) :=
  RowHalving.charge M b J r A B L (fun _ => Q) (fun _ => Q)
    (endCost L M r v Q g g' K C e c)

theorem last_error (hL : 1 ≤ (L:ℝ)) (A : ℝ) :
    allot A L + Real.exp (-(A+1+1)*L) ≤ loss (A+1) L := by
  have h : allot A L ≤ Real.exp (-(A+1+1)*L) :=
    Real.exp_le_exp.mpr (by linarith)
  have ht := mul_le_mul_of_nonneg_right
    (show 2 ≤ Real.exp L by linarith [Real.add_one_le_exp (L:ℝ)])
    (Real.exp_pos (-(A+1+1)*(L:ℝ))).le
  rw [← Real.exp_add,show (L:ℝ) + -(A+1+1)*L = -(A+1)*L by ring] at ht
  unfold loss
  linarith only [h,ht]

end FourierSchur.RowHalvingPaid

end
end

-- Row Extension Refine
section

/-! Refine a bill for composite calls to one for the physical devices.
For controlled calls the controller is rebuilt block by block. It
implements the same unitary on the full space and is billed twice on
that one implementation, once at each resolution. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtension
open Model QueryPhysical Control ShuffleLift RowRecursionLedger
open RowRecursionBoundary (branches zero_control)
open RowHalvingScale (Bounded)
open QuerySegmentsConjugate (bar bar_twice run_bar)
variable {lib graph : Library} {n i j k F J : ℕ} {c u : Circuit n}
  {l : List ℕ} {H : ℝ} {P Q : ℕ → ℕ}

/-- The ordinary charge and squared device dimensions have separate caps. -/
def Paid (lib : Library) {n : ℕ} (c : Circuit n) (J F : ℕ) (H : ℝ) : Prop :=
  ∃ j ≤ J, ∃ l, Bounded F H l ∧ Billed (Extended lib) c j l

theorem Paid.gates (lib : Library) (c : Circuit n) (H : ℝ) : Paid lib c c.length 0 H :=
  ⟨c.length,le_rfl,[],by simp [Bounded,squares],.gates c⟩

theorem Paid.dagger (p : Paid lib c J F H) : Paid lib (Model.dagger c) J F H := by
  obtain ⟨j,hj,l,hl,hb⟩ := p
  exact ⟨j,hj,l.reverse,hl.flip,hb.dagger⟩

theorem Paid.conjugate (p : Paid lib c J F H) :
    Paid lib (c.map QuerySegmentsConjugate.gate) J F H := by
  obtain ⟨j,hj,l,hl,hb⟩ := p
  exact ⟨j,hj,l,hl,hb.conjugate⟩

theorem Paid.layout {m a : ℕ} (p : Paid lib c J F H) (e : Layout m n a) :
    Paid lib (place e c) J F H := by
  obtain ⟨j,hj,l,hl,hb⟩ := p
  exact ⟨j,hj,l,hl,hb.place e⟩

theorem Paid.relax {K : ℕ} (p : Paid lib c J F H) (h : J ≤ K) :
    Paid lib c K F H := by
  obtain ⟨j,hj,hp⟩ := p
  exact ⟨j,hj.trans h,hp⟩

theorem Paid.append {J' F' : ℕ} (p : Paid lib c J F H) (q : Paid lib u J' F' H) :
    Paid lib (c++u) (J+J') (F+F') H := by
  obtain ⟨j,hj,l,hl,hb⟩ := p
  obtain ⟨k,hk,s,hs,ha⟩ := q
  exact ⟨j+k,Nat.add_le_add hj hk,l++s,hl.join hs,.seq hb ha⟩

def Item (graph lib : Library) (i J F : ℕ) (H : ℝ) : Prop :=
  ∀ n c, graph n i c → Paid lib c J F H

theorem Item.extended (h : Item graph lib i J F H) (e : Extended graph n i c) :
    Paid lib c J F H := by
  induction e with
  | seed q => exact h _ _ q
  | inverse q ih => exact (ih h).dagger
  | conjugate q ih => exact (ih h).conjugate
  | layout e q ih => exact (ih h).layout e

theorem guard_length (b : Billed (Extended lib) c j l) :
    ∃ D : Circuit (n+1), ∃ k ≤ 22*j, Billed (Extended (Under lib)) D k l ∧
      D.length ≤ 22*c.length ∧
      ∀ x z, run D (branches x z) = branches (run c x) z := by
  induction b with
  | gates u =>
    obtain ⟨D,hD,he⟩ := zero_control u
    exact ⟨D,D.length,hD,.gates D,hD,he⟩
  | @call b u hu =>
    obtain ⟨D,hD,he⟩ := zero_control u
    exact ⟨D,0,le_rfl,.call (.seed (.guarded hu hD he)),hD,he⟩
  | seq _ _ ih ik =>
    obtain ⟨a,i,hi,ha,la,ea⟩ := ih
    obtain ⟨b,j,hj,hb,lb,eb⟩ := ik
    refine ⟨a++b,i+j,by rw [Nat.mul_add]; exact Nat.add_le_add hi hj,.seq ha hb,?_,?_⟩
    · rw [List.length_append,List.length_append,Nat.mul_add]
      exact Nat.add_le_add la lb
    · intro x z
      rw [run_append,ea,eb,run_append]

theorem branches_all (v : Space (n+1)) :
    ∃ x z : Space n, v = branches x z := by
  refine ⟨split (flat n 1) v (fun _ => false),split (flat n 1) v (fun _ => true),?_⟩
  apply (split (flat n 1)).injective
  apply PiLp.ext
  intro b
  have hb : b = (fun _ => b 0) := funext fun i => congrArg b (Subsingleton.elim i 0)
  have neq : (fun _ : Fin 1 => false) ≠ (fun _ => true) := fun e => Bool.false_ne_true (congrFun e 0)
  cases h : b 0
  · have hf : b = fun _ => false := hb.trans (by rw [h])
    rw [hf]
    simp [branches,slot_block,neq]
  · have ht : b = fun _ => true := hb.trans (by rw [h])
    rw [ht]
    simp [branches,slot_block,Ne.symm neq]

theorem Item.rebuild (h : Item graph lib i J F H) (e : Under graph n i c) :
    ∃ u, run u = run c ∧ Under graph n i u ∧ Paid (Under lib) u (22*J) F H := by
  cases e with
  | plain hb =>
    obtain ⟨j,hj,l,hl,b⟩ := h.extended hb
    exact ⟨_,rfl,.plain hb,j,by omega,l,hl,plain_bill b⟩
  | guarded hb _ action =>
    obtain ⟨j,hj,l,hl,b⟩ := h.extended hb
    obtain ⟨D,k,hk,p,le,act⟩ := guard_length b
    refine ⟨D,?_,.guarded hb le act,k,by omega,l,hl,p⟩
    apply LinearIsometryEquiv.ext
    intro v
    obtain ⟨x,z,rfl⟩ := branches_all v
    rw [act,action]

theorem Item.replace (h : Item graph lib i J F H) (e : Extended (Under graph) n i c) :
    ∃ u, run u = run c ∧ Extended (Under graph) n i u ∧ Paid (Under lib) u (22*J) F H := by
  induction e with
  | seed q =>
    obtain ⟨u,eq,r,p⟩ := h.rebuild q
    exact ⟨u,eq,.seed r,p⟩
  | inverse q ih =>
    obtain ⟨u,eq,r,p⟩ := ih h
    exact ⟨dagger u,by rw [run_dagger,run_dagger,eq],.inverse r,p.dagger⟩
  | conjugate q ih =>
    obtain ⟨u,eq,r,p⟩ := ih h
    refine ⟨u.map QuerySegmentsConjugate.gate,?_,.conjugate r,p.conjugate⟩
    apply LinearIsometryEquiv.ext
    intro v
    rw [← bar_twice v,run_bar,run_bar,eq]
  | layout e q ih =>
    obtain ⟨u,eq,r,p⟩ := ih h
    refine ⟨place e u,?_,.layout e r,p.layout e⟩
    apply LinearIsometryEquiv.ext
    intro v
    apply (split e).injective
    apply PiLp.ext
    intro z
    rw [place_run,place_run,eq]

def Covers (graph lib : Library) (P Q : ℕ → ℕ) (H : ℝ) (l : List ℕ) : Prop :=
  ∀ i ∈ l, Item graph lib i (P i) (Q i) H

theorem Covers.expand (h : Covers graph lib P Q H l) (b : Billed (Extended graph) c j l) :
    Paid lib c (j + (l.map P).sum) (l.map Q).sum H := by
  induction b with
  | gates u => simpa using Paid.gates lib u H
  | @call i u hu => simpa using (h i (by simp)).extended hu
  | seq _ _ ih ik =>
    have a := ih (fun i hi => h i (List.mem_append_left _ hi))
    have d := ik (fun i hi => h i (List.mem_append_right _ hi))
    rw [List.map_append,List.map_append,List.sum_append,List.sum_append]
    exact (a.append d).relax (by omega)

theorem Covers.replace (h : Covers graph lib P Q H l)
    (b : Billed (Extended (Under graph)) c j l) :
    ∃ u, run u = run c ∧ Billed (Extended (Under graph)) u j l ∧
      Paid (Under lib) u (j + 22*(l.map P).sum) (l.map Q).sum H := by
  induction b with
  | gates u => exact ⟨u,rfl,.gates u,by simpa using Paid.gates (Under lib) u H⟩
  | @call i u hu =>
    obtain ⟨v,eq,r,p⟩ := (h i (by simp)).replace hu
    exact ⟨v,eq,.call r,by simpa using p⟩
  | seq _ _ ih ik =>
    obtain ⟨a,ea,ba,pa⟩ := ih (fun i hi => h i (List.mem_append_left _ hi))
    obtain ⟨d,ed,bd,pd⟩ := ik (fun i hi => h i (List.mem_append_right _ hi))
    refine ⟨a++d,?_,.seq ba bd,?_⟩
    · apply LinearIsometryEquiv.ext
      intro v
      rw [run_append,run_append,ea,ed]
    · rw [List.map_append,List.map_append,List.sum_append,List.sum_append]
      exact (pa.append pd).relax (by omega)

end FourierSchur.RowExtension

end
end

-- Row Recursion Ledger Linear
section

/-! A single extension circuit on all coefficient vectors. The register
permutations, prefix, narrow decoder and insertion use ordinary gates.
The two inverse alphabet shifts contribute reversed dimension lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model AppendInsert RectShift QueryPhysical
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (entry entry_norm exit_norm grouped linearPrice clean_flag prefix_step
  eight_errors packed_norm)
open GateBounds (narrow)
variable {M r d h w : ℕ} {G δ : ℝ} {lib : Library} {l : List ℕ}

theorem extension_of_step {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+h)}
    (hd : 2 ≤ d) (hsize : r+(d+h) ≤ 2*M)
    (he : Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (entry hu)
      (fun ψ => ∑ x, ψ x • RectEncoder.output hs (AppendPort.label x)) G δ l) :
    Extend lib M r d h w hu hs G δ l := by
  let src := fun x : Source M r d h w => front (AppendPort.lower r d h x)
    (RectEncoder.output hu (AppendPort.label (restrict r d h x)))
  let dst := fun x : Source M r d h w => RectEncoder.output hs (AppendPort.label x)
  have hi (ψ : Words (Source M r d h w)) : ‖∑ x, ψ x • src x‖ = ‖ψ‖ :=
    entry_norm hd (by omega) ψ
  have ho (ψ : Words (Source M r d h w)) : ‖∑ x, ψ x • dst x‖ = ‖ψ‖ :=
    exit_norm hd hsize ψ
  change TracedMove lib src dst G δ l
  obtain ⟨N,hx,hy,c,g,hg,hb,hc⟩ := he
  refine ⟨?_,N,hx,hy,c,g,hg,hb,?_⟩
  · intro I _ f a
    rw [← grouped f a src,← grouped f a dst,hi,ho]
  · intro I _ f a
    rw [← grouped f a src,← grouped f a dst,hi]
    exact hc _

theorem linear (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    0 ≤ η → Encoder lib M (2*Δ+h) v (by omega) E η lE →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extend lib M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L))
      (l₁ ++ l₂.reverse ++ lE ++ l₃ ++ l₄.reverse) := by
  obtain ⟨C,c,decode⟩ := projected_wide (A+1) B (by linarith)
  refine ⟨C,c,?_⟩
  intro lib l₁ l₂ l₃ l₄ lE M r Δ h w L g G₁ G₂ G₃ G₄ E η hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ hη child hf
  have hl : 1 ≤ L := by linarith
  have hd : 2 ≤ 2*Δ := by omega
  have hr : r+2*Δ ≤ 2*M := by omega
  have ht : 1 < t := parameter_gt hl hΔ
  have ht' := zero_lt_one.trans ht
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have he : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hn).trans hb
  let wt := fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖
  have a := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionLength.extension_entry (by omega) hr h w))
  have b := shift (by omega) hd hr h hδ c₁
  have f := (a.trans b).trans (Step.local_gates lib (prefix_step hl hb hA hΔ hu hs w))
  rw [zero_add] at f
  have dm := decode (by omega) hv hvw hl he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step lib wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) l₂.reverse := by
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionInsert.insert hd hs hn ht w))
  have enc := child_step hl hb hA hΔ hu hs w (add_nonneg hη hδ) child c₃
  have last := tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  have q := f.trans ((Step.local_gates lib (clean_flag (by omega) t v)).trans tail)
  simp only [List.nil_append,List.append_nil,List.append_assoc] at q ⊢
  apply extension_of_step hd hs
  obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
  refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => (e ψ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have hy := eight_errors (A:=A) hL
  dsimp only [δ] at *
  linarith only [hy,hδ]

end FourierSchur.RowRecursionLedger

end
end

-- Row Recursion Ledger Stage Data
section

/-! Typed digit converters at the entrance and exit of the printed
clock/split stage. The residual length is read from the compact digits,
so no residual clock needs to be supplied to the printed splitter. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionLedger.Stage
open AppendRoute BitCircuit RoutingCircuit Model
open AppendInsert (lowerReg)
open RowRecursion (Upper lowerClock)
open RowRecursionSplit
variable {M r d : ℕ}

def old (hd : 2 ≤ d) (i : Upper M r d) :=
  (lowerReg i.1,source hd (leftInput i),source hd (rightInput i))

def before (i : Upper M r d) :=
  ((lowerReg i.1,i.2.1),original (leftInput i),original (rightInput i))

def after (i : Upper M r d) :=
  ((lowerClock i.1,i.2.1),(retained (leftInput i),small (leftInput i)),
    (retained (rightInput i),small (rightInput i)))

def two (M : ℕ) := M * unitPrice M + M * unitPrice M
def withClock (M : ℕ) := readPrice M + (readPrice M + M * unitPrice M)

variable (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
include hd hn

theorem load : From (old (M:=M) (r:=r) hd) before (two M) := by
  have h := From.self (old (M:=M) (r:=r) hd)
  have f := pack_digits (original_code hd hn) (by omega) hn
  have a := h.snd.fst.trans (f.restrict leftInput)
  have b := h.snd.snd.trans (f.restrict rightInput)
  unfold two
  simpa only [Nat.zero_add] using! (h.fst.pair h.snd.fst.fst).pair (a.pair b)

theorem unload : From (before (M:=M) (r:=r) (d:=d)) (old hd) (two M) := by
  have h := From.self (before (M:=M) (r:=r) (d:=d))
  have f := unpack_digits (original_code hd hn) rfl (by omega) hn
  have a := (h.fst.snd.pair h.snd.fst).trans (f.restrict leftInput)
  have b := (h.fst.snd.pair h.snd.snd).trans (f.restrict rightInput)
  unfold two
  simpa only [Nat.zero_add] using! h.fst.fst.pair ((h.fst.snd.pair a).pair (h.fst.snd.pair b))

theorem recover : From (small (M:=M) (r:=r) (d:=d))
    (fun z => (target hd z).2) (withClock M) := by
  have h := read_length (fun z : Input M r d => small_pos z (by omega : d ≤ 2*M))
  have f := unpack_digits (small_code hd hn) (Nat.zero_add d) (by omega) (by omega)
  exact h.pair ((h.pair (From.self _)).trans f)

theorem finish : From (after (M:=M) (r:=r) (d:=d)) (pairTarget hd)
    (withClock M + withClock M) := by
  have h := From.self (after (M:=M) (r:=r) (d:=d))
  have t := h.fst.fst.pair (h.fst.snd.pair (h.snd.fst.fst.pair h.snd.snd.fst))
  have a := h.snd.fst.snd.trans ((recover hd hn).restrict leftInput)
  have b := h.snd.snd.snd.trans ((recover hd hn).restrict rightInput)
  simpa only [Nat.zero_add] using! t.pair (a.pair b)

theorem unfinish : From (pairTarget (M:=M) (r:=r) hd) after (two M) := by
  have h := From.self (pairTarget (M:=M) (r:=r) hd)
  have f := pack_digits (small_code hd hn) (by omega) (by omega)
  have a := h.snd.fst.trans (f.restrict leftInput)
  have b := h.snd.snd.trans (f.restrict rightInput)
  unfold two
  simpa only [Nat.zero_add] using! (h.fst.fst.pair h.fst.snd.fst).pair
    ((h.fst.snd.snd.fst.pair a).pair (h.fst.snd.snd.snd.pair b))

end FourierSchur.RowRecursionLedger.Stage

namespace FourierSchur.RowRecursionLedger.Stage
open AppendRoute BitCircuit RoutingCircuit Model FanInTwo LabelConversion
open AppendInsert (record)
open RowRecursion (Upper lowerClock)
open RowRecursionSplit
variable {M r d n m : ℕ} {A : Type} [BitCircuit.Encoding A]

structure Padded {A : Type} [BitCircuit.Encoding A] {n : ℕ} (h : width A ≤ n) where
  get : A

instance paddedEncoding (h : width A ≤ n) : BitCircuit.Encoding (Padded h) where
  width := n
  code x i := if hi : i.val < width A then code x.get ⟨i.val,hi⟩ else false
  inj := by
    rintro ⟨a⟩ ⟨b⟩ h₀
    congr 1
    apply BitCircuit.Encoding.inj
    funext i
    have he := congrFun h₀ (Fin.castLE h i)
    simp only [Fin.val_castLE,dif_pos i.isLt] at he
    exact he

theorem pad (h : width A ≤ n) : HasCost (fun x : A => (⟨x⟩ : Padded h)) 1 := by
  let p : Fin n → Fin (width A+1) := fun i =>
    if hi : i.val < width A then Fin.succ ⟨i.val,hi⟩ else 0
  refine ⟨1,le_rfl,.step (.const false) (.outputs p),fun x => ?_⟩
  funext i
  change (Fin.cons false (code x) : Bits (width A+1)) (p i) =
    if hi : i.val < width A then code x ⟨i.val,hi⟩ else false
  by_cases hi : i.val < width A
  · simp only [p,dif_pos hi,Fin.cons_succ]
  · simp only [p,dif_neg hi,Fin.cons_zero]

theorem unpad (h : width A ≤ n) : HasCost (fun x : Padded h => x.get) 0 := by
  apply HasCost.rewire (Fin.castLE h)
  intro x
  funext i
  change (if hi : i.val < width A then code x.get ⟨i.val,hi⟩ else false) = _
  rw [dif_pos i.isLt]

abbrev Block (M : ℕ) := Packed M (Digit M)
abbrev Low (M : ℕ) := Block M × Block M × Fin (M+1) × BitVec 0

def segment (i : Upper M r d) : Low M :=
  (⟨record i.1 false⟩,⟨record i.1 true⟩,i.2.1,0)

def front (hc : width (Low M) ≤ n) (hp : width (Block M) ≤ m) (i : Upper M r d) :=
  ((⟨segment i⟩ : Padded hc),(⟨⟨original (leftInput i)⟩⟩ : Padded hp),
    (⟨⟨original (rightInput i)⟩⟩ : Padded hp))

def back (hc : width (Fin (M+1) × Low M) ≤ n) (hp : width (Block M × Block M) ≤ m)
    (i : Upper M r d) :=
  ((⟨(i.1.1,segment i)⟩ : Padded hc),
    (⟨(⟨retained (leftInput i)⟩,⟨small (leftInput i)⟩)⟩ : Padded hp),
    (⟨(⟨retained (rightInput i)⟩,⟨small (rightInput i)⟩)⟩ : Padded hp))

theorem enter (hc : width (Low M) ≤ n) (hp : width (Block M) ≤ m) :
    From (before (M:=M) (r:=r) (d:=d)) (front hc hp) 5 := by
  have h := From.self (before (M:=M) (r:=r) (d:=d))
  have f := pack_cost_zero M (Digit M)
  have b := h.fst.snd.pair (LabelRankBits.const _ (0 : BitVec 0))
  have a := ((h.fst.fst.fst.map f).pair ((h.fst.fst.snd.map f).pair b)).map (pad hc)
  exact a.pair (((h.snd.fst.map f).map (pad hp)).pair ((h.snd.snd.map f).map (pad hp)))

theorem unenter (hc : width (Low M) ≤ n) (hp : width (Block M) ≤ m) :
    From (front (r:=r) (d:=d) hc hp) before 0 := by
  have h := From.self (front (r:=r) (d:=d) hc hp)
  have f := unpack_cost_zero M (Digit M)
  have a := h.fst.map (unpad hc)
  have b := (a.fst.map f).pair (a.snd.fst.map f)
  exact (b.pair a.snd.snd.fst).pair (((h.snd.fst.map (unpad hp)).map f).pair
    ((h.snd.snd.map (unpad hp)).map f))

theorem exit (hc : width (Fin (M+1) × Low M) ≤ n) (hp : width (Block M × Block M) ≤ m) :
    From (back (r:=r) (d:=d) hc hp) after 0 := by
  have h := From.self (back (r:=r) (d:=d) hc hp)
  have f := unpack_cost_zero M (Digit M)
  have a := h.fst.map (unpad hc)
  have b := (a.snd.fst.map f).pair (a.snd.snd.fst.map f)
  have u := h.snd.fst.map (unpad hp)
  have v := h.snd.snd.map (unpad hp)
  exact ((a.fst.pair b).pair a.snd.snd.snd.fst).pair
    (((u.fst.map f).pair (u.snd.map f)).pair ((v.fst.map f).pair (v.snd.map f)))

theorem unexit (hc : width (Fin (M+1) × Low M) ≤ n) (hp : width (Block M × Block M) ≤ m) :
    From (after (M:=M) (r:=r) (d:=d)) (back hc hp) 5 := by
  have h := From.self (after (M:=M) (r:=r) (d:=d))
  have f := pack_cost_zero M (Digit M)
  have b := h.fst.snd.pair (LabelRankBits.const _ (0 : BitVec 0))
  have a := (h.fst.fst.snd.fst.map f).pair ((h.fst.fst.snd.snd.map f).pair b)
  have u := (h.snd.fst.fst.map f).pair (h.snd.fst.snd.map f)
  have v := (h.snd.snd.fst.map f).pair (h.snd.snd.snd.map f)
  exact ((h.fst.fst.fst.pair a).map (pad hc)).pair ((u.map (pad hp)).pair (v.map (pad hp)))

end FourierSchur.RowRecursionLedger.Stage

/-! The actual input has the upper clock only. Expand the two columns
on the paired masks before adding the full clock. The identity is for
arbitrary linear combinations of source labels, including both clocks. -/
open scoped Classical
namespace FourierSchur.RowRecursionLedger.Stage
open Model NandCompiler BitCircuit
open RectShift (front_ket)
open AppendInsert (Source key Key upperWords restrict)
open AlphabetMask (Paired Pair low mergePair pair_injective)
open RowRecursionSplit (source source_code leftInput rightInput)
open RowRecursion (Upper rawBits liftWords input)
open RowRecursionLength (unclocked)
open RowRecursionBoundary (block_column)
open RectMiddle (front_sum front_smul)
open CutWidthProjection (Inputs)
open RowCut (Words)
open CutLaw (act act_apply)
variable {M r d h w n B : ℕ} {t : ℝ}

abbrev Pairs (x : Source M r d h w) := Paired (restrict r d h x).1.val r d
abbrev Basis (M r d h w : ℕ) := Σ x : Source M r d h w, Pairs x
def index (i : Basis M r d h w) : Upper M r d :=
  ⟨key (r+d) i.1,(restrict r d h i.1).1,i.2⟩

def weight (t : ℝ) (x : Source M r d h w) (z : Pairs x) :=
  HeckeFactor.split (low r d) _ t z (restrict r d h x).2.val

theorem column (hd : 2 ≤ d) (ht : 0 < t) (s : Key M) (q : Inputs M (r+d) w) :
    (∑ z : Paired q.1.val r d, HeckeFactor.split (low r d) q.1.val t z q.2.val •
      ket (code (old hd (⟨s,q.1,z⟩ : Upper M r d)))) =
      RectShift.front (code (AppendInsert.lowerReg s)) (AppendPort.column (by omega) t q) := by
  rcases q with ⟨k,p⟩
  have hu : 1 ≤ r+d := by omega
  have eq : AppendPort.column hu t (M:=M) (v:=w) ⟨k,p⟩ =
      ∑ z : Pair k.val (r+d), HeckeFactor.encode k.val (r+d) t z p.val •
        ket (join (RectOne.variableWord hu k z.1) (RectOne.variableWord hu k z.2)) := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [eq,front_sum]
  refine Fintype.sum_of_injective (mergePair (k:=k.val) (low r d))
    (pair_injective _) _ _ ?_ ?_
  · intro z hz
    have hzero : HeckeFactor.encode k.val (r+d) t z p.val = 0 :=
      HeckeSplit.unsupported_zero _ (HeckeCharacter.realization _ _) ht _ z hz p.val
    rw [hzero,zero_smul]
    simp [RectShift.front]
  · intro y
    rw [front_smul,front_ket,old,HodgeLift.code_prod,
      HodgeLift.code_prod (source hd (leftInput _)),source_code,source_code]
    rfl

theorem raw_column (hd : 1 ≤ d) (x : Source M r d h w) :
    (∑ i, upperWords M w r d h t i x • ket (rawBits hd i)) =
      ∑ z : Pairs x, weight t x z • ket (rawBits hd (index ⟨x,z⟩)) := by
  simp only [upperWords,Matrix.submatrix_apply,id_eq,AppendInsert.split]
  rw [block_column]
  unfold AppendInsert.splitWords
  rw [block_column]
  rfl

theorem input_eq (hd : 1 ≤ d) (ψ : Words (Source M r d h w)) :
    input hd t ψ = ∑ x, ψ x • ∑ z : Pairs x,
      weight t x z • ket (rawBits hd (index ⟨x,z⟩)) := by
  simp only [input,liftWords,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← raw_column hd x,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_comm (upperWords M w r d h t i x) (ψ x),mul_smul]

theorem lift (hd : 2 ≤ d) (ht : 0 < t)
    (hc : Reach (fun i : Basis M r d h w => ket (code (old hd (index i))))
      (fun i => ket (rawBits (d:=d) (by omega) (index i))) B) :
    Reach (unclocked (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (input (by omega) t) B := by
  obtain ⟨N,hx,hy,hu,hv,c,hg,hr⟩ := hc.sum (J:=Pairs) (weight t)
  refine ⟨N,hx,hy,hu,hv,c,hg,?_⟩
  intro ψ
  rw [input_eq]
  simp only [unclocked,map_sum,map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have a := hr x
  change run c (ReachPad hx (∑ z : Pairs x, weight t x z • ket (code (old hd (index ⟨x,z⟩))))) = _ at a
  rw [show (∑ z : Pairs x, weight t x z • ket (code (old hd (index ⟨x,z⟩)))) =
    RowRecursionLength.before (by omega) t x from column hd ht (key (r+d) x) (restrict r d h x)] at a
  simp only [map_sum,map_smul] at a
  rw [a]

open RowHalvingScale (Shift)
open QueryPhysical (Library)
open RectRegisters (A)
open RowRecursion (entry entry_norm region)
variable {m : ℕ} {lib : Library} {l : List ℕ} {G δ : ℝ}

theorem shift_first (hu : 1 ≤ r+d) (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (h : ℕ)
    (hδ : 0 ≤ δ) (hc : Shift lib M (r+d) w hu t G δ l) :
    Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (entry hu) (unclocked hu t) G δ l := by
  unfold Shift at hc
  rw [← AppendPort.column_one] at hc
  have q := (hc.reindex (restrict r d h)).left hδ (AppendPort.lower r d h)
  exact Step.of_move (q.superpose (J:=fun _ : Words (Source M r d h w) => Source M r d h w)
    (fun _ x => x) (fun ψ x => ψ x)) (entry_norm hd hs)

def preCost (M r d n m : ℕ) :=
  192*(two M+5+(0+two M)) +
    3*(width (AppendInsert.Bus M)+(A M (r+d)+A M (r+d))+(n+(m+m)))

def postCost (M d n m : ℕ) :=
  192*(0+(withClock M+withClock M)+(two M+5)) + 3*(n+(m+m)+region M d)

theorem pre (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (hc : width (Low M) ≤ n) (hp : width (Block M) ≤ m) :
    Reach (fun i : Upper M r d => ket (code (old hd i)))
      (fun i => ket (code (front hc hp i))) (preCost M r d n m) :=
  Reach.of_from ((load hd hn).trans (enter hc hp)) ((unenter hc hp).trans (unload hd hn))

theorem post (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (hc : width (Fin (M+1) × Low M) ≤ n) (hp : width (Block M × Block M) ≤ m) :
    Reach (fun i : Upper M r d => ket (code (back hc hp i)))
      (fun i => ket (rawBits (d:=d) (by omega) i)) (postCost M d n m) := by
  have he := Reach.of_from ((exit hc hp).trans (finish hd hn))
    ((unfinish hd hn).trans (unexit hc hp))
  simp only [RowRecursionSplit.pair_target_code] at he
  exact he

end FourierSchur.RowRecursionLedger.Stage

namespace FourierSchur.RowRecursionLedger.Stage
open BitCircuit AppendRoute RowRecursionSplit
open RowRecursion (TagReg region)

theorem fits {M r d n m B : ℕ} (hm : 1 ≤ M) (hn : r+d ≤ 2*M)
    (hb : B + 6*(n+(m+m)) ≤ 100000*(M*(Nat.clog 2 (M+1)+1)^3)) :
    preCost M r d n m + B + postCost M d n m ≤ 2 * fee M := by
  let L := Nat.clog 2 (M+1)+1
  have hs : size M ≤ L := size_le _
  have hl : Nat.clog 2 (M+1) < L := Nat.lt_succ_self _
  have hc : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have hh : 1 ≤ M*L^3 := Nat.mul_pos hm (Nat.pow_pos (Nat.succ_pos _))
  have hr : readPrice M ≤ 20*(M*L^3) := by
    have he : 4*size M+7+2+Nat.clog 2 (M+1)*3 ≤ 16*L^3 := by omega
    have h := Nat.mul_le_mul_left M he
    rw [Nat.mul_left_comm M 16] at h
    unfold readPrice
    omega
  have hq : charge M = 10000*(M*L^3) := Nat.mul_assoc _ _ _
  have hp := bill hm hn
  unfold forwardPrice inversePrice at hp
  rw [hq] at hp
  have he : preCost M r d n m =
      192*(two M+5+(0+two M)) + 3*((M*size M+M*size M) +
        ((Nat.clog 2 (M+1) + M*Nat.clog 2 (r+d)) +
         (Nat.clog 2 (M+1) + M*Nat.clog 2 (r+d))) + (n+(m+m))) := by
    simp only [preCost,AppendInsert.Bus,Reg,width_product,width_function,Fintype.card_fin,
      RectRegisters.A]
    rfl
  have hf : postCost M d n m =
      192*(0+(withClock M+withClock M)+(two M+5)) + 3*(n+(m+m)+
        ((Nat.clog 2 (M+1)+(M*size M+M*size M) +
          (Nat.clog 2 (M+1)+(M*size M+M*size M))) +
        ((Nat.clog 2 (M+1) + M*Nat.clog 2 d)+(Nat.clog 2 (M+1)+M*Nat.clog 2 d)))) := by
    simp only [postCost,region,TagReg,AppendInsert.Bus,Reg,width_product,width_function,Fintype.card_fin,
      RectRegisters.A]
    rfl
  rw [he,hf]
  unfold withClock two
  unfold L at hp hr hh
  omega

end FourierSchur.RowRecursionLedger.Stage

end
end

-- Interaction Layer Link Power
section

/-! The physical bank, both data conversions, the phase preparations
and the length-dependent metadata all fit a single near-linear fee. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open BitCircuit
open QueryPulseThreshold (base digits threshold)
open InteractionLayerShare (Clock)
open InteractionLayerCommonPhase (prepare)
open InteractionLayerRoute (forwardFee digitFee)
variable {M d p L t m r R : ℕ} {A : ℝ}

theorem setup (hM : 0 < M) (hp : p ≤ L^t)
    (hk : Nat.clog 2 (M+1) ≤ L^t) (hd : Nat.clog 2 d ≤ L^t)
    (h₀ : 16 ≤ L^t) :
    InteractionLayerShare.loadFee M d (width (Dial p)) + 2 * prepare M d R +
      192 * (digitFee (M+1) + R) ≤ 20000*(M*L^t)+576*R := by
  have h₁ := Nat.le_mul_of_pos_left (L^t) hM
  have h₂ := Nat.le_mul_of_pos_right M (by omega : 0 < L^t)
  have h₃ := Nat.mul_le_mul_left M hp
  have h₄ := Nat.mul_le_mul_left M hk
  have h₅ := Nat.mul_le_mul_left M hd
  have hw : width (Dial p) = 2*(2*p+4) := by
    unfold Dial
    rw [width_function,Fintype.card_bool]
    rfl
  have hb : SmallCycleControl.bits M = Nat.clog 2 (M+1) := rfl
  have ha : RectRegisters.A M d = Nat.clog 2 (M+1) + M * Nat.clog 2 d := by
    change width (Fin (M+1)) + width (Fin M → Fin d) = _
    rw [width_function,Fintype.card_fin]
    rfl
  simp only [hw,prepare,InteractionLayerShare.loadFee,InteractionLayerShare.fetchFee,hb,ha,digitFee,
    InteractionLayerDock.word_bits]
  nlinarith only [hM,h₀,h₁,h₂,h₃,h₄,h₅,hk,hd,hp]

theorem common_power (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hn : m ≤ Nat.clog 2 d) (hR : R ≤ M*L^(4*t+27)) :
    commonFee p M d m R ≤ M * L^(4*t+44) := by
  have hl := (base hL).1
  have hl' : L^2 ≤ L^t := Nat.pow_le_pow_right (by omega) ht
  have h₀ : 16 ≤ L^t := (show 16 ≤ L^2 from Nat.pow_le_pow_left hl 2).trans hl'
  have hk : Nat.clog 2 (M+1) ≤ L^t := by
    refine (Nat.clog_mono_right 2 (show M+1 ≤ 2*(2*M) by omega)).trans ?_
    exact (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).2.trans hl'
  have hb : Nat.clog 2 d ≤ L^t := (Nat.le_add_right _ 1).trans
    ((digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1.trans hl')
  have hu := setup (R:=R) hM hp hk hb h₀
  have hs := pool_card d m
  have hj (j) (h : j ∈ pool d m) := pool_ok h
  have hx : L^t ≤ L^(4*t+27) := Nat.pow_le_pow_right (by omega) (by omega)
  have htag : width (Clock M × Dial p) ≤ M*L^(4*t+27) := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ hM)
    have hh : L^(t+2) ≤ L^(4*t+27) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁₆ : L^t * 16 ≤ L^(t+2) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)
    have hw : width (Clock M × Dial p) = Nat.clog 2 (M+1) + 2*(2*p+4) := by
      unfold Dial
      rw [width_product,width_function,Fintype.card_bool]
      rfl
    omega
  have hf := InteractionLayerDynamic.cut_power hL ht hM hm hd hp hn hs hj
  have hr := InteractionLayerUnpack.fee_bound hL ht hM hm hd hs hj
  have hc := cut_price hL hM hm hd (hp.trans hx) (by omega) htag hs hj hf hr
  have h₁ : M*L^t ≤ M*L^(4*t+27) := Nat.mul_le_mul_left _ hx
  have h₂ : M*L^(4*t+27) * 65536 ≤ M*L^(4*t+43) := by
    rw [show 4*t+43 = 4*t+27+16 by omega,pow_add L (4*t+27) 16,← mul_assoc]
    exact Nat.mul_le_mul_left _ ((by decide : 65536 ≤ 4^16).trans (Nat.pow_le_pow_left hl _))
  have h₃ : M*L^(4*t+43) * 4 ≤ M*L^(4*t+44) := by
    rw [show 4*t+44 = (4*t+43)+1 by omega,pow_succ L (4*t+43),← mul_assoc]
    exact Nat.mul_le_mul_left _ hl
  rw [show 4*t+27+16 = 4*t+43 by omega] at hc
  unfold cutFee middleFee loadFee rowFee at hc
  unfold commonFee dockFee frameFee panelFee InteractionLayerCommonPhase.fee rowFee
  omega

theorem bus_power {D w u : ℕ} {X : Type}
    (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hR : R ≤ M*L^(4*t+27))
    (hP : ∀ n ≤ Nat.clog 2 M, ∀ i < (Nat.clog 2 M+2)*Nat.clog 2 d,
      ∀ rs : Strips M d, (∀ k, Pick n i (rs k)) → (∀ k, QueryCutLevelRows.Cuts (rs k)) → Panels rs R)
    (hd₀ : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D) :
    InteractionLayerNext.BandTree.Bus p D w u M d (M * L^(4*t+44)) X hd₀ := by
  have hl := (base hL).1
  refine assemble p hd₀ hD hw ?_ hP (fun _ hn => common_power hL ht hM hm hd hp hn hR)
  intro n hn
  exact (InteractionLayerDock.price hL ht hM hm hd hp hn).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

end FourierSchur.InteractionLayerLink

end
end

-- Digital Pulse Calls
section

/-! # Algorithm 7.2, line 5. Repeating the physical matrix-controlled tensor call

The control word and length stay in the same registers across all calls.
The powers below act on arbitrary joint amplitudes, without measuring
the Hamiltonian or asking the circuit to test its operator norm.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DigitalPulse
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open TensorCall (Input Raw transform exactInput exactOutput physical)
open SmallAmplifyTM (copies copies_length copies_succ)
open scoped Matrix.Norms.L2Operator ShearGatesPhysical Classical
variable {u b l p d q : ℕ} {B δ : ℝ}

def progress (x : Input l b p d) (j : ℕ) : Input l b p d := by
  let y := transform (fun h => (target d h)^j) x.val
  have drop (h : Block b p) (hh : x.val h = 0) : y h = 0 := by
    funext k
    simp [y,transform,hh]
  refine ⟨y,?_,fun h hh => x.property.2 h (mt (drop h) hh)⟩
  refine Eq.trans ?_ x.property.1
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : x.val h = 0
  · rw [drop h he,he]
  have hu : target d h ∈ unitary (Mat b) :=
    hamiltonian_unitary (x.property.2 h he).1
  exact Finset.sum_congr rfl fun k _ => TensorCall.tensor_mass ((unitary _).pow_mem hu j) (x.val h k)

theorem progress_start (x : Input l b p d) : progress x 0 = x := by
  apply Subtype.ext
  funext h k
  change SlotBlocks.tensor k.val (target d h ^ 0) (x.val h k) = _
  rw [pow_zero,HighestWeight.tensor_one]

theorem progress_step (hb : 2 ≤ b) (x : Input l b p d) (j : ℕ) :
    exactInput hb (progress x (j+1)) = exactOutput hb (progress x j) := by
  apply congrArg (physical hb BitCircuit.code)
  funext h k
  change SlotBlocks.tensor k.val (target d h ^ (j+1)) (x.val h k) =
    SlotBlocks.tensor k.val (target d h) (SlotBlocks.tensor k.val (target d h ^ j) (x.val h k))
  rw [pow_succ',HighestWeight.tensor_mul]

theorem repeated_call (hb : 2 ≤ b) (q : ℕ)
    (h : RoutedBoth (fun x : Input l b p d => exactInput hb x) (fun x => exactOutput hb x) B δ) :
    RoutedBoth (fun x : Input l b p d => exactInput hb x)
      (fun x => exactInput hb (progress x q)) (q*B) (q*δ) := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := h
  apply Routed.both
  refine ⟨N,hx,hx,copies c q,?_,?_⟩
  · rw [copies_length,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  intro x
  dsimp only
  induction q with
  | zero =>
    rw [progress_start]
    change ‖run [] _ - _‖ ≤ _
    simp [run]
  | succ j ih =>
    rw [copies_succ,run_append,progress_step,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (run c (ReachPad hx (exactInput hb (progress x j)))) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add ih (he (progress x j)).1

open Tableaux (Word)
open NandCompiler (ket)
open TensorCall (single fixedSrc vector InputWidth)
open BitCircuit (width code)
open ShuffleLift (slot)
open Control (flat)
open GridFlagAux (turn)

abbrev V (k b : ℕ) := EuclideanSpace ℂ (Word k b)

def basisInput (k : Fin (l+1)) (H : Block b p) (x : V k.val b)
    (hx : ‖x‖ = 1) (hH : IsSelfAdjoint (decode d H) ∧ ‖decode d H‖ ≤ 1) :
    Input l b p d := by
  refine ⟨Pi.single H (single k x.ofLp),?_,?_⟩
  · rw [Finset.sum_eq_single H]
    · rw [Pi.single_eq_same,TensorCall.single_norm]
      change (∑ y, ‖x y‖ ^ 2) = 1
      rw [← EuclideanSpace.norm_sq_eq x,hx,one_pow]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  intro j hj
  by_cases h : j = H
  · subst j
    exact hH
  exact False.elim (hj (Pi.single_eq_of_ne h _))

def packet (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b p) (x : Word k.val b → ℂ) :
    Space (width (Block b p) + InputWidth l b) :=
  slot (turn (flat _ _)) (code H) (fixedSrc hb k x)

theorem packet_norm (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b p)
    (x y : Word k.val b → ℂ) :
    ‖packet hb k H x - packet hb k H y‖ =
      ‖(WithLp.toLp 2 (x-y) : V k.val b)‖ := by
  have hi : Function.Injective (SchurFront.variableWord hb k) := by
    intro i j h
    have e : (⟨k,i⟩ : SchurFront.VarWord l b) = ⟨k,j⟩ := RectFJ.word_injective hb h
    simpa using e
  rw [packet,packet,← map_sub,LinearIsometry.norm_map,fixedSrc,fixedSrc,← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  exact ShuffleLift.norm_basis _ hi (x-y)

theorem packet_progress (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b p) (x : V k.val b)
    (hx : ‖x‖ = 1) (hH : IsSelfAdjoint (decode d H) ∧ ‖decode d H‖ ≤ 1) (j : ℕ) :
    exactInput hb (progress (basisInput k H x hx hH) j) =
      packet hb k H (SlotBlocks.tensor k.val (target d H ^ j) x.ofLp) := by
  unfold exactInput physical
  rw [Finset.sum_eq_single H]
  · apply congrArg (slot _ _)
    unfold vector
    rw [Finset.sum_eq_single k]
    · simp only [progress,basisInput,transform,Pi.single_eq_same,TensorCall.single,fixedSrc]
    · intro i _ hi
      simp [progress,basisInput,transform,TensorCall.single,Pi.single_eq_of_ne hi]
    · simp
  · intro h _ hh
    simp [progress,basisInput,transform,Pi.single_eq_of_ne hh,vector]
  · simp

theorem packet_start (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b p) (x : V k.val b)
    (hx : ‖x‖ = 1) (hH : IsSelfAdjoint (decode d H) ∧ ‖decode d H‖ ≤ 1) :
    exactInput hb (basisInput k H x hx hH) = packet hb k H x.ofLp := by
  simpa only [progress_start,pow_zero,HighestWeight.tensor_one] using
    packet_progress hb k H x hx hH 0

def encodeWord {k : ℕ} (e : Fin u ↪ Fin b) (v : V k u) : V k b :=
  WithLp.toLp 2 (wordInclusion k e *ᵥ v.ofLp)

theorem encodeWord_norm [NeZero u] {k : ℕ} (e : Fin u ↪ Fin b) (v : V k u) :
    ‖encodeWord e v‖ = ‖v‖ := by
  have h (P : Matrix (Word k b) (Word k u) ℂ) (hP : ‖P‖ ≤ 1) :
      ‖(WithLp.toLp 2 (P *ᵥ v.ofLp) : V k b)‖ ≤ ‖v‖ :=
    (Matrix.l2_opNorm_mulVec P v).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  refine le_antisymm (h _ (wordInclusion_le k e)) ?_
  have hl : ‖(wordInclusion k e)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact wordInclusion_le k e
  have he : (wordInclusion k e)ᴴ *ᵥ (encodeWord e v).ofLp = v.ofLp := by
    change (wordInclusion k e)ᴴ *ᵥ (wordInclusion k e *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec,wordInclusion_iso,Matrix.one_mulVec]
  have hx := (Matrix.l2_opNorm_mulVec (wordInclusion k e)ᴴ (encodeWord e v)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hl)
  rw [he] at hx
  exact hx

/-- A group in a cell meeting the analytic good set. The data vector
    is arbitrary on this length sector. Only the rounded block is retained
    on the matrix control wires of the tensor circuit. -/
structure Group (u b q : ℕ) (η : ℝ) where
  e : Fin u ↪ Fin b
  k : Fin (b^2+1)
  dual : Bool
  t : ℝ
  Z : Mat u
  Y : Mat u
  x : V k.val u
  ht : |t| ≤ 1
  hz : 2 * ‖Z‖ ≤ q
  hs : IsSelfAdjoint Z
  hy : IsSelfAdjoint Y
  hc : ‖Y-Z‖ ≤ η
  hx : ‖x‖ = 1

variable {η : ℝ}

namespace Group

variable (G : Group u b q η)

def control (d : ℕ) := pad G.e G.dual G.t q d G.k.val G.Y

theorem promise (hq : 0 < q) (hm : radius b q d η ≤ 1/2) :
    IsSelfAdjoint (decode d (G.control d)) ∧ ‖decode d (G.control d)‖ ≤ 1 :=
  call_promise G.e G.dual G.k.val hq G.ht G.hz G.hy G.hc hm

def src (hb : 2 ≤ b) (d : ℕ) :=
  packet hb G.k (G.control d) (encodeWord G.e G.x).ofLp

def dst (hb : 2 ≤ b) (d : ℕ) :=
  packet hb G.k (G.control d)
    (wordInclusion G.k.val G.e *ᵥ SlotBlocks.tensor G.k.val
      (ideal G.dual G.t G.Z) G.x.ofLp)

variable [NeZero u]

def input (hq : 0 < q) (hm : radius b q d η ≤ 1/2) : Input (b^2) b (d+3) d :=
  basisInput G.k (G.control d) (encodeWord G.e G.x)
    ((encodeWord_norm G.e G.x).trans G.hx) (G.promise hq hm)

theorem input_eq (hb : 2 ≤ b) (hq : 0 < q) (hm : radius b q d η ≤ 1/2) :
    exactInput hb (G.input hq hm) = G.src hb d :=
  packet_start _ _ _ _ _ _

theorem output_error (hb : 2 ≤ b) (hq : 0 < q) (hm : radius b q d η ≤ 1/2) :
    ‖exactInput hb (progress (G.input hq hm) q) - G.dst hb d‖ ≤
      G.k.val * (q * radius b q d η) := by
  let _ : NeZero b := ⟨by omega⟩
  rw [input,packet_progress,dst,packet_norm]
  let U := target d (G.control d)
  let P := wordInclusion G.k.val G.e
  let W := ideal G.dual G.t G.Z
  change ‖(WithLp.toLp 2 (HighestWeight.powerMatrix G.k.val (U^q) *ᵥ (P *ᵥ G.x.ofLp) -
      P *ᵥ (HighestWeight.powerMatrix G.k.val W *ᵥ G.x.ofLp)) : V G.k.val b)‖ ≤ _
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.sub_mulVec,wordMatrix_pow]
  refine (Matrix.l2_opNorm_mulVec _ G.x).trans ?_
  rw [G.hx,mul_one]
  exact embedded_error G.e G.dual G.k.val hq G.ht G.hz G.hs G.hy G.hc hm

end Group

variable [NeZero u]

/-- Digital and implementation errors add on the actual initialized wires.
    Every group, including the empty word, uses the same circuit. -/
theorem grouped_call (hb : 2 ≤ b) (hq : 0 < q) (hm : radius b q d η ≤ 1/2)
    (h : RoutedBoth (fun x : Input (b^2) b (d+3) d => exactInput hb x)
      (fun x => exactOutput hb x) B δ) :
    RoutedBoth (fun G : Group u b q η => G.src hb d) (fun G => G.dst hb d)
      (q*B) (q*δ + (b:ℝ)^2 * (q * radius b q d η)) := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := repeated_call hb q h
  apply Routed.both
  refine ⟨N,hx,hy,c,hc,?_⟩
  intro G
  dsimp only
  rw [← G.input_eq hb hq hm]
  have hη := (norm_nonneg _).trans G.hc
  have hm' : 0 ≤ radius b q d η := by unfold radius; positivity
  have hk : (G.k.val:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.le_of_lt_succ G.k.isLt
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ReachPad hy (exactInput hb (progress (G.input hq hm) q))) _).trans ?_
  refine add_le_add (he (G.input hq hm)).1 ?_
  rw [← map_sub,LinearIsometry.norm_map]
  exact (G.output_error hb hq hm).trans (mul_le_mul_of_nonneg_right hk (by positivity))

/-- Cost in terms of the four Fourier calls required by Lemma 3.3.
    No uniform printer for those calls is inferred from an instance cost. -/
theorem fourier_cost {τ A c : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B : ℝ, ∃ C : ℕ, 0 < B ∧
      ∀ (u b q d : ℕ) [NeZero u] (L g η : ℝ) (hb : 2 ≤ b), 0 < q →
      1 ≤ L → (b:ℝ) ≤ Real.exp (c*L) → ((d+3:ℕ):ℝ) ≤ L^c →
      radius b q d η ≤ 1/2 →
      (GateBounds.full Main.data (b^2)).has g (Real.exp (-(A+12)*L)) →
      RoutedBoth (fun G : Group u b q η => G.src hb d) (fun G => G.dst hb d)
        (q * (4*g+B*(b:ℝ)^τ*L^C))
        (q * Real.exp (-A*L) + (b:ℝ)^2 * (q * radius b q d η)) := by
  obtain ⟨B,C,hB,h⟩ := TensorFinal.lemma_3_3 hτ hA hc
  refine ⟨B,C,hB,?_⟩
  intro u b q d hu L g η hb hq hL he hd hm hf
  exact grouped_call hb hq hm (h (b^2) b (d+3) d L g hb (by nlinarith) le_rfl hL he
    (by omega) hd (by omega) hf)

/-- A concrete instantiation with the direct Fourier circuit. Its cost is
    stated separately from the sharper recursive call accounting. -/
theorem direct_cost {τ A c : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : 0 < c) :
    ∃ F B : ℝ, ∃ s C : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (u b q d : ℕ) [NeZero u] (L η : ℝ) (hb : 2 ≤ b), 0 < q →
      1 ≤ L → (b:ℝ) ≤ Real.exp (c*L) → ((d+3:ℕ):ℝ) ≤ L^c →
      radius b q d η ≤ 1/2 →
      RoutedBoth (fun G : Group u b q η => G.src hb d) (fun G => G.dst hb d)
        (q * (4*(F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) / Real.exp (-(A+12)*L))^s) +
          B*(b:ℝ)^τ*L^C))
        (q * Real.exp (-A*L) + (b:ℝ)^2 * (q * radius b q d η)) := by
  obtain ⟨B,C,hB,h⟩ := fourier_cost hτ hA hc
  obtain ⟨F,hF,s,hf⟩ := SmallCapacity.direct
  refine ⟨F,B,s,C,hF,hB,?_⟩
  intro u b q d hu L η hb hq hL he hd hm
  apply h u b q d L _ η hb hq hL he hd hm
  have hd' : Real.exp (-(A+12)*L) ≤ 1/10 :=
    (Real.exp_le_exp.mpr (by linarith : -(A+12)*L ≤ -(A+10)*L)).trans
      (TensorAccuracy.precision hA hL).2.1
  obtain ⟨a,circ,hc',hx⟩ := hf (b^2) _ (by nlinarith) (Real.exp_pos _) hd' (fun _ => True)
  exact ⟨a,circ,hc',fun x y hxy hx' => (hx x y hxy hx').1⟩

/-- A linear budget for the fractional precision. -/
def precision (A c L : ℝ) : ℕ := ⌈(A+4*c+2)*L/Real.log 2⌉₊

theorem precision_upper {A c L : ℝ} (hA : 0 < A) (hc : 0 < c) (hL : 1 ≤ L) :
    ((precision A c L + 3 : ℕ) : ℝ) ≤ ((A+4*c+2)/Real.log 2 + 4)*L := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL' : 0 < L := by linarith
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (A+4*c+2)*L/Real.log 2)
  unfold precision
  push_cast
  linarith [show (A+4*c+2)*L/Real.log 2 = (A+4*c+2)/Real.log 2 * L by ring]

theorem precision_bound {A c L : ℝ} (hA : 0 < A) (hL : 1 ≤ L)
    (hb : 2 ≤ b) (hq : 0 < q) (hbe : (b:ℝ) ≤ Real.exp (c*L))
    (hqe : (q:ℝ) ≤ Real.exp (c*L)) (hη : 0 ≤ η)
    (hη' : η ≤ Real.exp (-(A+2*c+2)*L)) (hd : precision A c L ≤ d) :
    radius b q d η ≤ 1/2 ∧
    q*Real.exp (-(A+c+2)*L) + (b:ℝ)^2 * (q * radius b q d η) ≤ Real.exp (-A*L) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hd' : (A+4*c+2) * L ≤ d * Real.log 2 :=
    (div_le_iff₀ hlog).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd))
  have hp : ((2:ℝ)^d)⁻¹ ≤ Real.exp (-(A+4*c+2)*L) := by
    have eq : ((2:ℝ)^d)⁻¹ = Real.exp (-(d*Real.log 2)) := by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    rw [eq,Real.exp_le_exp]
    linarith
  let ε := Real.exp (-(A+2)*L)
  have he : 0 < ε := Real.exp_pos _
  have h1 : (b:ℝ)^3 * q * ((2:ℝ)^d)⁻¹ ≤ ε := by
    refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hbe 3) hqe
      (by positivity) (by positivity)) hp (by positivity) (by positivity)).trans ?_
    unfold ε
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith
  have h2 : (b:ℝ)^2 * η ≤ ε := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hbe 2) hη' hη
      (by positivity)).trans ?_
    unfold ε
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith
  have h3 : q*Real.exp (-(A+c+2)*L) ≤ ε := by
    refine (mul_le_mul_of_nonneg_right hqe (Real.exp_pos _).le).trans ?_
    unfold ε
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have hr : (b:ℝ)^2 * (q * radius b q d η) ≤ 2*ε := by
    rw [radius,mul_add (q:ℝ),mul_div_cancel₀ η (by positivity : (q:ℝ) ≠ 0)]
    linarith
  have hu : 4*ε ≤ Real.exp (-A*L) := by
    have hh : 4 ≤ Real.exp (2 * L) := by
      rw [two_mul,Real.exp_add]
      nlinarith [Real.add_one_le_exp L]
    refine (mul_le_mul_of_nonneg_right hh he.le).trans ?_
    unfold ε
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have hn : 0 ≤ radius b q d η := by unfold radius; positivity
  constructor
  · have hl := le_mul_of_one_le_left hn hq'
    have ht := le_mul_of_one_le_left (by positivity : 0 ≤ q * radius b q d η)
      (by nlinarith : 1 ≤ (b:ℝ)^2)
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -A*L ≤ 0)]
  · linarith

theorem precision_power {A c L : ℝ} (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hL' : (A+4*c+2)/Real.log 2 + 4 ≤ L) :
    ((precision A c L + 3 : ℕ):ℝ) ≤ L^c := by
  refine (precision_upper hA (by linarith) hL).trans
    ((mul_le_mul_of_nonneg_right hL' (by linarith : 0 ≤ L)).trans ?_)
  rw [← pow_two,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hL hc

/-- Exponential accuracy with a fixed linear choice of precision and a
    concrete (nonrecursive) implementation of every Fourier subcall. -/
theorem direct_accurate {τ A c : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s C : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (u b q : ℕ) [NeZero u] (L η : ℝ) (hb : 2 ≤ b), 0 < q →
      1 ≤ L → (A+4*c+2)/Real.log 2 + 4 ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      0 ≤ η → η ≤ Real.exp (-(A+2*c+2)*L) →
      RoutedBoth (fun G : Group u b q η => G.src hb (precision A c L))
        (fun G => G.dst hb (precision A c L))
        (q * (4*(F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) /
          Real.exp (-(A+c+2+12)*L))^s) + B*(b:ℝ)^τ*L^C))
        (Real.exp (-A*L)) := by
  obtain ⟨F,B,s,C,hF,hB,h⟩ := direct_cost hτ (by linarith : 0 < A+c+2)
    (by linarith : 0 < c)
  refine ⟨F,B,s,C,hF,hB,?_⟩
  intro u b q hu L η hb hq hL hL' he hq' hη hη'
  obtain ⟨hm,he'⟩ := precision_bound hA hL hb hq he hq' hη hη' le_rfl
  obtain ⟨N,hx,hy,C',hc',hd⟩ := h u b q _ L η hb hq hL he (precision_power hA hc hL hL') hm
  exact ⟨N,hx,hy,C',hc',fun G => ⟨(hd G).1.trans he',(hd G).2.trans he'⟩⟩

end FourierSchur.DigitalPulse

end
end

-- Small Capacity Scale
section

/-! Absorb any fixed polynomial capacity threshold into the common
logarithmic factor of the recursion, at exponential accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace FourierSchur.SmallCapacity
open GateBounds
variable {n : ℕ} {A L : ℝ}

def error (A L : ℝ) := Real.exp (-((A+5)*L))

theorem error_le (ha : 0 < A) (hl : 2 ≤ L) :
    0 < error A L ∧ error A L ≤ 1/10 ∧ error A L ≤ Real.exp (-(A*L)) := by
  unfold error
  refine ⟨Real.exp_pos _,?_,Real.exp_le_exp.mpr (by linarith)⟩
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10) (by
    nlinarith [Real.add_one_le_exp ((A+5)*L)])

theorem log_le (ha : 0 < A) (hn : 2 ≤ n) (hl : 2 ≤ L) (h : Real.log n ≤ L) :
    0 ≤ Real.log (n/error A L) ∧ Real.log (n/error A L) ≤ (A+6)*L := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he,he',_⟩ := error_le ha hl
  refine ⟨(by norm_num : (0:ℝ) ≤ 1).trans (Krovi.logarithm hn he he').1,?_⟩
  rw [Real.log_div (by positivity) he.ne',error,Real.log_exp]
  linarith

theorem absorb (s r : ℕ) {C : ℝ} (hc : 0 < C) (ha : 0 < A) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ (n : ℕ) (L : ℝ),
      2 ≤ n → 2 ≤ L → Real.log n ≤ L → (n:ℝ) ≤ L^r →
      C*(n:ℝ)^4*Real.log (n/error A L)^s ≤ n*L^c := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (C*(A+6)^s) (by norm_num : (1:ℝ) < 2)
  refine ⟨max 1 ((d+r*3+s:ℕ):ℝ),le_max_left _ _,?_⟩
  intro c he n L hn hl h h'
  obtain ⟨h₁,h₂⟩ := log_le ha hn hl h
  have hl' : 1 ≤ L := by linarith
  have hi : C*(A+6)^s ≤ L^d := hd.le.trans (pow_le_pow_left₀ (by norm_num) hl d)
  calc
    _ ≤ C*(n:ℝ)^4*((A+6)*L)^s := by gcongr
    _ = n*(C*(A+6)^s*(n:ℝ)^3*L^s) := by rw [mul_pow];ring
    _ ≤ n*(L^d*(L^r)^3*L^s) := by gcongr
    _ = n*L^((d+r*3+s:ℕ):ℝ) := by rw [Real.rpow_natCast,pow_add,pow_add,pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl'
      ((le_max_right _ _).trans he)) (by positivity)

theorem base (r : ℕ) (ha : 0 < A) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ (m w : ℕ) (L : ℝ),
      2 ≤ m → 2 ≤ L → Real.log m ≤ L → (m:ℝ) ≤ L^r →
      (narrow Main.data m w).has (m*L^c) (Real.exp (-(A*L))) := by
  obtain ⟨C,hC,s,h⟩ := narrow_direct
  obtain ⟨c₀,hc,hb⟩ := absorb s r hC ha
  refine ⟨c₀,hc,?_⟩
  intro c he m w L hm hl h₁ h₂
  obtain ⟨hd,hu,hh⟩ := error_le ha hl
  exact mono (h m w _ hm hd hu) (hb c he m L hm hl h₁ h₂) hh

end FourierSchur.SmallCapacity

end
end

-- Recursion Node Tensor Bank
section

/-! Section 3. Match the two recursive premises of Reduces.step
to the list of all direct and segmented calls. Charge each positive
segment once to the same node's work and error reserves. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion GateBounds
open TensorCall (Input exactInput exactOutput)
variable {m W : ℕ} {B X A p c : ℝ}

theorem supply_children (D : Node m W B) {calls tensors : List ℕ}
    (hc : List.ofFn D.d = calls) (_ht : List.ofFn D.a = tensors)
    (R : ℕ → ℕ → Prop) (hd : ∀ i, R (D.d i) (min W (D.d i)))
    (hs : ∀ l, 2 ≤ l → l ≤ segmentSize (radius m W) X → R l l) :
    ∀ i ∈ childList W (segmentSize (radius m W) X) calls tensors, R i.1 i.2 := by
  intro z hz
  rw [childList,List.mem_append,List.mem_map,List.mem_flatMap] at hz
  rcases hz with ⟨u,hu,rfl⟩|⟨a,_,ha⟩
  · rw [← hc,List.mem_ofFn] at hu
    obtain ⟨i,rfl⟩ := hu
    exact hd i
  · obtain ⟨l,hl,hz⟩ := List.mem_flatMap.mp ha
    have h := (segment_fit (size_pos _ _) hl).1
    by_cases h₀ : l ≤ 1
    · simp [fourierList,h₀] at hz
    · rw [fourierList,if_neg h₀,List.mem_replicate] at hz
      obtain ⟨_,rfl⟩ := hz
      exact hs l (by omega) h

/-- For every admissible tensor dimension and bit precision, all
nonempty segments have the physical circuit of Lemma 3.3. The two
quantitative conclusions refer to that very same list of requests. -/
theorem segment_bank (hp : Rank.omega < 2+p) (hA : 0 < A) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {m W : ℕ} {B L X : ℝ} (D : Node m W B)
      {calls tensors : List ℕ}, List.ofFn D.d = calls → List.ofFn D.a = tensors →
      W ≤ m → (m:ℝ) ≤ Real.exp (c*L) → B ≤ Real.exp (c*L) → F*L^E ≤ B → 1 ≤ L →
      ∀ g : ℕ → ℕ → ℝ,
      let ε := Real.exp (-((A+2*c)+12)*L)
      (∀ i, (narrow Main.data (D.d i) (min W (D.d i))).has
        (g (D.d i) (min W (D.d i))) ε) →
      (∀ l, 2 ≤ l → l ≤ segmentSize (radius m W) X →
        (narrow Main.data l l).has (g l l) ε) →
      let zs := liveRows (segmentSize (radius m W) X) tensors
      let δ := Real.exp (-(A+2*c)*L)
      (∀ z ∈ zs, ∀ ha : 2 ≤ z.1, ∀ b d : ℕ, 1 ≤ b → (b:ℝ) ≤ L^(2*c) → d ≤ b →
        RoutedBoth (fun x : Input z.2 z.1 b d => exactInput ha x) (fun x => exactOutput ha x)
          (reserve B p g z) δ) ∧
      (∀ G : ℝ, G ≤ m * B → G + invoice g (calls.map (fun i => (i,min W i))) +
        (zs.map (reserve B p g)).sum ≤ D.work p X + D.children X g) ∧
      zs.length * δ ≤ Real.exp (-A*L) := by
  obtain ⟨F,E,hF,h⟩ := physical_row hp (by positivity : 0 < A+2*c) hc
  refine ⟨F,E,hF,?_⟩
  intro m W B L X D calls tensors h₁ h₂ hw hm hb hf hl g ε hd hs zs δ
  have hL : 0 < L := by linarith
  have hB := (show 0 ≤ F*L^E by positivity).trans hf
  refine ⟨?_,fun G hG => live_bill D p X g h₁ h₂ hB hG,live_error D X A h₂ hm hb⟩
  intro z hz ha b d hbp hbl hdb
  have hh := supply_children D h₁ h₂
    (fun i w => (narrow Main.data i w).has (g i w) ε) hd hs
  obtain ⟨hz',hpos⟩ := List.mem_filter.mp hz
  exact h D h₁ h₂ hw hm hb hf hl g hh z hz' ha (of_decide_eq_true hpos) b d hbp hbl hdb

end FourierSchur.RecursionNode

end
end

-- Discrete Gaussian Family
section

/-! The same threshold predicate is used at the physical interface
and in the vector error bound. Only the two smallest supported
precisions use the empty preparation. No global phase is discarded. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.DiscreteGaussianFamily
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (ket zeros)
open DiscreteGaussianError (signedState empty_error)
open DiscreteGaussianGrowth (aux aux_fast total bound space_bound circuit_bound
  digits_fast rounds_fast)
open DiscreteGaussianWindow (actual actual_uniform actual_cost)
open DiscreteGaussianOracle (work work_fast price oracle)
open DiscreteGaussianMain (prepareSigned generated plus_fast)
open DiscreteGaussianMatch (predicate actual_error rounds rounds_pos)
open DiscreteGaussianArithmetic (digits)
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex)
open SmallReflectionTM (Sets)

abbrev regs (c : ℕ) := 2*c+aux c
def orbits (q : ℕ) := 2*(q+4)+(digits (q+4)+1)+(1+work (q+4))
abbrev Tests := ∀ q, Circuit (orbits q)

def Good (D : Tests) : Prop :=
  ∀ q, (D q).length ≤ price (q+4) ∧ Sets (predicate (q+4)) (D q)

theorem tests : ∃ D : Tests, Good D := by
  choose D h using fun q : ℕ => oracle (q+4) (by omega)
  exact ⟨D,h⟩

def tail (D : Tests) (q : ℕ) : Circuit (regs (q+4)) :=
  prepareSigned (actual (q+2)) (D q) (rounds (q+4))

def family (D : Tests) := splice regs (tail D)

theorem implementation {D : Tests} (h : Good D) (c : ℕ) :
    aux c + (family D c).length ≤ total c ∧
    (c < 4 → family D c = []) ∧
    (2 ≤ c → ‖run (family D c) (ket (zeros (regs c))) -
      clean (2*c) (aux c) (signedState (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) := by
  by_cases hc : c < 4
  · have e : family D c = [] := splice_small (tail D) c hc
    rw [e]
    simp only [List.length_nil,Nat.add_zero]
    refine ⟨space_bound c,fun _ => trivial,?_⟩
    intro h₂
    exact empty_error c (aux c) h₂ (by omega)
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hc)
    rw [Nat.add_comm 4 q]
    rw [family,splice,tail]
    refine ⟨circuit_bound (q+4) (actual (q+2)) (D q) (actual_cost (q+2)) (h q).1,?_,?_⟩
    · intro hf; omega
    · intro _
      exact actual_error (q+2) (work (q+4)) (D:=D q) (by omega) (h q).2

theorem regs_fast : Fast regs := plus_fast
  (EffectiveLibraryBinary.nat_mul.comp ((fast_const 2).pair (fast_id (α:=ℕ)))) aux_fast

theorem uniform {D : Tests} (hD : Uniform parameters orbits D) :
    Uniform parameters regs (family D) ∧
    Uniform parameters regs (fun c => dagger (family D c)) := by
  have hi := fast_id (α:=ℕ)
  have h₄ := plus_fast hi (fast_const 4)
  have h₂ := plus_fast hi (fast_const 2)
  have hu := EffectiveLibraryBinary.nat_mul.comp ((fast_const 2).pair h₄)
  have hv := plus_fast (digits_fast.comp h₄) (fast_const 1)
  have h := (generated hu hv (work_fast.comp h₄) (rounds_fast.comp h₄)
    (fun q => rounds_pos (q+4)) (uniform_reindex actual_uniform h₂) hD).1
  have r : Uniform parameters regs (family D) := splice_uniform regs_fast (D:=tail D) h
  exact ⟨r,TMAdjoint.uniform_dagger r⟩

/-- One family of physical circuits for all precisions, without
assuming a supplied threshold circuit. This statement makes no
uniformity assertion about the choice of threshold circuits. -/
theorem physical_family :
    ∃ (scratch : ℕ → ℕ) (P : Polynomial ℕ)
      (C : ∀ c : ℕ, Circuit (2*c+scratch c)), Fast scratch ∧
      (∀ c, c < 4 → C c = []) ∧
      ∀ c, 2 ≤ c → scratch c + (C c).length ≤ P.eval c ∧
        ‖run (C c) (ket (zeros (2*c+scratch c))) -
          clean (2*c) (scratch c) (signedState (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)) ∧
        ‖run (dagger (C c)) (clean (2*c) (scratch c) (signedState (2*c))) -
          ket (zeros (2*c+scratch c))‖ ≤ 5 * Grid.spacing (2^(2*c)) := by
  obtain ⟨D,hD⟩ := tests
  obtain ⟨P,hP⟩ := bound
  refine ⟨aux,P,family D,aux_fast,fun c => (implementation hD c).2.1,?_⟩
  intro c hc
  obtain ⟨h,_,he⟩ := implementation hD c
  refine ⟨h.trans (hP c),he hc,?_⟩
  rw [run_dagger,← (run (family D c)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he hc

end FourierSchur.DiscreteGaussianFamily

end
end

-- Small Uniform Gap
section

/-! # Efficiently inserting the tableau bank before the comparison workspace -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open SmallCycleControl (bits registers price Digit off mark tagged wires)
open Control GridFlagAux ShuffleLift
open NandCompiler (expand)
open Reach (gapLayout pad_back)
variable {k t a : ℕ}

def gapMap (p : ℕ × ℕ) (i : ℕ) := if i < p.1 then i else i+p.2

theorem gapMap_fast : Fast (fun x : (ℕ × ℕ) × ℕ => gapMap x.1 x.2) := by
  have h := fast_id (α:=(ℕ × ℕ) × ℕ)
  exact A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (h.snd.pair h.fst.fst))
    h.snd (nat_add.comp (h.snd.pair h.fst.snd))

theorem uniform_gap {w u v : ℕ → ℕ} {C : ∀ q, Circuit (w q)}
    (hC : Uniform parameters w C) (hw : Fast w) (hu : Fast u) (hv : Fast v)
    (h : ∀ q, u q ≤ w q) :
    Uniform parameters (fun q => w q+v q)
      (fun q => place (gapLayout (h q) (v q)) (C q)) := by
  have hk := binary_k C
  have ht := (fast_unsigned.comp (nat_add.comp (hw.pair hv))).apply (u:=Prod.fst) hk
  have hp := (hu.pair hv).apply (u:=Prod.fst) hk
  exact uniform_place (a:=v) (u:=fun q => w q+v q) hC
    (fun q => gapLayout (h q) (v q)) (fun q => (u q,v q)) gapMap gapMap_fast
    (fun _ _ => rfl) ht hp

theorem gap_run {C : Circuit N} (h : n ≤ N) (x y : Bits n)
    (he : run C (ReachPad h (ket x)) = ReachPad h (ket y)) (v : Space t) :
    run (place (gapLayout h t) C)
      (ReachPad (Nat.add_le_add_right h t) (tagged x v)) =
      ReachPad (Nat.add_le_add_right h t) (tagged y v) := by
  have step (z : Bits t) :
      run (place (gapLayout h t) C)
        (ReachPad (Nat.add_le_add_right h t) (tagged x (ket z))) =
        ReachPad (Nat.add_le_add_right h t) (tagged y (ket z)) := by
    have swap (b : Bits n) : tagged b (ket z) = slot (flat n t) z (ket b) := by
      rw [tagged,slot_ket,slot_ket,pack_turn]
    rw [swap,swap,pad_back h,pad_back h,slot_run,he]
  rw [← expand v]
  simp only [tagged,map_sum,map_smul] at step ⊢
  simp only [step]

def placeCompare (k d : ℕ) :=
  place (gapLayout (flag_room k) (SmallLayer.after k)) (compareDigit k d)

theorem placeCompare_length (k d : ℕ) :
    (placeCompare k d).length = (compareDigit k d).length := place_length _ _

theorem placeCompare_run (hk : 0 < k) (i d : Digit k) (v : Space (SmallLayer.after k)) :
    run (placeCompare k i.val)
      (ReachPad (Nat.add_le_add_right (flag_room k) _) (tagged (off d) v)) =
      ReachPad (Nat.add_le_add_right (flag_room k) _) (tagged (mark i d) v) :=
  gap_run (flag_room k) _ _ (compareDigit_run hk i d) v

theorem uniform_placeCompare {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Uniform parameters (fun q => flagWidth (u q)+SmallLayer.after (u q))
      (fun q => placeCompare (u q) (v q)) :=
  uniform_gap (uniform_compareDigit hu hv) (flagWidth_fast.comp hu)
    (registers_fast.comp hu) (after_fast.comp hu) (fun q => flag_room (u q))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Off
section

/-! # Digit-range and zero-flag validity on the entire computational basis

The extra flag is the high bit of one unsigned word, so a single comparison
with k+1 recognizes both requirements even when k+1 is a power of two.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open SmallCycleControl (bits registers Digit off)
open SmallReflectionTM (Sets wire reflect uniform_reflect reflect_length reflect_run reflect_inverse_run)
open SmallBatch (word_iff all_bits digitRoom digitPrice)
open SmallLayer (isWord)
open RoutingCircuit (toBits toBits_val)
variable {k : ℕ}

theorem digit_lt_pow (k : ℕ) : k+1 < 2^registers k := by
  have h : k+1 ≤ 2^bits k := Nat.le_pow_clog (by decide) (k+1)
  rw [registers,pow_succ]
  omega

theorem off_bits (d : Digit k) :
    off d = BitCircuit.code (BitVec.ofNat (registers k) d.val) := by
  have hd : d.val < 2^bits k := d.isLt.trans_le (Nat.le_pow_clog (by decide) (k+1))
  have hx : (BitVec.ofNat (registers k) d.val).toNat = d.val :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (d.isLt.trans (digit_lt_pow k)))
  rw [off_eq,flagged]
  apply bits_ext
  · intro i
    rw [join_left]
    change (toBits d).toNat.testBit i.val =
      (BitVec.ofNat (registers k) d.val).toNat.testBit i.val
    rw [toBits_val,hx]
  · intro i
    rw [join_right]
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change false = (BitVec.ofNat (registers k) d.val).toNat.testBit (bits k+0)
    rw [hx]
    exact (Nat.testBit_lt_two_pow hd).symm

theorem off_accept (k : ℕ) (x : BitVec (registers k)) :
    isWord (@off k) (BitCircuit.code x) = decide (x.toNat < k+1) := by
  apply Bool.eq_iff_iff.mpr
  rw [word_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨d,hd⟩
    rw [off_bits] at hd
    have he : BitVec.ofNat (registers k) d.val = x := BitCircuit.Encoding.inj hd
    rw [← he,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (d.isLt.trans (digit_lt_pow k))]
    exact d.isLt
  · intro h
    refine ⟨⟨x.toNat,h⟩,?_⟩
    rw [off_bits]
    apply congrArg (BitCircuit.code (A:=BitVec (registers k)))
    exact BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt x.isLt))

def offTest (k : ℕ) := cmp (bits k) (k+1)

theorem off_sets (k : ℕ) : Sets (isWord (@off k)) (offTest k) := by
  intro v
  obtain ⟨x,rfl⟩ := all_bits (registers k) v
  let d := BitVec.ofNat (registers k) (k+1)
  have hd : d.toNat = k+1 := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (digit_lt_pow k))
  have hu := cmp_action (n:=bits k) x d
  rw [BitVec.ult_eq_decide,hd] at hu
  refine ⟨_,hu,?_⟩
  rw [off_accept]
  exact Function.update_self _ _ _

theorem off_bounds (k : ℕ) :
    (offTest k).length ≤ digitPrice k ∧ registers k ≤ digitRoom k := by
  have h := cmp_length (bits k) (k+1)
  unfold offTest digitPrice digitRoom SmallBatch.price SmallBatch.room registers
  omega

theorem uniform_offTest : Uniform parameters (fun k => registers k+(1+registers k)) offTest :=
  uniform_cmp bits_small.binary succ_fast

def offPhase (b : Bool) (k : ℕ) := reflect b (offTest k)

theorem uniform_offPhase (b : Bool) :
    Uniform parameters (fun k => registers k+(1+registers k)) (offPhase b) :=
  uniform_reflect b registers_fast registers_fast uniform_offTest

theorem uniform_offPhase_inverse (b : Bool) :
    Uniform parameters (fun k => registers k+(1+registers k)) (fun k => dagger (offPhase b k)) :=
  TMAdjoint.uniform_dagger (uniform_offPhase b)

theorem offPhase_action (b : Bool) (k : ℕ) (v : Space (registers k)) :
    let z := clean (registers k) (1+registers k)
    let y := z (SmallReflection.phase (isWord (@off k)) b v)
    run (offPhase b k) (z v) = y ∧ run (dagger (offPhase b k)) (z v) = y :=
  ⟨reflect_run b (off_sets k) v,reflect_inverse_run b (off_sets k) v⟩

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Price
section

/-! The linear extension charges each of its four changes once and
uses three narrow Fourier calls for each of the two rectangles.
One bound covers ordinary gates in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open AppendRoute (fee)
open RowRecursionChild (cap)
open RowRecursionCosts (length_le split_le boundary_le fee_poly)
open RowRecursion (linearPrice suffixPrice splitPrice insert_le)
open RowRecursionPrice (delta width)
open RowHalvingScale (Input rect data terminal_scale areas base)
open InitCapacity (factor)
open InitSchedule (size)
variable {M d h v r J b Q : ℕ} {A B : ℝ}

theorem linear_le (hm : 1 ≤ M) (hn : d*v ≤ M) (hs : d+h ≤ 2*M)
    (G₁ G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :
    linearPrice M d h v G₁ G₂ G₃ G₄ E g C L c ≤
      G₁ + (G₂+G₃+G₄+E+3*g+C*(d*v:ℕ)*L^c) + 17*(fee M:ℝ) := by
  have hf : (1:ℝ) ≤ fee M := by
    exact_mod_cast (show 0 < fee M by unfold fee; positivity)
  have hl : (RowRecursionLength.cost M:ℝ) ≤ fee M := by exact_mod_cast length_le M
  have hp : (splitPrice M:ℝ) ≤ 3*(fee M:ℝ) := by exact_mod_cast split_le M
  have hi : (RowRecursionInsert.price M d h v:ℝ) ≤ 8*(fee M:ℝ) :=
    by exact_mod_cast insert_le hm hn h
  have ha : (RowRecursionBoundary.price M (d*v) d:ℝ) ≤ fee M :=
    by exact_mod_cast boundary_le hm hn (by omega : d ≤ 2*M)
  have hb : (RowRecursionBoundary.price M (cap M (d+h) v) (d+h):ℝ) ≤ fee M :=
    by exact_mod_cast boundary_le hm (show cap M (d+h) v ≤ M from min_le_left _ _) hs
  unfold linearPrice suffixPrice
  rw [Nat.cast_mul 2 (fee M),Nat.cast_ofNat]
  linarith only [hf,hl,hp,hi,ha,hb]

def extra (M L : ℕ) (A B K C : ℝ) (e c : ℕ) :=
  3*10^53*M*(factor A B * L)^20 + |K| * M*(L:ℝ)^e +
    |C| * M*(L:ℝ)^c + 255000000*(2*|B|+3)^3*M*(L:ℝ)^3

theorem ordinary {L : ℕ} (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L) (he : size (base L r) J + M ≤ 2^b)
    (Q : ℕ) (g g' K C : ℝ) (e c : ℕ) :
    cost L M r v J b Q A B g g' K C e c ≤
      (2*(J:ℝ)+4)*Q + 3*(g+g') + extra M L A B K C e c := by
  obtain ⟨_,_,hr,hm,_,_,hd,_⟩ := data h
  have hs := h.site
  have ht := RowHalving.base_le (base L r) J
  have hp : M+1 ≤ 2^b := by unfold base at ht; unfold base at he; omega
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) h.scale
  obtain ⟨_,_,_,_,hn,hx,_⟩ := areas h
  have hrow := linear_le (by omega : 1 ≤ M)
    (show 2*delta L r*width M r v ≤ M from hn)
    (by omega : 2*delta L r+delta L r ≤ 2*M)
    Q Q Q Q (3*g+K*rect L M r v*(L:ℝ)^e) g' C L c
  have hk : K*rect L M r v*(L:ℝ)^e ≤ |K| *M*(L:ℝ)^e :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hx) (by positivity) (abs_nonneg _))
      (by positivity)
  have hc : C*(2*delta L r*width M r v:ℕ)*(L:ℝ)^c ≤ |C| *M*(L:ℝ)^c :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hn) (by positivity) (abs_nonneg _))
      (by positivity)
  unfold cost endCost extra
  apply (RowHalving.extra (by omega : 1 ≤ M) hs hp hj hw _ _ _).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith only [hrow,hk,hc,fee_poly hl (terminal_scale h ha).1]

end FourierSchur.RowHalvingPaid

end
end

-- Row Recursion Ledger Assembly
section

/-! The stopped implementation of Algorithm 5.2 with the actual controlled
bill and a single child at the prescribed local precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model AppendInsert QueryPhysical
open RowHalvingScale (Shift Extend)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (totalPrice prefix_step eight_errors packed_norm)
open GateBounds (narrow)

theorem assembly (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    Encoder lib M (2*Δ+h) v (by omega) E δ lE →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extend (Under lib) M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L))
      (l₁ ++ l₂.reverse ++ lE ++ l₃ ++ l₄.reverse) := by
  obtain ⟨C,c,decode⟩ := projected_wide (A+1) B (by linarith)
  refine ⟨C,c,?_⟩
  intro lib l₁ l₂ l₃ l₄ lE M r Δ h w L g G₁ G₂ G₃ G₄ E hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ child hf
  have hl : 1 ≤ L := by linarith
  have hd : 2 ≤ 2*Δ := by omega
  have hr : r+2*Δ ≤ 2*M := by omega
  have ht : 1 < t := parameter_gt hl hΔ
  have ht' := zero_lt_one.trans ht
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have he : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hn).trans hb
  let wt := fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖
  have a := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionLength.extension_entry (by omega) hr h w))
  have b := shift (by omega) hd hr h hδ c₁
  have f := (a.trans b).trans (Step.local_gates lib (prefix_step hl hb hA hΔ hu hs w))
  rw [zero_add] at f
  have dm := decode (by omega) hv hvw hl he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step lib wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) l₂.reverse := by
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionInsert.insert hd hs hn ht w))
  have enc := child_step hl hb hA hΔ hu hs w (add_nonneg hδ hδ) child c₃
  have last := tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  have q := f.plain.trans (guard_suffix (by omega) tail).step
  simp only [List.nil_append,List.append_nil,List.append_assoc] at q ⊢
  apply extension_of_step hd hs
  obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
  exact ⟨N,hx,hy,u,k,hc,hb',fun ψ =>
    (e ψ).trans (mul_le_mul_of_nonneg_right (eight_errors (A:=A) hL) (norm_nonneg _))⟩

end FourierSchur.RowRecursionLedger

end
end

-- Interaction Layer Panel Price
section

/-! Cost of the common bank, with no input-dependent routing or
per-length wiring hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.InteractionLayerPanel
open QueryPulseThreshold (threshold base digits)
open InteractionLayerShare (fetchFee gateCost)
open InteractionLayerRoute (Instruction)
open InteractionLayerNext.BandTree (Bus)
open BitCircuit (width)
variable {M n L t r p D d w u : ℕ} {A : ℝ} {X : Type}

theorem common (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (hd₀ : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D) :
    Bus p D w u M d (M * L^(4*t+44)) X hd₀ := by
  have hl := (base hL).1
  refine InteractionLayerLink.bus_power hL ht hM hm hd hp le_rfl ?_ hd₀ hD hw
  intro n hn i _ rs hr hc
  have h₁ := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).1
  have h₂ : L^2 ≤ L^t := Nat.pow_le_pow_right (by omega) ht
  have hcost : price M n ≤ M*L^(4*t+27) :=
    flag_power hL ht hM hm (by omega : n+1 ≤ 4*L^t)
  exact RoutingCircuit.From.weaken (panels hM hr hc) hcost

theorem control_price (hL : threshold A 1 r ≤ L) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L)
    (t : ℕ) :
    gateCost M (M*L^(4*t+44)) ≤ M*L^(4*t+51) := by
  have hl := (base hL).1
  have hv := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).2
  have hh : SmallCycleControl.bits M ≤ L^2 :=
    (Nat.clog_mono_right 2 (show M+1 ≤ 2*(2*M) by omega)).trans hv
  have ht : L^2 ≤ M*L^(4*t+44) :=
    (Nat.pow_le_pow_right (by omega : 0 < L) (by omega : 2 ≤ 4*t+44)).trans
      (Nat.le_mul_of_pos_left _ hM)
  have h₀ : 1 ≤ L^2 := Nat.one_le_pow _ _ (by omega)
  have hg : M*L^(4*t+44)*16384 ≤ M*L^(4*t+51) := by
    rw [show 4*t+51 = 4*t+44+7 by omega,pow_add L (4*t+44) 7,← mul_assoc M (L^(4*t+44))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 7)
  unfold gateCost SmallCapacity.fee SmallCycleControl.registers
  omega

end FourierSchur.InteractionLayerPanel

end
end

-- Digital Pulse Coordinates
section

/-! # Algorithm 7.2 on cells meeting the good region of Appendix H.1

The matrix used by the physical call depends only on a cell label, the
pulse parameters and the length. The point in the cell is used to
bound the error. The circuit never receives a norm-test bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DigitalPulse
open Model Matrix PulseCoordinate HaarPulse ShearGatesWords ShearGatesNumbers
open scoped Matrix.Norms.L2Operator Classical
variable {b g r N C : ℕ} {L A c : ℝ}

def repeats (L : ℝ) (C : ℕ) : ℕ := ⌈2 * L^C⌉₊
def axes (A c L : ℝ) : ℕ := 2 ^ (2 * precision A c L)
def cellError (r N : ℕ) : ℝ := 2 * Real.sqrt (2 * (r:ℝ)) * Grid.spacing N

theorem repeats_pos (hL : 1 ≤ L) (C : ℕ) : 0 < repeats L C := by
  have hl : 0 < L := by linarith
  exact Nat.ceil_pos.mpr (by positivity)

theorem repeats_le (hL : 1 ≤ L) (hc : (C:ℝ)+2 ≤ c) :
    (repeats L C:ℝ) ≤ Real.exp (c*L) := by
  have hl : 0 < L := by linarith
  have h1 : L^C ≤ Real.exp ((C:ℝ)*L) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hl.le (by linarith [Real.add_one_le_exp L]) _
  have h2 : 3 ≤ Real.exp (2*L) := by linarith [Real.add_one_le_exp (2*L)]
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * L^C)).le.trans ?_
  calc
    _ ≤ 3*Real.exp ((C:ℝ)*L) := by
      linarith [show 1 ≤ L^C from one_le_pow₀ hL]
    _ ≤ Real.exp (2*L) * Real.exp ((C:ℝ)*L) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; nlinarith

theorem axes_neZero (A c L : ℝ) : NeZero (axes A c L) :=
  ⟨by unfold axes; positivity⟩

theorem axes_spacing (A c L : ℝ) :
    Grid.spacing (axes A c L) =
      Real.sqrt (2 * Real.pi) * ((2:ℝ)^precision A c L)⁻¹ := by
  rw [Grid.spacing,axes]
  push_cast
  rw [Real.sqrt_div (by positivity),mul_comm 2 (precision A c L),pow_mul,
    Real.sqrt_sq (by positivity),div_eq_mul_inv]

theorem cellError_nonneg (r N : ℕ) : 0 ≤ cellError r N := by
  unfold cellError Grid.spacing
  positivity

theorem cellError_precision (hL : 1 ≤ L) (hc : 2 ≤ c)
    (hL' : (A+4*c+2)/Real.log 2 + 4 ≤ L) (hA : 0 < A)
    (hr : 2*r ≤ b) (hb : 2 ≤ b) (he : (b:ℝ) ≤ Real.exp (c*L)) :
    cellError r (axes A c L) ≤ Real.exp (-(A+2*c+2)*L) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 4 ≤ L := by linarith [div_pos (by linarith : 0 < A+4*c+2) hlog]
  have hp : ((2:ℝ)^precision A c L)⁻¹ ≤ Real.exp (-(A+4*c+2)*L) := by
    have hd : (A+4*c+2) * L ≤ precision A c L * Real.log 2 :=
      (div_le_iff₀ hlog).mp (Nat.le_ceil _)
    have eq : ((2:ℝ)^precision A c L)⁻¹ =
        Real.exp (-(precision A c L * Real.log 2)) := by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    rw [eq,Real.exp_le_exp]
    linarith
  have hu : Real.sqrt (2*(r:ℝ)) ≤ b := by
    have hr' : 2 * (r:ℝ) ≤ b := by exact_mod_cast hr
    have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have hπ : 2 * Real.sqrt (2 * Real.pi) ≤ Real.exp (c*L) := by
    have h : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
    nlinarith [Real.add_one_le_exp (c*L)]
  rw [cellError,axes_spacing,show 2 * Real.sqrt (2*(r:ℝ)) *
    (Real.sqrt (2*Real.pi) * ((2:ℝ)^precision A c L)⁻¹) =
    2 * Real.sqrt (2*Real.pi) * Real.sqrt (2*(r:ℝ)) * ((2:ℝ)^precision A c L)⁻¹ by ring]
  refine (mul_le_mul (mul_le_mul hπ (hu.trans he) (by positivity) (by positivity))
    hp (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

attribute [local instance] axes_neZero

/-- A value of the retained cell and length controls together with a
    comparison point and an arbitrary normalized word in this sector. -/
structure Cell (g r b C : ℕ) (A c L : ℝ) where
  p : Pulse g r
  a : Fin g
  t : ℝ
  z : Axis g r → ZMod (axes A c L)
  u : Point g r
  k : Fin (b^2+1)
  x : V k.val (2*r)
  hp : ‖p.phase‖ ≤ 1
  ht : |t| ≤ 1
  hu : u ∈ box z
  good : ‖block p a u‖ ≤ L^C
  hx : ‖x‖ = 1

namespace Cell

variable (D : Cell g r b C A c L)

def group (hr : 2*r ≤ b) :
    Group (2*r) b (repeats L C) (cellError r (axes A c L)) where
  e := Fin.castLEEmb hr
  k := D.k
  dual := D.p.which && D.p.dual
  t := D.t
  Z := block D.p D.a D.u
  Y := block D.p D.a (midpoint D.z)
  x := D.x
  ht := D.ht
  hz := (mul_le_mul_of_nonneg_left D.good (by norm_num : (0:ℝ) ≤ 2)).trans (Nat.le_ceil _)
  hs := block_self D.p D.a D.u
  hy := block_self D.p D.a (midpoint D.z)
  hc := box_error D.p D.hp D.a D.z D.hu
  hx := D.hx

theorem control (hr : 2*r ≤ b) :
    (D.group hr).control (precision A c L) =
      pad (Fin.castLEEmb hr) (D.p.which && D.p.dual) D.t
        (repeats L C) (precision A c L) D.k.val (block D.p D.a (midpoint D.z)) := rfl

theorem promise (hA : 0 < A) (hc : (C:ℝ)+2 ≤ c) (hL : 1 ≤ L)
    (hL' : (A+4*c+2)/Real.log 2 + 4 ≤ L) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (he : (b:ℝ) ≤ Real.exp (c*L)) :
    let H := (D.group hr).control (precision A c L)
    IsSelfAdjoint (decode (precision A c L) H) ∧ ‖decode (precision A c L) H‖ ≤ 1 := by
  have he' := cellError_precision hL (by linarith : 2 ≤ c) hL' hA hr hb he
  exact (D.group hr).promise (repeats_pos hL C) (precision_bound hA hL hb
    (repeats_pos hL C) he (repeats_le hL hc) (cellError_nonneg _ _) he' le_rfl).1

def src (hr : 2*r ≤ b) (hb : 2 ≤ b) := (D.group hr).src hb (precision A c L)
def dst (hr : 2*r ≤ b) (hb : 2 ≤ b) := (D.group hr).dst hb (precision A c L)

end Cell

variable {X I : Type} [Fintype I] {m n t : ℕ} {B δ : ℝ}

/-- The finite reference register may retain a purification of the cell,
    length, pulse controls and any additional quantum data. -/
structure Branches (I X : Type) [Fintype I] where
  data : I → X
  weight : I → ℂ
  mass : ∑ i, ‖weight i‖^2 = 1

def branches (p : I → Bits t) (v : X → Space n) (x : Branches I X) :=
  TensorCall.controlled p (v ∘ x.data) x.weight

theorem add_reference (p : I → Bits t) (hp : Function.Injective p)
    (v : X → Space n) (w : X → Space m) (hδ : 0 ≤ δ) (h : RoutedBoth v w B δ) :
    RoutedBoth (branches p v) (branches p w) B δ := by
  obtain ⟨N,hx,hy,d,hd,he⟩ := TensorCall.controlled_circuit p hp v w hδ h
  exact Routed.both ⟨N,hx,hy,d,hd,fun x => he x.data x.weight x.mass⟩

/-- The same circuit implements all allowed matrix controls, times and
    lengths, including their coherent superpositions with a reference.
    The cost shows the four recursive calls of Lemma 3.3 explicitly. -/
theorem cell_cost {τ : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : (C:ℝ)+2 ≤ c) :
    ∃ B : ℝ, ∃ D : ℕ, 0 < B ∧
      ∀ (g r b : ℕ) [NeZero r] (L ν : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      1 ≤ L → (A+4*c+2)/Real.log 2 + 4 ≤ L → (b:ℝ) ≤ Real.exp (c*L) →
      (GateBounds.full Main.data (b^2)).has ν (Real.exp (-(A+c+2+12)*L)) →
      ∀ (I : Type) [Fintype I] (t : ℕ) (p : I → Bits t), Function.Injective p →
      RoutedBoth (branches p (fun x : Cell g r b C A c L => x.src hr hb))
        (branches p (fun x => x.dst hr hb))
        (repeats L C * (4*ν + B*(b:ℝ)^τ*L^D)) (Real.exp (-A*L)) := by
  have hc' : 2 ≤ c := by linarith
  obtain ⟨B,D,hB,h⟩ := fourier_cost hτ (by linarith : 0 < A+c+2) (by linarith : 0 < c)
  refine ⟨B,D,hB,?_⟩
  intro g r b hr' L ν hr hb hL hL' he hf I hi t p hp
  have hq := repeats_pos hL C
  obtain ⟨hm,herr⟩ := precision_bound hA hL hb hq he (repeats_le hL hc)
    (cellError_nonneg _ _) (cellError_precision hL hc' hL' hA hr hb he) le_rfl
  obtain ⟨N,hx,hy,d,hd,hstep⟩ := h (2*r) b _ _ L ν _ hb hq hL he
    (precision_power hA hc' hL hL') hm hf
  apply add_reference p hp _ _ (Real.exp_pos _).le
  exact ⟨N,hx,hy,d,hd,fun x => ⟨(hstep (x.group hr)).1.trans herr,
    (hstep (x.group hr)).2.trans herr⟩⟩

/-- Direct, nonrecursive construction of the repeated group call at
    exponential accuracy, with all numerical precision choices fixed. -/
theorem cell_explicit {τ : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : (C:ℝ)+2 ≤ c) :
    ∃ F B : ℝ, ∃ s D : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b : ℕ) [NeZero r] (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      1 ≤ L → (A+4*c+2)/Real.log 2 + 4 ≤ L → (b:ℝ) ≤ Real.exp (c*L) →
      ∀ (I : Type) [Fintype I] (t : ℕ) (p : I → Bits t), Function.Injective p →
      RoutedBoth (branches p (fun x : Cell g r b C A c L => x.src hr hb))
        (branches p (fun x => x.dst hr hb))
        (repeats L C * (4*(F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) /
          Real.exp (-(A+c+2+12)*L))^s) + B*(b:ℝ)^τ*L^D)) (Real.exp (-A*L)) := by
  have hc' : 2 ≤ c := by linarith
  obtain ⟨F,B,s,D,hF,hB,h⟩ := direct_accurate hτ hA hc'
  refine ⟨F,B,s,D,hF,hB,?_⟩
  intro g r b hr' L hr hb hL hL' he I hi t p hp
  obtain ⟨N,hx,hy,d,hd,hstep⟩ := h (2*r) b (repeats L C) L _ hb
    (repeats_pos hL C) hL hL' he (repeats_le hL hc) (cellError_nonneg _ _)
    (cellError_precision hL hc' hL' hA hr hb he)
  apply add_reference p hp _ _ (Real.exp_pos _).le
  exact ⟨N,hx,hy,d,hd,fun x => hstep (x.group hr)⟩

end FourierSchur.DigitalPulse

end
end

-- Digital Pulse Generator
section

/-! # The group target is exactly the exponential of the collective J

Use the same single-site matrix units as on the joint data word, and
the same orientation convention as the actual pulse Hamiltonian.
-/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace FourierSchur.DigitalPulse
open Finset Matrix NormedSpace ShearGatesNumbers Tableaux
open HighestWeight (powerMatrix powerMatrix_one)
open scoped Matrix.Norms.L2Operator Classical
variable {u b k q d : ℕ} {η t : ℝ} {Z Y : Mat u}

abbrev WordMatrix (k b : ℕ) := Matrix (Word k b) (Word k b) ℂ

theorem site_one (a : Fin k) : siteHom a (1:Mat b) = 1 := by
  change multi (atSite a (1:Mat b)) = _
  have e : atSite a (1:Mat b) = fun _ => 1 := by funext i; simp [atSite]
  rw [e]
  exact powerMatrix_one k b

theorem site_exp (a : Fin k) (X : Mat b) :
    exp (siteHom a X) = siteHom a (exp X) := by
  let H : Mat b →ₗ[ℂ] WordMatrix k b :=
    { toFun := siteHom a
      map_add' := map_add _
      map_smul' := fun c x => map_smul (siteHom a) c x }
  have hp (n : ℕ) : H (X^n) = (siteHom a X)^n := by
    change siteHom a (X^n) = _
    induction n with
    | zero => rw [pow_zero,pow_zero,site_one]
    | succ n ih => rw [pow_succ,map_mul,ih,pow_succ]
  have hx := (exp_series_hasSum_exp' (𝕂:=ℂ) X).map H H.continuous_of_finiteDimensional
  simp only [Function.comp_def,map_smul,hp] at hx
  exact (exp_series_hasSum_exp' (𝕂:=ℂ) (siteHom a X)).unique hx

theorem sites_commute {a z : Fin k} (h : a ≠ z) (X Y : Mat b) :
    Commute (siteHom a X) (siteHom z Y) := by
  change multi (atSite a X) * multi (atSite z Y) = multi (atSite z Y) * multi (atSite a X)
  rw [← multi_mul,← multi_mul]
  apply congrArg multi
  funext i
  by_cases hi : i = a
  · simp [atSite,hi,h]
  · simp [atSite,hi]

theorem exp_sites (k : ℕ) (X : Mat b) :
    exp (∑ a : Fin k, siteHom a X) = powerMatrix k (exp X) := by
  let +nondep : NormedAlgebra ℚ (WordMatrix k b) := .restrictScalars ℚ ℂ _
  let D := fun (s : Finset (Fin k)) (j : Fin k) => if j ∈ s then exp X else 1
  have h (s : Finset (Fin k)) : exp (∑ a ∈ s, siteHom a X) = multi (D s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,exp_zero,show D ∅ = fun _ => 1 by funext i; simp [D]]
      exact (powerMatrix_one k b).symm
    | @insert i s hi ih =>
      have hc : Commute (siteHom i X) (∑ a ∈ s, siteHom a X) :=
        Commute.sum_right _ _ _ fun a ha => sites_commute (show i ≠ a from fun e => hi (e.symm ▸ ha)) X X
      rw [sum_insert hi,NormedSpace.exp_add_of_commute hc,site_exp,ih]
      change multi (atSite i (exp X)) * multi (D s) = _
      rw [← multi_mul]
      apply congrArg multi
      funext j
      by_cases hj : j = i <;> simp [atSite,D,hj,hi]
  rw [h,show D univ = fun _ => exp X by funext i; simp [D]]
  rfl

/-- The fixed-length matrix of the collective word unit from (2.8). -/
def unitMatrix (k : ℕ) (i j : Fin b) : WordMatrix k b :=
  Matrix.of (HaarPair.entry i j)

theorem unit_sites (k : ℕ) (i j : Fin b) :
    unitMatrix k i j = ∑ a : Fin k, siteHom a (Matrix.single i j 1) := by
  apply Matrix.ext
  intro x y
  rw [unitMatrix,Matrix.of_apply,HaarPair.entry,WordCasimir.E,Collective.units,
    LinearMap.sum_apply,map_sum,Finset.sum_apply,Matrix.sum_apply]
  apply sum_congr rfl
  intro a _
  change _ = multi (atSite a (Matrix.single i j 1)) x y
  rw [atSite_entry,mul_comm]
  exact (WordCasimir.site_entry i j y x a).symm

theorem linear_sites (k : ℕ) (X : Mat b) :
    (∑ i, ∑ j, X i j • unitMatrix k i j) = ∑ a : Fin k, siteHom a X := by
  simp only [unit_sites,Finset.smul_sum]
  simp_rw [Finset.sum_comm (s:=univ) (t:=(univ : Finset (Fin k)))]
  apply sum_congr rfl
  intro a _
  simp only [← map_smul,← map_sum]
  apply congrArg (siteHom a)
  simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using
    (Matrix.matrix_eq_sum_single X).symm

/-- At a scalar quadrature point the oscillator entries act by scalars. -/
def J (k : ℕ) (dual : Bool) (Z : Mat b) : WordMatrix k b :=
  Collective.J (Haar.oriented dual (unitMatrix k))
    (fun i j => Z i j • (1 : WordMatrix k b))

theorem J_sites (k : ℕ) (dual : Bool) (Z : Mat b) :
    J k dual Z = -(∑ a : Fin k, siteHom a (signedMatrix dual Z)) := by
  rw [← linear_sites,J,Collective.J]
  cases dual
  · simp [Haar.oriented,signedMatrix]
  · simp only [Haar.oriented,if_true,Collective.dual,signedMatrix,transpose_apply,
      Matrix.mul_smul,Matrix.mul_one,smul_neg,sum_neg_distrib]
    rw [Finset.sum_comm]

theorem word_target (k : ℕ) (dual : Bool) (t : ℝ) (Z : Mat b) :
    powerMatrix k (ideal dual t Z) = exp ((-Complex.I*(t:ℂ)) • J k dual Z) := by
  rw [J_sites,smul_neg,neg_mul,neg_smul,neg_neg,ideal,← exp_sites]
  simp only [← Complex.coe_smul,Finset.smul_sum,map_smul,smul_smul]

theorem generator_error [NeZero b] [NeZero u] (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hs : IsSelfAdjoint Z) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖wordCall k d (pad e dual t q d k Y)^q * wordInclusion k e -
      wordInclusion k e * exp ((-Complex.I*(t:ℂ)) • J k dual Z)‖ ≤
      k * (q * radius b q d η) := by
  rw [← word_target]
  exact embedded_error e dual k hq ht hz hs hy hc hm

/-- The physical output in the repeated-call bound is the initialized
    packet with the complete collective exponential on the word. -/
theorem Group.dst_exponential (G : Group u b q η) (hb : 2 ≤ b) (d : ℕ) :
    G.dst hb d = packet hb G.k (G.control d)
      (wordInclusion G.k.val G.e *ᵥ
        (exp ((-Complex.I*(G.t:ℂ)) • J G.k.val G.dual G.Z) *ᵥ G.x.ofLp)) := by
  rw [← word_target]
  rfl

end FourierSchur.DigitalPulse

end
end

-- Small Capacity Node
section

/-! Algorithm 5.1, lines 1–4. Instantiate the small-capacity branch of
the physical recursion with no recursive and no tensor-power calls. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
noncomputable section
namespace FourierSchur.SmallCapacity
open GateBounds Recursion
variable {p B ε : ℝ} {n m w : ℕ}

def leaf (m w : ℕ) (hm : 0 < m) (hb : 0 ≤ B) : Node m w B where
  k := 0
  d := Fin.elim0
  j := 0
  a := Fin.elim0
  nontrivial := fun i => Fin.elim0 i
  half := by simp;positivity
  mass := by simp;positivity
  bound := fun i => Fin.elim0 i

theorem empty_sum (f : Fin 0 → ℝ) : (∑ i, f i) = 0 :=
  Finset.sum_eq_zero (fun i _ => Fin.elim0 i)

theorem no_calls (hm : 0 < m) (hb : 0 ≤ B) (X : ℝ) (f : ℕ → ℕ → ℝ) :
    (leaf m w hm hb).children X f = 0 := by
  unfold Node.children
  conv_lhs =>
    lhs
    exact empty_sum _
  rw [zero_add]
  exact mul_eq_zero_of_right _ (empty_sum _)

theorem work (hm : 0 < m) (hb : 0 ≤ B) (p X : ℝ) :
    (leaf m w hm hb).work p X = m*B := by
  unfold Node.work
  conv_lhs =>
    rhs
    lhs
    exact empty_sum _
  rw [zero_mul,add_zero]

theorem small_node (hp : 0 < p) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ (n : ℕ) (ε : ℝ),
    2 ≤ n → 0 < ε → ε ≤ 1/10 → let L := Real.log (2*n/ε)
    ∀ m w : ℕ, 2 ≤ m → m ≤ n → (m:ℝ) ≤ (L^5)^4 →
    ∃ D : Node m w (L^c), D.k = 0 ∧ D.j = 0 ∧
      ∀ (X : ℝ) (g e : ℕ → ℕ → ℝ), (narrow Main.data m w).both
        (D.work p X+D.children X g) (localError n ε p+D.children X e) := by
  obtain ⟨c₀,hc,ok⟩ := base 20 (show 0 < (2+p)/2+2 by linarith)
  refine ⟨c₀,hc,?_⟩
  intro c he n ε hn hε hu L m w hm hmn hsmall
  have hL : 2 ≤ L := (HeightBudget.scale hn hε hu).1
  have h₀ : 0 < m := by omega
  have hb : 0 ≤ L^c := Real.rpow_nonneg (by linarith) _
  have h₁ : Real.log m ≤ L := by
    have hv : (m:ℝ) ≤ n := by exact_mod_cast hmn
    exact Real.log_le_log (by positivity) ((le_div_iff₀ hε).mpr (by nlinarith))
  have h₂ : (m:ℝ) ≤ L^20 := by rw [← pow_mul] at hsmall;exact hsmall
  refine ⟨leaf m w h₀ hb,rfl,rfl,?_⟩
  intro X g e
  rw [work,no_calls,no_calls,add_zero,add_zero]
  exact GateBounds.reverse (ok c he m w L hm hL h₁ h₂)

end FourierSchur.SmallCapacity

end
end
