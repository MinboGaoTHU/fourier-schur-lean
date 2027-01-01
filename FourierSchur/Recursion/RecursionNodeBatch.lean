import FourierSchur.Interactions.LinkPlan
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.Interactions.PriceChecked
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.HarmonicAnalysis.HaarFinalTraceGroup
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.RowOperations.LastRow
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.Gaussian.Sign
import FourierSchur.Interactions.AlphabetTransport
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.RowOperations.RowRecursionPathRead

-- Recursion Node Batch
section

/-! Dimension-dependent charges on the actual gate lists. In particular the
factor 22 for a controlled tensor device is applied to that occurrence only.
No worst-case replacement of all tensor requests by the largest one. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RecursionNode
open Model QueryPhysical RowHalvingScale
open InteractionLayerLedger (Guard)
variable {lib : Library} {w : ℕ → ℝ} {k n m : ℕ} {l : List ℕ}
  {X : Type} {x : X → Space n} {y : X → Space m} {B δ : ℝ}

def Weighted (lib : Library) (w : ℕ → ℝ) : Prop :=
  ∀ n b c, lib n b c → (c.length:ℝ) ≤ w b

theorem Weighted.extend (h : Weighted lib w) : Weighted (Extended lib) w := by
  intro n b c hc
  induction hc with
  | seed hx => exact h _ _ _ hx
  | inverse hx ih => rw [dagger_cost]; exact ih
  | conjugate hx ih => rw [List.length_map]; exact ih
  | layout e hx ih => rw [Control.place_length]; exact ih

theorem Weighted.guard (h : Weighted lib w) : Weighted (Guard lib) (fun b => 22*w b) := by
  intro n b c hc
  cases hc with
  | seed hx =>
    have hc := h.extend _ _ _ hx
    linarith [Nat.cast_nonneg (α:=ℝ) c.length]
  | active hx hd he =>
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (h.extend _ _ _ hx) (by norm_num)

theorem Weighted.billed (h : Weighted lib w) {c : Circuit n} (hc : Billed lib c k l) :
    (c.length:ℝ) ≤ k + (l.map w).sum := by
  induction hc with
  | gates => simp
  | call hx => simpa using h _ _ _ hx
  | seq _ _ ih ig =>
    rw [List.length_append,Nat.cast_add,Nat.cast_add,List.map_append,List.sum_append]
    linarith only [ih,ig]

theorem Weighted.move (h : Weighted lib w) (hc : TracedMove lib x y B δ l) :
    RectShift.Move x y (B + (l.map w).sum) δ := by
  obtain ⟨N,hx,hy,c,g,hg,hb,he⟩ := hc.circuit
  exact ⟨hc.iso,N,hx,hy,c,(h.extend.billed hb).trans (add_le_add hg le_rfl),he⟩

theorem Weighted.charge (h : Weighted lib w) (hc : TracedMove lib x y B δ l) :
    0 ≤ B + (l.map w).sum := by
  obtain ⟨_,_,_,c,hc,_⟩ := (h.move hc).circuit
  exact (Nat.cast_nonneg c.length).trans hc

def devicePrice (s : ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) (a : ℕ) :=
  ((liveRows s [a]).map (reserve B p g)).sum

theorem device_sum (s : ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) (l : List ℕ) :
    (l.map (devicePrice s B p g)).sum = ((liveRows s l).map (reserve B p g)).sum := by
  induction l with
  | nil => simp [liveRows,tensorRows]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [devicePrice,liveRows,tensorRows,List.filter_append]

theorem guarded_sum (s : ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) (l : List ℕ) :
    (l.map (fun b => 22 * devicePrice s B p g b)).sum =
      22 * ((liveRows s l).map (reserve B p g)).sum := by
  rw [← device_sum]
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,mul_add]

end FourierSchur.RecursionNode

end
end

-- Small Uniform Cycle Bank
section

/-! # Exact cycle width and flag generation on the full tableau bank -/
set_option autoImplicit false
set_option maxHeartbeats 180000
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

open SmallCycleControl (bits registers price Digit off mark tagged wires budget)
open SmallLayer (after)
open SmallCost (tag prep)
variable {k : ℕ} {α : Type} [Data α] {f g : α → ℕ}

theorem nplus (hf : Fast f) (hg : Fast g) : Fast (fun i => f i + g i) :=
  nat_add.comp (hf.pair hg)
theorem nprod (hf : Fast f) (hg : Fast g) : Fast (fun i => f i * g i) :=
  nat_mul.comp (hf.pair hg)
theorem npow (hf : Fast f) (s : ℕ) : Fast (fun i => f i ^ s) :=
  (fast_power s).comp hf

theorem tag_fast : Fast SmallCost.tag := by
  have h := fast_id (α:=ℕ)
  have he := nplus (nplus (fast_const 2) (fast_const 0))
    (nplus (nprod (fast_const 4) h) (fast_const 5))
  have hh := nprod (fast_const 192) (nplus (nplus (fast_const 0) he)
    (nplus (fast_const 0) (fast_const 2)))
  exact nplus hh (nprod (fast_const 3) (nplus succ_fast succ_fast))

theorem prep_fast : Fast prep :=
  nprod (fast_const 1000000) (npow (nplus (fast_id (α:=ℕ)) (fast_const 3)) 3)

theorem price_fast : Fast price := tag_fast.comp bits_small.binary

theorem fee_family (hf : Fast f) (hg : Fast g) :
    Fast (fun q => SmallYoung.fee (f q+1) (g q)) := by
  have hi := bits_small.binary.comp hf
  have hw := nplus (nplus hi (fast_const 2)) (nplus hg (fast_const 1))
  have ht := prep_fast.comp hi
  exact nplus (nplus ht ((polynomial_fast YoungRotation.B).comp hw)) ht

theorem budget_family (hf : Fast f) (hg : Fast g) :
    Fast (fun q => budget (f q) (g q)) := by
  have ht := price_fast.comp hf
  exact nplus (nplus ht (nprod (fast_const 22) (fee_family hf hg))) ht

abbrev cycleWidth (k p : ℕ) := wires k + budget k p

theorem cycleWidth_family (hf : Fast f) (hg : Fast g) :
    Fast (fun q => cycleWidth (f q) (g q)) :=
  nplus (wires_fast.comp hf) (budget_family hf hg)

theorem compare_fits (k p : ℕ) : flagWidth k + after k ≤ cycleWidth k p := by
  have hs := (compareDigit_bounds k 0).1
  change _ ≤ (registers k + after k) + (price k + 22*SmallYoung.fee (k+1) p + price k)
  omega

def cycleTag (k p d : ℕ) : Circuit (cycleWidth k p) :=
  widen (compare_fits k p) (placeCompare k d)

theorem cycleTag_cost (k p d : ℕ) :
    1 ≤ (cycleTag k p d).length ∧ (cycleTag k p d).length ≤ price k := by
  rw [cycleTag,widen_length,placeCompare_length]
  exact (compareDigit_bounds k d).2.symm

theorem widen_from_pad {a : ℕ} (hn : n ≤ N) (h : N ≤ n+a)
    {x y : Space n} {C : Circuit N}
    (he : run C (ReachPad hn x) = ReachPad hn y) :
    run (widen h C) (clean n a x) = clean n a y := by
  rw [← ReachPad_add,← ReachPad_comp hn h,widen_run,he,ReachPad_comp]

theorem clean_inverse {a : ℕ} {x y : Space n} {C : Circuit (n+a)}
    (h : run C (clean n a x) = clean n a y) :
    run (dagger C) (clean n a y) = clean n a x := by
  rw [run_dagger,LinearIsometryEquiv.symm_apply_eq,h]

theorem cycleTag_run (hk : 0 < k) (p : ℕ) (i d : Digit k) (v : Space (after k)) :
    run (cycleTag k p i.val) (clean (wires k) (budget k p) (tagged (off d) v)) =
      clean (wires k) (budget k p) (tagged (mark i d) v) := by
  exact widen_from_pad _ (compare_fits k p) (placeCompare_run hk i d v)

theorem cycleTag_inverse_run (hk : 0 < k) (p : ℕ) (i d : Digit k) (v : Space (after k)) :
    run (dagger (cycleTag k p i.val)) (clean (wires k) (budget k p) (tagged (mark i d) v)) =
      clean (wires k) (budget k p) (tagged (off d) v) := by
  exact clean_inverse (cycleTag_run hk p i d v)

theorem uniform_cycleTag {u v d : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hd : Fast d) :
    Uniform parameters (fun q => cycleWidth (u q) (v q))
      (fun q => cycleTag (u q) (v q) (d q)) :=
  widen_uniform (uniform_placeCompare hu hd) (cycleWidth_family hu hv)
    (fun q => compare_fits (u q) (v q))

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Direct
section

/-! Account for the physical length tag and the two conversion circuits
of the direct implementation of Lemma 6.1. This path explicitly pays the
extra factor M+1 for the separate controlled sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale (scale power enlarged)
open QueryPulseThreshold (threshold pulseDegree)
open InteractionLayerLength (tagFee adaptFee bill)
open SmallCycleControl (bits registers)
open RectRegisters (A)
open InteractionLayerLedger (fee)
open BitCircuit (width width_function)
variable {M d N B t : ℕ}

def direct (M N B : ℕ) := (M+1)*(150000*M*N^2+22*B)

theorem direct_le (hm : 1 ≤ M) (hn : 1 ≤ N)
    (hM : Nat.clog 2 (M+1) ≤ N^2) (hd : Nat.clog 2 d ≤ N^2) (B : ℕ) :
    fee M d B ≤ direct M N B := by
  let z := M*N^2
  have hq : 1 ≤ N^2 := Nat.pow_le_pow_left hn 2
  have hz : N^2 ≤ z := Nat.le_mul_of_pos_left _ hm
  have hm' : M ≤ z := Nat.le_mul_of_pos_right _ hq
  have hd' : M * Nat.clog 2 d ≤ z := Nat.mul_le_mul_left _ hd
  have hg : A M d ≤ 2*z := by
    change Nat.clog 2 (M+1) + Fintype.card (Fin M)*Nat.clog 2 d ≤ _
    rw [Fintype.card_fin]
    omega
  have hb : bits M ≤ z := hM.trans hz
  have hc : registers M ≤ 2*z := by unfold registers; omega
  have ha : tagFee M d ≤ 1000*z := by unfold tagFee; omega
  have hf : SmallCapacity.fee M ≤ 3000*z := by unfold SmallCapacity.fee; omega
  have hx : adaptFee M d M ≤ 3000*z := by
    unfold adaptFee Tableaux.Word
    rw [width_function,Fintype.card_fin]
    change 192*((2+0)+((2+M*2)+(2+M*2))) +
      3*((A M d + A M d) + (0 + 2*M*Nat.clog 2 d)) ≤ _
    rw [Nat.mul_assoc 2 M]
    omega
  have hi := Nat.mul_le_mul_left (M+1) (show SmallCapacity.fee M +
      22*(adaptFee M d M+B+adaptFee M d M)+SmallCapacity.fee M ≤
      148000*z+22*B by omega)
  have hj : z ≤ (M+1)*z := Nat.le_mul_of_pos_left _ (by omega)
  unfold fee direct
  rw [Nat.mul_assoc 150000,Nat.mul_add (M+1) (150000*(M*N^2)),Nat.mul_left_comm _ 150000]
  rw [Nat.mul_add (M+1) (148000*z),Nat.mul_left_comm _ 148000] at hi
  unfold z at *
  omega

theorem lengths {A₀ : ℝ} (hN : threshold (power A₀) 1 10 ≤ N)
    (hm : 1 ≤ M) (hM : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N) (B : ℕ) :
    fee M d B ≤ direct M N B := by
  have hh := (QueryPulseThreshold.base hN).1
  have hc := (QueryPulseThreshold.digits hN (M:=M) (by simpa using hM)).2
  have he := (QueryPulseThreshold.digits hN (M:=d) (by simpa using hd)).1
  exact direct_le hm (by omega : 1 ≤ N)
    ((Nat.clog_mono_right 2 (by omega : M+1 ≤ 2*(2*M))).trans hc) (by omega) B

def slice (M N t : ℕ) (A₀ : ℝ) :=
  M*N^(pulseDegree (power A₀) 1 10+4*t+21)

theorem slice_le {l : List PhaseLogCalls.Query} (hl : l.length ≤ N^3)
    (M t : ℕ) (A₀ : ℝ) :
    bill M N 10 t (A₀+1+1) l ≤ slice M N t A₀ := by
  unfold bill slice power
  apply (Nat.mul_le_mul_right _ hl).trans
  exact le_of_eq (by ring)

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid End
section

/-! The terminal inverse 5.5 extension in Algorithm 5.3. Both
rectangles use their own actual narrow Fourier circuit; the child
has no additional tensor calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open GateBounds (narrow)
open RowHalving (loss)
open QueryPhysical (Library)

theorem ending (A B : ℝ) (hA : 0 ≤ A) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (allot A L) T →
      (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
      Extend lib M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingPaid.endCost L M r v Q g g' K C e c) (loss (A+1) L) (forward L M r v T) := by
  obtain ⟨K,e,hE⟩ := rectangles (A+1+1+1) B (by linarith)
  obtain ⟨C,c,hT⟩ := RowRecursionLedger.linear (A+1+1) B (by linarith)
  refine ⟨K,C,e,c,?_⟩
  intro lib L M r v J Q F g g' H T h ha hl hL hs hf hf'
  obtain ⟨_,_,_,_,_,hd,hq,_,hb⟩ := data h
  obtain ⟨hr,hb',_,hv,hv'⟩ := cut h
  have hm := h.site
  have hu : 8*delta L r ≤ retained L r + 2*delta L r := by omega
  have hp : retained L r + (2*delta L r + delta L r) ≤ 2*M := by omega
  have he := (hE h ha hf hf').1
  obtain ⟨a,b,d,f⟩ := RowHalvingPaid.terminal h hs
  have hc : CutWidth.cutoff M (retained L r + 2*delta L r) v = width M r v := by rw [hr]; rfl
  let p := last L M r v T
  let w' := width M r v
  have hη : 0 ≤ allot A L := (Real.exp_pos _).le
  have use := hT (lib:=lib) (r:=retained L r) (h:=delta L r) (w:=v) (g:=g')
    (G₁:=Q) (G₂:=Q) (G₃:=Q) (G₄:=Q) (η:=allot A L)
    (l₁:=p r v false) (l₂:=p (2*delta L r) w' true)
    (l₃:=p (height L r) w' false) (l₄:=p (base L r) v true) (lE:=[])
    (E:=3*g+K*(rect L M r v)*(L:ℝ)^e) hl
    (terminal_scale h ha).1 hL hd hu hp
  dsimp only at use
  rw [hc] at use
  have hx := use hv hv' (areas h).2.2.2.2.1 (a _) (b _) (d _) (f _) hη
    (RowRecursionLedger.encoder_of_local lib he) hf'
  exact weaken hx (last_error (by linarith : 1 ≤ (L:ℝ)) A)

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Record
section

/-! A single witness supplies the full workspace, both runs and
transcripts, ordinary count, square sum and maximum dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open QueryPhysical Model
open InitSchedule (size)
open InitCapacity (factor)
open InitLaunch (Domain)
open RowHalving (permutation)
variable {M r v L J b Q F : ℕ} {A B H : ℝ} {lib : Library} {T : Call → List ℕ}

def Certificate {X : Type} {n m : ℕ} (lib : Library) (x : X → Space n) (y : X → Space m)
    (B δ : ℝ) (S : ℕ) (H : ℝ) (w : List ℕ) : Prop :=
    ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
      Billed (Extended lib) c g w ∧ Billed (Extended lib) (dagger c) g w.reverse ∧
      Bounded S H w ∧ Bounded S H w.reverse ∧
      (∀ R, Priced lib R → c.length ≤ g+S*R ∧ (dagger c).length ≤ g+S*R) ∧
      ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ ∧
        ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ

theorem certify {X : Type} {n m : ℕ} {x : X → Space n} {y : X → Space m}
    {δ : ℝ} {S : ℕ} {w : List ℕ} (h : Trace lib x y B δ w) (hw : Bounded S H w) :
    Certificate lib x y B δ S H w := by
  obtain ⟨N,hn,hm,c,g,hg,hc,hd,hp,he⟩ := h.both
  refine ⟨N,hn,hm,c,g,hg,hc,hd,hw,hw.flip,?_,he⟩
  intro R hR
  exact ⟨(hp R hR).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right R hw.1) g),
    (hp R hR).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right R hw.flip.1) g)⟩

def budget (M L J Q : ℕ) (A B g g' K C : ℝ) (e c : ℕ) :=
  (2*(J:ℝ)+4)*Q + 3*(g+g') + extra M L A B K C e c

theorem conclude (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L) (he : size (base L r) J + M ≤ 2^b)
    {g g' K C : ℝ} {e c : ℕ} (hs : Compiled lib L M r v J Q F H (allot A L) T)
    (hx : Trace lib (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
      (RowHalvingPaid.cost L M r v J b Q A B g g' K C e c) (Real.exp (-A*L))
      (history (upper L M r v T) (lower L M r v T) J ++ (forward L M r v T).reverse)) :
    Certificate lib (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
      (budget M L J Q A B g g' K C e c) (Real.exp (-A*L)) ((2*J+4)*F) H
      (logbook L M r v J T) := by
  rw [← exact_order h] at hx
  exact certify (hx.mono (ordinary h ha hj hw he Q g g' K C e c) le_rfl) (book_bound hs)

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Guard
section

/-! The guarded terminal extension with charged controlled devices. Both
rectangles use their own actual narrow Fourier circuit; the child
has no additional tensor calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open GateBounds (narrow)
open RowHalving (loss)
open QueryPhysical (Library)

open RowRecursionLedger (Under plain_bill)

theorem promote {L M r v J Q F : ℕ} {H δ : ℝ} {lib : Library} {T : Call → List ℕ}
    (hc : Compiled lib L M r v J Q F H δ T) :
    Compiled (Under lib) L M r v J Q F H δ T := by
  intro a ha
  refine ⟨(hc a ha).1,?_⟩
  intro hd
  have hi := (hc a ha).2 hd
  obtain ⟨N,hx,hy,c,g,hg,hb,he⟩ := hi.circuit
  exact ⟨hi.iso,N,hx,hy,c,g,hg,plain_bill hb,he⟩

theorem guarded_end (A B : ℝ) (hA : 0 ≤ A) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (allot A L) T →
      (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
      Extend (Under lib) M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingScale.endPrice L M r v (fun _ => Q) g g' K C e c) (loss (A+1) L) (forward L M r v T) := by
  obtain ⟨K,e,hE⟩ := rectangles (A+1+1+1) B (by linarith)
  obtain ⟨C,c,hT⟩ := RowRecursionLedger.assembly (A+1+1) B (by linarith)
  refine ⟨K,C,e,c,?_⟩
  intro lib L M r v J Q F g g' H T h ha hl hL hs hf hf'
  obtain ⟨_,_,_,_,_,hd,hq,_,hb⟩ := data h
  obtain ⟨hr,hb',_,hv,hv'⟩ := cut h
  have hm := h.site
  have hu : 8*delta L r ≤ retained L r + 2*delta L r := by omega
  have hp : retained L r + (2*delta L r + delta L r) ≤ 2*M := by omega
  have he := (hE h ha hf hf').1
  obtain ⟨a,b,d,f⟩ := RowHalvingPaid.terminal h hs
  have hc : CutWidth.cutoff M (retained L r + 2*delta L r) v = width M r v := by rw [hr]; rfl
  let p := last L M r v T
  let w' := width M r v
  have use := hT (lib:=lib) (r:=retained L r) (h:=delta L r) (w:=v) (g:=g')
    (G₁:=Q) (G₂:=Q) (G₃:=Q) (G₄:=Q)
    (l₁:=p r v false) (l₂:=p (2*delta L r) w' true)
    (l₃:=p (height L r) w' false) (l₄:=p (base L r) v true) (lE:=[])
    (E:=3*g+K*(rect L M r v)*(L:ℝ)^e) hl
    (terminal_scale h ha).1 hL hd hu hp
  dsimp only at use
  rw [hc] at use
  have hx := use hv hv' (areas h).2.2.2.2.1 (a _) (b _) (d _) (f _)
    (RowRecursionLedger.encoder_of_local lib he) hf'
  have hδ : Real.exp (-(A+1+1)*(L:ℝ)) ≤ loss (A+1) L := by
    unfold loss
    exact Real.exp_le_exp.mpr (by linarith)
  exact weaken hx hδ

end FourierSchur.RowHalvingPaid

end
end

-- Row Recursion Ledger Physical
section

/-! Lemma 5.5 at the actual rounded parameters. Both directions share
one circuit and the same ordinary charge. The ordered list of tensor
calls alternates with the child exactly as in the row-extension script. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionLedger
open RowRecursionPrice
open AppendInsert (parameter)
open GateBounds (narrow)
open QueryPhysical (Library)
open RowHalvingScale (Shift Extend Bounded)
variable {L M u s w : ℕ} {A B : ℝ} {T : Change → List ℕ}
  {lib : Library} {lE : List ℕ} {F E : ℕ} {H : ℝ}

def BilledSupply (lib : Library) (L M u s w : ℕ) (G : Change → ℝ) (δ : ℝ)
    (T : Change → List ℕ) : Prop :=
  ∀ a ∈ changes L M u s w, ∀ ha : 1 ≤ a.alphabet,
    Shift lib a.cap a.alphabet a.limit ha
      (Real.exp (-Real.pi * deformation L u)) (G a) δ (T a)

def script (L M u s w : ℕ) (T : Change → List ℕ) (lE : List ℕ) :=
  let v := width M u w
  let d := 2*delta L u
  T ⟨M,u,w,false⟩ ++ (T ⟨M,d,v,true⟩).reverse ++ lE ++
    T ⟨M,rows L u s,v,false⟩ ++ (T ⟨M,s,w,true⟩).reverse

theorem script_bound (ht : ∀ a ∈ changes L M u s w, Bounded F H (T a)) (he : Bounded E H lE) :
    Bounded (4*F+E) H (script L M u s w T lE) := by
  have a := ht ⟨M,u,w,false⟩ (by simp [changes])
  have b := ht ⟨M,2*delta L u,width M u w,true⟩ (by simp [changes])
  have c := ht ⟨M,rows L u s,width M u w,false⟩ (by simp [changes])
  have d := ht ⟨M,s,w,true⟩ (by simp [changes])
  rw [show 4*F+E = F+F+E+F+F by omega]
  exact (((a.join b.flip).join he).join c).join d.flip

theorem physical (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {lib : Library} {T : Change → List ℕ} {lE : List ℕ}
      {L M u s w : ℕ} {g E : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    BilledSupply lib L M u s w G (tolerance A L) T →
    (∀ hp : 1 ≤ rows L u s,
      Encoder lib M (rows L u s) (width M u w) hp E (tolerance A L) lE) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    Extend (Under lib) M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (cost L M u s w G E g C c) (Real.exp (-A*L)) (script L M u s w T lE) := by
  obtain ⟨C,c,hT⟩ := assembly A B ha
  refine ⟨C,c,?_⟩
  intro lib T lE L M u s w g E G h hb hl hL supply child hf
  obtain ⟨e₁,e₂,e₃,_,_⟩ := dimensions h
  obtain ⟨_,hΔ,hsize,_⟩ := cut_ok h
  obtain ⟨hv,hvw,_⟩ := width_ok h
  have hcap := (boundary_ok h).2.2
  have hs := h.upper
  have hu := h.site
  let v := width M u w
  let d := 2*delta L u
  let r := retained L u
  have a := supply ⟨M,u,w,false⟩ (by simp [changes])
  have b := supply ⟨M,d,v,true⟩ (by simp [changes,d,v])
  have f := supply ⟨M,rows L u s,v,false⟩ (by simp [changes,v])
  have k := supply ⟨M,s,w,true⟩ (by simp [changes])
  dsimp only at a b f k
  rw [parameter_eq] at a b f k
  have move {x y z : ℕ} {P : ℝ} {l : List ℕ} (e : x = y)
      (p : ∀ hy : 1 ≤ y, Shift lib M y z hy (parameter L (delta L u)) P (tolerance A L) l) :
      ∀ hx : 1 ≤ x, Shift lib M x z hx (parameter L (delta L u)) P (tolerance A L) l :=
    by subst y; exact p
  have child' : ∀ hx : 1 ≤ d+(s-u), Encoder lib M (d+(s-u)) v hx E (tolerance A L) lE := by
    unfold d
    rw [e₂]
    exact child
  have e : CutWidth.cutoff M (r+d) w = width M u w := by
    unfold r d
    rw [e₁]
    rfl
  have q := hT (lib:=lib) (lE:=lE) (l₁:=T ⟨M,u,w,false⟩) (l₂:=T ⟨M,d,v,true⟩)
    (l₃:=T ⟨M,rows L u s,v,false⟩) (l₄:=T ⟨M,s,w,true⟩) (M:=M) (r:=r) (h:=s-u) (w:=w) (g:=g) (E:=E)
    (G₁:=G ⟨M,u,w,false⟩) (G₂:=G ⟨M,d,v,true⟩)
    (G₃:=G ⟨M,rows L u s,v,false⟩) (G₄:=G ⟨M,s,w,true⟩)
    hl (scale_ok h hb).2.1 hL hΔ (by unfold r; omega) (by unfold r; omega)
  dsimp only at q
  rw [e] at q
  exact q hv hvw hcap (move e₁ a _) (b _) (move e₂ f _) (move e₃ k _) (child' _) hf

end FourierSchur.RowRecursionLedger

end
end

-- Pulse Sparse Access
section

/-!
# Reading H.1 sparse requests from the data registers

For r = 1 the low p bits of a routed letter are precisely its group.
Each of the K slots is either the actual group with a zero high bit or
the padding sentinel. The first / second word choice is a coherent bit.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.HaarTail FourierSchur.HaarPulse
namespace FourierSchur.PulseSparse

variable {p b m K k l : ℕ}

abbrev Symbol (p : ℕ) := Fin (2*(2^p*1))
abbrev Routed (p k l : ℕ) := Bool × PairWords k l (2^p) 1

def groupOf (v : Symbol p) : Word p := ((HaarExpand.alphabet (2^p) 1).symm v).2.1

theorem group_value (v : Symbol p) : (groupOf v).val = v.val % 2^p := by
  change (v.val % (2^p*1))/1 = _
  simp

theorem symbol_width (p : ℕ) : width (Symbol p) = p+1 := by
  change Nat.clog 2 (2*(2^p*1)) = _
  rw [mul_one,← pow_succ',Nat.clog_pow _ _ (by decide)]

theorem group_cost (p : ℕ) :
    HasCost (fun v : Symbol p => key (groupOf v)) ((p+1)*2) := by
  refine (ofCode (f := fun v : Symbol p => key (groupOf v)) (s := 2) ?_).mono
    (by rw [SortedJoin.width_word])
  intro i
  have hi := i.isLt.trans_eq (SortedJoin.width_word (p+1))
  have e (v : Symbol p) : code (key (groupOf v)) i =
      (decide (i.val < p) && v.val.testBit i.val) := by
    rw [SortedJoin.code_word]
    change (groupOf v).val.testBit i.val = _
    rw [group_value,Nat.testBit_mod_two_pow]
  simp only [e]
  by_cases h : i.val < p
  · simp only [decide_eq_true h,Bool.true_and]
    let j : Fin (width (Symbol p)) := ⟨i.val,hi.trans_eq (symbol_width p).symm⟩
    have hbit : HasCost (fun v : Symbol p => code v j) 0 :=
      HasCost.rewire (fun _ => j) (fun _ => rfl)
    simp only [LabelRankBits.code_fin] at hbit
    exact hbit.mono (by decide)
  · simp only [decide_eq_false h,Bool.false_and]
    exact HasCost.const _ false

def request (K : ℕ) (v : Fin k → Symbol p) (i : Fin K) : Option (Word p) :=
  if h : i.val < k then some (groupOf (v ⟨i.val,h⟩)) else none

theorem request_mem (hk : k ≤ K) (v : Fin k → Symbol p) (a : Word p) :
    a ∈ occupied (request K v) ↔ 0 < groupCountWord a v := by
  rw [mem_occupied,groupCountWord,Finset.card_pos]
  constructor
  · rintro ⟨i,hi⟩
    rw [request] at hi
    split at hi
    next h =>
      exact ⟨⟨i.val,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Option.some.inj hi⟩⟩
    next => contradiction
  · rintro ⟨j,hj⟩
    have he : groupOf (v j) = a := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val,j.isLt.trans_le hk⟩,by simp only [request,dif_pos j.isLt,Fin.eta,he]⟩

def requests (K : ℕ) (v : Routed p k l) : Requests p K :=
  if v.1 then request K v.2.2 else request K v.2.1

theorem actual_addresses (hk : k ≤ K) (hl : l ≤ K) (d : Pulse (2^p) 1)
    (x : PairWords k l (2^p) 1) (a : Word p) :
    a ∈ occupied (requests K (d.which,x)) ↔ 0 < routeCount d a x := by
  simp only [requests,routeCount]
  split
  · exact request_mem hl _ _
  · exact request_mem hk _ _

theorem request_cost (p k K : ℕ) :
    From (fun x : Fin k → Symbol p => x) (fun x => codeQ (request K x)) (K*((p+1)*2)) := by
  apply From.tab
  intro i
  by_cases h : i.val < k
  · simp only [codeQ,request,dif_pos h]
    exact ((((From.self (fun x : Fin k → Symbol p => x)).get ⟨i.val,h⟩).map (group_cost p))).weaken (by omega)
  · simp only [codeQ,request,dif_neg h]
    exact (constant _ (stop p)).weaken (by omega)

def queryCost (K p : ℕ) := 7*K*(p+1)

theorem requests_cost (p k l K : ℕ) :
    From (fun v : Routed p k l => v) (fun v => codeQ (requests K v)) (queryCost K p) := by
  let u := fun v : Routed p k l => v
  have h := From.self u
  have f := h.snd.fst.trans ((request_cost p k K).restrict (fun v : Routed p k l => v.2.1))
  have g := h.snd.snd.trans ((request_cost p l K).restrict (fun v : Routed p k l => v.2.2))
  have c := mux h.fst g f
  rw [width_function,Fintype.card_fin,SortedJoin.width_word] at c
  refine SparseLookup.from_eq (c.weaken (by unfold queryCost; exact le_of_eq (by ring))) ?_
  intro v
  simp only [requests]
  split <;> rfl

structure Carrier (p b m k l : ℕ) where
  x : Modes p b
  data : Routed p k l
  bound : (support x).card ≤ m

def frame (K : ℕ) (z : Carrier p b m k l) : Frame p b m K :=
  ⟨z.x,requests K z.data,z.bound⟩

abbrev Raw (p b m k l : ℕ) := Table p b m × Routed p k l

def src (z : Carrier p b m k l) : Raw p b m k l :=
  (rows m z.x (support z.x),z.data)

def dst (K : ℕ) (z : Carrier p b m k l) : Bool × Raw p b m k l :=
  ((opened (frame K z)).1,(opened (frame K z)).2.1,z.data)

theorem src_inj : Function.Injective (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) := by
  intro z w h
  have ed : z.data = w.data := congrArg Prod.snd h
  have he : stored (frame 0 z) = stored (frame 0 w) := by
    have h₀ := congrArg Prod.fst h
    refine Prod.ext h₀ ?_
    simp only [stored,frame,ed]
  have ex : z.x = w.x := congrArg Frame.x (stored_inj he)
  cases z
  cases w
  congr

theorem src_forward (p b m k l K : ℕ) :
    From (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) (dst K)
      (queryCost K p + forwardCost p b m K) := by
  let u := src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)
  let v := fun z : Carrier p b m k l => (stored (frame K z),z.data)
  have a := From.self u
  have q := a.snd.trans ((requests_cost p k l K).restrict Carrier.data)
  have av : From u v (queryCost K p) := ((a.fst.pair q).pair a.snd).weaken (by omega)
  have hv := From.self v
  have f := hv.fst.trans ((forward p b m K).restrict (frame K))
  have g := f.pair hv.snd
  let w := fun z : Carrier p b m k l => (opened (frame K z),z.data)
  have h := From.self w
  exact av.trans ((g.trans (h.fst.fst.pair (h.fst.snd.fst.pair h.snd))).weaken (by omega))

theorem src_backward (p b m k l K : ℕ) :
    From (dst (p:=p) (b:=b) (m:=m) (k:=k) (l:=l) K) src (compressCost p b m) := by
  let u := dst (p:=p) (b:=b) (m:=m) (k:=k) (l:=l) K
  have h := (From.self u).snd
  have g := h.fst.trans ((compress_cost p b m).restrict (fun z => (u z).2.1))
  refine SparseLookup.from_eq ((g.pair h.snd).weaken (by omega)) ?_
  intro z
  have h₀ := congrArg Prod.fst (recover (frame K z))
  exact Prod.ext h₀ rfl

def rawWidth (p b m k l : ℕ) := m*(p+1+b) + (1+(k*(p+1)+l*(p+1)))

theorem raw_width (p b m k l : ℕ) : width (Raw p b m k l) = rawWidth p b m k l := by
  rw [width_product,input_width,width_product,width_product,width_function,width_function,
    Fintype.card_fin,Fintype.card_fin,symbol_width]
  rfl

def accessPrice (p b m k l K : ℕ) :=
  192*(queryCost K p + forwardCost p b m K + compressCost p b m) +
    3*(rawWidth p b m k l+(1+rawWidth p b m k l))

theorem actual_circuit (p b m k l K : ℕ) :
    Reach (fun z : Carrier p b m k l => NandCompiler.ket (code (src z)))
      (fun z => NandCompiler.ket (code (dst K z))) (accessPrice p b m k l K) := by
  apply (Reach.of_from (src_forward p b m k l K) (src_backward p b m k l K)).mono
  rw [width_product Bool,raw_width]
  exact le_rfl

theorem actual_physical (p b m k l K : ℕ) :
    PhysicalRouting.Reversible (src (p:=p) (b:=b) (m:=m) (k:=k) (l:=l)) (dst K)
      (accessPrice p b m k l K) := by
  refine PhysicalRouting.realize (src_forward p b m k l K) (src_backward p b m k l K) _ ?_
  rw [width_product Bool,raw_width]
  change _ + (1 + _) ≤ _
  unfold accessPrice
  omega

end FourierSchur.PulseSparse

end
end

-- Digital Pulse Scale
section

/-! # Algorithm 7.2. A uniform binary approximation to the physical scale

Combine the half-cell offset, the oscillator normalization and the
repetition count before rounding. Only the resulting integer is used
by the reversible arithmetic. Its last bit can be chosen on either
side of a dyadic tie.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open SmallEraseTM EffectiveLibraryBits A2TM
open scoped Real Matrix.Norms.L2Operator
variable {r q κ f e : ℕ} {z : ℤ}

/-- The multiplier for the odd integer coordinates 2*j+1. -/
def coeff (r q κ : ℕ) : ℝ :=
  √(Real.pi / (4*(r:ℝ)*2^κ*((q:ℝ)^2)))

theorem coeff_pos (hr : 0 < r) (hq : 0 < q) (κ : ℕ) : 0 < coeff r q κ := by
  unfold coeff
  positivity

theorem coeff_grid (hr : 0 < r) (hq : 0 < q) (κ : ℕ) :
    coeff r q κ = Grid.spacing (2^κ) / 2 / √(2*(r:ℝ)) / q := by
  apply (sq_eq_sq₀ (coeff_pos hr hq _).le (by unfold Grid.spacing; positivity)).mp
  rw [coeff,Grid.spacing,div_pow,div_pow,div_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
  ring

abbrev Request := (ℕ × ℕ) × Ix × Ix

/-- The size parameters r-1 and q-1 are binary. Precision and grid
    bit count are unary. This is a single finite-alphabet TM2 machine. -/
theorem coeff_machine :
    ∃ Z : Request → ℤ, Fast Z ∧ ∀ a,
      Model.Generation.AccurateReal
        (coeff (a.1.1+1) (a.1.2+1) a.2.1.val) (Z a) a.2.2.val := by
  have h := fast_id (α:=Request)
  have nat {g : Request → ℕ} (hg : Fast g) : Exact (fun a => (g a:ℝ)) := by
    simpa using Exact.integer (EffectiveLibraryBinary.nat_cast.comp hg)
  have hr := (nat h.fst.fst).add Exact.one
  have hq := (nat h.fst.snd).add Exact.one
  have hk := Small.of_fast h.snd.fst
  have hh := (((Exact.two.mul Exact.two).mul hr).mul (Exact.two.pow hk)).mul (hq.mul hq)
  have hd : Exact (fun a : Request => 4*((a.1.1+1:ℕ):ℝ)*2^a.2.1.val *
      (((a.1.2+1:ℕ):ℝ)^2)) := by
    norm_num [sq] at hh ⊢
    exact hh
  have hl (a : Request) : 1 ≤ 4*((a.1.1+1:ℕ):ℝ)*2^a.2.1.val * (((a.1.2+1:ℕ):ℝ)^2) := by
    have hr : 1 ≤ ((a.1.1+1:ℕ):ℝ) := by push_cast; linarith
    have hq : 1 ≤ ((a.1.2+1:ℕ):ℝ) := by push_cast; linarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hr)
        (one_le_pow₀ (by norm_num))) (one_le_pow₀ hq)
  exact Printable.numerators (@Printable.sqrt Request _ _
    (@Printable.divide Request _ _ _ (@printable_pi Request _) hd hl)) (Small.of_fast h.snd.snd)

def gain (r q κ f : ℕ) (z : ℤ) : ℝ := ((z:ℝ)/2^f) / coeff r q κ

theorem gain_exact (hr : 0 < r) (hq : 0 < q) (κ f : ℕ) (z : ℤ) :
    gain r q κ f z * coeff r q κ = (z:ℝ)/2^f :=
  div_mul_cancel₀ _ (coeff_pos hr hq _).ne'

theorem coeff_lower (hr : 0 < r) (hq : 0 < q) (κ : ℕ) :
    (2*(r:ℝ)*2^κ*q)⁻¹ ≤ coeff r q κ := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hk : 1 ≤ (2:ℝ)^κ := one_le_pow₀ (by norm_num)
  have hh := one_le_mul_of_one_le_of_one_le hr' hk
  have hp : 1 ≤ Real.pi * ((r:ℝ)*2^κ) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hh
  apply Real.le_sqrt_of_sq_le
  rw [inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ 4*(r:ℝ)*2^κ*((q:ℝ)^2)) using 1
  ring

theorem gain_error (hr : 0 < r) (hq : 0 < q)
    (h : Model.Generation.AccurateReal (coeff r q κ) z f) :
    |gain r q κ f z - 1| ≤ (2*(r:ℝ)*2^κ*q) * ((2:ℝ)^f)⁻¹ := by
  have hp := coeff_pos hr hq κ
  have he : |(z:ℝ)/2^f - coeff r q κ| ≤ ((2:ℝ)^f)⁻¹ := by
    rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : (0:ℝ)<2^f),
      abs_sub_comm,mul_comm _ (coeff _ _ _),← one_div]
    exact div_le_div_of_nonneg_right h (by positivity)
  rw [gain,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_eq_mul_inv,mul_comm]
  exact mul_le_mul (inv_le_of_inv_le₀ (by positivity) (coeff_lower hr hq κ)) he
    (abs_nonneg _) (by positivity)

theorem gain_bits {a b : ℕ} (hr : 0 < r) (hq : 0 < q)
    (hra : r ≤ 2^a) (hqb : q ≤ 2^b) (hf : 1+a+κ+b+e ≤ f)
    (h : Model.Generation.AccurateReal (coeff r q κ) z f) :
    |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹ := by
  have hr' : (r:ℝ) ≤ 2^a := by exact_mod_cast hra
  have hq' : (q:ℝ) ≤ 2^b := by exact_mod_cast hqb
  refine (gain_error hr hq h).trans ?_
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ (2:ℝ)^κ)) hq' (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [← pow_succ',← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

open ShearGatesNumbers

theorem gain_matrix {Y Z : Mat r} {α δ η : ℝ} (h : ‖Y-Z‖ ≤ η)
    (hZ : 2*‖Z‖ ≤ q) (ha : |α-1| ≤ δ) :
    ‖α • Y - Z‖ ≤ η + δ * (q/2 + η) := by
  have hδ := (abs_nonneg _).trans ha
  have hY : ‖Y‖ ≤ (q:ℝ)/2 + η := by linarith [norm_le_norm_sub_add Y Z]
  refine (norm_sub_le_norm_sub_add_norm_sub _ Y _).trans ?_
  rw [add_comm]
  refine add_le_add h ?_
  rw [show α • Y - Y = (α-1) • Y by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ha hY (norm_nonneg _) hδ

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Compact Action
section

/-! # A compressed matrix unit acts on precisely the routed subword -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.PulseCompact
open Tableaux Collective WordCasimir SiteWidth SiteRestriction Finset Matrix
open DigitalPulse (unitMatrix)
open scoped Classical
variable {k d u : ℕ}

def view (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d) :
    V k d →ₗ[ℂ] (Word s.card u → ℂ) where
  toFun v := fun z => vec k d v (insert e s x z)
  map_add' v w := by funext z; rw [map_add]; rfl
  map_smul' c v := by funext z; rw [map_smul]; rfl

theorem view_unit (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (hx : OutsideOnly e s x) (i j : Fin u) (v : V k d) :
    view e s x (E k (e i) (e j) v) = unitMatrix s.card i j *ᵥ view e s x v := by
  let w := (vec s.card u).symm (view e s x v)
  have hw : vec s.card u w = view e s x v := (WordCasimir.vec _ _).apply_symm_apply _
  funext z
  have h : (unitMatrix s.card i j *ᵥ view e s x v) z =
      vec s.card u (E s.card i j w) z := by
    rw [HaarPair.via_entry,hw]
    rfl
  rw [h]
  change vec k d (units univ (e i) (e j) v) (insert e s x z) = _
  simp only [E,units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  symm
  refine Fintype.sum_of_injective (fun a => (s.orderIsoOfFin rfl a).val)
    (fun _ _ h => (s.orderIsoOfFin rfl).injective (Subtype.ext h)) _ _ ?_ ?_
  · intro a ha
    have hn : a ∉ s := by
      intro hm
      obtain ⟨b,hb⟩ := (s.orderIsoOfFin rfl).surjective ⟨a,hm⟩
      exact ha ⟨b,congrArg Subtype.val hb⟩
    rw [site_coeff,outside e s x z a hn,if_neg]
    exact fun h => hx _ ⟨i,h.symm⟩
  · intro a
    rw [site_coeff,site_coeff,inside,ins_update,hw]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rfl

theorem view_norm (e : Fin u ↪ Fin d) (v : V k d) :
    ∑ y : Packed k e, ‖view e y.1 y.2.1.val v y.2.2‖^2 =
      ∑ z, ‖vec k d v z‖^2 :=
  (order k e).sum_comp (fun z => ‖vec k d v z‖^2)

end FourierSchur.PulseCompact

end
end

-- Small Capacity Leaf
section

/-! All Fourier subcalls of a terminal rectangle can be removed,
even when its rectangular area exceeds the outer capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 570000
noncomputable section
namespace FourierSchur.SmallCapacity
open GateBounds
variable {N : ℕ} {A L : ℝ}

theorem area (hn : 1 ≤ N) (hl : 2 ≤ L) (hs : (N:ℝ) ≤ L^20) :
    Real.log (N:ℝ) ≤ 20*L ∧ (N:ℝ) ≤ Real.exp (20*L) := by
  have ht := Real.log_le_log (by positivity) hs
  rw [Real.log_pow] at ht
  norm_num at ht
  have h : Real.log (N:ℝ) ≤ 20*L := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < L by linarith)]
  exact ⟨h,(Real.log_le_iff_le_exp (by positivity)).mp h⟩

theorem allowance (ha : 0 < A) (hl : 2 ≤ L) :
    Real.exp (-((A+80)*(20*L))) ≤ Real.exp (-(A*L))/80 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<80),← le_div_iff₀' (Real.exp_pos _),
    ← Real.exp_sub]
  exact le_trans (by nlinarith : (80:ℝ) ≤ -(A*L) - -((A+80)*(20*L)) + 1)
    (Real.add_one_le_exp _)

theorem leaf_fourier (ha : 0 < A) :
    ∃ b : ℕ, ∀ (N v : ℕ) (L : ℝ), 1 ≤ N → 2 ≤ L → (N:ℝ) ≤ L^20 →
      (narrow Main.data N v).has (N*(20*L)^b) (Real.exp (-(A*L))/80) := by
  obtain ⟨c,_,h⟩ := base 20 (show 0 < A+80 by linarith)
  obtain ⟨b,hb⟩ := exists_nat_ge c
  refine ⟨b,?_⟩
  intro N v L hn hl hs
  by_cases e : 2 ≤ N
  · have h₁ : (N:ℝ) ≤ (20*L)^20 := hs.trans (by gcongr;linarith)
    have q := h b hb N v (20*L) e (by linarith) (area hn hl hs).1 h₁
    rw [Real.rpow_natCast] at q
    exact mono q le_rfl (allowance ha hl)
  · obtain ⟨a,d,hd,ed⟩ := skip (w:=v) (show N ≤ 1 by omega)
    have h₁ : 0 < L := by linarith
    exact ⟨a,d,hd.trans (by positivity),fun x y hxy hx =>
      (ed x y hxy hx).1.trans (by positivity)⟩

end FourierSchur.SmallCapacity

end
end

-- Row Halving Print
section

/-! Algorithm 5.3. A machine representation of a Hecke request. Its
deformation is a negative rational represented by two binary naturals,
so the printer never needs a real comparison or an exponential. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_le)
open RowRecursionPrice (Change delta width rows deformation)
open RowHalvingScale (Call base high low undo)
variable {α : Type} [Data α]

/-- Capacity, alphabet, width promise, dagger bit. -/
abbrev Code := ℕ × ℕ × ℕ × Bool

/-- The four fields of the change, then D, numerator and denominator. -/
abbrev Token := Code × ℕ × ℕ × ℕ

def pack (a : Change) : Code := (a.cap,a.alphabet,a.limit,a.inverse)

def decode (p : Token) : Call :=
  ⟨⟨p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2⟩,p.2.1,-((p.2.2.1:ℝ)/p.2.2.2)⟩

def rowToken (L u s v : ℕ) (a : Code) : Token :=
  (a,s+v,L^2,delta L u)

def levelToken (L M j v : ℕ) (inv : Bool) : Token :=
  ((M,if inv then j else 2*j,v,inv),3*(2*j),4*L^5*L^2,2*j)

theorem decode_row (L u s v : ℕ) (c : Change) :
    decode (rowToken L u s v (pack c)) = ⟨c,s+v,deformation L u⟩ := by
  simp [decode,rowToken,pack,deformation]

theorem decode_undo (L r v : ℕ) (c : Change) :
    decode (rowToken L r (base L r) v (pack { c with inverse := !c.inverse })) =
      undo L r v c :=
  decode_row ..

theorem decode_high (L M j v : ℕ) :
    decode (levelToken L M j v false) = high M v L j := by
  simp [decode,levelToken,high,HalfParams.shift,neg_div]

theorem decode_low (L M j v : ℕ) :
    decode (levelToken L M j v true) = low M v L j := by
  simp [decode,levelToken,low,HalfParams.shift,neg_div]

variable {L M r s v u j a b : α → ℕ}

theorem up_fast (ha : Fast a) (hb : Fast b) :
    Fast (fun i => Encoding.up (a i) (b i)) :=
  TMDiv.nat_div.comp ((nat_sub.comp ((nplus ha hb).pair (fast_const 1))).pair hb)

theorem delta_fast (hL : Fast L) (hr : Fast r) :
    Fast (fun i => delta (L i) (r i)) :=
  up_fast hr (npow hL 5)

theorem base_fast (hL : Fast L) (hr : Fast r) :
    Fast (fun i => base (L i) (r i)) :=
  nplus hr (delta_fast hL hr)

theorem width_fast (hM : Fast M) (hu : Fast u) (hv : Fast v) :
    Fast (fun i => width (M i) (u i) (v i)) := by
  have h := up_fast (nprod (fast_const 2) hM) hu
  unfold width
  simp only [min_def]
  exact A2TM.choose (nat_le.comp (hv.pair h)) hv h

theorem rows_fast (hL : Fast L) (hu : Fast u) (hs : Fast s) :
    Fast (fun i => rows (L i) (u i) (s i)) :=
  nat_sub.comp (hs.pair (nat_sub.comp (hu.pair (nprod (fast_const 2) (delta_fast hL hu)))))

theorem rowToken_fast {a : α → Code} (hL : Fast L) (hu : Fast u) (hs : Fast s)
    (hv : Fast v) (ha : Fast a) :
    Fast (fun i => rowToken (L i) (u i) (s i) (v i) (a i)) :=
  ha.pair ((nplus hs hv).pair ((npow hL 2).pair (delta_fast hL hu)))

theorem levelToken_fast (hL : Fast L) (hM : Fast M) (hj : Fast j) (hv : Fast v)
    (inv : Bool) :
    Fast (fun i => levelToken (L i) (M i) (j i) (v i) inv) := by
  have ht := nprod (fast_const 2) hj
  have ha : Fast (fun i => if inv then j i else 2*j i) := by
    cases inv
    · exact ht
    · exact hj
  exact (hM.pair (ha.pair (hv.pair (fast_const inv)))).pair
    ((nprod (fast_const 3) ht).pair
      ((nprod (nprod (fast_const 4) (npow hL 5)) (npow hL 2)).pair ht))

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Cycle Step
section

/-! # Physical control at the comparison flag and inverse uncomputation -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open SmallCycleControl (bits registers price Digit off mark tagged wires budget Amps
  edited updated joint edit_error)
open SmallLayer (after)
open SmallYoung (w image fee)
open Control GridFlagAux
open Tableaux (FourierLabel)
variable {k : ℕ}

def Core (i : Fin k) (p : ℕ) (U : Circuit (cycleWidth k p)) : Prop :=
  U.length ≤ 22*fee (k+1) p ∧
  ∃ c s : BitVec (w (k+1)) → ℝ,
    (∀ x, |c x - YoungRotation.cosine x| ≤ ((2:ℝ)^(p+1))⁻¹) ∧
    (∀ x, |s x - YoungRotation.sine x| ≤ ((2:ℝ)^(p+1))⁻¹) ∧
    ∀ (d : Digit k) (x : FourierLabel (k+1) → ℂ),
      run U (clean (wires k) (budget k p) (tagged (mark i.succ d) (SmallYoung.input x))) =
        clean (wires k) (budget k p) (tagged (mark i.succ d)
          (if d < i.succ then image i.castSucc i.succ c s x else SmallYoung.input x))

theorem pad_widen_run {B M : ℕ} (h : B ≤ M) {x y : Space n} (U : Circuit (n+B))
    (he : run U (clean n B x) = clean n B y) :
    run (widen (Nat.add_le_add_left h n) U) (clean n M x) = clean n M y := by
  rw [← ReachPad_add,← ReachPad_comp (Nat.le_add_right n B) (Nat.add_le_add_left h n),
    widen_run,ReachPad_add,he,← ReachPad_add,ReachPad_comp]

theorem exists_core (i : Fin k) (p : ℕ) : ∃ U, Core i p U := by
  obtain ⟨c,s,hc,hs,hr⟩ := YoungRotation.rotate (w (k+1)) (p+1)
  have h := SmallYoung.superposition (i:=i.castSucc) (j:=i.succ) rfl hr
  let X := Digit k × (FourierLabel (k+1) → ℂ)
  let e : Layout (registers k) 1 (bits k) := turn (flat (bits k) 1)
  have ha := SmallCycleControl.on_flag (h.reindex (fun a : X => a.2))
    (fun a => mark i.succ a.1) e
  have hm (d : Digit k) : mark i.succ d (e (.inl 0)) = decide (d < i.succ) := by
    unfold mark
    rw [code_pair]
    exact pack_right (flat (bits k) 1) (BitCircuit.code (decide (d < i.succ)))
      (BitCircuit.code d) 0
  simp only [hm,decide_eq_true_eq] at ha
  obtain ⟨U,hU,eU⟩ := SmallCycleControl.bank ha
  have hB : 22*fee (k+1) p ≤ budget k p := by
    unfold budget SmallCycleControl.charge
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  refine ⟨widen (Nat.add_le_add_left hB (wires k)) U,
    (widen_length _ _).trans_le hU,c,s,hc,hs,?_⟩
  intro d x
  exact pad_widen_run hB U (eU (d,x))

def step (k p d : ℕ) (U : Circuit (cycleWidth k p)) :=
  cycleTag k p d ++ U ++ dagger (cycleTag k p d)

theorem step_nonempty (k p d : ℕ) (U : Circuit (cycleWidth k p)) :
    1 ≤ (step k p d U).length := by
  rw [step,List.length_append,List.length_append]
  exact (cycleTag_cost k p d).1.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem step_bounds (i : Fin k) {U : Circuit (cycleWidth k p)} (h : Core i p U) :
    (step k p i.succ.val U).length ≤ budget k p ∧
    ∀ z : Amps k, ‖run (step k p i.succ.val U) (clean _ _ (joint z)) -
      clean _ _ (joint (updated i z))‖ ≤ ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by
  obtain ⟨hu,c,s,hc,hs,he⟩ := h
  have hb := (cycleTag_cost k p i.succ.val).2
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  constructor
  · rw [step,List.length_append,List.length_append,dagger_cost]
    exact Nat.add_le_add (Nat.add_le_add hb hu) hb
  intro z
  have ht (d : Digit k) :
      run (step k p i.succ.val U)
        (clean (wires k) (budget k p) (tagged (off d) (SmallYoung.input (z d)))) =
      clean (wires k) (budget k p) (tagged (off d) (edited i c s z d)) := by
    rw [step,run_append,run_append,cycleTag_run hk,he,cycleTag_inverse_run hk]
    rfl
  have hz : run (step k p i.succ.val U) (clean _ _ (joint z)) =
      clean _ _ (SchurControl.store off (edited i c s z)) := by
    unfold joint SchurControl.store
    simp only [map_sum]
    exact Finset.sum_congr rfl (fun d _ => ht d)
  rw [hz,← map_sub,LinearIsometry.norm_map]
  exact edit_error i p c s hc hs z

theorem uniform_step {u v d : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hd : Fast d)
    {U : ∀ q, Circuit (cycleWidth (u q) (v q))}
    (hU : Uniform parameters (fun q => cycleWidth (u q) (v q)) U) :
    Uniform parameters (fun q => cycleWidth (u q) (v q))
      (fun q => step (u q) (v q) (d q) (U q)) := by
  have h := uniform_cycleTag hu hv hd
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h hU) (TMAdjoint.uniform_dagger h)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Probe
section

/-! # Cleaning a predicate by copying its output to an inactive qubit

Only the value printed on the predicate's own result wire is prescribed.
All workspace and even the tested data may change in the forward pass.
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

theorem controlledNot_run (i j : Fin N) (h : i ≠ j) (v : Bits N) :
    run [controlNot i j h] (ket v) = ket (Function.update v j (v j ^^ v i)) := by
  change (controlNot i j h).act (basis v) = basis _
  rw [controlNot_action]
  cases e : v i <;> simp [flipAt]

theorem packed_action {T : Circuit n} (L : Layout N n t) (z : Bits t) (x y : Bits n)
    (h : run T (ket x) = ket y) :
    run (place L T) (ket (Control.pack L z x)) = ket (Control.pack L z y) := by
  rw [← slot_ket,← slot_ket,slot_run,h]

theorem packed_update (L : Layout N n t) (z : Bits t) (x : Bits n) (j : Fin t) (v : Bool) :
    Function.update (Control.pack L z x) (L (.inr j)) v =
      Control.pack L (Function.update z j v) x := by
  funext i
  obtain ⟨i,rfl⟩ := L.surjective i
  cases i with
  | inl i =>
    rw [Function.update_of_ne (L.injective.ne (by simp)),pack_left,pack_left]
  | inr i =>
    by_cases he : i = j
    · subst i
      rw [Function.update_self,pack_right,Function.update_self]
    · rw [Function.update_of_ne (L.injective.ne (by simp [he])),pack_right,pack_right,
        Function.update_of_ne he]

def copyBack (T : Circuit N) (i j : Fin N) (h : i ≠ j) :=
  T ++ [controlNot i j h] ++ dagger T

theorem copyBack_length (T : Circuit N) (i j : Fin N) (h : i ≠ j) :
    (copyBack T i j h).length = 2*T.length+1 := by
  rw [copyBack,List.length_append,List.length_append,List.length_singleton,dagger_cost]
  omega

theorem copyBack_action {T : Circuit n} (L : Layout N n t) (z : Bits t) (x y : Bits n)
    (h : run T (ket x) = ket y) (i : Fin n)
    (r : Fin N) (hr : ∀ q, L (.inl q) ≠ r) :
    run (copyBack (place L T) (L (.inl i)) r (hr _)) (ket (Control.pack L z x)) =
      ket (Function.update (Control.pack L z x) r (Control.pack L z x r ^^ y i)) := by
  obtain ⟨j,rfl⟩ := L.surjective r
  cases j with
  | inl j => exact False.elim (hr j rfl)
  | inr j =>
    rw [copyBack,run_append,run_append,packed_action L z _ _ h,controlledNot_run,
      pack_left,pack_right,pack_right,packed_update,packed_update,run_dagger,
      LinearIsometryEquiv.symm_apply_eq,packed_action L _ _ _ h]

theorem copyBack_test {T : Circuit (n+(1+a))} {f : Bits n → Bool} (hT : Sets f T)
    (L : Layout N (n+(1+a)) t) (r : Fin N) (hr : ∀ q, L (.inl q) ≠ r)
    (v : Bits N) (x : Bits n)
    (hx : ∀ j, v (L (.inl (left n (1+a) j))) = x j)
    (hz : ∀ j, v (L (.inl (right n (1+a) j))) = false) :
    run (copyBack (place L T) (L (.inl (wire n a))) r (hr _)) (ket v) =
      ket (Function.update v r (v r ^^ f x)) := by
  let z := (splitBits L v).1
  have he : v = Control.pack L z (join x (zeros (1+a))) := by
    apply (splitBits L).injective
    rw [Control.pack,Equiv.apply_symm_apply]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (splitBits L v).2 = join x (zeros (1+a))
    apply bits_ext
    · intro j
      rw [splitBits_active,join_left,hx]
    · intro j
      rw [splitBits_active,join_right,hz]
      rfl
  obtain ⟨y,hy,ey⟩ := hT x
  rw [he,copyBack_action L _ _ _ hy,ey]

theorem uniform_copyBack {w : ℕ → ℕ} {T : ∀ q, Circuit (w q)} (hT : Uniform parameters w T)
    {i j : ∀ q, Fin (w q)} (hw : Fast w)
    (hi : Fast (fun q => (i q).val)) (hj : Fast (fun q => (j q).val))
    (hij : ∀ q, i q ≠ j q) :
    Uniform parameters w (fun q => copyBack (T q) (i q) (j q) (hij q)) :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append hT
    (uniform_two (perm cx) (print_perm cx) hw hi hj hij)) (TMAdjoint.uniform_dagger hT)

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Schedules
section

/-! Use the charged implementation of Lemma 6.1 at every call site.
The same phase program, slot precision and time scale serve all lengths,
all rounds and both endpoint rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InteractionLayerLedger (fee Guard)
open InteractionLayerLength (Schedule bill)
open InteractionLayerPrice (peak)
open QueryPulseThreshold (callExponent threshold)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open InitSchedule (size)
open InitCapacity (factor)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)

abbrev Schedules (M N : ℕ) (A : ℝ) :=
  (a : Call) → Schedule M a.change.alphabet a.change.limit N 10 (A+1+1)

def Working (L M r v J N n p : ℕ) (A : ℝ) (ys : Schedules M N A) : Prop :=
  ∀ a ∈ calls L M r v J, InteractionLayerLength.Valid a.D (program n p (-1)) (ys a)

def Wired (L M r v J N t n p : ℕ) (A : ℝ) (ys : Schedules M N A) : Prop :=
  ∀ a ∈ calls L M r v J, InteractionLayerLength.Paid a.D t (program n p (-1)) (ys a)

def Devices (lib : Library) (L M r v J G R : ℕ) (A C δ : ℝ) : Prop :=
  ∀ a ∈ calls L M r v J, Bank lib (digits A C L) M a.change.alphabet a.D G R δ

abbrev charge (M N t : ℕ) (A : ℝ) := direct M N (slice M N t A)
abbrev mass (M N t : ℕ) (A : ℝ) := (M+1)*slice M N t A

theorem generate (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L M r v J b : ℕ} {C : ℝ}, Input L M r v →
      ((r*v:ℕ):ℝ) ≤ Real.exp (C*L) → 4 ≤ L →
      (b:ℝ)+1 ≤ factor A C * L → size (base L r) J + M ≤ 2^b →
      let N := scale A C L
      B ≤ N → ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ N^3 ∧
      Inside (-1) (program n p (-1)) ∧ ∀ {lib : Library} {G R t : ℕ} {δ : ℝ},
      Devices lib L M r v J G R A C δ →
      δ ≤ Real.exp (-callExponent (power A) 1 10 * N) →
      2 ≤ t → G ≤ N^t → R ≤ N^t →
      ∃ ys : Schedules M N A, Working L M r v J N n p A ys ∧
        (Wired L M r v J N t n p A ys →
        ∃ T, Compiled (Guard lib) L M r v J (charge M N t A) (mass M N t A)
          (((M:ℝ)/r)*G) (allot A L) T) := by
  obtain ⟨B,hB,hw⟩ := InteractionLayerLedger.joint (a:=A+1+1) (by linarith)
  refine ⟨B,hB,?_⟩
  intro L M r v J b C h ha hl hz he N hN
  have hn : threshold (power A) 1 10 ≤ N := (enlarged (A+1) C (by omega : 1 ≤ L)).1
  obtain ⟨n,p,ho,hn',hi,hbuild⟩ := hw hn hN
  refine ⟨n,p,ho,hn',hi,?_⟩
  intro lib G R t δ hbank hd ht hG hR
  let l := program n p (-1)
  have one (a : Call) (hc : a ∈ calls L M r v J) :
      ∃ ys : Schedule M a.change.alphabet a.change.limit N 10 (A+1+1),
        InteractionLayerLength.Valid a.D l ys ∧
        (InteractionLayerLength.Paid a.D t l ys →
        ∀ ha : 1 ≤ a.change.alphabet,
          Sector (Guard lib) a.change.cap a.change.alphabet a.change.limit ha
            (time a) (charge M N t A) (mass M N t A) (peak M a.D G)
            (Real.exp (-(A+1+1)*N))) := by
    obtain ⟨hcap,hm,hM,_,hmd,_,hw',hp,hj,hD,hz₁,hz₂,hz₃⟩ := stage h ha hl hz he a hc
    let _ : Nonempty (Fin a.change.alphabet) := Fin.pos_iff_nonempty.mp hp
    obtain ⟨ys,hv,hy⟩ := hbuild (alphabet h a hc) hM hmd hw' hD ⟨hz₁,hz₂,hz₃⟩
      (hbank a hc) hd ht hG hR
    refine ⟨ys,hv,?_⟩
    intro paid hd'
    rw [hcap]
    have hs : bill M N 10 t (A+1+1) l ≤ slice M N t A := slice_le hn' M t A
    have hq := lengths hn hm hM ((Nat.cast_le.mpr hj).trans hD)
      (bill M N 10 t (A+1+1) l)
    have hdirect : direct M N (bill M N 10 t (A+1+1) l) ≤ charge M N t A := by
      unfold charge direct
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _)
    exact InteractionLayerPrice.Paid.mono (hy paid) (hq.trans hdirect)
      (Nat.mul_le_mul_left (M+1) hs) le_rfl le_rfl
  choose! ys hu using one
  exact ⟨ys,fun a hc => (hu a hc).1,
    fun paid => normalize h ha hA hl hz he (fun a hc => (hu a hc).2 (paid a hc))⟩

end FourierSchur.RowHalvingPaid

end
end

-- Row Recursion Ledger Audit
section

/-! An audit of the physical extension and its inverse at the same local
precision. The ordinary charge includes three narrow Fourier invocations.
The external denominator remains s+w on the small alphabets as well. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model QueryPhysical
open RowHalvingScale (TracedMove Sector Bounded)
open RowRecursionPrice
open GateBounds (narrow)
open InteractionLayerPrice (peak)
variable {X : Type} {n m L M u s w Q F G : ℕ} {B δ H : ℝ} {l : List ℕ}
  {lib : Library} {x : X → Space n} {y : X → Space m}

/-- Both length and accuracy refer to the same physical gate list. -/
def Report (lib : Library) (x : X → Space n) (y : X → Space m)
    (B δ : ℝ) (l : List ℕ) (F : ℕ) (H : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ j : ℕ, (j:ℝ) ≤ B ∧
    Billed (Extended (Under lib)) c j l ∧ Billed (Extended (Under lib)) (dagger c) j l.reverse ∧
    Bounded F H l ∧ Bounded F H l.reverse ∧
    (∀ R, Priced lib R → c.length ≤ j+F*(22*R) ∧ (dagger c).length ≤ j+F*(22*R)) ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
      let v := ∑ i, a i • x (f i)
      let z := ∑ i, a i • y (f i)
      ‖run c (ReachPad hn v) - ReachPad hm z‖ ≤ δ*‖v‖ ∧
      ‖run (dagger c) (ReachPad hm z) - ReachPad hn v‖ ≤ δ*‖z‖

theorem audit (h : TracedMove (Under lib) x y B δ l) (hp : Bounded F H l) :
    Report lib x y B δ l F H := by
  obtain ⟨N,hx,hy,c,j,hj,hb,he⟩ := h.circuit
  refine ⟨N,hx,hy,c,j,hj,hb,hb.dagger,hp,hp.flip,?_,?_⟩
  · intro R hr
    have hr' := extended_priced (under_priced hr)
    exact ⟨(priced hr' hb).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.1) j),
      (priced hr' hb.dagger).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.flip.1) j)⟩
  · intro I _ f a
    dsimp only
    refine ⟨he f a,?_⟩
    rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
      norm_sub_rev,← h.iso]
    exact he f a

theorem alphabet (h : Input L M u s w) (a : Change) (ha : a ∈ changes L M u s w) :
    2 ≤ a.alphabet := by
  obtain ⟨_,hΔ,hu,_,_,_,_,hr,_⟩ := cut_ok h
  have hs := h.extend
  simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> dsimp only <;> omega

def Units (lib : Library) (L M u s w Q F G : ℕ) (δ : ℝ) : Prop :=
  ∀ a ∈ changes L M u s w, ∀ ha : 1 ≤ a.alphabet,
    Sector lib a.cap a.alphabet a.limit ha (Real.exp (-Real.pi * deformation L u))
      Q F (peak M (s+w) G) δ

theorem compile_units (h : Input L M u s w) (hp : Units lib L M u s w Q F G δ) :
    ∃ T, BilledSupply lib L M u s w (fun _ => Q) δ T ∧
      ∀ a ∈ changes L M u s w, Bounded F (peak M (s+w) G) (T a) := by
  choose! T hx using fun a ha => RowHalvingScale.shift (alphabet h a ha) (Real.exp_pos _)
    (hp a ha (le_trans (by decide) (alphabet h a ha)))
  exact ⟨T,fun a ha _ => (hx a ha).2,fun a ha => (hx a ha).1⟩

open AppendInsert (Source restrict)
open AppendPort (lower label)
open RectShift (front)

def Checked (lib : Library) (M r d h w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+h))
    (B δ : ℝ) (l : List ℕ) (F : ℕ) (H : ℝ) : Prop :=
  Report lib (fun q : Source M r d h w =>
    front (lower r d h q) (RectEncoder.output hu (label (restrict r d h q))))
    (fun q => RectEncoder.output hs (label q)) B δ l F H

theorem lemma_5_5 (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {lib : Library} {L M u s w Q F G V : ℕ}
      {g E : ℝ} {lE : List ℕ}, ∀ h : Input L M u s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    Units lib L M u s w Q F G (tolerance A L) →
    Bounded V (peak M (s+w) G) lE →
    (∀ hp : 1 ≤ rows L u s,
      Encoder lib M (rows L u s) (width M u w) hp E (tolerance A L) lE) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    ∃ T, (∀ a ∈ changes L M u s w, Bounded F (peak M (s+w) G) (T a)) ∧
      Checked lib M (retained L u) (2*delta L u) (s-u) w
        (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
        (cost L M u s w (fun _ => Q) E g C c) (Real.exp (-A*L))
        (script L M u s w T lE) (4*F+V) (peak M (s+w) G) := by
  obtain ⟨C,c,hc⟩ := physical A B ha
  refine ⟨C,c,?_⟩
  intro lib L M u s w Q F G V g E lE h hb hl hL hu hv he hf
  obtain ⟨T,ht,ht'⟩ := compile_units h hu
  exact ⟨T,ht',audit (hc h hb hl hL ht he hf) (script_bound ht' hv)⟩

end FourierSchur.RowRecursionLedger

end
end

-- Pulse Sparse Modes
section

/-!
# Encoding the four auxiliary occupation labels of a sparse group

For r = 1 the two Boolean indices enumerate all four oscillator axes.
A group word is exactly the concatenated code of those four finite labels.
The vacuum convention refers to occupation labels before a basis change.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseCoordinate
namespace FourierSchur.PulseSparse

variable {p w : ℕ}

abbrev Quad (w : ℕ) := (Bool × Bool) → Word w
abbrev Labels (p w : ℕ) := Axis (2^p) 1 → Word w

theorem quad_width (w : ℕ) : width (Quad w) = 4*w := by
  simp [Quad,SortedJoin.width_word]

def bitsWord {n : ℕ} (x : Fin n → Bool) : Word n :=
  let v := BitVec.ofBoolListLE (List.ofFn x)
  ⟨v.toNat,by simpa only [List.length_ofFn] using v.isLt⟩

theorem bitsWord_code {n : ℕ} (x : Fin n → Bool) (i : Fin (width (Word n))) :
    code (bitsWord x) i = x ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word n)⟩ := by
  have hi := i.isLt.trans_eq (SortedJoin.width_word n)
  have hl : i.val < (List.ofFn x).length := by simpa only [List.length_ofFn] using hi
  rw [SortedJoin.code_word]
  change (BitVec.ofBoolListLE (List.ofFn x)).toNat.testBit i.val = _
  rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl,Option.getD_some,List.getElem_ofFn]

def fuse (x : Quad w) : Word (4*w) := bitsWord (fun i => code x (Fin.cast (quad_width w).symm i))

theorem fuse_code (x : Quad w) (i : Fin (width (Word (4*w)))) :
    code (fuse x) i = code x (Fin.cast ((SortedJoin.width_word _).trans (quad_width w).symm) i) :=
  bitsWord_code _ _

theorem fuse_cost (w : ℕ) : HasCost (fuse (w:=w)) 0 :=
  HasCost.rewire (Fin.cast ((SortedJoin.width_word _).trans (quad_width w).symm))
    (fun x => funext (fun i => (fuse_code x i).symm))

def unfuse (z : Word (4*w)) : Quad w := fun u =>
  bitsWord fun i => code z (Fin.cast ((quad_width w).trans (SortedJoin.width_word _).symm)
    (loc (Bool × Bool) (width (Word w)) (u,Fin.cast (SortedJoin.width_word w).symm i)))

theorem unfuse_code (z : Word (4*w)) (i : Fin (width (Quad w))) :
    code (unfuse z) i = code z (Fin.cast ((quad_width w).trans (SortedJoin.width_word _).symm) i) := by
  obtain ⟨⟨u,k⟩,rfl⟩ := (loc (Bool × Bool) (width (Word w))).surjective i
  rw [code_loc,unfuse,bitsWord_code]
  rfl

theorem unfuse_cost (w : ℕ) : HasCost (unfuse (w:=w)) 0 :=
  HasCost.rewire (Fin.cast ((quad_width w).trans (SortedJoin.width_word _).symm))
    (fun z => funext (fun i => (unfuse_code z i).symm))

theorem unfuse_fuse (x : Quad w) : unfuse (fuse x) = x := by
  apply Encoding.inj
  funext i
  change code (unfuse (fuse x)) i = code x i
  rw [unfuse_code,fuse_code]
  rfl

theorem fuse_unfuse (z : Word (4*w)) : fuse (unfuse z) = z := by
  apply Encoding.inj
  funext i
  change code (fuse (unfuse z)) i = code z i
  rw [fuse_code,unfuse_code]
  rfl

theorem fuse_inj : Function.Injective (fuse (w:=w)) :=
  Function.LeftInverse.injective (g := unfuse) unfuse_fuse

theorem fuse_zero : fuse (0 : Quad w) = 0 := by
  apply Encoding.inj
  funext i
  change code (fuse (0 : Quad w)) i = code (0 : Word (4*w)) i
  rw [fuse_code,SortedJoin.code_word]
  let j := Fin.cast ((SortedJoin.width_word _).trans (quad_width w).symm) i
  obtain ⟨⟨a,k⟩,h⟩ := (loc (Bool × Bool) (width (Word w))).surjective j
  change code (0 : Quad w) j = _
  rw [← h,code_loc]
  change code (0 : Word w) k = _
  simp [SortedJoin.code_word]

theorem fuse_zero_iff (x : Quad w) : fuse x = 0 ↔ ∀ a, x a = 0 := by
  rw [← fuse_zero,fuse_inj.eq_iff]
  exact funext_iff

def axis (a : Word p) (u : Bool × Bool) : Axis (2^p) 1 := ((u.1,a,0,0),u.2)

def labelsAt (x : Labels p w) (a : Word p) : Quad w := fun u => x (axis a u)

def modeWords (x : Labels p w) : Modes p (4*w) := fun a => fuse (labelsAt x a)

theorem mode_support (x : Labels p w) (a : Word p) :
    a ∈ support (modeWords x) ↔ ∃ u, x (axis a u) ≠ 0 := by
  rw [mem_support,modeWords,Ne,fuse_zero_iff,not_forall]
  rfl

theorem axis_cover (v : Axis (2^p) 1) : ∃ a u, axis a u = v := by
  rcases v with ⟨⟨c,a,i,j⟩,d⟩
  exact ⟨a,(c,d),by rw [Subsingleton.elim i 0,Subsingleton.elim j 0]; rfl⟩

theorem modeWords_inj : Function.Injective (modeWords (p:=p) (w:=w)) := by
  intro x y h
  funext v
  obtain ⟨a,u,rfl⟩ := axis_cover v
  exact congrFun (fuse_inj (congrFun h a)) u

theorem vacuum_words : modeWords (0 : Labels p w) = 0 := funext (fun _ => fuse_zero)

end FourierSchur.PulseSparse

end
end

-- Padded Physical Moment
section

/-! The orbit hypothesis of G.4 for the sixteen choices in (7.4).
The initial register includes both the seed and the rotated vacuum.
All words, including inverse prefixes in the comparison theorem, act
on that single register. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open FockUnitary HaarLoops HaarDynamics HaarFinalParam
open HaarPulse.Pulse FourierSchur.Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {k l g r L c : ℕ} {a C : ℝ} {ι : Type}

def prepare (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) :
    Space k l g r D.n :=
  WithLp.toLp 2 fun z => (family k l g r).incl (OpenProduct.physical dual D ψ z)

theorem prepare_norm (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hψ : ‖ψ‖ = 1) : ‖prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [PiLp.norm_sq_eq_of_L2,one_pow]
  simp only [prepare,PiLp.toLp_apply,LinearIsometry.norm_map]
  exact physical_energy D dual ψ hψ

theorem pull_prepare (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (u : ℝ) :
    Duhamel.pull (E:=Space k l g r D.n) (flow k l D.n p) w u (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) =
      pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (labels p j w) (times j w u) w.length := by
  apply PiLp.ext
  intro z
  exact pull_entry (k:=k) (l:=l) p j w u (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) z

theorem evolve_prepare (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (u : ℝ) :
    Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n p) w u (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) =
      pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (labels p j (reverseWord w))
        (times j (reverseWord w) u) w.length := by
  apply PiLp.ext
  intro z
  exact evolve_entry (k:=k) (l:=l) p j w u (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) z

variable [NeZero g] [NeZero r]

theorem moments (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (u : ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1) :
    DuhamelRemainder.Moment (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual)) L (L^c)
      (((L:ℝ)^(degree c))⁻¹) (Real.exp ((4*a)*L)) ((L:ℝ)^(degree c)) u
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) := by
  intro w hw ht ps j hj
  let op := chosen r hg dual
  have hp (q : PulseChoice) : HaarExpand.Allowed dual (op q) := chosen_allowed r hg dual q
  have hp' : ∀ q ∈ ps.map op, HaarExpand.Allowed dual q := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact hp i
  have he := lemma_7_4 (k:=k) (l:=l) (g:=g) (r:=r) (h:=w.length) (c:=c) dual D ψ
    (labels op j w) (times j w u) hL ha hl hs₀ hs hC hD hw hk hk' hψ
    (fun i _ => hp (backwards j w i).1) (fun i _ => (times_bound j w u i).trans ht)
    (op j) (hp j)
  rw [nest_norm,pull_prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ op j w u]
  simpa only [List.length_map] using he.1 (ps.map op) hp' (by rw [List.length_map];omega)

/-- The two even trace estimates needed before each chronological pulse. -/
theorem even_after_word (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (u : ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (w : Word PulseChoice) (hw : w.length ≤ L^c) (ht : |u| * charge id w ≤ duration L c)
    (q : PulseChoice) :
    let op := chosen r hg dual
    let x := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) w u
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ)
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l (op q))
    let T := (family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l (op q))
    let M := Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L
    ‖diag (Fin D.n) (Z^(2*L)).trace x‖ ≤ M ∧ ‖diag (Fin D.n) (T^(2*L)).trace x‖ ≤ M := by
  let op := chosen r hg dual
  have hp (j : PulseChoice) : HaarExpand.Allowed dual (op j) := chosen_allowed r hg dual j
  have hb (i : ℕ) : |times q (reverseWord w) u i| ≤ duration L c := by
    apply (times_bound q (reverseWord w) u i).trans
    rwa [charge_reverse]
  have he := lemma_7_4 (k:=k) (l:=l) (g:=g) (r:=r) (h:=w.length) (c:=c) dual D ψ
    (labels op q (reverseWord w)) (times q (reverseWord w) u) hL ha hl hs₀ hs hC hD hw hk hk' hψ
    (fun i _ => hp (backwards q (reverseWord w) i).1) (fun i _ => hb i) (op q) (hp q)
  dsimp only
  rw [evolve_prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ op q w u]
  exact he.2

end FourierSchur.PaddedPhysical

end
end

-- Padded Physical Terms
section

/-! A single list of 128 signed four-leaf commutators for Algorithm 7.1.
The list consists of bits and real coefficients. Its construction is
independent of the alphabet, the number of sites and the input vector.
It is evaluated below in every coefficient algebra, including the
untruncated oscillator representation of Lemma 7.2. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarDynamics GridSymbol GridSeed FockLie
open FourierSchur.Pulse
abbrev Term := ℝ × FourierSchur.Pulse.Tree PulseChoice
abbrev Terms := List Term

def atom (i : PulseChoice) : Terms := [(1,.letter i)]
def weight (a : ℝ) (v : Terms) : Terms := v.map fun t => (a*t.1,t.2)
def dif (v w : Terms) := v ++ weight (-1) w
def cross (a b : Term) : Term := (a.1*b.1,.fork a.2 b.2)
def comm (v w : Terms) : Terms := v.flatMap fun a => w.map (cross a)

theorem comm_length (v w : Terms) : (comm v w).length = v.length*w.length := by
  induction v with
  | nil => simp [comm]
  | cons a v ih =>
    change (w.map (cross a) ++ comm v w).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,one_mul,add_comm]

variable {R : Type*} [Ring R] [Algebra ℂ R] {X : PulseChoice → R} {x y : R}
  {d e n m : ℕ} {v w : Terms}

theorem eval_append (X : PulseChoice → R) (v w : Terms) :
    quarticEval (v ++ w) X = quarticEval v X + quarticEval w X := by
  simp [quarticEval]

theorem eval_weight (X : PulseChoice → R) (a : ℝ) (w : Terms) :
    quarticEval (weight a w) X = (a:ℂ) • quarticEval w X := by
  induction w with
  | nil => simp [weight,quarticEval]
  | cons b w ih =>
    change ((↑(a*b.1):ℂ) • treeEval X b.2) + quarticEval (weight a w) X =
      (a:ℂ) • ((b.1:ℂ) • treeEval X b.2 + quarticEval w X)
    rw [ih,smul_add,smul_smul,Complex.ofReal_mul]

theorem eval_cross (X : PulseChoice → R) (a : Term) (w : Terms) :
    quarticEval (w.map (cross a)) X =
      Collective.bracket ((a.1:ℂ) • treeEval X a.2) (quarticEval w X) := by
  induction w with
  | nil => simp [quarticEval,Collective.bracket]
  | cons b w ih =>
    change ((↑(a.1*b.1):ℂ) • Collective.bracket (treeEval X a.2) (treeEval X b.2)) +
      quarticEval (w.map (cross a)) X =
      Collective.bracket ((a.1:ℂ) • treeEval X a.2)
        ((b.1:ℂ) • treeEval X b.2 + quarticEval w X)
    rw [ih,Complex.ofReal_mul,← Collective.bracket_scales]
    simp only [Collective.bracket,mul_add,add_mul]
    abel

theorem eval_comm (X : PulseChoice → R) (v w : Terms) :
    quarticEval (comm v w) X = Collective.bracket (quarticEval v X) (quarticEval w X) := by
  induction v with
  | nil => simp [comm,quarticEval,Collective.bracket]
  | cons a v ih =>
    change quarticEval (w.map (cross a) ++ comm v w) X =
      Collective.bracket ((a.1:ℂ) • treeEval X a.2 + quarticEval v X) (quarticEval w X)
    rw [eval_append,ih,eval_cross]
    simp only [Collective.bracket,add_mul,mul_add]
    abel

structure Encodes (X : PulseChoice → R) (d n : ℕ) (v : Terms) (x : R) : Prop where
  length : v.length = n
  form : ∀ t ∈ v, leaves t.2 = d ∧ |t.1| = 1
  value : x = (κ^d) • quarticEval v X

theorem Encodes.atom (X : PulseChoice → R) (i : PulseChoice) :
    Encodes X 1 1 (PaddedPhysical.atom i) (κ • X i) := by
  refine ⟨rfl,?_,?_⟩
  · simp [PaddedPhysical.atom,leaves]
  · simp [PaddedPhysical.atom,quarticEval,treeEval]

theorem Encodes.add (hv : Encodes X d n v x) (hw : Encodes X d m w y) :
    Encodes X d (n+m) (v ++ w) (x+y) := by
  refine ⟨by rw [List.length_append,hv.length,hw.length],?_,?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (hv.form t) (hw.form t)
  · rw [hv.value,hw.value,eval_append,smul_add]

theorem Encodes.neg (hv : Encodes X d n v x) : Encodes X d n (weight (-1) v) (-x) := by
  refine ⟨by rw [weight,List.length_map,hv.length],?_,?_⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact ⟨(hv.form u hu).1,by simp [(hv.form u hu).2]⟩
  · rw [hv.value,eval_weight,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,smul_neg]

theorem Encodes.sub (hv : Encodes X d n v x) (hw : Encodes X d m w y) :
    Encodes X d (n+m) (dif v w) (x-y) := by
  rw [sub_eq_add_neg]
  exact hv.add hw.neg

theorem Encodes.comm (hv : Encodes X d n v x) (hw : Encodes X e m w y) :
    Encodes X (d+e) (n*m) (PaddedPhysical.comm v w) (Collective.bracket x y) := by
  refine ⟨by rw [comm_length,hv.length,hw.length],?_,?_⟩
  · intro t ht
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hd,hu⟩ := hv.form a ha
    obtain ⟨he,hv'⟩ := hw.form b hb
    simp [cross,leaves,hd,he,abs_mul,hu,hv']
  · rw [hv.value,hw.value,Collective.bracket_scales,eval_comm,pow_add]

def realTerms (i a : Bool) := atom (i,a,false,true) ++ atom (i,a,true,false)
def imagTerms (i a : Bool) := dif (atom (i,a,false,false)) (atom (i,a,true,true))
def evenTerms (i : Bool) := dif (comm (realTerms i false) (realTerms i true))
    (comm (imagTerms i false) (imagTerms i true))
def oddTerms (i : Bool) := comm (realTerms i false) (imagTerms i true) ++
    comm (imagTerms i false) (realTerms i true)
def rawTerms := dif (comm (oddTerms false) (evenTerms true)) (comm (evenTerms false) (oddTerms true))
def terms (invert : Bool) := weight (if invert then -(64:ℝ)⁻¹ else (64:ℝ)⁻¹) rawTerms

def realValue (X : PulseChoice → R) (i a : Bool) :=
  κ • (X (i,a,false,true) + X (i,a,true,false))
def imagValue (X : PulseChoice → R) (i a : Bool) :=
  κ • (X (i,a,false,false) - X (i,a,true,true))
def evenValue (X : PulseChoice → R) (i : Bool) :=
  Collective.bracket (realValue X i false) (realValue X i true) -
  Collective.bracket (imagValue X i false) (imagValue X i true)
def oddValue (X : PulseChoice → R) (i : Bool) :=
  Collective.bracket (realValue X i false) (imagValue X i true) +
  Collective.bracket (imagValue X i false) (realValue X i true)
def quarticValue (X : PulseChoice → R) :=
  Collective.bracket (oddValue X false) (evenValue X true) -
  Collective.bracket (evenValue X false) (oddValue X true)

theorem encode_raw (X : PulseChoice → R) : Encodes X 4 128 rawTerms (quarticValue X) := by
  have hr (i a : Bool) : Encodes X 1 2 (realTerms i a) (realValue X i a) := by
    rw [realValue,smul_add]
    exact (Encodes.atom X (i,a,false,true)).add (Encodes.atom X (i,a,true,false))
  have hi (i a : Bool) : Encodes X 1 2 (imagTerms i a) (imagValue X i a) := by
    rw [imagValue,smul_sub]
    exact (Encodes.atom X (i,a,false,false)).sub (Encodes.atom X (i,a,true,true))
  have he (i : Bool) : Encodes X 2 8 (evenTerms i) (evenValue X i) :=
    ((hr i false).comm (hr i true)).sub ((hi i false).comm (hi i true))
  have ho (i : Bool) : Encodes X 2 8 (oddTerms i) (oddValue X i) :=
    ((hr i false).comm (hi i true)).add ((hi i false).comm (hr i true))
  exact ((ho false).comm (he true)).sub ((he false).comm (ho true))

theorem terms_length (invert : Bool) : (terms invert).length = 128 := by
  rw [terms,weight,List.length_map]
  exact (encode_raw (fun _ => (0:ℂ))).length

theorem terms_form (invert : Bool) (t : Term) (ht : t ∈ terms invert) :
    leaves t.2 = 4 ∧ |t.1| = (64:ℝ)⁻¹ := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hd,hh⟩ := (encode_raw (fun _ => (0:ℂ))).form u hu
  refine ⟨hd,?_⟩
  change |(if invert then -(64:ℝ)⁻¹ else (64:ℝ)⁻¹)*u.1| = _
  rw [abs_mul,hh,mul_one]
  cases invert <;> norm_num

theorem terms_eval (invert : Bool) (X : PulseChoice → R) :
    quarticEval (terms invert) X = if invert then -quarticValue X else quarticValue X := by
  rw [terms,eval_weight,(encode_raw X).value,κ_fourth]
  cases invert <;> simp

section Physical
open Fock FockCoupling
variable {S : Type*} {g r : ℕ}

def fockLabels (A B : FockCoupling.Units S g r) (q : PulseChoice) :=
  FockLie.pulse (if q.1 then B else A) q.2.1 q.2.2.1 q.2.2.2

theorem terms_fock (A B : FockCoupling.Units S g r) (invert : Bool) :
    quarticEval (terms invert) (fockLabels A B) =
      if invert then -((-Complex.I) • interaction A B) else (-Complex.I) • interaction A B := by
  rw [terms_eval,degree_four]
  simp only [quarticValue,evenValue,oddValue,realValue,imagValue,fockLabels,
    FockLie.quartic,FockLie.realPart,FockLie.imagPart,Bool.false_eq_true,if_false,if_true]

def fields [DecidableEq S] (g r : ℕ) (s t : Finset S) (dual : Bool) (q : PulseChoice) :=
  (-Complex.I) • FockPhysical.H
    (if q.1 then FockPhysical.representation g r t dual else FockPhysical.representation g r s false)
    q.2.1 q.2.2.1 q.2.2.2

theorem terms_physical [DecidableEq S] (s t : Finset S) (dual invert : Bool) :
    quarticEval (terms invert) (fields g r s t dual) =
      let A := FockPhysical.representation g r s false
      let B := FockPhysical.representation g r t dual
      if invert then -((-Complex.I) • interaction A B) else (-Complex.I) • interaction A B := by
  have he : fields g r s t dual = fockLabels
      (FockPhysical.representation g r s false) (FockPhysical.representation g r t dual) := by
    funext q
    rcases q with ⟨i,a,p,b⟩
    cases i
    · exact FockPhysical.physical_pulse (g:=g) (r:=r) s false a p b
    · exact FockPhysical.physical_pulse (g:=g) (r:=r) t dual a p b
  rw [he]
  exact terms_fock (g:=g) (r:=r) (FockPhysical.representation g r s false)
    (FockPhysical.representation g r t dual) invert
end Physical

end FourierSchur.PaddedPhysical

end
end

-- Small Capacity Rect
section

/-! Algorithm 5.1 lines 13–14. The terminal rectangle uses the
coherent direct transform and no oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler RectShift
open RectEncoder (Label)
variable {A L : ℝ} {N d v : ℕ}

theorem terminal_area (he : N = d*v) (hv : v ≤ d) (hd : (d:ℝ) ≤ (L^5)^2) :
    (N:ℝ) ≤ L^20 := by
  rw [he,Nat.cast_mul]
  have hv' : (v:ℝ) ≤ (L^5)^2 := le_trans (by exact_mod_cast hv : (v:ℝ) ≤ d) hd
  calc
    _ ≤ (L^5)^2*(L^5)^2 := by gcongr
    _ = _ := by ring

theorem terminal (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∀ (N d v : ℕ) (L : ℝ), N = d*v → ∀ hd : 1 ≤ d,
      1 ≤ v → v ≤ d → 2 ≤ L → (d:ℝ) ≤ (L^5)^2 →
      Move (fun q : Label N d v => ket (RectEncoder.input q)) (RectEncoder.output hd)
        (C*N*L^c) (Real.exp (-(A*L))) := by
  obtain ⟨b,hb⟩ := leaf_fourier ha
  obtain ⟨K,q,h⟩ := RectEncoder.exponential A 20 ha
  refine ⟨3*20^b+|K|,by positivity,max b q,?_⟩
  intro N d v L he hd hv hvo hl hs
  have hn : 1 ≤ N := by rw [he]; exact Nat.mul_pos hd hv
  have hm := terminal_area he hvo hs
  have hl' : 1 ≤ L := by linarith
  have ht := h he hd hv hl' (area hn hl hm).2 (hb N v L hn hl hm)
  refine RectEncoder.weaken ht ?_ le_rfl
  rw [mul_pow (20:ℝ)]
  have h₀ : 0 < L := by linarith
  calc
    _ ≤ 3*(N*((20:ℝ)^b*L^max b q))+|K| * N*L^max b q := by
      gcongr
      · exact le_max_left _ _
      · exact le_abs_self _
      · exact le_max_right _ _
    _ = _ := by ring

end FourierSchur.SmallCapacity

end
end

-- Row Halving Print Schedule
section

/-! The least successful doubling index, initial width and common precision
of Algorithm 5.3 are computed in polynomial time. The accuracy exponent is
a natural number. This lets the machine compute the exact ceiling appearing
in the schedule with no real-valued parameter as input. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub)
open RowHalvingScale (base)
open InitSchedule (fits precision)
variable {α : Type} [Data α]

def initBits (L A : ℕ) := 2*(A+2)*L

theorem initBits_eq (L A : ℕ) : precision A L = initBits L A := by
  unfold precision
  rw [show 2*((A:ℝ)+2)*L = (initBits L A:ℝ) by simp [initBits],Nat.ceil_natCast]

def explicitJ (L M r A : ℕ) :=
  Nat.clog 2 (Encoding.up ((M * 2^initBits L A)^2) (base L r))

def initialWidth (L M r A : ℕ) :=
  InitSchedule.bits M (base L r) (initBits L A)

theorem up_le {a b i : ℕ} (hb : 0 < b) :
    Encoding.up a b ≤ i ↔ a ≤ i*b := by
  obtain ⟨h₁,h₂⟩ := Encoding.up_bounds a b hb
  rw [Nat.mul_comm i b]
  refine ⟨fun h => h₁.trans (Nat.mul_le_mul_left b h),?_⟩
  intro h
  by_contra! hn
  have he := Nat.mul_le_mul_left b (show i+1 ≤ Encoding.up a b by omega)
  rw [Nat.mul_add,Nat.mul_one] at he
  omega

theorem explicitJ_le {L M r A j : ℕ} (hr : 0 < r) :
    explicitJ L M r A ≤ j ↔ fits M (precision A L) (InitSchedule.size (base L r) j) := by
  have hb : 0 < base L r := hr.trans_le (Nat.le_add_right ..)
  rw [explicitJ,Nat.clog_le_iff_le_pow (by decide : 1 < 2),up_le hb,
    InitSchedule.iff_fits (by unfold InitSchedule.size; positivity),initBits_eq]
  rfl

theorem explicitJ_eq {L M r A J : ℕ} (hr : 0 < r)
    (hmin : ∀ j < J, ¬ fits M (precision A L) (InitSchedule.size (base L r) j))
    (hfit : fits M (precision A L) (InitSchedule.size (base L r) J)) :
    J = explicitJ L M r A := by
  refine le_antisymm (le_of_not_gt ?_) ((explicitJ_le hr).mpr hfit)
  intro h
  exact hmin _ h ((explicitJ_le hr).mp le_rfl)

theorem schedule (L M r A : ℕ) (hr : 0 < r) :
    let J := explicitJ L M r A
    let d := base L r
    let q := precision A L
    let b := initialWidth L M r A
    (∀ j < J, ¬ fits M q (InitSchedule.size d j)) ∧ fits M q (InitSchedule.size d J) ∧
      J ≤ InitSchedule.cap M q ∧ M ≤ InitSchedule.size d J ∧
      InitSchedule.size d J + M ≤ 2^b := by
  have hb : 0 < base L r := hr.trans_le (Nat.le_add_right ..)
  obtain ⟨J,hmin,hfit,hcap,hm,hw⟩ := InitSchedule.schedule M (precision A L) hb
  have ej := explicitJ_eq hr hmin hfit
  subst J
  rw [initBits_eq] at hw
  exact ⟨hmin,hfit,hcap,hm,hw⟩

theorem small_clog : Small (Nat.clog 2) := by
  have h := SmallEraseTM.bits_small.comp
    (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1)))
  have he : (fun x : ℕ => SmallCycleControl.bits (x-1)) = Nat.clog 2 := by
    funext x
    change Nat.clog 2 (x-1+1) = _
    cases x <;> simp
  rwa [he] at h

variable {L M r A : α → ℕ}
theorem initBits_small (hL : Small L) (hA : Small A) :
    Small (fun i => initBits (L i) (A i)) :=
  ((Small.const 2).mul (hA.add (Small.const 2))).mul hL

theorem explicitJ_small (hL : Small L) (hM : Fast M) (hr : Fast r) (hA : Small A) :
    Small (fun i => explicitJ (L i) (M i) (r i) (A i)) :=
  small_clog.comp (up_fast (npow (nprod hM (A2TMSqrt.power (initBits_small hL hA))) 2)
    (base_fast hL.binary hr))

theorem initialWidth_small (hL : Small L) (hM : Fast M) (hr : Fast r) (hA : Small A) :
    Small (fun i => initialWidth (L i) (M i) (r i) (A i)) :=
  (((Small.const 2).mul ((small_clog.comp hM).add (initBits_small hL hA))).add
    (small_clog.comp (base_fast hL.binary hr))).add (Small.const 1)

theorem scale_small (A C : ℝ) (hL : Small L) :
    Small (fun i => RowHalvingScale.scale A C (L i)) :=
  (Small.const (RowHalvingScale.dilation (A+1) C)).mul hL

theorem digits_small (A C : ℝ) (hL : Small L) :
    Small (fun i => RowHalvingScale.digits A C (L i)) := by
  unfold RowHalvingScale.digits QueryPulseThreshold.callBits QueryPulseThreshold.bits
    QueryPrecision.bits
  exact (Small.const _).mul (scale_small A C hL)

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Cycle Loop
section

/-! # A.7. A descending loop of physical comparisons, controlled adjacent
operations, and exact erasures, with one scratch bank and one precision. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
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

open SmallCycleControl (bits registers price Digit off mark tagged wires budget Amps
  edited updated joint edit_error partialAction start_action finish_action partial_norm
  advance_action cycled)
open SmallLayer (after)
open SmallYoung (w image fee)
open Tableaux (FourierLabel Perm)
variable {k : ℕ}

def cycleRow (k p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) (j : ℕ) :=
  step k p (k-j) (U j)

def cyclePart (k p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) (i : Digit k) :=
  (List.range (k-i.val)).flatMap (cycleRow k p U)

def cycleList (k p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) :=
  (List.range k).flatMap (cycleRow k p U)

def Cores (k p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) : Prop :=
  ∀ i : Fin k, Core i p (U (k-i.succ.val))

theorem cores_exist (k p : ℕ) : ∃ U, Cores k p U := by
  choose C hC using fun i : Fin k => exists_core i p
  let U := fun j : ℕ => if hj : j < k then C ⟨k-1-j,by omega⟩ else []
  refine ⟨U,fun i => ?_⟩
  have h : k-i.succ.val < k := by rw [Fin.val_succ]; omega
  have e : (⟨k-1-(k-i.succ.val),by omega⟩ : Fin k) = i := by
    apply Fin.ext
    change k-1-(k-i.succ.val) = i.val
    rw [Fin.val_succ]
    omega
  have hh : U (k-i.succ.val) = C i := by
    unfold U
    rw [dif_pos h,e]
  rw [hh]
  exact hC i

theorem cyclePart_step (p : ℕ) (U : ℕ → Circuit (cycleWidth k p)) (i : Fin k) :
    cyclePart k p U i.castSucc = cyclePart k p U i.succ ++
      step k p i.succ.val (U (k-i.succ.val)) := by
  have hk : k - i.castSucc.val = k - i.succ.val + 1 := by
    rw [Fin.val_castSucc,Fin.val_succ]
    omega
  have hv : k - (k-i.succ.val) = i.succ.val := by rw [Fin.val_succ]; omega
  rw [cyclePart,cyclePart,hk,List.range_succ,List.flatMap_append,List.flatMap_singleton]
  exact congrArg (_ ++ ·) (congrArg (fun j => step k p j (U (k-i.succ.val))) hv)

theorem cyclePart_correct {U : ℕ → Circuit (cycleWidth k p)} (hu : Cores k p U)
    (i : Digit k) :
    (cyclePart k p U i).length ≤ (k-i.val)*budget k p ∧
      ∀ z : Amps k, ‖run (cyclePart k p U i) (clean _ _ (joint z)) -
        clean _ _ (joint (partialAction i z))‖ ≤
          ((k-i.val:ℕ):ℝ) * ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [cyclePart,Fin.val_last,Nat.sub_self,List.range_zero,List.flatMap_nil]
    refine ⟨Nat.zero_le _,fun z => ?_⟩
    rw [start_action]
    change ‖clean _ (budget k p) (joint z) - clean _ _ (joint z)‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  | cast i ih =>
    obtain ⟨ha,ea⟩ := ih
    obtain ⟨hb,eb⟩ := step_bounds i (hu i)
    have hk : k - i.castSucc.val = k - i.succ.val + 1 := by
      rw [Fin.val_castSucc,Fin.val_succ]; omega
    rw [cyclePart_step]
    constructor
    · rw [List.length_append,hk,add_mul,one_mul]
      exact Nat.add_le_add ha hb
    intro z
    rw [run_append]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (run (step k p i.succ.val (U (k-i.succ.val)))
        (clean _ _ (joint (partialAction i.succ z)))) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map,hk,Nat.cast_add,Nat.cast_one,
      add_mul,add_mul,one_mul]
    have ht := eb (partialAction i.succ z)
    rw [advance_action,partial_norm] at ht
    exact add_le_add (ea z) ht

theorem cycleList_correct {U : ℕ → Circuit (cycleWidth k p)} (hu : Cores k p U) :
    (cycleList k p U).length ≤ k*budget k p ∧
      (∀ z : Amps k, ‖run (cycleList k p U) (clean _ _ (joint z)) -
        clean _ _ (joint (cycled z))‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖) ∧
      (∀ z : Amps k, ‖run (dagger (cycleList k p U)) (clean _ _ (joint (cycled z))) -
        clean _ _ (joint z)‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖) := by
  obtain ⟨hc,h⟩ := cyclePart_correct hu 0
  have he (z : Amps k) : ‖run (cycleList k p U) (clean _ _ (joint z)) -
      clean _ _ (joint (cycled z))‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by
    have ht := h z
    rw [finish_action,Fin.val_zero,Nat.sub_zero] at ht
    exact ht
  refine ⟨by simpa only [cyclePart,cycleList,Fin.val_zero,Nat.sub_zero] using hc,he,fun z => ?_⟩
  rw [run_dagger,← (run (cycleList k p U)).norm_map (_ - _),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he z

theorem uniform_cycleList {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b)
    {U : ∀ q, ℕ → Circuit (cycleWidth (a q) (b q))}
    (hU : Uniform parameters (fun z => cycleWidth (a z.unpair.1) (b z.unpair.1)) (indexed U)) :
    Uniform parameters (fun q => cycleWidth (a q) (b q))
      (fun q => cycleList (a q) (b q) (U q)) := by
  have hk := ha.comp TMPair.unpair.fst
  have hp := hb.comp TMPair.unpair.fst
  have hj := nat_sub.comp (hk.pair TMPair.unpair.snd)
  have hr := uniform_step hk hp hj hU
  refine uniform_range (fun q => cycleRow (a q) (b q) (U q)) (cycleWidth_family ha hb)
    ha ?_ hr
  intro q
  have h := row_count (cycleRow (a q) (b q) (U q)) (List.range (a q))
    (fun j _ => step_nonempty _ _ _ _)
  rwa [List.length_range] at h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Probe Layout
section

/-! # Sharing one contiguous predicate scratch bank between arbitrary data fields -/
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {s W : ℕ}

def probeAddress (z : ℕ × ℕ × ℕ) (j : ℕ) :=
  if j < z.2.1 then z.1+j else z.2.2+3+(j-z.2.1)

theorem probeAddress_fast :
    Fast (fun x : (ℕ × ℕ × ℕ) × ℕ => probeAddress x.1 x.2) := by
  have h := fast_id (α:=(ℕ × ℕ × ℕ) × ℕ)
  have ht := EffectiveLibraryBinary.nat_lt.comp (h.snd.pair h.fst.snd.fst)
  exact A2TM.choose ht (nplus h.fst.fst h.snd)
    (nplus (nplus h.fst.snd.snd (fast_const 3)) (nat_sub.comp (h.snd.pair h.fst.snd.fst)))

theorem probe_layout_exists (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) :
    ∃ L : Layout W (n+(1+a)) (W-(n+(1+a))),
      ∀ j, (L (.inl j)).val = probeAddress (s,n,N) j.val := by
  let w : Fin (n+(1+a)) ↪ Fin W := {
    toFun := fun j => ⟨probeAddress (s,n,N) j.val,by unfold probeAddress; dsimp; split <;> omega⟩
    inj' := by
      intro i j h
      have e : probeAddress (s,n,N) i.val = probeAddress (s,n,N) j.val := congrArg Fin.val h
      apply Fin.ext
      simp only [probeAddress] at e
      split_ifs at e <;> omega }
  obtain ⟨r,L,hL⟩ := Model.layout_exists w
  have h := Fintype.card_congr L
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  have hr : r = W-(n+(1+a)) := by omega
  subst r
  exact ⟨L,fun j => congrArg Fin.val (hL j)⟩

def probeLayout (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) :=
  (probe_layout_exists hs hw).choose

theorem probe_val (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) (j : Fin (n+(1+a))) :
    (probeLayout hs hw (.inl j)).val = probeAddress (s,n,N) j.val :=
  (probe_layout_exists hs hw).choose_spec _

theorem probe_input (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) (j : Fin n) :
    (probeLayout hs hw (.inl (left n (1+a) j))).val = s+j.val := by
  rw [probe_val,probeAddress,if_pos (show (left n (1+a) j).val < n from j.isLt)]
  rfl

theorem probe_work (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) (j : Fin (1+a)) :
    (probeLayout hs hw (.inl (right n (1+a) j))).val = N+3+j.val := by
  rw [probe_val]
  change (if n+j.val < n then _ else N+3+(n+j.val-n)) = _
  rw [if_neg (by omega),Nat.add_sub_cancel_left]

theorem probe_flag (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W) :
    (probeLayout hs hw (.inl (wire n a))).val = N+3 := by
  rw [probe_val,SmallReflectionTM.wire_val]
  simp [probeAddress]

theorem probe_fresh (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W)
    {r : Fin W} (hr : N ≤ r.val ∧ r.val < N+3) (j : Fin (n+(1+a))) :
    probeLayout hs hw (.inl j) ≠ r := by
  intro e
  have he := congrArg Fin.val e
  rw [probe_val,probeAddress] at he
  dsimp only at he
  split at he <;> omega

def probe (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W)
    (r : Fin W) (hr : N ≤ r.val ∧ r.val < N+3) (T : Circuit (n+(1+a))) : Circuit W :=
  copyBack (place (probeLayout hs hw) T) _ r (probe_fresh hs hw hr (wire n a))

theorem probe_length (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W)
    (r : Fin W) (hr : N ≤ r.val ∧ r.val < N+3) (T : Circuit (n+(1+a))) :
    (probe hs hw r hr T).length = 2*T.length+1 := by
  rw [probe,copyBack_length,place_length]

theorem probe_run (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ W)
    (r : Fin W) (hr : N ≤ r.val ∧ r.val < N+3)
    {f : Bits n → Bool} {T : Circuit (n+(1+a))} (hT : Sets f T)
    (v : Bits W) (x : Bits n) (hx : ∀ j : Fin n, ∀ i : Fin W, i.val = s+j.val → v i = x j)
    (hz : ∀ i : Fin W, N+3 ≤ i.val → v i = false) (hr₀ : v r = false) :
    run (probe hs hw r hr T) (ket v) = ket (Function.update v r (f x)) := by
  have h := copyBack_test hT (probeLayout hs hw) r (probe_fresh hs hw hr) v x
    (fun j => hx j _ (probe_input hs hw j))
    (fun j => hz _ (by rw [probe_work]; omega))
  rw [hr₀,Bool.false_xor] at h
  exact h

end FourierSchur.SmallUniform

end
end

-- Pulse Route Query
section

/-!
# Parallel routing by a composite group / occurrence key

All requests are answered by one batched join. Misses produce a zero
payload and a false validity bit. The word widths of keys and data may
differ.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.SortedJoin (pack updateBit)
namespace FourierSchur.PulseRoute

variable {a b n m : ℕ}

def zipKey (z : Word a × Word b) : Word (a+b) :=
  PulseSparse.bitsWord fun i => code z (Fin.cast (by
    change a+b = width (Word a × Word b)
    rw [width_product,SortedJoin.width_word,SortedJoin.width_word]) i)

theorem zip_width (a b : ℕ) : width (Word a × Word b) = width (Word (a+b)) := by
  simp [SortedJoin.width_word]

theorem zip_code (z : Word a × Word b) (i : Fin (width (Word (a+b)))) :
    code (zipKey z) i = code z (Fin.cast (zip_width a b).symm i) :=
  PulseSparse.bitsWord_code _ _

theorem zip_inj : Function.Injective (zipKey (a:=a) (b:=b)) := by
  intro x y h
  apply Encoding.inj
  funext i
  let j := Fin.cast (zip_width a b) i
  exact (zip_code x j).symm.trans ((congrArg (fun z => code z j) h).trans (zip_code y j))

theorem zip_cost (a b : ℕ) : HasCost (zipKey (a:=a) (b:=b)) 0 :=
  HasCost.rewire (Fin.cast (zip_width a b).symm) (fun x => funext (fun i => (zip_code x i).symm))

def merge (d : Data a b n) (q : Fin m → Word a) : SortedJoin.Input a b (n+m) :=
  Fin.append (fun i => (pack (d i).1 false,(d i).2)) (fun j => (pack (q j) true,0))

def tap (z : SortedJoin.Found a b) (ok : Bool) : Bool × Word b := (ok,if ok then z.2.2 else 0)

def lookup (d : Data a b n) (q : Fin m → Word a) (i : Fin m) : Bool × Word b :=
  let z := SortedJoin.answer (merge d q) (Fin.natAdd n i)
  tap z.2 z.1

theorem merge_left (d : Data a b n) (q : Fin m → Word a) (j : Fin n) :
    merge d q (Fin.castAdd m j) = (pack (d j).1 false,(d j).2) :=
  Fin.append_left _ _ _

theorem merge_right (d : Data a b n) (q : Fin m → Word a) (j : Fin m) :
    merge d q (Fin.natAdd n j) = (pack (q j) true,0) :=
  Fin.append_right _ _ _

theorem lookup_spec (d : Data a b n) (q : Fin m → Word a) (i : Fin m) :
    (lookup d q i = (false,0) ∧ ∀ j, (d j).1 ≠ q i) ∨
    ∃ j, (d j).1 = q i ∧ lookup d q i = (true,(d j).2) := by
  have hi : updateBit (merge d q (Fin.natAdd n i)).1 = false := by
    rw [merge_right]
    exact SortedJoin.update_pack _ true
  rcases SortedJoin.exact_spec (merge d q) (Fin.natAdd n i) hi with ⟨he,hn⟩|⟨j,hj,_,he⟩
  · refine Or.inl ⟨by simp [lookup,he,tap],?_⟩
    intro j h
    apply hn (Fin.castAdd m j)
    simp [SortedJoin.Match,merge_left,merge_right,SortedJoin.update_pack,SortedJoin.key_pack,h]
  · cases j using Fin.addCases with
    | left j =>
      have h := hj.2
      simp only [merge_left,merge_right,SortedJoin.key_pack] at h
      exact Or.inr ⟨j,h,by simp only [lookup,he,merge_left,tap,if_true]⟩
    | right j =>
      have h := hj.1
      simp [merge_right,SortedJoin.update_pack] at h

theorem lookup_hit (d : Data a b n) (q : Fin m → Word a) (i : Fin m) (j : Fin n)
    (h : (d j).1 = q i) (hu : ∀ t, (d t).1 = q i → (d t).2 = (d j).2) :
    lookup d q i = (true,(d j).2) := by
  rcases lookup_spec d q i with ⟨_,hn⟩|⟨t,ht,he⟩
  · exact (hn j h).elim
  · rw [he,hu t ht]

theorem lookup_miss (d : Data a b n) (q : Fin m → Word a) (i : Fin m)
    (h : ∀ j, (d j).1 ≠ q i) : lookup d q i = (false,0) := by
  rcases lookup_spec d q i with ⟨he,_⟩|⟨t,ht,_⟩
  · exact he
  · exact (h t ht).elim

variable {X A : Type} [Encoding A] {u : X → A} {d : X → Data a b n} {q : X → Fin m → Word a}

def mergeCost (a n m : ℕ) := (n+m)*((a+1)*2+2)

theorem merge_cost (hd : From u d 0) (hq : From u q 0) :
    From u (fun x => merge (d x) (q x)) (mergeCost a n m) := by
  unfold merge mergeCost
  rw [Nat.add_mul]
  apply SparseLookup.append
  · apply From.tab
    intro i
    exact ((((hd.get i).fst).map (SparseLookup.pack_cost _ false)).pair (hd.get i).snd).weaken
      (by omega)
  · apply From.tab
    intro i
    exact (((hq.get i).map (SparseLookup.pack_cost _ true)).pair (PulseSparse.constant u (0 : Word b))).weaken (by omega)

def lookupCost (a b n m : ℕ) := mergeCost a n m + SortedJoin.nodes a b (n+m) + m*(2+b*3)

theorem lookup_cost (hd : From u d 0) (hq : From u q 0) :
    From u (fun x => lookup (d x) (q x)) (lookupCost a b n m) := by
  let v := fun x => merge (d x) (q x)
  have h := (merge_cost hd hq).trans ((SortedJoin.answer_cost a b (n+m)).restrict v)
  refine h.trans ?_
  apply From.tab
  intro i
  let w := fun x => SortedJoin.answer (v x)
  have z := (From.self w).get (Fin.natAdd n i)
  have t := PulseSparse.mux z.fst z.snd.snd.snd (PulseSparse.constant w 0)
  rw [SortedJoin.width_word] at t
  exact (z.fst.pair t).weaken (by omega)

end FourierSchur.PulseRoute

end
end

-- Pulse Coordinate Seed
section

/-! # Seed and reference estimates between different Hilbert spaces -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary HaarDynamics Finset
open scoped Classical InnerProductSpace
variable {E B I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [Fintype I]

def seed (A : E → B) (x : Multi I E) : Multi I B :=
  WithLp.toLp 2 fun i => A (x i)

theorem seed_apply (A : E → B) (x : Multi I E) (i : I) :
    seed A x i = A (x i) := rfl

theorem seed_bound (A : E → B) (T : Module.End ℂ E)
    {m : ℝ} (hm : 0 ≤ m) (h : ∀ x, m * ‖A x‖ ≤ ‖T x‖)
    (x : Multi I E) : m * ‖seed A x‖ ≤ ‖diag I T x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow,diag_apply,seed_apply]
  exact pow_le_pow_left₀ (by positivity) (h _) _

theorem reference_bound {I E D : Type*} [NormedAddCommGroup E] [NormedAddCommGroup D]
    {x : I → E} {y : I → D}
    {m B : ℝ} (hm : 0 < m) (h : ∀ i, m * ‖x i‖ ≤ ‖y i‖)
    (hs : Summable fun i => ‖y i‖^2) (hb : Real.sqrt (∑' i, ‖y i‖^2) ≤ B) :
    (Summable fun i => ‖x i‖^2) ∧ Real.sqrt (∑' i, ‖x i‖^2) ≤ B/m := by
  have hi (i : I) : ‖x i‖^2 ≤ (m⁻¹)^2 * ‖y i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_inv_mul_iff₀ hm).mpr (h i)) _
  have hu := hs.mul_left ((m⁻¹)^2)
  have hx := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖x i‖) hi hu
  have ht := Real.sqrt_le_sqrt (Summable.tsum_le_tsum hi hx hu)
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hm.le)] at ht
  rw [div_eq_inv_mul]
  exact ⟨hx,ht.trans (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hm.le))⟩

end FourierSchur.PulseCoordinate

end
end

-- Padded Physical Schedule
section

/-! Algorithm 7.1, lines 1–2. The sign of the real time is placed in
the list of coefficients, including the correction for contractions.
The entire schedule is a function of the precision, sign and branch.
Its fourth-root pulse scale is applied separately. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open GridSymbol HaarDynamics HaarFinalParam FockUnitary HaarLoops
open FourierSchur.Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

def invert (dual : Bool) (y : ℝ) : Bool := if y < 0 then !dual else dual
def polarity (y : ℝ) : ℂ := if y < 0 then -1 else 1

section Vacuum
open Collective Fock FockWords FockCoupling FockInteraction
variable {S : Type*} [DecidableEq S] {g r : ℕ}

def paddedTarget (s t : Finset S) (dual : Bool) (v : WordSpace S (Letters g r)) :
    WordSpace S (Letters g r) :=
  ((g:ℂ)*r)⁻¹ • (if dual then contractSum (units s) (units t) v
    else swapSum (units s) (units t) v)

theorem schedule_vacuum (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t)
    (dual : Bool) (y : ℝ) (v : WordSpace S (Letters g r)) :
    Fock.act (quarticEval (terms (invert dual y)) (fields g r s t dual))
      (embed (0 : Occupation g r) v) =
      embed (0 : Occupation g r) (((-Complex.I)*polarity y) • paddedTarget s t dual v) := by
  have hh : Fock.act ((-Complex.I) • coupling g r s t dual) (embed (0 : Occupation g r) v) =
      (-Complex.I) • embed (0 : Occupation g r) (target s t dual v) := by
    rw [act_smul,FockReadout.action hr s t hst]
  rw [terms_physical]
  change Fock.act (if invert dual y then -((-Complex.I) • coupling g r s t dual)
      else (-Complex.I) • coupling g r s t dual) _ = _
  by_cases hy : y < 0 <;> cases dual <;>
    simp only [invert,hy,if_true,if_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      act_neg,hh] <;>
    simp only [target,paddedTarget,polarity,hy,if_true,if_false,Bool.false_eq_true,
      mul_one,mul_neg,neg_neg,map_smul,map_neg,neg_smul,smul_neg]

end Vacuum

def countPower := pulseExponent 1
def smallPower (A a : ℝ) := DuhamelAllL.exponent countPower (degree countPower)
    (radiusExponent 1) A (4*a)

def schedule (L : ℕ) (dual : Bool) (y : ℝ) : Word PulseChoice :=
  (pulseWord (bracketSeed (GridCutoff.g L) (terms (invert dual y))) L 4 0
    ((L:ℝ)^(gridExponent 1))⁻¹).reverse

variable {k l g r L : ℕ} {a A C σ : ℝ}

theorem terms_budget (hL : 240 ≤ L) (i : Bool) :
    ((terms i).length:ℝ) ≤ (L:ℝ)^1 ∧ (1:ℝ) ≤ (L:ℝ)^1 ∧
    (∀ t ∈ terms i, GridSeed.leaves t.2 = 4) ∧ (∀ t ∈ terms i, |t.1| ≤ 1) := by
  rw [terms_length,pow_one]
  refine ⟨by exact_mod_cast (show 128 ≤ L by omega),by exact_mod_cast (show 1 ≤ L by omega),
    fun t ht => (terms_form i t ht).1,fun t ht => ?_⟩
  rw [(terms_form i t ht).2]
  norm_num

theorem schedule_budget (hL : 240 ≤ L) (dual : Bool) (y : ℝ) :
    (schedule L dual y).length ≤ L^countPower ∧
      charge id (schedule L dual y) ≤ (L:ℝ)^countPower := by
  obtain ⟨hn,hp,ht,hb⟩ := terms_budget hL (invert dual y)
  exact GridCost.quartic (p:=1) (P:=1) (gridExponent 1) (L:=L) (by omega)
    _ hn le_rfl hp ht hb

theorem scale_bound (hL : 240 ≤ L) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹) :
    |σ| * (L:ℝ)^countPower ≤ duration L countPower := by
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have he : degree countPower + countPower ≤ smallPower A a := by
    unfold smallPower DuhamelAllL.exponent
    omega
  calc
    _ ≤ ((L:ℝ)^(degree countPower + countPower))⁻¹ * (L:ℝ)^countPower :=
      mul_le_mul_of_nonneg_right (hσ.trans (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ h₁ he))) (by positivity)
    _ = _ := by
      rw [duration,pow_add,mul_inv, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

theorem prefix_budget (hL : 240 ≤ L) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹)
    (dual : Bool) (y : ℝ) (i : ℕ) :
    ((schedule L dual y).take i).length ≤ L^countPower ∧
      |σ| * charge id ((schedule L dual y).take i) ≤ duration L countPower := by
  obtain ⟨hn,hb⟩ := schedule_budget hL dual y
  refine ⟨by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hn,?_⟩
  have ht := charge_append id ((schedule L dual y).take i) ((schedule L dual y).drop i)
  rw [List.take_append_drop] at ht
  rw [ht] at hb
  exact (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (DuhamelRemainder.cost_nonneg _)).trans hb)
    (abs_nonneg _)).trans (scale_bound hL hσ)

/-- Both group tests on the actual retained state before any scheduled
pulse. The index may also equal the full schedule length. -/
theorem schedule_tests [NeZero g] [NeZero r] (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (y : ℝ) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹) (i : ℕ) (q : PulseChoice) :
    let op := chosen r hg dual
    let x := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) ((schedule L dual y).take i) σ
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ)
    let Z := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l (op q))
    let T := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l (op q))
    let M := Real.exp ((4*a)*L) * ((L:ℝ)^(degree countPower))^L
    ‖diag (Fin D.n) (Z^(2*L)).trace x‖ ≤ M ∧ ‖diag (Fin D.n) (T^(2*L)).trace x‖ ≤ M := by
  obtain ⟨hn,hb⟩ := prefix_budget hL hσ dual y i
  exact even_after_word (k:=k) (l:=l) (g:=g) (r:=r) (c:=countPower) hg dual D ψ σ
    hL ha hl hs₀ hs hC hD hk hk' hψ _ hn hb q

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Leaves
section

/-! Instantiate the direct circuits in both terminal cases of the
computed schedule. Only the external width min(W,c) is needed for
Fourier calls, including any original width which exceeds c. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RecursionNode
open Model RectShift GateBounds NandCompiler
variable {L m W s v : ℕ} {A : ℝ}

theorem small_direct (ha : 0 < A) :
    ∃ b : ℕ, ∀ {L m W : ℕ}, 4 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
      Site.small ∈ program L m W →
      (narrow Main.data m W).has (m*(20*(L:ℝ))^b) (Real.exp (-(A*L))/80) := by
  obtain ⟨b,hb⟩ := SmallCapacity.leaf_fourier ha
  refine ⟨b,?_⟩
  intro L m W hL hw hw' hm h
  obtain ⟨_,_,hs⟩ := (schedule hL hw hw' hm).1 .small h
  have he : m ≤ L^20 := by
    simpa only [← pow_mul] using hs
  exact hb m W L (hw.trans hw') (by exact_mod_cast (by omega : 2 ≤ L)) (by exact_mod_cast he)

theorem rectangle_direct (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∀ {L m W s v : ℕ}, 4 ≤ L → 1 ≤ W → W ≤ m →
      m ≤ 4^L → Site.leaf s v ∈ program L m W →
      ∃ hs : 1 ≤ s, Move
        (fun q : RectEncoder.Label (min m (s*v)) s v => ket (RectEncoder.input q))
        (RectEncoder.output hs) (C*(min m (s*v):ℕ)*(L:ℝ)^c) (Real.exp (-(A*L))) := by
  obtain ⟨C,hC,c,hc⟩ := SmallCapacity.terminal ha
  refine ⟨C,hC,c,?_⟩
  intro L m W s v hL hw hw' hm h
  obtain ⟨hv,_,ho,hs,ha⟩ := (schedule hL hw hw' hm).1 (.leaf s v) h
  refine ⟨hv.trans ho,hc _ s v L (min_eq_right ha) _ hv ho ?_ ?_⟩
  · exact_mod_cast (by omega : 2 ≤ L)
  · exact_mod_cast hs

theorem request_at (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (g : ℕ → ℕ → ℝ) {δ : ℝ}
    (h : ∀ i ∈ fourierChildren L m W,
      (narrow Main.data i.1 i.2).has (g i.1 i.2) δ) :
    ∀ i ∈ requestList L m W,
      (narrow Main.data i.1 i.2).has (g i.1 (min W i.1)) δ := by
  intro i hi
  have hc : i.1 ∈ capacities L m W := List.mem_map.mpr ⟨i,hi,rfl⟩
  have he : (i.1,min W i.1) ∈ fourierChildren L m W := List.mem_map.mpr ⟨i.1,hc,rfl⟩
  exact RowRecursionBoundary.narrow_to_boundary
    ((fourier_contraction hL hw hw' hm).1 i hi).2.2 (GateBounds.cap (h _ he))

end FourierSchur.RecursionNode

end
end

-- Row Halving Print Requests
section

/-! Algorithm 5.3. A random-access description and an ordered list of
every call. Each adjacent pair shares D and the same rational argument.
The last four entries reverse the extension schedule and flip each dagger. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open RowHalvingScale (Call base high low undo calls loop)
open RowRecursionPrice (changes delta rows width)

def finishCode (L M r v a : ℕ) : Code :=
  if a = 0 then (M,base L r,v,false)
  else if a = 1 then (M,rows L r (base L r),width M r v,true)
  else if a = 2 then (M,2*delta L r,width M r v,false)
  else (M,r,v,true)

def requestAt (L M r v J i : ℕ) : Token :=
  if i < 2*J then
    let j := InitSchedule.size (base L r) (J - (i/2+1))
    if i%2 = 0 then levelToken L M j v false else levelToken L M j v true
  else rowToken L r (base L r) v (finishCode L M r v (i-2*J))

def callCode (L M r v J : ℕ) : List Token :=
  (List.range (2*J+4)).map (requestAt L M r v J)

theorem request_shift (L M r v J i : ℕ) :
    requestAt L M r v (J+1) (i+2) = requestAt L M r v J i := by
  unfold requestAt
  simp only [show i+2 < 2*(J+1) ↔ i < 2*J by omega,
    show J+1-((i+2)/2+1) = J-(i/2+1) by omega,
    show (i+2)%2 = i%2 by omega,show i+2-2*(J+1) = i-2*J by omega]

theorem callCode_succ (L M r v J : ℕ) :
    callCode L M r v (J+1) =
      let j := InitSchedule.size (base L r) J
      levelToken L M j v false :: levelToken L M j v true :: callCode L M r v J := by
  have h₀ : requestAt L M r v (J+1) 0 =
      levelToken L M (InitSchedule.size (base L r) J) v false := by
    rw [requestAt,if_pos (by omega)]
    simp
  have h₁ : requestAt L M r v (J+1) 1 =
      levelToken L M (InitSchedule.size (base L r) J) v true := by
    rw [requestAt,if_pos (by omega)]
    simp
  have hs : (requestAt L M r v (J+1) ∘ Nat.succ ∘ Nat.succ) = requestAt L M r v J :=
    funext (request_shift L M r v J)
  rw [callCode,show 2*(J+1)+4 = 2*J+4+1+1 by omega,List.range_succ_eq_map,
    List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,h₀,Nat.succ_eq_add_one,
    Nat.zero_add,h₁,hs,callCode]

theorem callCode_zero (L M r v : ℕ) :
    (callCode L M r v 0).map decode =
      (changes L M r (base L r) v).reverse.map (undo L r v) := by
  have h (a : ℕ) : decode (requestAt L M r v 0 a) =
      decode (rowToken L r (base L r) v (finishCode L M r v a)) := by
    simp [requestAt]
  rw [callCode, List.map_map]
  change [decode (requestAt L M r v 0 0),decode (requestAt L M r v 0 1),
    decode (requestAt L M r v 0 2),decode (requestAt L M r v 0 3)] = _
  rw [h,h,h,h]
  simp [finishCode,decode,rowToken,undo,changes,RowRecursionPrice.deformation]

theorem callCode_eq (L M r v J : ℕ) :
    (callCode L M r v J).map decode = calls L M r v J := by
  induction J with
  | zero => exact callCode_zero L M r v
  | succ J ih =>
    rw [callCode_succ]
    simp only [List.map_cons,decode_high,decode_low,ih,calls,loop,List.cons_append]

theorem callCode_length (L M r v J : ℕ) :
    (callCode L M r v J).length = 2*J+4 := by
  simp [callCode]

theorem request_eq (L M r v J i : ℕ) (hi : i < 2*J+4) :
    (calls L M r v J)[i]? = some (decode (requestAt L M r v J i)) := by
  rw [← callCode_eq,callCode,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa),List.getElem_range]
  rfl

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Probe TM
section

/-! # Definition 2.1 for reversible, relocatable predicate probes -/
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {s n' N' a' W : ℕ → ℕ} {T : ∀ q, Circuit (n' q+(1+a' q))}

theorem uniform_probed (hT : Uniform parameters (fun q => n' q+(1+a' q)) T)
    (hs : Fast s) (hn : Fast n') (hN : Fast N') (hW : Fast W)
    (h : ∀ q, s q+n' q ≤ N' q) (hw : ∀ q, N' q+3+(1+a' q) ≤ W q) :
    Uniform parameters W (fun q => place (probeLayout (h q) (hw q)) (T q)) := by
  have hx := binary_k T
  have ht := (fast_unsigned.comp hW).apply (u:=Prod.fst) hx
  have hp := (hs.pair (hn.pair hN)).apply (u:=Prod.fst) hx
  exact uniform_place (u:=W) (a:=fun q => W q - (n' q+(1+a' q))) hT
    (fun q => probeLayout (h q) (hw q)) (fun q => (s q,n' q,N' q))
    probeAddress probeAddress_fast (fun _ _ => probe_val _ _ _) ht hp

theorem uniform_probe (hT : Uniform parameters (fun q => n' q+(1+a' q)) T)
    (hs : Fast s) (hn : Fast n') (hN : Fast N') (hW : Fast W)
    (h : ∀ q, s q+n' q ≤ N' q) (hw : ∀ q, N' q+3+(1+a' q) ≤ W q)
    (r : ∀ q, Fin (W q)) (hr : ∀ q, N' q ≤ (r q).val ∧ (r q).val < N' q+3)
    (hf : Fast (fun q => (r q).val)) :
    Uniform parameters W (fun q => probe (h q) (hw q) (r q) (hr q) (T q)) := by
  have hi : Fast (fun q => (probeLayout (h q) (hw q) (.inl (wire (n' q) (a' q)))).val) := by
    simp only [probe_flag]
    exact nplus hN (fast_const 3)
  exact uniform_copyBack (uniform_probed hT hs hn hN hW h hw) hW hi hf
    (fun q => probe_fresh (h q) (hw q) (hr q) (wire _ _))

end FourierSchur.SmallUniform

end
end
