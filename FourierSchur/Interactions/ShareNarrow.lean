import FourierSchur.Interactions.SharePulse
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Interactions.LayoutReady
import FourierSchur.Interactions.PriceChecked
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Interactions.SharedLayers
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.CircuitPrimitives.CFourBlocks
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Hecke.InitialState
import FourierSchur.RepresentationTheory.YoungClassification

-- Interaction Layer Share Narrow
section

/-! A width-promised two-zone interaction at all lengths. Each branch has
its own signed time. The bound is on Schur width alone, so capacity may
exceed D. Spectator bits and the length-zero coefficient are preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical
open QueryNarrow (Both Supported original)
open QuerySegmentsRotation (source)
open QuerySegmentsBank (Bank)
open InteractionLayerEvolve (Chart)
open InteractionLayerPrice (Paid peak)
open ElementaryFixed (quant W)
variable {M d w D p G R : ℕ} {X : Type} {x : FullFamily M d X}
  {lib : Library} {δ : ℝ}

def narrow (w : ℕ) (x : FullFamily M d X) := ∀ k i, Both w (x k i)

theorem valid (hd : 1 ≤ d) (hw : w ≤ D) (hx : narrow w x)
    (z : X × Positive M) (t : W p) (b : Bool) :
    fits D (left (masked t b z.2.val)) (joined hd x z) ∧
    fits D (right (masked t b z.2.val)) (joined hd x z) := by
  let k := z.2.val
  rw [joined_eq]
  constructor
  · obtain ⟨v,hv,he⟩ := hx z.2 z.1 false
    rw [← he]
    exact Chart.fits _ (source k.val) (side hd k (side_left k t b))
      (fun i => BlockWidth.width_mono (hv i) hw)
  · obtain ⟨v,hv,he⟩ := hx z.2 z.1 true
    rw [← he]
    exact Chart.fits _ (source k.val) (side hd k (side_right k t b))
      (fun i => BlockWidth.width_mono (hv i) hw)

def vary (D : ℕ) (s : Clock M → ℝ) (x : FullFamily M d X) : FullFamily M d X :=
  fun k => across D (s k.val) x k

theorem narrow_plan (hd : 1 ≤ d) (hm : 0 < M) (hw : w ≤ D)
    (p : ℕ) (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) (hx : narrow w x) :
    InteractionLayerPrice.Plan p M d D (timeCost M d p)
      (stacked hd x) (stacked hd (vary D s x)) := by
  refine paired hd hm (clocks (fun k => -s k) (fun _ => true) p)
    (fun k => -s k) (fun k => by rw [abs_neg]; exact hs k) (fun _ => rfl)
    (fun z => valid hd hw hx z _ _) ?_
  intro z
  exact window_action hd p D (s z.2.val) x z

def ordinary (M d p G : ℕ) :=
  gateCost M (timeCost M d p) + gateCost M (timeCost M d p) + capBill M*G

theorem vary_paid (hb : Bank lib p M d D G R δ) (hw : w ≤ D)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) (hx : narrow w x)
    (a : X → ℂ) (hn : ∀ i, ‖collect a (stacked hb.letters x) i‖ ≤ 1) :
    Paid lib (collect a (stacked hb.letters x)) (collect a (stacked hb.letters (vary D s x)))
      (ordinary M d p G) (capBill M*G) (peak M D G) (accuracy p M d D δ) := by
  have h := (Path.layout hb.sites (narrow_plan hb.letters hb.sites hw p s hs hx)).paid hb a hn
  rw [zero_add] at h
  exact h

theorem supported_pulse (hb : Bank lib p M d D G R δ) (hw : w ≤ D)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1)
    (hx : ∀ k i, Supported w (x k i))
    (a : X → ℂ) (hn : ∀ i, ‖collect a (stacked hb.letters x) i‖ ≤ 1) :
    Close (collect a (stacked hb.letters x)) (collect a (stacked hb.letters (vary D s x)))
      (ordinary M d p G + capBill M*G*R) (accuracy p M d D δ) :=
  (vary_paid hb hw s hs (fun k i => original (hx k i)) a hn).close hb.prices

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Link Cost
section

/-! Loading and erasing a pair of timing words has linear cost in the
size of the classical table. The word width contributes separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open BitCircuit
open QueryPulseThreshold (base digits threshold)
open QueryCapacityPack (Seq)
open ElementaryFixed (W)
variable {M d p L t n r a : ℕ} {A : ℝ}

theorem pair_width (hL : 4 ≤ L) (ht : 2 ≤ t) (hp : p ≤ L^t) :
    width (Fin 1 → Bool → W p) ≤ 5*L^t := by
  have hl : 16 ≤ L^t := (show 16 ≤ L^2 from Nat.pow_le_pow_left hL 2).trans
    (Nat.pow_le_pow_right (by omega) ht)
  simp only [width_function,Fintype.card_fin,Fintype.card_bool,W,width_bitvec]
  omega

theorem tagged_width (hL : 4 ≤ L) (ht : 2 ≤ t) (hp : p ≤ L^t)
    (hn : n ≤ L^t) (hM : 0 < M) : tagBits n p 1 ≤ M*L^(t+2) := by
  have hu := pair_width hL ht hp
  have he : 16 ≤ L^2 := Nat.pow_le_pow_left hL 2
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ hM)
  rw [pow_add]
  exact (show tagBits n p 1 ≤ L^t * 16 by unfold tagBits; omega).trans
    (Nat.mul_le_mul_left _ he)

theorem current_price (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hn : n ≤ L^t) (ha : a ≤ M*L^t) :
    currentFee M d a n p ≤ M * L^(2*t+7) := by
  have hl := (base hL).1
  have hl' : 16 ≤ L^t := (show 16 ≤ L^2 from Nat.pow_le_pow_left hl 2).trans
    (Nat.pow_le_pow_right (by omega) ht)
  have hb := pair_width hl ht hp
  let B := M*L^(2*t)
  have hm : M*L^t ≤ B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have he : L^t ≤ B := (Nat.le_mul_of_pos_left _ hM).trans hm
  have hs : width (Seq (2*M) d) ≤ 2*B := by
    change width (Fin (2*M) → Fin d) ≤ 2*B
    rw [width_function,Fintype.card_fin,mul_assoc]
    have h := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left M ((Nat.le_add_right _ 1).trans
      (h.trans (Nat.pow_le_pow_right (by omega) ht)))).trans hm)
  have hf : lookupFee a n (width (Fin 1 → Bool → W p)) ≤ 2+25*B := by
    unfold lookupFee
    apply Nat.add_le_add_left
    calc
      _ ≤ M*L^t * (25*L^t) := Nat.mul_le_mul ha (by omega)
      _ = 25*B := by unfold B; rw [mul_comm 2 t,pow_mul]; ring
  have hu : B * 16384 ≤ M * L^(2*t+7) := by
    rw [pow_add,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 7)
  unfold currentFee tagFee
  omega

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Circuit
section

/-! The actual key, bucket, clock, and inverse circuits on the cut.
Only geometric and sector hypotheses are needed at this interface. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open QueryCutLevelRows (Cuts)
open PrefixCoordinates (Sites)
open InteractionLayerWire (enc raw mid target)
open InteractionLayerRoute (forwardFee)
open InteractionLayerUnpack (fee)

variable {J X : Type} {M d w D n p : ℕ}
  {rs : QueryKey.Layer (Sites M) d} {τ : J → Bits n}

def cost (p n b : ℕ) (rs : QueryKey.Layer (Sites M) d) :=
  cutFee p M d n b (sizes rs) (forwardFee p M d (depth rs) (sizes rs)) (fee M d (sizes rs))

theorem write (hr : Cuts rs) (t : J → ℝ) (hc : Clocked τ p t) :
    From (plain d (source M) τ)
      (packed p (source M) rs (depth rs) (sizes rs) τ (signed t))
      (forwardFee p M d (depth rs) (sizes rs)) :=
  InteractionLayerRoute.forward p (source M) (depth_ok hr).2 (static_of_cut hr) hr.1 (size_ok hr)
    (fun i : Index J M d => τ i.1) (fun i => signed t i.1) (fun i => i.2)
    (fun c => (hc c).restrict Prod.fst)

theorem read (p : ℕ) (τ : J → Bits n) (hr : Cuts rs) (hd : 0 < d) (t : J → ℝ) :
    From (packed p (source M) rs (depth rs) (sizes rs) τ (signed t))
      (plain d (source M) τ) (fee M d (sizes rs)) :=
  InteractionLayerUnpack.unpack_from p (fun i : Index J M d => signed t i.1)
    (source M) (fun i => τ i.1) (fun i => i.2) (depth_ok hr).2 (static_of_cut hr)
    hr.1 hd (size_ok hr) size_mem

variable [Fintype J] (b : ℕ) (hτ : Function.Injective τ)
  (hr : Cuts rs) (hd : 0 < d) (hw : w ≤ D) (t : J → ℝ)
  (ht : ∀ j, |t j| ≤ 1) (hc : Clocked τ p t)
  (u : X → J → QueryFlow.Sector (sector (source M) rs w)) (l : Fin 3)

include hr hd hw ht hc
theorem middle_layout :
    QuerySegmentsBank.Layout p M d D b
      (middleFee p M d n b (sizes rs) (forwardFee p M d (depth rs) (sizes rs)) (fee M d (sizes rs)))
      (enc d hτ (raw rs l (input rs u))) (enc d hτ (mid rs D t l (input rs u))) :=
  middle_layout_of_from b hτ (depth_ok hr).2 hr (sizes_card hr) (size_ok hr) size_mem
    hw t ht (write hr t hc) (read p τ hr hd t) u l

theorem cut_layout :
    QuerySegmentsBank.Layout p M d D b (cost p n b rs)
      (enc d hτ (input rs u)) (enc d hτ (target rs D t l (input rs u))) :=
  cut_layout_of_from b hτ (depth_ok hr).2 hr (sizes_card hr) (size_ok hr) size_mem
    hw t ht (write hr t hc) (read p τ hr hd t) u l

end FourierSchur.InteractionLayerLink

end
end

-- Small Convert QFT
section

/-! A concrete fixed-length Fourier circuit in the image-list interface
of the comparison theorem. It acts on all amplitudes with a common phase. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace FourierSchur.SmallConvert
open Model Krovi SchurSlice
variable {n : ℕ} {ε : ℝ}

theorem sixth (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1/10) :
    0 ≤ Real.log (n/(ε/6)) ∧ Real.log (n/(ε/6)) ≤ 2 * Real.log (n/ε) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (6:ℝ) ≤ n/ε := (le_div_iff₀ he).mpr (by linarith)
  have h₁ := Real.log_nonneg (show (1:ℝ) ≤ 6 by norm_num)
  have h₂ := Real.log_le_log (by norm_num) hh
  rw [show n/(ε/6) = 6*((n:ℝ)/ε) by ring,Real.log_mul (by norm_num) (by positivity)]
  constructor <;> linarith

theorem scaled (s : ℕ) (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1/10) :
    Real.log (n/(ε/6))^s ≤ 2^s * Real.log (n/ε)^(s+3) := by
  have h := sixth hn he hu
  have e := pow_le_pow_left₀ h.1 h.2 s
  rw [mul_pow] at e
  exact e.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Krovi.logarithm hn he hu).1 (Nat.le_add_right _ _)) (by positivity))

theorem fixed :
    ∃ C : ℝ, 0 < C ∧ ∃ s : ℕ, ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1/10 →
      ∃ a, ∃ c : Circuit (W n+a), Fourier n a c (ε/6) ∧
        (c.length:ℝ) ≤ C*(n:ℝ)^2*Real.sqrt n * Real.log (n/ε)^s := by
  obtain ⟨A,hA,s,hs⟩ := SmallQFT.circuit_bounds
  have hK := K_pos
  refine ⟨A*2^s+K,by positivity,s+3,?_⟩
  intro n ε hn he hu
  obtain ⟨N,_,c,hc,h⟩ := hs n (ε/6) hn (by positivity) (by linarith)
  obtain ⟨a,d,hd,ed⟩ := physical (by omega) h
  refine ⟨a,d,ed,?_⟩
  have hr : (1:ℝ) ≤ Real.sqrt n :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hl := (Krovi.logarithm hn he hu).1
  have hp := pow_le_pow_right₀ hl (Nat.le_add_left 3 s)
  have hq := scaled s hn he hu
  have hd' := Nat.cast_le (α:=ℝ) |>.mpr hd
  rw [Nat.cast_add] at hd'
  refine hd'.trans ((add_le_add hc (conversion hn he hu)).trans ?_)
  calc
    _ ≤ A*(n:ℝ)^2*Real.sqrt n * (2^s*Real.log (n/ε)^(s+3)) +
        K*(n:ℝ)^2*Real.sqrt n * Real.log (n/ε)^(s+3) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hq (by positivity)
      · exact mul_le_mul (le_mul_of_one_le_right (by positivity) hr) hp
          (pow_nonneg (by linarith) _) (by positivity)
    _ = _ := by ring

end FourierSchur.SmallConvert

end
end

-- Small Uniform Addresses
section

/-! # The complete binary machine for all layer addresses

A single binary natural encodes (n−2,D), where the requested dyadic error
is 2⁻ᴰ. The original input registers are in decreasing order of digit size.
The transition k → k+1 starts after exactly the registers for n down to k+2.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallCycleControl (wires)

def degree (q : ℕ) := q.unpair.1 + 2
def work (q : ℕ) := allot (degree q) q.unpair.2
def timeBits (q : ℕ) := precision (degree q) q.unpair.2
def count (q : ℕ) := q.unpair.1 + 1
def level (q j : ℕ) := min (j+1) (count q)
def prewidth (n h : ℕ) := SmallDigits.size n - SmallDigits.size h
def offset (q j : ℕ) := prewidth (degree q) (level q j+1)

theorem degree_ge (q : ℕ) : 2 ≤ degree q := Nat.le_add_left _ _
theorem level_pos (q j : ℕ) : 0 < level q j := by
  unfold level count
  omega
theorem level_lt (q j : ℕ) : level q j+1 ≤ degree q := by
  have := degree_ge q
  unfold level count
  unfold degree at *
  omega
theorem level_eq {q j : ℕ} (h : j < count q) : level q j = j+1 :=
  min_eq_left h

theorem degree_fast : Fast degree :=
  nat_add.comp (TMPair.unpair.fst.pair (fast_const 2))
theorem count_fast : Fast count := nat_add.comp (TMPair.unpair.fst.pair (fast_const 1))
theorem fast_two {f : ℕ → ℕ → ℕ} {u v : ℕ → ℕ}
    (hf : Fast (fun x : ℕ × ℕ => f x.1 x.2)) (hu : Fast u) (hv : Fast v) :
    Fast (fun x : ℕ => f (u x) (v x)) :=
  hf.comp (hu.pair hv)

theorem work_fast : Fast work := fast_two (f:=allot) allot_fast degree_fast TMPair.unpair.snd
theorem timeBits_fast : Fast timeBits :=
  fast_two (f:=precision) precision_fast degree_fast TMPair.unpair.snd

theorem min_fast : Fast (fun x : ℕ × ℕ => min x.1 x.2) := by
  have he : (fun x : ℕ × ℕ => min x.1 x.2) = (fun x => x.1 - (x.1 - x.2)) := by
    funext x
    omega
  rw [he]
  exact nat_sub.comp ((fast_id (α:=ℕ × ℕ)).fst.pair nat_sub)

theorem prewidth_fast : Fast (fun x : ℕ × ℕ => prewidth x.1 x.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  exact nat_sub.comp ((size_fast.comp h.fst).pair (size_fast.comp h.snd))

theorem make_offset {u v : ℕ × ℕ → ℕ} (h : Fast u) (g : Fast v) :
    Fast (fun x => prewidth (u x) (v x+1)) :=
  prewidth_fast.comp (h.pair (nat_add.comp (g.pair (fast_const 1))))

theorem level_base_fast {f : ℕ → ℕ} (h : Fast f) :
    Fast (fun x : ℕ × ℕ => min (x.2+1) (f x.1)) := by
  have g := fast_id (α:=ℕ × ℕ)
  exact min_fast.comp ((nat_add.comp (g.snd.pair (fast_const 1))).pair (h.comp g.fst))

theorem level_pair_fast : Fast (fun x : ℕ × ℕ => level x.1 x.2) :=
  level_base_fast count_fast

theorem level_fast : Fast (fun z : ℕ => level z.unpair.1 z.unpair.2) :=
  level_pair_fast.comp TMPair.unpair

theorem offset_pair_fast : Fast (fun x : ℕ × ℕ => offset x.1 x.2) :=
  make_offset (u:=fun x => degree x.1) (v:=fun x => level x.1 x.2)
    (degree_fast.comp (fast_id (α:=ℕ × ℕ)).fst) level_pair_fast

theorem offset_fast : Fast (fun z : ℕ => offset z.unpair.1 z.unpair.2) :=
  offset_pair_fast.comp TMPair.unpair

theorem prewidth_step {h n : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    prewidth (n+1) h = registers n + prewidth n h := by
  have hsize : SmallDigits.size h ≤ SmallDigits.size n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      cases i with
      | zero => omega
      | succ j => rw [SmallDigits.size]; exact ih.trans (Nat.le_add_left _ _)
  cases n with
  | zero => omega
  | succ k =>
    unfold prewidth
    rw [SmallDigits.size,Nat.add_sub_assoc hsize]

theorem space_prefix {h n : ℕ} (p : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) :
    prewidth n h + SmallDigits.space p p h ≤ SmallDigits.space p p n := by
  induction n, hn using Nat.le_induction with
  | base => simp [prewidth]
  | succ i hi ih =>
    rw [prewidth_step hh hi,Nat.add_assoc]
    cases i with
    | zero => omega
    | succ i =>
      rw [SmallDigits.space]
      exact (Nat.add_le_add_left ih _).trans (le_max_left _ _)

theorem fits_level {k n : ℕ} (D : ℕ) (hk : 0 < k) (hn : k+1 ≤ n) :
    let p := precision n D
    prewidth n (k+1) + SmallGrowth.spaceLayer k p p ≤ allot n D := by
  let p := precision n D
  have ht := space_prefix p (h:=k+1) (by omega) hn
  have hu := (room n D (by omega)).1
  have he : SmallGrowth.spaceLayer k p p ≤ SmallDigits.space p p (k+1) := by
    cases k with
    | zero => omega
    | succ j => rw [SmallDigits.space]; exact le_max_right _ _
  exact (Nat.add_le_add_left he _).trans (ht.trans hu)

theorem fits_wires {k n : ℕ} (D : ℕ) (hk : 0 < k) (hn : k+1 ≤ n) :
    prewidth n (k+1) + wires k ≤ allot n D := by
  have hs := SmallGrowth.stage hk _ (precision n D) (SmallDigits.addresses hn D)
  obtain ⟨_,hy,_⟩ := hs
  exact (Nat.add_le_add_left hy _).trans (fits_level D hk hn)

theorem fits_offset (q j : ℕ) : offset q j + wires (level q j) ≤ work q :=
  fits_wires q.unpair.2 (level_pos q j) (level_lt q j)

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Cost
section

/-! Direct cost of the assembled halving. The sum over basis changes is
taken with multiplicities over the same list as the tensor ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width changes rows)
open InitSchedule (size)
open InitCapacity (factor)
variable {L M r v J b : ℕ} {A B : ℝ}

theorem loop_sum (L M r v J : ℕ) (G : Call → ℝ) :
    ((loop L M r v J).map G).sum =
      ∑ i ∈ Finset.range J, (top L M r v G i + bottom L M r v G i) := by
  induction J with
  | zero => simp [loop]
  | succ i ih =>
    simp only [loop,List.map_cons,List.sum_cons,ih,Finset.sum_range_succ,top,bottom]
    ring

def overhead (L M : ℕ) (A B K C : ℝ) (e c : ℕ) :=
  3*10^53*M*(factor A B * L)^20 + 22*|K| *M*(L:ℝ)^e +
    22*|C| *M*(L:ℝ)^c + 4035000000*(2*|B|+3)^3*M*(L:ℝ)^3

theorem ordinary (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L) (he : size (base L r) J + M ≤ 2^b)
    (G : Call → ℝ) (g g' K C : ℝ) (e c : ℕ) :
    cost L M r v J b A B G g g' K C e c ≤
      22*((calls L M r v J).map (fun z => |G z|)).sum + 66*(g+g') + overhead L M A B K C e c := by
  obtain ⟨_,_,hr,hm,_,_,hd,_⟩ := data h
  have hs := h.site
  have ht := RowHalving.base_le (base L r) J
  have hp : M+1 ≤ 2^b := by unfold base at ht; unfold base at he; omega
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) h.scale
  obtain ⟨_,_,_,_,hn,hx,_⟩ := areas h
  let d := 2*delta L r
  let w := width M r v
  let p := endCost L r v G M
  have hrow := RowRecursion.ordinary hl (terminal_scale h ha).1 (by omega : 1 ≤ M)
    (show d*w ≤ M from hn) (by unfold d; omega : d+delta L r ≤ 2*M)
    (p r v false) (p d w true) (p (height L r) w false) (p (base L r) v true)
    (3*g+K*rect L M r v*(L:ℝ)^e) g' C c
  have hk : K*rect L M r v*(L:ℝ)^e ≤ |K| *M*(L:ℝ)^e :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hx) (by positivity) (abs_nonneg _))
      (by positivity)
  have hz (x : ℝ) : x ≤ 22*|x| := by linarith [le_abs_self x, abs_nonneg x]
  have hloop : ((loop L M r v J).map G).sum ≤
      22*((loop L M r v J).map (fun z => |G z|)).sum := by
    rw [loop_sum,loop_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_add]
    exact add_le_add (hz _) (hz _)
  have hh : rows L r (base L r) = height L r := by
    rw [(cut h).2.2.1]; unfold height; omega
  unfold cost overhead
  apply (RowHalving.extra (by omega : 1 ≤ M) hs hp hj hw _ _ _).trans
  rw [calls,List.map_append,List.sum_append,← loop_sum,changes,hh]
  change endPrice L M r v G g g' K C e c + _ + _ ≤
    22*(_ + (|p (base L r) v true| + (|p (height L r) w false| +
      (|p d w true| + (|p r v false| + 0))))) + _ + _
  unfold endPrice
  linarith only [hrow,hloop,hk,hz (p r v false),le_abs_self (p d w true),
    le_abs_self (p (height L r) w false),le_abs_self (p (base L r) v true)]

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Port
section

/-! The two actual subspace implementations needed by the halving loop.
The underlying gate lists are retained when specializing and reversing
the implementations on a superposition of all lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.RowHalvingScale
open Model NandCompiler RectShift QueryPhysical RowHalving
open CutWidthProjection (Inputs)
open AppendInsert (Source restrict)
open AppendPort (lower label column)
open HalfPhysical (state)
open InitLaunch (Domain)
open RectRegisters (A)
variable {M r d h v : ℕ} {g δ t : ℝ} {lib : Library} {l : List ℕ}

def Shift (lib : Library) (M d v : ℕ) (hd : 1 ≤ d) (t g δ : ℝ) (l : List ℕ) : Prop :=
  TracedMove lib (fun q : Inputs M d v => RectEncoder.output hd (label q)) (column hd t) g δ l

def Extend (lib : Library) (M r d h w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+h)) (g δ : ℝ) (l : List ℕ) : Prop :=
  TracedMove lib (fun q : Source M r d h w =>
    front (lower r d h q) (RectEncoder.output hu (label (restrict r d h q))))
    (fun q => RectEncoder.output hs (label q)) g δ l

theorem transform (hd : 2 ≤ d) (hr : r ≤ d)
    (hc : Shift lib M d v (by omega) t g δ l) :
    Trace lib (fun x : Domain M r v => state hd hr 1 x) (state hd hr t) g δ l := by
  obtain ⟨N,hn,hm,c,f,hf,hb,he⟩ := hc.circuit
  refine ⟨N,hn,hm,c,f,hf,hb,?_⟩
  intro x
  have e := he (liftLabel (M:=M) (v:=v) hr) (amplitude x)
  rw [← state_one hd hr x,← state_columns hd hr t x,state_norm hd hr zero_lt_one,mul_one] at e
  exact e

theorem readout (hd : 2 ≤ r+d) (hs : 2 ≤ r+(d+h))
    (he : Extend lib M r d h v (by omega) (by omega) g δ l) :
    Trace lib (fun x : Domain M (r+d) v => state hs (by omega) 1 x)
      (permutation hd) (g + prefixPrice M (r+d)) δ l.reverse := by
  let n := A M (r+d) + A M (r+d)
  let t := BitCircuit.width (AppendInsert.Bus M)
  have ext : Trace lib (fun x : Domain M (r+d) v => front (zeros t) (permutation hd x))
      (fun x => state hs (by omega) 1 x) g δ l := by
    obtain ⟨N,hn,hm,c,f,hf,hb,e⟩ := he.circuit
    refine ⟨N,hn,hm,c,f,hf,hb,?_⟩
    intro x
    have eq := e (AppendPort.weaken r d h) (amplitude x)
    rw [empty_source hd h x,extended hd hs x] at eq
    have norm : ‖front (zeros t) (permutation hd x)‖ = 1 := by
      rw [front,LinearIsometry.norm_map,target_norm]
    rw [norm,mul_one] at eq
    exact eq
  have pad := ((add_prefix n t).reindex (fun x : Domain M (r+d) v => permutation hd x)).close.routed
  have step := ext.symm.trans (Trace.local_gates lib pad.symm)
  rw [List.append_nil,add_zero] at step
  exact step

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Next Band
section

/-! The complete cuts of the prescribed site tree. The order of the two
children matters. Every pair of live children occurs for each active
alphabet interval at the corresponding depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.InteractionLayerNext.BandTree
open Finset TwistTree QueryCutLevel
open QuerySegmentsAncestry (Path Timed)
open QuerySegmentsLayer (Full)
open QuerySegmentsRows (cut)
open InteractionLayerLedger.Comb (tree Run Turn Band)
open InteractionLayerShare (FullFamily stacked)

section
variable {S : Type} [DecidableEq S] {s : Site S} {m i d : ℕ} {xs : Row S d}
  {A B : Finset S}

/-- Ordered children of a common parent at exactly the specified depth. -/
def Sibling : Site S → ℕ → Finset S → Finset S → Prop
  | .empty, _, _, _ | .leaf _, _, _, _ => False
  | .node l r, 0, A, B => A = l.support ∧ B = r.support
  | .node l r, n+1, A, B => Sibling l n A B ∨ Sibling r n A B

theorem Sibling.ancestry (h : Sibling s i A B) :
    QuerySegmentsAncestry.At s i A ∧ QuerySegmentsAncestry.At s i B := by
  induction s generalizing i with
  | empty | leaf => simp [Sibling] at h
  | node l r il ir =>
    cases i with
    | zero => exact ⟨Or.inl h.1,Or.inr h.2⟩
    | succ n =>
      rcases h with h|h
      · exact ⟨Or.inl (il h).1,Or.inl (il h).2⟩
      · exact ⟨Or.inr (ir h).1,Or.inr (ir h).2⟩

structure Complete (s : Site S) (m i : ℕ) (xs : Row S d) : Prop where
  level : Level (i%m) xs
  pairs : ∀ z ∈ xs, Sibling s (i/m) z.1.A z.1.B
  cover : ∀ {A B}, Sibling s (i/m) A B → A.Nonempty → B.Nonempty →
    ∀ j : Fin d, 2 ≤ (QueryKey.interval (i%m) j).card →
      ∃ z ∈ xs, z.1.A = A ∧ z.1.B = B ∧ j ∈ z.1.I

theorem Complete.timed (h : Complete s m i xs) : Timed s m i xs :=
  ⟨h.level,fun z hz => (h.pairs z hz).ancestry⟩

/-- The two child sets and the active alphabet cell determine membership
without reference to an independently supplied list of masks. -/
theorem Complete.cell (h : Complete s m i xs) (hA : A.Nonempty) (hB : B.Nonempty)
    (j : Fin d) :
    (∃ z ∈ xs, z.1.A = A ∧ z.1.B = B ∧ j ∈ z.1.I) ↔
      Sibling s (i/m) A B ∧ 2 ≤ (QueryKey.interval (i%m) j).card := by
  constructor
  · rintro ⟨z,hz,rfl,rfl,hj⟩
    obtain ⟨h₂,he⟩ := h.level.cells z hz
    rw [he j hj] at h₂
    exact ⟨h.pairs z hz,h₂⟩
  · exact fun h' => h.cover h'.1 hA hB j h'.2

end

open scoped Classical
variable {M d D k w m : ℕ} {X : Type}

/-- A cut records the actual depth and full sibling coverage. -/
def Cut (D w m i : ℕ) (j : Fin 3) (x y : X → Full k d) :=
  ∃ xs, QueryCutLevelRows.Cuts xs ∧ i < (Nat.clog 2 k+2)*Nat.clog 2 d ∧
    Complete (tree k) (Nat.clog 2 d) i xs ∧ Run w m (cut D xs) j x y

def Slot (D w m : ℕ) (b : Band M d) (x y : X → Full k d) :=
  x = y ∨ Nat.clog 2 k = b.1.val ∧
  match b.2 with
  | .inl (side,e,j) => Turn D w m side e.val j.val x y
  | .inr (i,j) => Cut D w m i.val j x y

def Bus (p D w m M d g : ℕ) (X : Type) (hd : 1 ≤ d) :=
  ∀ b : Band M d, ∀ x y : FullFamily M d X, (∀ k, Slot D w m b (x k) (y k)) →
    InteractionLayerPrice.Plan p M d D g (stacked hd x) (stacked hd y)

theorem Cut.forget {i : ℕ} {j : Fin 3} {x y : X → Full k d}
    (h : Cut D w m i j x y) : InteractionLayerLedger.Comb.Cut D w m i j x y := by
  obtain ⟨xs,hc,hi,hs,hr⟩ := h
  exact ⟨xs,hc,hi,hs.timed,hr⟩

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Interaction Layer Width Packet
section

/-! Load signed clock and both scan keys on the actual pair of padded
words, preserving coherence between different word lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open RoutingCircuit BitCircuit PrefixCoordinates QueryPhysical
open InteractionLayerShare (Clock fetch fetchFee FullFamily Positive stacked fullBox)
open InteractionLayerLength (Block port)
open ElementaryFixed (W quant)
open NandCompiler (ket)
open AlphabetMask (Pair)
variable {M n p d : ℕ} {X : Type} (e : Fin (2*M) ≃ Sites M)
  (t : ℕ) (b : Bool) (i : Fin (n+1))
  (enabled : Clock M → Bool) (s : Clock M → ℝ)

abbrev size (M n : ℕ) := width (Fin (2^n+2*M))
abbrev Header (p M n : ℕ) := W p × QueryScan.Input (2*M) (size M n)

def header (p : ℕ) (k : Clock M) : Header p M n :=
  (quant p (s k), readKeys e t b i (enabled k) k)

def headerCost (p M n : ℕ) :=
  (0 + fetchFee M (width (W p × Bool))) + (0 + keyFee M (2*M) (size M n))

theorem header_from (p : ℕ) :
    From (fun k : Clock M => k) (header e t b i enabled s p) (headerCost p M n) := by
  let q := fun k : Clock M => (quant p (s k),enabled k)
  let a := fun k : Clock M => (k,q k)
  have h := From.self a
  exact ((From.self (fun k : Clock M => k)).pair (fetch q)).trans
    (h.snd.fst.pair (read_cost e h.fst h.snd.snd t b i))

abbrev Port (M d : ℕ) := (Clock M × Tableaux.Word M d) × (Clock M × Tableaux.Word M d)

def loadFee (p M n d : ℕ) :=
  192*((0+(0+headerCost p M n))+0)+3*(width (Port M d)+width (Port M d × Header p M n))

def loaded (p : ℕ) (hd : 1 ≤ d) (r : Block M d) :=
  (port hd r.1 r.2,header e t b i enabled s p r.1)

theorem load (p : ℕ) (hd : 1 ≤ d) :
    Reach (fun r : Block M d => ket (code (port hd r.1 r.2)))
      (fun r => ket (code (loaded e t b i enabled s p hd r))) (loadFee p M n d) := by
  let x := fun r : Block M d => port hd r.1 r.2
  have h := From.self x
  have hf := h.pair (h.fst.fst.trans
    ((header_from e t b i enabled s p).restrict (fun r : Block M d => r.1)))
  exact Reach.of_from hf (From.self (loaded e t b i enabled s p hd)).fst

def prepared (p : ℕ) (hd : 1 ≤ d) (v : FullFamily M d X) (z : X × Positive M) :=
  ∑ u : Pair z.2.val.val d, v z.2 z.1 ((β z.2.val.val d).symm u) •
    ket (code (loaded e t b i enabled s p hd ⟨z.2.val,u⟩))

theorem prepare (p : ℕ) (hd : 1 ≤ d) (v : FullFamily M d X) :
    Reach (stacked hd v) (prepared e t b i enabled s p hd v) (loadFee p M n d) := by
  obtain ⟨N,hx,hy,h₁,h₂,u,hu,he⟩ := load e t b i enabled s p hd
  refine ⟨N,hx,hy,h₁,h₂,u,hu,?_⟩
  intro z
  rw [prepared,stacked,fullBox]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (he ⟨z.2.val,j⟩)

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Panel Min
section

/-! The first physical wire of every live dyadic parent is independent
of the truncation of its last cell. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open Finset TwistTree
open InteractionLayerShare (Clock grow addSites ordering)
open PrefixCoordinates (Sites)
open QueryKey (index)
variable {M e i : ℕ} {b : Bool} {m : Clock M} {s t : Site (Sites m.val)}

theorem index_val {U : Finset (Sites M)} {j : ℕ}
    (h : ∃ x ∈ U, ((ordering M).symm x).val = j)
    (hc : ∀ x ∈ U, j ≤ ((ordering M).symm x).val) :
    (index (ordering M) U).val = j := by
  obtain ⟨x,hx,rfl⟩ := h
  have hu : U.Nonempty := ⟨x,hx⟩
  rw [index,dif_pos hu]
  apply Nat.le_antisymm
  · exact Fin.le_def.mp (min'_le (U.image (ordering M).symm) ((ordering M).symm x) (mem_image.mpr ⟨x,hx,rfl⟩))
  · obtain ⟨y,hy,he⟩ := mem_image.mp (min'_mem (U.image (ordering M).symm) (hu.image _))
    exact (hc y hy).trans_eq (congrArg Fin.val he)

def offset (M : ℕ) (b : Bool) (i : ℕ) := if b then M+i else i

theorem first_cell (h : Cell b e i s) (hi : i*2^e < m.val) :
    ∃ x ∈ addSites m s.support, ((ordering M).symm x).val = offset M b (i*2^e) := by
  let x : Sites m.val := (b,⟨i*2^e,hi⟩)
  have hx : x ∈ s.support := (h x).mpr ⟨rfl,Nat.mul_div_cancel i (by positivity)⟩
  exact ⟨grow m x,mem_map.mpr ⟨x,hx,rfl⟩,position _⟩

theorem before_cell (h : Cell b e i s) {x : Sites M} (hx : x ∈ addSites m s.support) :
    offset M b (i*2^e) ≤ ((ordering M).symm x).val := by
  have hu := (widen_cell h x).mp hx
  have hk : i*2^e ≤ x.2.val := by
    rw [← hu.2.2]
    exact Nat.div_mul_le_self _ _
  rw [position,hu.2.1]
  cases b <;> simp [offset,hk]

theorem pair_min (hs : Cell b e (2*i) s) (ht : Cell b e (2*i+1) t)
    (hi : (2*i+1)*2^e < m.val) :
    (index (ordering M) (addSites m (s.support ∪ t.support))).val =
      offset M b (2*i*2^e) := by
  have hh := Nat.mul_le_mul_right (2^e) (Nat.le_succ (2*i))
  obtain ⟨x,hx,hv⟩ := first_cell hs (hh.trans_lt hi)
  rw [addSites,map_union]
  refine index_val ⟨x,mem_union_left _ hx,hv⟩ ?_
  intro y hy
  rcases mem_union.mp hy with hl | hr
  · exact before_cell hs hl
  · refine le_trans ?_ (before_cell ht hr)
    cases b <;> simp [offset,hh]

theorem has_tone (hs : Cell b e i s) (hi : i*2^e < m.val) :
    decide (∃ x ∈ s.support, x.1 = true) = b := by
  have h : (∃ x ∈ s.support, x.1 = true) ↔ b = true := by
    constructor
    · rintro ⟨x,hx,hb⟩
      exact ((hs x).mp hx).1.symm.trans hb
    · intro hu
      exact ⟨(b,⟨i*2^e,hi⟩),(hs _).mpr ⟨rfl,Nat.mul_div_cancel i (by positivity)⟩,hu⟩
  simp [h]

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Share Band
section

/-! The exact signed clock and masks of a dyadic turn. Idle branches
are implemented by a genuinely empty list of rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full Layer)
open QueryCapacity (Row zone requests)
open QueryPhysical (Schedule)
open PrefixCoordinates (Sites)
open InteractionLayerLedger.Comb (Turn turnAt Dyadic)
open InteractionLayerAddress (left right)
open InteractionLayerRoute (total)
open Model (Bits)
open ElementaryFixed (val W)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M k d w D m n e j : ℕ} {b : Bool} {X : Type}

def still (k d : ℕ) : Rotation k d where
  q := 0
  side := false
  P := Fin.elim0
  Q := Fin.elim0
  t := 0
  ht := by simp
  pulse := ⟨fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  zone := fun i => Fin.elim0 i

def active (D d : ℕ) (z : Row (Sites k)) (hl : z.n ≤ 2^Nat.clog 2 k)
    (hz : z.Valid (zone k z.b)) (i : Fin (Nat.clog 2 k+1)) (t : W m)
    (ht : |val t| ≤ 1) : Rotation k d :=
  let hr := InteractionLayerAddress.realize (source k) Prod.fst ((D:ℝ):ℂ)⁻¹ d hl hz.1 hz.2.1 hz.2.2 i
  ⟨_,z.b,left hl z.A z.B i,right hl z.A z.B i,-val t,by rw [abs_neg]; exact ht,hr.1,hr.2.1⟩

def Match (D m n : ℕ) (b : Bool) (e j : ℕ) (r : Rotation k d) :=
  r = still k d ∨ Nat.clog 2 k = n ∧
    ∃ (z : Row (Sites k)) (hl : z.n ≤ 2^Nat.clog 2 k) (hz : z.Valid (zone k z.b))
      (i : Fin (Nat.clog 2 k+1)) (t : W m) (ht : |val t| ≤ 1),
      z.b = b ∧ Dyadic z e ∧ i.val = j ∧ r = active D d z hl hz i t ht

theorem extract {x y : X → Full k d}
    (hx : x = y ∨ Nat.clog 2 k = n ∧ Turn D w m b e j x y) :
    ∃ r : Rotation k d, Match D m n b e j r ∧
      (∀ i, Eligible w k d r.q r.side (x i)) ∧
      ∀ i, y i = total r.P r.Q d D r.t (x i) := by
  rcases hx with he|⟨hn,z,_,hl,hz,hb,he,i,hj,hi,ha,t,ht,u,hx,hy⟩
  · subst y
    exact ⟨still k d,Or.inl rfl,fun _ => Or.inl rfl,
      fun i => by simp [still,total,QueryPrecision.evolution,ModeDecomposition.rotation,NormedSpace.exp_zero]⟩
  refine ⟨active D d z hl hz i t ht,
    Or.inr ⟨hn,z,hl,hz,i,t,ht,hb,he,hj,rfl⟩,?_,?_⟩
  · intro a
    rw [hx]
    exact Or.inr ⟨u a,rfl⟩
  intro a
  rw [hx,hy]
  let L : Layer Unit k d w m :=
    ⟨turnAt D d z hl,fun _ => 1,fun _ => one_mem _,hi,ha,fun _ => []⟩
  have h := InteractionLayerWire.ambient L i (val t) (u a)
  have hgen : InteractionLayerWire.operator L i =
      ((D:ℝ):ℂ)⁻¹ • ∑ l, MixedConnection.coupling Prod.fst
        (left hl z.A z.B i l) (right hl z.A z.B i l) (Finset.univ : Finset (Fin d)) :=
    (InteractionLayerAddress.realize (source k) Prod.fst ((D:ℝ):ℂ)⁻¹ d hl hz.1 hz.2.1 hz.2.2 i).2.2
  rw [hgen,InteractionLayerWire.scaled] at h
  exact h

theorem turn_bank {a : ℕ} (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    {x y : FullFamily M d X} (tag : X × Positive M → Bits a)
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Turn D w m b e j (x k) (y k)) :
    ∃ r : Roster M d, (∀ k, Match D m n b e j (r k)) ∧
      Schedule p D (requests M {d}) (rotFrame p hd r tag x) (rotFrame p hd r tag y) := by
  choose r hr hv hy using fun k => extract (h k)
  have he : y = rotate D r x := funext fun k => funext (hy k)
  rw [he]
  exact ⟨r,hr,short_rotations p hd hD hw r tag hv⟩

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Common Phase Bits
section

/-! Compute the arm bits once on the length register, apply all
controlled alphabet phases and undo the arm computation. The input
letters occupy the two original padded words throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerCommonPhase
open RoutingCircuit BitCircuit
open NandCompiler (ket)
open QueryKey (Reg bits registers registers_cost half_cost stageFee tableFee)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open InteractionLayerWire (flagAt phaseRate phaseFee phase_bit product phase_apply field site)
open InteractionLayerLength (port)
open InteractionLayerShare (Positive FullFamily stacked fullBox widened ordering combined order_bits
  combine_lane grow)
open AlphabetMask (Pair)
open PrefixCoordinates (Sites β)
open Transport (cis)
open ModeDecomposition (rotation)
open RectRegisters (A)
variable {M d n R : ℕ} {X : Type}

/-- One extra input wire selects the arm. Its source can depend on the
actual length even when the alphabet bisection depth is shared. -/
theorem select_cost (hn : n ≤ Nat.clog 2 d) :
    HasCost (fun a : Bool × Fin d => flagAt a.1 (bits d) (registers n a.2)) (phaseRate d) := by
  let w := bits d
  have u := HasCost.snd Bool (Reg w)
  have x := (HasCost.fst _ _).comp u
  have r := (HasCost.snd _ _).comp u
  have lo := (HasCost.fst (BitVec w) (BitVec w)).comp r
  have hi := (HasCost.snd (BitVec w) (BitVec w)).comp r
  have lo' := (BitArithmetic.add w).comp (lo.pair (HasCost.const (Bool × Reg w) (1:BitVec w)))
  have wide := (unsigned w).comp (hi.pair lo')
  have active := BitArithmetic.gate (· && ·) (HasCost.fst Bool (Reg w)) wide
  have mid := (half_cost w).comp ((BitArithmetic.add w).comp r)
  have ht := (unsigned w).comp (mid.pair x)
  have step := (HasCost.fst Bool (Fin d)).pair ((registers_cost d n).comp (HasCost.snd Bool (Fin d)))
  have hc := (BitArithmetic.gate (fun u v => u && !v) active ht).comp step
  refine hc.mono ?_
  have h1 : w+1 ≤ (w+1)^2 := Nat.le_self_pow (by decide) _
  have h2 : (w+1)^2 ≤ (w+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hr : stageFee w ≤ 48*(w+1)^2 := by unfold stageFee; omega
  have hn' : n ≤ w+1 := by unfold w bits; omega
  have hb : n*stageFee w ≤ 48*(w+1)^3 :=
    (Nat.mul_le_mul hn' hr).trans_eq (by ring)
  unfold tableFee phaseRate
  unfold w at *
  omega

abbrev Input (M d : ℕ) := Σ k : Positive M, Pair k.val.val d
abbrev Arms (M : ℕ) := Positive M → Fin (2*M) → Bool

def prepare (M d R : ℕ) :=
  192*(R+0)+3*((A M d+A M d)+(A M d+A M d+2*M))

def fee (M d R : ℕ) := prepare M d R + phaseFee M d + prepare M d R

def base (hd : 1 ≤ d) (u : Input M d) := port hd u.1.val u.2
def wired (hd : 1 ≤ d) (a : Arms M) (u : Input M d) := (base hd u,a u.1)

theorem attach (hd : 1 ≤ d) {a : Arms M}
    (hs : From (fun k : Positive M => k.val) a R) :
    Reach (fun u : Input M d => ket (code (base hd u))) (fun u => ket (code (wired hd a u)))
      (prepare M d R) := by
  have h := From.self (base (M:=M) hd)
  have f : From (base (M:=M) hd) (wired hd a) R := by
    simpa only [zero_add] using! h.pair (h.fst.fst.trans (hs.restrict (fun u : Input M d => u.1)))
  have g : From (wired hd a) (base hd) 0 := (From.self (wired hd a)).fst
  have hw : width (Fin (2*M) → Bool) = 2*M := by
    rw [width_function,Fintype.card_fin,show width Bool = 1 from rfl,mul_one]
  unfold prepare
  conv => arg 3; rw [← hw]
  exact Reach.of_from f g

def test (hd : 1 ≤ d) (a : Arms M) (n : ℕ) (s : Sites M) (u : Input M d) :=
  flagAt (a u.1 ((ordering M).symm s)) (bits d) (registers n (widened hd u.1.val u.2 s))

theorem test_cost (hd : 1 ≤ d) (a : Arms M) (hn : n ≤ Nat.clog 2 d) (s : Sites M) :
    From (wired hd a) (test hd a n s) (phaseRate d) := by
  have h := From.self (wired hd a)
  have u : From (wired hd a) (fun i => combined hd i.1.val i.2) 0 :=
    SparseLookup.wires h.fst.fst.snd h.fst.snd.snd
  have w : From (wired hd a) (fun i => widened hd i.1.val i.2 ∘ ordering M) 0 := by
    apply From.wires
    intro i
    simp only [order_bits]
    exact u.get (finCongr (two_mul M) i)
  have hx := ((h.snd.get ((ordering M).symm s)).pair (w.get ((ordering M).symm s))).map
    (select_cost hn)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,zero_add] using! hx

def factor (hd : 1 ≤ d) (a : Arms M) (n : ℕ) (θ : ℝ) (s : Sites M) (u : Input M d) : ℂ :=
  if test hd a n s u then cis (if s.1 then -θ else θ) else 1

theorem sweep (hd : 1 ≤ d) (a : Arms M) (hn : n ≤ Nat.clog 2 d) (θ : ℝ) :
    Reach (fun u : Input M d => ket (code (wired hd a u)))
      (fun u => (∏ s, factor hd a n θ s u) • ket (code (wired hd a u))) (phaseFee M d) := by
  have hcard : (Finset.univ : Finset (Sites M)).card = 2*M := by
    rw [Finset.card_univ,← Fintype.card_congr (ordering M),Fintype.card_fin]
  unfold phaseFee
  conv => arg 3; rw [← hcard]
  refine product (s:=384*phaseRate d+3) (factor hd a n θ) ?_ Finset.univ
  intro s
  exact phase_bit _ _ (test_cost hd a hn s) _ (Complex.norm_exp_ofReal_mul_I _)

theorem weight {i j s : ℕ} {v : X → Model.Space i} {w : X → Model.Space j}
    (h : Reach v w s) (f : X → ℂ) :
    Reach (fun x => f x • v x) (fun x => f x • w x) s := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := h
  exact ⟨N,hx,hy,h₁,h₂,c,hc,by simp only [map_smul,he,implies_true]⟩

theorem basis (hd : 1 ≤ d) {a : Arms M}
    (hs : From (fun k : Positive M => k.val) a R)
    (hn : n ≤ Nat.clog 2 d) (θ : ℝ) :
    Reach (fun u : Input M d => ket (code (base hd u)))
      (fun u => (∏ s, factor hd a n θ s u) • ket (code (base hd u))) (fee M d R) := by
  have h := attach hd hs
  exact (h.trans (sweep hd a hn θ)).trans (weight h.symm (fun u => ∏ s, factor hd a n θ s u))

abbrev Rows (M d : ℕ) := ∀ k : Positive M, QueryKey.Layer (Sites k.val.val) d

def Exact (rs : Rows M d) (a : Arms M) : Prop :=
  (∀ k s, a k ((ordering M).symm (grow k.val s)) = QueryKey.side (rs k) s) ∧
  ∀ k s, s ∉ Set.range (grow k.val) → a k ((ordering M).symm s) = false

theorem widened_at (hd : 1 ≤ d) (k : Positive M) (u : Pair k.val.val d)
    (s : Sites k.val.val) :
    widened hd k.val u (grow k.val s) = (β k.val.val d).symm u s := by
  change combined hd k.val u ((InteractionLayerEvolve.lane M).symm
    (s.1,s.2.castLE (Nat.le_of_lt_succ k.val.isLt))) = _
  rw [combine_lane,dif_pos (show (s.2.castLE (Nat.le_of_lt_succ k.val.isLt)).val < k.val.val
    from s.2.isLt)]
  rfl

theorem factors (hd : 1 ≤ d) {rs : Rows M d} {a : Arms M} (ha : Exact rs a)
    (n : ℕ) (θ : ℝ) (k : Positive M) (u : Pair k.val.val d) :
    ∏ s, site (rs k) n θ s ((β k.val.val d).symm u) =
      ∏ s, factor hd a n θ s ⟨k,u⟩ := by
  refine Fintype.prod_of_injective (grow k.val) (grow k.val).injective _ _ ?_ ?_
  · intro s hs
    simp [factor,test,ha.2 k s hs,flagAt]
  · intro s
    simp only [factor,test,ha.1 k s,widened_at,site,InteractionLayerWire.flag]
    rfl

theorem on_words (hd : 1 ≤ d) {rs : Rows M d} (hr : ∀ k, Cuts (rs k))
    (hn : n ≤ Nat.clog 2 d) (hl : ∀ k, Level n (rs k))
    {a : Arms M} (hs : From (fun k : Positive M => k.val) a R) (ha : Exact rs a)
    (θ : ℝ) (x : FullFamily M d X) :
    Reach (stacked hd x) (stacked hd (fun k i => rotation (field (rs k)) θ (x k i)))
      (fee M d R) := by
  obtain ⟨N,hw,c,hc,he⟩ := (basis hd hs hn θ).extract
  refine Reach.of_circuit c hw hc ?_
  rintro ⟨i,k⟩
  simp only [stacked,fullBox,map_sum,map_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu := he ⟨k,u⟩
  simp only [base,map_smul] at hu
  erw [hu]
  rw [phase_apply (hr k) (hl k),factors hd ha,smul_smul]
  exact congrArg (fun z : ℂ => z • Model.clean (A M d+A M d) N (ket (code (port hd k.val u))))
    (mul_comm _ _)

end FourierSchur.InteractionLayerCommonPhase

end
end

-- Interaction Layer Share Input
section

/-! The shared two-zone pulse on the actual normalized column input of
the rectangular encoder, with both replicated length registers restored.
The time may differ at every length and no bound M ≤ D is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical InteractionLayerLength
open QuerySegmentsBank (Bank)
open InteractionLayerLedger (data data_starts)
open InteractionLayerPrice (Paid peak)
open PrefixCoordinates (β)
variable {M d w D p G R : ℕ} {lib : Library} {δ : ℝ}

def pulseAmp (D : ℕ) (s : Clock M → ℝ) (x : UnitInput M d w) : Amps M d :=
  fun k => if h : 0 < k.val then
    (fun u => vary D s data ⟨k,h⟩ x ((β k.val d).symm u)) else initial x k

theorem pulse_zero (s : Clock M → ℝ) (x : UnitInput M d w) :
    vacuumAmp (pulseAmp D s x) = weight x := by
  simp only [vacuumAmp,pulseAmp,weight,dif_neg (show ¬ 0 < (0 : Clock M).val from Nat.lt_irrefl _)]

theorem unpack_pulse (hd : 1 ≤ d) (s : Clock M → ℝ) :
    stacked hd (vary D s (data (M:=M) (w:=w))) = live hd (pulseAmp D s) := by
  funext z
  simp only [stacked,fullBox,live,restrict,InteractionLayerLength.box,pulseAmp,dif_pos z.2.property]

theorem data_narrow (M d w : ℕ) : narrow w (data (M:=M) (d:=d) (w:=w)) := by
  intro k i
  exact QueryNarrow.original ⟨part k.val i (),part_width k.val i (),fun _ => rfl⟩

theorem basis_pulse (hd : 2 ≤ d) (hb : Bank lib p M d D G R δ) (hw : w ≤ D)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) :
    Paid lib (basis (M:=M) (w:=w) hb.letters 1)
      (fun i => load hb.letters (pulseAmp D s i))
      (charge M d G (gateCost M (timeCost M d p)+gateCost M (timeCost M d p)) (capBill M))
      (capBill M*G) (peak M D G) (accuracy p M d D δ) := by
  have h := Path.layout hb.sites (narrow_plan hb.letters hb.sites hw p s hs (data_narrow M d w))
  rw [data_starts,unpack_pulse] at h
  have e := shared hb (forward hb.letters) (pack_live hb.letters (pulseAmp D s) (pulse_zero s)).symm
    h (fun i => (basis_norm hd zero_lt_one i).le)
  rw [zero_add] at e
  exact e

open BitCircuit (width width_function)
open ElementaryFixed (W)

theorem time_bound (hm : 0 < M) :
    gateCost M (timeCost M d p) ≤ M * (250000*(1+p+Nat.clog 2 (M+1)+Nat.clog 2 d)) := by
  have ha : RectRegisters.A M d = Nat.clog 2 (M+1) + M * Nat.clog 2 d := by
    change width (Fin (M+1)) + width (Fin M → Fin d) = _
    rw [width_function,Fintype.card_fin]
    rfl
  have hw : width (W p × Bool) = (2*p+4)+1 := rfl
  have hc : SmallCycleControl.bits M = Nat.clog 2 (M+1) := rfl
  simp only [gateCost,SmallCapacity.fee,SmallCycleControl.registers,hc,
    timeCost,pulseCost,feedCost,heads,fetchFee,InteractionLayerLayout.wire_count,hw,ha]
  nlinarith only [show 1 ≤ M from hm, Nat.le_mul_of_pos_left p hm,
    Nat.le_mul_of_pos_left (Nat.clog 2 (M+1)) hm, Nat.zero_le p,
    Nat.zero_le (Nat.clog 2 (M+1)),Nat.zero_le (M*Nat.clog 2 d)]

theorem time_poly {L t : ℕ} (hm : 0 < M) (hL : 4 ≤ L) (hp : p ≤ L^t)
    (ha : Nat.clog 2 (M+1) ≤ L^t) (hd : Nat.clog 2 d ≤ L^t) :
    gateCost M (timeCost M d p) ≤ M * L^(t+10) := by
  have hu : 1 ≤ L^t := Nat.one_le_pow _ _ (by omega)
  have hb : 1000000 ≤ L^10 :=
    (by decide : 1000000 ≤ 4^10).trans (Nat.pow_le_pow_left hL _)
  refine (time_bound hm).trans (Nat.mul_le_mul_left _ ?_)
  rw [pow_add]
  exact le_trans (by omega : 250000*(1+p+Nat.clog 2 (M+1)+Nat.clog 2 d) ≤ L^t*1000000)
    (Nat.mul_le_mul_left _ hb)

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Link Script
section

/-! Full wiring for cuts and turns. Both types of layer use one branch
encoding and one worst-case gate allowance over the allowed depths and
sets of alphabet sizes. The finite maximum does not repeat any circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model Finset
open QuerySegmentsLayer (Wired Layer)
open QuerySegmentsRotation (source)
open QuerySegmentsRows (Allowed cut)
open QueryCutLevelRows (Cuts)
open PrefixCoordinates (Sites)
open QueryCapacityPack (embed)
open InteractionLayerRoute (forwardFee)
open InteractionLayerUnpack (fee)
variable {J X : Type} [Fintype J] {M d w D n p k : ℕ}
  {rs : QueryKey.Layer (Sites M) d} {τ : J → Bits n}

def bands (d : ℕ) := (Icc 1 d).powerset.filter (fun s => s.card ≤ 2)

def rate (p M d n b m : ℕ) (s : Finset ℕ) :=
  cutFee p M d n b s (forwardFee p M d m s) (fee M d s)

def bill (p M d n b : ℕ) :=
  max (InteractionLayerRoute.cost p M d n b)
    ((range (Nat.clog 2 d+1)).sup (fun m => (bands d).sup (rate p M d n b m)))

theorem cost_le (p n b : ℕ) (hr : Cuts rs) : cost p n b rs ≤ bill p M d n b := by
  have hs : sizes rs ∈ bands d := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,sizes_card hr⟩
    intro i hi
    exact mem_Icc.mpr (size_ok hr i hi)
  have hm : depth rs ∈ range (Nat.clog 2 d+1) := mem_range.mpr (Nat.lt_succ_of_le (depth_ok hr).1)
  exact le_max_of_le_right ((Finset.le_sup (f:=rate p M d n b (depth rs)) hs).trans
    (Finset.le_sup (f:=fun m => (bands d).sup (rate p M d n b m)) hm))

theorem bill_le {g b : ℕ} (ht : InteractionLayerRoute.cost p M d n b ≤ g)
    (hc : ∀ m ≤ Nat.clog 2 d, ∀ s : Finset ℕ, s.card ≤ 2 →
      (∀ j ∈ s, 0 < j ∧ j ≤ d) → rate p M d n b m s ≤ g) :
    bill p M d n b ≤ g := by
  refine max_le ht (Finset.sup_le (fun m hm => Finset.sup_le (fun s hs => ?_)))
  obtain ⟨ha,hc'⟩ := mem_filter.mp hs
  exact hc m (Nat.le_of_lt_succ (mem_range.mp hm)) s hc'
    (fun j hj => mem_Icc.mp (mem_powerset.mp ha hj))

theorem wired_reads (b : ℕ) (hτ : Function.Injective τ) (hr : Cuts rs) (hd : 0 < d)
    (hw : w ≤ D) (y : Layer J M d w k) (hy : y.s = cut D rs) (h : Reads τ p y.z) :
    Wired (embed d (source M) hτ) X p M D b (cost p n b rs) y :=
  wired_of_maps b hτ hr hw (write hr) (read p τ hr hd) y hy h

theorem wired_cut (p b l : ℕ) (hτ : Function.Injective τ) (hr : Cuts rs) (hd : 0 < d)
    (hw : w ≤ D) (y : Layer J M d w k) (hy : y.s = cut D rs)
    (hl : ∀ j, (y.z j).length ≤ l) :
    Wired (embed d (source M) (injective hτ p l y.z)) X p M D b (cost p (tagBits n p l) b rs) y :=
  wired_reads b (injective hτ p l y.z) hr hd hw y hy (reads τ p y.z hl)

theorem wired_allowed (b : ℕ) (hτ : Function.Injective τ)
    (hd : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (y : Layer J M d w k) (hy : Allowed D y.s) (h : Reads τ p y.z) :
    Wired (embed d (source M) hτ) X p M D b (bill p M d n b) y := by
  rcases hy with ht|⟨rs,he,hr⟩
  · exact increase (InteractionLayerAddress.wired_reads hτ p b ⟨0,hd⟩ hD hw y h.turn ht)
      (le_max_left _ _)
  exact increase (wired_reads b hτ hr hd hw y he h) (cost_le p n b hr)

theorem wired_script (p b l : ℕ) (hτ : Function.Injective τ)
    (hd : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (ys : List (Layer J M d w k)) (ha : ∀ y ∈ ys, Allowed D y.s)
    (hl : ∀ y ∈ ys, ∀ j, (y.z j).length ≤ l) :
    ∀ y ∈ ys, Wired (embed d (source M) (book_injective hτ p l ys)) X p M D b
      (bill p M d (bookBits n p l ys.length) b) y :=
  fun y hy => wired_allowed b (book_injective hτ p l ys) hd hD hw y (ha y hy)
    (book_reads τ p ys hy (hl y hy))

theorem wired_single [Subsingleton J] (p b : ℕ) (hτ : Function.Injective τ)
    (hd : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (y : Layer J M d w k) (hy : Allowed D y.s) :
    Wired (embed d (source M) hτ) X p M D b (bill p M d n b) y :=
  wired_allowed b hτ hd hD hw y hy (reads_single τ p y.z)

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Frame
section

/-! Capacity-m Fourier base case. Fixed-length records can be widened
and restricted by a change of binary word size. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model BitCircuit RoutingCircuit LabelConversion
open RectWire (Packet)
open Tableaux hiding width
open SchurSlice (W)
open scoped Classical
variable {n m k : ℕ}

abbrev Raw (k : ℕ) := Fin k → Fin 4 → Fin k

def frame (a : Fin (n+1)) (r : Raw a.val) : Packet n :=
  ⟨FourierCode.fields ⟨a,r⟩⟩

def symbol (a : Fin (n+1)) (r : Raw a.val) : Bits (W n) :=
  FourierCode.pack n _ (FourierCode.fields ⟨a,r⟩)

theorem frame_bits (a : Fin (n+1)) (r : Raw a.val) :
    code (frame a r) = symbol a r := by
  funext i
  obtain ⟨⟨u,v⟩,rfl⟩ := (finProdFinEquiv (m:=n*4+1) (n:=digits n)).surjective i
  refine (SchurCode.pack_bit (fun j => code ((frame a r).data j)) u v).trans ?_
  rw [LabelConversion.code_fin]
  symm
  apply FourierCode.at_bit
  change v.val + digits n*u.val = _
  rw [Nat.mul_comm]
  rfl

def resize (m : ℕ) (i : Fin (n+1)) : Fin (m+1) :=
  SmallRows.narrow ((toBits i).setWidth (digits m)).toFin

def cost (m : ℕ) := digits m * 2 + digits m * (4*digits m+8) + 2

theorem resize_cost (n m : ℕ) : HasCost (@resize n m) (cost m) := by
  have h : HasCost (fun i : Fin (n+1) => toBits i) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  have e := (SmallRows.narrow_cost m).comp ((Fisher.word_cost _).comp
    ((ElementaryBits.zero_extend _ (digits m)).comp h))
  exact e.mono (by unfold cost;omega)

theorem resize_val (i : Fin (n+1)) (j : Fin (m+1)) (h : i.val = j.val) :
    resize m i = j := by
  have hz : ((toBits i).setWidth (digits m)).toFin = idx m j.val := by
    apply Fin.ext
    change ((toBits i).setWidth (digits m)).toNat = _
    rw [BitVec.toNat_setWidth,toBits_val,h,Nat.mod_eq_of_lt (j.isLt.trans_le
      (Nat.le_pow_clog (by decide) (m+1))),idx_val (Nat.le_of_lt_succ j.isLt)]
  rw [resize,hz]
  exact Fin.ext (SmallRows.narrow_idx _ (Nat.le_of_lt_succ j.isLt))

theorem constant {A X : Type} [Encoding A] (f : X → A) (a : Fin (m+1)) :
    From f (fun _ => a) (cost m) :=
  (LabelRankBits.const f a).weaken (Nat.le_add_left _ _)

def route (n : ℕ) := (n*4+1)*cost n

theorem restrict (a : Fin (n+1)) :
    From (frame a) (frame (Fin.last a.val)) (route a.val) := by
  have p := (From.self (frame a)).map (unpack_cost_zero _ _)
  suffices h : From (frame a) (fun r => (frame (Fin.last a.val) r).data) (route a.val)
    from h.map (pack_cost_zero _ _)
  apply From.tab
  intro i
  cases i using Fin.cases with
  | zero => exact constant _ _
  | succ j =>
    obtain ⟨⟨b,z⟩,rfl⟩ := finProdFinEquiv.surjective j
    let u := b.castLE (Nat.le_of_lt_succ a.isLt)
    have e (r : Raw a.val) : resize a.val ((frame a r).data (finProdFinEquiv (u,z)).succ) =
        (frame (Fin.last a.val) r).data (finProdFinEquiv (b,z)).succ :=
      resize_val _ _ ((FourierCode.record ⟨a,r⟩ u z b.isLt).trans
        (FourierCode.record ⟨Fin.last a.val,r⟩ b z b.isLt).symm)
    have h := (p.get (finProdFinEquiv (u,z)).succ).map (resize_cost n a.val)
    simp only [e,Nat.zero_add] at h
    exact h

theorem widen (a : Fin (n+1)) :
    From (frame (Fin.last a.val)) (frame a) (route n) := by
  have p := (From.self (frame (Fin.last a.val))).map (unpack_cost_zero _ _)
  suffices h : From (frame (Fin.last a.val)) (fun r => (frame a r).data) (route n)
    from h.map (pack_cost_zero _ _)
  apply From.tab
  intro i
  cases i using Fin.cases with
  | zero => exact constant _ _
  | succ j =>
    obtain ⟨⟨b,z⟩,rfl⟩ := finProdFinEquiv.surjective j
    by_cases hb : b.val < a.val
    · let u : Fin a.val := ⟨b.val,hb⟩
      have e (r : Raw a.val) :
          resize n ((frame (Fin.last a.val) r).data (finProdFinEquiv (u,z)).succ) =
            (frame a r).data (finProdFinEquiv (b,z)).succ :=
        resize_val _ _ ((FourierCode.record ⟨Fin.last a.val,r⟩ u z hb).trans
          (FourierCode.record ⟨a,r⟩ b z hb).symm)
      have h := (p.get (finProdFinEquiv (u,z)).succ).map (resize_cost a.val n)
      simp only [e,Nat.zero_add] at h
      exact h
    · have e (r : Raw a.val) : (frame a r).data (finProdFinEquiv (b,z)).succ = 0 :=
        FourierCode.padding ⟨a,r⟩ b z (le_of_not_gt hb)
      simp only [e]
      exact constant _ _

end FourierSchur.SmallCapacity

end
end

-- Small Capacity Tiny
section

/-! Lengths zero and one in the image-list convention require no
gates. Their common phase matters for superpositions across lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.SmallCapacity
open Tableaux Model NandCompiler Krovi SchurSlice
open scoped Classical
variable {k : ℕ}

theorem trivial_entry (hk : k < 2) (L : FourierLabel k) (g : Perm k) :
    fourier (YoungForm.young k) L g = 1 := by
  interval_cases k
  · exact Tableaux.fourier_zero _ L g
  · exact SmallDigits.at_one L g

theorem trivial_code (hk : k < 2) (L : FourierLabel k) (g : Perm k) :
    (FourierCode.code k).input ⟨Fin.last k,g⟩ =
      (FourierCode.code k).output ⟨Fin.last k,L⟩ := by
  let _ : Subsingleton (Fin k) := ⟨fun i j => Fin.ext (by omega)⟩
  have h : FourierCode.images (n:=k) ⟨Fin.last k,g⟩ =
      FourierCode.pairs (n:=k) ⟨Fin.last k,L⟩ := by
    refine Sigma.ext rfl ?_
    exact heq_of_eq (Subsingleton.elim (α:=Fin k → Fin 4 → Fin k) _ _)
  exact congrArg (fun f => FourierCode.pack k _ (FourierCode.fields f)) h

theorem trivial_action (hk : k < 2) (x : Perm k → ℂ) : source x = target x := by
  let _ : Subsingleton (Fin k) := ⟨fun i j => Fin.ext (by omega)⟩
  have h : Fintype.card (FourierLabel k) = 1 := by
    rw [YoungComplete.label_count]
    exact Fintype.card_eq_one_iff.mpr ⟨1,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨L,hL⟩ := Fintype.card_eq_one_iff.mp h
  rw [image_list,tableau_pairs,
    Finset.sum_eq_single_of_mem (1 : Perm k) (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem L (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (1 : Perm k) (Finset.mem_univ _)]
    · rw [trivial_entry hk,Complex.ofReal_one,one_mul,trivial_code hk L]
    · exact fun _ _ he => False.elim (he (Subsingleton.elim _ _))
  · exact fun l _ he => False.elim (he (hL l))
  · exact fun _ _ he => False.elim (he (Subsingleton.elim _ _))

theorem trivial_circuit (hk : k < 2) {δ : ℝ} (hd : 0 ≤ δ) : Fourier k 0 [] δ := by
  intro x _
  rw [trivial_action hk]
  change ‖clean _ 0 (target x) - clean _ 0 (target x)‖ ≤ _
  rwa [sub_self,norm_zero]

end FourierSchur.SmallCapacity

end
end

-- Small Convert Finish
section

/-! Lemma J.2 with a single explicitly placed Fourier block. Both
the cubic composed estimate and the quartic upper bound refer to the
same physical circuit. No hypothesis about an available QFT oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.Krovi
open Model Control GateBounds SchurSlice SchurMiddle

theorem join_bounds {A K x L : ℝ} {s t : ℕ}
    (ha : 0 < A) (hk : 0 < K) (hx : 1 ≤ x) (hl : 1 ≤ L) :
    A*x^2*Real.sqrt x*L^s + K*x*L^t ≤ (A+K)*x^3*L^(s+t) ∧
    (A+K)*x^3*L^(s+t) ≤ (A+K)*x^4*L^(s+t) := by
  have r : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have h : x ≤ x^3 := by simpa using pow_le_pow_right₀ hx (by decide : 1 ≤ (3:ℕ))
  have h₁ : L^s ≤ L^(s+t) := pow_le_pow_right₀ hl (Nat.le_add_right ..)
  have h₂ : L^t ≤ L^(s+t) := pow_le_pow_right₀ hl (Nat.le_add_left ..)
  have hx' : 0 < x := by linarith
  have hl' : 0 < L := by linarith
  constructor
  · calc
      _ ≤ A*x^2*x*L^(s+t) + K*x^3*L^(s+t) := by gcongr
      _ = _ := by ring
  · gcongr <;> norm_num

theorem lemma_J_2 {c : ℝ} (hc : 0 < c) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ ∃ s t : ℕ, ∀ (n d : ℕ) (ε : ℝ),
      2 ≤ n → 2 ≤ d → (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      let L := Real.log (n/ε)
      OneCall n d (K*n*L^t) ε ∧
      ∃ a, ∃ C : Circuit (W n+a), Fourier n a C (ε/6) ∧
        (C.length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*L^s ∧
        ∃ b r, ∃ e : Layout (B n d+b) (S n d+(W n+a)) r,
        ∃ u v : Circuit (B n d+b), ((u.length+v.length:ℕ):ℝ) ≤ K*n*L^t ∧
          let D := u ++ place e (place (frame n d a) C) ++ v
          D.length = u.length+C.length+v.length ∧
          CleanImplements D (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
          Accurate n d b D ε ∧
          (D.length:ℝ) ≤ (A+K)*(n:ℝ)^3*L^(s+t) ∧
          (D.length:ℝ) ≤ (A+K)*(n:ℝ)^4*L^(s+t) := by
  obtain ⟨A,hA,s,f⟩ := SmallConvert.fixed
  obtain ⟨t,K,hK,h⟩ := linear_overhead hc
  refine ⟨A,K,hA,hK,s,t,?_⟩
  intro n d ε hn hd hdn he hu L
  obtain ⟨a,C,eC,hC⟩ := f n ε hn he hu
  have hcall := h n d ε hn hd hdn he hu
  obtain ⟨b,r,e,u,v,huv,ok⟩ := hcall a
  obtain ⟨hl,hclean,hacc⟩ := ok C eC
  refine ⟨hcall,a,C,eC,hC,b,r,e,u,v,huv,hl,hclean,hacc,?_⟩
  have j := join_bounds (s:=s) (t:=t) hA hK (show (1:ℝ) ≤ n by
    exact_mod_cast (show 1 ≤ n by omega)) (logarithm hn he hu).1
  rw [hl,show u.length+C.length+v.length = C.length+(u.length+v.length) by omega,
    Nat.cast_add]
  have z := (add_le_add hC huv).trans j.1
  exact ⟨z,z.trans j.2⟩

end FourierSchur.Krovi

end
end

-- Small Uniform Blank TM
section

/-! # The full blank-register reflection and its adjoint, with no predicate oracle -/
set_option autoImplicit false
set_option maxHeartbeats 350000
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

open SmallReflectionTM (Sets wire reflect uniform_reflect reflect_length reflect_run reflect_inverse_run)
open SmallLayer (isWord)
open SmallCycleControl (bits registers)

theorem succ_fast : Fast (fun x : ℕ => x+1) :=
  nat_add.comp ((fast_id (α:=ℕ)).pair (fast_const 1))

theorem tw_fast {v : ℕ → ℕ} (hv : Fast v) : Fast (fun i => v i+(1+v i)) :=
  nat_add.comp (hv.pair (nat_add.comp ((fast_const 1).pair hv)))

theorem testWidth_fast : Fast testWidth := tw_fast succ_fast

theorem readAt_fast : Fast (fun z : ℕ => (readAt z.unpair.1 z.unpair.2).val) :=
  fast_two (f:=min) min_fast TMPair.unpair.snd TMPair.unpair.fst

theorem acc_address_fast {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Fast (fun x => u x + (u x - v x)) :=
  nat_add.comp (hu.pair (nat_sub.comp (hu.pair hv)))

theorem accAt_fast : Fast (fun z : ℕ => (accAt z.unpair.1 z.unpair.2).val) := by
  have hg := succ_fast.comp TMPair.unpair.fst
  exact acc_address_fast hg readAt_fast

theorem destAt_fast : Fast (fun z : ℕ => (destAt z.unpair.1 z.unpair.2).val) := by
  have hg := succ_fast.comp TMPair.unpair.fst
  exact acc_address_fast hg (succ_fast.comp readAt_fast)

theorem uniform_testRow :
    Uniform parameters (fun z => testWidth z.unpair.1) (indexed testRow) := by
  have hw := testWidth_fast.comp TMPair.unpair.fst
  have h₁ := uniform_not (i:=fun z => readAt z.unpair.1 z.unpair.2) hw readAt_fast
  have h₂ := uniform_triple (i:=fun z => readAt z.unpair.1 z.unpair.2)
    (j:=fun z => accAt z.unpair.1 z.unpair.2) (k:=fun z => destAt z.unpair.1 z.unpair.2)
    hw readAt_fast accAt_fast destAt_fast
    (fun _ => NandCompiler.separate _ _ _ _) (fun _ => NandCompiler.separate _ _ _ _)
    (fun _ => acc_ne_dest _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ h₂) h₁

theorem begin_fast {v : ℕ → ℕ} (hv : Fast v) : Fast (fun i => v i+(v i-0)) :=
  acc_address_fast hv (fast_const 0)

theorem uniform_beginTest : Uniform parameters testWidth beginTest := by
  refine uniform_not (i:=fun n => right (n+1) (1+(n+1)) (current n 0)) testWidth_fast ?_
  exact begin_fast succ_fast

theorem testRows_length (n j : ℕ) :
    ((List.range j).flatMap (testRow n)).length = j*7 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      ih,Nat.succ_mul]
    rfl

theorem test_length (n : ℕ) : (blankTest n).length = 1+(n+1)*7 := by
  rw [blankTest,testPrefix,List.length_append,testRows_length]
  rfl

theorem uniform_blankTest : Uniform parameters testWidth blankTest := by
  have h : ∀ n, n+1 ≤ (rows testRow (fun n => n+1) n).length := by
    intro n
    rw [rows,testRows_length]
    omega
  exact TMAdjoint.uniform_append uniform_beginTest
    (uniform_range testRow testWidth_fast succ_fast h uniform_testRow)

def blankPhase (b : Bool) (n : ℕ) := reflect b (blankTest n)

theorem uniform_blankPhase (b : Bool) : Uniform parameters testWidth (blankPhase b) :=
  uniform_reflect b succ_fast succ_fast uniform_blankTest

theorem uniform_blankPhase_inverse (b : Bool) :
    Uniform parameters testWidth (fun n => dagger (blankPhase b n)) :=
  TMAdjoint.uniform_dagger (uniform_blankPhase b)

theorem blankPredicate (k : ℕ) :
    Sets (isWord (fun _ : Unit => SmallErase.blank k)) (blankTest (bits k)) := by
  have he : SmallErase.blank k = zeros (bits k + 1) :=
    GridFlagAux.pack_zero (Control.flat (bits k) 1)
  rw [he]
  exact blank_flag _

def digitPhase (b : Bool) (k : ℕ) := blankPhase b (bits k)

theorem uniform_digitPhase (b : Bool) :
    Uniform parameters (fun k => registers k+(1+registers k)) (digitPhase b) :=
  uniform_reindex (uniform_blankPhase b) bits_small.binary

theorem uniform_digitPhase_inverse (b : Bool) :
    Uniform parameters (fun k => registers k+(1+registers k)) (fun k => dagger (digitPhase b k)) :=
  TMAdjoint.uniform_dagger (uniform_digitPhase b)

theorem digitPhase_bounds (b : Bool) (k : ℕ) :
    (digitPhase b k).length = 2*(1+registers k*7)+1 ∧
    (blankTest (bits k)).length ≤ 192*(2*registers k+2)+1 ∧
    registers k ≤ 16*(2*registers k+2) := by
  rw [digitPhase,blankPhase,reflect_length,test_length]
  unfold registers
  omega

theorem digitPhase_action (b : Bool) (k : ℕ) (v : Space (registers k)) :
    let z := clean (registers k) (1+registers k)
    let y := z (SmallReflection.phase (isWord (fun _ : Unit => SmallErase.blank k)) b v)
    run (digitPhase b k) (z v) = y ∧ run (dagger (digitPhase b k)) (z v) = y :=
  ⟨reflect_run b (blankPredicate k) v,reflect_inverse_run b (blankPredicate k) v⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Block
section

/-! # Uniform placement at the physical addresses of the QFT induction -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallCycleControl (wires)

def onRow (C : ∀ k, Circuit (wires k)) (q j : ℕ) : Circuit (work q) :=
  block (offset q j) (fits_offset q j) (C (level q j))

theorem onRow_length (C : ∀ k, Circuit (wires k)) (q j : ℕ) :
    (onRow C q j).length = (C (level q j)).length := block_length _ _ _

theorem uniform_onRow {C : ∀ k, Circuit (wires k)} (hC : Uniform parameters wires C) :
    Uniform parameters (fun z => work z.unpair.1) (indexed (onRow C)) :=
  uniform_block (uniform_reindex hC level_fast) offset_fast (work_fast.comp TMPair.unpair.fst)
    (fun z => fits_offset z.unpair.1 z.unpair.2)

theorem row_count (C : ℕ → Circuit n) (l : List ℕ) (hc : ∀ i ∈ l, 0 < (C i).length) :
    l.length ≤ (l.flatMap C).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_comm]
    exact Nat.add_le_add (hc _ (List.mem_cons_self ..))
      (ih (fun j hj => hc j (List.mem_cons_of_mem _ hj)))

theorem uniform_rows {C : ∀ q, ℕ → Circuit (work q)}
    (hC : Uniform parameters (fun z => work z.unpair.1) (indexed C))
    (hc : ∀ q j, j < count q → 0 < (C q j).length) :
    Uniform parameters work (rows C count) := by
  refine uniform_range C work_fast count_fast ?_ hC
  intro q
  have h := row_count (C q) (List.range (count q))
    (fun j hj => hc q j (List.mem_range.mp hj))
  rwa [List.length_range] at h

theorem after_pos (hk : 0 < k) : 0 < after k := by
  have h : 0 < SmallCycleControl.bits k := by
    have hh := Nat.le_pow_clog (by decide : 1 < 2) (k+1)
    change k+1 ≤ 2^SmallCycleControl.bits k at hh
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hh
    omega
  rw [table_width]
  positivity

theorem uniform_drop_row :
    Uniform parameters (fun z => work z.unpair.1) (indexed (onRow drop)) :=
  uniform_onRow uniform_drop

theorem uniform_erase_row :
    Uniform parameters (fun z => work z.unpair.1) (indexed (onRow erase)) :=
  uniform_onRow uniform_erase

theorem uniform_drop_schedule :
    Uniform parameters work (rows (onRow drop) count) := by
  apply uniform_rows uniform_drop_row
  intro q j _
  rw [onRow_length,drop_length]
  exact after_pos (level_pos q j)

theorem uniform_erase_schedule :
    Uniform parameters work (rows (onRow erase) count) := by
  apply uniform_rows uniform_erase_row
  intro q j _
  rw [onRow_length,erase_length]
  omega

theorem uniform_erase_schedule_inverse :
    Uniform parameters work (fun q => dagger (rows (onRow erase) count q)) :=
  TMAdjoint.uniform_dagger uniform_erase_schedule

theorem uniform_drop_schedule_inverse :
    Uniform parameters work (fun q => dagger (rows (onRow drop) count q)) :=
  TMAdjoint.uniform_dagger uniform_drop_schedule

end FourierSchur.SmallUniform

end
end

-- Small Uniform Prefix
section

/-! # Composition at the level of the generator's actual ordered output

Each prefix circuit is compared with its restriction to the occupied suffix.
The restriction records the same length, rather than just an upper bound,
so the row machine can charge its loop counter to the output size.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallCycleControl (wires)
open SmallGrowth (costLayer errorLayer spaceLayer)
open SmallDigits (space cost loss)

variable {W : ℕ}

def RowSound (n p k : ℕ) (U : Circuit N) : Prop :=
  ∃ h : prewidth n (k+1) + spaceLayer k p p ≤ N,
  ∃ c : Circuit (spaceLayer k p p), run (block _ h c) = run U ∧ c.length = U.length ∧
    c.length ≤ costLayer k p p + wires k ∧ LayerExec k c (errorLayer k p p)

def Prefix (n p t : ℕ) (U : Circuit N) : Prop :=
  ∃ h : prewidth n (t+1) + space p p (t+1) ≤ N,
  ∃ c : Circuit (space p p (t+1)), run (block _ h c) = run U ∧ c.length = U.length ∧
    c.length ≤ cost p p (t+1) ∧ FourierExec (t+1) c (loss p p (t+1))

theorem prewidth_next (hn : k+2 ≤ n) :
    prewidth n (k+1) = prewidth n (k+2) + registers (k+1) := by
  have hs : SmallDigits.size (k+2) ≤ SmallDigits.size n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      cases m with
      | zero => omega
      | succ j => exact ih.trans (Nat.le_add_left _ (registers (j+1)))
  unfold prewidth
  have he : SmallDigits.size (k+2) = registers (k+1) + SmallDigits.size (k+1) := rfl
  omega

theorem prewidth_fits (hn : k+1 ≤ n) (hN : space p p n ≤ N) :
    prewidth n (k+1) + space p p (k+1) ≤ N :=
  (space_prefix p (by omega) hn).trans hN

theorem prefix_zero (hn : 1 ≤ n) (hN : space p p n ≤ N) :
    Prefix n p 0 ([] : Circuit N) := by
  refine ⟨prewidth_fits (k:=0) hn hN,[],?_,rfl,le_rfl,execute_one⟩
  rfl

theorem prefix_next {U V : Circuit N} (hn : k+2 ≤ n) (hN : space p p n ≤ N)
    (hU : Prefix n p k U) (hV : RowSound n p (k+1) V) :
    Prefix n p (k+1) (U ++ V) := by
  obtain ⟨hu,c,hc,lc,bc,ec⟩ := hU
  obtain ⟨hv,d,hd,ld,bd,ed⟩ := hV
  let a := registers (k+1)
  have hx : a + space p p (k+1) ≤ space p p (k+2) := le_max_left _ _
  have hy : spaceLayer (k+1) p p ≤ space p p (k+2) := le_max_right _ _
  have hz := prewidth_fits (k:=k+1) hn hN
  let b := block a hx c
  let e := widen hy d
  have hb : run (block _ hz b) = run U :=
    (block_nested hx hz hu (prewidth_next hn) c).trans hc
  have he : run (block _ hz e) = run V := by
    have h₀ : 0 + spaceLayer (k+1) p p ≤ space p p (k+2) := by rw [zero_add]; exact hy
    have hi := block_nested h₀ hz hv (add_zero _).symm d
    rw [block_run,block_top] at hi
    rw [block_run]
    exact hi.trans hd
  refine ⟨hz,b ++ e,?_,?_,?_,?_⟩
  · apply LinearIsometryEquiv.ext
    intro x
    rw [block_append,run_append,run_append,hb,he]
  · rw [List.length_append,List.length_append]
    exact congrArg₂ Nat.add ((block_length ..).trans lc) ((widen_length ..).trans ld)
  · rw [List.length_append]
    exact Nat.add_le_add ((block_length ..).trans_le bc) ((widen_length ..).trans_le bd)
  · exact ((execute_child ec (SmallDigits.loss_nonneg p p k)).widened hx).follow
      (Executes.widened ed hy)

theorem prefix_rows {R : ℕ → Circuit N} (hn : k+1 ≤ n) (hN : space p p n ≤ N)
    (h : ∀ j, j < k → RowSound n p (j+1) (R j)) :
    Prefix n p k ((List.range k).flatMap R) := by
  induction k with
  | zero => exact prefix_zero hn hN
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact prefix_next hn hN (ih (by omega) (fun j hj => h j (by omega))) (h k (by omega))

theorem prefix_end {C : Circuit N} (h : Prefix (k+1) p k C) :
    C.length ≤ cost p p (k+1) ∧ FourierExec (k+1) C (loss p p (k+1)) := by
  obtain ⟨hu,c,hc,lc,bc,ec⟩ := h
  have he : prewidth (k+1) (k+1) = 0 := Nat.sub_self _
  have hw : space p p (k+1) ≤ N := (Nat.le_add_left _ _).trans hu
  have hv : run (widen hw c) = run C := by
    rw [← hc,block_run,widen,run_place]
    apply extend_eq_of_active
    intro i
    apply Fin.ext
    rw [localLayout_val,he,zero_add]
    rfl
  refine ⟨lc ▸ bc,?_⟩
  obtain ⟨hi,ho,e⟩ := Executes.widened ec hw
  exact ⟨hi,ho,fun i => by rw [← hv]; exact e i⟩

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Script
section

/-! Choose one phase program before the alphabet, word length and
physical registers are chosen. Its constant is uniform over all the
changes requested in Algorithm 5.3. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open Matrix PhaseLogHecke PrefixCoordinates HeckeEncoding PhaseLogCoherent
open PhaseLogCalls PhaseLogResult
open QueryPulse TwoGroupsCoherent QuerySegmentsTargets

def Common (N : ℕ) (A : ℝ) (l : List Query) : Prop :=
  l.length ≤ N^3 ∧ Inside (-1) l ∧ (∃ u p, l = program u p (-1)) ∧
  ∀ {k d n : ℕ} [Nonempty (Fin d)] {I X : Type} [Fintype I],
    (k:ℝ) ≤ Real.exp N → (d:ℝ) ≤ Real.exp N →
    ∀ h : I → ℝ, (∀ j, h j ∈ Set.Icc (-1:ℝ) 0) →
    ∀ (P : PiLp 2 (fun _ : I => Reg k d) →ₗᵢ[ℂ] Model.Space n) (x : X → Coeff I k d),
      (∀ i, energy (x i) ≤ 1) →
      Close (fun i => pack P (fun j => op k d
        (run (family k d) (l.map (PhaseLogRetained.scale (-(h j)))))
        (QuerySegmentsTargets.data (fun _ => 0) (x i) j)))
        (fun i => pack P (QuerySegmentsTargets.data h (x i))) 0 (Real.exp (-A*N))

theorem common {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N → B ≤ N → ∃ l : List Query, Common N A l := by
  obtain ⟨B,hB,hh⟩ := TwoGroupsCoherent.coherent ha
  refine ⟨B,hB,fun N hN hb => ?_⟩
  obtain ⟨p,u,_,_,hp,hc⟩ := hh N (by exact_mod_cast hN)
  obtain ⟨_,hi,he⟩ := hp (-1) (by constructor <;> norm_num)
  refine ⟨program u p (-1),?_,hi,⟨u,p,rfl⟩,?_⟩
  · have hn := he.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    rw [show (N:ℝ)*(N:ℝ)^2 = (N:ℝ)^3 by ring] at hn
    exact_mod_cast hn
  intro k d n hd I X hI hk hD h hg P x hx
  refine Close.of_norm fun i => ?_
  rw [pack_error,square,tsum_fintype,Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,?_⟩
  have hf := (hc I (fun _ => k) (fun _ => d) h hg (fun _ => hk) (fun _ => hD)).2 (x i)
  refine le_trans (le_trans ?_ hf) (mul_le_of_le_one_right (sq_nonneg _) (hx i))
  apply Finset.sum_le_sum
  intro j _
  rw [EuclideanSpace.norm_sq_eq]
  refine le_of_eq (Fintype.sum_equiv (β k d) _ _ (fun z => ?_))
  rw [PiLp.sub_apply,op_data,data_apply,Pi.sub_apply,act,(hp _ (hg j)).1]

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Compose
section

/-! An exact chronological charge list for lines 5–11. The two calls
in each round are the forward top and the adjoint bottom. The physical
alphabet shrink between them uses only ordinary gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowHalving (loss stepFee base_le size_next price)
open QueryPhysical (Library)
open InitSchedule (size)
open InitLaunch (Domain)
open InitDecay (parameter)
open HalfPhysical (state)
variable {M v r d B j b J : ℕ} {A C L g g' : ℝ} {lib : Library} {a u : List ℕ}

theorem one_step (hm : 2 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (high : Shift lib M (2*j) v (by omega) (parameter B j L) g (loss A L) a)
    (low : Shift lib M j v (by omega) (parameter B j L) g' (loss A L) u) :
    Trace lib (fun x : Domain M r v => state (by omega : 2 ≤ 2*j) (by omega) 1 x)
      (state hj (by omega) 1) (stepFee M b g g') (loss A L + loss A L + loss A L) (a ++ u.reverse) := by
  have top := transform (by omega : 2 ≤ 2*j) (by omega : r ≤ 2*j) high
  have bot := transform hj (by omega : r ≤ j) low
  have mid := HalfPhysical.shrink_step (v:=v) hm hj hb hr hw ha hc hl hM
  have e := (top.trans (Trace.local_gates lib mid.routed)).trans bot.symm
  rw [List.append_nil] at e
  exact e

def history (U V : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => (U j ++ (V j).reverse) ++ history U V j

def Receipts (lib : Library) (U V : ℕ → List ℕ) (M v B d : ℕ) (A L : ℝ) (G H : ℕ → ℝ) (J : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ i < J,
    Shift lib M (2 * size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (G i) (loss A L) (U i) ∧
    Shift lib M (size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (H i) (loss A L) (V i)

theorem cast_alphabet {d' n : ℕ} {hd : 2 ≤ d} {hd' : 2 ≤ d'} {hr : r ≤ d} {hr' : r ≤ d'}
    {y : Domain M r v → Model.Space n} {g δ : ℝ} (he : d = d') :
    Trace lib (state hd' hr' 1) y g δ a → Trace lib (state hd hr 1) y g δ a := by
  subst d'
  exact id

theorem halving_loop (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ d) (hw : size d J + M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (G H : ℕ → ℝ) (U V : ℕ → List ℕ) (calls : Receipts lib U V M v B d A L G H J hd) :
    Trace lib (fun x : Domain M r v =>
        state (hd.trans (base_le d J)) (by have := base_le d J; omega) 1 x)
      (state hd (by omega) 1) (price M b G H J)
      (J * (loss A L + loss A L + loss A L)) (history U V J) := by
  induction J with
  | zero =>
    have hi := Trace.local_gates lib (Reach.refl (fun x : Domain M r v => state hd (by omega) 1 x)).close.routed
    have he : size d 0 = d := by simp [size]
    refine cast_alphabet (hd':=hd) (hr':=(by omega : r ≤ d)) he ?_
    simpa only [history,price,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul] using hi
  | succ i ih =>
    have he := size_next d i
    have hi := base_le d i
    have hi' : size d i + M ≤ 2^b := by omega
    have next := ih hi' (fun l hl => calls l (by omega))
    obtain ⟨top,bot⟩ := calls i (by omega)
    have this := one_step hm (hd.trans hi) hb (hr.trans hi)
      (by omega : 2 * size d i + M ≤ 2^b) ha hc hl hM top bot
    have result := this.trans next
    rw [history,price,Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm (stepFee _ _ _ _) _,add_comm (loss A L + loss A L + loss A L) _] at result
    refine cast_alphabet (hd':=(by omega : 2 ≤ 2*size d i))
      (hr':=(by omega : r ≤ 2*size d i)) he ?_
    exact result

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Next Band Cells
section

/-! Generate the entire row as a finite list from the tree and the two
depths. The pulse disjointness proof rules out repetitions, hence any
complete realized row is a permutation of the generated row. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace FourierSchur.InteractionLayerNext.BandTree
open Finset TwistTree QueryCutLevel QueryKey
open QueryCapacity (Rect)
open QuerySegmentsStatic (Regular item)
variable {S : Type} [DecidableEq S] {d m i n : ℕ} {s : Site S} {xs : Row S d}
  {A B : Finset S}

def siblings : Site S → ℕ → List (Finset S × Finset S)
  | .empty, _ | .leaf _, _ => []
  | .node l r, 0 => [(l.support,r.support)]
  | .node l r, n+1 => siblings r n ++ siblings l n

theorem siblings_iff : (A,B) ∈ siblings s n ↔ Sibling s n A B := by
  induction s generalizing n with
  | empty | leaf => simp [siblings,Sibling]
  | node l r hl hr =>
    cases n with
    | zero => simp [siblings,Sibling]
    | succ n => rw [siblings,List.mem_append,hl,hr,Sibling,or_comm]

@[instance_reducible] def rectDec : DecidableEq (Rect S (Fin d)) := fun x y =>
  if h : x.A = y.A ∧ x.B = y.B ∧ x.I = y.I then
    isTrue (by cases x; cases y; simp only at h; rw [h.1,h.2.1,h.2.2])
  else isFalse (by intro h'; subst y; exact h ⟨rfl,rfl,rfl⟩)

attribute [local instance] rectDec

def children (l : ℕ) (I : Finset (Fin d)) :=
  I.filter (fun j => (window l j).1 + I.card / 2 ≤ j.val)

def makeCell (l : ℕ) (g : Finset S × Finset S) (j : Fin d) : Entry S d :=
  (⟨g.1,g.2,interval l j⟩,children l (interval l j))

def cells (s : Site S) (d n l : ℕ) : Row S d :=
  ((siblings s n).flatMap fun g =>
    ((List.finRange d).filter (fun j =>
      decide (g.1.Nonempty ∧ g.2.Nonempty ∧ 2 ≤ (interval l j).card))).map
      (makeCell l g)).dedup

theorem realized {z : Entry S d} (h : Complete s m i xs) (hz : z ∈ xs)
    {j : Fin d} (hj : j ∈ z.1.I) :
    makeCell (i%m) (z.1.A,z.1.B) j = z := by
  have hI := (h.level.cells z hz).2 j hj
  have he : children (i%m) z.1.I = z.2 := by
    ext a
    rw [children,mem_filter]
    exact ⟨fun ha => (h.level.split z hz a ha.1).mpr ha.2,fun ha =>
      ⟨(h.level.masks z hz).1 ha,(h.level.split z hz a ((h.level.masks z hz).1 ha)).mp ha⟩⟩
  unfold makeCell
  rw [← hI,he]

theorem Complete.cells_perm {o : S → Bool} (h : Complete s m i xs) (hr : Regular o xs) :
    xs.Perm (cells s d (i/m) (i%m)) := by
  have hnd : xs.Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro a b hab
    by_contra hne
    have hp : QueryCapacity.Apart (item xs a) (item xs b) := hr.pulse.2 hne
    have he : item xs a = item xs b := congrArg Prod.fst hab
    rw [he] at hp
    obtain ⟨hs,hi⟩ := hr.live b
    rcases hp with hp|hp
    · obtain ⟨t,ht⟩ := hs
      exact disjoint_left.mp hp ht ht
    · obtain ⟨j,hj⟩ := hi
      exact disjoint_left.mp hp hj hj
  unfold cells
  apply (List.perm_ext_iff_of_nodup hnd (List.nodup_dedup _)).mpr
  intro z
  rw [List.mem_dedup,List.mem_flatMap]
  constructor
  · intro hz
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hz
    obtain ⟨j,hj⟩ := (hr.live a).2
    obtain ⟨hA,hB⟩ := hr.sides a
    obtain ⟨h₂,hI⟩ := h.level.cells (xs.get a) hz
    rw [hI j hj] at h₂
    refine ⟨_,siblings_iff.mpr (h.pairs _ hz),List.mem_map.mpr ⟨j,?_,realized h hz hj⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ⟨hA,hB,h₂⟩⟩
  · rintro ⟨⟨A,B⟩,hs,hm⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hA,hB,h₂⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
    obtain ⟨y,hy,hyA,hyB,hyj⟩ := h.cover (siblings_iff.mp hs) hA hB j h₂
    rw [← hyA,← hyB,realized h hy hyj]
    exact hy

end FourierSchur.InteractionLayerNext.BandTree

end

-- Interaction Layer Next Band Schedule
section

/-! Construct the stronger rows directly by zipping the two descendants
after the current node's alphabet traversal. If either child is empty
there are no paired sites to enumerate at the root. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.InteractionLayerNext.BandTree
open Finset TwistTree TwistSites HilbertConnection MixedConnection QueryCutLevel
open QueryCapacity (agenda plan)
open QueryCut (Fixed Arms)
open TwoGroupsSibling (Ordered)
open QuerySegmentsAncestry (attach)

variable {S : Type} [DecidableEq S] {d m i : ℕ} {l r : Site S} {xs ys : Row S d}

theorem root (hi : i < m) (h : Local l.support r.support univ i xs)
    (hf : ∀ z ∈ xs, Fixed l.support r.support z.1) :
    Complete (.node l r) m i xs := by
  constructor
  · rw [Nat.mod_eq_of_lt hi]
    exact h.level
  · rw [Nat.div_eq_of_lt hi]
    exact hf
  · rw [Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]
    intro A B hs hA hB j hj
    rw [Sibling] at hs
    obtain ⟨rfl,rfl⟩ := hs
    obtain ⟨z,hz,hj'⟩ := h.cover hA hB j (mem_univ _) hj
    exact ⟨z,hz,(hf z hz).1,(hf z hz).2,hj'⟩

theorem zip (hx : Complete r m i xs) (hy : Complete l m i ys)
    (t : ℕ) (ha : t%m = i%m) (hb : t/m = i/m + 1) :
    Complete (.node l r) m t (xs ++ ys) := by
  constructor
  · rw [ha]
    exact hx.level.append hy.level
  · rw [hb]
    intro z hz
    rcases List.mem_append.mp hz with hx'|hy'
    · exact Or.inr (hx.pairs z hx')
    · exact Or.inl (hy.pairs z hy')
  · rw [ha,hb]
    intro A B hs hA hB j hj
    rcases hs with hl|hr
    · obtain ⟨z,hz,hz'⟩ := hy.cover hl hA hB j hj
      exact ⟨z,List.mem_append_right _ hz,hz'⟩
    · obtain ⟨z,hz,hz'⟩ := hx.cover hr hA hB j hj
      exact ⟨z,List.mem_append_left _ hz,hz'⟩

theorem schedule_complete [Fintype S] [Nonempty (Fin d)]
    (b : S → Bool) (t : TwistTree.Tree (univ : Finset (Fin d)))
    (ho : Ordered t) (hbal : TwistTree.Balanced t) {s : Site S} (hs : s.Valid)
    (hArms : Arms b s) (n : ℕ) (hn : height s ≤ n) :
    Track (Complete s (depth t)) (fun _ => True) b s.support univ 0 (plan t n)
      (fun h => eval b h t s) := by
  induction s generalizing n with
  | empty | leaf =>
    exact idle _ _ _ _ _ _ _ (fun _ _ => ⟨Level.empty _,by simp,by simp [Sibling]⟩)
  | node l r il ir =>
    obtain ⟨hl,hr,hd⟩ := Site.valid_node.mp hs
    rw [Arms] at hArms
    rw [height] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_le_succ_iff,max_le_iff] at hn
      have hcut := attach (alphabet hd hArms.1 hArms.2 (QueryCutLevel.At.root d) ho hbal
        (fun h => cut_product b h t hd) (agenda t)
        (by simp [agenda]) (by intro i hi; simp [agenda]))
      have hpar : Track (fun i xs => ∀ u, u%depth t = i%depth t → u/depth t = i/depth t+1 →
          Complete (.node l r) (depth t) u xs) (fun _ => True) b (l.support ∪ r.support)
          univ 0 (plan t n) (fun h => eval b h t r * eval b h t l) :=
        (ir hr (QueryCut.arms_of_solid hArms.2) n hn.2).par
          (il hl (QueryCut.arms_of_solid hArms.1) n hn.1) (fun _ _ _ x y => zip x y)
          (.inl hd.symm) (fun _ _ _ x y _ _ => .inl (hd.symm.mono x.2.1 y.2.1))
          subset_union_right subset_union_left (Subset.refl _) (Subset.refl _)
      rw [Site.support_node,plan,List.replicate_succ,List.flatten_cons]
      refine (hcut.shift (W := Complete (.node l r) (depth t)) (m := 0) ?_).seq (hpar.shift ?_)
      · intro i hi xs hw
        have hh : 0+i < depth t := by simpa only [Nat.zero_add,agenda,List.length_map,List.length_range] using hi
        exact root hh hw.1 hw.2
      · intro i hi xs hw
        have ht : 0 < depth t := by
          rw [QueryCapacity.plan_length] at hi
          by_contra! h
          rw [Nat.eq_zero_of_le_zero h,mul_zero] at hi
          omega
        apply hw <;> simp only [agenda,List.length_map,List.length_range,Nat.zero_add,
          Nat.add_mod_left,Nat.add_div_left _ ht]

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger.Comb (tree template rotations)
open QuerySegmentsAncestry
open Finset PrefixCoordinates TwistTree QueryCutLevel
open QueryCapacity (Rect Wire plan plan_length zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor_complete (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (QueryCutLevel.Row (Sites k) d)),
      rs = rotations k ∧ rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, Level n row) ∧ Later rows ∧
      (∀ xs ∈ rows, ∃ i < (Nat.clog 2 k+2)*Nat.clog 2 d, Complete (tree k) (Nat.clog 2 d) i xs) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by
  obtain ⟨s,rs,heqr,heqs,hv,ha,he,ht,hn,hr,hs⟩ := template k (univ : Finset (Fin d))
  have hu : s.support = univ := (congrArg List.toFinset he).trans (comb_support k)
  have hx := (schedule_complete Prod.fst (canonical d) (TwoGroupsCoherent.tree d).1
    (TwoGroupsCoherent.tree d).2.1 hv ha (Nat.clog 2 k+2) ht).rows
  rw [hu] at hx
  obtain ⟨rows,hlev,hrows⟩ := hx
  simp only [Nat.zero_add,(TwoGroupsCoherent.tree d).2.2] at hlev
  have hlen : rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d := by
    obtain ⟨zs,hm,hb,_⟩ := hrows 0
    rw [hm.length_eq,← hb.length_eq,plan_length,(TwoGroupsCoherent.tree d).2.2]
  refine ⟨rs,rows,heqr,hn,hr,hlen,?_,chronological (k := Nat.clog 2 d) hv (fun i hi => (hlev i hi).timed.2),?_,?_⟩
  · intro row hrow
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hrow
    have hd : 0 < Nat.clog 2 d := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz,mul_zero] at hlen
      omega)
    exact ⟨_,(Nat.mod_lt i hd).le,(hlev i hi).level⟩
  · intro xs hxs
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hxs
    refine ⟨i,hi.trans_eq hlen,?_⟩
    rw [← heqs]
    exact hlev i hi
  · intro h
    obtain ⟨ls,hl,hm⟩ := hs h
    obtain ⟨zs,hz,hb,hp⟩ := hrows h
    refine ⟨ls,zs,hl,hz,hb,?_⟩
    rw [hp,family,TwoGroupsConclusion.S,(op k d).apply_symm_apply]
    exact hm.correct (canonical d) (comb_valid k)

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Interaction Layer Panel Read
section

/-! A complete band has a unique real pair of siblings at every live
site. A padded site, a missing child, or the absence of a wide alphabet
cell gives the identical inactive instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open Finset
open PrefixCoordinates (Sites)
open QueryKey (Layer Static interval)
open QueryCutLevelRows (Cuts)
open InteractionLayerRoute (panel Instruction)
open InteractionLayerLink (liftList liftItem lift_sites lift_regular lift_static)
open InteractionLayerNext.BandTree (Complete Sibling)
open InteractionLayerLedger.Comb (tree)
open InteractionLayerShare (Clock grow ordering addSites)
open InteractionLayerEvolve (signAt signBit signAt_eq)
variable {M d m i : ℕ} {k : Clock M} {rs : Layer (Sites k.val) d}
  {a : Sites M} {A B C D : Finset (Sites k.val)}

def read (k : Clock M) (rs : Layer (Sites k.val) d) (a : Sites M) :=
  panel (ordering M) Prod.fst (liftList k rs) ((ordering M).symm a)

def idle (M : ℕ) : Instruction (2*M) := (Fin.last (2*M),false,false,false)

def shade (A : Finset (Sites M)) := decide (∃ x ∈ A, x.1 = true)

def value (k : Clock M) (a : Sites M) (A B : Finset (Sites k.val)) : Instruction (2*M) :=
  (QueryKey.index (ordering M) (addSites k (A ∪ B)),true,decide (a ∈ addSites k B),
    shade A ^^ shade B)

def Live (k : Clock M) (m i : ℕ) (a : Sites M) (A B : Finset (Sites k.val)) :=
  Sibling (tree k.val) (i/m) A B ∧ A.Nonempty ∧ B.Nonempty ∧ a ∈ addSites k (A ∪ B)

theorem value_ne (k : Clock M) (a : Sites M) (A B : Finset (Sites k.val)) :
    value k a A B ≠ idle M := by
  intro h
  have : true = false := congrArg (fun u : Instruction (2*M) => u.2.1) h
  contradiction

theorem shade_add (k : Clock M) (A : Finset (Sites k.val)) :
    shade (addSites k A) = shade A := by
  apply Bool.eq_iff_iff.mpr
  rw [shade,shade,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact ⟨x,hx,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨grow k x,mem_map.mpr ⟨x,hx,rfl⟩,h⟩

theorem shade_sign (xs : Layer (Sites M) d) (b : Fin xs.length) :
    signBit Prod.fst xs b = (shade (xs.get b).1.A ^^ shade (xs.get b).1.B) := by
  unfold signBit
  apply congrArg₂ (· ^^ ·)
  · apply Bool.eq_iff_iff.mpr
    rw [QuerySegmentsParents.tone,shade,decide_eq_true_eq,decide_eq_true_eq]
    rfl
  · apply Bool.eq_iff_iff.mpr
    rw [QuerySegmentsParents.tone,shade,decide_eq_true_eq,decide_eq_true_eq]
    rfl

theorem static_cut (hc : Cuts rs) : Static rs := by
  obtain ⟨_,_,_,_,_,h,b⟩ := hc
  exact QueryKey.of_batch h b

theorem observed (hc : Cuts rs) {r : QueryKey.Item (Sites k.val) d} (hr : r ∈ rs)
    (ha : a ∈ addSites k (r.1.A ∪ r.1.B)) :
    read k rs a = value k a r.1.A r.1.B := by
  let y := liftItem k r
  have hy : y ∈ liftList k rs := List.mem_map_of_mem hr
  have hey : y.1.sites = addSites k (r.1.A ∪ r.1.B) := lift_sites r
  have hsite : a ∈ y.1.sites := hey.symm ▸ ha
  have hs := lift_static (k:=k) (static_cut hc)
  have h₁ := (hs.arms_eq hy hsite).trans hey
  have h₂ : QueryKey.live (liftList k rs) a = true := decide_eq_true ⟨y,hy,hsite⟩
  have h₃ : QueryKey.side (liftList k rs) a = decide (a ∈ addSites k r.1.B) := by
    by_cases h : a ∈ y.1.B
    · exact (QueryKey.side_right hy h).trans (decide_eq_true h).symm
    have hA := (mem_union.mp hsite).resolve_right h
    exact (hs.side_left hy hA).trans (decide_eq_false h).symm
  have h₄ : signAt Prod.fst (liftList k rs) a = (shade r.1.A ^^ shade r.1.B) := by
    obtain ⟨b,hb⟩ := List.mem_iff_get.mp hy
    have ha' : a ∈ (QuerySegmentsStatic.item (liftList k rs) b).sites := by
      unfold QuerySegmentsStatic.item
      rw [hb]
      exact hsite
    rw [signAt_eq (lift_regular (k:=k) hc.1) ha',shade_sign,hb]
    change (shade (addSites k r.1.A) ^^ shade (addSites k r.1.B)) = _
    rw [shade_add,shade_add]
  unfold read panel value
  rw [Equiv.apply_symm_apply,h₁,h₂,h₃,h₄]

theorem unobserved (k : Clock M) (rs : Layer (Sites k.val) d) (a : Sites M)
    (hn : ¬ ∃ y ∈ liftList k rs, a ∈ y.1.sites) :
    read k rs a = idle M := by
  let ys := liftList k rs
  have h₁ : QueryKey.arms ys a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨_,y,hy,ha,_⟩ := mem_filter.mp hb
    exact hn ⟨y,hy,ha⟩
  have h₂ : QueryKey.live ys a = false := decide_eq_false hn
  have h₃ : QueryKey.side ys a = false := by
    apply decide_eq_false
    rintro ⟨y,hy,h⟩
    exact hn ⟨y,hy,mem_union_right _ h⟩
  have h₄ : signAt Prod.fst ys a = false := by
    unfold signAt
    refine dif_neg ?_
    rintro ⟨b,h⟩
    exact hn ⟨ys.get b,List.get_mem _ _,h⟩
  change panel (ordering M) Prod.fst ys ((ordering M).symm a) = _
  rw [panel,Equiv.apply_symm_apply,h₁,h₂,h₃,h₄,QueryKey.index,
    dif_neg (by simp : ¬ (∅ : Finset (Sites M)).Nonempty)]
  rfl

variable (ht : Complete (tree k.val) m i rs) (hc : Cuts rs)
  (hw : ∃ j : Fin d, 2 ≤ (interval (i%m) j).card)

theorem live_of_row (h : Complete (tree k.val) m i rs) (hr : Cuts rs)
    {r : QueryKey.Item (Sites k.val) d} (hz : r ∈ rs)
    (ha : a ∈ addSites k (r.1.A ∪ r.1.B)) : Live k m i a r.1.A r.1.B := by
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hz
  exact ⟨h.pairs _ hz,(hr.1.sides b).1,(hr.1.sides b).2,ha⟩

include ht hc in
theorem read_none (hn : ¬ ∃ A B, Live k m i a A B) :
    read k rs a = idle M := by
  apply unobserved
  rintro ⟨y,hy,h⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
  rw [lift_sites] at h
  exact hn ⟨_,_,live_of_row ht hc hr h⟩

include ht hc in
theorem read_small (hn : ¬ ∃ j : Fin d, 2 ≤ (interval (i%m) j).card) (a : Sites M) :
    read k rs a = idle M := by
  apply unobserved
  rintro ⟨y,hy,_⟩
  obtain ⟨r,hr,_⟩ := List.mem_map.mp hy
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hr
  obtain ⟨j,hj⟩ := (hc.1.live b).2
  obtain ⟨h₂,hcell⟩ := ht.level.cells _ hr
  rw [hcell j hj] at h₂
  exact hn ⟨j,h₂⟩

include ht hw in
theorem matching_row (h : Live k m i a A B) :
    ∃ r ∈ rs, r.1.A = A ∧ r.1.B = B := by
  obtain ⟨j,hj⟩ := hw
  obtain ⟨r,hr,hA,hB,_⟩ := ht.cover h.1 h.2.1 h.2.2.1 j hj
  exact ⟨r,hr,hA,hB⟩

include ht hc hw
theorem read_live (h : Live k m i a A B) :
    read k rs a = value k a A B := by
  obtain ⟨r,hr,rfl,rfl⟩ := matching_row ht hw h
  exact observed hc hr h.2.2.2

omit hw in
theorem read_idle (hn : ¬ ∃ A B, Live k m i a A B) :
    read k rs a = idle M := read_none ht hc hn

theorem read_iff (a : Sites M) (v : Instruction (2*M)) :
    read k rs a ≠ idle M ∧ read k rs a = v ↔
      ∃ A B, Live k m i a A B ∧ v = value k a A B := by
  constructor
  · rintro ⟨hne,rfl⟩
    by_cases h : ∃ A B, Live k m i a A B
    · obtain ⟨A,B,h⟩ := h
      exact ⟨A,B,h,read_live ht hc hw h⟩
    exact (hne (read_none ht hc h)).elim
  · rintro ⟨A,B,h,rfl⟩
    have h' := read_live ht hc hw h
    exact ⟨fun he => value_ne k a A B (h'.symm.trans he),h'⟩

theorem unique (hAB : Live k m i a A B) (hCD : Live k m i a C D) :
    A = C ∧ B = D := by
  obtain ⟨r,hr,rfl,rfl⟩ := matching_row ht hw hAB
  obtain ⟨s,hs,rfl,rfl⟩ := matching_row ht hw hCD
  obtain ⟨x,hx,hxa⟩ := mem_map.mp hAB.2.2.2
  have hy := hCD.2.2.2
  rw [← hxa] at hy
  exact (static_cut hc).tied r hr s hs x hx ((mem_map' (grow k)).mp hy)

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Dock Keys
section

/-! Erase a scan key without a second lookup on the length register. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.InteractionLayerDock
open BitCircuit Model RoutingCircuit RoutingRecord
open InteractionLayerEvolve (Copies)
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerRoute (code_bijective)
open QueryScan (Input)
open NandCompiler (join ket)
variable {X A B : Type} [Encoding A] [Encoding B] {s m n w : ℕ}

theorem raw {u : X → A} {v : X → B} (h : From u v s) :
    From (fun x => Reg.mk (code (u x))) (fun x => Reg.mk (code (v x))) s := by
  obtain ⟨f,⟨t,ht,dag,hd⟩,hf⟩ := h
  refine ⟨fun a => Reg.mk (dag.eval a.bits), ⟨t,ht,dag,fun _ => rfl⟩,?_⟩
  intro x
  exact congrArg Reg.mk ((hd (u x)).trans (congrArg code (hf x)))

theorem code_keys (n w : ℕ) :
    Function.Surjective (code (A:=Input n w)) := by
  apply code_bijective
  change Fintype.card (Fin n → Word w × Bool) =
    2 ^ (Fintype.card (Fin n) * (width (Word w) + 1))
  rw [Fintype.card_fun,Fintype.card_prod,SortedJoin.width_word,Fintype.card_bool]
  rw [Nat.mul_comm (Fintype.card (Fin n)) (w+1),pow_mul,pow_succ]
  rw [show Fintype.card (Word w) = 2^w from Fintype.card_fin _]

theorem strip_keys (u : X → Bits m) (z : X → Input n w) :
    From (fun x => Reg.mk (join (u x) (code (z x)))) z 0 := by
  let a := NandCompiler.right m (width (Input n w))
  choose f hf using fun x : Reg (m + width (Input n w)) => code_keys n w (x.bits ∘ a)
  refine ⟨f,HasCost.rewire a (fun x => (hf x).symm),?_⟩
  intro x
  apply Encoding.inj
  refine (hf _).trans ?_
  funext i
  exact NandCompiler.join_right (u x) (code (z x)) i

theorem encode {u : X → A} {v : X → B} (h : From u v s) :
    From u (fun x => Reg.mk (code (v x))) s := by
  have hr : HasCost (fun b : B => Reg.mk (code b)) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  exact h.map hr

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Link Short
section

/-! A bank indexed by genuine positive lengths. Its occupied masks and
Hamiltonian may depend on the length, including the empty list. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model (Bits)
open QueryKey (Layer)
open PrefixCoordinates (Sites)
open QueryCutLevel (Level)
open QueryCutLevelRows (Cuts)
open QueryPhysical (Schedule)
open QueryCapacity (requests)
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open QuerySegmentsLayer (Full)
open QueryPrecision (evolution)
open InteractionLayerShare (Positive FullFamily ordering inflate)
open InteractionLayerWire (field hamiltonian)
open InteractionLayerEvolve (clocks cutFrame)
open ModeDecomposition (rotation)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {X : Type} {M d D w n m : ℕ}

abbrev Strips (M d : ℕ) := ∀ k : Positive M, Layer (Sites k.val.val) d

def full (rs : Strips M d) (k : Positive M) := liftList k.val (rs k)

def phased (rs : Strips M d) (j : Fin 3) (x : FullFamily M d X) : FullFamily M d X :=
  fun k a => rotation (field (rs k)) (-QuerySegments.sample j) (x k a)

def shortFrame (p : ℕ) (hd : 1 ≤ d) (rs : Strips M d) (m : ℕ)
    (t : Positive M → ℝ) (tag : X × Positive M → Bits n)
    (x : FullFamily M d X) (z : X × Positive M) :=
  cutFrame p (clocks (t z.2)) (ordering M) (full rs z.2) m (pool d m)
    (tag z) (inflate hd z.2.val (x z.2 z.1))

attribute [local irreducible] cutFrame inflate evolution hamiltonian

theorem shared_on (p : ℕ) (hw : w ≤ D)
    {rs : X → Layer (Sites M) d} (hl : ∀ z, Level m (rs z))
    (hs : ∀ z, QueryKey.Static (rs z)) (hr : ∀ z, QuerySegmentsStatic.Regular Prod.fst (rs z))
    {t : X → ℝ} (ht : ∀ z, |t z| ≤ 1) (tag : X → Bits n) {x y : X → Full M d}
    (hx : ∀ z, ∃ u : QueryFlow.Sector (sector (ordering M) (rs z) w),
      QueryFlow.embed (ordering M) _ u = x z)
    (hy : ∀ z, evolution (hamiltonian (rs z)) D (t z) (x z) = y z) :
    let f := fun z => cutFrame p (clocks (t z)) (ordering M) (rs z) m (pool d m) (tag z)
    Schedule p D (requests M (pool d m)) (fun z => f z (x z)) (fun z => f z (y z)) := by
  intro f
  choose u hu using hx
  have h := shared_cut (rs:=rs) (m:=fun _ => m) (sizes:=pool d m) p
    (fun _ => ordering M) hl hs hr (fun _ hj => (pool_ok hj).1)
    (fun z => pool_mem (hl z)) hw t ht tag u
  have he (z) : evolution (hamiltonian (rs z)) D (t z) (QueryFlow.embed (ordering M) _ (u z)) = y z :=
    (congrArg (fun v : Full M d => evolution (hamiltonian (rs z)) D (t z) v) (hu z)).trans (hy z)
  exact Eq.mp (congrArg₂ (Schedule p D (requests M (pool d m)))
    (funext fun z => congrArg (f z) (hu z)) (funext fun z => congrArg (f z) (he z))) h

theorem short_cut (p : ℕ) (hd : 1 ≤ d) (hw : w ≤ D)
    {rs : Strips M d} (hl : ∀ k, Level m (rs k)) (hr : ∀ k, Cuts (rs k))
    {t : Positive M → ℝ} (ht : ∀ k, |t k| ≤ 1) (tag : X × Positive M → Bits n)
    {x y : FullFamily M d X}
    (hx : ∀ k a, ∃ u : QueryFlow.Sector (sector (source k.val.val) (rs k) w),
      QueryFlow.embed (source k.val.val) _ u = x k a)
    (hy : ∀ k a, evolution (hamiltonian (rs k)) D (t k) (x k a) = y k a) :
    Schedule p D (requests M (pool d m))
      (shortFrame p hd rs m t tag x) (shortFrame p hd rs m t tag y) := by
  refine shared_on (X:=X × Positive M) (M:=M) (d:=d) (m:=m)
    (rs:=fun z => liftList z.2.val (rs z.2))
    (x:=fun z => inflate hd z.2.val (x z.2 z.1)) (y:=fun z => inflate hd z.2.val (y z.2 z.1))
    (t:=fun z => t z.2) p hw (fun z => lift_level (k:=z.2.val) (hl z.2))
    (fun z => lift_static (k:=z.2.val) (static_of_cut (hr z.2)))
    (fun z => lift_regular (k:=z.2.val) (hr z.2).1)
    (fun z => ht z.2) tag ?_ ?_
  · rintro ⟨a,k⟩
    obtain ⟨u,hu⟩ := hx k a
    obtain ⟨v,hv⟩ := grow_sector (rs:=rs k) (w:=w) hd k.val (source k.val.val) u
    exact ⟨v,hv.trans (congrArg (inflate hd k.val) hu)⟩
  · rintro ⟨a,k⟩
    exact (extend_evolution (rs:=rs k) hd k.val (hr k).1 D (t k) (x k a)).symm.trans
      (congrArg (inflate hd k.val) (hy k a))

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Common
section

/-! Turns on different lengths use one common address width. An inactive
length is assigned the same number of rectangles, all of them empty.
This keeps its state unrestricted, even between the individual slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerCommon
open Model (Bits)
open QueryPhysical (Schedule)
open QueryCapacity (Pulse zone requests)
open QuerySegmentsLayer (Full)
open PrefixCoordinates (Sites)
open InteractionLayerLedger.Comb (Turn)
open InteractionLayerShare
open InteractionLayerAddress (readKeys read_disabled read_enabled blankArm)
open InteractionLayerEvolve (rects rotationKey rotation_bound)
open InteractionLayerRoute (fullFrame rotating total)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M d D w m n e j : ℕ} {b : Bool} {X : Type}

theorem vacant (v : Full M d) :
    v ∈ QueryNarrow.localWord (ordering M) ∅ d w := by
  obtain ⟨u,hu⟩ := QueryFlow.physical_surjective (ordering M) d v
  refine ⟨u,?_,hu⟩
  intro x l hl
  exact (not_lt.mpr ((RefinementPad.width_le l.1).trans (by simp)) hl).elim

def index (n j : ℕ) : Fin (n+1) := if h : j < n+1 then ⟨j,h⟩ else 0

theorem index_hit (i : Fin (n+1)) (h : i.val = j) : index n j = i := by
  subst j
  simp [index,i.isLt]

/-- The physical masks of one branch, together with their scan key and
the local-width invariant at each intermediate subset of rectangles. -/
structure Branch (hd : 1 ≤ d) (D w n e j : ℕ) (b : Bool)
    (k : Positive M) (x y : X → Full k.val.val d) where
  en : Bool
  t : ℝ
  P : Fin (2^n) → Finset (Sites M)
  Q : Fin (2^n) → Finset (Sites M)
  ht : |t| ≤ 1
  pulse : Pulse (rects P Q d)
  side : ∀ l, P l ∪ Q l ⊆ zone M b
  key : readKeys (ordering M) e b (index n j) en k.val = rotationKey (ordering M) P Q
  safe : ∀ a U, guarded w (ordering M) P Q
    (InteractionLayerEvolve.run Prod.fst (rects P Q d) D t U (inflate hd k.val (x a)))
  result : ∀ a, inflate hd k.val (y a) = total P Q d D t (inflate hd k.val (x a))

theorem branch (hd : 1 ≤ d) (k : Positive M) {x y : X → Full k.val.val d}
    (h : x = y ∨ Nat.clog 2 k.val.val = n ∧ Turn D w m b e j x y) :
    Nonempty (Branch hd D w n e j b k x y) := by
  obtain ⟨r,hr,hv,hy⟩ := InteractionLayerShare.extract h
  rcases hr with rfl|⟨hn,z,hl,hz,i,t,ht,hb,he,hj,rfl⟩
  · refine ⟨⟨false,0,blankArm M (2^n),blankArm M (2^n),by simp,?_,?_,
      read_disabled _ _ _ _ _,?_,?_⟩⟩
    · refine ⟨fun _ => Finset.disjoint_empty_left _, fun _ _ _ => Or.inl ?_⟩
      simp [QueryCapacity.Rect.sites,rects,blankArm]
    · simp [blankArm]
    · exact fun _ _ _ => ⟨vacant _,vacant _⟩
    · intro a
      rw [hy]
      simp [still,total,QueryPrecision.evolution,ModeDecomposition.rotation,NormedSpace.exp_zero]
  subst n
  subst b
  let R := active D d z hl hz i t ht
  refine ⟨⟨true,R.t,expandArm k.val R.P,expandArm k.val R.Q,R.ht,
    grow_pulse (k:=k.val) R.pulse,grow_zone (k:=k.val) R.zone,?_,?_,?_⟩⟩
  · rw [index_hit i hj]
    exact read_enabled (ordering M) k.val he hl i
  · exact fun a U => guard_short (k:=k.val) hd R.pulse R.zone D R.t U (hv a)
  · intro a
    rw [hy]
    exact grow_run (k:=k.val) hd R.pulse R.zone D R.t Finset.univ (x a)

def extend {A : Type} (a : A) (f : Positive M → A) (k : Clock M) : A :=
  if h : 0 < k.val then f ⟨k,h⟩ else a

theorem extend_at {A : Type} (a : A) (f : Positive M → A) (k : Positive M) :
    extend a f k.val = f k := dif_pos k.property

theorem combine (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    {x y : FullFamily M d X}
    (r : ∀ k, Branch hd D w n e j b k (x k) (y k)) :
    ∃ (i : Fin (n+1)) (en : Clock M → Bool) (f : Clock M → ℝ),
      (∀ (k : Positive M) a, QueryScan.len (readKeys (ordering M) e b i (en k.val) k.val) a ≤ M) ∧
      ∀ {a : ℕ} (tag : X × Positive M → Bits a), Schedule p D (requests M {d})
        (fun z => fullFrame p (fun _ => f z.2.val) (readKeys (ordering M) e b i (en z.2.val) z.2.val)
          (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (x z.2 z.1)))
        (fun z => fullFrame p (fun _ => f z.2.val) (readKeys (ordering M) e b i (en z.2.val) z.2.val)
          (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (y z.2 z.1))) := by
  let en := fun k => (r k).en
  let t := fun k => (r k).t
  let P := fun k => (r k).P
  let Q := fun k => (r k).Q
  refine ⟨index n j,extend false en,extend 0 t,?_,?_⟩
  · intro k a
    rw [extend_at]
    dsimp only [en]
    rw [(r k).key]
    exact rotation_bound (ordering M) (r k).side a
  intro a tag
  let v := fun z : X × Positive M => inflate hd z.2.val (x z.2 z.1)
  have hr := rotations p (fun _ : X × Positive M => ordering M) ⟨0,hd⟩
    (fun z => t z.2) (fun z => (r z.2).ht) hD
    (q:=fun _ => 2^n) (w:=fun _ => w) (c:=fun _ => b) (P:=fun z => P z.2) (Q:=fun z => Q z.2)
    (fun z => (r z.2).pulse) (fun z => (r z.2).side) (fun _ => hw) tag v
    (fun z => (r z.2).safe z.1)
  have hf (u : FullFamily M d X) :
      (fun z : X × Positive M => fullFrame p (fun _ => extend 0 t z.2.val)
        (readKeys (ordering M) e b (index n j) (extend false en z.2.val) z.2.val)
        (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (u z.2 z.1))) =
      (fun z => rotating p (t z.2) (ordering M) (P z.2) (Q z.2)
        ⟨0,hd⟩ (tag z) (inflate hd z.2.val (u z.2 z.1))) := by
    funext z
    simp only [extend_at,en,(r z.2).key,rotating,P,Q]
  have hy := (hf y).trans (funext fun z : X × Positive M =>
    congrArg (rotating p (t z.2) (ordering M) (P z.2) (Q z.2) ⟨0,hd⟩ (tag z))
      ((r z.2).result z.1))
  exact Eq.mpr (congrArg₂ (Schedule p D (requests M {d})) (hf x) hy) hr

theorem turn_bank (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    {x y : FullFamily M d X}
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Turn D w m b e j (x k) (y k)) :
    ∃ (i : Fin (n+1)) (en : Clock M → Bool) (f : Clock M → ℝ),
      (∀ (k : Positive M) a, QueryScan.len (readKeys (ordering M) e b i (en k.val) k.val) a ≤ M) ∧
      ∀ {a : ℕ} (tag : X × Positive M → Bits a), Schedule p D (requests M {d})
        (fun z => fullFrame p (fun _ => f z.2.val) (readKeys (ordering M) e b i (en z.2.val) z.2.val)
          (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (x z.2 z.1)))
        (fun z => fullFrame p (fun _ => f z.2.val) (readKeys (ordering M) e b i (en z.2.val) z.2.val)
          (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (y z.2 z.1))) := by
  exact combine (x:=x) (y:=y) p hd hD hw (fun k => Classical.choice (branch hd k (h k)))

end FourierSchur.InteractionLayerCommon

end
end

-- Interaction Layer Common Phase
section

/-! The same lifted panel that controls routing supplies the arm bits
for both conjugating phases. A padded site belongs to no lifted arm. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerCommonPhase
open RoutingCircuit
open QueryKey (side)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open InteractionLayerWire (field)
open InteractionLayerShare (Positive FullFamily stacked ordering grow)
open InteractionLayerLink (liftList liftItem)
open InteractionLayerRoute (panel)
open ModeDecomposition (rotation)
variable {M d n R : ℕ} {X : Type} {rs : Rows M d}

theorem exact_arms (rs : Rows M d) :
    Exact rs (fun k i => side (liftList k.val (rs k)) (ordering M i)) := by
  constructor
  · intro k s
    simp only [Equiv.apply_symm_apply,side]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨r,h,hb⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      change grow k.val s ∈ u.1.B.map (grow k.val) at hb
      exact ⟨u,hu,(Finset.mem_map' (grow k.val)).mp hb⟩
    · rintro ⟨r,h,hb⟩
      exact ⟨liftItem k.val r,List.mem_map_of_mem h,(Finset.mem_map' (grow k.val)).mpr hb⟩
  · intro k s hs
    simp only [Equiv.apply_symm_apply,side,decide_eq_false_iff_not]
    rintro ⟨r,h,hb⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    change s ∈ u.1.B.map (grow k.val) at hb
    obtain ⟨s',_,he⟩ := Finset.mem_map.mp hb
    exact hs ⟨s',he⟩

theorem from_panel
    (hp : From (fun k : Positive M => k.val)
      (fun k => panel (ordering M) Prod.fst (liftList k.val (rs k))) R) :
    From (fun k : Positive M => k.val)
      (fun k i => side (liftList k.val (rs k)) (ordering M i)) R := by
  refine hp.trans (From.wires fun i => ?_)
  have h := From.self (fun k : Positive M => panel (ordering M) Prod.fst (liftList k.val (rs k)))
  exact (h.get i).snd.snd.fst

theorem phase (hd : 1 ≤ d) (hr : ∀ k, Cuts (rs k))
    (hn : n ≤ Nat.clog 2 d) (hl : ∀ k, Level n (rs k))
    (hs : From (fun k : Positive M => k.val)
      (fun k i => side (liftList k.val (rs k)) (ordering M i)) R)
    (θ : ℝ) (x : FullFamily M d X) :
    Reach (stacked hd x) (stacked hd (fun k i => rotation (field (rs k)) θ (x k i)))
      (fee M d R) :=
  on_words hd hr hn hl hs (exact_arms rs) θ x

theorem panel_phase (hd : 1 ≤ d) (hr : ∀ k, Cuts (rs k))
    (hn : n ≤ Nat.clog 2 d) (hl : ∀ k, Level n (rs k))
    (hp : From (fun k : Positive M => k.val)
      (fun k => panel (ordering M) Prod.fst (liftList k.val (rs k))) R)
    (θ : ℝ) (x : FullFamily M d X) :
    Reach (stacked hd x) (stacked hd (fun k i => rotation (field (rs k)) θ (x k i)))
      (fee M d R) :=
  phase hd hr hn hl (from_panel hp) θ x

end FourierSchur.InteractionLayerCommonPhase

end
end

-- Interaction Layer Link Priced
section

/-! All cuts and rotations have the same session price. The time
register lives outside the selected slots and is included in the
price of both changes of layout. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model QuerySegmentsSession
open QuerySegmentsRows (Allowed)
open QuerySegmentsRotation (source)
open QueryPulseThreshold (threshold base callBits)
open QueryCapacityPack (embed)
variable {J X : Type} [Fintype J] {M d w D n p L r t : ℕ}
  {A : ℝ} {τ : J → Bits n}

theorem bill_power (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hn : n ≤ M*L^t) :
    bill p M d n 0 ≤ M * L^(4*t+43) := by
  have hl := (base hL).1
  have hx : L^t ≤ L^(4*t+27) := Nat.pow_le_pow_right (by omega) (by omega)
  refine bill_le ?_ ?_
  · exact (InteractionLayerRoute.routing_bound hL hM hm hd hp ht hn).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  intro m hdepth s hs hj
  exact cut_price hL hM hm hd (hp.trans hx) (by omega)
    (hn.trans (Nat.mul_le_mul_left _ hx)) hs hj
    (InteractionLayerDynamic.cut_power hL ht hM hm hd hp hdepth hs hj)
    (InteractionLayerUnpack.fee_bound hL ht hM hm hd hs hj)

theorem priced_single [Subsingleton J] (hτ : Function.Injective τ)
    (hd₀ : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (hL : threshold (A+6) 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t) (hn : n ≤ M*L^t)
    (ys : Layers J M d w L r A) (ha : ∀ y ∈ ys, Allowed D y.s) :
    Priced (embed d (source M) hτ) X M D L r (4*t+43) A ys := by
  refine ⟨0,_,Nat.zero_le _,bill_power hL ht hM hm hd hp hn,?_⟩
  exact fun y hy => wired_single _ 0 hτ hd₀ hD hw y (ha y hy)

theorem priced_book (hτ : Function.Injective τ) (hd₀ : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (hL : threshold (A+6) 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t)
    (ys : Layers J M d w L r A) (ha : ∀ y ∈ ys, Allowed D y.s)
    (l : ℕ) (hl : ∀ y ∈ ys, ∀ j, (y.z j).length ≤ l)
    (hn : bookBits n (callBits L (A+6) 1 r) l ys.length ≤ M*L^t) :
    Priced (embed d (source M) (book_injective hτ (callBits L (A+6) 1 r) l ys))
      X M D L r (4*t+43) A ys := by
  refine ⟨0,_,Nat.zero_le _,bill_power hL ht hM hm hd hp hn,?_⟩
  exact wired_script _ 0 l hτ hd₀ hD hw ys ha hl

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Tag
section

/-! Copy the length into the leading spectator register, and erase it
from the final tableau frame. The routing is exact on all lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model BitCircuit NandCompiler RoutingCircuit GateBounds
open Tableaux hiding width
open SchurSlice (W)
open SmallCycleControl (Digit off registers tagged)
open SchurControl (store)
open RectWire (Packet)
open scoped Classical
variable {n : ℕ}

def tagCost (n : ℕ) := 192*2+3*(width (Packet n)+(registers n+width (Packet n)))

theorem copy {I : Type} (a : I → Digit n) (r : ∀ i, Raw (a i).val) :
    Reach (fun i => ket (symbol (a i) (r i)))
      (fun i => tagged (off (a i)) (ket (symbol (a i) (r i)))) (tagCost n) := by
  let u := fun i => frame (a i) (r i)
  let v := fun i => ((a i,false),u i)
  have h := From.self u
  have k : From u a 0 := (h.map (LabelConversion.unpack_cost_zero _ _)).get 0
  have f : From u v 2 := (k.pair (LabelRankBits.const u false)).pair h
  have b : From v u 0 := (From.self v).snd
  have t := Reach.of_from f b
  have e (i : I) : code (v i) = join (off (a i)) (symbol (a i) (r i)) := by
    rw [← frame_bits]
    exact GridFlagAux.code_pair _ _
  simp only [e,u,frame_bits] at t
  simp only [tagged,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  exact t

def src (x : Images n → ℂ) (a : Digit n) : Space (W n) :=
  ∑ g : Perm a.val, x ⟨a,g⟩ • ket ((FourierCode.code n).input ⟨a,g⟩)

def dst (x : Images n → ℂ) (a : Digit n) : Space (W n) :=
  ∑ L : FourierLabel a.val, qft YoungForm.young x ⟨a,L⟩ • ket ((FourierCode.code n).output ⟨a,L⟩)

theorem input (n : ℕ) :
    Reach (fun x : Images n → ℂ => load (FourierCode.code n).input x)
      (fun x => store off (src x)) (tagCost n) := by
  have h := copy (fun i : Images n => i.1) (fun i => (FourierCode.images i).2)
  have q := h.reindex (fun z : Σ _ : Images n → ℂ, Images n => z.2)
  have t := q.sum (fun x g => x g)
  simp only [SignPost.load_eq,Fintype.sum_sigma,store,src,map_sum,map_smul]
  simp only [Fintype.sum_sigma,tagged] at t
  exact t

theorem output (n : ℕ) :
    Reach (fun x : Images n → ℂ => store off (dst x))
      (fun x => load (FourierCode.code n).output (qft YoungForm.young x)) (tagCost n) := by
  have h := copy (fun i : Pairs n => i.1) (fun i => FourierCode.coords i.2)
  have q := h.reindex (fun z : Σ _ : Images n → ℂ, Pairs n => z.2)
  have t := @Reach.sum (Images n → ℂ) _ _ _ (fun _ => Pairs n) (fun _ => inferInstance)
    _ _ q (fun x L => qft YoungForm.young x L)
  simp only [SignPost.load_eq,Fintype.sum_sigma,store,dst,map_sum,map_smul]
  simp only [Fintype.sum_sigma,tagged] at t
  exact t.symm

end FourierSchur.SmallCapacity

end
end

-- Discrete Gaussian Main Boost
section

/-! Generated reflection probes and actual amplification, with a reusable
work bank of 1+N wires for an N-wire input program. -/
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model Model.Generation SmallUniform SmallReflectionTM
open SmallEraseTM (parameters)
open NandCompiler (join zeros right ket)
open EffectiveLibraryBits
open Control (flat)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_ket slot_run)
variable {n t N s p : ℕ}

theorem blank_sets (n : ℕ) : Sets blank (blankTest n) := by
  have he : blank (n:=n+1) = SmallLayer.isWord (fun _ : Unit => zeros (n+1)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [SmallBatch.word_iff,blank,decide_eq_true_eq]
    simp [eq_comm]
  rw [he]
  exact blank_flag _

theorem tail_room (n t : ℕ) : n+testWidth t ≤ testWidth (n+t) := by
  unfold testWidth
  omega

def success (n t : ℕ) := widen (tail_room n t) (SchurControl.carry n (blankPhase true t))

theorem phase_tail (n t : ℕ) (x : Bits n) (y : Bits (t+1)) :
    SmallReflection.phase (emptyTail n (t+1)) true (slot (turn (flat n (t+1))) x (ket y)) =
    slot (turn (flat n (t+1))) x (SmallReflection.phase blank true (ket y)) := by
  rw [slot_ket,SmallReflection.phase_ket,SmallReflection.phase_ket,map_smul,slot_ket,pack_turn]
  have hr : Control.pack (flat n (t+1)) y x ∘ right n (t+1) = y :=
    funext (Control.pack_right _ _ _)
  rw [emptyTail,hr]

theorem success_ket (n t : ℕ) (x : Bits n) (y : Bits (t+1)) :
    let W := clean (n+(t+1)) (1+(n+(t+1)))
    run (success n t) (W (ket (join x y))) =
      W (SmallReflection.phase (emptyTail n (t+1)) true (ket (join x y))) := by
  intro W
  let e := turn (flat n (t+1))
  have hj : ket (join x y) = slot e x (ket y) := by
    rw [slot_ket]
    unfold e
    rw [pack_turn]
    rfl
  have hpad (v : Space (t+1)) :
      W (slot e x v) =
      ReachPad (tail_room n t) (slot (turn (flat n (testWidth t))) x
        (clean (t+1) (1+(t+1)) v)) := by
    unfold W e
    rw [← ReachPad_add,← ReachPad_add,← Reach.pad_front,ReachPad_comp]
  rw [hj,phase_tail,hpad,hpad,success,widen_run,SchurControl.carry,slot_run,
    blankPhase,reflect_run true (blank_sets t)]

theorem success_run (n t : ℕ) (v : Space (n+(t+1))) :
    let W := clean (n+(t+1)) (1+(n+(t+1)))
    run (success n t) (W v) = W (SmallReflection.phase (emptyTail n (t+1)) true v) := by
  intro W
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨x,y,rfl⟩ := UniformDigitCoin.join_surj (n:=n) (a:=t+1) i
  rw [success_ket]

def amplify (A : Circuit (n+(t+1))) (p : ℕ) :=
  SmallAmplify.program (widen (Nat.le_add_right _ (1+(n+(t+1)))) A)
    (success n t) (blankPhase false (n+t)) p

theorem amplify_cost (A : Circuit (n+(t+1))) (p : ℕ) :
    (amplify (n:=n) (t:=t) A p).length ≤ (2*p+1)*A.length + p*(28*(n+(t+1))+6) := by
  rw [amplify,SmallAmplify.cost,widen_length,success,widen_length,SchurControl.length,
    blankPhase,blankPhase,reflect_length,reflect_length,test_length,test_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem amplify_run (A : Circuit (n+(t+1))) (p : ℕ) (x : Space (n+(t+1))) :
    let W := clean (n+(t+1)) (1+(n+(t+1)))
    run (amplify (n:=n) (t:=t) A p) (W x) =
      W ((SmallAmplify.step (run A) (SmallReflection.phase (emptyTail n (t+1)) true)
        (SmallReflection.phase blank false))^[p] (run A x)) := by
  intro W
  let C := widen (Nat.le_add_right _ (1+(n+(t+1)))) A
  have he (v) : run C (W v) = W (run A v) := by
    unfold C W
    rw [← ReachPad_add,widen_run]
  have hi (v) : (run C).symm (W v) = W ((run A).symm v) := by
    rw [LinearIsometryEquiv.symm_apply_eq,he,LinearIsometryEquiv.apply_symm_apply]
  have hs (v) := success_run n t v
  have hd (v : Space (n+(t+1))) :
      run (blankPhase false (n+t)) (W v) = W (SmallReflection.phase blank false v) :=
    reflect_run false (blank_sets (n+t)) v
  change run (SmallAmplify.program C _ _ p) _ = _
  rw [SmallAmplify.run_program]
  induction p with
  | zero => exact he x
  | succ p ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp only [SmallAmplify.step,LinearIsometryEquiv.trans_apply]
    rw [hs,hi,hd,he]

theorem amplify_error {A : Circuit (n+(t+1))} {v z : Space n} {δ : ℝ} (hp : 1 ≤ p)
    (hs : signal A = (Real.sin (GridAmplification.angle p) : ℂ) • v)
    (hd : ‖v - z‖ ≤ δ) :
    ‖run (amplify (n:=n) (t:=t) A p) (ket (zeros (testWidth (n+t)))) -
      clean _ (1+(n+(t+1))) (clean n (t+1) z)‖ ≤
        (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by
  have he : ket (zeros (testWidth (n+t))) =
      clean (n+(t+1)) (1+(n+(t+1))) (ket (zeros (n+(t+1)))) :=
    (GridGroverInput.padded_zero _ _).symm
  rw [he,amplify_run,← map_sub,LinearIsometry.norm_map]
  exact amplified (Nat.succ_pos _) hp A v z δ hs hd

variable {a b r : ℕ → ℕ}

theorem plus (ha : Fast a) (hb : Fast b) : Fast (fun q => a q+b q) :=
  EffectiveLibraryBinary.nat_add.comp (ha.pair hb)

theorem amplify_uniform {A : ∀ q, Circuit (a q+(b q+1))}
    (ha : Fast a) (hb : Fast b) (hr : Fast r) (hp : ∀ q, 1 ≤ r q)
    (hA : Uniform parameters (fun q => a q+(b q+1)) A) :
    Uniform parameters (fun q => testWidth (a q+b q)) (fun q => amplify (n:=a q) (t:=b q) (A q) (r q)) := by
  have hw := testWidth_fast.comp (plus ha hb)
  exact SmallAmplifyTM.uniform_program
    (widen_uniform hA hw (fun _ => Nat.le_add_right _ _))
    (widen_uniform (carry_uniform (uniform_reindex (uniform_blankPhase true) hb) ha)
      hw (fun _ => tail_room _ _))
    (uniform_reindex (uniform_blankPhase false) (plus ha hb)) hr hp

end FourierSchur.DiscreteGaussianMain

end
end
