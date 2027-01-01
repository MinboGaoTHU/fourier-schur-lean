import FourierSchur.PulseCircuits.RetainedRegistersPath
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.PulseCircuits.RegisterBusProgram
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.Interactions.NextPrintGrid
import FourierSchur.Uniformity.Program
import FourierSchur.Uniformity.RankTM
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Uniformity.AssemblyTM
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.Interactions.SharePulse
import FourierSchur.Interactions.LedgerChosen

-- Main Physical Idle
section

set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open PhaseLogCoherent (Wref)
open InteractionLayerShare (Positive)
open QuerySegmentsTargets (data)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {J X : Type}
  {M d D G N n b : ℕ} {δ ε : ℝ}

theorem exact_nil (x : X → Space n) (he : 0 ≤ ε) :
    Exact V lib N M d D G δ x x b ε := by
  refine ⟨n,le_rfl,Nat.le_add_right _ _,[],0,Nat.zero_le _,[],by simp,by simp,
    by simp,.gates [],.gates [],fun i => ?_⟩
  change ‖ReachPad (le_refl n) (x i) - ReachPad (le_refl n) (x i)‖ ≤ ε ∧
    ‖ReachPad (le_refl n) (x i) - ReachPad (le_refl n) (x i)‖ ≤ ε
  rw [sub_self,norm_zero]
  exact ⟨he,he⟩

theorem mono_letter (k : ℕ) (h : ℝ) : Wref k 1 h = Wref k 1 0 := by
  rw [Wref,Wref,PhaseLogHecke.at_zero]
  exact unary_encode k (Real.exp_pos _)

theorem basis_idle (f : J → ℝ) (x : Coeffs X J M d) (h : M = 0 ∨ d = 1) :
    RetainedRegisters.basis f x = RetainedRegisters.basis (fun _ => 0) x := by
  rcases h with rfl|rfl
  · funext k
    have hp := k.property
    have := k.val.isLt
    omega
  · funext k z
    unfold RetainedRegisters.basis data
    simp only [mono_letter k.val.val (f z.2)]

theorem idle {a : ℕ} [Fintype J] (τ : J → Bits a) (hd : 1 ≤ d)
    (f : J → ℝ) (x : Coeffs X J M d) (z : X × J → ℂ)
    (h : M = 0 ∨ d = 1) (he : 0 ≤ ε) :
    Exact V lib N M d D G δ (bus τ hd z (RetainedRegisters.basis (fun _ => 0) x))
      (bus τ hd z (RetainedRegisters.basis f x)) b ε := by
  rw [basis_idle f x h]
  exact exact_nil _ he

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Charge
section

/-! The linear charge is preserved by layouts and reversal. A controlled
slot is billed according to the actual expansion of its source. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control QueryPhysical RetainedRegisters InteractionLayerNext
open InteractionLayerLedger (Guard)
open InteractionLayerGeneral (Legal)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {X : Type}
    {M d D G R N n k b : ℕ} {δ ε : ℝ} {l : List ℕ}
    {c : Circuit n} {x y : X → Space n}

def ByCapacity (lib : Library) (v : ℕ) := ∀ n K c, lib n K c → c.length ≤ K*v

theorem placed {v : ℕ} (hl : ByCapacity lib v) : ByCapacity (Extended lib) v := by
  intro n K c h
  induction h with
  | seed hs => exact hl _ _ _ hs
  | inverse _ ih => rw [dagger_cost]; exact ih
  | conjugate _ ih => rw [List.length_map]; exact ih
  | layout e _ ih => rw [place_length]; exact ih

theorem guarded {v : ℕ} (hl : ByCapacity lib v) : ByCapacity (Guard lib) (22*v) := by
  intro n K c h
  cases h with
  | seed hc =>
    exact (placed hl _ _ _ hc).trans (Nat.mul_le_mul_left _ (by omega))
  | active hc hd _ =>
    exact hd.trans ((Nat.mul_le_mul_left _ (placed hl _ _ _ hc)).trans_eq (by ring))

theorem literal {v : ℕ} (hl : ByCapacity lib v) (h : Billed lib c k l) :
    c.length ≤ k + l.sum*v := by
  induction h with
  | gates => simp
  | call hs => simpa using hl _ _ _ hs
  | seq _ _ ih ig => rw [List.length_append,List.sum_append,add_mul]; omega

theorem actual (hi : Installed V lib N M D G R δ) (hD : d ≤ D) :
    ByCapacity (Legal V lib N M d D G δ) (G*(1+R)) := by
  intro n K c hc
  obtain ⟨j,hk,hm,hj,hd,_,he,hs⟩ := hc
  rw [← he] at hs
  obtain ⟨_,⟨g,hg,l,hb,_,hl,_⟩,_⟩ := hs
  have ht : c.length ≤ g + squares l * R :=
    priced (hi.2.2.1 j hj (hd.trans hD)).prices hb
  exact ht.trans ((Nat.add_le_add hg (Nat.mul_le_mul_right R hl)).trans_eq (by ring))

theorem charge (hi : Installed V lib N M D G R δ) (hD : d ≤ D)
    (hb : Billed (Extended (Guard (Legal V lib N M d D G δ))) c k l) :
    c.length ≤ k + l.sum*(22*(G*(1+R))) ∧
    (dagger c).length ≤ k + l.reverse.sum*(22*(G*(1+R))) := by
  have hl := placed (guarded (actual hi hD))
  exact ⟨literal hl hb,literal hl hb.dagger⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Spare
section

/-! Cut delivery remains exact on any reversible encoding of the spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerRoute (table)
open InteractionLayerEvolve (cutFrame cutWidth clocks)
open InteractionLayerShare (Positive collect sizes)
open QueryCutLevel QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M d N R w : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

variable {b : ℕ}
  (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t) (hd : 0 < d) (hD : d ≤ D)
  (hb : b ≤ Nat.clog 2 d)
  (e : X × Positive M → Fin (2*M) ≃ Sites M)
  {rs : X × Positive M → QueryKey.Layer (Sites M) d}
  (hl : ∀ i, Level m (rs i)) (hr : ∀ i, QuerySegmentsStatic.Regular Prod.fst (rs i) ∧ QueryKey.Static (rs i))
  (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n)
  (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
include hi hg hd hD hb hl hr hj hw ht

theorem retag_depth (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := (realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho).trans
      (retag (bits N) (orderedNodup M (widthsAt_valid hd hb).1) f)
    delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) := by
  intro ho enc
  refine padded_shared_error hi (Nat.mul_le_mul_left M hg) hd hD
    (InteractionLayerShare.sizes_card d b) (InteractionLayerShare.sizes_bound d b)
    (orderedNodup M (widthsAt_valid hd hb).1) ho ?_ (shift_room M _ _) a
  apply Runs.pointwise
  intro i
  apply retag_runs (orderedNodup M (widthsAt_valid hd hb).1) f
  exact fixed_arms (bits N) (e i) (hl i) (hr i) (fun j h => (InteractionLayerShare.sizes_bound d b j h).1)
    (hj i) hw (fun _ : Unit => τ i) (fun _ => ht i) (fun _ => tag i) (fun _ => u i) ho

end FourierSchur.InteractionLayerNext.Slot

namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext QueryPhysical
open InteractionLayerShare (Positive FullFamily collect ordering inflate sizes live_sizes)
open InteractionLayerLink (Branch Strips full phased lift_level lift_regular lift_static
    static_of_cut grow_sector extend_evolution)
open InteractionLayerEvolve (cutWidth cutFrame clocks)
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open QueryCutLevel (Level)
open InteractionLayerWire (hamiltonian)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M d D w N G R m t n : ℕ} {V : CircuitPrinter.Family} {lib : Library}
  {X : Type} {δ : ℝ} {x y : FullFamily M d X}

def cutReordered (N : ℕ) (hd : 1 ≤ d) (hm : m ≤ Nat.clog 2 d)
    (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) (rs : Strips M d) (τ : Positive M → ℝ) (tag : X × Positive M → Bits n)
    (a : X → ℂ) (x : FullFamily M d X) :=
  let ho := Slot.ordered_perm M (Slot.widthsAt_perm hd hm)
  let enc := (Slot.realize (Slot.bits N) (cutWidth n M d)
    (Slot.orderedNodup M (Slot.widthsAt_valid hd hm).1) ho).trans
    (Slot.retag (Slot.bits N) (Slot.orderedNodup M (Slot.widthsAt_valid hd hm).1) f)
  collect a fun z => enc (cutFrame (Slot.bits N) (clocks (τ z.2)) (ordering M) (full rs z.2)
    m (sizes d m) (tag z) (inflate hd z.2.val (x z.2 z.1)))

theorem retag_pulse (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D) (hm : m ≤ Nat.clog 2 d)
    {rs : Strips M d} (hl : ∀ k, Level m (rs k)) {τ : Positive M → ℝ} {j : Fin 3}
    (hb : ∀ k, Branch D w j (rs k) (τ k) (x k) (y k))
    (tag : X × Positive M → Bits n) (a : X → ℂ)
    (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) :
    Pointwise (Slot.depthGrid V t N D M d m (cutWidth n M d))
      (cutReordered N hd hm f rs τ tag a (phased rs j x))
      (cutReordered N hd hm f rs τ tag a (phased rs j y))
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  have hs (z : X × Positive M) :
      ∃ u : QueryFlow.Sector (QuerySegmentsTemplate.sector (ordering M) (full rs z.2) w),
        QueryFlow.embed (ordering M) _ u =
        inflate hd z.2.val (phased rs j x z.2 z.1) := by
    obtain ⟨v,hv⟩ := (hb z.2).initial z.1
    obtain ⟨u,hu⟩ := grow_sector (rs:=rs z.2) (w:=w) hd z.2.val (source z.2.val.val) v
    exact ⟨u,hu.trans (congrArg (inflate hd z.2.val) hv)⟩
  choose u hu using hs
  have ht (z : X × Positive M) :
      QueryPrecision.evolution (hamiltonian (full rs z.2)) D (τ z.2)
        (QueryFlow.embed (ordering M) _ (u z)) =
        inflate hd z.2.val (phased rs j y z.2 z.1) := by
    rw [hu]
    exact (extend_evolution (rs:=rs z.2) hd z.2.val (hb z.2).valid.1 D (τ z.2)
      (phased rs j x z.2 z.1)).symm.trans
        (congrArg (inflate hd z.2.val) ((hb z.2).result z.1))
  have hp := Slot.retag_depth hi hg hd hD hm (fun _ : X × Positive M => ordering M)
    (rs:=fun z => full rs z.2)
    (fun z => lift_level (k:=z.2.val) (hl z.2))
    (fun z => ⟨lift_regular (k:=z.2.val) (hb z.2).valid.1,
      lift_static (k:=z.2.val) (static_of_cut (hb z.2).valid)⟩)
    (fun z => live_sizes (lift_level (k:=z.2.val) (hl z.2)))
    hw (fun z => τ z.2) (fun z => (hb z.2).clock) tag u a f
  simp only [ht] at hp
  simp only [hu] at hp
  exact shipment hp

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Lane Error
section

/-! Split the error into the two values of the selected bit. Within
each block the remaining control labels are orthogonal. This costs a
factor of two, independent of the number of clock values. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open scoped InnerProductSpace
open SchurControl (store energy)

variable {J : Type} [Fintype J] {τ : J → Bits a} {ε : ℝ}

def part (e : Layout n m a) (τ : J → Bits a) (k : Fin a) (s : Bool)
    (u : J → Space m) (j : J) :=
  if τ j k = s then slot e (clear (τ j) k) (u j) else 0

theorem part_energy (e : Layout n m a) (hτ : Function.Injective τ)
    (k : Fin a) (s : Bool) (u : J → Space m) :
    ‖∑ j, part e τ k s u j‖^2 ≤ ∑ j, ‖u j‖^2 := by
  rw [UniformDigit.pythagoras]
  · refine Finset.sum_le_sum fun j _ => ?_
    unfold part
    split
    · rw [LinearIsometry.norm_map]
    · rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]; exact sq_nonneg _
  intro i j hij
  unfold part
  by_cases hi : τ i k = s
  · by_cases hj : τ j k = s
    · rw [if_pos hi,if_pos hj]
      have hne : clear (τ i) k ≠ clear (τ j) k := by
        intro h
        apply hij
        apply hτ
        funext l
        by_cases hkl : l = k
        · rw [hkl,hi,hj]
        · simpa only [clear,if_neg hkl] using congrFun h l
      rw [← (Model.split e).inner_map_map,PiLp.inner_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [slot_block,slot_block]
      by_cases hl : l = clear (τ i) k
      · simp [hl,hne]
      · simp [hl]
    · simp [hj]
  · simp [hi]

theorem sum_error (e : Layout n m a) (hτ : Function.Injective τ)
    (k : Fin a) (x : J → Space b) (u : J → Space m) (hε : 0 ≤ ε)
    (he : ∀ j, ‖u j‖ ≤ ε*‖x j‖) :
    ‖∑ j, slot e (clear (τ j) k) (u j)‖ ≤ 2*ε*‖store τ x‖ := by
  have h (s : Bool) : ‖∑ j, part e τ k s u j‖ ≤ ε*‖store τ x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ε*‖store τ x‖)).mp
    apply (part_energy e hτ k s u).trans
    rw [mul_pow,energy τ hτ,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (he j) _
  rw [mul_assoc,two_mul]
  refine le_trans ?_ (add_le_add (h false) (h true))
  have hs : (∑ j, slot e (clear (τ j) k) (u j)) =
      (∑ j, part e τ k false u j) + (∑ j, part e τ k true u j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h' : τ j k <;> simp [part,h']
  rw [hs]
  exact norm_add_le _ _

theorem attach_step (c : Σ n, Circuit n) (hτ : Function.Injective τ)
    (k : Fin a) (x y : J → Space (b+n)) (hε : 0 ≤ ε) (hw : b+(1+n) ≤ c.1)
    (he : ∀ j, step c (insert b n (τ j k) (x j)) (insert b n (τ j k) (y j)) (ε*‖x j‖)) :
    step (attach a b k.val c) (store τ x) (store τ y) (2*ε*‖store τ x‖) := by
  have hp : a+(b+n) ≤ a+c.1 := by omega
  let W := wiring a b k.val c.1
  let f := fun j z => ReachPad hw (insert b n (τ j k) z)
  let u := fun j => run c.2 (f j (x j)) - f j (y j)
  refine ⟨hp,?_⟩
  change ‖run (place W c.2) (ReachPad hp (store τ x)) - ReachPad hp (store τ y)‖ ≤ _
  have hx (z : J → Space (b+n)) : ReachPad hp (store τ z) =
      ∑ j, slot W (clear (τ j) k) (f j (z j)) := by
    rw [store,map_sum]
    exact Finset.sum_congr rfl fun j _ => (place_vector (τ j) (z j) k hw hp).symm
  rw [hx,hx,map_sum,← Finset.sum_sub_distrib]
  simp only [slot_run,← map_sub]
  apply sum_error W hτ k x u hε
  intro j
  obtain ⟨_,h⟩ := he j
  exact h

end FourierSchur.CircuitPrinter.Planes

end
end

-- Interaction Layer General Grid
section

/-! A row contains many calls at a common digit width. Accumulate the
individual gate defects within each row, then compare its endpoint to
the analytic row exactly once. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical CircuitPrinter InteractionLayerNext
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerLedger (err wide_precision)
open InteractionLayerLedger.Comb (band_price)
open scoped Classical

variable {n w rows times groups q i j : ℕ} {ε δ : ℝ} {U : Family}

theorem stream_run {f : Family} {r : ℕ} (x : ℕ → Space n) (hn : n ≤ w+1)
    (hs : ∀ i < r, (f i).1 ≤ w+1 ∧ step (f i) (x i) (x (i+1)) ε) :
    step (stream w r f) (x 0) (x r) (r*ε) :=
  ⟨hn,stream_step x hn hs⟩

theorem row_run (x : ℕ → Space n) (hn : n ≤ w+1)
    (h : ∀ c < times, ∀ b < groups,
      let v := U (itemKey q i j rows c b)
      v.1 ≤ w+1 ∧ step v (x (c*groups+b)) (x (c*groups+b+1)) ε) :
    let f := fun c => stream w groups fun b => U (itemKey q i j rows c b)
    step (stream w times f) (x 0) (x (times*groups)) (times*(groups*ε)) := by
  intro f
  have hc (c : ℕ) (h' : c < times) :
      (f c).1 ≤ w+1 ∧ step (f c) (x (c*groups)) (x ((c+1)*groups)) (groups*ε) := by
    refine ⟨le_rfl,?_⟩
    have hh := stream_run (f:=fun b => U (itemKey q i j rows c b))
      (fun b => x (c*groups+b)) hn (h c h')
    simpa only [Nat.add_zero,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using hh
  simpa only [Nat.zero_mul] using stream_run (f:=f) (fun c => x (c*groups)) hn hc

theorem slab_run (x : ℕ → Space n) (y : ℕ → ℕ → Space n) (hn : n ≤ w+1)
    (hstart : ∀ r < rows, y r 0 = x r)
    (hend : ∀ r < rows, ‖y r (times*groups) - x (r+1)‖ ≤ δ)
    (h : ∀ r < rows, ∀ c < times, ∀ b < groups,
      let v := U (itemKey q i j r c b)
      v.1 ≤ w+1 ∧ step v (y r (c*groups+b)) (y r (c*groups+b+1)) ε) :
    step (slab U w rows times groups (placeKey q i j)) (x 0) (x rows)
      (rows*(δ+times*(groups*ε))) := by
  let f := fun r => stream w times fun c => stream w groups fun b => U (itemKey q i j r c b)
  apply stream_run (f:=f) x hn
  intro r hr
  obtain ⟨hp,he⟩ := row_run (y r) hn (h r hr)
  rw [hstart r hr] at he
  refine ⟨le_rfl,hp,?_⟩
  rw [add_comm δ]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad hp (y r (times*groups))) _).trans
    (add_le_add he ?_)
  erw [← map_sub,LinearIsometry.norm_map]
  exact hend r hr

def slotError (N M d D : ℕ) (δ : ℝ) :=
  (capBill M:ℝ) * (δ + roundoff (slotBits N) M d D)

variable {M d D L N r : ℕ}

def Sufficient (L N r : ℕ) := (r = 10 ∧ N = L) ∨ multiplier r * L ≤ N

theorem accuracy (hn : Sufficient L N r)
    (hδ : δ ≤ Real.exp (-callExponent target 1 10*N)) :
    callBits L target 1 r ≤ slotBits N ∧
      δ ≤ Real.exp (-callExponent target 1 r * L) := by
  rcases hn with ⟨rfl,rfl⟩|hn
  · exact ⟨le_rfl,hδ⟩
  · exact enough hn hδ

theorem total_error (hL : threshold target 1 r ≤ L)
    (hn : Sufficient L N r) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hD : 0 < D) (hδ : δ ≤ Real.exp (-callExponent target 1 10*N)) :
    ((L^6:ℕ):ℝ) * (err L (1+4) + iterations L r * (bandSize M d * slotError N M d D δ))
      ≤ Real.exp (-5*L) := by
  have hb : bandSize M d ≤ L^8 := (size_eq M d).trans_le (band_price (A:=(1:ℝ)+4) hL hm hd)
  obtain ⟨hq,hδ'⟩ := accuracy hn hδ
  have h := wide_precision (A:=(1:ℝ)+4) hL hm hd hD hb hδ'
  have hround := rounded hq M d D
  rw [show (5:ℝ) = 1+4 by norm_num]
  rw [slotError]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,mul_assoc,← mul_add] at h
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hround) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) h

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Lookup
section

/-! Two unequal-width banks of updates and requests. Retain the history
only on an exact match, so unmatched slots have zero digits. The TM
accesses the answer and the final per-request mux separately. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform A2TM EffectiveLibraryBits
open LabelRankJoin (Source lookup)
variable {n m k a b : ℕ} {X Y A : DataBank} {v : ℕ → Bool}

def Carries (v : ℕ → Bool) {k a : ℕ} (X : DataBank) (x : Fin k → RoutingRecord.Word a) :=
  ∀ i, Encodes v a (X i.val) (x i).val

theorem raiseBank {t : ℕ} (hx : Available n m b X) (ht : n ≤ t) : Available t m b X :=
  fun i hi => (hx i hi).weaken ht

def lookupCount (m k a b : ℕ) := 2+(answerCost (m+k) a b+4*b*k)
def payloads (n m : ℕ) (Y : DataBank) := mixBanks m Y (fun _ => fixedWord n 0)
def lookupFlag (n m k a b i : ℕ) := answerAddr (n+2) (m+k) a b (m+i)
def lookupBase (n m k a b i : ℕ) := n+2+answerCost (m+k) a b+4*b*i
def lookupBank (n m k a b i : ℕ) := moved (lookupBase n m k a b i)
def lookupRows (n m k a b : ℕ) (X Y A : DataBank) :=
  let tags := mixKeys n m X A
  let data := payloads n m Y
  concatAt 2 firstPair (concatAt (answerCost (m+k) a b)
    (answerRows (n+2) (m+k) a b tags data)
    (tile (4*b) fun i => moveRows (lookupBase n m k a b i) (lookupFlag n m k a b i)
      (historyBank (n+2) (m+k) a b tags data (m+i)) (fixedWord n 0)))

theorem lookup_ready (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    ReadyRows (n+2) (a+1) b (m+k) (mixKeys n m X A) (payloads n m Y) := by
  refine ⟨?_,mixBanks_ready (raiseBank hp.2 (Nat.le_add_right ..))
      (fun _ _ => fixedWord_safe _ _ _)⟩
  intro i hi
  rw [Nat.add_comm a 1]
  exact join_safe (fixedWord_safe _ _ _)
    ((mixBanks_ready hp.1 hq i hi).weaken (Nat.le_add_right _ _))

theorem lookup_safe (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Live n (lookupCount m k a b) (lookupRows n m k a b X Y A) := by
  have h := lookup_ready hp hq
  refine concat_safe (firstPair_safe _) (concat_safe (answer_safe h) ?_)
  obtain ⟨hf,hw⟩ := answer_before h
  apply tile_safe
  intro i hi
  exact move_safe ((hw (m+i) (by omega)).weaken (Nat.le_add_right ..))
    ((fixedWord_safe n 0 b).weaken (by omega)) ((hf (m+i) (by omega)).trans_le (Nat.le_add_right ..))

theorem lookup_before (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Accepts (n+lookupCount m k a b) k (lookupFlag n m k a b) ∧
    Available (n+lookupCount m k a b) k b (lookupBank n m k a b) := by
  rw [lookupCount,← Nat.add_assoc,← Nat.add_assoc]
  constructor
  · intro i hi
    exact ((answer_before (lookup_ready hp hq)).1 (m+i) (by omega)).trans_le (Nat.le_add_right ..)
  · intro i hi
    refine (moved_before (lookupBase n m k a b i) b).weaken ?_
    rw [lookupBase,Nat.add_assoc _ (4*b*i),← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem lookup_inputs {r : Source a b m k} (hp : RecordInputs v r.1 X Y)
    (hq : Carries v A r.2) (hz : FixedPair v n) :
    RecordInputs v (LabelRankJoin.input r) (mixKeys n m X A) (payloads n m Y) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [LabelRankJoin.input_left,mixKeys,payloads,mixBanks,Fin.val_castAdd,if_pos i.isLt]
    exact ⟨pack_value false hz (hp i).1,(hp i).2⟩
  | right i =>
    simp only [LabelRankJoin.input_right,mixKeys,payloads,mixBanks,Fin.val_natAdd,
      if_neg (Nat.not_lt.mpr (Nat.le_add_right m i.val)),Nat.add_sub_cancel_left]
    exact ⟨pack_value true hz (hq i),fixedWord_run hz _ _⟩

theorem lookup_run (r : Source a b m k) (hp : RecordInputs v r.1 X Y)
    (hq : Carries v A r.2)
    (hr : Runs n (lookupCount m k a b) (lookupRows n m k a b X Y A) v) (i : Fin k) :
    v (lookupFlag n m k a b i.val) = (lookup r i).1 ∧
    Encodes v b (lookupBank n m k a b i.val) (lookup r i).2.val := by
  obtain ⟨hz,ht⟩ := concat_run hr
  obtain ⟨ha,hb⟩ := concat_run ht
  have h := firstPair_run hz
  obtain ⟨hf,hw⟩ := answer_action (lookup_inputs (r:=r) hp hq h) ha (Fin.natAdd m i)
  refine ⟨hf,?_⟩
  have he := move_result (tile_run hb i.val i.isLt) hw (fixedWord_run h 0 b)
  change v (lookupFlag n m k a b i.val) = (lookup r i).1 at hf
  change Encodes v b _ (if v (lookupFlag n m k a b i.val)
    then (SortedJoin.answer (LabelRankJoin.input r) (Fin.natAdd m i)).2.2.2.val else 0) at he
  rw [hf] at he
  change Encodes v b _ (if (lookup r i).1
    then (SortedJoin.answer (LabelRankJoin.input r) (Fin.natAdd m i)).2.2.2 else
      (0 : RoutingRecord.Word b)).val
  split <;> rename_i hi
  · rw [if_pos hi] at he
    exact he
  · rw [if_neg hi] at he
    exact he

end FourierSchur.RegisterLoading

end
end

-- Register Loading Rack
section

/-! Consecutive bands in the same order as the pulsed jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model Control SmallUniform InteractionLayerNext InteractionLayerNext.Slot
variable {p M n k j K : ℕ} {v : ℕ → Bool} {A : ℕ → ℕ}

def Peek (v : ℕ → Bool) (A : ℕ → ℕ) (a : ℕ) (z : Bits n) :=
  Reads v (fun i => A (a+i)) z

theorem peek_pair (x : Bits k) (z : Bits n) (a : ℕ) :
    Peek v A a (pack (flat k n) z x) ↔ Peek v A a x ∧ Peek v A (a+k) z := by
  have h (i : Fin n) : a+((flat k n) (.inr i)).val = a+k+i.val := by
    change a+(k+i.val) = _
    exact (Nat.add_assoc _ _ _).symm
  constructor
  · intro hh
    constructor
    · intro i
      exact (hh ((flat k n) (.inl i))).trans (pack_left _ _ _ _)
    · intro i
      have hl := (hh ((flat k n) (.inr i))).trans (pack_right _ _ _ _)
      change v (A (a+((flat k n) (.inr i)).val)) = _ at hl
      rw [h] at hl
      exact hl
  · rintro ⟨hx,hz⟩ i
    obtain ⟨i,rfl⟩ := (flat k n).surjective i
    rcases i with i|i
    · rw [pack_left]
      exact hx i
    · rw [pack_right]
      change v (A (a+((flat k n) (.inr i)).val)) = _
      rw [h]
      exact hz i

noncomputable def Seen (v : ℕ → Bool) (A : ℕ → ℕ) (u : Payload p) (a : ℕ) : List Item → Prop
  | [] => True
  | g::l => Peek v A a (u g) ∧ Seen v A u (a+width p g.K g.j) l

theorem seen_append (u : Payload p) (a : ℕ) (l r : List Item) :
    Seen v A u a (l++r) ↔ Seen v A u a l ∧ Seen v A u (a+footprint p l) r := by
  induction l generalizing a with
  | nil => simp [Seen,footprint]
  | cons g l ih =>
    rw [List.cons_append,Seen,ih,Seen]
    simp only [footprint,List.map_cons,List.sum_cons,Nat.add_assoc,and_assoc]

theorem peek_iff (u : Payload p) (z : Bits n) (a : ℕ) (l : List Item) :
    Peek v A a (rows₀ p u z l) ↔ Seen v A u a l ∧ Peek v A (a+footprint p l) z := by
  induction l generalizing a with
  | nil => simp [rows₀,Seen,footprint]; rfl
  | cons g l ih =>
    change Peek v A a (pack (flat (width p g.K g.j) (Slot.span p n l))
      (rows₀ p u z l) (u g)) ↔ _
    rw [peek_pair,ih,Seen]
    simp only [footprint,List.map_cons,List.sum_cons,Nat.add_assoc,and_assoc]

theorem succ_all {f : ℕ → Prop} (n : ℕ) :
    ((∀ i < n, f i) ∧ f n) ↔ ∀ i < n+1, f i := by
  constructor
  · rintro ⟨h,h'⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|rfl
    · exact h _ he
    · exact h'
  · intro h
    exact ⟨fun i hi => h i (by omega),h n (by omega)⟩

theorem seen_copies (u : Payload p) (a : ℕ) :
    Seen v A u a (copies M j K) ↔
      ∀ r < 4*M/K, Peek v A (a+width p K j*r) (u ⟨K,j,r⟩) := by
  unfold copies
  generalize 4*M/K = count
  induction count with
  | zero => simp [Seen]
  | succ count ih =>
    rw [List.range_succ,List.map_append,seen_append,ih,footprint_map,List.length_range,
      List.map_singleton,Seen,Nat.mul_comm count,Seen,and_true,← succ_all]

theorem seen_bands (u : Payload p) (a : ℕ) :
    Seen v A u a (perAlphabet M j) ↔
      ∀ i < bandCount M, ∀ r < gridCopies M i,
        Peek v A (a+subtotal p M j i+width p (bandK M i) j*r) (u ⟨bandK M i,j,r⟩) := by
  rw [perAlphabet_eq]
  generalize bandCount M = count
  induction count with
  | zero => simp [Seen]
  | succ count ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,seen_append,ih,
      footprint_bands,seen_copies,← succ_all]
    rfl

end FourierSchur.RegisterLoading.Rack

end
end

-- Register Loading Rack TM
section

/-! A bit of the compact bank is located by counting completed bands.
The binary summation visits at most one plus the binary length of M
entries. It does not enumerate individual jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot
open A2TM EffectiveLibraryBits EffectiveLibraryBinary
variable {p M n k j K x : ℕ} {v : ℕ → Bool}

def cursor (p M j x k : ℕ) :=
  ((List.range k).map fun i => if x < subtotal p M j i + slab p M j i then 0 else 1).sum

theorem cursor_succ (p M j x k : ℕ) :
    cursor p M j x (k+1) = cursor p M j x k +
      if x < subtotal p M j k + slab p M j k then 0 else 1 := by
  simp [cursor,List.range_succ]

theorem step (p M j k : ℕ) :
    subtotal p M j (k+1) = subtotal p M j k + slab p M j k := by
  simp [subtotal,List.range_succ]

theorem cursor_end (h : subtotal p M j k ≤ x) : cursor p M j x k = k := by
  induction k with
  | zero => simp [cursor]
  | succ k ih =>
    rw [step] at h
    rw [cursor_succ,if_neg (by omega),ih (by omega)]

theorem inside (h : x < subtotal p M j k) :
    let i := cursor p M j x k
    i < k ∧ subtotal p M j i ≤ x ∧ x < subtotal p M j i + slab p M j i := by
  dsimp only
  induction k with
  | zero => simp [subtotal] at h
  | succ k ih =>
    rw [step] at h
    rw [cursor_succ,if_pos h,Nat.add_zero]
    by_cases h' : x < subtotal p M j k
    · obtain ⟨hk,ht⟩ := ih h'
      exact ⟨by omega,ht⟩
    · rw [cursor_end (by omega)]
      exact ⟨by omega,by omega,h⟩

theorem cursor_here {i : ℕ} (hk : i < k) (hl : subtotal p M j i ≤ x)
    (hh : x < subtotal p M j i + slab p M j i) : cursor p M j x k = i := by
  have hm : Monotone (subtotal p M j) :=
    monotone_nat_of_le_succ (fun t => by rw [step]; omega)
  rw [← step] at hh
  obtain ⟨_,ha,hb⟩ := inside (hh.trans_le (hm hk))
  rw [← step] at hb
  rcases lt_trichotomy (cursor p M j x k) i with h|h|h
  · exact False.elim ((hb.trans_le (hm h)).not_ge hl)
  · exact h
  · exact False.elim ((hh.trans_le (hm h)).not_ge ha)

def taps (p M j : ℕ) (T : ℕ → DataBank) (x : ℕ) :=
  let i := cursor p M j x (bandCount M)
  interleave (width p (bandK M i) j) (T i) (x-beforeBand p M j i)

theorem before_eq {i : ℕ} (hi : i < bandCount M) :
    beforeBand p M j i = subtotal p M j i := by
  rw [beforeBand,ixBand,min_eq_left (Nat.le_of_lt_succ hi)]

theorem taps_safe {T : ℕ → DataBank} (hT : ∀ i < bandCount M,
    Available n (gridCopies M i) (width p (bandK M i) j) (T i)) :
    Accepts n (used p M j) (taps p M j T) := by
  intro x hx
  obtain ⟨hi,ha,hb⟩ := inside hx
  unfold taps
  dsimp only
  rw [before_eq hi]
  apply interleave_safe (hT _ hi)
  unfold slab at hb
  omega

theorem taps_seen {T : ℕ → DataBank} (u : Payload p) (hT : ∀ i < bandCount M,
    ∀ r < gridCopies M i, Reads v (T i r) (u ⟨bandK M i,j,r⟩)) :
    Seen v (taps p M j T) u 0 (perAlphabet M j) := by
  rw [seen_bands]
  intro i hi r hr b
  have hb : b.val < width p (bandK M i) j := b.isLt
  have he := Nat.mul_le_mul_left (width p (bandK M i) j) hr
  rw [Nat.mul_succ,Nat.mul_comm _ (gridCopies M i)] at he
  change v (taps p M j T (0+subtotal p M j i+width p (bandK M i) j*r+b.val)) = _
  rw [Nat.zero_add,Nat.add_assoc]
  let x := subtotal p M j i + (width p (bandK M i) j*r+b.val)
  have hc : cursor p M j x (bandCount M) = i := cursor_here hi
    (Nat.le_add_right _ _) (by unfold x slab; omega)
  unfold taps
  dsimp only
  unfold x at hc
  rw [hc,before_eq hi,Nat.add_sub_cancel_left,interleave_position _ _ _ hb]
  exact hT i hi r hr b

section
variable {α : Type} [Data α] {p M j x : α → ℕ}

theorem cursor_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) (hx : Fast x) :
    Fast (fun q => cursor (p q) (M q) (j q) (x q) (bandCount (M q))) := by
  unfold cursor
  apply fast_sum (bandCount_small hm)
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  have ha := subtotal_fast (hp.comp h.fst) (hm.comp h.fst) (hj.comp h.fst) hi
  have hb := slab_fast (hp.comp h.fst) (hm.comp h.fst) (hj.comp h.fst) hi.binary
  exact A2TM.choose (nat_lt.comp ((hx.comp h.fst).pair (nplus ha hb)))
    (fast_const 0) (fast_const 1)

end

theorem taps_fast {p M j : ℕ → ℕ} {T : ℕ → ℕ → DataBank}
    (hp : Fast p) (hm : Fast M) (hj : Fast j)
    (hT : ∀ {i : ℕ → ℕ}, Fast i → BinaryBank (fun q => T q (i q))) :
    TableBits (fun q => taps (p q) (M q) (j q) (T q)) := by
  intro x hx
  let i := fun q => cursor (p q) (M q) (j q) (x q) (bandCount (M q))
  have hi : Fast i := cursor_fast hp hm hj hx
  have hb : Fast (fun q => beforeBand (p q) (M q) (j q) (i q)) :=
    subtotal_fast hp hm hj (bandShift_small hm hi)
  have hw := width_fast hp (bandK_fast hm hi) hj
  have he := nat_sub.comp (hx.pair hb)
  unfold taps
  dsimp only
  exact interleave_fast (B:=fun q => T q (i q)) hw (hT hi) he

end FourierSchur.RegisterLoading.Rack

end
end

-- Register Loading Rack Join
section

/-! Joining two alphabets and the final spectator to the compact bank. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot
variable {p M n j m a b : ℕ} {v : ℕ → Bool} {A B : ℕ → ℕ} {l r : List Item}
    {u : Payload p}

theorem Seen.shift (hs : Seen v A u a l)
    (h : ∀ i < footprint p l, B (b+i) = A (a+i)) : Seen v B u b l := by
  induction l generalizing a b with
  | nil => trivial
  | cons g l ih =>
    rw [Seen] at hs ⊢
    rw [show footprint p (g :: l) = width p g.K g.j + footprint p l by simp [footprint]] at h
    constructor
    · intro i
      exact (congrArg v (h i.val (i.isLt.trans_le (Nat.le_add_right _ _)))).trans (hs.1 i)
    · apply ih hs.2
      intro i hi
      rw [Nat.add_assoc,Nat.add_assoc]
      exact h _ (Nat.add_lt_add_left hi _)

theorem Seen.concat (hl : Seen v A u 0 l) (hr : Seen v B u 0 r) :
    Seen v (joinAt (footprint p l) A B) u 0 (l++r) := by
  rw [seen_append,Nat.zero_add]
  constructor
  · exact hl.shift (by intro i hi; rw [Nat.zero_add,joinAt,if_pos hi])
  · exact hr.shift (by intro i hi; rw [Nat.zero_add,joinAt,if_neg (by omega),Nat.add_sub_cancel_left])

theorem Seen.result {z : Bits n} (hl : Seen v A u 0 l) (hz : Reads v B z) :
    Reads v (joinAt (footprint p l) A B) (rows₀ p u z l) := by
  have hp : Peek v (joinAt (footprint p l) A B) 0 (rows₀ p u z l) := by
    rw [peek_iff,Nat.zero_add]
    constructor
    · exact hl.shift (by intro i hi; rw [Nat.zero_add,joinAt,if_pos hi])
    · intro i
      dsimp only
      rw [joinAt,if_neg (by omega),Nat.add_sub_cancel_left]
      exact hz i
  simpa only [Peek,Nat.zero_add] using hp

theorem finish_safe (l : List Item) (ha : Accepts n (footprint p l) A) (hb : Accepts n m B) :
    Accepts n (Slot.span p m l) (joinAt (footprint p l) A B) := by
  rw [span_sum]
  exact join_safe ha hb

end FourierSchur.RegisterLoading.Rack

end
end

-- Register Loading Rack Rows
section

/-! Reusing a fixed number of NAND rows per band. Unused rows are
fixed zeros and all address bounds refer to the actual padded bank. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot
open A2TM EffectiveLibraryBits
variable {n t s m : ℕ} {v : ℕ → Bool} {R : ℕ → ℕ → ℕ → Step} {T : ℕ → ℕ}

def rows (n s : ℕ) (T : ℕ → ℕ) (R : ℕ → ℕ → ℕ → Step) :=
  tile s fun i => concatAt (T i) (R i (n+s*i)) (fun _ => fixedStep false)

theorem rows_safe (h : ∀ i < m, Live (n+s*i) (T i) (R i (n+s*i))) :
    Live n (s*m) (rows n s T R) := by
  unfold rows
  apply tile_safe
  intro i hi j hj
  rw [concatAt]
  split
  · exact h i hi j (by omega)
  · simp [permitted,fixedStep]

theorem rows_run (h : Runs n (s*m) (rows n s T R) v) (i : ℕ) (hi : i < m)
    (ht : T i ≤ s) : Runs (n+s*i) (T i) (R i (n+s*i)) v := by
  intro j hj
  unfold rows at h
  have hh := tile_run h i hi j (hj.trans_le ht)
  rw [concatAt,if_pos hj] at hh
  exact hh

theorem within (n : ℕ) {i : ℕ} (hi : i < m) (ht : t ≤ s) :
    n+s*i+t ≤ n+s*m := by
  have he := Nat.mul_le_mul_left s hi
  rw [Nat.mul_succ] at he
  omega

section
variable {α : Type} [Data α] {n s : α → ℕ} {T : α → ℕ → ℕ} {R : α → ℕ → ℕ → ℕ → Step}

theorem rows_fast (hn : Fast n) (hs : Fast s) (ht : TableBits T)
    (hr : ∀ {i k : α → ℕ}, Fast i → Fast k → TableRows (fun q => R q (i q) (k q))) :
    TableRows (fun q => rows (n q) (s q) (T q) (R q)) := by
  intro j hj
  unfold rows
  apply tile_fast hs hj
  intro i b hi hb
  exact concat_fast (g:=fun _ _ => fixedStep false) (ht hi)
    (hr hi (nplus hn (nprod hs hi))) (fun {_} _ => fast_fixed (fast_const false)) hb

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Register Loading Rack Pair
section

/-! Joining compact addresses of the distinct alphabet sizes before the
retained spectator. The second address aliases the first if sizes agree. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot
open A2TM EffectiveLibraryBits
variable {p M f g n m : ℕ} {v : ℕ → Bool} {A B Z : ℕ → ℕ} {u : Payload p} {z : Bits m}

def secondAt (p M f g : ℕ) := if f=g then 0 else used p M f
def coalesce (p M f g : ℕ) (A B : ℕ → ℕ) :=
  if f=g then A else joinAt (used p M f) A B
def links (p M f g : ℕ) (A B Z : ℕ → ℕ) :=
  joinAt (footprint p (orderedTable M (two f g))) (coalesce p M f g A B) Z

theorem links_before (ha : Accepts n (used p M f) A) (hb : Accepts n (used p M g) B)
    (hz : Accepts n m Z) :
    Accepts n (Slot.span p m (orderedTable M (two f g))) (links p M f g A B Z) := by
  unfold links
  apply finish_safe _ _ hz
  rw [two_eq,coalesce]
  split
  · simpa only [orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      footprint_perAlphabet] using ha
  · simpa only [orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      footprint_append,footprint_perAlphabet] using join_safe ha hb

theorem links_read (ha : Seen v A u 0 (perAlphabet M f)) (hb : Seen v B u 0 (perAlphabet M g))
    (hz : Reads v Z z) :
    Reads v (links p M f g A B Z) (rows₀ p u z (orderedTable M (two f g))) := by
  unfold links
  apply Seen.result _ hz
  rw [two_eq,coalesce]
  split
  · simpa only [orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil] using ha
  · simpa only [orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      footprint_perAlphabet] using ha.concat hb

theorem open_links (h : Peek v A 0 (rows₀ p u z (orderedTable M (two f g)))) :
    Seen v A u 0 (perAlphabet M f) ∧
    Seen v A u (secondAt p M f g) (perAlphabet M g) ∧
    Peek v A (footprint p (orderedTable M (two f g))) z := by
  rw [peek_iff,Nat.zero_add] at h
  rcases h with ⟨hs,hz⟩
  suffices h : Seen v A u 0 (perAlphabet M f) ∧
      Seen v A u (secondAt p M f g) (perAlphabet M g) from ⟨h.1,h.2,hz⟩
  rw [two_eq] at hs
  by_cases he : f = g
  · subst g
    simp only [if_pos rfl,orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hs
    simpa [secondAt] using hs
  · simp only [if_neg he,orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      seen_append,Nat.zero_add,footprint_perAlphabet] at hs
    simpa only [secondAt,if_neg he] using hs

section
variable {p M f g : ℕ → ℕ} {A B Z : ℕ → ℕ → ℕ}

theorem secondAt_fast (hp : Fast p) (hm : Fast M) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => secondAt (p q) (M q) (f q) (g q)) :=
  A2TM.choose (p:=fun q => f q = g q) (EffectiveLibraryBinary.nat_eq.comp (hf.pair hg))
    (fast_const 0) (used_fast hp hm hf)

theorem pair_fast (hp : Fast p) (hm : Fast M) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => footprint (p q) (orderedTable (M q) (two (f q) (g q)))) := by
  have ht := two_span_fast hp (fast_const 0) hm hf hg
  simpa only [span_sum,Nat.add_zero,footprint] using ht

theorem links_fast (hp : Fast p) (hm : Fast M) (hf : Fast f) (hg : Fast g)
    (ha : TableBits A) (hb : TableBits B) (hz : TableBits Z) :
    TableBits (fun q => links (p q) (M q) (f q) (g q) (A q) (B q) (Z q)) := by
  have he : TableBits (fun q => coalesce (p q) (M q) (f q) (g q) (A q) (B q)) := by
    intro i hi
    have ht := A2TM.choose (p:=fun q => f q = g q)
      (EffectiveLibraryBinary.nat_eq.comp (hf.pair hg)) (ha hi) (joinAt_fast (used_fast hp hm hf) ha hb hi)
    simpa only [coalesce,ite_apply] using ht
  exact fun {_} hi => joinAt_fast (pair_fast hp hm hf hg) he hz hi

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Ordering Inverse Rack
section

/-! The two projections of a row use the same slot addresses. Every
capacity and side occurs at a unique entry, including the last band. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot RegisterLoading.Rack
open A2TM EffectiveLibraryBits
variable {M n j p i a k : ℕ} {v : ℕ → Bool} {R : ℕ → ℕ}

def entryCount (M : ℕ) := 2*bandCount M
def entryK (M i : ℕ) := bandK M (i/2)
def entrySide (i : ℕ) := decide (i%2 = 1)

theorem entry_lt (hi : i < entryCount M) : i/2 < bandCount M := by
  unfold entryCount at hi
  omega

theorem entry_exists (hk : k ∈ QueryCapacity.buckets M) (c : Bool) :
    ∃ i < entryCount M, entryK M i = k ∧ entrySide i = c := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (mem_bands.mpr hk)
  replace ht := List.mem_range.mp ht
  unfold entryCount entryK entrySide
  cases c
  · exact ⟨2*t,by omega,by rw [show 2*t/2 = t by omega],decide_eq_false (by omega)⟩
  · exact ⟨2*t+1,by omega,by rw [show (2*t+1)/2 = t by omega],decide_eq_true (by omega)⟩

theorem entry_inj (hi : i < entryCount M) (hk : k < entryCount M)
    (he : entryK M i = entryK M k) (hc : entrySide i = entrySide k) : i = k := by
  have hb : i/2 = k/2 := by
    rw [← bandK_log (entry_lt hi),← bandK_log (entry_lt hk)]
    exact congrArg (Nat.clog 2) he
  have hs : i%2 = 1 ↔ k%2 = 1 := by
    simpa [entrySide] using congrArg (· = true) hc
  omega

def slotBank (R : ℕ → ℕ) (a p M j i t b : ℕ) :=
  R (a+beforeBand p M j (i/2)+width p (entryK M i) j*t+b)

theorem slot_safe (hs : Accepts n (used p M j) (fun b => R (a+b)))
    (hi : i < entryCount M) :
    Available n (4*M/entryK M i) (width p (entryK M i) j) (slotBank R a p M j i) := by
  have hi' := entry_lt hi
  have hm : Monotone (subtotal p M j) :=
    monotone_nat_of_le_succ (fun t => by rw [RegisterLoading.Rack.step]; omega)
  have hh : subtotal p M j (i/2 + 1) ≤ used p M j := hm hi'
  rw [RegisterLoading.Rack.step,slab] at hh
  intro t ht b hb
  have he := Nat.mul_le_mul_left (width p (bandK M (i/2)) j) (show t+1 ≤ gridCopies M (i/2) from ht)
  rw [Nat.mul_succ,Nat.mul_comm _ (gridCopies M (i/2))] at he
  unfold entryK at hb
  rw [slotBank,before_eq hi',Nat.add_assoc a,Nat.add_assoc a]
  apply hs
  unfold entryK
  omega

theorem slot_seen {u : Payload p}
    (ht : Seen v R u a (perAlphabet M j)) (hi : i < entryCount M)
    (t : Fin (4*M/entryK M i)) :
    Reads v (slotBank R a p M j i t.val) (u ⟨entryK M i,j,t.val⟩) := by
  have he := (seen_bands _ _).mp ht _ (entry_lt hi) _ t.isLt
  intro b
  rw [slotBank,before_eq (entry_lt hi)]
  exact he b

theorem slot_read {u : Payload p} {l : List Item} {z : Bits k}
    (ht : Peek v R a (rows₀ p u z (perAlphabet M j ++ l))) (hi : i < entryCount M)
    (t : Fin (4*M/entryK M i)) :
    Reads v (slotBank R a p M j i t.val) (u ⟨entryK M i,j,t.val⟩) := by
  obtain ⟨h,_⟩ := (peek_iff _ _ _ _).mp ht
  have hh := ((seen_append _ _ _ _).mp h).1
  exact slot_seen hh hi t

section
variable {a p M j i : ℕ → ℕ} {R : ℕ → ℕ → ℕ}

theorem entryCount_fast (hm : Fast M) : Fast (fun q => entryCount (M q)) :=
  nprod (fast_const 2) (bandCount_fast hm)
theorem entryK_fast (hm : Fast M) (hi : Fast i) : Fast (fun q => entryK (M q) (i q)) :=
  bandK_fast hm (TMDiv.nat_div.comp (hi.pair (fast_const 2)))
theorem entrySide_fast (hi : Fast i) : Fast (fun q => entrySide (i q)) :=
  EffectiveLibraryBinary.nat_eq.comp
    ((TMDiv.nat_mod.comp (hi.pair (fast_const 2))).pair (fast_const 1))
theorem slotBank_fast (hr : TableBits R) (ha : Fast a) (hp : Fast p) (hm : Fast M)
    (hj : Fast j) (hi : Fast i) :
    BinaryBank (fun q => slotBank (R q) (a q) (p q) (M q) (j q) (i q)) := by
  have hd := TMDiv.nat_div.comp (hi.pair (fast_const 2))
  have hb : Fast (fun q => beforeBand (p q) (M q) (j q) (i q/2)) :=
    subtotal_fast hp hm hj (bandShift_small hm hd)
  intro t ht b hbit
  exact hr (nplus (nplus (nplus ha hb) (nprod (width_fast hp (entryK_fast hm hi) hj) ht)) hbit)
end

end FourierSchur.OrderingInverse

end
end

-- Ordering Inverse Blend
section

/-! Select a recovered letter, or the retained idle digit. Both alphabet
sizes may refer to the same physical bank. The second result has priority. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform RegisterLoading.Rack
open A2TM EffectiveLibraryBits

variable {n w m : ℕ} {F G : ℕ → ℕ} {X Y Z : DataBank} {v : ℕ → Bool}
def blendCount (m w : ℕ) := (4*w+4*w)*m
def blendRows (n w : ℕ) (F G : ℕ → ℕ) (X Y Z : DataBank) :=
  tile (4*w+4*w) fun i =>
    let a := n+(4*w+4*w)*i
    concatAt (4*w) (moveRows a (F i) (X i) (Z i))
      (moveRows (a+4*w) (G i) (Y i) (moved a))
def blendWord (n w i : ℕ) := moved (n+(4*w+4*w)*i+4*w)

theorem blend_safe (hf : Accepts n m F) (hg : Accepts n m G)
    (hx : Available n m w X) (hy : Available n m w Y) (hz : Available n m w Z) :
    Live n (blendCount m w) (blendRows n w F G X Y Z) := by
  apply tile_safe
  intro i hi
  have h := Nat.le_add_right n ((4*w+4*w)*i)
  have h' := h.trans (Nat.le_add_right _ (4*w))
  exact concat_safe (move_safe ((hx i hi).weaken h) ((hz i hi).weaken h) ((hf i hi).trans_le h))
    (move_safe ((hy i hi).weaken h') (moved_before _ _) ((hg i hi).trans_le h'))

theorem blend_before (n m w : ℕ) : Available (n+blendCount m w) m w (blendWord n w) := by
  intro i hi
  exact (moved_before _ _).weaken ((Nat.add_assoc _ _ _).trans_le (within n hi le_rfl))

theorem blend_read {x : Bits w} (h : Runs n (blendCount m w) (blendRows n w F G X Y Z) v)
    (i : Fin m) (hx : v (F i.val) = true → Reads v (X i.val) x)
    (hy : v (G i.val) = true → Reads v (Y i.val) x)
    (hz : v (F i.val) ≠ true → v (G i.val) ≠ true → Reads v (Z i.val) x) :
    Reads v (blendWord n w i.val) x := by
  obtain ⟨ha,hb⟩ := concat_run (tile_run h i.val i.isLt)
  intro b
  rw [blendWord,move_action hb b.val b.isLt,move_action ha b.val b.isLt]
  split
  · exact hy ‹_› b
  · split
    · exact hx ‹_› b
    · exact hz ‹_› ‹_› b

section
variable {l e g : ℕ → ℕ} {T U : ℕ → ℕ → ℕ} {P Q V : ℕ → DataBank}

theorem blendCount_fast (hm : Fast e) (hw : Fast g) :
    Fast (fun q => blendCount (e q) (g q)) :=
  nprod (nplus (nprod (fast_const 4) hw) (nprod (fast_const 4) hw)) hm
theorem blendWord_fast (hn : Fast l) (hw : Fast g) :
    BinaryBank (fun q => blendWord (l q) (g q)) := by
  have hs := nprod (fast_const 4) hw
  exact fun {_} hi {_} hb => moved_fast (nplus (nplus hn (nprod (nplus hs hs) hi)) hs) hb
theorem blendRows_fast (hn : Fast l) (hw : Fast g) (hf : TableBits T) (hg : TableBits U)
    (hx : BinaryBank P) (hy : BinaryBank Q) (hz : BinaryBank V) :
    TableRows (fun q => blendRows (l q) (g q) (T q) (U q) (P q) (Q q) (V q)) := by
  have hs := nprod (fast_const 4) hw
  intro r hr
  apply tile_fast (nplus hs hs) hr
  intro i k hi hk
  have ha := nplus hn (nprod (nplus hs hs) hi)
  exact concat_fast hs (fun {_} hj => move_fast ha (hf hi) (hx hi) (hz hi) hj)
    (fun {_} hj => move_fast (nplus ha hs) (hg hi) (hy hi) (fun {_} h => moved_fast ha h) hj) hk
end

end FourierSchur.OrderingInverse

end
end

-- Main Physical Binary
section

set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub)
open InteractionLayerWindow (clog_fast)
open SmallUniform (npow nplus)
variable {D B k m : ℕ}

def shift (D B : ℕ) := Nat.clog 2 D - Nat.clog 2 B - 1

theorem shift_fast {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b) :
    Fast (fun x => shift (a x) (b x)) :=
  nat_sub.comp ((nat_sub.comp ((clog_fast.comp ha).pair (clog_fast.comp hb))).pair (fast_const 1))

theorem upper (hB : 0 < B) : D ≤ 4 * B * 2 ^ shift D B := by
  have hc : 2 ^ Nat.clog 2 B ≤ 2 * B := by
    by_cases hb : B ≤ 1
    · rw [Nat.clog_of_right_le_one hb,pow_zero]
      omega
    have ht := Nat.pow_pred_clog_lt_self (b:=2) (by decide) (show 1 < B by omega)
    have hp : 0 < Nat.clog 2 B :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using (show 1 < B by omega))
    have he := Nat.mul_le_mul_left 2 ht.le
    rwa [← pow_succ',Nat.pred_eq_sub_one,Nat.sub_add_cancel hp] at he
  have hx : Nat.clog 2 D ≤ Nat.clog 2 B + 1 + shift D B := by unfold shift; omega
  refine (Nat.le_pow_clog (by decide : 1 < 2) D).trans ?_
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) hx).trans
  rw [pow_add,pow_succ]
  exact Nat.mul_le_mul_right _ (by omega)

theorem lower (h : 0 < shift D B) : 2 ^ shift D B * B < D := by
  have hx : shift D B + Nat.clog 2 B < Nat.clog 2 D := by
    unfold shift at *
    omega
  have ht := Nat.pow_lt_of_lt_clog hx
  rw [pow_add] at ht
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) B)) ht

theorem stretch {z : ℝ} (hb : 0 < B) (hz : 0 ≤ z) (hu : z ≤ 1) (hv : (D:ℝ)*z ≤ B) :
    (2:ℝ)^shift D B * z ≤ 1 := by
  by_cases h : 0 < shift D B
  · have he : (2:ℝ)^shift D B * B < D := by exact_mod_cast lower h
    apply (mul_le_mul_iff_left₀ (show 0 < (B:ℝ) by positivity)).mp
    nlinarith only [hv,mul_le_mul_of_nonneg_right he.le hz]
  · simpa [Nat.eq_zero_of_not_pos h] using hu

def unitTime (D B : ℕ) : ℝ := -((2:ℝ)^shift D B)⁻¹

theorem unitTime_valid (hb : 0 < B) :
    -1 ≤ unitTime D B ∧ unitTime D B ≤ 0 ∧ D*|unitTime D B| ≤ 4*(B:ℝ) := by
  have hp : (1:ℝ) ≤ 2 ^ shift D B := one_le_pow₀ (by norm_num)
  unfold unitTime
  refine ⟨neg_le_neg (inv_le_one_of_one_le₀ hp),neg_nonpos.mpr (by positivity),?_⟩
  rw [abs_neg,abs_of_pos (by positivity),← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast upper (D:=D) hb)

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Rotate
section

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model RetainedRegisters EffectiveLibraryBits
open SmallUniform (nplus)
variable {J : Type} {a k D B : ℕ} {τ : J → Bits a}

def spin (a : ℕ) (k : ℕ) : Equiv.Perm (Fin a) :=
  Nat.rec (motive:=fun _ => Equiv.Perm (Fin a))
    (Equiv.refl _) (fun _ f => (finRotate a).trans f) k

theorem spin_value (i : Fin a) : (spin a k i).val = (i.val + k) % a := by
  induction k generalizing i with
  | zero => simp [spin,Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    cases a with
    | zero => exact Fin.elim0 i
    | succ a =>
      change (spin (a+1) k (finRotate (a+1) i)).val = _
      rw [ih,finRotate_apply,Fin.val_add,Nat.mod_add_mod]
      rw [Fin.val_one',← Nat.mod_add_mod (i.val + 1 % (a+1)) (a+1) k,Nat.add_mod_mod,Nat.mod_add_mod]
      congr 1
      omega

theorem spin_index {i n r : ℕ → ℕ} (hi : Fast i) (hn : Fast n) (hr : Fast r) :
    Fast (fun q => (i q+r q) % n q) :=
  TMDiv.nat_mod.comp ((nplus hi hr).pair hn)

theorem spin_mul (j : J) (h : (2:ℝ)^k * magnitude τ j ≤ 1) :
    magnitude (fun x => τ x ∘ spin a k) j = 2^k * magnitude τ j := by
  induction k with
  | zero => simp [spin]
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h ⊢
    have hh : (2:ℝ)^k * magnitude τ j < 1 := by linarith
    have hp := ih hh.le
    exact (roll (τ:=fun z => τ z ∘ spin a k) j (hp.trans_lt hh)).trans (by rw [hp])

theorem encoding (hb : 0 < B) (ht : Function.Injective τ)
    (hu : ∀ j, magnitude τ j ≤ 1) (hv : ∀ j, (D:ℝ) * magnitude τ j ≤ B) :
    let q := fun z => τ z ∘ spin a (shift D B)
    Function.Injective q ∧ ∀ j, magnitude q j ≤ 1 ∧
      unitTime D B * magnitude q j = -magnitude τ j := by
  intro q
  refine ⟨perm_inj ht _,fun j => ?_⟩
  have hs := stretch hb (magnitude_pos τ j) (hu j) (hv j)
  have he : magnitude q j = (2:ℝ)^shift D B * magnitude τ j := spin_mul j hs
  refine ⟨he.trans_le hs,?_⟩
  rw [he,unitTime,neg_mul,inv_mul_cancel_left₀ (by positivity)]

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Key
section

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open InteractionLayerNext EffectiveLibraryBits A2TM
open SmallUniform (npow)
open OriginalAlphabet.Hot.Actual (pair_nat)
variable {D B L N : ℕ}

def denominator (D B : ℕ) := 2 ^ shift D B

theorem denom_bounds (hD : 0 < D) (hb : 0 < B) :
    0 < denominator D B ∧ denominator D B ≤ D := by
  unfold denominator
  refine ⟨by positivity,?_⟩
  by_cases h : 0 < shift D B
  · exact (Nat.le_mul_of_pos_right _ hb).trans (lower h).le
  rw [Nat.eq_zero_of_not_pos h,pow_zero]
  exact hD

theorem time_eq (D B : ℕ) :
    -((1:ℝ)/denominator D B) = unitTime D B := by
  rw [one_div,denominator,Nat.cast_pow,Nat.cast_ofNat,unitTime]

theorem denom_fast {d b : ℕ → ℕ} (hd : Fast d) (hb : Fast b) :
    Fast (fun z => denominator (d z) (b z)) := by
  exact A2TMSqrt.power (((bandLog_small hd).sub (bandLog_small hb)).sub (Small.const 1))

def address (N M d w D B a : ℕ) :=
  Nat.pair (request N M d w D 1 (denominator D B)) a

theorem address_fast {N M d w D B a : ℕ → ℕ}
    (hn : Fast N) (hm : Fast M) (hd : Fast d) (hw : Fast w)
    (hD : Fast D) (hb : Fast B) (ha : Fast a) :
    Fast (fun z => address (N z) (M z) (d z) (w z) (D z) (B z) (a z)) :=
  pair_nat (request_fast hn hm hd hw hD (fast_const 1) (denom_fast hD hb)) ha

end FourierSchur.MainPhysical.Digital

end
end

-- Register Bus Clock
section

/-! The clock for the requested coherent length is looked up once for the whole
band. Two constant wires feed the entire table. Every stage is a comparison
against a public index followed by a single multiplexed field transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits

abbrev Plan := ℕ → ℕ → Bool
def row (T : Plan) (i h : ℕ) : Bits h := fun j => T i j.val
def fee (w h : ℕ) := (1+7*w)+(1+3*h)
def count (w h M : ℕ) := 2+fee w h*(M+1)
def start (n w h i : ℕ) := n+2+fee w h*i
def gate (n w h i : ℕ) := start n w h i + (1+7*w)
def prev (n w h i j : ℕ) := if i = 0 then n else muxWord (gate n w h (i-1)) j
def stage (n w h : ℕ) (X : ℕ → ℕ) (T : Plan) (i : ℕ) :=
  concatAt (1+7*w) (compareRows (start n w h i) X (fixedWord n i))
    (muxRows (gate n w h i) (start n w h i + 7*w) (prev n w h i) (fun j => bitAddr n (T i j)))
def rows (n w h : ℕ) (X : ℕ → ℕ) (T : Plan) :=
  concatAt 2 firstPair (tile (fee w h) (stage n w h X T))
def word (n w h M : ℕ) := muxWord (gate n w h M)

theorem step (n w h i : ℕ) :
    start n w h (i+1) = gate n w h i + (1+3*h) := by
  unfold gate start
  rw [Nat.mul_succ]
  unfold fee
  omega

theorem before (n w h M : ℕ) : Accepts (n+count w h M) h (word n w h M) := by
  rw [count,← Nat.add_assoc]
  change Accepts (start n w h (M+1)) h (muxWord (gate n w h M))
  rw [step]
  exact mux_before _ _

theorem prev_safe (n w h i : ℕ) : Accepts (start n w h i) h (prev n w h i) := by
  cases i with
  | zero =>
    intro j _
    rw [prev,if_pos rfl,start]
    omega
  | succ i =>
    rw [step]
    exact mux_before _ _

section
variable {n w h M k : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool} {T : Plan}
theorem safe (hx : Accepts n w X) (h M : ℕ) (T : Plan) :
    Live n (count w h M) (rows n w h X T) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i _
  have hc : n+2 ≤ start n w h i := Nat.le_add_right _ _
  have hg : start n w h i ≤ gate n w h i := Nat.le_add_right _ _
  apply concat_safe (compare_safe (hx.weaken (by omega : n ≤ start n w h i))
    ((fixedWord_safe _ _ _).weaken hc))
  apply mux_safe (by unfold gate; omega) ((prev_safe n w h i).weaken hg)
  intro j _
  simp only [bitAddr]
  split <;> omega

theorem run_to (hx : Encodes v w X k) (hk : k ≤ M) (hm : M < 2^w)
    (hr : Runs n (count w h M) (rows n w h X T) v) :
    Reads v (word n w h M) (row T k h) := by
  obtain ⟨hz,ht⟩ := concat_run hr
  have hc := firstPair_run hz
  suffices ∀ i ≤ M, k ≤ i → Reads v (word n w h i) (row T k h) from this _ le_rfl hk
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hki
    obtain ⟨ha,hb⟩ := concat_run (tile_run ht i (Nat.lt_succ_of_le hi))
    have he : v (start n w h i + 7*w) = decide (k < i) :=
      compare_result ha hx (fixedWord_run hc i w) (hk.trans_lt hm) (hi.trans_lt hm)
    have hs : Reads v (fun j => bitAddr n (T i j)) (row T i h) := fun _ => bitAddr_run hc _
    rcases hki.eq_or_lt with rfl|hl
    · let a : Bits h := fun j => v (prev n w h k j.val)
      have ha' : Reads v (prev n w h k) a := fun _ => rfl
      have hf := mux_run ha' hs hb
      rw [he,decide_eq_false (Nat.lt_irrefl k),if_neg (by decide)] at hf
      exact hf
    · have ha' : Reads v (prev n w h i) (row T k h) := by
        have hd : prev n w h i = word n w h (i-1) := by
          funext j
          exact if_neg (by omega : i ≠ 0)
        rw [hd]
        exact ih _ (by omega) (by omega) (by omega)
      have hf := mux_run ha' hs hb
      rw [he,decide_eq_true hl,if_pos rfl] at hf
      exact hf

end

def Indexed (T : ℕ → Plan) : Prop :=
  ∀ {i j : ℕ → ℕ}, Fast i → Fast j → Fast (fun q => T q (i q) (j q))

section
variable {n w h M i : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {T : ℕ → Plan}

theorem fee_fast (hw : Fast w) (hh : Fast h) : Fast (fun q => fee (w q) (h q)) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) hw))
    (nplus (fast_const 1) (nprod (fast_const 3) hh))

theorem count_fast (hw : Fast w) (hh : Fast h) (hM : Fast M) :
    Fast (fun q => count (w q) (h q) (M q)) :=
  nplus (fast_const 2) (nprod (fee_fast hw hh) (nplus hM (fast_const 1)))

theorem start_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i) :
    Fast (fun q => start (n q) (w q) (h q) (i q)) :=
  nplus (nplus hn (fast_const 2)) (nprod (fee_fast hw hh) hi)

theorem gate_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i) :
    Fast (fun q => gate (n q) (w q) (h q) (i q)) :=
  nplus (start_fast hn hw hh hi) (nplus (fast_const 1) (nprod (fast_const 7) hw))

theorem word_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i) :
    TableBits (fun q => word (n q) (w q) (h q) (i q)) :=
  muxWord_fast (gate_fast hn hw hh hi)

theorem prev_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i) :
    TableBits (fun q => prev (n q) (w q) (h q) (i q)) :=
  fun {_} hj => fast_if_eq (z:=0) hi hn
    (word_fast hn hw hh (EffectiveLibraryBinary.nat_sub.comp (hi.pair (fast_const 1))) hj)

theorem stage_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hx : TableBits X)
    (ht : Indexed T) (hi : Fast i) :
    TableRows (fun q => stage (n q) (w q) (h q) (X q) (T q) (i q)) := by
  have hs := start_fast hn hw hh hi
  have hg := gate_fast hn hw hh hi
  have ha : TableBits (fun q j => bitAddr (n q) (T q (i q) j)) :=
    fun {_} hj => bitAddr_fast hn (ht hi hj)
  intro j hj
  exact concat_fast (nplus (fast_const 1) (nprod (fast_const 7) hw))
    (fun {_} hz => compare_fast hs hx (fixedWord_fast hn hi) hz)
    (muxRows_fast hg (nplus hs (nprod (fast_const 7) hw)) (prev_fast hn hw hh hi) ha) hj

theorem rows_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hx : TableBits X)
    (ht : Indexed T) : TableRows (fun q => rows (n q) (w q) (h q) (X q) (T q)) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply tile_fast (fee_fast hw hh) hj
  intro a b ha hb
  exact stage_fast hn hw hh hx ht ha hb

end
end FourierSchur.RegisterBus.Clock

end
end

-- Register Loading
section

/-! Physical NAND controller for a routed slot. Two flag tests select
the clock and zero-fill both masks and all letter bits together. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.RegisterLoading
open Model SmallUniform A2TM EffectiveLibraryBits InteractionLayerWindow
open NandCompiler (join)
variable {n a b c h s w : ℕ} {X Y Z : ℕ → ℕ} {v : ℕ → Bool}

def conjunction (n a b i : ℕ) : Step :=
  if i = 0 then nand a b else nand n n

theorem conj_safe (ha : a < n) (hb : b < n) : Live n 2 (conjunction n a b) := by
  intro i hi
  interval_cases i <;> simp [conjunction,permitted,nand]
  omega

theorem conj_run (h : Runs n 2 (conjunction n a b) v) : v (n+1) = (v a && v b) := by
  have hx : v n = !(v a && v b) := h 0 (by decide)
  have hy : v (n+1) = !(v n && v n) := h 1 (by decide)
  rw [hy,hx]
  simp

def screen (n a : ℕ) (X : ℕ → ℕ) :=
  tile 2 (fun i => conjunction (n+2*i) a (X i))

def channel (n i : ℕ) := n+2*i+1

theorem screen_safe (ha : a < n) (hx : Accepts n w X) : Live n (2*w) (screen n a X) := by
  apply tile_safe
  intro i hi
  exact conj_safe (by omega) ((hx i hi).trans_le (by omega))

theorem channel_safe (n w : ℕ) : Accepts (n+2*w) w (channel n) := by
  intro i hi
  unfold channel
  omega

theorem screen_run {x : Bits w} (hx : Reads v X x) (hr : Runs n (2*w) (screen n a X) v) :
    Reads v (channel n) (fun i => v a && x i) := by
  intro i
  exact (conj_run (tile_run hr i.val i.isLt)).trans (by rw [hx i])

def count (w h : ℕ) := 2+(2+((1+3*w)+2*h))
def runRows (n w a b c : ℕ) (X Y Z : ℕ → ℕ) :=
  concatAt 2 (conjunction n a b)
    (concatAt 2 (conjunction (n+2) (n+1) c)
      (concatAt (1+3*w) (muxRows (n+2+2) (n+2+1) Y X)
        (screen (n+2+2+(1+3*w)) (n+1) Z)))
def bank (n w s : ℕ) :=
  let last := n+2+2+(1+3*w)
  joinAt (w+(1+s)) (joinAt w (muxWord (n+2+2)) (joinAt 1 (fun _ => n+2+1) (channel last)))
    (beyond s (channel last))

theorem safe (ha : a < n) (hb : b < n) (hc : c < n)
    (hx : Accepts n w X) (hy : Accepts n w Y) (hz : Accepts n h Z) :
    Live n (count w h) (runRows n w a b c X Y Z) := by
  refine concat_safe (conj_safe ha hb) (concat_safe (conj_safe (by omega) (by omega))
    (concat_safe (mux_safe (by omega) (hy.weaken (by omega)) (hx.weaken (by omega))) ?_))
  exact screen_safe (by omega) (hz.weaken (by omega))

theorem bank_safe (n w s h : ℕ) :
    Accepts (n+count w (s+h)) (w+(1+s)+h) (bank n w s) := by
  let a := n+2+2+(1+3*w)
  have hs : Accepts (n+count w (s+h)) (s+h) (channel a) :=
    (channel_safe a (s+h)).weaken (by unfold a count; omega)
  exact join_safe (join_safe ((mux_before (n+2+2) w).weaken (by unfold count; omega))
    (join_safe (fun _ _ => by unfold count; omega) (split_safe hs).1)) (split_safe hs).2

def out (A B C : Bool) (x y : Bits w) (z : Bits s) (u : Bits h) : Bits (w+(1+s)+h) :=
  let live := A && B
  let neg := live && C
  join (join (if neg then y else x) (join (fun _ => neg) (fun i => live && z i)))
    (fun i => live && u i)

theorem split_reads {x : Bits s} {y : Bits h} (h : Reads v X (join x y)) :
    Reads v X x ∧ Reads v (beyond s X) y :=
  ⟨fun i => (h (NandCompiler.left s _ i)).trans (NandCompiler.join_left _ _ i),
    fun i => (h (NandCompiler.right s _ i)).trans (NandCompiler.join_right _ _ i)⟩

theorem evaluate {x y : Bits w} {z : Bits s} {u : Bits h}
    (hx : Reads v X x) (hy : Reads v Y y) (hz : Reads v Z (join z u))
    (hr : Runs n (count w (s+h)) (runRows n w a b c X Y Z) v) :
    Reads v (bank n w s) (out (v a) (v b) (v c) x y z u) := by
  obtain ⟨h₁,h₂₃⟩ := concat_run hr
  obtain ⟨h₂,h₃₄⟩ := concat_run h₂₃
  obtain ⟨h₃,h₄⟩ := concat_run h₃₄
  have hv := conj_run h₁
  have hn := conj_run h₂
  rw [hv] at hn
  have hm := mux_run hy hx h₃
  rw [hn] at hm
  have hd := screen_run hz h₄
  rw [hv] at hd
  have he : (fun i => v a && v b && join z u i) =
      join (fun i => v a && v b && z i) (fun i => v a && v b && u i) := by
    funext i
    obtain ⟨r,rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin h ≃ Fin (s+h)).surjective i
    cases r with
    | inl i =>
      change (_ && join z u (NandCompiler.left s h i)) = join _ _ (NandCompiler.left s h i)
      rw [NandCompiler.join_left,NandCompiler.join_left]
    | inr i =>
      change (_ && join z u (NandCompiler.right s h i)) = join _ _ (NandCompiler.right s h i)
      rw [NandCompiler.join_right,NandCompiler.join_right]
  rw [he] at hd
  have hc : Reads v (fun _ => n+2+1) (fun _ : Fin 1 => (v a && v b && v c)) := fun _ => hn
  exact (hm.joined (hc.joined (split_reads hd).1)).joined (split_reads hd).2

end FourierSchur.RegisterLoading

end
end

-- Ordering Inverse Merge
section

/-! Copy a flagged word from an addressed family, keeping the default all-zero
word when no flag is set. The same scan computes the presence bit. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open scoped Classical

variable {n m w : ℕ} {F : ℕ → ℕ} {Y : DataBank} {v : ℕ → Bool}

def mergeCount (m w : ℕ) := m + scanCost m (1+w)
def candidates (F : ℕ → ℕ) (Y : DataBank) (i : ℕ) := joinAt 1 (fun _ => F i) (Y i)
def mergeRows (n m w : ℕ) (F : ℕ → ℕ) (Y : DataBank) :=
  concatAt m (invertRows F) (scanRows (n+m) (1+w) (fun i => n+i) (candidates F Y))
def mergeOut (n m w : ℕ) := scanPrev (n+m) (1+w) m
def mergeFlag (n m w : ℕ) := mergeOut n m w 0
def mergeWord (n m w b : ℕ) := mergeOut n m w (1+b)

theorem merge_safe (hf : Accepts n m F) (hy : Available n m w Y) :
    Live n (mergeCount m w) (mergeRows n m w F Y) := by
  refine concat_safe (invert_safe hf) (scan_safe ?_ ((seq_at n m).weaken (Nat.le_add_right _ _)))
  intro i hi
  exact (join_safe (a:=fun _ => F i) (w:=1) (fun _ _ => hf i hi) (hy i hi)).weaken (by omega)

theorem merge_before (n m w : ℕ) :
    Accepts (n+mergeCount m w) (1+w) (mergeOut n m w) := by
  rw [mergeCount,← Nat.add_assoc,scanCost,← Nat.add_assoc]
  exact prev_safe _ _ _

theorem merge_bit {b : ℕ} (hb : b < 1+w) {t : Bool}
    (h : Runs n (mergeCount m w) (mergeRows n m w F Y) v)
    (ht : ∀ i < m, v (F i) = true → v (candidates F Y i b) = t) :
    v (mergeOut n m w b) = if ∃ i < m, v (F i) = true then t else false := by
  obtain ⟨hi,hs⟩ := concat_run h
  have e (r : ℕ) (hr : r ≤ m) :
      v (scanPrev (n+m) (1+w) r b) = if ∃ i < r, v (F i) = true then t else false := by
    induction r with
    | zero =>
      have h0 := fixedWord_run (firstPair_run (concat_run hs).1) 0 (1+w) b hb
      simpa [scanPrev] using h0
    | succ r ih =>
      rw [scanPrev,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,scanBank,
        move_action (scan_row hs r hr) b hb]
      have hnot : v (n+r) = !(v (F r) && v (F r)) := hi r hr
      rw [hnot]
      cases he : v (F r) with
      | false =>
        have e' : (∃ i < r+1, v (F i) = true) ↔ ∃ i < r, v (F i) = true := by
          constructor
          · rintro ⟨i,hx,hy⟩
            have hne : i ≠ r := by rintro rfl; simp [he] at hy
            exact ⟨i,by omega,hy⟩
          · rintro ⟨i,hx,hy⟩
            exact ⟨i,by omega,hy⟩
        rw [if_congr e' rfl rfl]
        exact ih (by omega)
      | true =>
        rw [if_pos (show ∃ i < r+1, v (F i) = true from ⟨r,by omega,he⟩)]
        exact ht r hr he
  exact e m le_rfl

theorem merge_flag (h : Runs n (mergeCount m w) (mergeRows n m w F Y) v) :
    v (mergeFlag n m w) = true ↔ ∃ i < m, v (F i) = true := by
  rw [mergeFlag,merge_bit (t:=true) (by omega) h (fun i _ he => by simpa [candidates,joinAt] using he)]
  simp

theorem merge_word {x : Bits w} (h : Runs n (mergeCount m w) (mergeRows n m w F Y) v)
    (hx : ∀ i < m, v (F i) = true → Reads v (Y i) x) :
    Reads v (mergeWord n m w) (if ∃ i < m, v (F i) = true then x else NandCompiler.zeros w) := by
  intro b
  have he (i : ℕ) (hi : i < m) (hh : v (F i) = true) :
      v (candidates F Y i (1+b.val)) = x b := by
    simpa [candidates,joinAt] using hx i hi hh b
  rw [mergeWord,merge_bit (by omega) h he]
  split <;> rfl

variable {l e g : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {U : ℕ → DataBank}
theorem mergeCount_fast (hm : Fast e) (hw : Fast g) :
    Fast (fun q => mergeCount (e q) (g q)) :=
  nplus hm (scanCost_fast hm (nplus (fast_const 1) hw))
theorem mergeFlag_fast (hn : Fast l) (hm : Fast e) (hw : Fast g) :
    Fast (fun q => mergeFlag (l q) (e q) (g q)) :=
  scanPrev_fast (nplus hn hm) (nplus (fast_const 1) hw) hm (fast_const 0)
theorem mergeWord_fast (hn : Fast l) (hm : Fast e) (hw : Fast g) :
    TableBits (fun q => mergeWord (l q) (e q) (g q)) :=
  fun {_} hi => scanPrev_fast (nplus hn hm) (nplus (fast_const 1) hw) hm (nplus (fast_const 1) hi)
theorem mergeRows_fast (hn : Fast l) (hm : Fast e) (hw : Fast g)
    (hf : TableBits T) (hy : BinaryBank U) :
    TableRows (fun q => mergeRows (l q) (e q) (g q) (T q) (U q)) := by
  intro j hj
  apply concat_fast (f:=fun q => invertRows (T q)) hm
    (fun {_} hi => fast_nand (hf hi) (hf hi)) _ hj
  apply scanRows_fast (nplus hn hm) (nplus (fast_const 1) hw) (fun {_} hi => nplus hn hi)
  intro i hi b hb
  exact joinAt_fast (A:=fun q _ => T q (i q)) (fast_const 1) (fun {_} _ => hf hi) (hy hi) hb

end FourierSchur.OrderingInverse

end
end

-- Main Physical Rotate Print
section

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control PulseRoutePlace EffectiveLibraryBits
open EffectiveLibraryBinary (nat_lt)
open InteractionLayerNext (Printed)
open InteractionLayerNext.Slot (stack)
open InteractionLayerNext.Order (layout placed)
open SmallEraseTM (parameters)
open SmallUniform (binary_k)
open OriginalAlphabet (Rewire.uniform)
variable {a n m k : ℕ}

def route (a k i : ℕ) := if i < a then (i+k)%a else i

theorem route_fast {a k : ℕ → ℕ} (ha : Fast a) (hk : Fast k) :
    Fast (fun z : ℕ × ℕ => route (a z.1) (k z.1) z.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hm := ha.comp h.fst
  have hr := hk.comp h.fst
  have hf := TMDiv.nat_mod.comp ((SmallUniform.nplus h.snd hr).pair hm)
  exact A2TM.choose (p:=fun z : ℕ × ℕ => z.2 < a z.1)
    (nat_lt.comp (h.snd.pair hm)) hf h.snd

theorem route_core (i : Fin (a+n)) :
    route a k i.val = (stack (spin a k) (Equiv.refl (Fin n)) i).val := by
  obtain ⟨x,rfl⟩ := (flat a n).surjective i
  cases x with
  | inl x =>
    simp only [stack,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]
    change route a k x.val = (spin a k x).val
    rw [spin_value,route,if_pos x.isLt]
  | inr x =>
    simp only [stack,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.refl_apply]
    change route a k (a+x.val) = _
    rw [route,if_neg (by omega : ¬ a+x.val < a)]
    rfl

theorem route_full (h : a+n ≤ m) (i : Fin m) :
    route a k i.val = (padWires (stack (spin a k) (Equiv.refl (Fin n)))
      (m-(a+n)) (Nat.add_sub_of_le h) (Nat.add_sub_of_le h) i).val := by
  have lift (b : ℕ) (i : Fin (a+n+b)) :
      route a k i.val =
        (liftWires (stack (spin a k) (Equiv.refl (Fin n))) b i).val := by
    obtain ⟨x,rfl⟩ := (flat (a+n) b).surjective i
    unfold flat
    cases x with
    | inl x =>
      simp only [liftWires,Equiv.trans_apply,Equiv.symm_apply_apply,
        Equiv.sumCongr_apply,Sum.map_inl]
      exact route_core x
    | inr x =>
      simp only [liftWires,Equiv.trans_apply,Equiv.symm_apply_apply,
        Equiv.sumCongr_apply,Sum.map_inr,Equiv.refl_apply]
      change route a k (a+n+x.val) = _
      rw [route,if_neg (by omega : ¬ a+n+x.val < a)]
      rfl
  exact lift _ (finCongr (Nat.add_sub_of_le h).symm i)

def mounted (k : ℕ) (h : a+n ≤ m) :=
  padWires (stack (spin a k) (Equiv.refl (Fin n))) (m-(a+n))
    (Nat.add_sub_of_le h) (Nat.add_sub_of_le h)

theorem print {T : ℕ → Σ n, Circuit n} (hp : Printed T)
    {a n k : ℕ → ℕ} (ha : Fast a) (hk : Fast k) (hw : ∀ i, a i + n i ≤ (T i).1) :
    Printed (fun i => ⟨(T i).1,relabel (mounted (k i) (hw i)) (T i).2⟩) := by
  have hx := OriginalAlphabet.Rewire.uniform (M:=fun i => (T i).1) hp.2.1
    (fun i => layout (mounted (k i) (hw i))) id (binary_k _)
    _ hp.1 (fun _ => rfl) (fun i => route (a i) (k i))
    (route_fast ha hk) (fun i j => route_full (hw i) j)
  simp only [InteractionLayerNext.Order.placed] at hx
  exact ⟨hp.1,hx,TMAdjoint.uniform_dagger hx⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Clock
section

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open InteractionLayerGeneral (target multiplier)
open QueryPulseThreshold (threshold)
open InteractionLayerNext.Slot (stack)
open EffectiveLibraryBits
open SmallUniform (npow)
variable {J X : Type} [Fintype J] {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R L r t a w : ℕ} {δ : ℝ} {τ : J → Bits a}

theorem public_index {i n p q : ℕ → ℕ}
    (hi : Fast i) (hn : Fast n) (hp : Fast p) (hq : Fast q) (r : ℕ) :
    Fast (fun x => (i x + shift (q x) (p x ^ r)) % n x) :=
  spin_index hi hn (shift_fast hq (npow hp r))

theorem rescale (hl : 4 ≤ L) :
    let h := unitTime D (L^r);
    -1 ≤ h ∧ h ≤ 0 ∧ (D:ℝ) * |h| ≤ (L:ℝ)^(r+1) := by
  intro h
  obtain ⟨ha,hb,hc⟩ := unitTime_valid (D:=D)
    (show 0 < L^r from pow_pos (show 0 < L by omega) _)
  rw [Nat.cast_pow] at hc
  refine ⟨ha,hb,hc.trans ?_⟩
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)

theorem recover [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hl : threshold target 1 (r+1) ≤ L) (hn : InteractionLayerGeneral.multiplier (r+1) * L ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hi : Installed V lib N M D G R δ)
    (ha : a ≤ L^t) (hf : 2*Nat.factorial (t+1) ≤ L)
    (hb : scriptBase ≤ L) (h24 : 2*Nat.factorial (3+1) ≤ L)
    (hτ : Function.Injective τ) (hc : ∀ j, magnitude τ j ≤ 1)
    (htime : ∀ j, (D:ℝ)*magnitude τ j ≤ (L:ℝ)^r)
    (x : Coeffs X J M d) (b : X × J → ℂ)
    (hu : Narrow w x)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b (RetainedRegisters.basis (fun _ => 0) x) i‖ ≤ 1) :
    Receipt V lib N M d D G δ (bus τ (by omega : 1 ≤ d) b (RetainedRegisters.basis (fun _ => 0) x))
      (bus τ (by omega) b (RetainedRegisters.basis (fun j => -magnitude τ j) x))
      (L^3 * credit M L (r+1) t a) (Real.exp (-((3:ℝ))*L)) := by
  have hL := (QueryPulseThreshold.base hl).1
  let σ := spin a (shift D (L^r))
  let q := fun j => τ j ∘ σ
  have hi' : ∀ j, (D:ℝ)*magnitude τ j ≤ ((L^r:ℕ):ℝ) := by simpa using htime
  obtain ⟨hq,huq⟩ := encoding (pow_pos (show 0 < L by omega) r) hτ hc hi'
  have htq : ∀ j, |clock q j| ≤ 1 := by
    intro j
    change |magnitude q j| ≤ 1
    rw [abs_of_nonneg (magnitude_pos q j)]
    exact (huq j).1
  have hw' : 1 ≤ d := by omega
  let u := fun i j => state hw' b (RetainedRegisters.basis (fun _ => 0) x) (i,j)
  let v := fun i j => state hw' b (RetainedRegisters.basis (fun j => -magnitude τ j) x) (i,j)
  have hx' : ∀ i, ‖bus q hw' b (RetainedRegisters.basis (fun _ => 0) x) i‖ ≤ 1 := by
    intro i
    have he := congrArg (fun z => ‖z‖) (store_perm σ τ (u i))
    rw [LinearIsometryEquiv.norm_map] at he
    exact he.trans_le (hx i)
  have he : (fun j => unitTime D (L^r) * clock q j) =
      fun j => -magnitude τ j := funext fun j => (huq j).2
  have hp := lemma61 (h:=unitTime D (L^r)) (τ:=q) hd hl hn hM hm hMD hw hj hD ht hG
    hi ha hf hb h24 (rescale hL) hq htq x b hu hx'
  rw [he] at hp
  exact restore σ τ u v hp

end FourierSchur.MainPhysical.Digital

end
end

-- Circuit Printer Lane
section

/-! A lane scans the cut positions on its dyadic path. Every comparison
reads the original length register. The last applicable table row wins. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

abbrev Field := ℕ → Bool
abbrev Walls := ℕ → ℕ
abbrev Values := ℕ → Field
def addr (n : ℕ) (u : Field) := fun j => bitAddr n (u j)
def prior (n w h i : ℕ) (u : Field) (j : ℕ) :=
  if i = 0 then addr n u j else word n w h (i-1) j

def tick (n w h : ℕ) (X : ℕ → ℕ) (Y : Walls) (T : Values) (u : Field) (i : ℕ) :=
  concatAt (1+7*w) (compareRows (start n w h i) (fixedWord n (Y i)) X)
    (muxRows (gate n w h i) (start n w h i+7*w) (addr n (T i)) (prior n w h i u))
def span (w h r : ℕ) := RegisterBus.Clock.count w h r + (1+3*h)
def mask (n w h r : ℕ) := n + RegisterBus.Clock.count w h r
def lane (n w h r c : ℕ) (X : ℕ → ℕ) (Y : Walls) (T : Values) (u : Field) :=
  concatAt (RegisterBus.Clock.count w h r)
    (concatAt 2 firstPair (tile (RegisterBus.Clock.fee w h) (tick n w h X Y T u)))
    (muxRows (mask n w h r) c (word n w h r) (addr n u))
def choose (k : ℕ) (Y : Walls) (T : Values) (u : Field) : ℕ → Field :=
  Nat.rec (motive:=fun _ => Field) u (fun i z => if Y i < k then T i else z)

theorem choose_more (k : ℕ) (Y : Walls) (T : Values) (u : Field) (i : ℕ) :
    choose k Y T u (i+1) = if Y i < k then T i else choose k Y T u i := rfl

theorem addr_safe (n h : ℕ) (u : Field) : Accepts (n+2) h (addr n u) := by
  intro j _
  unfold addr bitAddr
  split <;> omega

theorem prior_safe (n w h i : ℕ) (u : Field) :
    Accepts (start n w h i) h (prior n w h i u) := by
  cases i with
  | zero =>
    intro j hj
    simpa [prior,start] using (addr_safe n h u j hj)
  | succ i =>
    rw [RegisterBus.Clock.step]
    intro j hj
    simpa [prior,word] using (mux_before (gate n w h i) h j hj)

section
variable {n w h r c k : ℕ} {X : ℕ → ℕ} {Y : Walls} {T : Values} {u : Field}
  {v : ℕ → Bool}
theorem lane_safe (hx : Accepts n w X) (hc : c < n)
    (h r : ℕ) (Y : Walls) (T : Values) (u : Field) :
    Live n (span w h r) (lane n w h r c X Y T u) := by
  apply concat_safe
  · apply concat_safe (firstPair_safe _)
    apply tile_safe
    intro i _
    have he : n+2 ≤ start n w h i := Nat.le_add_right _ _
    have hg : start n w h i ≤ gate n w h i := Nat.le_add_right _ _
    apply concat_safe (compare_safe ((fixedWord_safe _ _ _).weaken he)
      (hx.weaken (by omega : n ≤ start n w h i)))
    exact mux_safe (by omega) ((addr_safe n h (T i)).weaken (he.trans hg))
      ((prior_safe n w h i u).weaken hg)
  · exact mux_safe (hc.trans_le (Nat.le_add_right _ _)) (RegisterBus.Clock.before _ _ _ _)
      ((addr_safe n h u).weaken (by unfold RegisterBus.Clock.count; omega))

theorem lane_before (n w h r : ℕ) :
    Accepts (n+span w h r) h (muxWord (mask n w h r)) := by
  rw [span,← Nat.add_assoc]
  exact mux_before _ _

def bits (h : ℕ) (f : Field) : Bits h := fun j => f j.val

theorem lane_run (hx : Encodes v w X k) (hk : k < 2^w) (hy : ∀ i ≤ r, Y i < 2^w)
    (hr : Runs n (span w h r) (lane n w h r c X Y T u) v) :
    Reads v (muxWord (mask n w h r))
      (if v c then bits h (choose k Y T u (r+1)) else bits h u) := by
  obtain ⟨hz,hd⟩ := concat_run hr
  obtain ⟨ha,ht⟩ := concat_run hz
  have hp := firstPair_run ha
  have hu (f : Field) : Reads v (addr n f) (bits h f) := fun _ => bitAddr_run hp _
  apply mux_run _ (hu u) hd
  suffices ∀ i ≤ r, Reads v (word n w h i) (bits h (choose k Y T u (i+1))) from this _ le_rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    obtain ⟨ha,hb⟩ := concat_run (tile_run ht i (Nat.lt_succ_of_le hi))
    have he : v (start n w h i + 7*w) = decide (Y i < k) :=
      compare_result ha (fixedWord_run hp _ _) hx (hy i hi) hk
    have ha' : Reads v (prior n w h i u) (bits h (choose k Y T u i)) := by
      cases i with
      | zero => exact hu u
      | succ i => exact ih i (Nat.lt_succ_self i) (by omega)
    have hf := mux_run (hu (T i)) ha' hb
    simp only [he,decide_eq_true_eq] at hf
    rw [choose_more,apply_ite (bits h)]
    exact hf

end
end FourierSchur.CircuitPrinter.Panel

end
end

-- Register Loading Circuit
section

/-! Xor-load the two masks and the clocked word into a fresh or occupied
slot. The NAND scratch rows are uncomputed and the sentinel stays fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RegisterLoading
open Model SmallUniform NandCompiler
variable {n s h w : ℕ}

def input (w s h : ℕ) := 1+(1+(1+(w+(w+(s+h)))))
def span (w s h : ℕ) := w+(1+s)+h
def raw (a b c : Bool) (x y : Bits w) (z : Bits s) (u : Bits h) : Bits (input w s h) :=
  join (fun _ => a) (join (fun _ => b) (join (fun _ => c) (join x (join y (join z u)))))
def start := beyond 1 (beyond 1 (beyond 1 id))
def steps (w s h : ℕ) := 1+count w (s+h)
def rows (w s h : ℕ) :=
  concatAt 1 (fun _ => fixedStep false)
    (runRows (input w s h+1) w 0 1 2 start (beyond w start) (beyond w (beyond w start)))
def outputs (w s h : ℕ) :=
  joinAt (span w s h) (bank (input w s h+1) w s) (fun _ => input w s h)

theorem rows_safe (w s h : ℕ) : Live (input w s h) (steps w s h) (rows w s h) := by
  have hi : Accepts (input w s h+1) (1+(1+(1+(w+(w+(s+h)))))) id :=
    (seq_safe _).weaken (Nat.le_add_right _ 1)
  have hs := (split_safe (split_safe (split_safe hi).2).2).2
  have hx := (split_safe hs).1
  obtain ⟨hy,hz⟩ := split_safe (split_safe hs).2
  apply concat_safe (by intro i _; simp [permitted,fixedStep])
  exact safe (by omega) (by unfold input; omega) (by unfold input; omega) hx hy hz

theorem outputs_safe (w s h : ℕ) : Results (input w s h) (span w s h)
    (steps w s h) (outputs w s h) := by
  have he : input w s h+steps w s h = input w s h+1+count w (s+h) := by unfold steps; omega
  unfold Results
  rw [he]
  exact join_safe (bank_safe _ _ _ _) (fun _ _ => by omega)

def space (w s h : ℕ) := flatWidth (input w s h) (span w s h) (steps w s h)
def circuit (w s h : ℕ) : Circuit (space w s h) := emitFlat (rows_safe w s h) (outputs_safe w s h)
def base (w s h : ℕ) := (straightBank (input w s h) (span w s h) (steps w s h)).input
def target (w s h : ℕ) := flatOut (input w s h) (span w s h) (steps w s h)
def temp (w s h : ℕ) := flatTemp (input w s h) (span w s h) (steps w s h)

theorem rows_run {a b c : Bool} {x y : Bits w} {z : Bits s} {u : Bits h} {v : ℕ → Bool}
    (hi : Reads v id (raw a b c x y z u)) (hr : Runs (input w s h) (steps w s h) (rows w s h) v) :
    Reads v (outputs w s h) (join (out a b c x y z u) (zeros 1)) := by
  obtain ⟨ha,hi⟩ := split_reads hi
  obtain ⟨hb,hi⟩ := split_reads hi
  obtain ⟨hc,hi⟩ := split_reads hi
  obtain ⟨hx,hi⟩ := split_reads hi
  obtain ⟨hy,hz⟩ := split_reads hi
  obtain ⟨hf,hr⟩ := concat_run hr
  have he := evaluate hx hy hz hr
  have h₀ : v 0 = a := ha 0
  have h₁ : v 1 = b := hb 0
  have h₂ : v 2 = c := hc 0
  rw [h₀,h₁,h₂] at he
  have hs : Reads v (fun _ => input w s h) (zeros 1) := fun _ => hf 0 (by decide)
  exact he.joined hs

theorem circuit_cost (w s h : ℕ) :
    (circuit w s h).length ≤ 12*steps w s h+(span w s h+1) := (flat_cost _ _).2

theorem xor {a b c : Bool} {x y : Bits w} {z : Bits s} {u : Bits h}
    (d : Bits (space w s h)) (hi : ∀ i, d (base w s h i) = raw a b c x y z u i)
    (ht : ZeroOn (temp w s h) d) :
    ∃ e, run (circuit w s h) (ket d) = ket e ∧ run (dagger (circuit w s h)) (ket e) = ket d ∧
      Frame (target w s h) d e ∧
      ∀ i, e (target w s h i) =
        (d (target w s h i) ^^ join (out a b c x y z u) (zeros 1) i) := by
  let f (i : ℕ) := if h' : i < input w s h then raw a b c x y z u ⟨i,h'⟩ else false
  obtain ⟨v,hv,hr⟩ := execute (rows_safe w s h) f
  have hx : Reads v id (raw a b c x y z u) :=
    fun i => (hv i.val i.isLt).trans (dif_pos i.isLt)
  have he := rows_run hx hr
  obtain ⟨e,hh,hw,hf⟩ := flat_run (rows_safe w s h) (outputs_safe w s h) d v
    (fun i => (hi i).trans (hx i).symm) ht hr
  exact ⟨e,hh,reverse_exact hh,hf,fun i => (hw i).trans (by rw [he i]; rfl)⟩

end FourierSchur.RegisterLoading

end
end

-- Ordering Inverse Sweep
section

/-! At each site merge all restored candidates. The group test is exact,
so a site contributes its prescribed letter precisely when active. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform RegisterLoading.Rack
open A2TM EffectiveLibraryBits
open scoped Classical

variable {n w M : ℕ} {F : DataBank} {Y : ℕ → DataBank} {v : ℕ → Bool}

def sweepCount (M w : ℕ) := mergeCount (entryCount M) w * (2*M)
def sweepRows (n M w : ℕ) (F : DataBank) (Y : ℕ → DataBank) :=
  tile (mergeCount (entryCount M) w) fun i =>
    mergeRows (n+mergeCount (entryCount M) w*i) (entryCount M) w (fun k => F k i) (fun k => Y k i)
def sweepFlag (n M w i : ℕ) := mergeFlag (n+mergeCount (entryCount M) w*i) (entryCount M) w
def sweepWord (n M w i : ℕ) := mergeWord (n+mergeCount (entryCount M) w*i) (entryCount M) w

theorem sweep_safe (hf : Available n (entryCount M) (2*M) F)
    (hy : ∀ k < entryCount M, Available n (2*M) w (Y k)) :
    Live n (sweepCount M w) (sweepRows n M w F Y) := by
  apply tile_safe
  intro i hi
  exact merge_safe (fun k hk => (hf k hk i hi).trans_le (Nat.le_add_right _ _))
    (fun k hk => (hy k hk i hi).weaken (Nat.le_add_right _ _))

theorem sweep_before (n M w : ℕ) :
    Accepts (n+sweepCount M w) (2*M) (sweepFlag n M w) ∧
    Available (n+sweepCount M w) (2*M) w (sweepWord n M w) := by
  have hb (i : ℕ) (hi : i < 2*M) := (merge_before (n+mergeCount (entryCount M) w*i)
      (entryCount M) w).weaken (within n hi le_rfl)
  exact ⟨fun i hi => hb i hi 0 (by omega),fun i hi b hbit => hb i hi (1+b) (by omega)⟩

theorem sweep_run {P : Prop} [Decidable P] {K : ℕ} {c : Bool} {x : Bits w}
    (h : Runs n (sweepCount M w) (sweepRows n M w F Y) v) (i : Fin (2*M))
    (hk : K ∈ QueryCapacity.buckets M)
    (ht : ∀ k < entryCount M,
      (v (F k i.val) = true ↔ P ∧ K = entryK M k ∧ c = entrySide k) ∧
      (v (F k i.val) = true → Reads v (Y k i.val) x)) :
    (v (sweepFlag n M w i.val) = true ↔ P) ∧
    Reads v (sweepWord n M w i.val) (if P then x else NandCompiler.zeros w) := by
  have hr := tile_run h i.val i.isLt
  have hc : (∃ k < entryCount M, v (F k i.val) = true) ↔ P := by
    constructor
    · rintro ⟨k,hk',h'⟩
      exact ((ht k hk').1.mp h').1
    · intro h'
      obtain ⟨k,hk',ha,hb⟩ := entry_exists hk c
      exact ⟨k,hk',(ht k hk').1.mpr ⟨h',ha.symm,hb.symm⟩⟩
  refine ⟨(merge_flag hr).trans hc,?_⟩
  have hw := merge_word (x:=x) hr (fun k hk' => (ht k hk').2)
  rw [if_congr hc rfl rfl] at hw
  exact hw

section
variable {l m g : ℕ → ℕ} {T : ℕ → DataBank} {U : ℕ → ℕ → DataBank}
theorem sweepCount_fast (hm : Fast m) (hw : Fast g) :
    Fast (fun q => sweepCount (m q) (g q)) :=
  nprod (mergeCount_fast (entryCount_fast hm) hw) (nprod (fast_const 2) hm)
theorem sweepFlag_fast (hn : Fast l) (hm : Fast m) (hw : Fast g) :
    TableBits (fun q => sweepFlag (l q) (m q) (g q)) :=
  fun {_} hi => mergeFlag_fast (nplus hn (nprod (mergeCount_fast (entryCount_fast hm) hw) hi))
    (entryCount_fast hm) hw
theorem sweepWord_fast (hn : Fast l) (hm : Fast m) (hw : Fast g) :
    BinaryBank (fun q => sweepWord (l q) (m q) (g q)) :=
  fun {_} hi => mergeWord_fast (nplus hn (nprod (mergeCount_fast (entryCount_fast hm) hw) hi))
    (entryCount_fast hm) hw
theorem sweepRows_fast (hn : Fast l) (hm : Fast m) (hw : Fast g)
    (hf : BinaryBank T) (hy : ∀ {k : ℕ → ℕ}, Fast k → BinaryBank (fun q => U q (k q))) :
    TableRows (fun q => sweepRows (l q) (m q) (g q) (T q) (U q)) := by
  have he := entryCount_fast hm
  have hs := mergeCount_fast he hw
  intro r hr
  apply tile_fast hs hr
  intro i j hi hj
  exact mergeRows_fast (T:=fun q k => T q k (i q)) (U:=fun q k => U q k (i q))
    (nplus hn (nprod hs hi)) he hw (fun {_} hk => hf hk hi) (fun {_} hk => hy hk hi) hj
end

end FourierSchur.OrderingInverse

end
end

-- Main Physical Mounted
section

set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control QueryPhysical PulseRoutePlace EffectiveLibraryBits
open InteractionLayerNext (Printed)
open InteractionLayerNext.Slot (stack)
open SchurControl (store)
variable {J : Type} [Fintype J] {a m n k g : ℕ} {τ : J → Bits a}
    {lib : Library} {l : List ℕ} {c : Circuit m}

theorem defect (h : a+n ≤ m) (τ : J → Bits a) (k : ℕ) (c : Circuit m) (x y : J → Space n) :
    let ρ := fun j => τ j ∘ spin a k
    ‖run (relabel (mounted k h) c) (ReachPad h (store τ x)) - ReachPad h (store τ y)‖ =
      ‖run c (ReachPad h (store ρ x)) - ReachPad h (store ρ y)‖ := by
  intro ρ
  have hd := defect_norm (stack (spin a k) (Equiv.refl (Fin n)))
    (m-(a+n)) (Nat.add_sub_of_le h) (Nat.add_sub_of_le h) h h c (store ρ x) (store ρ y)
  simpa only [ρ,store_perm,PulseCompact.defect,mounted] using hd

def mountedList (T : ℕ → Σ n, Circuit n) (a n k : ℕ → ℕ)
    (h : ∀ i, a i + n i ≤ (T i).1) : ℕ → Σ m, Circuit m :=
  fun i => ⟨(T i).1,relabel (mounted (k i) (h i)) (T i).2⟩

theorem compiled {T : ℕ → Σ n, Circuit n} {a n k : ℕ → ℕ}
    (ht : Printed T) (ha : Fast a) (hk : Fast k) (h : ∀ i, a i + n i ≤ (T i).1) :
    let U := mountedList T a n k h
    Printed U ∧ ∀ i, (U i).2.length = (T i).2.length ∧
      (∀ (lib : Library) (g : ℕ) (l : List ℕ), Billed (Extended lib) (T i).2 g l →
        Billed (Extended lib) (U i).2 g l ∧
          Billed (Extended lib) (dagger (U i).2) g l.reverse) ∧
      ∀ (J : Type) [Fintype J] (τ : J → Bits (a i)) (x y : J → Space (n i)),
        let ρ := fun j => τ j ∘ spin (a i) (k i)
        let e := ‖run (T i).2 (ReachPad (h i) (store ρ x)) - ReachPad (h i) (store ρ y)‖
        let h' : a i+n i ≤ (U i).1 := h i
        ‖run (U i).2 (ReachPad h' (store τ x)) - ReachPad h' (store τ y)‖ = e ∧
        ‖run (dagger (U i).2) (ReachPad h' (store τ y)) - ReachPad h' (store τ x)‖ = e := by
  intro U
  refine ⟨print ht ha hk h,fun i => ⟨?_,?_,?_⟩⟩
  · exact relabel_length _ _
  · intro lib g l hb
    have hh := relabel_price hb (mounted (k i) (h i))
    exact ⟨hh,hh.dagger⟩
  · intro J _ τ x y ρ e hc
    have he := defect (h i) τ (k i) (T i).2 x y
    rw [inverse]
    exact ⟨he,he⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Public
section

/-! The same circuit acts on all columns, including the vacuum, and all
admissible binary time words at once. The slot precision and the
analytic time budget use different fixed multiples of L. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open InteractionLayerGeneral (target dilation analytic multiplier factor device sizeRate cost_device)
open QueryPulseThreshold (threshold)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {J X : Type} [Fintype J]
    {A C p δ : ℝ} {M d w D G R a t L : ℕ} {τ : J → Bits a}

def start (A C p : ℝ) (t : ℕ) :=
  max (max 88 (threshold target 1 (⌈p⌉₊+1)))
    (max (factor A (sizeRate C) (⌈p⌉₊+1)) (max (2*Nat.factorial (2*t+1)) ⌈scriptBase⌉₊))

def frequency (A C p : ℝ) (L : ℕ) := device A (sizeRate C) (⌈p⌉₊+1) L

theorem simultaneous (hl : start A C p t ≤ L)
    (hd : 1 ≤ d) (hj : d ≤ D) (hw : w ≤ D) (hm : M ≤ D^2) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hG : G ≤ frequency A C p L ^ t)
    (hi : Installed V lib (frequency A C p L) M D G R δ) (ha : a ≤ L^t)
    (hτ : Function.Injective τ) (hc : ∀ j, magnitude τ j ≤ 1)
    (htime : ∀ j, (D:ℝ)*magnitude τ j ≤ (L:ℝ)^p)
    (x : Coeffs X J M d) (z : X × J → ℂ)
    (hu : Narrow w x)
    (hx : ∀ i, ‖bus τ hd z (RetainedRegisters.basis (fun _ => 0) x) i‖ ≤ 1) :
    Exact V lib (frequency A C p L) M d D G δ (bus τ hd z (RetainedRegisters.basis (fun _ => 0) x))
      (bus τ hd z (RetainedRegisters.basis (fun j => -magnitude τ j) x))
      (M * L^total ⌈p⌉₊ t) (Real.exp (-A*L)) := by
  by_cases h : M = 0 ∨ d = 1
  · exact idle τ hd _ x z h (Real.exp_pos _).le
  have hd' : 2 ≤ d := by omega
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let H := analytic A (sizeRate C) L
  let r := ⌈p⌉₊
  rw [start,max_le_iff,max_le_iff,max_le_iff,max_le_iff] at hl
  obtain ⟨⟨hL,hth⟩,hf,hfact,hs⟩ := hl
  obtain ⟨hLH,_,_,hN,_⟩ := InteractionLayerGeneral.clock A (sizeRate C) (r+1) L
  have hcap : InteractionLayerGeneral.Range C p L M d w D 0 :=
    ⟨hd,hj,hw,hm,hD,by norm_num,le_rfl,by rw [abs_zero,mul_zero]; positivity⟩
  have hbase := hcap.input (by omega)
  obtain ⟨hM,hsize,_⟩ := InteractionLayerGeneral.stretch hbase A
  have hdev : G ≤ H^(2*t) :=
    (cost_device hf hG).trans (Nat.pow_le_pow_left hLH _)
  have hctrl : a ≤ H^(2*t) := (ha.trans (Nat.pow_le_pow_left hLH _)).trans
    (Nat.pow_le_pow_right (show 0 < H from lt_of_lt_of_le (by omega) hLH) (by omega))
  have ht' : ∀ j, (D:ℝ)*magnitude τ j ≤ (H:ℝ)^r := by
    intro j
    have hit := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ L by omega) :
      (1:ℝ) ≤ L) (Nat.le_ceil p)
    rw [Real.rpow_natCast] at hit
    exact (htime j).trans (hit.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hLH) _))
  have hdil : dilation A (sizeRate C) ≤ factor A (sizeRate C) (r+1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h24 : 2*Nat.factorial (3+1) ≤ H :=
    le_trans (by decide : 2*Nat.factorial (3+1) ≤ 88) (hL.trans hLH)
  have hr := recover (N:=frequency A C p L) hd' (hth.trans hLH) hN.ge
    (by omega) hM hm hw hj hsize (by omega) hdev hi hctrl (hfact.trans hLH)
    ((Nat.le_ceil scriptBase).trans (Nat.cast_le.mpr (hs.trans hLH))) h24 hτ hc ht' x z hu hx
  exact room hr (book_bound hL (hdil.trans hf) ha r M) (tolerance A (sizeRate C) L)

end FourierSchur.MainPhysical.Digital

end
end

-- Circuit Printer Walls
section

/-! At a fixed lane the boundaries are the ends of its dyadic blocks.
Duplicate ends and boundaries beyond M need no exceptional cases. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open InteractionLayerNext
open EffectiveLibraryBinary (nat_sub)
def nextEnd (x e : ℕ) := (x/2^e + 1)*2^e
def fence (M x j : ℕ) :=
  min M (if j = 0 then x else nextEnd x (min (j-1) (Nat.clog 2 M)))
def fork (x e : ℕ) := (2*(x/2^(e+1))+1)*2^e

theorem fence_fast {α : Type} [Data α] {M x j : α → ℕ} (hm : Fast M) (hx : Fast x) (hj : Fast j) :
    Fast (fun q => fence (M q) (x q) (j q)) := by
  have hp := A2TMSqrt.power (bandShift_small hm (nat_sub.comp (hj.pair (fast_const 1))))
  exact bandMin_fast hm (fast_if_eq (z:=0) hj hx
    (nprod (nplus (TMDiv.nat_div.comp (hx.pair hp)) (fast_const 1)) hp))

theorem nextEnd_gt (x e : ℕ) : x < nextEnd x e :=
  (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)

theorem nextEnd_le (x : ℕ) : Monotone (nextEnd x) := by
  apply monotone_nat_of_le_succ
  intro e
  unfold nextEnd
  rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.mul_comm (2^e) 2,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem fence_le (M x : ℕ) : Monotone (fence M x) := by
  intro i j hij
  apply min_le_min_left
  by_cases hi : i = 0
  · rw [if_pos hi]
    split
    · exact le_rfl
    · exact (nextEnd_gt _ _).le
  · rw [if_neg hi,if_neg (by omega : j ≠ 0)]
    exact nextEnd_le x (min_le_min_right _ (by omega))

theorem fork_end {x e : ℕ} (he : x < fork x e) : fork x e = nextEnd x e := by
  unfold fork at he
  have h := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr he
  unfold fork nextEnd
  rw [pow_succ,← Nat.div_div_eq_div_mul] at h ⊢
  exact congrArg (· * 2^e) (by omega)

theorem choose_hit {Y : Walls} {k : ℕ} (hm : Monotone Y) (h : Y 0 < k)
    (T : Values) (u : Field) (r : ℕ) :
    ∃ j ≤ r, Y j < k ∧ (∀ i ≤ r, Y i < k → Y i ≤ Y j) ∧
      choose k Y T u (r+1) = T j := by
  induction r with
  | zero => exact ⟨0,le_rfl,h,fun i hi _ => hm hi,by rw [choose_more,if_pos h]⟩
  | succ r ih =>
    rw [choose_more]
    split
    · exact ⟨r+1,le_rfl,by assumption,fun i hi _ => hm hi,rfl⟩
    · rename_i hn
      obtain ⟨j,hj,hk,he,hc⟩ := ih
      refine ⟨j,Nat.le_succ_of_le hj,hk,?_,hc⟩
      intro i hi hv
      rcases Nat.eq_or_lt_of_le hi with rfl|hl
      · contradiction
      · exact he i (by omega) hv

theorem fence_choose {M k x : ℕ} (hk : k ≤ M) (u : Field) (f : ℕ → Field)
    (ha : x ≥ k → f k = u)
    (hb : ∀ l, x < l → l ≤ k → (∀ e < Nat.clog 2 M, fork x e < k → fork x e < l) →
      f l = f k) :
    choose k (fence M x) (fun j => f (fence M x j+1)) u (Nat.clog 2 M+1) = f k := by
  have hz : fence M x 0 = min M x := by simp [fence]
  by_cases hx : x < k
  · have hp : fence M x 0 < k := hz.trans_lt ((min_le_right _ _).trans_lt hx)
    obtain ⟨j,_,hj,he,h⟩ := choose_hit (fence_le M x) hp
      (fun j => f (fence M x j+1)) u (Nat.clog 2 M)
    rw [h]
    have hm := he 0 (Nat.zero_le _) hp
    rw [hz] at hm
    apply hb _ (by omega) hj
    intro e hi hs
    by_cases hxe : x < fork x e
    · have hu : fence M x (e+1) = fork x e := by
        rw [fence,if_neg (by omega),Nat.add_sub_cancel,min_eq_left hi.le,← fork_end hxe,
          min_eq_right (hs.le.trans hk)]
      have h' := he (e+1) hi (hu.trans_lt hs)
      omega
    · omega
  · rw [ha (not_lt.mp hx)]
    suffices ∀ r, choose k (fence M x) (fun j => f (fence M x j+1)) u r = u from this _
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      have he := fence_le M x (Nat.zero_le r)
      rw [choose_more,if_neg (by omega),ih]

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Channel
section

/-! Compare an interval width with a requested alphabet size. The live
flag is cleared by either strict comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerRoute (Keys Fields fitsCard notices shifts parts)
open QueryKey (bits keyBits)
open InteractionLayerFlag (letter letter_stores letter_fast)
open BitCircuit (code)
open RegisterLoading (Carries)
variable {n m d j z w : ℕ} {v : ℕ → Bool} {X Y A : DataBank} {P L U : ℕ → ℕ}

def testFee (w : ℕ) := (1+7*w)+((1+7*w)+(4+4))
def testAfter (n w : ℕ) := n+(1+7*w)+(1+7*w)
def testOut (n w : ℕ) := testAfter n w+4+3

def testRows (n z w j c : ℕ) (X : ℕ → ℕ) :=
  let u := 1+7*w
  let p := testAfter n w
  concatAt u (compareRows n X (fixedWord z j))
    (concatAt u (compareRows (n+u) (fixedWord z j) X)
      (concatAt 4 (selectBody p z c (n+7*w))
        (selectBody (p+4) z (p+3) (n+u+7*w))))

theorem test_safe {c : ℕ} (hz : z+2 ≤ n) (hc : c < n) (hp : Accepts n w P)
    (j : ℕ) : Live n (testFee w) (testRows n z w j c P) := by
  have h := (fixedWord_safe z j w).weaken hz
  have he := Nat.le_add_right n (1+7*w)
  refine concat_safe (compare_safe hp h)
    (concat_safe (compare_safe (h.weaken he) (hp.weaken he))
      (concat_safe ?_ ?_))
  · apply select_safe <;> omega
  · apply select_safe <;> first | omega | (unfold testAfter; omega)

theorem test_before (n w : ℕ) : testOut n w < n+testFee w := by
  unfold testOut testFee testAfter
  omega

theorem test_run {c : ℕ} {x : BitVec w} (hz : FixedPair v z) (hx : Stores v P x)
    (hj : j < 2^w) (hr : Runs n (testFee w) (testRows n z w j c P) v) :
    v (testOut n w) = (v c && InteractionLayerRoute.same x (BitVec.ofNat w j)) := by
  obtain ⟨h₁,h⟩ := concat_run hr
  obtain ⟨h₂,h⟩ := concat_run h
  obtain ⟨h₃,h₄⟩ := concat_run h
  have ha := compare_result h₁ (stores_nat.mp hx) (fixedWord_run hz _ _) x.isLt hj
  have hb := compare_result h₂ (fixedWord_run hz _ _) (stores_nat.mp hx) hj x.isLt

  unfold testAfter at h₄
  rw [testOut,testAfter,select_result h₄,select_result h₃,ha,hb,hz.1]
  simp only [InteractionLayerRoute.same,BitVec.ult_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj]
  cases decide (x.toNat < j) <;> cases decide (j < x.toNat) <;> simp

def fee (w : ℕ) := diffFee w + testFee w
def checks (n z w j c : ℕ) (L U : ℕ → ℕ) :=
  concatAt (diffFee w) (diffRows n z w U L)
    (testRows (n+diffFee w) z w j c (diffWord n w))

theorem checks_safe {c : ℕ} (hz : z+2 ≤ n) (hc : c < n) (hl : Accepts n w L)
    (hu : Accepts n w U) (j : ℕ) : Live n (fee w) (checks n z w j c L U) := by
  have hb := Nat.le_add_right n (diffFee w)
  exact concat_safe (diff_safe hz hu hl) (test_safe (hz.trans hb) (hc.trans_le hb)
    (diff_before n w) j)

theorem checks_run {c : ℕ} (hz : FixedPair v z) (p : Fields d)
    (hc : v c = p.1) (hl : Stores v L p.2.1) (hu : Stores v U p.2.2)
    (hj : j ≤ d) (hr : Runs n (fee (bits d)) (checks n z (bits d) j c L U) v) :
    v (testOut (n+diffFee (bits d)) (bits d)) = fitsCard j p := by
  obtain ⟨hd,ht⟩ := concat_run hr
  rw [test_run hz (diff_run hz hu hl hd) (by have := QueryKey.capacity d; omega : j < 2^bits d) ht,hc]
  rfl

end FourierSchur.CircuitPrinter.Channel

end
end

-- Register Loading Site
section

/-! Real lane instructions, including the arm number and the live flag,
come from wires. The index, side and sign may depend coherently on the
length register. No compile-time list of active sites is used. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerRoute (Instruction chooseKey)
open InteractionLayerFlag (stepCount stepOut wideRows wide_safe wide_run step_before)
open QueryKey (bits keyBits)
open BitCircuit (code)
variable {n z m d : ℕ} {P L U : ℕ → ℕ} {v : ℕ → Bool}

def head (m : ℕ) := Nat.clog 2 (m+1)
def field (z m d : ℕ) (P L U : ℕ → ℕ) :=
  joinAt (1+head m) (joinAt 1 (fun _ => z+1) P) (joinAt (bits d) L U)
def fee (m d : ℕ) := stepCount (bits d) + (2+(1+3*keyBits m d))
def rows (n z m d i : ℕ) (P L U : ℕ → ℕ) :=
  let t := n+stepCount (bits d)
  concatAt (stepCount (bits d)) (wideRows n z (bits d) L U)
    (concatAt 2 (conjunction t (P (head m)) (stepOut n (bits d)))
      (muxRows (t+2) (t+1) (field z m d P L U)
        (rawWord z m d i false (fun _ => z) (fun _ => z))))
def cell (n m d : ℕ) (P : ℕ → ℕ) :=
  joinAt (keyBits m d) (muxWord (n+stepCount (bits d)+2)) (fun _ => P (head m+1))

theorem safe (hz : z+2 ≤ n) (hp : Accepts n (head m+3) P) (hl : Accepts n (bits d) L)
    (hu : Accepts n (bits d) U) (i : ℕ) : Live n (fee m d) (rows n z m d i P L U) := by
  have he : Accepts n (bits d) (fun _ => z) := fun _ _ => (show z < n by omega)
  have hb := Nat.le_add_right n (stepCount (bits d))
  have hf : Accepts n (keyBits m d) (field z m d P L U) :=
    join_safe (join_safe (fun _ _ => (show z+1 < n by omega)) (split_safe hp).1) (join_safe hl hu)
  exact concat_safe (wide_safe hz hl hu) (concat_safe
    (conj_safe ((hp _ (by omega)).trans_le hb) (step_before _ _))
    (mux_safe (by omega) (hf.weaken (by omega)) ((raw_safe hz he he m i false).weaken (by omega))))

theorem before (hp : Accepts n (head m+3) P) (d : ℕ) :
    Accepts (n+fee m d) (keyBits m d+1) (cell n m d P) := by
  rw [fee,← Nat.add_assoc,← Nat.add_assoc]
  exact join_safe (mux_before _ _) (fun _ _ => (hp _ (by omega)).trans_le (by omega))

theorem read {l h : BitVec (bits d)} {a : Instruction m} (hz : FixedPair v z)
    (hp : Reads v P (code a)) (hl : Stores v L l) (hu : Stores v U h)
    (x : BitVec (bits d)) (i : Fin m) (hr : Runs n (fee m d) (rows n z m d i.val P L U) v) :
    let k := chooseKey d i (a,x,l,h)
    Reads v (cell n m d P) (code (RectMark.addr k.1,k.2)) := by
  intro k
  obtain ⟨hw,ht⟩ := concat_run hr
  obtain ⟨hb,hm⟩ := concat_run ht
  have hn : Reads v (fun _ => z+1) (code true) := fun _ => hz.2
  have hf : Reads v (field z m d P L U) (code ((true,a.1),l,h)) :=
    (hn.paired hp.parts.1).paired ((stores_code.mp hl).paired (stores_code.mp hu))
  have he := raw_run (d:=d) hz (zero_stores hz _) (zero_stores hz _) i.castSucc false
  have hs := mux_run hf he hm
  have ha : v (P (head m)) = a.2.1 := hp.parts.2.parts.1 0
  have ht' := conj_run hb
  rw [ha,wide_run hz hl hu hw] at ht'
  rw [ht'] at hs
  have hk : Reads v (muxWord (n+stepCount (bits d)+2)) (code k.1) := by
    simp only [k,chooseKey,QueryKey.selectKey,apply_ite BitCircuit.code]
    exact hs
  have hc : Reads v (fun _ => P (head m+1)) (code k.2) :=
    fun _ => hp.parts.2.parts.2.parts.1 0
  have hy := (addr_reads hk).paired hc
  rw [SortedJoin.width_word] at hy
  exact hy

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Rotor
section

/-! The address printer is total even on malformed requests. On the
admissible domain it has precisely the desired action on the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext PulseRoutePlace EffectiveLibraryBits
open CircuitPrinter (step)
open SchurControl (store)
variable {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library}
    {N M d D B a n m k : ℕ} {H ε : ℝ} {v : Σ n, Circuit n} {l : List ℕ}
    {J : Type} [Fintype J] {τ : J → Bits a}

def axes (a k m : ℕ) : Equiv.Perm (Fin m) :=
  mounted (a:=min a m) (n:=0) k (by simp)

def rotor (a k : ℕ) (v : Σ n, Circuit n) : Σ n, Circuit n :=
  ⟨v.1,relabel (axes a k v.1) v.2⟩

theorem axes_eq (h : a+n ≤ m) : axes a k m = mounted k h := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  refine (route_full (k:=k) (n:=0) (a:=min a m) (by simp) i).symm.trans ?_
  rw [min_eq_left (by omega : a ≤ m)]
  exact route_full h i

theorem rotor_print {a k : ℕ → ℕ} (hv : Printed V) (ha : Fast a) (hk : Fast k) :
    Printed (fun i => rotor (a i) (k i) (V i)) :=
  print (n:=fun _ => 0) hv (SmallUniform.min_fast.comp (ha.pair hv.1)) hk
    (fun i => by simp)

theorem rotor_trace (h : Trace V lib N M d D B H v l) (a k : ℕ) :
    Trace V lib N M d D B H (rotor a k v) l := by
  obtain ⟨b,hb,g,hg,ks,hs,hc⟩ := h.receipt
  let σ := axes a k v.1
  have hx : Receipt V lib N M d D H (relabel σ v.2) b g ks l :=
    ⟨relabel_price hc.outer σ,relabel_price hc.inner σ,hc.cap⟩
  exact hx.trace h.1 hb hg hs h.2.2.2.1

theorem rotor_step (τ : J → Bits a) (k : ℕ) (x y : J → Space n)
    (h : let ρ := fun j => τ j ∘ spin a k
         step v (store ρ x) (store ρ y) ε) :
    step (rotor a k v) (store τ x) (store τ y) ε := by
  obtain ⟨hw,he⟩ := h
  refine ⟨hw,?_⟩
  simp only [rotor,axes_eq (k:=k) hw]
  exact (defect hw τ k _ x y).trans_le he

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical All
section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open InteractionLayerShare (Positive)
open QuerySegmentsTargets (Coeff)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {J : Type} [Fintype J]
    {A C p δ : ℝ} {M d w D G R a t L : ℕ} {τ : J → Bits a}

/-- Every digital word in the promised interval is present, including the
integer bit, the all-zero word and arbitrary allowed precision. -/
abbrev Words (a D L : ℕ) (p : ℝ) :=
  {j : Bits a // magnitude id j ≤ 1 ∧ (D:ℝ)*magnitude id j ≤ (L:ℝ)^p}

def bits (a D L : ℕ) (p : ℝ) (j : Words a D L p) : Bits a := j.val

abbrev Raw (J : Type) (M d : ℕ) :=
  (J → ℂ) × (∀ k : Positive M, Coeff J k.val.val d)

def vector (τ : J → Bits a) (hd : 1 ≤ d) (f : J → ℝ) (q : Raw J M d) :=
  bus τ hd (fun z : Unit × J => q.1 z.2)
    (RetainedRegisters.basis (M:=M) (d:=d) f (fun k _ => q.2 k)) ()

abbrev Data (τ : J → Bits a) (hd : 1 ≤ d) (M w : ℕ) :=
  {q : Raw J M d // (∀ (k : Positive M) (j : J) (u : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width u.1.val → q.2 k j u = 0) ∧
    ‖vector τ hd (fun _ => 0) q‖ ≤ 1}

def allInputs (τ : J → Bits a) (hd : 1 ≤ d) (M w : ℕ) (f : J → ℝ)
    (q : Data τ hd M w) := vector τ hd f q.val

theorem binary_all (hl : start A C p t ≤ L)
    (hd : 1 ≤ d) (hj : d ≤ D) (hw : w ≤ D) (hm : M ≤ D^2) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hG : G ≤ frequency A C p L ^ t)
    (hi : 0 < M → 2 ≤ d → Installed V lib (frequency A C p L) M D G R δ) (ha : a ≤ L^t) :
    let τ := bits a D L p
    Exact V lib (frequency A C p L) M d D G δ (allInputs τ hd M w (fun _ => 0))
      (allInputs τ hd M w (fun j => -magnitude τ j))
      (M * L^total ⌈p⌉₊ t) (Real.exp (-A*L)) := by
  intro ρ
  let X := Data ρ hd M w
  let x : Coeffs X (Words a D L p) M d := fun k i => i.val.2 k
  let z : X × Words a D L p → ℂ := fun u => u.1.val.1 u.2
  have ev (f : Words a D L p → ℝ) :
      allInputs ρ hd M w f = bus ρ hd z (RetainedRegisters.basis f x) := by
    funext i
    rfl
  rw [ev,ev]
  by_cases h : M = 0 ∨ d = 1
  · exact idle ρ hd _ x z h (Real.exp_pos _).le
  have hj' : Function.Injective ρ := fun _ _ e => Subtype.ext e
  apply simultaneous hl hd hj hw hm hD ht hG (hi (by omega) (by omega)) ha hj'
    (fun j => j.property.1) (fun j => j.property.2) x z
  · exact fun k i => i.property.1 k
  · rw [← ev]
    exact fun i => i.property.2

end FourierSchur.MainPhysical.Digital

end
end

-- Register Bus Flag
section

/-! The alphabet test reads an arm bit from the coherent input,
so a single printed sweep can act on all lengths at once. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterBus
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open InteractionLayerFlag (answer Holds count output sampleGate)
open DiscreteGaussianPrint (emit emit_bounds emit_uniform)
open RowRecursionPrint (latched xor_run)
open SmallEraseTM (parameters)
open NandCompiler (ket join zeros right left join_right join_left)
open QuerySegments (sample)
open Transport (cis)

def size (d k : ℕ) := count d k + 4
def port (n d k : ℕ) := n + count d k + 3
def body (n d k a : ℕ) (X : ℕ → ℕ) :=
  concatAt (count d k) (InteractionLayerFlag.rows n d k true X)
    (selectBody (n+count d k) (output n d k) n a)

def work (d k : ℕ) := size d k + 1
abbrev scratch (d k : ℕ) := 1 + work d k
abbrev room (n d k : ℕ) := n + scratch d k

theorem port_lt (n d k : ℕ) : port n d k < n + size d k := by
  unfold port size
  omega

section
variable {n d k a : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool} {x : Bits n} {j : Fin d}

theorem live (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (ha : a < n) :
    Live n (size d k) (body n d k a X) := by
  have h : 0 < count d k := by rw [InteractionLayerFlag.count_exact]; omega
  exact concat_safe (InteractionLayerFlag.safe hx k true)
    (select_safe (InteractionLayerFlag.before _ _ _) (by omega) (by omega))

theorem output_value (hx : Encodes v (Nat.clog 2 d) X j.val)
    (h : Runs n (size d k) (body n d k a X) v) :
    v (port n d k) = answer k (v a) j := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  have h₀ : v n = false := (firstPair_run (concat_run h₁).1).1
  rw [port,select_result h₂,InteractionLayerFlag.result (j:=j) hx h₁,h₀]
  cases v a <;> rfl

def oracle (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Fin n) :
    Circuit (room n d k) :=
  emit (Nat.lt_succ_self _) (live hx k a.isLt) (port_lt _ _ _)

theorem oracle_run {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a : Fin n) :
    run (oracle hx k a) (ket (join x (zeros (scratch d k)))) =
      ket (latched x (answer k (x a) j) (work d k)) := by
  have hr : run (oracle hx k a) (ket (latched x false (work d k))) =
      ket (latched x (false ^^ answer k (x a) j) (work d k)) := by
    apply xor_run
    intro v hv he
    rw [← hv a]
    apply output_value (j:=j) _ he
    intro i hi
    exact (hv ⟨_,hx i hi⟩).trans (h i hi)
  simpa only [InteractionLayerFlag.latched_clean,Bool.false_xor] using hr

def mark (n d k : ℕ) : Fin (room n d k) := right n _ (left 1 (work d k) 0)

def phase (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Fin n) (p : Fin 3)
    (neg : Bool) : Circuit (room n d k) :=
  oracle hx k a ++ [sampleGate (mark n d k) p neg] ++ dagger (oracle hx k a)

theorem phase_run {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a : Fin n) (p : Fin 3) (neg : Bool) :
    run (phase hx k a p neg) (ket (join x (zeros (scratch d k)))) =
      (if answer k (x a) j then cis (if neg then -sample p else sample p) else 1) •
        ket (join x (zeros (scratch d k))) := by
  have hs (y : Bits (room n d k)) :
      run [sampleGate (mark n d k) p neg] (ket y) =
        (if y (mark n d k) then cis (if neg then -sample p else sample p) else 1) • ket y :=
    InteractionLayerFlag.sample_on _ _ _ _
  have hm (b : Bool) : latched x b (work d k) (mark n d k) = b := by
    rw [mark,latched,join_right,join_left]
  rw [phase,run_append,run_append,oracle_run h,hs,hm,map_smul,← oracle_run h,run_dagger,
    LinearIsometryEquiv.symm_apply_apply]

theorem phase_length (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Fin n)
    (p : Fin 3) (neg : Bool) :
    4*size d k+3 ≤ (phase hx k a p neg).length ∧
      (phase hx k a p neg).length ≤ 24*size d k+3 := by
  have ht : 2*size d k+1 ≤ (oracle hx k a).length ∧
      (oracle hx k a).length ≤ 12*size d k+1 :=
    emit_bounds (Nat.lt_succ_self _) (live hx k a.isLt) (port_lt _ _ _)
  rw [phase,List.length_append,List.length_append,dagger_cost,List.length_singleton]
  omega

end

section
variable {n d k i : ℕ → ℕ} {a : ∀ q, Fin (n q)} {X : ℕ → ℕ → ℕ}
  {p : ℕ → Fin 3} {neg : ℕ → Bool}

theorem size_fast (hd : Fast d) (hk : Fast k) : Fast (fun q => size (d q) (k q)) :=
  nplus (InteractionLayerFlag.count_fast hd hk) (fast_const 4)

theorem work_fast (hd : Fast d) (hk : Fast k) : Fast (fun q => work (d q) (k q)) :=
  nplus (size_fast hd hk) (fast_const 1)

theorem room_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => room (n q) (d q) (k q)) :=
  nplus hn (nplus (fast_const 1) (work_fast hd hk))

theorem body_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) (hi : Fast i)
    (hx : TableBits X) :
    TableRows (fun q => body (n q) (d q) (k q) (i q) (X q)) := by
  have ht := InteractionLayerFlag.count_fast hd hk
  intro j hj
  exact concat_fast ht (InteractionLayerFlag.rows_fast hn hd hk (fast_const true) hx)
    (fun {_} hu => select_fast (nplus hn ht) (InteractionLayerFlag.output_fast hn hd hk) hn hi hu) hj

theorem oracle_uniform (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast (fun q => (a q).val))
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q)) :
    Uniform parameters (fun q => room (n q) (d q) (k q)) (fun q => oracle (hx q) (k q) (a q)) :=
  emit_uniform (R:=fun q => body (n q) (d q) (k q) (a q).val (X q))
    hn (work_fast hd hk) (size_fast hd hk)
    (body_fast (hn.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst)
      (hk.comp TMPair.unpair.fst) (ha.comp TMPair.unpair.fst) hX)
    (nplus (nplus hn (InteractionLayerFlag.count_fast hd hk)) (fast_const 3))
    (fun _ => Nat.lt_succ_self _) (fun q => live (hx q) _ (a q).isLt) (fun _ => port_lt _ _ _)

theorem phase_uniform (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast (fun q => (a q).val))
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q))
    (hp : Fast (fun q => (p q).val)) (hneg : Fast neg) :
    Uniform parameters (fun q => room (n q) (d q) (k q))
      (fun q => phase (hx q) (k q) (a q) (p q) (neg q)) := by
  have h := oracle_uniform (a:=a) hn hd hk ha hX hx
  have g := InteractionLayerFlag.sample_uniform_var (i:=fun q => mark (n q) (d q) (k q))
    (room_fast hn hd hk) hn hp hneg
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h g) (TMAdjoint.uniform_dagger h)

end
end FourierSchur.RegisterBus

end
end

-- Circuit Printer Push
section

/-! Bounded binary stack, one bit per surviving node. The transducer
stores the next height in unary and a word of at most that height. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open EffectiveLibraryTime Polynomial
def push (ok bit : ℕ → Bool) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i z => if ok i then Nat.bit (bit i) z else z)

theorem push_nil (ok bit : ℕ → Bool) : push ok bit 0 = 0 := rfl

theorem push_more (ok bit : ℕ → Bool) (i : ℕ) : push ok bit (i+1) =
    if ok i then Nat.bit (bit i) (push ok bit i) else push ok bit i := rfl

theorem push_bound (ok bit : ℕ → Bool) (i : ℕ) : push ok bit i < 2^i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [push_more,pow_succ]
    split
    · cases bit i <;> simp only [Nat.bit_true,Nat.bit_false] <;> omega
    · omega

variable {α : Type} [Data α] {n : α → ℕ} {z : α → Bool} {x : α → ℕ}
theorem bit_fast_aux (hb : Fast z) (hx : Fast x) :
    Fast (fun a => Nat.bit (z a) (x a)) := by
  have he : (fun a => Nat.bit (z a) (x a)) =
      fun a => if z a then 2*x a+1 else 2*x a := by
    funext a
    cases z a <;> simp
  rw [he]
  have ht := nprod (fast_const 2) hx
  exact hb.branch (nplus ht (fast_const 1)) ht

def advance (ok bit : α → ℕ → Bool) (v : α × Ix × ℕ) : α × Ix × ℕ :=
  (v.1,⟨v.2.1.val+1⟩,if ok v.1 v.2.1.val then Nat.bit (bit v.1 v.2.1.val) v.2.2 else v.2.2)

omit [Data α] in
theorem advance_apply (ok bit : α → ℕ → Bool) (a : α) (j : ℕ) :
    (advance ok bit)^[j] (a,⟨0⟩,0) = (a,⟨j⟩,push (ok a) (bit a) j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem push_fast (hn : Small n) (ok bit : α → ℕ → Bool)
    (ho : Fast (fun z : α × Ix => ok z.1 z.2.val))
    (hb : Fast (fun z : α × Ix => bit z.1 z.2.val)) :
    Fast (fun a => push (ok a) (bit a) (n a)) := by
  have hi := fast_id (α:=α × Ix × ℕ)
  have hj := (Small.of_fast hi.snd.fst).add (Small.const 1)
  have hm := hi.fst.pair hi.snd.fst
  have hu : Fast (advance ok bit) :=
    hi.fst.pair (Fast.pair (show Fast (fun z : α × Ix × ℕ => Ix.mk (z.2.1.val+1)) from hj)
      ((ho.comp hm).branch (bit_fast_aux (hb.comp hm) hi.snd.snd) hi.snd.snd))
  obtain ⟨P,hP⟩ := hn.bound
  let A := 2*X + 1 + (2*P + 1 + P)
  have h := EffectiveLibraryBits.iterate hn.digits
    (fast_id.pair (fast_const (Ix.mk 0,(0:ℕ)))) hu A
  have h' := h (by
    intro a j hj
    rw [List.length_replicate] at hj
    have hp := hj.trans (hP a)
    rw [advance_apply,size_pair,size_pair,size_ix]
    simp only [A,eval_add,eval_mul,eval_ofNat,eval_X,eval_one]
    have := TMRequest.size_bound _ _ (push_bound (ok a) (bit a) j)
    omega)
  have h'' := h'.snd.snd
  simp only [List.length_replicate,advance_apply] at h''
  exact h''

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Notice
section

/-! Access to a bank of arbitrary scan keys, conditional only on the
semantic invariant that decoding and re-encoding each raw key is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerRoute (Keys Fields fitsCard notices shifts parts)
open QueryKey (bits keyBits)
open InteractionLayerFlag (letter letter_stores letter_fast)

open RegisterLoading (Carries)
variable {n m d j z w : ℕ} {v : ℕ → Bool} {X Y A : DataBank} {P L U : ℕ → ℕ}

open InteractionLayerEvolve (decodeKey)

def lower (m : ℕ) (P : ℕ → ℕ) := beyond (1+Nat.clog 2 (m+1)) P
def upper (m d : ℕ) (P : ℕ → ℕ) := beyond (bits d) (lower m P)

theorem key_safe (hp : Accepts n (keyBits m d+1) P) :
    P 0 < n ∧ Accepts n (bits d) (lower m P) ∧ Accepts n (bits d) (upper m d P) := by
  have he := (split_safe hp).1
  unfold keyBits at he
  exact ⟨hp _ (by omega),split_safe (split_safe he).2⟩

theorem raw_reads {a : QueryKey.Raw m d} (hp : Reads v P (BitCircuit.code (RectMark.addr a))) :
    Reads v P (BitCircuit.code a) := by
  intro i
  have he := congrFun ((RectMark.digits (BitCircuit.width (QueryKey.Raw m d))).apply_symm_apply (BitCircuit.code a)) i
  exact (hp (Fin.cast (SortedJoin.width_word _).symm i)).trans he

theorem key_reads {x : Keys m d} (i : Fin m) (hp : Reads v P (BitCircuit.code (x i)))
    (hx : RectMark.addr (decodeKey m d (x i).1) = (x i).1) :
    v (P 0) = (parts d x i).1 ∧ Stores v (lower m P) (parts d x i).2.1 ∧
      Stores v (upper m d P) (parts d x i).2.2 := by
  have ha := hp.parts.1
  rw [← hx] at ha
  have hr := raw_reads ha
  exact ⟨hr.parts.1.parts.1 0, stores_code.mpr hr.parts.2.parts.1,
    stores_code.mpr hr.parts.2.parts.2⟩

def noticeCount (m d : ℕ) := 2+fee (bits d)*m
def noticeBank (n d : ℕ) (P : ℕ → ℕ) :=
  fun i => joinAt 1 (fun _ => testOut (n+2+fee (bits d)*i+diffFee (bits d)) (bits d))
    (fun _ => P i)

def noticeRows (n m d j : ℕ) (X : DataBank) :=
  concatAt 2 firstPair (tile (fee (bits d)) fun i =>
    checks (n+2+fee (bits d)*i) n (bits d) j (X i 0) (lower m (X i)) (upper m d (X i)))

theorem notice_safe (hx : Available n m (keyBits m d+1) X) (j : ℕ) :
    Live n (noticeCount m d) (noticeRows n m d j X) := by
  refine concat_safe (firstPair_safe n) (tile_safe ?_)
  intro i hi
  obtain ⟨hc,hl,hu⟩ := key_safe (hx i hi)
  exact checks_safe (by omega) (hc.trans_le (by omega)) (hl.weaken (by omega)) (hu.weaken (by omega)) j

theorem notice_before (hp : Accepts n m P) (d : ℕ) :
    Available (n+noticeCount m d) m 2 (noticeBank n d P) := by
  intro i hi
  refine join_safe (w:=1) (d:=1) ?_ ?_
  · intro k _
    apply (test_before _ _).trans_le
    rw [Nat.add_assoc _ (diffFee _),← fee,Nat.add_assoc _ (_*_),← Nat.mul_succ,
      noticeCount,← Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
  · intro k _
    exact (hp _ hi).trans_le (Nat.le_add_right _ _)

theorem notice_run {x : Keys m d} {neg : Fin m → Bool}
    (hx : ∀ i : Fin m, Reads v (X i.val) (BitCircuit.code (x i)))
    (ha : ∀ i, RectMark.addr (decodeKey m d (x i).1) = (x i).1)
    (hp : ∀ i : Fin m, v (P i.val) = neg i)
    (hj : j ≤ d)
    (hr : Runs n (noticeCount m d) (noticeRows n m d j X) v) :
    Carries v (noticeBank n d P) (notices d j neg x) := by
  obtain ⟨hz,ht⟩ := concat_run hr
  intro i
  obtain ⟨hc,hl,hu⟩ := key_reads i (hx i) (ha i)
  have hh := checks_run (firstPair_run hz) (parts d x i) hc hl hu hj (tile_run ht i.val i.isLt)
  have hb : Reads v (fun _ => testOut (n+2+fee (bits d)*i.val+diffFee (bits d)) (bits d))
      (BitCircuit.code (fitsCard j (parts d x i))) := fun _ => hh
  have hn : Reads v (fun _ => P i.val) (BitCircuit.code (neg i)) := fun _ => hp i
  have h : Reads v (noticeBank n d P i.val) (BitCircuit.code (notices d j neg x i)) :=
    addr_reads (hb.paired hn)
  have he := (reads_word (fin_numbered _)).mp h
  rw [SortedJoin.width_word] at he
  exact he

end FourierSchur.CircuitPrinter.Channel

end
end

-- Register Bus Sweep
section

/-! One physical row of arm-controlled phases. Both arm choices and
letters are read coherently in the canonical input order. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterBus
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open InteractionLayerFlag (answer Holds address address_safe slot)
open OriginalAlphabet
open InteractionLayerNext (Printed Trace)
open SmallEraseTM (parameters)
open NandCompiler (ket join zeros right left join_right join_left)
open QuerySegments (sample)
open Transport (cis)
open BitCircuit (code)

abbrev input (n m d : ℕ) := n+m + m*Nat.clog 2 d
abbrev bank (n m d k : ℕ) := room (input n m d) d k

section
variable {n m d k : ℕ}

def bits (tag : Bits n) (a : Bits m) (x : Fin m → Fin d) : Bits (input n m d) :=
  join (join tag a)
    ((GridTensorCore.read (Hot.rows m (Nat.clog 2 d))).symm fun i => code (x i))

def arm (n d : ℕ) (i : Fin m) : Fin (input n m d) :=
  left (n+m) _ (right n m i)

theorem arm_at (tag : Bits n) (a : Bits m) (x : Fin m → Fin d) (i : Fin m) :
    bits tag a x (arm n d i) = a i := by
  rw [bits,arm,join_left,join_right]

theorem holds (tag : Bits n) (a : Bits m) (x : Fin m → Fin d) (i : Fin m) :
    Holds (address_safe (n+m) d i) (bits tag a x) (x i) := by
  intro j hj
  let f := fun l => code (x l)
  let L := Hot.rows m (Nat.clog 2 d)
  refine (join_right (join tag a) ((GridTensorCore.read L).symm f) (L ⟨i,⟨j,hj⟩⟩)).trans ?_
  refine (congrFun (congrFun ((GridTensorCore.read L).apply_symm_apply f) i) ⟨j,hj⟩).trans ?_
  exact LabelRankBits.code_fin _ _

def sign (M : ℕ) (back : Bool) (i : ℕ) :=
  if back then decide (i < M) else !(decide (i < M))

def entry (hm : 0 < m) (n d k M : ℕ) (p : Fin 3) (back : Bool) (i : ℕ) :
    Circuit (bank n m d k) :=
  phase (address_safe (n+m) d (slot hm i)) k (arm n d (slot hm i)) p (sign M back i)

def sweep (hm : 0 < m) (n d k M : ℕ) (p : Fin 3) (back : Bool) : Circuit (bank n m d k) :=
  (List.range m).flatMap (entry hm n d k M p back)

def factor (k M : ℕ) (p : Fin 3) (back : Bool) (a : Bits m) (x : Fin m → Fin d) (i : Fin m) :=
  if answer k (a i) (x i) then cis (if sign M back i.val then -sample p else sample p) else 1

theorem entry_run (hm : 0 < m) (k M : ℕ) (p : Fin 3) (back : Bool) (tag : Bits n)
    (a : Bits m) (x : Fin m → Fin d) (i : Fin m) :
    run (entry hm n d k M p back i.val) (ket (join (bits tag a x) (zeros (scratch d k)))) =
      factor k M p back a x i • ket (join (bits tag a x) (zeros (scratch d k))) := by
  unfold entry
  rw [phase_run (holds tag a x (slot hm i.val)),arm_at,InteractionLayerFlag.slot_eq]
  rfl

theorem sweep_run (hm : 0 < m) (k M : ℕ) (p : Fin 3) (back : Bool) (tag : Bits n)
    (a : Bits m) (x : Fin m → Fin d) :
    run (sweep hm n d k M p back) (ket (join (bits tag a x) (zeros (scratch d k)))) =
      (∏ i, factor k M p back a x i) • ket (join (bits tag a x) (zeros (scratch d k))) :=
  InteractionLayerFlag.product_run _ _ _ (entry_run hm k M p back tag a x)

theorem sweep_length (hm : 0 < m) (n d k M : ℕ) (p : Fin 3) (back : Bool) :
    m*(4*size d k+3) ≤ (sweep hm n d k M p back).length ∧
      (sweep hm n d k M p back).length ≤ m*(24*size d k+3) := by
  let U := entry hm n d k M p back
  have h (s : ℕ) :
      s*(4*size d k+3) ≤ ((List.range s).flatMap U).length ∧
        ((List.range s).flatMap U).length ≤ s*(24*size d k+3) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have e := phase_length (address_safe (n+m) d (slot hm s)) k
        (arm n d (slot hm s)) p (sign M back s)
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
        Nat.succ_mul s (4*size d k+3),Nat.succ_mul s (24*size d k+3)]
      exact ⟨Nat.add_le_add ih.1 e.1,Nat.add_le_add ih.2 e.2⟩
  exact h m

theorem sweep_cost (hm : 0 < m) (n : ℕ) (hk : k ≤ Nat.clog 2 d) (M : ℕ)
    (p : Fin 3) (back : Bool) :
    (sweep hm n d k M p back).length + scratch d k ≤ m*(384*InteractionLayerWire.phaseRate d+3) := by
  have he := InteractionLayerFlag.count_rate hk
  have hg : 0 < InteractionLayerWire.phaseRate d := by unfold InteractionLayerWire.phaseRate; positivity
  have hb : 24*size d k+3 + scratch d k ≤ 384*InteractionLayerWire.phaseRate d+3 := by
    unfold scratch work size
    omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left m hb)
  rw [Nat.mul_add]
  exact Nat.add_le_add (sweep_length hm n d k M p back).2 (Nat.le_mul_of_pos_left _ hm)

end
section
variable {n m d k M i : ℕ → ℕ} {back : ℕ → Bool} {p : ℕ → Fin 3}

theorem input_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) :
    Fast (fun q => input (n q) (m q) (d q)) :=
  InteractionLayerFlag.inputs_fast (nplus hn hm) hm hd

theorem bank_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => bank (n q) (m q) (d q) (k q)) :=
  room_fast (input_fast hn hm hd) hd hk

theorem entry_uniform (hm : ∀ q, 0 < m q) (hn : Fast n) (hw : Fast m)
    (hd : Fast d) (hk : Fast k) (hM : Fast M) (hp : Fast (fun q => (p q).val))
    (hb : Fast back) (hi : Fast i) :
    Uniform parameters (fun q => bank (n q) (m q) (d q) (k q))
      (fun q => entry (hm q) (n q) (d q) (k q) (M q) (p q) (back q) (i q)) := by
  have hu := TMPair.unpair.fst
  have hj := TMDiv.nat_mod.comp (hi.pair hw)
  have hc := EffectiveLibraryBinary.nat_lt.comp (hi.pair hM)
  exact phase_uniform (X:=fun q => address (n q + m q) (d q) (i q % m q))
    (a:=fun q => arm (n q) (d q) (slot (hm q) (i q)))
    (input_fast hn hw hd) hd hk (nplus hn hj)
    (InteractionLayerFlag.address_fast ((nplus hn hw).comp hu) (hd.comp hu) (hj.comp hu))
    (fun q => address_safe (n q+m q) (d q) (slot (hm q) (i q))) hp (hb.branch hc hc.not)

theorem sweep_uniform (hm : ∀ q, 0 < m q) (hn : Fast n) (hw : Fast m)
    (hd : Fast d) (hk : Fast k) (hM : Fast M) (hp : Fast (fun q => (p q).val))
    (hb : Fast back) :
    Uniform parameters (fun q => bank (n q) (m q) (d q) (k q))
      (fun q => sweep (hm q) (n q) (d q) (k q) (M q) (p q) (back q)) := by
  refine uniform_range
    (fun q => entry (hm q) (n q) (d q) (k q) (M q) (p q) (back q))
    (bank_fast hn hw hd hk) hw ?_ ?_
  · intro q
    exact (Nat.le_mul_of_pos_right (m q) (by omega : 0 < 4*size (d q) (k q)+3)).trans
      (sweep_length (hm q) (n q) (d q) (k q) (M q) (p q) (back q)).1
  · have h := TMPair.unpair.fst
    exact entry_uniform (p:=fun z => p z.unpair.1) (fun z => hm z.unpair.1)
      (hn.comp h) (hw.comp h) (hd.comp h) (hk.comp h) (hM.comp h)
      (hp.comp h) (hb.comp h) TMPair.unpair.snd

theorem sweep_printed (hm : ∀ q, 0 < m q) (hn : Fast n) (hw : Fast m)
    (hd : Fast d) (hk : Fast k) (hM : Fast M) (hp : Fast (fun q => (p q).val))
    (hb : Fast back) :
    Printed (fun q => ⟨bank (n q) (m q) (d q) (k q),
      sweep (hm q) (n q) (d q) (k q) (M q) (p q) (back q)⟩) := by
  have h := sweep_uniform (p:=p) hm hn hw hd hk hM hp hb
  exact ⟨bank_fast hn hw hd hk,h,TMAdjoint.uniform_dagger h⟩

end
end FourierSchur.RegisterBus

end
end

-- Circuit Printer Digit
section

/-! One binary stack per requested output bit suffices to calculate
a clipped ancestor instruction. Missing frames decode to the idle word. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open ExactPanel
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
def frame (M x : ℕ) (b : Bool) (e : ℕ) : Code :=
  (InteractionLayerPanel.offset M b (2*(x/2^(e+1))*2^e),true,
    decide (x/2^e=2*(x/2^(e+1))+1) ^^ b,false)

theorem stack_nil (M k x : ℕ) (b : Bool) (d : ℕ) : stack M k x b 0 d = empty M := rfl

theorem stack_more (M k x : ℕ) (b : Bool) (n d : ℕ) :
    stack M k x b (n+1) d = if fork x n < k then
      if d=0 then frame M x b n else stack M k x b n (d-1)
    else stack M k x b n d := rfl

theorem stack_bit (M k x : ℕ) (b : Bool) (f : Code → Bool) (n d : ℕ) :
    f (stack M k x b n d) =
      ((push (fun e => decide (fork x e < k))
        (fun e => f (frame M x b e) ^^ f (empty M)) n).testBit d ^^ f (empty M)) := by
  induction n generalizing d with
  | zero => simp [stack_nil,push_nil]
  | succ n ih =>
    rw [push_more,stack_more]
    by_cases h : fork x n < k
    · rw [if_pos h,if_pos (decide_eq_true h)]
      cases d with
      | zero =>
        rw [if_pos rfl,Nat.testBit_bit_zero]
        cases f (frame M x b n) <;> cases f (empty M) <;> rfl
      | succ d =>
        rw [if_neg (Nat.succ_ne_zero _),Nat.testBit_bit_succ,Nat.add_sub_cancel]
        exact ih _
    · rw [if_neg h,if_neg (by simp [h])]
      exact ih _

def atBit (h j : ℕ) (z : Code) : Bool :=
  if j < h then z.1.testBit j
  else if j = h then z.2.1 else if j = h+1 then z.2.2.1 else z.2.2.2

variable {α : Type} [Data α] {M k x n d h j : α → ℕ} {b : α → Bool} {z : α → Code}

theorem atBit_fast (hh : Fast h) (hj : Fast j) (hz : Fast z) :
    Fast (fun q => atBit (h q) (j q) (z q)) :=
  A2TM.choose (p:=fun q => j q < h q) (nat_lt.comp (hj.pair hh))
    (SmallUniform.bit_fast.comp (hz.fst.pair hj))
    (A2TM.choose (p:=fun q => j q = h q) (nat_eq.comp (hj.pair hh)) hz.snd.fst
      (A2TM.choose (p:=fun q => j q = h q+1) (nat_eq.comp (hj.pair (nplus hh (fast_const 1))))
        hz.snd.snd.fst hz.snd.snd.snd))

theorem empty_fast (hm : Fast M) : Fast (fun q => empty (M q)) :=
  (nprod (fast_const 2) hm).pair (fast_const (false,false,false))

theorem fork_fast (hx : Fast x) (hn : Small n) :
    Fast (fun q => fork (x q) (n q)) := by
  have hl := A2TMSqrt.power (hn.add (Small.const 1))
  exact nprod (nplus (nprod (fast_const 2) (TMDiv.nat_div.comp (hx.pair hl)))
    (fast_const 1)) (A2TMSqrt.power hn)

theorem frame_fast (hm : Fast M) (hx : Fast x) (hb : Fast b) (hn : Small n) :
    Fast (fun q => frame (M q) (x q) (b q) (n q)) := by
  have hl := A2TMSqrt.power (hn.add (Small.const 1))
  have hp := A2TMSqrt.power hn
  have hu := nprod (fast_const 2) (TMDiv.nat_div.comp (hx.pair hl))
  have hv := nprod hu hp
  have hw := nat_eq.comp ((TMDiv.nat_div.comp (hx.pair hp)).pair (nplus hu (fast_const 1)))
  exact (hb.branch (nplus hm hv) hv).pair
    ((fast_const true).pair ((hw.xor hb).pair (fast_const false)))

theorem stack_fast (hm : Fast M) (hk : Fast k) (hx : Fast x) (hb : Fast b)
    (hn : Small n) (hd : Fast d) (hh : Fast h) (hj : Fast j) :
    Fast (fun q => atBit (h q) (j q) (stack (M q) (k q) (x q) (b q) (n q) (d q))) := by
  have he (q : α) := stack_bit (M q) (k q) (x q) (b q) (atBit (h q) (j q)) (n q) (d q)
  simp only [he]
  refine Fast.xor (SmallUniform.bit_fast.comp (Fast.pair ?_ hd))
    (atBit_fast hh hj (empty_fast hm))
  apply push_fast hn
  · have f := fast_id (α:=α × Ix)
    exact nat_lt.comp ((fork_fast (hx.comp f.fst) (Small.of_fast f.snd)).pair (hk.comp f.fst))
  · have f := fast_id (α:=α × Ix)
    have hl := frame_fast (hm.comp f.fst) (hx.comp f.fst) (hb.comp f.fst) (Small.of_fast f.snd)
    exact (atBit_fast (hh.comp f.fst) (hj.comp f.fst) hl).xor
      ((atBit_fast hh hj (empty_fast hm)).comp f.fst)

theorem eval_fast (hm : Fast M) (hk : Fast k) (hx : Fast x) (hb : Fast b)
    (hn : Small n) (hd : Fast d) (hh : Fast h) (hj : Fast j) :
    Fast (fun q => atBit (h q) (j q) (eval (M q) (k q) (x q) (b q) (n q) (d q))) := by
  simp only [eval,apply_ite (atBit _ _)]
  have he := atBit_fast hh hj (empty_fast hm)
  have ht : Fast (fun q => ((0:ℕ),true,b q,true)) :=
    (fast_const 0).pair ((fast_const true).pair (hb.pair (fast_const true)))
  exact A2TM.choose (p:=fun q => x q < k q) (nat_lt.comp (hx.pair hk))
    (fast_if_eq (z:=0) hd (atBit_fast hh hj ht)
      (fast_if_eq (z:=1) hd he (stack_fast hm hk hx hb hn
        (nat_sub.comp (hd.pair (fast_const 2))) hh hj))) he

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Shift
section

/-! Unconditional forward and backward alphabet shifts on a bank of sites.
The inverse uses a ripple adder. Bits above the physical digit width
can be discarded once the lower endpoint sum fits the large alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerRoute (Keys Fields fitsCard notices shifts parts)
open QueryKey (bits keyBits)
open InteractionLayerFlag (letter letter_stores letter_fast)

open RegisterLoading (Carries)
variable {n m d j z w : ℕ} {v : ℕ → Bool} {X Y A : DataBank} {P L U : ℕ → ℕ}

open InteractionLayerEvolve (decodeKey)
def shiftCount (m d : ℕ) := 2+diffFee (bits d)*m
def shiftBank (n d : ℕ) := fun i => diffWord (n+2+diffFee (bits d)*i) (bits d)
def shiftRows (n m d : ℕ) (X Y : DataBank) :=
  concatAt 2 firstPair (tile (diffFee (bits d)) fun i =>
    diffRows (n+2+diffFee (bits d)*i) n (bits d) (letter n d (Y i)) (lower m (X i)))

theorem shift_safe (hx : Available n m (keyBits m d+1) X)
    (hy : Available n m (Nat.clog 2 d) Y) :
    Live n (shiftCount m d) (shiftRows n m d X Y) := by
  refine concat_safe (firstPair_safe _) (tile_safe ?_)
  intro i hi
  have hl := (key_safe (hx i hi)).2.1
  exact diff_safe (by omega) ((InteractionLayerFlag.letter_safe (hy i hi)).weaken (by omega))
    (hl.weaken (by omega))

theorem shift_before (n m d : ℕ) :
    Available (n+shiftCount m d) m (bits d) (shiftBank n d) := by
  intro i hi
  refine (diff_before _ _).weaken ?_
  rw [Nat.add_assoc _ (_*_),← Nat.mul_succ,shiftCount,← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem shift_run {x : Keys m d} {y : Fin m → Fin d}
    (hx : ∀ i : Fin m, Reads v (X i.val) (BitCircuit.code (x i)))
    (ha : ∀ i, RectMark.addr (decodeKey m d (x i).1) = (x i).1)
    (hy : ∀ i : Fin m, Encodes v (Nat.clog 2 d) (Y i.val) (y i).val)
    (hr : Runs n (shiftCount m d) (shiftRows n m d X Y) v) :
    Carries v (shiftBank n d) (shifts x y) := by
  obtain ⟨hz,ht⟩ := concat_run hr
  intro i
  have hl := (key_reads i (hx i) (ha i)).2.1
  have hp := firstPair_run hz
  exact stores_nat.mp (diff_run hp (letter_stores (j:=y i) hp (hy i)) hl (tile_run ht i.val i.isLt))

def restoreCount (m d : ℕ) := 2+sumFee (bits d)*m
def restoreBank (n d : ℕ) := fun i => sumWord (n+2+sumFee (bits d)*i)
def restoreRows (n m d j : ℕ) (X Y : DataBank) :=
  concatAt 2 firstPair (tile (sumFee (bits d)) fun i =>
    sumRows (n+2+sumFee (bits d)*i) (letter n j (Y i)) (lower m (X i)))

theorem restore_safe (hx : Available n m (keyBits m d+1) X)
    (hy : Available n m (Nat.clog 2 j) Y) :
    Live n (restoreCount m d) (restoreRows n m d j X Y) := by
  refine concat_safe (firstPair_safe _) (tile_safe ?_)
  intro i hi
  have hl := (key_safe (hx i hi)).2.1
  exact sum_safe (zeroHigh_safe (by omega) ((hy i hi).weaken (by omega)) _)
    (hl.weaken (by omega))

theorem restore_before (n m d : ℕ) :
    Available (n+restoreCount m d) m (Nat.clog 2 d) (restoreBank n d) := by
  intro i hi
  have h : n+2+sumFee (bits d)*i+sumFee (bits d) ≤ n+restoreCount m d := by
    rw [Nat.add_assoc _ (_*_),← Nat.mul_succ,restoreCount,← Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
  intro u hu
  exact (sum_before _ (bits d) u (by unfold bits; omega)).trans_le h

theorem restore_run {x : Keys m d} {y : Fin m → Fin j} {a : Fin m → Fin d}
    (hx : ∀ i : Fin m, Reads v (X i.val) (BitCircuit.code (x i)))
    (ha : ∀ i, RectMark.addr (decodeKey m d (x i).1) = (x i).1)
    (hy : ∀ i : Fin m, Encodes v (Nat.clog 2 j) (Y i.val) (y i).val)
    (he : ∀ i, (y i).val+(parts d x i).2.1.toNat = (a i).val)
    (hr : Runs n (restoreCount m d) (restoreRows n m d j X Y) v) :
    ∀ i : Fin m, Encodes v (Nat.clog 2 d) (restoreBank n d i.val) (a i).val := by
  obtain ⟨hz,ht⟩ := concat_run hr
  intro i
  have hl := (key_reads i (hx i) (ha i)).2.1
  have hu : Stores v (Y i.val) (RoutingCircuit.toBits (y i)) := by
    rw [stores_nat,RoutingCircuit.toBits_val]
    exact hy i
  have hp := zeroHigh_stores (firstPair_run hz) hu (bits d)
  have hs := stores_nat.mp (sum_run hp hl (tile_run ht i.val i.isLt))
  have hb := QueryKey.capacity d
  have hm := he i
  have hq := (a i).isLt
  rw [BitVec.toNat_add,BitVec.toNat_setWidth,RoutingCircuit.toBits_val,
    Nat.mod_eq_of_lt (by omega : (y i).val < 2^bits d),hm,
    Nat.mod_eq_of_lt (by omega : (a i).val < 2^bits d)] at hs
  exact fun k hk => hs k (by unfold bits; omega)

end FourierSchur.CircuitPrinter.Channel

end
end

-- Register Loading Idle
section

/-! On an idle key retain the original letter with one extra possible
value. On a live key retain only the sentinel d. This is the spectator
of the cut isometry, not an extra copy of the transformed data. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow
open BitCircuit (code)
open QueryKey (idle keyBits Static Layer)
open InteractionLayerEvolve (fiber idleLetter decoded_idle decode_site)
open InteractionLayerRoute (Keys)
open CircuitPrinter.Channel (key_reads key_safe)
open QueryCutLevel (Level)

variable {n z m d M : ℕ} {A X : DataBank} {v : ℕ → Bool}

def keepCost (d : ℕ) := 1+3*Nat.clog 2 (d+1)
def keepRows (n z d : ℕ) (A X : DataBank) :=
  tile (keepCost d) (fun i => muxRows (n+keepCost d*i) (A i 0)
    (fixedWord z d) (zeroHigh z (Nat.clog 2 d) (X i)))
def keepBank (n d : ℕ) (i : ℕ) := muxWord (n+keepCost d*i)

theorem keep_safe (hz : z+2 ≤ n) (ha : Available n m (keyBits m d+1) A)
    (hx : Available n m (Nat.clog 2 d) X) :
    Live n (keepCost d*m) (keepRows n z d A X) := by
  apply tile_safe
  intro i hi
  have hu := Nat.le_add_right n (keepCost d*i)
  exact mux_safe ((key_safe (ha i hi)).1.trans_le hu)
    ((fixedWord_safe _ _ _).weaken (hz.trans hu))
    (zeroHigh_safe (by omega) ((hx i hi).weaken hu) _)

theorem keep_before (n m d : ℕ) :
    Available (n+keepCost d*m) m (Nat.clog 2 (d+1)) (keepBank n d) := by
  intro i hi
  have h := Nat.mul_le_mul_left (keepCost d) hi
  rw [Nat.mul_succ] at h
  exact (mux_before (n+keepCost d*i) _).weaken (by change n+keepCost d*i+keepCost d ≤ _; omega)

theorem cast_read {x : Fin d} {Y : ℕ → ℕ} (hz : FixedPair v z) (hx : Reads v Y (code x)) :
    Reads v (zeroHigh z (Nat.clog 2 d) Y) (code x.castSucc) := by
  apply (reads_word (fin_numbered x.castSucc)).mpr
  intro i _
  rw [zeroHigh]
  split
  · exact (reads_word (fin_numbered x)).mp hx _ ‹_›
  · rename_i h
    rw [hz.1]
    exact (Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) d).trans
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt h))))).symm

theorem keep_run {S : Type} [Fintype S] [DecidableEq S] {e : Fin (2*M) ≃ S}
    {rs : Layer S d} {x : S → Fin d} {q : Keys (2*M) d}
    (hl : Level m rs) (hs : Static rs) (hf : fiber e rs m q x)
    (hz : FixedPair v z) (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (q i)))
    (hx : ∀ i : Fin (2*M), Reads v (X i.val) (code (x (e i))))
    (hr : Runs n (keepCost d*(2*M)) (keepRows n z d A X) v) (i : Fin (2*M)) :
    Reads v (keepBank n d i.val) (code (idleLetter e q x i)) := by
  have hb : Reads v (fixedWord z d) (code (Fin.last d)) :=
    (reads_word (fin_numbered _)).mpr (fixedWord_run hz _ _)
  have hh := mux_run hb (cast_read hz (hx i)) (tile_run hr i.val i.isLt)
  have he : v (A i.val 0) = false ↔ (q i).1 = idle d i := by
    rw [(key_reads (x:=q) i (ha i) (decode_site hf i)).1]
    exact decoded_idle hl hs hf i
  unfold idleLetter
  cases hc : v (A i.val 0) with
  | false =>
    rw [if_pos (he.mp hc)]
    rw [hc] at hh
    exact hh
  | true =>
    rw [if_neg (fun h => Bool.noConfusion (hc.symm.trans (he.mpr h)))]
    rw [hc] at hh
    exact hh

section
open A2TM EffectiveLibraryBits
variable {n z d : ℕ → ℕ} {A X : ℕ → DataBank}

theorem keepCost_fast (hd : Fast d) : Fast (fun q => keepCost (d q)) :=
  nplus (fast_const 1) (nprod (fast_const 3) (clog_fast.comp (nplus hd (fast_const 1))))

theorem keepBank_fast (hn : Fast n) (hd : Fast d) :
    BinaryBank (fun q => keepBank (n q) (d q)) :=
  fun {_} hi => muxWord_fast (nplus hn (nprod (keepCost_fast hd) hi))

theorem keepRows_fast (hn : Fast n) (hz : Fast z) (hd : Fast d)
    (ha : BinaryBank A) (hx : BinaryBank X) :
    TableRows (fun q => keepRows (n q) (z q) (d q) (A q) (X q)) := by
  intro i hi
  apply tile_fast (keepCost_fast hd) hi
  intro a b hf hg
  exact muxRows_fast (nplus hn (nprod (keepCost_fast hd) hf)) (ha hf (fast_const 0))
    (fixedWord_fast hz hd) (zeroHigh_fast hz (clog_fast.comp hd) (hx hf)) hg

end
end FourierSchur.RegisterLoading.Site

end
end

-- Register Bus Words
section

/-! The same phase circuit on a superposition of all lengths, with the
zero component bypassed by its empty arms. Every work bit is restored. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RegisterBus
open Model
open InteractionLayerCommonPhase (Exact Arms Rows factors)
open InteractionLayerShare (ordering Positive FullFamily widened collect)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open QuerySegmentsLayer (Full)
open InteractionLayerWire (phase_apply field)
open PrefixCoordinates (β)
open NandCompiler (ket join zeros clean_ket)
open AlphabetMask (Pair)
open QuerySegments (sample)
open ModeDecomposition (rotation)
open SmallCycleControl (registers off off_injective)
open InteractionLayerNext (Printed Trace)

variable {M d n k m : ℕ} {X : Type}

def angle (p : Fin 3) (back : Bool) := if back then -sample p else sample p

theorem sign_at (i : Fin (2*M)) (back : Bool) :
    sign M back i.val = ((ordering M i).1 ^^ back) := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (ordering M).symm.surjective i
  rw [InteractionLayerPanel.position,Equiv.apply_symm_apply]
  cases b <;> cases back <;> simp [sign,j.isLt]

def word (hd : 1 ≤ d) (l : Positive M) (u : Pair l.val.val d) :=
  widened hd l.val u ∘ ordering M

theorem product (hd : 1 ≤ d) {xs : Rows M d} {a : Arms M} (he : Exact xs a)
    (k : ℕ) (p : Fin 3) (back : Bool) (l : Positive M) (u : Pair l.val.val d) :
    (∏ i, factor k M p back (a l) (word hd l u) i) =
    ∏ s, InteractionLayerWire.site (xs l) k (angle p back) s ((β l.val.val d).symm u) := by
  rw [factors hd he]
  refine Fintype.prod_equiv (ordering M) _ _ ?_
  intro i
  simp only [factor,sign_at,InteractionLayerCommonPhase.factor,InteractionLayerCommonPhase.test,
    Equiv.symm_apply_apply,InteractionLayerFlag.answer,word,Function.comp_apply,angle]
  cases back <;> cases (ordering M i).1 <;> simp

def frame (hd : 1 ≤ d) (a : Arms M) (tag : Bits n) (l : Positive M) (v : Full l.val.val d) :
    Space (input n (2*M) d) :=
  ∑ u : Pair l.val.val d, v ((β l.val.val d).symm u) • ket (bits tag (a l) (word hd l u))

def packed (hd : 1 ≤ d) (a : Arms M) (tag : X × Positive M → Bits n) (x : FullFamily M d X)
    (i : X × Positive M) := frame hd a (tag i) i.2 (x i.2 i.1)

theorem frame_run (hm : 0 < M) (hd : 1 ≤ d) {xs : Rows M d} {a : Arms M}
    (he : Exact xs a) (l : Positive M) (hc : Cuts (xs l)) (hl : Level k (xs l))
    (tag : Bits n) (p : Fin 3) (back : Bool) (v : Full l.val.val d) :
    run (sweep (by omega : 0 < 2*M) n d k M p back)
      (ReachPad (Nat.le_add_right _ (scratch d k)) (frame hd a tag l v)) =
      ReachPad (Nat.le_add_right _ (scratch d k))
        (frame hd a tag l (rotation (field (xs l)) (angle p back) v)) := by
  simp only [frame,ReachPad_add,map_sum,map_smul,clean_ket,sweep_run,product hd he,
    phase_apply hc hl,smul_smul,mul_comm]

theorem vacuum_run (hm : 0 < m) (hd : 1 ≤ d) (n k M : ℕ) (p : Fin 3) (back : Bool) :
    run (sweep hm n d k M p back)
      (ReachPad (Nat.le_add_right _ (scratch d k)) (ket (zeros (input n m d)))) =
      ReachPad (Nat.le_add_right _ (scratch d k)) (ket (zeros (input n m d))) := by
  rw [ReachPad_add,clean_ket]
  let z := ket (join (zeros (input n m d)) (zeros (scratch d k)))
  have ht : run (sweep hm n d k M p back) z = (∏ _i : Fin m, (1 : ℂ)) • z := by
    refine InteractionLayerFlag.product_run (entry hm n d k M p back) z _ ?_
    intro i
    have hj : InteractionLayerFlag.Holds (InteractionLayerFlag.address_safe (n+m) d
        (InteractionLayerFlag.slot hm i.val)) (zeros (input n m d)) (⟨0,hd⟩ : Fin d) := by
      intro j _
      exact (Nat.zero_testBit j).symm
    unfold entry z
    rw [phase_run hj]
    rfl
  simpa only [Finset.prod_const_one,one_smul] using ht

def carry (hm : 0 < M) (n d k : ℕ) (p : Fin 3) (back : Bool) :
    Circuit (registers M + bank n (2*M) d k) :=
  SchurControl.carry (registers M) (sweep (by omega : 0 < 2*M) n d k M p back)

theorem fits (M n d k : ℕ) :
    registers M + input n (2*M) d ≤ registers M + bank n (2*M) d k :=
  Nat.add_le_add_left (Nat.le_add_right _ (scratch d k)) _

def changed (xs : Rows M d) (p : Fin 3) (back : Bool) (x : FullFamily M d X) :
    FullFamily M d X :=
  fun l i => rotation (field (xs l)) (angle p back) (x l i)

theorem carry_run (hm : 0 < M) (hd : 1 ≤ d) {xs : Rows M d} {a : Arms M}
    (he : Exact xs a) (hc : ∀ l, Cuts (xs l)) (hl : ∀ l, Level k (xs l))
    (tag : X × Positive M → Bits n) (p : Fin 3) (back : Bool)
    (x : FullFamily M d X) (u : X → ℂ) (i : X) :
    run (carry hm n d k p back)
      (ReachPad (fits M n d k) (collect u (packed hd a tag x) i)) =
      ReachPad (fits M n d k) (collect u (packed hd a tag (changed xs p back x)) i) := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  unfold carry collect
  rw [SchurControl.difference (Nat.le_add_right _ (scratch d k)) off (off_injective M)]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold InteractionLayerShare.insert
  by_cases hj : 0 < j.val
  · rw [dif_pos hj,dif_pos hj]
    simp only [packed,changed,frame_run hm hd he _ (hc _) (hl _),sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
  · rw [dif_neg hj,dif_neg hj]
    simp only [map_smul,vacuum_run _ hd,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]

def bill (n M d : ℕ) := registers M + input n (2*M) d + InteractionLayerWire.phaseFee M d

theorem carry_price (hm : 0 < M) (n : ℕ) (hk : k ≤ Nat.clog 2 d) (p : Fin 3) (back : Bool) :
    registers M + bank n (2*M) d k ≤ bill n M d ∧
      (carry hm n d k p back).length ≤ bill n M d := by
  have he : (sweep (by omega : 0 < 2*M) n d k M p back).length + scratch d k ≤
      InteractionLayerWire.phaseFee M d := sweep_cost (by omega : 0 < 2*M) n hk M p back
  rw [carry,SchurControl.length]
  unfold bill bank room
  omega

theorem carry_trace {V : ℕ → Σ v, Circuit v} {lib : QueryPhysical.Library}
    {N D : ℕ} {H : ℝ} (hm : 0 < M) (n : ℕ) (hk : k ≤ Nat.clog 2 d)
    (p : Fin 3) (back : Bool) :
    Trace V lib N M d D (bill n M d) H
      ⟨registers M + bank n (2*M) d k,carry hm n d k p back⟩ [] :=
  Trace.gates _ (carry_price hm n hk p back).1 (carry_price hm n hk p back).2

open EffectiveLibraryBits SmallUniform

theorem carry_printed {M n d k : ℕ → ℕ} {p : ℕ → Fin 3} {back : ℕ → Bool}
    (hm : ∀ q, 0 < M q) (hn : Fast n) (hM : Fast M) (hd : Fast d) (hk : Fast k)
    (hp : Fast (fun q => (p q).val)) (hb : Fast back) :
    Printed (fun q => ⟨registers (M q) + bank (n q) (2*M q) (d q) (k q),
      carry (hm q) (n q) (d q) (k q) (p q) (back q)⟩) := by
  have hw := nprod (fast_const 2) hM
  have ht := registers_fast.comp hM
  have hg := sweep_uniform (p:=p) (fun q => Nat.mul_pos (by decide) (hm q)) hn hw hd hk hM hp hb
  have hu := carry_uniform hg ht
  exact ⟨nplus ht (bank_fast hn hw hd hk),hu,TMAdjoint.uniform_dagger hu⟩

end FourierSchur.RegisterBus

end
end

-- Circuit Printer Shift TM
section

/-! Random access to every row and every output bit of the alphabet
conversion circuits. The request size is the binary size of the key. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryKey (bits)
open InteractionLayerFlag (letter letter_fast)

variable {n m d j z w c : ℕ → ℕ} {X Y : ℕ → DataBank} {P L U : ℕ → ℕ → ℕ}

theorem fee_fast (hw : Fast w) : Fast (fun q => fee (w q)) := by
  have h := nplus (fast_const 1) (nprod (fast_const 7) hw)
  exact nplus (diffFee_fast hw) (nplus h (nplus h (fast_const 8)))

theorem testOut_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => testOut (n q) (w q)) := by
  have h := nplus (fast_const 1) (nprod (fast_const 7) hw)
  exact nplus (nplus (nplus (nplus hn h) h) (fast_const 4)) (fast_const 3)

theorem test_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hj : Fast j) (hc : Fast c)
    (hp : TableBits P) : TableRows (fun q => testRows (n q) (z q) (w q) (j q) (c q) (P q)) := by
  have hs := nprod (fast_const 7) hw
  have hu := nplus (fast_const 1) hs
  have h := nplus hn hu
  have ht := nplus h hu
  have hf : TableBits (fun q => fixedWord (z q) (j q)) := fixedWord_fast hz hj
  intro i hi
  apply concat_fast hu (compare_fast hn hp hf) _ hi
  intro k hk
  apply concat_fast hu (compare_fast h hf hp) _ hk
  intro l hl
  exact concat_fast (fast_const 4)
    (fun {_} hr => select_fast ht hz hc (nplus hn hs) hr)
    (fun {_} hr => select_fast (nplus ht (fast_const 4)) hz (nplus ht (fast_const 3)) (nplus h hs) hr) hl

theorem checks_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hj : Fast j) (hc : Fast c)
    (hl : TableBits L) (hu : TableBits U) :
    TableRows (fun q => checks (n q) (z q) (w q) (j q) (c q) (L q) (U q)) :=
  fun {_} hi => concat_fast (diffFee_fast hw) (diffRows_fast hn hz hw hu hl)
    (test_fast (nplus hn (diffFee_fast hw)) hz hw hj hc (diffWord_fast hn hw)) hi

theorem lower_fast (hm : Fast m) (hp : TableBits P) :
    TableBits (fun q => lower (m q) (P q)) :=
  beyond_fast (nplus (fast_const 1) (clog_fast.comp (nplus hm (fast_const 1)))) hp

theorem noticeCount_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => noticeCount (m q) (d q)) :=
  nplus (fast_const 2) (nprod (fee_fast (bits_fast hd)) hm)

theorem noticeBank_fast (hn : Fast n) (hd : Fast d) (hp : TableBits P) :
    BinaryBank (fun q => noticeBank (n q) (d q) (P q)) := by
  intro i hi k hk
  have hw := bits_fast hd
  have he := nplus (nplus hn (fast_const 2)) (nprod (fee_fast hw) hi)
  exact joinAt_fast
    (A:=fun q _ => testOut (n q+2+fee (bits (d q))*i q+diffFee (bits (d q))) (bits (d q)))
    (B:=fun q _ => P q (i q)) (fast_const 1)
    (fun {_} _ => testOut_fast (nplus he (diffFee_fast hw)) hw) (fun {_} _ => hp hi) hk

theorem noticeRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hj : Fast j)
    (hx : BinaryBank X) :
    TableRows (fun q => noticeRows (n q) (m q) (d q) (j q) (X q)) := by
  intro k hk
  have hw := bits_fast hd
  have ht := fee_fast hw
  apply concat_fast (fast_const 2) firstPair_fast _ hk
  intro i hi
  apply tile_fast ht hi
  intro r s hr hs
  have hl : TableBits (fun q => lower (m q) (X q (r q))) := lower_fast hm (hx hr)
  exact checks_fast (nplus (nplus hn (fast_const 2)) (nprod ht hr)) hn hw hj (hx hr (fast_const 0))
    hl (beyond_fast hw hl) hs

theorem shiftCount_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => shiftCount (m q) (d q)) :=
  nplus (fast_const 2) (nprod (diffFee_fast (bits_fast hd)) hm)

theorem shiftBank_fast (hn : Fast n) (hd : Fast d) :
    BinaryBank (fun q => shiftBank (n q) (d q)) := by
  intro i hi k hk
  have hw := bits_fast hd
  exact diffWord_fast (nplus (nplus hn (fast_const 2)) (nprod (diffFee_fast hw) hi)) hw hk

theorem shiftRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d)
    (hx : BinaryBank X) (hy : BinaryBank Y) :
    TableRows (fun q => shiftRows (n q) (m q) (d q) (X q) (Y q)) := by
  intro k hk
  have hw := bits_fast hd
  have ht := diffFee_fast hw
  apply concat_fast (fast_const 2) firstPair_fast _ hk
  intro i hi
  apply tile_fast ht hi
  intro r s hr hs
  exact diffRows_fast (nplus (nplus hn (fast_const 2)) (nprod ht hr)) hn hw
    (letter_fast hn hd (hy hr)) (lower_fast hm (hx hr)) hs

theorem restoreCount_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => restoreCount (m q) (d q)) :=
  nplus (fast_const 2) (nprod (sumFee_fast (bits_fast hd)) hm)

theorem restoreBank_fast (hn : Fast n) (hd : Fast d) :
    BinaryBank (fun q => restoreBank (n q) (d q)) := by
  intro i hi k hk
  have hw := bits_fast hd
  exact sumWord_fast (nplus (nplus hn (fast_const 2)) (nprod (sumFee_fast hw) hi)) hk

theorem restoreRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hj : Fast j)
    (hx : BinaryBank X) (hy : BinaryBank Y) :
    TableRows (fun q => restoreRows (n q) (m q) (d q) (j q) (X q) (Y q)) := by
  intro k hk
  have hw := bits_fast hd
  have ht := sumFee_fast hw
  apply concat_fast (fast_const 2) firstPair_fast _ hk
  intro i hi
  apply tile_fast ht hi
  intro r s hr hs
  exact sumRows_fast (nplus (nplus hn (fast_const 2)) (nprod ht hr))
    (letter_fast hn hj (hy hr)) (lower_fast hm (hx hr)) hs

theorem notice_count (m d : ℕ) : noticeCount m d = 2+(33*bits d+12)*m := by
  unfold noticeCount fee diffFee sumFee testFee
  ring

theorem shift_count (m d : ℕ) : shiftCount m d = 2+(19*bits d+2)*m := by
  unfold shiftCount diffFee sumFee
  ring

theorem restore_count (m d : ℕ) : restoreCount m d = 2+(9*bits d+1)*m := by
  unfold restoreCount sumFee
  ring

theorem total_count (m d : ℕ) :
    noticeCount m d + shiftCount m d + restoreCount m d = 6+(61*bits d+15)*m := by
  rw [notice_count,shift_count,restore_count]
  ring

end FourierSchur.CircuitPrinter.Channel

end
end

-- Register Bus Item
section

/-! Addressing, costing and coherent action of the physical phase sweep at
a single entry of the common direction-independent band schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterBus
open Model EffectiveLibraryBits SmallUniform
open InteractionLayerNext
open InteractionLayerLedger.Comb (Band enumerate)
open CircuitPrinter (requestAt bandAt itemKey depth)
open InteractionLayerShare (FullFamily Positive collect)
open InteractionLayerCommonPhase (Rows Arms Exact)
open QueryPulseThreshold (base digits threshold)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open SmallCycleControl (registers)
open QueryPhysical (Library)

def index (M d r : ℕ) : Fin 3 :=
  ⟨CircuitPrinter.phase M d r,Nat.mod_lt _ (by decide)⟩

def moduleAt (M d n k : ℕ) (hm : 0 < M) (p : Fin 3) (back : Bool) :
    Σ v, Circuit v := ⟨registers M + bank n (2*M) d k,carry hm n d k p back⟩

def itemPhase (n : ℕ → ℕ) (back : Bool) (z : ℕ) :=
  let M := reqM (requestAt z)
  let d := reqd (requestAt z)
  moduleAt (max 1 M) d (n z) (depth M d (bandAt z)) (Nat.succ_le_iff.mp (le_max_left 1 M))
    (index M d (bandAt z)) back

theorem itemPhase_printed {n : ℕ → ℕ} (hn : Fast n) (back : Bool) :
    Printed (itemPhase n back) := by
  have hm := reqM_fast.comp CircuitPrinter.requestAt_fast
  have hd := reqd_fast.comp CircuitPrinter.requestAt_fast
  have hr := CircuitPrinter.bandAt_fast
  exact carry_printed
    (p:=fun z => index (reqM (requestAt z)) (reqd (requestAt z)) (bandAt z))
    (fun q => Nat.succ_le_iff.mp (le_max_left 1 (reqM (requestAt q)))) hn (max_fast (fast_const 1) hm) hd
    (CircuitPrinter.depth_fast hm hd hr) (CircuitPrinter.phase_fast hm hd hr) (fast_const back)

section
variable {N M d w D a b i j r c s k t u : ℕ} {A H : ℝ} {n : ℕ → ℕ}
  {V : ℕ → Σ v, Circuit v} {lib : Library}

theorem itemPhase_eq (n : ℕ → ℕ) (back : Bool)
    (N M d w D a b i j r c s : ℕ) (hm : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c s
    itemPhase n back z = moduleAt M d (n z) (depth M d s) hm (index M d s) back := by
  simp only [itemPhase,CircuitPrinter.requestAt_itemKey,CircuitPrinter.bandAt_itemKey,
    reqM_request,reqd_request]
  have ht : (⟨max 1 M,Nat.succ_le_iff.mp (le_max_left 1 M)⟩ : {m : ℕ // 0 < m}) = ⟨M,hm⟩ :=
    Subtype.ext (max_eq_right hm)
  exact congrArg (fun t : {m : ℕ // 0 < m} =>
      moduleAt t.val d (n (itemKey (request N M d w D a b) i j r c s))
        (depth M d s) t.property (index M d s) back)
    ht

theorem bill_bound (hN : threshold A 1 u ≤ N) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hk : k ≤ M*N^t) : bill k M d ≤ M*N^(t+15) := by
  have hl := (base hN).1
  have ha := (digits hN (by simpa using hm : (M:ℝ) ≤ Real.exp (1*N))).2
  have hb := (digits hN (by simpa using hd : (d:ℝ) ≤ Real.exp (1*N))).1
  have hp : N^2 ≤ N^(t+6) := Nat.pow_le_pow_right (by omega) (by omega)
  have hx : 1 ≤ N^2 := Nat.one_le_pow _ _ (by omega)
  have hf : Nat.clog 2 (M+1) ≤ N^2 :=
    (Nat.clog_mono_right 2 (show M+1 ≤ 2*(2*M) by omega)).trans ha
  have hu : registers M ≤ 2*(M*N^(t+6)) := by
    change Nat.clog 2 (M+1) + 1 ≤ _
    have := Nat.le_mul_of_pos_left (N^(t+6)) hM
    omega
  have hi : input k (2*M) d ≤ 3*(M*N^(t+6)) := by
    unfold input
    rw [Nat.mul_assoc]
    have hv := Nat.mul_le_mul_left M (show N^t ≤ N^(t+6) from Nat.pow_le_pow_right (by omega) (by omega))
    have ht' := Nat.mul_le_mul_left M (show Nat.clog 2 d + 1 ≤ N^(t+6) by omega)
    rw [Nat.mul_add,Nat.mul_one] at ht'
    omega
  have hg := InteractionLayerLink.phase_price (M:=M) hN hd ht
  have hr : 80005 ≤ N^9 := (by decide : 80005 ≤ 4^9).trans (Nat.pow_le_pow_left hl _)
  calc
    bill k M d ≤ 80005*(M*N^(t+6)) := by unfold bill; omega
    _ ≤ N^9*(M*N^(t+6)) := Nat.mul_le_mul_right _ hr
    _ = M*N^(t+15) := by ring

theorem itemPhase_trace (back : Bool) (hN : threshold A 1 u ≤ N) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hn : n (itemKey (request N M d w D a b) i j r c s) ≤ M*N^t) :
    let z := itemKey (request N M d w D a b) i j r c s
    Trace V lib N M d D (M*N^(t+15)) H (itemPhase n back z) [] := by
  intro z
  unfold z
  rw [itemPhase_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hM]
  exact (carry_trace hM _ (CircuitPrinter.depth_le M d s) (index M d s) back).mono
    (bill_bound hN ht hM hm hd hn) le_rfl

end
section
variable {M d n k : ℕ} {X : Type}

theorem module_action (hm : 0 < M) (hd : 1 ≤ d) {xs : Rows M d} {a : Arms M}
    (he : Exact xs a) (hc : ∀ l, Cuts (xs l)) (hl : ∀ l, Level k (xs l))
    (tag : X × Positive M → Bits n) (p : Fin 3) (back : Bool)
    (x : FullFamily M d X) (u : X → ℂ) :
    PortAction (moduleAt M d n k hm p back).2
      (collect u (packed hd a tag x)) (collect u (packed hd a tag (changed xs p back x))) 0 :=
  PortAction.of_exact (fits M n d k) (fits M n d k) (carry_run hm hd he hc hl tag p back x u)

theorem index_cut (g : Fin (bandCount M)) (i : Fin (CircuitPrinter.cuts M d)) (p : Fin 3) :
    index M d (enumerate M d (g,.inr (i,p))).val = p :=
  Fin.ext (CircuitPrinter.cut_eq (M:=M) (d:=d) g i p).2.2.1

theorem index_turn (g : Fin (bandCount M)) (b : Bool) (e j : Fin (bandCount M)) :
    index M d (enumerate M d (g,.inl (b,e,j))).val = 0 := by
  apply Fin.ext
  have hc := (CircuitPrinter.turn_eq (M:=M) (d:=d) g b e j).1
  unfold CircuitPrinter.isTurn at hc
  unfold index
  simp only [CircuitPrinter.phase,Nat.sub_eq_zero_of_le (of_decide_eq_true hc).le]
  rfl

open SmallCycleControl (off off_injective)

theorem idle_action (hm : 0 < M) (hd : 1 ≤ d) (a : Arms M)
    (tag : X × Positive M → Bits n) (back : Bool) (x : FullFamily M d X) (u : X → ℂ) :
    PortAction (moduleAt M d n k hm 0 back).2
      (collect u (packed hd a tag x)) (collect u (packed hd a tag x)) 0 := by
  apply PortAction.of_exact (fits M n d k) (fits M n d k)
  intro i
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  change ‖run (carry hm n d k 0 back)
    (ReachPad (fits M n d k) (collect u (packed hd a tag x) i)) -
    ReachPad (fits M n d k) (collect u (packed hd a tag x) i)‖^2 = 0
  unfold carry collect
  rw [SchurControl.difference (Nat.le_add_right _ (scratch d k)) off (off_injective M)]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold InteractionLayerShare.insert
  by_cases hj : 0 < j.val
  · rw [dif_pos hj]
    have hf (z : Bits (2*M)) (w : Fin (2*M) → Fin d) (i : Fin (2*M)) :
        factor k M 0 back z w i = 1 := by
      simp [factor,QuerySegments.sample,Transport.cis]
    simp only [packed,frame,ReachPad_add,map_sum,map_smul,NandCompiler.clean_ket,
      sweep_run,hf,Finset.prod_const_one,one_smul,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
  · rw [dif_neg hj]
    simp only [map_smul,vacuum_run _ hd,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]

end
end FourierSchur.RegisterBus

end
end

-- Register Bus Lift
section

/-! Arbitrary coherent columns, including the vacuum, follow from the
action of the same gate list on each padded basis word. -/
set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterBus
open Model InteractionLayerNext
open InteractionLayerShare (collect FullFamily Positive inflate inflated_sum ordering widened)
open InteractionLayerCommonPhase (Arms)
open PrefixCoordinates (Sites β)
open NandCompiler (join ket zeros)
open SmallCycleControl (off registers)
open scoped Classical
variable {M d N n m : ℕ} {X : Type}

abbrev Outputs (M d m : ℕ) := Positive M → (Sites M → Fin d) → Bits m

def basisPort (a : Arms M) (t : Positive M → Bits n) (f : Outputs M d m) (c : Circuit N) :=
  ∃ hl : registers M + input n (2*M) d ≤ N, ∃ hr : registers M + m ≤ N,
    run c (ReachPad hl (ket (join (off (0 : Fin (M+1))) (zeros (input n (2*M) d))))) =
      ReachPad hr (ket (join (off (0 : Fin (M+1))) (zeros m))) ∧
    ∀ k : Positive M, ∀ x : Sites M → Fin d,
      run c (ReachPad hl (ket (join (off k.val) (bits (t k) (a k) (x ∘ ordering M))))) =
        ReachPad hr (ket (join (off k.val) (f k x)))

def finished (hd : 1 ≤ d) (f : Outputs M d m) (x : FullFamily M d X) (z : X × Positive M) :=
  ∑ i, inflate hd z.2.val (x z.2 z.1) i • ket (f z.2 i)

theorem basisPort.lift {a : Arms M} {t : Positive M → Bits n} {f : Outputs M d m}
    {c : Circuit N} (h : basisPort a t f c) (hd : 1 ≤ d) (α : X → ℂ)
    (x : FullFamily M d X) :
    PortAction c (collect α (packed hd a (fun z => t z.2) x))
      (collect α (finished hd f x)) 0 := by
  obtain ⟨hl,hr,h₀,h₁⟩ := h
  refine PortAction.of_exact hl hr (fun i => ?_)
  unfold collect SchurControl.store
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold InteractionLayerShare.insert
  by_cases hk : 0 < k.val
  · rw [dif_pos hk,dif_pos hk]
    let b : Positive M := ⟨k,hk⟩
    unfold packed frame finished
    rw [← inflated_sum hd k (x b i) (fun u => ket (f b u))]
    simp only [map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact congrArg (fun v => x b i ((β k.val d).symm u) • v) (h₁ b (widened hd k u))
  · have he : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos hk)
    subst k
    rw [dif_neg hk,dif_neg hk]
    simp only [map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
    exact congrArg (fun v => α i • v) h₀

end FourierSchur.RegisterBus

end
end
