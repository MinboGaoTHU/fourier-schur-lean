import Reference.Interactions.SharedLayers
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.Interactions.LedgerNarrow
import Reference.Interactions.LedgerChosen
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.RowOperations.RowRecursionPathRead
import Reference.QueryCircuits.QueryKeyCost
import Reference.Gaussian.StatePreparation
import Reference.Synthesis.UniformSynthesis
import Reference.CircuitPrimitives.WidthSubset
import Reference.RowOperations.RowRecursionSplitLength
import Reference.RowOperations.RowsRealize
import Reference.TensorPowers.ControlledTransform

-- Interaction Layer Share Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common pair of masked subwords for all positive lengths.
The controls are computed from the retained clock rather than supplied
as extra input. The slot size is exactly M even for short words. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical QueryCapacity BitCircuit RoutingCircuit
open GridFlagAux (turn)
open InteractionLayerLayout (act single_slot section_ideal spare zero_pair)
open ElementaryFixed (quant)
variable {p M d D g : ℕ} {X : Type} {c : Clock M → Controls p M}
    {x y : FullFamily M d X}

theorem addressed (hd : 1 ≤ d) (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1)
    (hq : ∀ k, quant p (s k) = (c k).1)
    (hf : ∀ z : X × Positive M, fits D (left (c z.2.val)) (joined hd x z) ∧
      fits D (right (c z.2.val)) (joined hd x z))
    (hy : ∀ z : X × Positive M, joined hd y z = act D (c z.2.val) (s z.2.val) (joined hd x z)) :
    Step p M d D (prepared hd c x) (prepared hd c y) := by sorry

theorem last_bucket (M : ℕ) : M ∈ buckets M := by sorry

def pulseCost (M d p g : ℕ) := feedCost M d p g + wiresCount p M d

theorem paired (hd : 1 ≤ d) (hm : 0 < M) (hc : From (fun k : Clock M => k) c g)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) (hq : ∀ k, quant p (s k) = (c k).1)
    (hf : ∀ z : X × Positive M, fits D (left (c z.2.val)) (joined hd x z) ∧
      fits D (right (c z.2.val)) (joined hd x z))
    (hy : ∀ z : X × Positive M, joined hd y z = act D (c z.2.val) (s z.2.val) (joined hd x z)) :
    InteractionLayerPrice.Plan p M d D (pulseCost M d p g) (stacked hd x) (stacked hd y) := by sorry

theorem fits_le {s : Finset (Fin (M+M))} (h : s.card ≤ D) (v : Words M d) :
    fits D s v := by sorry

theorem all_widths (h : M ≤ D) (c : Controls p M) (v : Words M d) :
    fits D (left c) v ∧ fits D (right c) v := by sorry

theorem prefix_plan (hd : 1 ≤ d) (hm : 0 < M) (hD : M ≤ D)
    (p : ℕ) (t : ℝ) (ht : |t| ≤ 1) (b : Bool)
    (hy : ∀ z : X × Positive M, joined hd y z =
      act D (masked (quant p t) b z.2.val) t (joined hd x z)) :
    InteractionLayerPrice.Plan p M d D (pulseCost M d p (2+(2+(heads M+heads M))))
      (stacked hd x) (stacked hd y) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Return Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The inverse bisection circuit has one sorted join per group, followed
by arithmetic on the returned letters. The number of branches is absent. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.InteractionLayerUnpack
open InteractionLayerDynamic (Room interval_room)
open InteractionLayerRoute (digitFee testCost differenceCost upFee)
open QueryCapacity (bucket_card)
open QueryPulseThreshold (threshold base)
open QueryKey (bits keyBits)
open BitCircuit (width)
variable {M H d j L t r : ℕ} {A : ℝ} {s : Finset ℕ}

theorem pickFee_bound (h : Room M (keyBits (2*M) d) H) (hj : j ≤ d) :
    pickFee d j ≤ 120*H^3 := by sorry

theorem stepFee_bound (h : Room M (keyBits (2*M) d) H) (hj : j ≤ d) (K : ℕ) :
    stepFee M d K j ≤ 12000000001000*(M*H^3) := by sorry

theorem fee_room (h : Room M (keyBits (2*M) d) H) (hs : s.card ≤ 2)
    (hj : ∀ j ∈ s, 0 < j ∧ j ≤ d) :
    fee M d s ≤ 50000000000000*(M*H^4) := by sorry

theorem fee_bound (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hs : s.card ≤ 2) (hj : ∀ j ∈ s, 0 < j ∧ j ≤ d) :
    fee M d s ≤ M*L^(4*t+27) := by sorry

end FourierSchur.InteractionLayerUnpack

end
end

-- Interaction Layer Unpack Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The decoder sweeps the allocated buckets, the two arms and the
alphabet sizes. During the sweep a site keeps its idle letter until its
unique return join has delivered the current letter and restored its offset. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerUnpack
open Finset Model BitCircuit RoutingCircuit QueryKey
open InteractionLayerEvolve InteractionLayerRoute
open QueryCapacity (buckets)
open QueryScan (len)
open QuerySegmentsStatic (Regular item)
open QueryCutLevel (Level)
open PrefixCoordinates (Sites)
open LabelRankBits (widen)
open Copies (Reg)
variable {X : Type} {n m M d p K j : ℕ}
  {e : Fin (2*M) ≃ Sites M} {rs : X → Layer (Sites M) d} {sizes : Finset ℕ}

def partialWord (hd : 0 < d) (e : Fin (2*M) ≃ Sites M) (rs : X → Layer (Sites M) d)
    (m : ℕ) (x : X → Sites M → Fin d) (A : Finset Group) (a : X) (l : Fin (2*M)) :=
  let z := keys e rs m x a
  if (z l).1 ≠ idle d l ∧ groupAt d z l ∈ A then x a (e l) else seed e rs m x hd a l

def cost (M d : ℕ) (A : Finset Group) :=
  2*M*(2+digitFee d) + ∑ u ∈ A, stepFee M d u.1 u.2.1

variable (p : ℕ) (s : X → Bool → ℝ) (e : Fin (2*M) ≃ Sites M)
  (tag : X → Bits n) (x : X → Sites M → Fin d) (hl : ∀ a, Level m (rs a))
  (hs : ∀ a, Static (rs a)) (hr : ∀ a, Regular Prod.fst (rs a)) (hd : 0 < d)

include hl hs hr in
theorem one_step (hk : K ∈ buckets M) (hj' : j ∈ sizes) (hj : 0 < j) (hjd : j ≤ d)
    (c : Bool) (A : Finset Group)
    (hp : From (source p s e rs m sizes tag x) (partialWord hd e rs m x A) (cost M d A)) :
    From (source p s e rs m sizes tag x) (partialWord hd e rs m x (insert (K,j,c) A))
      (cost M d A + stepFee M d K j) := by sorry

variable (hsize : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (hcard : ∀ a, ∀ r ∈ rs a, r.1.I.card ∈ sizes)

include hl hs hr hsize in
theorem through (A : Finset Group) (hA : A ⊆ groups M sizes) :
    From (source p s e rs m sizes tag x) (partialWord hd e rs m x A) (cost M d A) := by sorry

include hl hs hr hcard in
theorem complete :
    partialWord hd e rs m x (groups M sizes) = fun a => x a ∘ e := by sorry

include hl hs hr hd hsize hcard in
theorem dynamic_from :
    From (fun a => Reg.mk (cutRow p (s a) e (rs a) m sizes (tag a) (x a)))
      (fun a => (Reg.mk (tag a),x a ∘ e)) (fee M d sizes) := by sorry

theorem unpack_from {rs : Layer (Sites M) d} (hl : Level m rs)
    (hs : Static rs) (hr : Regular Prod.fst rs) (hd : 0 < d)
    (hsize : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (hcard : ∀ r ∈ rs, r.1.I.card ∈ sizes) :
    From (fun a => Reg.mk (cutRow p (s a) e rs m sizes (tag a) (x a)))
      (fun a => (Reg.mk (tag a),x a ∘ e)) (fee M d sizes) := by sorry

end FourierSchur.InteractionLayerUnpack

end
end

-- Interaction Layer Route Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full forward circuit on each site word. The number of gates does
not depend on the number of coherent branches or their time values. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

open PrefixCoordinates (Sites)
open InteractionLayerEvolve (Copies cutRow cut_bound)
open InteractionLayerShare (gather wrap)

def groupFee (p M d m K j : ℕ) := selectedFee p M d K (4*M/K) j (keyFee M d m) 4

def forwardFee (p M d m : ℕ) (sizes : Finset ℕ) :=
  watchFee M d m + (∑ j ∈ sizes, ∑ K ∈ buckets M, groupFee p M d m K j) + 2

variable {X : Type} {rs : Layer (Sites M) d} {sizes : Finset ℕ}

theorem forward (p : ℕ) (e : Fin (2*M) ≃ Sites M)
    (hl : Level m rs) (hs : Static rs) (hr : Regular Prod.fst rs)
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (tag : X → Bits n) (s : X → Bool → ℝ)
    (x : X → Sites M → Fin d) (hc : ∀ c, Copies tag (fun u => code (quant p (s u c)))) :
    From (fun u => (Copies.Reg.mk (tag u),x u ∘ e))
      (fun u => Copies.Reg.mk (cutRow p (s u) e rs m sizes (tag u) (x u)))
      (forwardFee p M d m sizes) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Link Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform price of the complete physical frame. Forward and return
costs are charged for a call, including the coherent tag, the residual
key and idle letters, the bank, and the two conjugating phases. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open BitCircuit
open QueryPulseThreshold (base digits threshold)
open QueryCapacity (bucket_pos requests_bill)
open InteractionLayerRoute (Slot table span table_map table_mem span_bound tagFee)
open QueryCapacityPack (Seq)
open InteractionLayerEvolve (cutWidth)
open InteractionLayerWire (phaseFee phaseRate)
variable {M d p L t n r a c : ℕ} {A : ℝ} {S : Finset ℕ}

theorem label_width (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    cutWidth n M d ≤ n + 12*(M*L^2) := by sorry

theorem span_price (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (ht : 2 ≤ t) (hsizes : S.card ≤ 2) (hj : ∀ j ∈ S, 0 < j ∧ j ≤ d) : span p n (table M S) ≤ n + M * L^(t+6) := by sorry

theorem phase_price (hL : threshold A 1 r ≤ L) (hd : (d:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) : phaseFee M d ≤ 80000*(M*L^(t+6)) := by sorry

theorem cut_price (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (ht : 2 ≤ t) (hn : n ≤ M*L^t)
    (hs : S.card ≤ 2) (hj : ∀ j ∈ S, 0 < j ∧ j ≤ d)
    (ha : a ≤ M*L^t) (hc : c ≤ M*L^t) :
    cutFee p M d n 0 S a c ≤ M*L^(t+16) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A branch stores both quantized signs of every pulse time. This
covers the sign-dependent cut controls and the negative clock of a
rotation, including zero time and different branch word lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model BitCircuit QueryPulse ElementaryFixed
open InteractionLayerEvolve (Copies)
open NandCompiler (join)
variable {J : Type} {n p q k l : ℕ} {τ : J → Bits n}

def times (p l : ℕ) (z : J → RegisterWord q k) (j : J) (i : Fin l) (c : Bool) : W p :=
  match (z j)[i.val]? with
  | some a => quant p (InteractionLayerEvolve.clocks (-val a.2) c)
  | none => 0

def stamped (τ : J → Bits n) (p l : ℕ) (z : J → RegisterWord q k) (j : J) :=
  join (τ j) (code (times p l z j))

def tagBits (n p l : ℕ) := n + width (Fin l → Bool → W p)

theorem injective (hτ : Function.Injective τ) (p l : ℕ) (z : J → RegisterWord q k) :
    Function.Injective (stamped τ p l z) := by sorry

def Reads (τ : J → Bits n) (p : ℕ) (z : J → RegisterWord q k) :=
  ∀ i t, Tables z i t → ∀ c,
    Copies τ (fun j => code (quant p (signed (fun j => val (t j)) j c)))

theorem reads (τ : J → Bits n) (p : ℕ) (z : J → RegisterWord q k)
    (hl : ∀ j, (z j).length ≤ l) : Reads (stamped τ p l z) p z := by sorry

theorem reads_single [Subsingleton J] (τ : J → Bits n) (p : ℕ) (z : J → RegisterWord q k) :
    Reads τ p z := by sorry

theorem Reads.turn {z : J → RegisterWord q k} (h : Reads τ p z) (i : Fin q) (t : J → W k)
    (ht : Tables z i t) :
    Copies τ (fun j => code (quant p (-val (t j)))) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Pool
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All bisections at depth m have the same two possible cell sizes,
independently of the active lengths or the list of participating sites.
Empty lists represent idle states without any support restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Finset QueryKey QueryCutLevel
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts)
open QuerySegmentsTemplate (sector)
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full)
variable {d k m : ℕ}

def small (d : ℕ) : ℕ → ℕ
  | 0 => d
  | a+1 => small d a / 2

def pool (d m : ℕ) : Finset ℕ :=
  ({small d m,small d m+1} : Finset ℕ).filter fun j => 2 ≤ j ∧ j ≤ d

theorem pool_card (d m : ℕ) : (pool d m).card ≤ 2 := by sorry

theorem pool_ok {j : ℕ} (h : j ∈ pool d m) : 0 < j ∧ j ≤ d := by sorry

theorem window_pair (i : Fin d) (m : ℕ) :
    small d m ≤ (window m i).2 - (window m i).1 ∧
    (window m i).2 - (window m i).1 ≤ small d m+1 := by sorry

theorem pool_mem {rs : Layer (Sites k) d} (hl : Level m rs) :
    ∀ r ∈ rs, r.1.I.card ∈ pool d m := by sorry

theorem idle (k d : ℕ) : Cuts (k:=k) (d:=d) [] := by sorry

theorem idle_sector (w : ℕ) (v : Full k d) :
    ∃ u : QueryFlow.Sector (sector (d:=d) (source k) [] w),
      QueryFlow.embed (source k) _ u = v := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small Convert Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Linear extension to all coefficient arrays. Exactly the physical
encodings and the real Young coefficients in Appendix J. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit Model NandCompiler Tableaux Krovi
open scoped Classical
variable {n : ℕ}

def coef (x : Perm n → ℂ) : SmallLayer.Vec n := WithLp.toLp 2 x

theorem enter (hn : 0 < n) :
    Reach (@source n) (fun x => SmallDigits.input (coef x)) (rowCost n+n*rowCost n) := by sorry

theorem leave (hn : 0 < n) :
    Reach (fun x => SmallLayer.fourier n (coef x)) (@target n) (rowCost n) := by sorry

theorem size (hn : 0 < n) (x : Perm n → ℂ) : ‖coef x‖ = ‖source x‖ := by sorry

end FourierSchur.SmallConvert

end
end

-- Small Uniform Sizes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact offsets of coset digits on binary length parameters -/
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

theorem bits_step (n : ℕ) :
    bits (n+1) = bits n ∨ (n = 2^bits n ∧ bits (n+1) = bits n + 1) := by sorry

theorem size_identity (n : ℕ) :
    SmallDigits.size (n+1) + 2^bits (n+1) = (n+1)*(bits (n+1)+1) := by sorry

theorem size_formula (n : ℕ) :
    SmallDigits.size n = n*(bits n+1) - 2^bits n := by sorry

theorem previous_bits (n : ℕ) : SmallCycleControl.bits (n-1) = bits n := by sorry

theorem index_fast : Fast bits := by sorry

theorem next_power_fast : Fast (fun n => 2^bits n) := by sorry

theorem size_fast : Fast SmallDigits.size := by sorry

end FourierSchur.SmallUniform

end
end

-- Recursion Node Additive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual two-child encoding with one charge per recursive child
and additive errors. This uses the promise-only extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrice
open AppendInsert (parameter)
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursion (linearPrice)
variable {L M u s w : ℕ} {A B : ℝ}

def linearCost (L M u s w : ℕ) (G : Change → ℝ) (E g C : ℝ) (c : ℕ) :=
  let v := width M u w
  let d := 2*delta L u
  linearPrice M d (s-u) v (G ⟨M,u,w,false⟩) (G ⟨M,d,v,true⟩)
    (G ⟨M,rows L u s,v,false⟩) (G ⟨M,s,w,true⟩) E g C L c

theorem additive (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {L M u s w : ℕ} {g E η : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    Supply L M u s w G (tolerance A L) →
    0 ≤ η → (∀ hp : 1 ≤ rows L u s,
      Encoder M (rows L u s) (width M u w) hp E η) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (linearCost L M u s w G E g C c) (η + Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursionPrice

namespace FourierSchur.RecursionNodeRows
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursionPrice (Input rows width Change tolerance linearCost Supply dimensions boundary)

def localCost (L M u s w : ℕ) (G : Change → ℝ) (g C : ℝ) (c : ℕ) :=
  charge M u w 0 (linearCost L M u s w G 0 g C c)

theorem node (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {L m M u s w : ℕ} {U E g δ η : ℝ} {G : Change → ℝ},
    M = min m (s*w) → Input L M u s w → ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    0 ≤ δ → 0 ≤ η →
    (∀ hx : 1 ≤ u, Encoder m u w hx U δ) →
    Supply L M u s w G (tolerance A L) →
    (∀ hp : 1 ≤ rows L u s, Encoder m (rows L u s) (width M u w) hp E η) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    ∀ hs : 1 ≤ s, Encoder m s w hs
      (U + localCost L M u s w G g C c + E) (δ + Real.exp (-A*L) + η) := by sorry

end FourierSchur.RecursionNodeRows

end
end

-- Row Halving Scale End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3, line 12. Instantiate Algorithm 5.2 with its child
equal to the true rectangular transform and specialize the four basis
changes to the backward schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width retained boundary)
open RowRecursion (totalPrice)
open GateBounds (narrow)
open RowHalving (loss)
open InitCapacity (factor)
open InitSchedule (size precision fits)
open InitLaunch (Domain)

def tolerance (A : ℝ) (L : ℕ) := Real.exp (-((A+1+1)*L))

def endPrice (L M r v : ℕ) (G : Call → ℝ) (g g' K C : ℝ) (e c : ℕ) :=
  let d := 2*delta L r
  let w := width M r v
  let price := endCost L r v G M
  totalPrice M d (delta L r) w (price r v false) (price d w true)
    (price (height L r) w false) (price (base L r) v true)
    (3*g+K*(rect L M r v)*(L:ℝ)^e) g' C L c

theorem ending (A B : ℝ) (hA : 0 ≤ A) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {L M r v J : ℕ} {g g' : ℝ} {G : Call → ℝ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
      Supply L M r v J G (tolerance A L) →
      (narrow Main.data (rect L M r v) v).has g (tolerance A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (tolerance A L / 80) →
      AppendPort.Extension M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (endPrice L M r v G g g' K C e c) (loss (A+1) L) := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Ledger Shared
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Narrow transport through all lengths at once. The remaining routing
obligation is a single simultaneous column of allowed generators, with
digitized time words and an arbitrary inactive subset of lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerShare
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (Paid peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

variable {M d D L r G R t g w : ℕ} {A h δ : ℝ} {lib : Library} {X : Type}
  [Nonempty (Fin d)]

def ColumnRoute (M d w D L r g : ℕ) (A : ℝ) (hd : 1 ≤ d) (X : Type) :=
  RoutedColumns (callBits L (A+6) 1 r) D w (digits L r A) M d g X hd

theorem shared_forward (hd : 2 ≤ d) (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : ColumnRoute M d w D L r g A (by omega) X) :
    Forward lib M d w L r D (priceBound M L r t A) (priceBound M L r t A)
      (peak M D G) (Real.exp (-A*L)) (by omega) X := by sorry

theorem shared {n p : ℕ} (hd : 2 ≤ d) (hA : 0 ≤ A)
    (hL : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : ColumnRoute M d w D L r g (A+4) (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*priceBound M L r t (A+4))
      ((program n p (-1)).length*priceBound M L r t (A+4)) (peak M D G)
      ((program n p (-1)).length*Real.exp (-(A+4)*L)) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Share Depth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each column may mix different alphabet depths. A sweep over depth
uses at most two alphabet sizes per round without multiplying the
number of pulses by the number of possible input lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical
open QueryCapacity (requests)
open InteractionLayerLedger (Tick Row tick_norm)
variable {n m p D M d g w b : ℕ} {X : Type} {ε : ℝ}
  {x y : FullFamily M d X}

def Panels (p D w m M d g : ℕ) (X : Type) (hd : 1 ≤ d) :=
  ∀ e ≤ Nat.clog 2 d, ∀ x y : FullFamily M d X,
    (∀ k, depthTick D w m e (x k) (y k)) →
    ∃ n, ∃ u v : X × Positive M → Space n, Reach (stacked hd x) u g ∧
      Reach (stacked hd y) v g ∧ Schedule p D (requests M (sizes d e)) u v

theorem panel_column (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Panels p D w m M d g X hd) (h : Column D w m x y) :
    Path p D M d X (stacked hd x) (stacked hd y)
      ((Nat.clog 2 d+1)*layerFee M g) ((Nat.clog 2 d+1)*capBill M) 0 := by sorry

theorem columns_depth (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Panels p D w m M d g X hd)
    (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    Path p D M d X (stacked hd x) (stacked hd y)
      (n*((Nat.clog 2 d+1)*layerFee M g)) (n*((Nat.clog 2 d+1)*capBill M)) 0 := by sorry

theorem line_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Panels p D w m M d g X (by omega)) (h : Line D w m n ε x y) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (n*((Nat.clog 2 d+1)*layerFee M g)) (n*((Nat.clog 2 d+1)*capBill M)) ε := by sorry

theorem table_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Panels p D w m M d g X (by omega))
    (h : InteractionLayerLedger.Path (Line D w m n ε) b x y) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (b*(n*((Nat.clog 2 d+1)*layerFee M g))) (b*(n*((Nat.clog 2 d+1)*capBill M))) (b*ε) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Width Masks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common pair of physical masks across lengths. The cutoff is
site dependent, but independent of the branch and of the generator. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerAddress
open Finset PrefixCoordinates QueryCapacity
open InteractionLayerLedger.Comb (Dyadic)
open InteractionLayerShare (Clock grow expandArm)
variable {M t n k : ℕ} {r : Row (Sites k)}

def cutoff (t : ℕ) (a : Sites M) :=
  max a.2.val ((2 * (ix t a / 2) + 1)*2^t)

def pickSide (t : ℕ) (i : Fin (n+1)) (j : Fin (2^n)) (a : Sites M) : Bool → Prop :=
  Fin.cases (motive := fun _ => Bool → Prop) (fun c => ix t a = 2*j.val + c.toNat)
    (fun l c => if c then ix t a % 2 = 0 ∧ ix t a / 2 / 2^l.val = 2*j.val+1
      else ix t a / 2 / 2^l.val = 2*j.val) i

def staticMask (M t : ℕ) (b : Bool) (i : Fin (n+1)) (c : Bool) (j : Fin (2^n)) :=
  univ.filter fun a : Sites M => a.1 = b ∧ pickSide t i j a c

theorem local_masks (h : Dyadic r t) (hl : r.n ≤ 2^n)
    (i : Fin (n+1)) (j : Fin (2^n)) (a : Sites k) :
    (a ∈ left hl r.A r.B i j ↔ live t r.b a ∧ pickSide t i j a false) ∧
    (a ∈ right hl r.A r.B i j ↔ live t r.b a ∧ pickSide t i j a true) := by sorry

theorem lifted (k : Clock M) (b c : Bool) (i : Fin (n+1)) (j : Fin (2^n))
    (P : Fin (2^n) → Finset (Sites k.val))
    (h : ∀ a, a ∈ P j ↔ live t b a ∧ pickSide t i j a c) (s : Sites M) :
    s ∈ expandArm k P j ↔ cutoff t s < k.val ∧ s ∈ staticMask M t b i c j := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Share Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A classical lookup on the retained length register. Its cost is
linear in capacity times the clock precision. No list of controlled
quantum queries needs to be generated. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open QueryPhysical BitCircuit RoutingCircuit
open ElementaryFixed (W quant)
variable {M d p D : ℕ} {X : Type} {B : Type} [Encoding B]

def fetchFee (M b : ℕ) := 2+M*(0+2+(4*Nat.clog 2 (M+1)+5)+2+b*3)

theorem fetch (f : Clock M → B) :
    From (fun k : Clock M => k) f (fetchFee M (width B)) := by sorry

def timeCost (M d p : ℕ) :=
  pulseCost M d p (fetchFee M (width (W p × Bool)) + (heads M+heads M) + 0)

theorem clocks (s : Clock M → ℝ) (b : Clock M → Bool) (p : ℕ) :
    From (fun k : Clock M => k) (fun k => masked (quant p (s k)) (b k) k)
      (fetchFee M (width (W p × Bool)) + (heads M+heads M) + 0) := by sorry

theorem timed (hd : 1 ≤ d) (hm : 0 < M) (hD : M ≤ D) (p : ℕ)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) (b : Clock M → Bool)
    {x y : FullFamily M d X}
    (hy : ∀ z : X × Positive M, joined hd y z = InteractionLayerLayout.act D
      (masked (quant p (s z.2.val)) (b z.2.val) z.2.val) (s z.2.val) (joined hd x z)) :
    InteractionLayerPrice.Plan p M d D (timeCost M d p) (stacked hd x) (stacked hd y) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Evolution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Simultaneous evolution on the two prefixes of every length, with
the genuine ambient Hamiltonian, not a promise about the output. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open InteractionLayerEvolve (lane Chart)
open PrefixCoordinates (Sites β)
open QueryPhysical (left right Controls capBill)
open QueryPrecision (evolution)
open ElementaryFixed (quant W)
open Finset
variable {M d p D : ℕ} {X : Type}

def half (k : Clock M) (b : Bool) : Finset (Sites k.val) := univ.filter fun s => s.1 = b

theorem side_left (k : Clock M) (t : W p) (b : Bool) (j : Fin (M+M)) :
    j ∈ left (masked t b k) ↔ j ∈ used k ∧ (lane M j).1 = false := by sorry

theorem side_right (k : Clock M) (t : W p) (b : Bool) (j : Fin (M+M)) :
    j ∈ right (masked t b k) ↔ j ∈ used k ∧ (lane M j).1 = true := by sorry

theorem side (hd : 1 ≤ d) (k : Clock M) {s : Finset (Fin (M+M))} {b : Bool}
    (h : ∀ j, j ∈ s ↔ j ∈ used k ∧ (lane M j).1 = b) :
    (frame hd k).Side (half k b) s := by sorry

def across (D : ℕ) (t : ℝ) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => evolution
    (MixedConnection.coupling Prod.fst (half k.val false) (half k.val true) univ)
    D t (x k i)

theorem window_action (hd : 1 ≤ d) (p D : ℕ) (t : ℝ)
    (x : FullFamily M d X) (z : X × Positive M) :
    joined hd (across D t x) z = InteractionLayerLayout.act D
      (masked (quant p (-t)) true z.2.val) (-t) (joined hd x z) := by sorry

def acrossFee (M d p : ℕ) := pulseCost M d p (2+(2+(heads M+heads M)))

theorem across_plan (hd : 1 ≤ d) (hm : 0 < M) (hD : M ≤ D)
    (p : ℕ) (t : ℝ) (ht : |t| ≤ 1) (x : FullFamily M d X) :
    InteractionLayerPrice.Plan p M d D (acrossFee M d p)
      (stacked hd x) (stacked hd (across D t x)) := by sorry

theorem across_path (hd : 1 ≤ d) (hm : 0 < M) (hD : M ≤ D)
    (p : ℕ) (t : ℝ) (ht : |t| ≤ 1) (x : FullFamily M d X) :
    Path p D M d X (stacked hd x) (stacked hd (across D t x))
      (gateCost M (acrossFee M d p) + gateCost M (acrossFee M d p)) (capBill M) 0 := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Dynamic Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At each interval depth there are at most two alphabet sizes.
Each size has a logarithmic number of capacity buckets. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open InteractionLayerRoute (testCost downFee digitFee keyFee markFee watchFee
  noticesFee armFee scanFee selectedFee groupFee forwardFee)
open QueryKey (keyBits bits)
open QueryCapacity (buckets bucket_card)
open QueryPulseThreshold (threshold base)
variable {M d H K j m p t L r : ℕ} {A : ℝ} {s : Finset ℕ}

theorem watch_bound (h : Room M (keyBits (2*M) d) H) (hm : m ≤ Nat.clog 2 d) :
    watchFee M d m ≤ 270*(M*H^3) := by sorry

theorem group_bound (h : Room M (keyBits (2*M) d) H) (hp : p ≤ H)
    (hm : m ≤ Nat.clog 2 d) (hj : j ≤ d) (K : ℕ) :
    groupFee p M d m K j ≤ 32000000000000*(M*H^3) := by sorry

theorem cut_bound (h : Room M (keyBits (2*M) d) H) (hp : p ≤ H)
    (hm : m ≤ Nat.clog 2 d) (hs : s.card ≤ 2) (hj : ∀ j ∈ s, 0 < j ∧ j ≤ d) :
    forwardFee p M d m s ≤ 65000000000000*(M*H^4) := by sorry

theorem cut_power (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hm' : m ≤ Nat.clog 2 d)
    (hs : s.card ≤ 2) (hj : ∀ j ∈ s, 0 < j ∧ j ≤ d) :
    forwardFee p M d m s ≤ M*L^(4*t+27) := by sorry

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Route Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A shared branch-dependent layout. The four static fields for all
sites can be computed once and reused at every alphabet and capacity.
This adds their cost once, even for a coherent control over lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

open PrefixCoordinates (Sites)
open InteractionLayerEvolve (Copies cutRow cut_bound)
open InteractionLayerShare (gather wrap merge)
variable {X A : Type} [Encoding A] {R : ℕ} {rs : X → Layer (Sites M) d}
  {sizes : Finset ℕ} {e : Fin (2*M) ≃ Sites M} {x : X → Sites M → Fin d}
  {tag : X → Bits n} {f : X → A}

theorem program_watch (hl : ∀ a, Level m (rs a)) (hs : ∀ a, Static (rs a))
    (hf : From f (branch e tag x) 0)
    (hz : From f (fun a => encode e (rs a) m (x a ∘ e)) (keyFee M d m)) :
    From f (fun a => Copies.Reg.mk (cutTag e (encode e (rs a) m (x a ∘ e)) (x a) (tag a)))
      (watchFee M d m) := by sorry

theorem programmable (p : ℕ) (e : Fin (2*M) ≃ Sites M)
    (hl : ∀ a, Level m (rs a)) (hs : ∀ a, Static (rs a)) (hr : ∀ a, Regular Prod.fst (rs a))
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (tag : X → Bits n) (s : X → Bool → ℝ)
    (x : X → Sites M → Fin d) (hc : ∀ c, Copies tag (fun u => code (quant p (s u c))))
    (hpanel : From (branch e tag x) (fun a => panel e Prod.fst (rs a)) R) :
    From (fun u => (Copies.Reg.mk (tag u),x u ∘ e))
      (fun u => Copies.Reg.mk (cutRow p (s u) e (rs u) m sizes (tag u) (x u)))
      (R + forwardFee p M d m sizes) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Link Book
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common branch register for every layer in a script. A list of
layers may vary its generator count, widths, and signed clock words. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model BitCircuit ElementaryFixed
open QuerySegmentsLayer (Layer Wired Full)
open InteractionLayerEvolve (Copies)
open NandCompiler (join)
variable {J : Type} {M d w k n p l : ℕ} {τ : J → Bits n}

def bookWords (p l : ℕ) (ys : List (Layer J M d w k)) (j : J) (i : Fin ys.length) :=
  times p l (ys.get i).z j

def book (τ : J → Bits n) (p l : ℕ) (ys : List (Layer J M d w k)) (j : J) :=
  join (τ j) (code (bookWords p l ys j))

def bookBits (n p l a : ℕ) := n + width (Fin a → Fin l → Bool → W p)

theorem book_injective (hτ : Function.Injective τ) (p l : ℕ) (ys : List (Layer J M d w k)) :
    Function.Injective (book τ p l ys) := by sorry

theorem book_reads (τ : J → Bits n) (p : ℕ) (ys : List (Layer J M d w k))
    {y : Layer J M d w k} (hy : y ∈ ys) (hl : ∀ j, (y.z j).length ≤ l) :
    Reads (book τ p l ys) p y.z := by sorry

theorem increase [Fintype J] {X : Type} {D b f g : ℕ}
    {P : PiLp 2 (fun _ : J => Full M d) →ₗᵢ[ℂ] Space n}
    {y : Layer J M d w k} (h : Wired P X p M D b f y) (hfg : f ≤ g) :
    Wired P X p M D b g y := by sorry

theorem bookBits_eq (n p l a : ℕ) : bookBits n p l a = n + a*(l*(2*(2*p+4))) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Load and erase just the current pair of signed clock words around a
pulse. This construction leaves the input embedding independent of the
chosen script, the precision and the lengths of the digital lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model BitCircuit
open QuerySegmentsLayer (Wired Layer)
open QuerySegmentsRotation (source)
open QueryCapacityPack (embed)
open QueryPulse (RegisterWord Tables)
open ElementaryFixed (val W)
open InteractionLayerWire (lay operator wired_iff)
variable {J X : Type} [Fintype J] {M d w D n p k b f : ℕ} {τ : J → Bits n}

def currentFee (M d a n p : ℕ) := tagFee M d a n (width (Fin 1 → Bool → W p))

theorem use_current (hτ : Function.Injective τ) (y : Layer J M d w k)
    (h : ∀ z : J → RegisterWord y.s.q k, (∀ j, (z j).length ≤ 1) →
      Wired (embed d (source M) (injective hτ p 1 z)) X p M D b f {y with z := z}) :
    Wired (embed d (source M) hτ) X p M D b (currentFee M d (Fintype.card J) n p + f) y := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Wired
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single branch register suffices for a whole list of pulse words.
The original layer interface is obtained by applying the signed read to
the actual indexed table, followed by the cut layout on the sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open QuerySegmentsLayer (Wired Layer)
open QuerySegmentsRotation (source)
open QuerySegmentsRows (cut)
open QueryCutLevelRows (Cuts)
open PrefixCoordinates (Sites)
open ElementaryFixed (val quant)
open InteractionLayerEvolve (Copies)
variable {J X : Type} [Fintype J] {M d w D n p k a c : ℕ}
  {rs : QueryKey.Layer (Sites M) d} {τ : J → Bits n}

def Clocked (τ : J → Bits n) (p : ℕ) (t : J → ℝ) :=
  ∀ b, Copies τ (fun j => code (quant p (signed t j b)))

theorem wired_of_maps (b : ℕ) (hτ : Function.Injective τ)
    (hr : Cuts rs) (hw : w ≤ D)
    (hf : ∀ t, Clocked τ p t → From (plain d (source M) τ)
      (packed p (source M) rs (depth rs) (sizes rs) τ (signed t)) a)
    (hb : ∀ t, From (packed p (source M) rs (depth rs) (sizes rs) τ (signed t))
      (plain d (source M) τ) c)
    (y : Layer J M d w k) (hy : y.s = cut D rs) (h : Reads τ p y.z) :
    Wired (QueryCapacityPack.embed d (source M) hτ) X p M D b
      (cutFee p M d n b (sizes rs) a c) y := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small Convert Log
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The additional cost of the two exact encoding changes is quadratic
up to logarithms, with constants independent of the error parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.SmallConvert
open Model NandCompiler Krovi SchurSlice LabelConversion
variable {n N : ℕ} {ε : ℝ}

theorem physical {c : Circuit N} (hn : 0 < n) (h : SmallQFT.Action n N c ε) :
    ∃ a, ∃ d : Circuit (W n+a), d.length ≤ c.length+(n+2)*rowCost n ∧
      Fourier n a d ε := by sorry

def K : ℝ := 400000 * (3/Real.log 2+1)^3

theorem K_pos : 0 < K := by sorry

theorem row_log (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1/10) :
    (digits n:ℝ)+1 ≤ (3/Real.log 2+1)*Real.log (n/ε) := by sorry

theorem conversion (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1/10) :
    (((n+2)*rowCost n : ℕ):ℝ) ≤ K*(n:ℝ)^2*Real.log (n/ε)^3 := by sorry

end FourierSchur.SmallConvert

end
end

-- Small Uniform Allot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Binary precision and memory arithmetic for all induction levels -/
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

theorem fast_power (p : ℕ) : Fast (fun x : ℕ => x^p) := by sorry

theorem polynomial_fast (P : Polynomial ℕ) : Fast (fun x => P.eval x) := by sorry

theorem envelope_fast : Fast SmallCost.poly := by sorry

theorem precision_fast : Fast (fun x : ℕ × ℕ => precision x.1 x.2) := by sorry

def allot (n D : ℕ) := 4000000000001 * SmallCost.memory n (precision n D)

theorem cost_fast (c : ℕ) {u v : ℕ × ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Fast (fun x : ℕ × ℕ => c*(x.1*(u x+1) + v x)) := by sorry

theorem memory_fast (c : ℕ) : Fast (fun x : ℕ × ℕ => c*SmallCost.memory x.1 (precision x.1 x.2)) := by sorry

theorem allot_fast : Fast (fun x : ℕ × ℕ => allot x.1 x.2) := by sorry

theorem room (n D : ℕ) (h : 1 ≤ n) :
    let v := precision n D
    SmallDigits.space v v n ≤ allot n D ∧ ((SmallDigits.cost v v n:ℕ):ℝ) ≤ SmallCost.gates n v := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Exec
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical contracts for the actual routed stage, with its own gate count -/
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

open SmallCycleControl (wires off off_injective)
open SmallGrowth (costLayer errorLayer spaceLayer)
open SmallDigits (space cost loss slice input_norm)

variable {a b u W : ℕ} {δ : ℝ}

def Executes {X : Type} {n m : ℕ} (x : X → Space n) (y : X → Space m) (s : X → ℝ)
    {N : ℕ} (C : Circuit N) (δ : ℝ) : Prop :=
  ∃ hi : n ≤ N, ∃ ho : m ≤ N,
    ∀ i, ‖run C (ReachPad hi (x i)) - ReachPad ho (y i)‖ ≤ δ * s i

theorem Executes.widened {X : Type} {x : X → Space n} {y : X → Space m} {s : X → ℝ}
    {C : Circuit N} (h : Executes x y s C δ) (hW : N ≤ W) :
    Executes x y s (widen hW C) δ := by sorry

theorem Executes.follow {X : Type} {x : X → Space n} {y : X → Space m}
    {z : X → Space t} {s : X → ℝ} {C D : Circuit N} {ε : ℝ}
    (h : Executes x y s C δ) (g : Executes y z s D ε) :
    Executes x z s (C ++ D) (δ+ε) := by sorry

def FourierExec (n : ℕ) (C : Circuit N) (δ : ℝ) :=
  Executes (@SmallDigits.input n) (fun x => fourier n x) (fun x => ‖x‖) C δ

def StageExec (k : ℕ) (C : Circuit N) (δ : ℝ) :=
  Executes (fun x => first k x) (fun x => goal k x) (fun x => ‖x‖) C δ

def LayerExec (k : ℕ) (C : Circuit N) (δ : ℝ) :=
  Executes (fun x => first k x) (fun x => fourier (k+1) x) (fun x => ‖x‖) C δ

theorem execute_one : FourierExec 1 ([] : Circuit 0) 0 := by sorry

theorem execute_child {C : Circuit N} (h : FourierExec (k+1) C δ) (hδ : 0 ≤ δ) :
    Executes (fun x => SmallDigits.input x) (fun x => first (k+1) x) (fun x => ‖x‖)
      (SchurControl.carry (registers (k+1)) C) δ := by sorry

theorem execute_drop {C : Circuit N} (h : StageExec k C δ) (hW : wires k ≤ N) :
    LayerExec k (C ++ widen hW (drop k)) δ := by sorry

theorem execute_fwd_rev {C : Circuit N} {ε : ℝ} (h : FourierExec n C δ) (hδ : δ ≤ ε) :
    SmallQFT.Action n N C ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3 with its terminal call to Algorithm 5.2 expanded.
External circuit inputs are the actual basis changes of capacity M and
the two width-v Fourier primitives used three times each. The initial
alphabet and number of iterations are selected before these inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta boundary)
open InitSchedule (size precision fits)
open InitLaunch (Domain)
open InitCapacity (factor)
open GateBounds (narrow)
open RowHalving (loss permutation charge)

def cost (L M r v J b : ℕ) (A B : ℝ) (G : Call → ℝ) (g g' K C : ℝ) (e c : ℕ) :=
  charge M b J r A B L (top L M r v G) (bottom L M r v G)
    (endPrice L M r v G g g' K C e c)

theorem delayed {A : ℝ} {L : ℕ} : tolerance A L ≤ loss (A+1) L := by sorry

theorem assembly (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A B L) a) ∧
      ∀ (G : Call → ℝ) (g g' : ℝ),
      Supply L M r v J G (tolerance A L) →
      (narrow Main.data (rect L M r v) v).has g (tolerance A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (tolerance A L / 80) →
      RoutedBoth (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (cost L M r v J b A B G g g' K C e c) (Real.exp (-A*L)) := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Ledger Finish
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One shared plan per prescribed band. Summing over the elementary
partitions and the digital approximation never pays for all M lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger.Comb
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed
open InteractionLayerShare (FullFamily Positive)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {M D w m k d n : ℕ} {X : Type}

theorem classify {x y : X → Full k d} (hk : k ≤ M) (h : Tick D w m x y) :
    ∃ b : Band M d, Slot D w m b x y := by sorry

def Column (D w m : ℕ) (x y : FullFamily M d X) :=
  ∀ k, Tick D w m (x k) (y k)

theorem grouped {x y : FullFamily M d X} (h : Column D w m x y) :
    ∃ z : ℕ → FullFamily M d X, z 0 = x ∧ z (Fintype.card (Band M d)) = y ∧
      ∀ j : Fin (Fintype.card (Band M d)), ∀ k,
        Slot D w m ((enumerate M d).symm j) (z j.val k) (z (j.val+1) k) := by sorry

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerLedger.Comb
open QueryPhysical
open InteractionLayerShare (FullFamily Positive stacked layerFee)
variable {n m p D M d g w b : ℕ} {X : Type} {ε : ℝ}
  {x y : FullFamily M d X}

def Bus (p D w m M d g : ℕ) (X : Type) (hd : 1 ≤ d) :=
  ∀ b : Band M d, ∀ x y : FullFamily M d X, (∀ k, Slot D w m b (x k) (y k)) →
    InteractionLayerPrice.Plan p M d D g (stacked hd x) (stacked hd y)

theorem columns_norm (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    ∀ k i, ‖y k i‖ = ‖x k i‖ := by sorry

def Line (D w m n : ℕ) (ε : ℝ) (x y : FullFamily M d X) :=
  ∀ k : Positive M, Row D w m n ε (x k) (y k)

theorem panel_column (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Bus p D w m M d g X hd) (h : Column D w m x y) :
    InteractionLayerShare.Path p D M d X (stacked hd x) (stacked hd y)
      ((Fintype.card (Band M d))*layerFee M g) ((Fintype.card (Band M d))*capBill M) 0 := by sorry

theorem columns_depth (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Bus p D w m M d g X hd)
    (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    InteractionLayerShare.Path p D M d X (stacked hd x) (stacked hd y)
      (n*((Fintype.card (Band M d))*layerFee M g)) (n*((Fintype.card (Band M d))*capBill M)) 0 := by sorry

theorem line_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Bus p D w m M d g X (by omega)) (h : Line D w m n ε x y) :
    InteractionLayerShare.Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (n*((Fintype.card (Band M d))*layerFee M g)) (n*((Fintype.card (Band M d))*capBill M)) ε := by sorry

theorem table_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Bus p D w m M d g X (by omega))
    (h : InteractionLayerLedger.Path (Line D w m n ε) b x y) :
    InteractionLayerShare.Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (b*(n*((Fintype.card (Band M d))*layerFee M g))) (b*(n*((Fintype.card (Band M d))*capBill M))) (b*ε) := by sorry

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerLedger.Comb
open InteractionLayerShare (collect live weight initial finalAmp gateCost)
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (Paid peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

variable {M d D L r G R t g w : ℕ} {A h δ : ℝ} {lib : Library} {X : Type}
  [Nonempty (Fin d)]

def BandRoute (M d w D L r g : ℕ) (A : ℝ) (hd : 1 ≤ d) (X : Type) :=
  Bus (callBits L (A+6) 1 r) D w (digits L r A) M d g X hd

theorem shared_forward (hd : 2 ≤ d) (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : BandRoute M d w D L r g A (by omega) X) :
    Forward lib M d w L r D (priceBound M L r t A) (priceBound M L r t A)
      (peak M D G) (Real.exp (-A*L)) (by omega) X := by sorry

theorem shared {n p : ℕ} (hd : 2 ≤ d) (hA : 0 ≤ A)
    (hL : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : BandRoute M d w D L r g (A+4) (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*priceBound M L r t (A+4))
      ((program n p (-1)).length*priceBound M L r t (A+4)) (peak M D G)
      ((program n p (-1)).length*Real.exp (-(A+4)*L)) := by sorry

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Width Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The static pair of tests recovers the actual scan key, including
the distinct singleton keys for sites outside the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerAddress
open Finset BitCircuit RoutingCircuit PrefixCoordinates QueryCapacity
open InteractionLayerEvolve (rotationKey)
open InteractionLayerLedger.Comb (Dyadic)
open InteractionLayerShare (Clock expandArm)
variable {M t n q : ℕ} (e : Fin (2*M) ≃ Sites M)

def witness (s : Fin (2*M)) (f : Fin q → Prop) : Fin q ⊕ Fin (2*M) :=
  if h : ∃ l, f l then .inl h.choose else .inr s

theorem owner_eq (P Q : Fin q → Finset (Sites M)) (s : Fin (2*M)) :
    InteractionLayerEvolve.owner e P Q s = witness s (fun j => e s ∈ P j ∪ Q j) := by sorry

theorem keys_agree {P Q U V : Fin q → Finset (Sites M)} (s : Fin (2*M))
    (h : ∀ j, (e s ∈ P j ↔ e s ∈ U j) ∧ (e s ∈ Q j ↔ e s ∈ V j)) :
    rotationKey e P Q s = rotationKey e U V s := by sorry

def blankArm (M q : ℕ) (_ : Fin q) : Finset (Sites M) := ∅

def readKeys (t : ℕ) (b : Bool) (i : Fin (n+1)) (enabled : Bool) (k : Clock M) :=
  chooseKeys (fun s => cutoff t (e s))
    (rotationKey e (staticMask M t b i false) (staticMask M t b i true))
    (rotationKey e (blankArm M (2^n)) (blankArm M (2^n))) enabled k

theorem read_disabled (t : ℕ) (b : Bool) (i : Fin (n+1)) (k : Clock M) :
    readKeys e t b i false k = rotationKey e (blankArm M (2^n)) (blankArm M (2^n)) := by sorry

theorem read_enabled (k : Clock M) {r : Row (Sites k.val)}
    (h : Dyadic r t) (hl : r.n ≤ 2^n) (i : Fin (n+1)) :
    readKeys e t r.b i true k =
      rotationKey e (expandArm k (left hl r.A r.B i)) (expandArm k (right hl r.A r.B i)) := by sorry

theorem read_cost {X A : Type} [Encoding A] {x : X → A} {k : X → Clock M} {en : X → Bool}
    (hk : From x k 0) (ha : From x en 0) (t : ℕ) (b : Bool) (i : Fin (n+1)) :
    From x (fun a => readKeys e t b i (en a) (k a))
      (keyFee M (2*M) (width (Fin (2^n+2*M)))) := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Panel Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reading the pair of children of any node in a pairing round.
An odd last node is promoted unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.InteractionLayerPanel
open PrefixCoordinates (Sites)
open TwistTree
open InteractionLayerLedger.Comb (Chunks has)
open InteractionLayerShare (Clock grow addSites ordering)
variable {k e M i : ℕ} {b : Bool} {xs : List (Site (Sites k))}

def combine {S : Type} (b : Bool) : Option (Site S) → Option (Site S) → Option (Site S)
  | none, _ => none
  | some u, none => some u
  | some u, some v => some (joinSide b u v)

theorem pair_at {S : Type} (b : Bool) (ys : List (Site S)) (i : ℕ) :
    (pairSites b ys)[i]? = combine b ys[2*i]? ys[2*i+1]? := by sorry

def Cell (b : Bool) (e i : ℕ) (s : Site (Sites k)) :=
  ∀ x : Sites k, x ∈ s.support ↔ x.1 = b ∧ x.2.val / 2^e = i

theorem cell (hc : Chunks b xs e) {s : Site (Sites k)} (h : xs[i]? = some s) :
    Cell b e i s := by sorry

theorem get_cell (hc : Chunks b xs e) (hi : i*2^e < k) :
    ∃ s, xs[i]? = some s ∧ Cell b e i s := by sorry

theorem no_cell (hc : Chunks b xs e) (hi : k ≤ i*2^e) :
    xs[i]? = none := by sorry

theorem position (s : Sites M) :
    ((ordering M).symm s).val = if s.1 then M + s.2.val else s.2.val := by sorry

theorem widen_cell {m : Clock M} {s : Site (Sites m.val)}
    (h : Cell b e i s) (a : Sites M) :
    a ∈ addSites m s.support ↔ a.2.val < m.val ∧ a.1 = b ∧ a.2.val / 2^e = i := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Share Rotate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All short rotations share the full physical bank. Both masks are
extended by zero. Only the two arms of a live rectangle need a width
bound, even partway through the sweep. An idle branch may be in an
arbitrary state. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical
open QueryCapacity (zone Pulse requests)
open InteractionLayerEvolve (rects run_zone zoneSpace)
open QueryNarrow (localWord descendant)
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full)
open InteractionLayerRoute (rotating total)
open PrefixCoordinates (Sites)
variable {M d D w n q : ℕ} {X : Type} {k : Clock M}
  {P Q : Fin q → Finset (Sites k.val)} {b : Bool}

def Eligible (w k d q : ℕ) (b : Bool) (v : Full k d) :=
  q = 0 ∨ ∃ u : QueryFlow.Sector (zoneSpace (source k) (zone k b) d w),
    QueryFlow.embed (source k) _ u = v

theorem guard_short (hd : 1 ≤ d) (h : Pulse (rects P Q d))
    (he : ∀ l, P l ∪ Q l ⊆ zone k.val b)
    (D t : ℝ) (U : Finset (Fin q)) {v : Full k.val d} (hv : Eligible w k.val d q b v) :
    guarded w (ordering M) (expandArm k P) (expandArm k Q)
      (InteractionLayerEvolve.run Prod.fst (rects (expandArm k P) (expandArm k Q) d)
        D t U (inflate hd k v)) := by sorry

structure Rotation (k d : ℕ) where
  q : ℕ
  side : Bool
  P : Fin q → Finset (Sites k)
  Q : Fin q → Finset (Sites k)
  t : ℝ
  ht : |t| ≤ 1
  pulse : Pulse (rects P Q d)
  zone : ∀ i, P i ∪ Q i ⊆ QueryCapacity.zone k side

abbrev Roster (M d : ℕ) := ∀ k : Positive M, Rotation k.val.val d

def rotate (D : ℕ) (r : Roster M d) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => total (r k).P (r k).Q d D (r k).t (x k i)

def Allowed (w : ℕ) (r : Roster M d) (x : FullFamily M d X) :=
  ∀ k i, Eligible w k.val.val d (r k).q (r k).side (x k i)

def rotFrame (p : ℕ) (hd : 1 ≤ d) (r : Roster M d)
    (tag : X × Positive M → Bits n) (x : FullFamily M d X) (z : X × Positive M) :=
  rotating p (r z.2).t (ordering M) (expandArm z.2.val (r z.2).P) (expandArm z.2.val (r z.2).Q)
    ⟨0,hd⟩ (tag z) (inflate hd z.2.val (x z.2 z.1))

theorem short_rotations (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D)
    (hw : w ≤ D) (r : Roster M d) (tag : X × Positive M → Bits n)
    {x : FullFamily M d X} (hx : Allowed w r x) :
    Schedule p D (requests M {d}) (rotFrame p hd r tag x) (rotFrame p hd r tag (rotate D r x)) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Panel Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Piecewise constant rows of a shared panel. The threshold lists may
have arbitrary order and repetitions. Only the intervals meeting the
required branch predicate constrain the chosen constants. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open RoutingCircuit BitCircuit
open InteractionLayerShare (Positive Clock fetch fetchFee)
open InteractionLayerAddress (bounded boundary)
open RectSlide (compareBill lt_cost)
variable {M n : ℕ} {B : Type} [Encoding B]

def cost (M n b : ℕ) := 2*M*(2+n*(compareBill M+2+b*3))

def flagCost (M n b : ℕ) :=
  fetchFee M (width Bool)+(cost M n b+cost M n b)+2*M*b*3

omit [Encoding B] in
theorem stationary (hM : 0 < M) (f : Positive M → B) (P : Positive M → Prop)
    (h : ∀ k l, P k → P l → f k = f l) : ∃ b, ∀ k, P k → b = f k := by sorry

theorem sorted (hM : 0 < M) (ts : List ℕ) (f : Positive M → B) (P : Positive M → Prop)
    (ho : ts.Pairwise (· ≥ ·))
    (hf : ∀ k l, P k → P l → (∀ t ∈ ts, t < k.val.val ↔ t < l.val.val) → f k = f l) :
    ∃ g : Positive M → B, From (fun k : Positive M => k.val) g (2+ts.length*(compareBill M+2+width B*3)) ∧
      ∀ k, P k → g k = f k := by sorry

theorem lookup_on (hM : 0 < M) (ts : Fin (2*M) → List ℕ)
    (f : Positive M → Fin (2*M) → B) (P : Positive M → Prop)
    (hn : ∀ i, (ts i).length ≤ n)
    (hf : ∀ i (k l : Positive M), P k → P l → (∀ t ∈ ts i, t < k.val.val ↔ t < l.val.val) → f k i = f l i) :
    ∃ g : Positive M → Fin (2*M) → B, From (fun k : Positive M => k.val) g (cost M n (width B)) ∧
      ∀ k, P k → g k = f k := by sorry

theorem lookup (hM : 0 < M) (ts : Fin (2*M) → List ℕ)
    (f : Positive M → Fin (2*M) → B) (hn : ∀ i, (ts i).length ≤ n)
    (hf : ∀ i (k l : Positive M), (∀ t ∈ ts i, t < k.val.val ↔ t < l.val.val) → f k i = f l i) :
    From (fun k : Positive M => k.val) f (cost M n (width B)) := by sorry

theorem lookup_flag (hM : 0 < M) (ts : Fin (2*M) → List ℕ)
    (f : Positive M → Fin (2*M) → B) (en : Positive M → Bool)
    (hn : ∀ i, (ts i).length ≤ n)
    (hf : ∀ i (k l : Positive M), en k = en l →
      (∀ t ∈ ts i, t < k.val.val ↔ t < l.val.val) → f k i = f l i) :
    From (fun k : Positive M => k.val) f (flagCost M n (width B)) := by sorry

open QueryPulseThreshold (threshold base digits)

theorem flag_bound {b H : ℕ} (hM : 0 < M) (h : 16 ≤ H)
    (hk : Nat.clog 2 (M+1) ≤ H) (hn : n ≤ 4*H) (hb : b ≤ 2*H) :
    flagCost M n b ≤ 220*(M*H^2) := by sorry

theorem flag_power {A : ℝ} {L t r : ℕ} (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hn : n ≤ 4*L^t) :
    flagCost M n (width (Fin (2*M+1) × Bool × Bool × Bool)) ≤ M*L^(4*t+27) := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Share Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transition from the two clocked words to the common site order
used by the rotation table. A single lookup supplies any branch data
of the specified bit length, including the signed physical clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model RoutingCircuit BitCircuit InteractionLayerLength
open RectRegisters (A)
open PrefixCoordinates (Sites β)
open AlphabetMask (Pair)
open NandCompiler (ket join)
open InteractionLayerEvolve (lane)
open QuerySegmentsLayer (Full)
open Tableaux (Word)
variable {M d n : ℕ} {X B : Type} [Encoding B]

def widened (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :=
  combined hd k u ∘ (lane M).symm

theorem widen_lane (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    widened hd k u ∘ lane M = combined hd k u := by sorry

theorem widen_injective (hd : 1 ≤ d) (k : Clock M) : Function.Injective (widened hd k) := by sorry

theorem inflated_sum {E : Type} [AddCommMonoid E] [Module ℂ E]
    (hd : 1 ≤ d) (k : Clock M) (v : Full k.val d) (f : (Sites M → Fin d) → E) :
    ∑ u, v ((β k.val d).symm u) • f (widened hd k u) = ∑ i, inflate hd k v i • f i := by sorry

def entry (hd : 1 ≤ d) (f : Clock M → B) (r : Block M d) :=
  ((r.1,f r.1),widened hd r.1 r.2 ∘ ordering M)

theorem order_bits (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    widened hd k u ∘ ordering M = combined hd k u ∘ finCongr (two_mul M) := by sorry

def loadFee (M d n : ℕ) :=
  192*(fetchFee M n+0)+3*((A M d+A M d) +
    ((SmallCycleControl.bits M+n)+width (Word (2*M) d)))

theorem entry_bits (hd : 1 ≤ d) (f : Clock M → B) :
    Reach (fun r : Block M d => ket (code (port hd r.1 r.2)))
      (fun r => ket (code (entry hd f r))) (loadFee M d (width B)) := by sorry

def ordered (hd : 1 ≤ d) (f : Clock M → B) (x : FullFamily M d X) (z : X × Positive M) :=
  InteractionLayerRoute.line (ordering M) (code (z.2.val,f z.2.val)) (inflate hd z.2.val (x z.2 z.1))

theorem enter (hd : 1 ≤ d) (f : Clock M → B) (x : FullFamily M d X) :
    Reach (stacked hd x) (ordered hd f x) (loadFee M d (width B)) := by sorry

end FourierSchur.InteractionLayerShare

end
end
