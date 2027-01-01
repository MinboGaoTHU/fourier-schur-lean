import Reference.CollectiveSwaps.Outer
import Reference.CollectiveSwaps.WideCeiling
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.Recursion.RecursiveTransformIntervals
import Reference.PulseCircuits.RegisterLoadingCut
import Reference.PulseCircuits.RegisterLoadingFrontTM
import Reference.CollectiveSwaps.WideStamp
import Reference.ExteriorPowers.ExteriorDualWoven
import Reference.PulseGeneration.Flag
import Reference.ExteriorPowers.ExteriorTintPlace
import Reference.ExteriorPowers.ExteriorJoinJoint
import Reference.Interactions.CollectiveSimulation
import Reference.CollectiveSwaps.One
import Reference.ExteriorPowers.ExteriorFlowFixed

-- Main Swap Wide Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transfer at p ≥ 2. Supplying the native pulses in one fixed library
preserves the identity of every physical primitive while assembling
the actual Fourier circuit. No recursion is performed at a rank-dependent
segmentation parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity cost dispatch print_addresses machine machine_length
  padding padding_run padding_size factor factor_pos weight_cap logSize clock_budget)
open RecursionNode (Weighted bound_dimension charges scaling basis_geometry treeRate_le lift_dimension)
open RowHalvingScale (Bounded)
open TransformReduction (Machine streamCost data lengthAt directed_cost absorb tape_clock)
open Recursion (radius weight)
open SmallUniform (targetCost)
open RowEncoding (names markers Lock count tree stamp allLogs all_stamps upgrade
  script plain_level both locked_length marker_length no_effect target)
open RowEncoding.Driver (inventory_sound)
open EffectiveLibraryBits (Fast)

variable {K t e r : ℕ} {V₀ T : Machine} {lib : ℕ → Library} {x : Instance} {v : ℝ}

/-- The clock L is the same across the tree. The slot workspace
may be arbitrarily large. It will not be used to estimate the transform
length, which is charged by the actual sequence of dimensions. -/
def Cabinet (V₀ : Machine) (lib : Library) (t L : ℕ) :=
  ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ Pool V₀ lib (L^2) M D G δ

def Source (V₀ : Machine) (lib : ℕ → Library) (t K : ℕ) (v : ℝ) (r : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
    Cabinet V₀ (lib L) t L ∧ Weighted (lib L) (charges v ((L:ℝ)^r))

def Enough (V₀ : Machine) (lib : ℕ → Library) (t K : ℕ) (v : ℝ) (r : ℕ)
    (ok : ℕ → ℝ → Prop) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L → ∀ R, ok L R →
    (∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
      (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) → max 1 ((M:ℝ)/D) ≤ R →
      ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ Pool V₀ (lib L) (L^2) M D G δ) ∧
    Weighted (lib L) (charges v ((L:ℝ)^r))

theorem Source.enough (h : Source V₀ lib t K v r) :
    Enough V₀ lib t K v r (fun _ _ => True) := by sorry

variable {ok : ℕ → ℝ → Prop}

theorem supplied {L d m W A : ℕ} {p : RecursionNode.Deck} {lib : Library}
    (ready : ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
      (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) → max 1 ((M:ℝ)/D) ≤ radius m W →
      ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ Pool V₀ lib (L^2) M D G δ) (ha : 0 < (A:ℝ))
    (tree : RecursionNode.Tree L d m W (A:ℝ) p) (hu : RecursionNodePrint.usable L m W)
    (he : (m:ℝ) ≤ Real.exp L) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ)) :
    ∀ z ∈ RowCircuitGenerator.tape L d m W A, Ready V₀ lib t L z := by sorry

theorem issued (layer : Layer V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (source : Enough V₀ lib t K v r ok) :
    ∃ c : ℕ, ∀ {x : Instance}, valid x → ok (clock K x) (Recursion.radius x.1 (width x)) →
    let L := clock K x
    let P := (L^2)^e
    let H := scaling x.1 (width x) P v * (L:ℝ)^r
    let V := 2*L^6*x.1*P
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, Actual V₀ T (lib L) L e z (ts z)) ∧
      (RowEncoding.names K x true).Perm (markers K x) ∧ (RowEncoding.names K x true).reverse = RowEncoding.names K x false ∧
      Billed (Extended (Lock T)) u k (RowEncoding.names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) k (RowEncoding.names K x false) ∧
      u.length = k + ((markers K x).map (fun z => (T z.unpair.1).2.length)).sum ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧ Bounded V (Recursion.radius x.1 (width x)*P) s ∧
      Billed (Extended (lib L)) u j s ∧ Billed (Extended (lib L)) (dagger u) j s.reverse ∧
      (k:ℝ) ≤ count L x.1 e c ∧ j ≤ k+V ∧
      (u.length:ℝ) ≤ count L x.1 e c + (V:ℝ)*(1+H) ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by sorry

theorem transform (layer : Layer V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (source : Enough V₀ lib t K v r ok) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧ ∀ x : Instance, valid x → ok (clock K x) (Recursion.radius x.1 (width x)) →
    let L := clock K x
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, Actual V₀ T (lib L) L e z (ts z)) ∧
      (RowEncoding.names K x true).Perm (markers K x) ∧ (RowEncoding.names K x true).reverse = RowEncoding.names K x false ∧
      Billed (Extended (Lock T)) u (2*x.1+k) (RowEncoding.names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) (2*x.1+k) (RowEncoding.names K x false) ∧
      u.length = k + (RowCircuitGenerator.machine K (data T) x).length ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧
      Bounded (2*L^6*x.1*((L^2)^e)) (Recursion.radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
      Billed (Extended (lib L)) u (2*x.1+j) s ∧ Billed (Extended (lib L)) (dagger u) (2*x.1+j) s.reverse ∧
      natural x ≤ u.length ∧ (u.length:ℝ) ≤ targetCost (weight v) J c x ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by sorry

theorem realized (ht : 2 ≤ t) (hv : 0 ≤ v) (source : Source V₀ lib t K v r) :
    ∃ (H e : ℕ) (T : Machine) (J c : ℝ), 0 < J ∧ 0 < c ∧ K ≤ H ∧ Layer V₀ T t H e ∧
    (Fast (fun q => (V₀ q).1) → Fast (fun q => (T q).1)) ∧
    (∀ q, (T q).1 = room V₀ e q) ∧ ∀ x : Instance, valid x →
    let L := clock H x
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries H x).vals, Actual V₀ T (lib L) L e z (ts z)) ∧
      (RowEncoding.names H x true).Perm (markers H x) ∧ (RowEncoding.names H x true).reverse = RowEncoding.names H x false ∧
      Billed (Extended (Lock T)) u (2*x.1+k) (RowEncoding.names H x true) ∧
      Billed (Extended (Lock T)) (dagger u) (2*x.1+k) (RowEncoding.names H x false) ∧
      u.length = k + (RowCircuitGenerator.machine H (data T) x).length ∧
      s.Perm ((entries H x).vals.flatMap ts) ∧
      Bounded (2*L^6*x.1*((L^2)^e)) (Recursion.radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
      Billed (Extended (lib L)) u (2*x.1+j) s ∧ Billed (Extended (lib L)) (dagger u) (2*x.1+j) s.reverse ∧
      natural x ≤ u.length ∧ (u.length:ℝ) ≤ targetCost (weight v) J c x ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Raw Intervals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover the raw, physically numbered gates in the two directions.
All changes of wire numbering are absorbed into the layout of the call. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.MainSwap.RawCalls
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowEncoding (Lock names)
open TransformReduction (Machine data)
open RowCircuitGenerator (Address gates)
open MainPhysical (interpret inModel)
open InteractionLayerNext
open RecursiveTransform (Interval volume schedule)
variable {T : Machine} {n g b K : ℕ} {U : Circuit n} {xs : List ℕ} {x : Instance}

theorem original (h : Extended (Lock (interpret T)) n b U) :
    Extended (Lock T) n b U := by sorry

theorem raw (h : Billed (Extended (Lock (interpret T))) U g xs) :
    Billed (Extended (Lock T)) U g xs := by sorry

theorem volume_eq (T : Machine) (K : ℕ) (x : Instance) (rev : Bool) :
    ((RowEncoding.names K x rev).map (fun z => (T z.unpair.1).2.length)).sum = volume T K rev x := by sorry

def Aligned (T : Machine) (K : ℕ) (x : Instance) (rev : Bool)
    (U : Circuit n) (g : ℕ) :=
  U.length = g + volume T K rev x ∧
  ∃ (zs : List (Interval T n)) (v : Circuit n),
    Interval.realizes zs v U g (schedule K x rev)

theorem aligned (rev : Bool)
    (h : Billed (Extended (Lock (interpret T))) U g (RowEncoding.names K x rev)) :
    Aligned T K x rev U g := by sorry

end FourierSchur.MainSwap.RawCalls

end
end

-- Main Swap Wide Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lift the physical slot at its actual width. Its adjoint, gates,
dimension log and relative-error action are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open InteractionLayerNext (Slot slotBits printSlotKey)
open TransformReduction (Machine)
open QueryPulseThreshold (threshold)
variable {V : Machine} {lib : Library} {K M D u j L N G t : ℕ} {δ : ℝ}

def Port (lib : Library) (v : Σ n, Circuit n) (N u j D G : ℕ) (δ : ℝ) :=
  (∃ g ≤ u*G, ∃ l, Billed lib v.2 g l ∧ Billed lib (dagger v.2) g l ∧
    squares l ≤ u*G ∧ ∀ b ∈ l, (b:ℝ) ≤ max 1 ((u:ℝ)/D)*G) ∧
    ∃ s : ℕ, Slot v lib (slotBits N) u j D s δ

theorem Port.grow {v : Σ n, Circuit n} {H : ℕ}
    (h : Port lib v N u j D G δ) (hh : G ≤ H) (hw : v.1 ≤ u*H) :
    Slot v lib (slotBits N) u j D H δ := by sorry

def bitFactor : ℕ := slotBits 1

theorem scaled_bits (N : ℕ) : slotBits N = bitFactor*N := by sorry

def minimum := max bitFactor (threshold ((1:ℝ)+4+6) 1 10)

theorem prepare (hN : minimum ≤ N) (hn : 1 ≤ N) (ht : 2 ≤ t)
    (hg : G ≤ N^t) (hδ : 0 ≤ δ)
    (hε : δ ≤ Real.exp (-QueryPulseThreshold.callExponent ((1:ℝ)+4+6) 1 10 * N))
    (h : ∀ u j : ℕ, 0 < u → u ≤ M → 0 < j → j ≤ D →
      Port lib (V (printSlotKey N D u j)) N u j D G δ) :
    Pool V lib N M D (N^t) δ := by sorry

def Available (V : Machine) (lib : Library) (t L : ℕ) :=
  ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
  ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ 0 ≤ δ ∧ δ ≤ RecursionNode.digitalTolerance L ∧
    ∀ u j : ℕ, 0 < u → u ≤ M → 0 < j → j ≤ D →
      Port lib (V (printSlotKey (L^2) D u j)) (L^2) u j D G δ

theorem Available.cabinet (h : Available V lib t L)
    (ht : 2 ≤ t) (hl : 1 ≤ L) (hL : minimum ≤ L) :
    Cabinet V lib t L := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Raw Schedules
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two lists of unplaced layer descriptions are printed at the
gate-description precision of the entire executed circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainSwap.RawCalls
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open TransformReduction (Machine data)
open RowCircuitGenerator (Address gates natural valid cost)
open RecursiveTransform (volume fee schedule)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {T : Machine} {K : ℕ} {w : Instance → ℕ} {F : ∀ x, Circuit (w x)}

def Described (T : Machine) (K : ℕ) (rev : Bool) (F : ∀ x, Circuit (w x)) :=
  ∃ S : ∀ a : Address, List (Slot ((T a.1).1)),
    (∀ a, (S a).map Slot.g = gates (data T) a) ∧
    Writes (charge params F) (query params) (fun q =>
      code (Rows.mk ((schedule K q.1 rev).map fun a => description (S a) q.2)))

theorem describe (rev : Bool) (h : InteractionLayerNext.Printed T)
    (ha : ∀ x, valid x → ∃ k, Aligned T K x rev (F x) (2*x.1+k)) :
    Described T K rev F := by sorry

end FourierSchur.MainSwap.RawCalls

namespace FourierSchur.MainSwap.RawCalls
open Model
open FourierSchur.Uniform (params)
open TransformReduction (Machine data)
open RowCircuitGenerator (Address gates)
open RecursiveTransform (fee schedule)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open SKInput (Slot description)

def Sheets (T : Machine) (K : ℕ) :=
  ∀ rev : Bool, ∃ S : ∀ a : Address, List (Slot ((T a.1).1)),
    (∀ a, (S a).map Slot.g = gates (data T) a) ∧
    Writes (fee T K rev) (query params) (fun q =>
      code (Rows.mk ((schedule K q.1 rev).map fun a => description (S a) q.2)))

theorem sheets {T : Machine} (h : InteractionLayerNext.Printed T) (K : ℕ) : Sheets T K := by sorry

end FourierSchur.MainSwap.RawCalls

end
end

-- Main Swap Load One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One clock tick per digit. This version only needs a bound on the
actual alphabet attached to the lane. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RegisterLoading.Device
open Model InteractionLayerNext CircuitPrinter InteractionLayerGeneral

theorem normal : Loader (loader 1) 40 minimum := by sorry

end FourierSchur.RegisterLoading.Device

end
end

-- Exterior Tint Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exterior seed, physical word registers, common clock, extra
workspace and the retained ensemble label form one linear isometry.
Neither a unit-vector restriction nor a probability assumption on the
outer sector labels is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1630
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Circuit Bits Space Layout)
open HaarLoops ExteriorHaar
open ExteriorTint.Masked (shell room shell_norm branch_norm)
open PulseSlot.Variable (Frame registerPair)
open ExteriorFlow.Program (encoded bundle physical ready)
open PaddedPhysical (SetZero)
open scoped Classical
attribute [local instance 9000] space_complete
variable {K k l g r j w h e n m p : ℕ}

theorem shell_add (c : Frame j w K k) (f : Frame j w K l)
    (x y : W k l (2^j) (2^w)) : shell c f (x+y) = shell c f x + shell c f y := by sorry

theorem shell_smul (c : Frame j w K k) (f : Frame j w K l)
    (t : ℂ) (x : W k l (2^j) (2^w)) : shell c f (t • x) = t • shell c f x := by sorry

theorem seed_add (d : Bool) (D : Haar.Design (g*r)) (x y : States k l g r) (i : Fin D.n) :
    seed d D (x+y) i = seed d D x i + seed d D y i := by sorry

theorem seed_smul (d : Bool) (D : Haar.Design (g*r)) (t : ℂ)
    (x : States k l g r) (i : Fin D.n) : seed d D (t • x) i = t • seed d D x i := by sorry

variable (d : Bool) (D : Haar.Design (2^j*2^w))
    (E : Layout n (e+(2*p+4)+room K j w+m) h) (tags : Fin D.n → Bits h)
    (tape : Bits e) (c : Frame j w K k) (f : Frame j w K l)

def column : States k l (2^j) (2^w) →ₗ[ℂ] Space n where
  toFun := encoded (p:=p) (m:=m) d D E tags tape (shell c f)
  map_add' x y := by
    unfold encoded bundle
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : ready d D (x+y) i = ready d D x i + ready d D y i := seed_add d D x y i
    rw [he,physical,physical,physical,shell_add,map_add,map_add]
  map_smul' t x := by
    change encoded (p:=p) (m:=m) d D E tags tape (shell c f) (t • x) =
      t • encoded (p:=p) (m:=m) d D E tags tape (shell c f) x
    unfold encoded bundle
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : ready d D (t • x) i = t • ready d D x i := seed_smul d D t x i
    rw [he,physical,physical,shell_smul,map_smul,map_smul]

theorem column_unit (hi : Function.Injective tags) (x : States k l (2^j) (2^w))
    (hx : ‖x‖ = 1) : ‖column (p:=p) (m:=m) d D E tags tape c f x‖ = 1 := by sorry

theorem column_norm (hi : Function.Injective tags) (x : States k l (2^j) (2^w)) :
    ‖column (p:=p) (m:=m) d D E tags tape c f x‖ = ‖x‖ := by sorry

def coordinate (hi : Function.Injective tags) :
    States k l (2^j) (2^w) →ₗᵢ[ℂ] Space n where
  toLinearMap := column (p:=p) (m:=m) d D E tags tape c f
  norm_map' := column_norm (p:=p) (m:=m) d D E tags tape c f hi

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Relative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Arbitrary norm, including a zero sector, and arbitrary reference.
The error is charged once after summing the mutually orthogonal
reference columns. No dimension factor enters the bound. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Circuit Bits Layout Space run dagger)
open Control (place)
open HaarLoops (States)
open PaddedPhysical (SetZero)
open ExteriorTint.Masked (branch_norm)
open ShuffleLift (slot slot_run)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {k l g r n m h : ℕ} {δ : ℝ}

theorem relative (S : Circuit n) (J : States k l g r →ₗᵢ[ℂ] Space n)
    (U : HaarTrace.Op (States k l g r))
    (ha : ∀ x : States k l g r, SetZero x → ‖x‖ = 1 → ‖run S (J x) - J (U x)‖ ≤ δ)
    (x : States k l g r) (hx : SetZero x) :
    ‖run S (J x) - J (U x)‖ ≤ δ * ‖J x‖ := by sorry

variable {I : Type} [Fintype I]

def stack (e : Layout m n h) (t : I → Bits h) (x : I → Space n) :=
  ∑ i, slot e (t i) (x i)

theorem reference (S : Circuit n) (e : Layout m n h) {t : I → Bits h}
    (ht : Function.Injective t) (x y : I → Space n)
    (hδ : 0 ≤ δ) (ha : ∀ i, ‖run S (x i) - y i‖ ≤ δ * ‖x i‖) :
    let X := stack e t x
    let Y := stack e t y
    ‖run (place e S) X - Y‖ ≤ δ * ‖X‖ ∧
    ‖run (dagger (place e S)) Y - X‖ ≤ δ * ‖X‖ := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Lineage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The alternating subspace is invariant along every true prefix,
including after removing the high-weight projection. The initial data
may be any input of the outer orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 1560
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops
open ExteriorHaar (W)
open ExteriorFlow (install actual_generator)
open ExteriorFlow.Program (prefixState grid_apply ready prefix_zero prefix_next discard)
open OriginalAlphabet.PulseAddress (total)
open scoped Classical ExteriorHaar
attribute [local instance 9000] HaarLoops.space_complete
variable {k l g r : ℕ}

theorem prefix_alternating (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (L : ℕ) (y u : ℝ)
    (i : ℕ) (hi : i ≤ total L) (j : Fin D.n) :
    Alternating (prefixState hg dual L y u (ready dual D ψ) i j) := by sorry

theorem prefix_good (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (L : ℕ) (y u : ℝ)
    (i : ℕ) (hi : i < total L) (j : Fin D.n) (q : HaarDynamics.PulseChoice) :
    let x := prefixState hg dual L y u (ready dual D ψ) i j
    Alternating (x - discard k l r hg dual L q x) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Widen Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All extra clock bits are uncomputed. The second error is only
the change in target time at the shorter, user-supplied clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 255000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Space Circuit run run_append run_dagger clean)
open ElementaryFixed (W val quant)
open ShuffleLift (slot_run)
open SmallUniform (widen widen_run)
open QueryPhysical (Sections Supported digital pulse roundoff rounding)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth native_norm)
open PulseSlot.Variable.Physical.Digit.Unified (state_difference)
open PulseCompact (defect)
open ExteriorJoin (SwapAction)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {p q m n K b : ℕ} {v : Sections p K b} {w : W p}
  {F : Circuit n} {δ : ℝ}

theorem widen_defect (h : m ≤ n) (F : Circuit n) (x y : Space m) :
    ‖Model.run (widen (Nat.le_add_left n m) F) (clean m n x) - clean m n y‖ =
    ‖defect F h x y‖ := by sorry

theorem insert_defect (h : nativeWidth q K b ≤ n) (F : Circuit n) (hv : On w v) :
    ‖defect (useWide p q K b F) (Nat.le_add_right _ (2*q+4+n))
      (nativeState v) (nativeState (pulse b digital v))‖ =
    ‖defect F h (nativeState (liftAt q w v))
      (nativeState (pulse b (fun _ => val w) (liftAt q w v)))‖ := by sorry

theorem exchange (hp : p ≤ q) (hb : 0 < b) (h : SwapAction F q K b δ) :
    SwapAction (useWide p q K b F) p K b (δ + roundoff p K b b) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Exterior Flow Widen Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete unconditional implementation of the exchange instructions
at exactly the clock convention used by the reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 255000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Circuit)
open EffectiveLibraryBits EffectiveLibraryTime Computability
open OriginalAlphabet.GridPrinter (fmul)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open QueryPhysical (roundoff)
open ExteriorJoin (SwapAction)
open ExteriorMask (Family supply_paid relax)
variable {b t c p : ℕ}

theorem rounding_budget (hprec : 16*t ≤ p) (hb : 1 ≤ b) (ht : 1 ≤ t) (he : (b:ℝ) ≤ Real.exp t) :
    Real.exp (-((2*t:ℕ):ℝ)) + roundoff p (b^2) b b ≤ Real.exp (-(t:ℝ)) := by sorry

def issue (V : Family) (c b t p : ℕ) : Σ n, Circuit n :=
  let S := V b (2*t)
  ⟨space p (c*(2*t)) (b^2) b S.1, useWide p (c*(2*t)) (b^2) b S.2⟩

def supplier (V : Family) (c : ℕ) (z : ℕ) : Σ n, Circuit n :=
  issue V c (Nat.unpair z).1 (Nat.unpair z).2 (32*(Nat.unpair z).2)

theorem issue_print {V : Family} {B T P : ℕ → ℕ}
    (hV : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) (c : ℕ)
    (hb : Fast B) (ht : Fast T) (hp : Fast P) :
    Generated (fun z => issue V c (B z) (T z) (P z)) := by sorry

theorem supplier_print {V : Family}
    (hV : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) (c : ℕ) :
    Generated (supplier V c) := by sorry

theorem issue_action {V : Family} (hb : 1 ≤ b) (ht : 1 ≤ t) (he : (b:ℝ) ≤ Real.exp t)
    (hp : 16*t ≤ p) (hu : p ≤ c*(2*t))
    (h : SwapAction (V b (2*t)).2 (c*(2*t)) (b^2) b (Real.exp (-((2*t:ℕ):ℝ)))) :
    SwapAction (issue V c b t p).2 p (b^2) b (Real.exp (-(t:ℝ))) := by sorry

theorem supply :
    ∃ D : ℕ → Σ n, Circuit n, Generated D ∧
      ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → (b:ℝ) ≤ Real.exp t →
        SwapAction (D (Nat.pair b t)).2 (32*t) (b^2) b (Real.exp (-(t:ℝ))) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Recursive Compiler Market Clip Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reindex an unconditional swap supplier on the binary input. Unused requests are mapped to dimension one, so even their allocated space satisfies the polynomial bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4100
noncomputable section
namespace FourierSchur.RecursiveCompiler.CompactSwap
open Model SmallUniform EffectiveLibraryBits
open ExteriorMask (Family supply_paid)
open ExteriorFlow.Exchange.Pad (issue issue_print issue_action)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (SwapAction)
open scoped Classical
variable {b t c s e : ℕ} {V : Family}

def clip (b t : ℕ) := if Nat.clog 2 b ≤ 2*t then b else 1

theorem clip_fast : Fast (fun z : ℕ => clip z.unpair.1 z.unpair.2) := by sorry

theorem clip_eq (h : (b:ℝ) ≤ Real.exp t) : clip b t = b := by sorry

theorem clip_bounds (hb : 1≤b) : 1≤clip b t ∧ clip b t ≤ b ∧ Nat.clog 2 (clip b t) ≤ 2*t := by sorry

theorem upper (h : Nat.clog 2 b ≤ 2*t) : (b:ℝ) ≤ Real.exp (2*((2*t:ℕ):ℝ)) := by sorry

def gate (V : Family) (c z : ℕ) : Σ n, Circuit n :=
  issue V c (clip z.unpair.1 z.unpair.2) z.unpair.2 (32*z.unpair.2)

theorem printed (h : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) :
    Generated (gate V c) := by sorry

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Recursive Compiler Market Gate Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A quadratic width bound on the very circuit that supplies the required retained-time action. The bound also covers unused machine inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4100
noncomputable section
namespace FourierSchur.RecursiveCompiler.CompactSwap
open Model SmallUniform EffectiveLibraryBits
open ExteriorMask (Family supply_paid)
open ExteriorFlow.Exchange.Pad (issue issue_print issue_action)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (SwapAction)
open scoped Classical
variable {b t c s e : ℕ} {V : Family}

def tariff (c s e : ℕ) : Polynomial ℕ :=
  100*Polynomial.X + 4*Polynomial.C c*Polynomial.X + (Polynomial.C s*(2*Polynomial.X))^e

theorem tariff_eval : (tariff c s e).eval t =
    100*t+4*c*t+(s*(2*t))^e := by sorry

theorem storage (hb : 1≤b) (ht : 1≤t) (h : Nat.clog 2 b ≤ 2*t)
    (hv : (V b (2*t)).1 ≤ b^2*(s*(2*t))^e) :
    (issue V c b t (32*t)).1 ≤ b^2*(tariff c s e).eval t := by sorry

theorem device :
    ∃ (D : ℕ → Σ n, Circuit n) (P : Polynomial ℕ), Generated D ∧
      (∀ b t : ℕ, 1≤b → 1≤t → (D (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
      ∀ b t : ℕ, 1≤b → 1≤t → (b:ℝ)≤Real.exp t →
        SwapAction (D (Nat.pair b t)).2 (32*t) (b^2) b (Real.exp (-(t:ℝ))) := by sorry

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Exterior Flow Quota
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same exchange printer is used for all binary keys. The space
envelope is valid for arbitrary positive keys, including keys where
accuracy is not required. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit dagger)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)

def Book (τ : ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ) (P : Polynomial ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
    0 < C ∧ Fast w ∧ (∀ z, 1 ≤ w z) ∧
    Uniform parameters w D ∧ Uniform parameters w (fun z => dagger (D z)) ∧
    MainSwap.Whole τ C d D ∧
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t → w (Nat.pair b t) ≤ b^2 * P.eval t

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Exterior Flow Clocked Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Global ordinary fee and quadratic book, including a physical
preparation and erasure of the complete bank. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model QueryPhysical
open DigitalPulse.Edge.Guard (Trace)
open OriginalAlphabet.PulseAddress (total accuracy slope)
open OriginalAlphabet.PulseAddress.Bank.All
open PulseSlot.Visit (parts_weight)
variable {A C R B a : ℝ} {dual : Bool} {x p b m h K c j q w t : ℕ}
variable {W : ℕ → ℕ} {D : ∀ z, Circuit (W z)}

def bankExponent (A C R B a : ℝ) (dual : Bool) :=
  4*((OriginalAlphabet.PulseAddress.Bank.All.rate A C+3)*(OriginalAlphabet.PulseAddress.slope B a+2)) + (power R a dual+2)

def clockedExponent (A C R B a : ℝ) (dual : Bool) (c : ℕ) :=
  max (roundsExponent (accuracy B a) a + c) (bankExponent A C R B a dual) + 1

theorem bank_bound (A C R B a : ℝ) (dual : Bool) (hL : 240 ≤ L x) (hk : 1 ≤ K) :
    4*price A C R B a dual x ≤ K * L x ^ bankExponent A C R B a dual := by sorry

theorem clocked_bill (r : ℕ) (hL : 240 ≤ L x) (hk : 1 ≤ K)
    (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (Q : Circuit (width A C R B a dual x))
    (hq : Q.length + (dagger Q).length ≤ 4*price A C R B a dual x)
    (U : ℕ → Circuit (2*p+4+b+m))
    (ht : 1 ≤ t) (hw : 1 ≤ w) (he : (w:ℝ) ≤ Real.exp t)
    (hs : ∀ i < total (L x), Trace (D (Nat.pair w t)) (U i) j ∨
      Trace (dagger (D (Nat.pair w t))) (U i) j)
    (hu : ∀ i < total (L x), (U i).length ≤ q+j*(D (Nat.pair w t)).length)
    (hcost : q+2*(2*p+4) ≤ K*(L x)^c) (harea : j*w^2 ≤ K*(L x)^c) :
    let S := clocked (B:=B) i u Q p b m h U
    let J := pulses (accuracy B a) a (L x)*j
    let bill := List.replicate J w
    let budget := K*(L x)^clockedExponent A C R B a dual c
    squares bill ≤ budget ∧ (∀ v ∈ bill, v = w) ∧
      ∃ fee ≤ budget, Billed (MainSwap.library D t r) S fee bill ∧
        Billed (MainSwap.library D t r) (dagger S) fee bill ∧
        S.length = fee+J*(D (Nat.pair w t)).length := by sorry

end FourierSchur.ExteriorFlow.Program

end
end
