import FourierSchur.CollectiveSwaps.Outer
import FourierSchur.CollectiveSwaps.WideCeiling
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.Recursion.RecursiveTransformIntervals
import FourierSchur.PulseCircuits.RegisterLoadingCut
import FourierSchur.PulseCircuits.RegisterLoadingFrontTM
import FourierSchur.CollectiveSwaps.WideStamp
import FourierSchur.ExteriorPowers.ExteriorDualWoven
import FourierSchur.PulseGeneration.Flag
import FourierSchur.ExteriorPowers.ExteriorTintPlace
import FourierSchur.ExteriorPowers.ExteriorJoinJoint
import FourierSchur.Interactions.CollectiveSimulation
import FourierSchur.CollectiveSwaps.One
import FourierSchur.ExteriorPowers.ExteriorFlowFixed

-- Main Swap Wide Output
section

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
    Enough V₀ lib t K v r (fun _ _ => True) := by
  intro L hL hK _ _
  obtain ⟨s,h⟩ := h L hL hK
  exact ⟨fun _ _ a b c d _ => s _ _ a b c d,h⟩

variable {ok : ℕ → ℝ → Prop}

theorem supplied {L d m W A : ℕ} {p : RecursionNode.Deck} {lib : Library}
    (ready : ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
      (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) → max 1 ((M:ℝ)/D) ≤ radius m W →
      ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ Pool V₀ lib (L^2) M D G δ) (ha : 0 < (A:ℝ))
    (tree : RecursionNode.Tree L d m W (A:ℝ) p) (hu : RecursionNodePrint.usable L m W)
    (he : (m:ℝ) ≤ Real.exp L) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ)) :
    ∀ z ∈ RowCircuitGenerator.tape L d m W A, Ready V₀ lib t L z := by
  intro z hz
  obtain ⟨hl,hw,hw',hm⟩ := (RecursionNodePrint.usable_iff ..).mp hu
  have hr : RowCircuitGenerator.restore L z ∈ p.requests := by
    rw [← RowCircuitGenerator.tape_eq tree hu]
    exact List.mem_map.mpr ⟨z,hz,rfl⟩
  obtain ⟨_,_,_,_,valid,_⟩ := tape_clock tree rfl hu he hL z hz
  obtain ⟨_,hM,_,_,harea,_,_,_,_,hexp,_⟩ := valid
  have hm' := (Nat.cast_le.mpr (RecursionNode.all_valid hl tree hw hw' hm he _ hr).1).trans he
  exact ready _ _ hM hm' harea hexp ((basis_geometry tree hw hw' hm he ha hL).2 _ hr)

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
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by
  obtain ⟨c,build⟩ := tree false
  refine ⟨c,?_⟩
  intro x hx hxok L P H V D
  obtain ⟨ht,hl,_⟩ := ticks_bounds K hx
  obtain ⟨hw,hw',heq,_⟩ := cap hx
  obtain ⟨he,he'⟩ := RowCircuitGenerator.precision hx
  obtain ⟨hu,hx',hh,hδ,hN⟩ := capacity K hx
  have h₀ : 1000 ≤ clock K x := by unfold clock; omega
  obtain ⟨_,_,hd,hm,_,_⟩ := RecursionNode.internal_precision ht (hw.trans hw') he he' hl
  obtain ⟨p,hp,_⟩ := RecursionNode.at_precision ht hw hw' he he' hl
  have hp' : RecursionNode.Tree L (depth K x) x.1 (width x) ((1:ℕ):ℝ) p := by
    simpa only [L,clock,depth,Nat.cast_one] using hp
  have hh' : 1000+64*(((1:ℕ):ℝ)+7*(depth K x:ℝ)) ≤ (L:ℝ) := by simpa only [Nat.cast_one] using hh
  have hKL : K ≤ L := by unfold L clock RowCircuitGenerator.ticks; omega
  obtain ⟨ready,hw₁⟩ := source L h₀ hKL _ hxok
  have hs := supplied ready (by norm_num) hp' hu hx' hh'
  have hp₁ : 1 ≤ P := Nat.one_le_pow e _ (Nat.one_le_pow 2 L (by unfold L; omega))
  have hw₂ := lift_dimension (n:=x.1) (W:=width x) (v:=v) (K:=(L:ℝ)^r)
    (w:=charges v ((L:ℝ)^r)) hp₁ hv (by positivity) (fun _ => le_rfl)
  have htape := tape_clock hp' (A:=1) rfl hu hx' hh'
  choose! ts hts using (fun z hz => serve layer hN (htape z hz) (hs z hz))
  obtain ⟨hf,hg,hr⟩ := build (ts:=stamp L) (e:=e) (lib:=Lock T) hu hx' hd hh'
    (fun z hz => lock_shift (hts z hz)) (RowEncoding.Driver.inventory_sound L (depth K x) x.1 (width x) 1)
    (fun _ h => h)
  rw [plain_level] at hf
  have hi := hg.perm
  rw [allLogs,all_stamps] at hi
  have hbudget : 2*RecursionNode.treeRate L c (P:ℝ)*x.1 ≤ count L x.1 e c :=
    mul_le_mul_of_nonneg_right (treeRate_le h₀ c (by positivity)) (by positivity)
  have herr : Real.exp (-((1:ℕ):ℝ)*L) ≤ eps x := by simpa only [Nat.cast_one] using hδ
  obtain ⟨a,u,k,hk,hb,hbi,_,act⟩ := both (upgrade hf hbudget herr)
  obtain ⟨j,s,hj,hperm,bill⟩ := release_tape hb hi hts
  have ln := locked_length hb
  rw [(hi.map (fun z => (T z.unpair.1).2.length)).sum_eq] at ln
  obtain ⟨vol,rad⟩ := basis_geometry hp' hw hw' hm hx' (by norm_num) hh'
  rw [← RowCircuitGenerator.tape_eq hp' hu] at vol rad
  have jmax : j ≤ k+V := hj.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ vol) k)
  have hvol : Bounded V (Recursion.radius x.1 (width x)*P) s :=
    bound_logs (fun f => (hperm.map f).sum_eq) hts vol rad
  have hH : 0 ≤ H := by
    have := Recursion.radius_nonneg x.1 (width x)
    unfold H scaling
    positivity
  have fee := (hw₁.extend.billed bill).trans
    (add_le_add (show (j:ℝ) ≤ (k:ℝ)+V by exact_mod_cast jmax)
      ((bound_dimension s hvol.2 hw₂).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hvol.1) hH)))
  unfold D
  rw [← task_cap hx]
  simp only [RowEncoding.names,RowEncoding.script,RowEncoding.Driver.output,entries,markers,heq]
  refine ⟨ts,a,u,k,j,s,hts,hi,hr,hb,?_,ln,hperm,hvol,bill,bill.dagger,hk,jmax,?_,act⟩
  · rw [hr] at hbi
    exact hbi
  · linarith only [fee,hk]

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
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by
  obtain ⟨c,run'⟩ := issued layer hv source
  let d := c+7+2*e*(1+⌈v⌉₊)+r+1
  have hd : 0 < d := by unfold d; omega
  refine ⟨factor K ^ d,d,pow_pos (factor_pos K) _,Nat.cast_pos.mpr hd,?_⟩
  intro x hx hxok L D
  obtain ⟨ts,a,u,k,j,s,ha,hp,hr,hb,_,he,hs,hv',hc,_,_,_,hcost,act⟩ := run' hx hxok
  let p := padding (RowEncoding.fits hx a) x.1
  have len : p.length = 2*x.1 := padding_size _ _
  have pay {lib : Library} {t : ℕ} {l : List ℕ} (h : Billed lib u t l) :
      Billed lib (p++u) (2*x.1+t) l := by
    rw [← len]
    exact (Billed.gates p).seq h
  refine ⟨ts,a,p++u,k,j,s,ha,hp,hr,pay hb,?_,?_,hs,hv',pay hc,(pay hc).dagger,?_,?_,?_⟩
  · rw [← hr]
    exact (pay hb).dagger
  · rw [List.length_append,len,he,marker_length K T hx]
    omega
  · rw [(cap hx).2.2.1,List.length_append,len]
    omega
  · rw [List.length_append,len,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact (add_le_add le_rfl hcost).trans (target K c e r hv hx)
  · have h : run (p++u) = run u := no_effect (RowEncoding.fits hx a) x.1 u
    rw [run_dagger,h,← run_dagger]
    exact act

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
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by
  obtain ⟨N,e,T,fast,bound,h⟩ := binary_width V₀ ht
  have h' : Layer V₀ T t (max N K) e := fun L hl => h L ((le_max_left N K).trans hl)
  have hs : Source V₀ lib t (max N K) v r :=
    fun L hl hk => source L hl ((le_max_right N K).trans hk)
  obtain ⟨J,c,hJ,hc,hu⟩ := transform h' hv hs.enough
  exact ⟨max N K,e,T,J,c,hJ,hc,le_max_right _ _,h',fast,bound,fun x hx => hu x hx trivial⟩

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Raw Intervals
section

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
    Extended (Lock T) n b U := by
  induction h with
  | seed hh =>
    cases hh
    unfold interpret
    dsimp only
    unfold inModel
    split
    · rw [Order.circuit,← Order.placed]
      exact .layout _ (.seed (.print _))
    · exact .seed (.print _)
  | inverse _ ih => exact .inverse ih
  | conjugate _ ih => exact .conjugate ih
  | layout e _ ih => exact .layout e ih

theorem raw (h : Billed (Extended (Lock (interpret T))) U g xs) :
    Billed (Extended (Lock T)) U g xs := by
  induction h with
  | gates => exact .gates _
  | call h => exact .call (original h)
  | seq _ _ ih hh => exact ih.seq hh

theorem volume_eq (T : Machine) (K : ℕ) (x : Instance) (rev : Bool) :
    ((RowEncoding.names K x rev).map (fun z => (T z.unpair.1).2.length)).sum = volume T K rev x := by
  rw [← RecursiveTransform.labels,List.map_map,volume]
  apply congrArg List.sum
  refine List.map_congr_left ?_
  intro a ha
  exact congrArg (fun i : ℕ => (T i).2.length) (RecursiveTransform.synchronized K x rev a ha)

def Aligned (T : Machine) (K : ℕ) (x : Instance) (rev : Bool)
    (U : Circuit n) (g : ℕ) :=
  U.length = g + volume T K rev x ∧
  ∃ (zs : List (Interval T n)) (v : Circuit n),
    Interval.realizes zs v U g (schedule K x rev)

theorem aligned (rev : Bool)
    (h : Billed (Extended (Lock (interpret T))) U g (RowEncoding.names K x rev)) :
    Aligned T K x rev U g := by
  have hb := raw h
  refine ⟨?_,Interval.align rev hb⟩
  exact (RowEncoding.locked_length hb).trans (congrArg (g+·) (volume_eq T K x rev))

end FourierSchur.MainSwap.RawCalls

end
end

-- Main Swap Wide Prepare
section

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
    Slot v lib (slotBits N) u j D H δ := by
  obtain ⟨⟨g,hg,l,hf,hr,hs,hℓ⟩,s,h⟩ := h
  have h₁ := Nat.mul_le_mul_left u hh
  exact ⟨hw,⟨g,hg.trans h₁,l,hf,hr,hs.trans h₁,fun a ha =>
    (hℓ a ha).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh)
      (le_max_of_le_left zero_le_one))⟩,h.2.2⟩

def bitFactor : ℕ := slotBits 1

theorem scaled_bits (N : ℕ) : slotBits N = bitFactor*N := by
  unfold bitFactor slotBits QueryPulseThreshold.callBits QueryPulseThreshold.bits QueryPrecision.bits
  rw [Nat.mul_one]

def minimum := max bitFactor (threshold ((1:ℝ)+4+6) 1 10)

theorem prepare (hN : minimum ≤ N) (hn : 1 ≤ N) (ht : 2 ≤ t)
    (hg : G ≤ N^t) (hδ : 0 ≤ δ)
    (hε : δ ≤ Real.exp (-QueryPulseThreshold.callExponent ((1:ℝ)+4+6) 1 10 * N))
    (h : ∀ u j : ℕ, 0 < u → u ≤ M → 0 < j → j ≤ D →
      Port lib (V (printSlotKey N D u j)) N u j D G δ) :
    Pool V lib N M D (N^t) δ := by
  have hl : 1 ≤ N^t := Nat.one_le_pow t N hn
  have hb : slotBits N ≤ N^t := by
    rw [scaled_bits]
    exact (Nat.mul_le_mul_right N ((le_max_left _ _).trans hN)).trans
      ((Nat.pow_two N).symm.trans_le (Nat.pow_le_pow_right hn ht))
  refine ⟨(le_max_right _ _).trans hN,hl,hb,hδ,hε,?_,?_⟩
  · intro u j hu hu' hj hj'
    refine (h _ _ hu hu' hj hj').grow
      (hg.trans (Nat.le_mul_of_pos_right _ (by omega))) ?_
    exact (extra_ge V N hu' hj').trans ((Nat.le_succ _).trans
      ((Nat.le_mul_of_pos_left _ hl).trans (Nat.le_mul_of_pos_left _ hu)))
  intro u j hu hu' hj hj'
  obtain ⟨⟨g,hg',l,hf,_,hs,hℓ⟩,_⟩ := h _ _ hu hu' hj hj'
  have h₁ := Nat.mul_le_mul_left u hg
  exact ⟨g,hg'.trans h₁,l,hs.trans h₁,hf,fun a ha =>
    (hℓ a ha).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg)
      (le_max_of_le_left zero_le_one))⟩

def Available (V : Machine) (lib : Library) (t L : ℕ) :=
  ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
  ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ 0 ≤ δ ∧ δ ≤ RecursionNode.digitalTolerance L ∧
    ∀ u j : ℕ, 0 < u → u ≤ M → 0 < j → j ≤ D →
      Port lib (V (printSlotKey (L^2) D u j)) (L^2) u j D G δ

theorem Available.cabinet (h : Available V lib t L)
    (ht : 2 ≤ t) (hl : 1 ≤ L) (hL : minimum ≤ L) :
    Cabinet V lib t L := by
  intro m d hm he ha hd
  obtain ⟨G,δ,hg,hδ,hε,hf⟩ := h m d hm he ha hd
  exact ⟨(L^2)^t,δ,le_rfl,prepare (hL.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L))
    (Nat.one_le_pow _ _ hl) ht hg hδ hε hf⟩

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Raw Schedules
section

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
    Described T K rev F := by
  obtain ⟨S,he,hs⟩ := RecursiveTransform.printed K rev h
  refine ⟨S,he,hs.reindex id X ?_⟩
  intro q
  simp only [id,eval_X,RecursiveTransform.fee,cost,charge]
  cases hv : valid q.1 with
  | false =>
    simp [volume,RecursiveTransform.schedule,RecursiveTransform.invalid K hv,natural,hv]
  | true =>
    obtain ⟨k,hk,_⟩ := ha q.1 hv
    rw [hk,natural,if_pos hv]
    omega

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

theorem sheets {T : Machine} (h : InteractionLayerNext.Printed T) (K : ℕ) : Sheets T K :=
  fun rev => RecursiveTransform.printed K rev h

end FourierSchur.MainSwap.RawCalls

end
end

-- Main Swap Load One
section

/-! One clock tick per digit. This version only needs a bound on the
actual alphabet attached to the lane. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RegisterLoading.Device
open Model InteractionLayerNext CircuitPrinter InteractionLayerGeneral

theorem normal : Loader (loader 1) 40 minimum := by
  intro N hn M d w D a b hd hm _ _ _ hN hM hD
  have hl : RegisterBus.Schedule.least ≤ N := hN
  have hh : 4 ≤ N := (le_max_left _ _).trans hn
  have h : Guard.Scale M d (Slot.bits N) N := by
    refine ⟨hh,hm,Guard.radix hh hM,Guard.radix hh hD,?_⟩
    rw [Slot.bits_linear,pow_two]
    exact Nat.mul_le_mul_right _ ((le_max_right _ _).trans hn)
  have ht := turns (w:=w) (D:=D) (a:=a) (b:=b) 1 hl hm (by omega : 1 ≤ d)
  have hs := splits (w:=w) (D:=D) (a:=a) (b:=b) 1 hl hm hd
  rw [one_mul] at ht hs
  refine ⟨?_,ht.lift,hs.lift (by omega)⟩
  intro i j r c s
  have hb := charged (w:=w) (D:=D) (a:=a) (b:=b) 1 i j r c s hl hm (by omega : 0 < d)
  rw [one_mul] at hb
  exact ⟨hb.1.trans (unit_price h hd s),hb.2.trans (unit_price h hd s)⟩

end FourierSchur.RegisterLoading.Device

end
end

-- Exterior Tint Scale
section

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
    (x y : W k l (2^j) (2^w)) : shell c f (x+y) = shell c f x + shell c f y := by
  simp only [shell,registerPair,PiLp.add_apply,Submodule.coe_add,add_smul,
    Finset.sum_add_distrib,map_add]

theorem shell_smul (c : Frame j w K k) (f : Frame j w K l)
    (t : ℂ) (x : W k l (2^j) (2^w)) : shell c f (t • x) = t • shell c f x := by
  simp only [shell,registerPair,PiLp.smul_apply,Submodule.coe_smul,smul_eq_mul,mul_smul,
    ← Finset.smul_sum,map_smul]

theorem seed_add (d : Bool) (D : Haar.Design (g*r)) (x y : States k l g r) (i : Fin D.n) :
    seed d D (x+y) i = seed d D x i + seed d D y i := by
  unfold seed retained
  rw [smul_add,map_add]
  apply PiLp.ext
  intro z
  rw [PiLp.add_apply]
  exact smul_add _ _ _

theorem seed_smul (d : Bool) (D : Haar.Design (g*r)) (t : ℂ)
    (x : States k l g r) (i : Fin D.n) : seed d D (t • x) i = t • seed d D x i := by
  unfold seed retained
  rw [smul_comm _ t,map_smul]
  apply PiLp.ext
  intro z
  rw [PiLp.smul_apply]
  exact smul_comm _ _ _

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
    (hx : ‖x‖ = 1) : ‖column (p:=p) (m:=m) d D E tags tape c f x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  change ‖encoded (p:=p) (m:=m) d D E tags tape (shell c f) x‖^2 = _
  rw [encoded,bundle,branch_norm E hi,one_pow]
  simp only [physical,LinearIsometry.norm_map,shell_norm]
  exact seed_energy D d x hx

theorem column_norm (hi : Function.Injective tags) (x : States k l (2^j) (2^w)) :
    ‖column (p:=p) (m:=m) d D E tags tape c f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx,map_zero,norm_zero,norm_zero]
  have hp := norm_pos_iff.mpr hx
  have hn : ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hp.ne']
  have he := column_unit (p:=p) (m:=m) d D E tags tape c f hi _ hn
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm] at he
  exact mul_left_cancel₀ (inv_ne_zero hp.ne') (he.trans (inv_mul_cancel₀ hp.ne').symm)

def coordinate (hi : Function.Injective tags) :
    States k l (2^j) (2^w) →ₗᵢ[ℂ] Space n where
  toLinearMap := column (p:=p) (m:=m) d D E tags tape c f
  norm_map' := column_norm (p:=p) (m:=m) d D E tags tape c f hi

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Relative
section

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
    ‖run S (J x) - J (U x)‖ ≤ δ * ‖J x‖ := by
  by_cases hz : x = 0
  · simp only [hz,map_zero,sub_zero,norm_zero,mul_zero,le_refl]
  have hp := norm_pos_iff.mpr hz
  have hn : ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hp.ne']
  have he := ha _ (hx.smul ((‖x‖ : ℂ)⁻¹)) hn
  rw [map_smul,map_smul,map_smul,map_smul,← smul_sub,norm_smul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_le_iff₀ hp] at he
  rw [LinearIsometry.norm_map,mul_comm δ]
  exact he

variable {I : Type} [Fintype I]

def stack (e : Layout m n h) (t : I → Bits h) (x : I → Space n) :=
  ∑ i, slot e (t i) (x i)

theorem reference (S : Circuit n) (e : Layout m n h) {t : I → Bits h}
    (ht : Function.Injective t) (x y : I → Space n)
    (hδ : 0 ≤ δ) (ha : ∀ i, ‖run S (x i) - y i‖ ≤ δ * ‖x i‖) :
    let X := stack e t x
    let Y := stack e t y
    ‖run (place e S) X - Y‖ ≤ δ * ‖X‖ ∧
    ‖run (dagger (place e S)) Y - X‖ ≤ δ * ‖X‖ := by
  intro X Y
  rw [reverse_defect,and_self]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
  have hh : run (place e S) X - Y = ∑ i, slot e (t i) (run S (x i) - y i) := by
    simp only [X,Y,stack,map_sum,slot_run,map_sub,Finset.sum_sub_distrib]
  rw [hh,branch_norm e ht,mul_pow]
  unfold X stack
  rw [branch_norm e ht,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha i) 2

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Lineage
section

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
    Alternating (prefixState hg dual L y u (ready dual D ψ) i j) := by
  induction i with
  | zero =>
    rw [prefix_zero]
    exact seed_alternating dual D ψ j
  | succ i ih =>
    rw [prefix_next hg dual L y u _ i hi,grid_apply,← actual_generator k l r hg]
    exact (ih (Nat.le_of_succ_le hi)).pulse hg dual _ _

theorem prefix_good (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (L : ℕ) (y u : ℝ)
    (i : ℕ) (hi : i < total L) (j : Fin D.n) (q : HaarDynamics.PulseChoice) :
    let x := prefixState hg dual L y u (ready dual D ψ) i j
    Alternating (x - discard k l r hg dual L q x) := by
  exact (prefix_alternating hg dual D ψ L y u i hi.le j).good hg dual
    (ExteriorFlow.Program.choice q) L (HaarTail.capacity r L PaddedPhysical.countPower)
    ((L:ℝ)^HaarFinalParam.degree PaddedPhysical.countPower)

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Widen Error
section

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
    ‖defect F h x y‖ := by
  let e := Nat.le_add_left n m
  rw [← ReachPad_add,← ReachPad_comp h e,← ReachPad_comp h e,widen_run,
    ← map_sub,LinearIsometry.norm_map]
  rfl

theorem insert_defect (h : nativeWidth q K b ≤ n) (F : Circuit n) (hv : On w v) :
    ‖defect (useWide p q K b F) (Nat.le_add_right _ (2*q+4+n))
      (nativeState v) (nativeState (pulse b digital v))‖ =
    ‖defect F h (nativeState (liftAt q w v))
      (nativeState (pulse b (fun _ => val w) (liftAt q w v)))‖ := by
  unfold defect
  rewrite [← lift_step,useWide]
  erw [ReachPad_add,run_append,run_append,run_dagger,
    ← (Model.run (front p q K b n)).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    insert q n hv,insert q n hv.evolve,slot_run,← map_sub,
    (ShuffleLift.slot (lines p q K b n) (BitCircuit.code w)).norm_map]
  exact widen_defect h F _ _

theorem exchange (hp : p ≤ q) (hb : 0 < b) (h : SwapAction F q K b δ) :
    SwapAction (useWide p q K b F) p K b (δ + roundoff p K b b) := by
  obtain ⟨hsize,h⟩ := h
  refine ⟨Nat.le_add_right _ (2*q+4+n),?_⟩
  intro v t hv hc ht
  have hon : On (quant p t) v := fun c h => (hc c h).2
  have hs (c) (h : v c ≠ 0) := (hc c h).1
  by_cases he : ∃ c, v c ≠ 0
  · obtain ⟨c,he⟩ := he
    have ht' : |val (quant p t)| ≤ 1 := by rw [hon c he]; exact (hv c he).1
    have hw := h _ _ (lift_supported hp (quant p t) hv) (lift_clock hp hs) ht'
    rw [add_mul]
    refine (PulseSlot.defect_shift _ _ _ (nativeState (pulse b digital v)) _).trans
      (add_le_add ?_ ?_)
    · rw [insert_defect hsize F hon]
      rw [same_norm q hon] at hw
      exact hw
    · rw [state_difference,native_norm]
      exact rounding hb _ v (fun d h => ⟨ht,hon d h⟩)
  · have hz (c) : v c = 0 := by by_contra h; exact he ⟨c,h⟩
    simp [nativeState,defect,pulse,hz]

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Exterior Flow Widen Supply
section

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
    Real.exp (-((2*t:ℕ):ℝ)) + roundoff p (b^2) b b ≤ Real.exp (-(t:ℝ)) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp : ((2:ℝ)^p)⁻¹ ≤ Real.exp (-8*t) := by
    refine le_trans ?_ (QueryPrecision.precision 8 t)
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    exact (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2
      (show ⌈(8:ℝ)⌉₊ ≤ 8 from Nat.ceil_le.mpr (by norm_num)))).trans hprec
  have hz : ((b:ℝ)*((b^2:ℕ):ℝ))^2 ≤ Real.exp (6*t) := by
    rw [Nat.cast_pow,show ((b:ℝ)*b^2)^2 = (b:ℝ)^6 by ring]
    refine (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ b) he 6).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  push_cast
  have hu : roundoff p (b^2) b b ≤ Real.exp (-(2*t)) := by
    unfold roundoff
    refine (div_le_self (by positivity) hb').trans
      ((mul_le_mul hp hz (by positivity) (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  refine (add_le_add le_rfl hu).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ Real.exp t by linarith [Real.add_one_le_exp (t:ℝ)])
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

def issue (V : Family) (c b t p : ℕ) : Σ n, Circuit n :=
  let S := V b (2*t)
  ⟨space p (c*(2*t)) (b^2) b S.1, useWide p (c*(2*t)) (b^2) b S.2⟩

def supplier (V : Family) (c : ℕ) (z : ℕ) : Σ n, Circuit n :=
  issue V c (Nat.unpair z).1 (Nat.unpair z).2 (32*(Nat.unpair z).2)

theorem issue_print {V : Family} {B T P : ℕ → ℕ}
    (hV : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) (c : ℕ)
    (hb : Fast B) (ht : Fast T) (hp : Fast P) :
    Generated (fun z => issue V c (B z) (T z) (P z)) := by
  have hs := fmul (fast_const 2) ht
  have hw := hV _ _ hb hs
  have hk : Fast (fun z => B z^2) := by
    simp only [sq]
    exact fmul hb hb
  exact generated hp (fmul (fast_const c) hs) hk hb hw.1 hw.2.1

theorem supplier_print {V : Family}
    (hV : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) (c : ℕ) :
    Generated (supplier V c) :=
  issue_print hV c TMPair.unpair.fst TMPair.unpair.snd (fmul (fast_const 32) TMPair.unpair.snd)

theorem issue_action {V : Family} (hb : 1 ≤ b) (ht : 1 ≤ t) (he : (b:ℝ) ≤ Real.exp t)
    (hp : 16*t ≤ p) (hu : p ≤ c*(2*t))
    (h : SwapAction (V b (2*t)).2 (c*(2*t)) (b^2) b (Real.exp (-((2*t:ℕ):ℝ)))) :
    SwapAction (issue V c b t p).2 p (b^2) b (Real.exp (-(t:ℝ))) :=
  relax (exchange hu hb h) (rounding_budget hp hb ht he)

theorem supply :
    ∃ D : ℕ → Σ n, Circuit n, Generated D ∧
      ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → (b:ℝ) ≤ Real.exp t →
        SwapAction (D (Nat.pair b t)).2 (32*t) (b^2) b (Real.exp (-(t:ℝ))) := by
  obtain ⟨c,_,_,V,_,_,hc,_,hv,h⟩ := supply_paid
  refine ⟨supplier V c,supplier_print hv c,?_⟩
  intro b t hb ht he
  have hj : (b:ℝ) ≤ Real.exp (2*((2*t:ℕ):ℝ)) := by
    refine he.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    linarith [show (0:ℝ) ≤ t by positivity]
  have hp : 32*t ≤ c*(2*t) := Nat.mul_le_mul hc (by omega)
  have eq : supplier V c (Nat.pair b t) = issue V c b t (32*t) :=
    congrArg (fun z : ℕ × ℕ => issue V c z.1 z.2 (32*z.2)) (Nat.unpair_pair b t)
  rewrite [eq]
  have hz := (h b (2*t) (by omega) (by omega) hj).2.1
  with_reducible exact issue_action (V:=V) (p:=32*t) (c:=c) (b:=b) (by omega) ht he (by omega) hp hz

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Recursive Compiler Market Clip Device
section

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

theorem clip_fast : Fast (fun z : ℕ => clip z.unpair.1 z.unpair.2) := by
  have hx := index_fast.comp TMPair.unpair.fst
  have ht := nprod (fast_const 2) TMPair.unpair.snd
  have hc := EffectiveLibraryBinary.nat_le.comp (hx.pair ht)
  exact A2TM.choose hc TMPair.unpair.fst (fast_const 1)

theorem clip_eq (h : (b:ℝ) ≤ Real.exp t) : clip b t = b := by
  have hb : b ≤ 2^(2*t) := by exact_mod_cast h.trans (MainSwap.clock_bound t)
  exact if_pos (Nat.clog_le_of_le_pow hb)

theorem clip_bounds (hb : 1≤b) : 1≤clip b t ∧ clip b t ≤ b ∧ Nat.clog 2 (clip b t) ≤ 2*t := by
  unfold clip
  split
  · exact ⟨hb,le_rfl,by assumption⟩
  · exact ⟨le_rfl,hb,by simp⟩

theorem upper (h : Nat.clog 2 b ≤ 2*t) : (b:ℝ) ≤ Real.exp (2*((2*t:ℕ):ℝ)) := by
  have hm : (b:ℝ) ≤ (2:ℝ)^(2*t) := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1<2) b).trans
      (Nat.pow_le_pow_right (by decide) h)
  refine hm.trans ((pow_le_pow_left₀ (by norm_num) (show (2:ℝ)≤Real.exp 2 by
    linarith [Real.add_one_le_exp (2:ℝ)]) (2*t)).trans_eq ?_)
  rw [← Real.exp_nat_mul,mul_comm]

def gate (V : Family) (c z : ℕ) : Σ n, Circuit n :=
  issue V c (clip z.unpair.1 z.unpair.2) z.unpair.2 (32*z.unpair.2)

theorem printed (h : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) :
    Generated (gate V c) :=
  issue_print h c clip_fast TMPair.unpair.snd (nprod (fast_const 32) TMPair.unpair.snd)

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Recursive Compiler Market Gate Size
section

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
    100*t+4*c*t+(s*(2*t))^e := by
  simp only [tariff,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_C]

theorem storage (hb : 1≤b) (ht : 1≤t) (h : Nat.clog 2 b ≤ 2*t)
    (hv : (V b (2*t)).1 ≤ b^2*(s*(2*t))^e) :
    (issue V c b t (32*t)).1 ≤ b^2*(tariff c s e).eval t := by
  have h₂ : 1≤b^2 := one_le_pow₀ hb
  have h₃ : t≤b^2*t := Nat.le_mul_of_pos_left _ h₂
  have h₄ : b^2≤b^2*t := Nat.le_mul_of_pos_right _ ht
  have h₅ := Nat.mul_le_mul_left (b^2+b^2) h
  have h₆ := Nat.mul_le_mul_left c h₃
  rw [tariff_eval]
  change nativeWidth (32*t) (b^2) b + (2*(c*(2*t))+4+(V b (2*t)).1) ≤ _
  unfold nativeWidth
  linarith only [h₂,h₃,h₄,h₅,h₆,hv,ht]

theorem device :
    ∃ (D : ℕ → Σ n, Circuit n) (P : Polynomial ℕ), Generated D ∧
      (∀ b t : ℕ, 1≤b → 1≤t → (D (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
      ∀ b t : ℕ, 1≤b → 1≤t → (b:ℝ)≤Real.exp t →
        SwapAction (D (Nat.pair b t)).2 (32*t) (b^2) b (Real.exp (-(t:ℝ))) := by
  obtain ⟨c,s,e,V,G,R,hc,hs,hv,h⟩ := supply_paid
  have pair (b t : ℕ) : gate V c (Nat.pair b t) = issue V c (clip b t) t (32*t) :=
    congrArg (fun z : ℕ × ℕ => issue V c (clip z.1 z.2) z.2 (32*z.2)) (Nat.unpair_pair b t)
  refine ⟨gate V c,tariff c s e,printed hv,?_,?_⟩
  · intro b t hb ht
    obtain ⟨h₁,h₂,h₃⟩ := clip_bounds (t:=t) hb
    have hv' := (h (clip b t) (2*t) h₁ (by omega) (upper h₃)).1
    rewrite [pair]
    exact (storage (c:=c) (V:=V) (s:=s) (e:=e) h₁ ht h₃ hv').trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₂ 2))
  intro b t hb ht he
  have hj := upper (b:=b) (t:=t) (by
    have hu := (clip_bounds (t:=t) hb).2.2
    rwa [clip_eq he] at hu)
  have hw := (h b (2*t) hb (by omega) hj).2.1
  have hp : 32*t≤c*(2*t) := Nat.mul_le_mul hc (by omega)
  rewrite [pair,clip_eq he]
  exact issue_action (V:=V) (p:=32*t) (c:=c) hb ht he (by omega) hp hw

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Exterior Flow Quota
section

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
    4*price A C R B a dual x ≤ K * L x ^ bankExponent A C R B a dual := by
  unfold bankExponent
  rw [pow_add]
  unfold price
  rw [← Nat.mul_assoc]
  have hs (n : ℕ) : n ≤ L x ^ n :=
    (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_left (by omega) n)
  exact (Nat.mul_le_mul_right _ (hs _)).trans (Nat.le_mul_of_pos_left _ hk)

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
        S.length = fee+J*(D (Nat.pair w t)).length := by
  intro S J bill budget
  let L₀ := L x
  let e := max (roundsExponent (accuracy B a) a + c) (bankExponent A C R B a dual)
  let layout := Control.flat (width A C R B a dual x+(2*p+4)+b+m) h
  let addr := fun z => Timer.row (ticks B a x) (Timer.select i u z)
  let V := Timer.loadAt (2*p+4) b m h Q
  let F := D (Nat.pair w t)
  let lib := MainSwap.library D t r
  let Z := instanceList layout addr U
  have hz (k : ℕ) (hk : k < total (L x)) : Both lib F w (Z k) j := by
    apply Both.trace ht hw he
    rcases hs k hk with h'|h'
    · exact Or.inl (.atWires layout (Timer.fire_trace (addr k) h'))
    · exact Or.inr (.atWires layout (Timer.fire_trace (addr k) h'))
  have hboth : Both lib F w S J := (Both.repeated Z _ _ hz).surround V
  have h₁ : K*(L x)^(roundsExponent (accuracy B a) a+c) ≤ K*L₀^e :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < L x) (le_max_left _ _))
  have h₂ : Q.length + (dagger Q).length ≤ K*L₀^e :=
    (hq.trans (bank_bound A C R B a dual hL hk)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < L x) (le_max_right _ _)))
  have h₃ : K*L₀^e + K*L₀^e ≤ budget := by
    change _ ≤ K*L₀^(e+1)
    rw [pow_succ,← mul_assoc,← mul_two]
    exact Nat.mul_le_mul_left _ (show 2 ≤ L x by omega)
  have hc : pulses (accuracy B a) a (L x) * (K*(L x)^c) ≤ K*L₀^e := by
    refine (Nat.mul_le_mul_right _ (pulses_bound (accuracy B a) a hL)).trans ?_
    rw [mul_left_comm,← pow_add]
    exact h₁
  obtain ⟨fee,he',hp,hp'⟩ := hboth
  have harea' : J*w^2 ≤ K*L₀^e := by
    unfold J
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ harea).trans hc
  have hl : S.length ≤ K*L₀^e + K*L₀^e + J*F.length := by
    refine (clocked_cost (B:=B) i u Q p b m h U).trans_le ?_
    refine (Nat.add_le_add (segment_length (accuracy B a) a (L x) layout addr U hu) h₂).trans ?_
    have hq' := (Nat.mul_le_mul_left _ hcost).trans hc
    rw [show q+j*(D (Nat.pair w t)).length+2*(2*p+4) =
      q+2*(2*p+4)+j*F.length by unfold F; omega,mul_add,← mul_assoc _ j,
      Nat.add_right_comm]
    exact Nat.add_le_add (Nat.add_le_add hq' le_rfl) le_rfl
  rw [he'] at hl
  exact ⟨(parts_weight J w).trans_le (harea'.trans ((Nat.le_add_right _ _).trans h₃)),
    fun v hv => (List.mem_replicate.mp hv).2,fee,
    (Nat.le_of_add_le_add_right hl).trans h₃,hp,hp',he'⟩

end FourierSchur.ExteriorFlow.Program

end
end
