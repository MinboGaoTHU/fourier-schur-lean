import FourierSchur.PulseCircuits.PhysicalGuard
import FourierSchur.PulseCircuits.RestrictRounding
import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.ExteriorPowers.ExteriorFlowBinary
import FourierSchur.CollectiveSwaps.WideCeiling
import FourierSchur.ExteriorPowers.ExteriorDualWoven
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.AlphabetCircuits.ActiveKeysAmplitude

-- Main Swap Outer
section

/-! Both signs of the retained time digit. Contractions run through
the actual sequence of phase guards. Swaps use precisely one row. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.MainSwap.Rows
open Model PulseCompact
open OriginalAlphabet
open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseAddress.Outer (time length_eq)
open Restrict (Fits Raw act embed)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K p w n k l j L D : ℕ} {dual : Bool} {A a y δ t : ℝ}

theorem chain (h : j ≤ 2^p*2^w) (e : dataWidth K p w ≤ n)
    (f : ℕ → Bool) (s : ℕ → ℝ) (U : ℕ → Circuit n) (u : List ℕ)
    (hu : ∀ i ∈ u, ∀ x : inputs p w K, ‖x‖ = 1 →
      ‖defect (U i) e (state x) (state (evolveAt true (s i) x))‖ ≤ δ) :
    ∀ x : inputs p w K, ‖x‖ = 1 → ‖defect (runRows j e f U u) e
      (state x) (state (Restrict.execute (K:=K) h (transcript f s u) x))‖ ≤ u.length*δ := by
  induction u with
  | nil =>
    intro x _
    simp [defect,runRows,Model.run,transcript,Restrict.execute]
  | cons i u ih =>
    intro x hx
    have hv := hu i List.mem_cons_self
    have hw := ih (fun j hj => hu j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
    simp only [runRows,List.flatMap_cons,transcript,List.map_cons,Restrict.execute]
    unfold runRows at hw
    unfold transcript at hw
    let v := Restrict.step h (PulseAddress.Outer.label (f i)) (s i) x
    exact (joined e (row j e (f i) (U i)) (runRows j e f U u) _ (state v) _).trans
      (add_le_add (row_action h e (f i) hv x hx)
        (hw v ((Restrict.step_norm _ _ _ _).trans hx)))

def outer (L : ℕ) (A a : ℝ) (dual : Bool) :=
  if dual then PulseAddress.Outer.length L (A+1) (a+1) else 1

def turn (L : ℕ) (A a : ℝ) (dual : Bool) (y : ℝ) (i : ℕ) :=
  if dual then time L (A+1) (a+1) y i else y

def rowList (j : ℕ) (e : dataWidth K p w ≤ n) (L : ℕ) (A a : ℝ) (dual : Bool)
    (U : ℕ → Circuit n) :=
  if dual then gates j e L (A+1) (a+1) U else U 0

theorem packet_state (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (x : Raw p w K j D) :
    packet h hw hc x = state (Restrict.embed h hw hc x) := rfl

theorem unit_rows (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (e : dataWidth K p w ≤ n) (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : 2^p*2^w = 2^bits L countPower D)
    (hs' : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (ht : |t| ≤ 1) (he : (2*bill A a)^2 ≤ L)
    (U : ℕ → Circuit n)
    (hu : ∀ i < outer L A a dual, ∀ x : inputs p w K, ‖x‖ = 1 →
      let y := t*((2^p*2^w:ℕ):ℝ)/D
      ‖defect (U i) e (state x) (state (evolveAt dual (turn L A a dual y i) x))‖ ≤
        Real.exp (-(A+1+1)*L))
    (v : Raw p w K j D) (hn : ‖v‖ = 1) :
    ‖defect (rowList j e L A a dual U) e (packet h hw hc v)
      (packet h hw hc (act dual t v))‖ ≤ Real.exp (-A*L) := by
  let y := t*((2^p*2^w:ℕ):ℝ)/D
  rw [packet_state,packet_state]
  have hx := (Restrict.embed_norm h hw hc v).trans hn
  cases dual
  · rw [Restrict.swap]
    exact (hu 0 Nat.one_pos _ hx).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  let s := sequence L (A+1) (a+1) y
  have hy : |y| ≤ ((2^p*2^w:ℕ):ℝ)/D := PaddedTime.rescale ht _ _
  have cost : s.length ≤ L^bill A a := (sequence_cost hL hd hs hy (A+1) (a+1)).1
  have hc₀ : outer L A a true ≤ L^bill A a := by
    unfold s at cost
    rw [length_eq] at cost
    exact cost
  have hh := chain (δ:=Real.exp (-(A+1+1)*L)) h e (PulseAddress.Outer.switch L)
    (time L (A+1) (a+1) y) U (List.range (outer L A a true))
    (fun i hi => hu i (List.mem_range.mp hi)) _ hx
  simp only [outer,if_true,List.length_range,transcript_eq] at hh
  have ha := Restrict.approximation h hw hc hL hd hs hs' ht he v
  rw [hn,one_mul] at ha
  have hd' : ‖state (Restrict.execute h s (Restrict.embed h hw hc v)) -
      state (Restrict.embed h hw hc (act true t v))‖ ≤ Real.exp (-(A+1)*L) := by
    rw [state,state,← map_sub,LinearIsometryEquiv.norm_map]
    exact ha
  exact (Restrict.transfer e (rowList j e L A a true U) _
    (state (Restrict.execute h s (Restrict.embed h hw hc v))) _).trans
    ((add_le_add hh hd').trans (error_sum hL he hc₀))

theorem rows (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (e : dataWidth K p w ≤ n) (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : 2^p*2^w = 2^bits L countPower D)
    (hs' : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (ht : |t| ≤ 1) (he : (2*bill A a)^2 ≤ L)
    (U : ℕ → Circuit n)
    (hu : ∀ i < outer L A a dual, ∀ x : inputs p w K, ‖x‖ = 1 →
      let y := t*((2^p*2^w:ℕ):ℝ)/D
      ‖defect (U i) e (state x) (state (evolveAt dual (turn L A a dual y i) x))‖ ≤
        Real.exp (-(A+1+1)*L)) (x : Raw p w K j D) :
    ‖defect (rowList j e L A a dual U) e (packet h hw hc x)
      (packet h hw hc (act dual t x))‖ ≤ ‖x‖ * Real.exp (-A*L) := by
  by_cases hz : x = 0
  · simp [hz,Restrict.act_null,defect]
  let c := (‖x‖:ℂ)⁻¹
  have h₁ : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  have h₂ : ‖c • x‖ = 1 := by rw [norm_smul,h₁,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hb := unit_rows h hw hc e hL hd hs hs' ht he U hu (c • x) h₂
  simp only [Restrict.act_smul,defect,map_smul,← smul_sub,norm_smul,h₁] at hb
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mp hb

end FourierSchur.MainSwap.Rows

end
end

-- Main Swap Print Outer
section

/-! Binary generation of every threshold row at the actual number of sites.
The cutoff, number of sites and two mask widths can all vary independently. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.MainSwap.Rows
open Model OriginalAlphabet PulseSlot.Variable.Physical
open Computability Model.Generation
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open SmallEraseTM (parameters)
open VacuumGrid
open SmallUniform (indexed uniform_range)
open scoped Classical

variable {K p w j N L : ℕ → ℕ} {A a : ℝ} {E : ∀ z, ℕ → Circuit (N z)}

structure Plan (K p w j : ℕ → ℕ) : Prop where
  sites : Fast K
  high : Fast p
  low : Fast w
  cutoff : Fast j
  padded : Fast (fun z => 2^(p z)*2^(w z))

def request (K p w j : ℕ → ℕ) (z : ℕ) : Threshold.Parity.Input :=
  (K z,K z,digits (p z) (w z),limit (p z) (w z) (j z))

theorem Plan.binary (h : Plan K p w j) :
    Fast (fun z => Threshold.Parity.key (request K p w j z)) :=
  pair_nat (pair_nat h.sites h.sites)
    (pair_nat (fadd (fadd h.high h.low) (fast_const 1))
      (fadd (fmul (fast_const 2) h.padded) h.cutoff))

theorem Plan.width (h : Plan K p w j) :
    Fast (fun z => dataWidth (K z) (p z) (w z)) :=
  fmul (fadd h.sites h.sites)
    (fadd (fadd (fadd h.high h.low) (fast_const 1)) (fast_const 1))

theorem Plan.phase (h : Plan K p w j) :
    Uniform parameters (fun z => dataWidth (K z) (p z) (w z))
      (fun z => PulseSlot.Variable.Physical.phase (p z) (w z) (K z) (j z)) := by
  let f := fun t => unsigned (Threshold.Parity.key (request K p w j (TMParse.number t)))
    ++ TMParse.rest t
  have hf : Poly f :=
    cat (fast_unsigned.comp (h.binary.comp TMParse.number_fast)) TMParse.rest_fast
  refine uniform_pullback Threshold.Parity.uniform (request K p w j) parameters f hf ?_
  intro x r
  unfold f Threshold.Parity.parameters
  rw [SmallEraseTM.query_eq,TMParse.number_unsigned,TMParse.rest_unsigned,Retained.Printer.request]
  rfl

def protectedRow (j L : ℕ → ℕ) (e : ∀ z, dataWidth (K z) (p z) (w z) ≤ N z)
    (E : ∀ z, ℕ → Circuit (N z)) (z i : ℕ) :=
  row (j z) (e z) (PulseAddress.Outer.switch (L z) i) (E z i)

theorem Plan.protect (h : Plan K p w j) (hn : Fast N) (hL : Fast L)
    (e : ∀ z, dataWidth (K z) (p z) (w z) ≤ N z)
    (hE : Uniform parameters _ (indexed E)) :
    Uniform parameters _ (indexed (protectedRow j L e E)) := by
  have hf := PulseAddress.Outer.fast_switch (hL.comp TMPair.unpair.fst) TMPair.unpair.snd
  have hg := extend_uniform (hn.comp TMPair.unpair.fst) (fun z => e z.unpair.1)
    (PulseAddress.guard_uniform hf (h.width.comp TMPair.unpair.fst)
      (SmallUniform.uniform_reindex h.phase TMPair.unpair.fst))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hg hE) (TMAdjoint.uniform_dagger hg)

theorem Plan.generate (h : Plan K p w j) (hn : Fast N) (hL : Fast L)
    (e : ∀ z, dataWidth (K z) (p z) (w z) ≤ N z) (A a : ℝ) (b : Bool)
    (hE : Uniform parameters _ (indexed E)) (hl : ∀ z i, 0 < (E z i).length) :
    Uniform parameters N (fun z => rowList (j z) (e z) (L z) A a b (E z)) := by
  cases b
  · have he : SmallUniform.rows E (fun _ => 1) = (fun z => E z 0) := by
      funext z
      change [0].flatMap (E z) = E z 0
      simp
    have hr := uniform_range E hn (fast_const 1)
      (by intro z; rw [he]; exact hl z 0) hE
    rw [he] at hr
    exact hr
  let r := fun z => PulseAddress.Outer.length (L z) (A+1) (a+1)
  have hc : Fast r := (PulseAddress.Outer.fast_length (A+1) (a+1)).comp hL
  refine uniform_range (protectedRow j L e E) hn hc ?_ (h.protect hn hL e hE)
  intro z
  rw [SmallUniform.rows,List.length_flatMap]
  have hs : ∀ u : List ℕ, u.length ≤
      (u.map (fun i => (protectedRow j L e E z i).length)).sum := by
    intro u
    induction u with
    | nil => exact le_rfl
    | cons i u ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons]
      have hx : 0 < (protectedRow j L e E z i).length := by
        unfold protectedRow PulseSlot.Variable.Physical.row
        erw [surround_length]
        exact Nat.lt_of_lt_of_le (hl z i) (Nat.le_add_left ..)
      omega
  simpa only [List.length_range,Function.comp_def] using hs (List.range (r z))

end FourierSchur.MainSwap.Rows

end
end

-- Main Swap Reprice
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
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity cost dispatch print_addresses machine machine_length
  padding padding_run padding_size factor factor_pos weight_cap logSize clock_budget)
open RecursionNode (Weighted bound_dimension charges scaling basis_geometry treeRate_le lift_dimension)
open InteractionLayerNext (Layer61 Installed)
open RowHalvingScale (Bounded)
open TransformReduction (Machine streamCost data lengthAt directed_cost absorb tape_clock serve)
open Recursion (radius weight)
open SmallUniform (targetCost)
open RowEncoding (names markers Lock count tree lock_shift stamp allLogs all_stamps upgrade
  script plain_level both release_tape locked_length bound_logs marker_length no_effect target)
open RowEncoding.Driver (inventory_sound)
open EffectiveLibraryBits (Fast)

variable {K t e r : ℕ} {V₀ T : Machine} {lib : ℕ → Library} {x : Instance} {v : ℝ}

/-- The clock L is the same across the tree. The installation price R
may be arbitrarily large. It will not be used to estimate the transform
length, which is charged by the actual sequence of dimensions. -/
def Cabinet (V₀ : Machine) (lib : Library) (t L : ℕ) :=
  ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    ∃ G R : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ Installed V₀ lib (L^2) M D G R δ

def Source (V₀ : Machine) (lib : ℕ → Library) (t K : ℕ) (v : ℝ) (r : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
    Cabinet V₀ (lib L) t L ∧ Weighted (lib L) (charges v ((L:ℝ)^r))

theorem supplied {L d m W A : ℕ} {p : RecursionNode.Deck} {lib : Library}
    (ready : Cabinet V₀ lib t L)
    (tree : RecursionNode.Tree L d m W (A:ℝ) p) (hu : RecursionNodePrint.usable L m W)
    (he : (m:ℝ) ≤ Real.exp L) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ)) :
    TransformReduction.Supply V₀ lib t L (RowCircuitGenerator.tape L d m W A) := by
  intro z hz
  obtain ⟨hl,hw,hw',hm⟩ := (RecursionNodePrint.usable_iff ..).mp hu
  have hr : RowCircuitGenerator.restore L z ∈ p.requests := by
    rw [← RowCircuitGenerator.tape_eq tree hu]
    exact List.mem_map.mpr ⟨z,hz,rfl⟩
  obtain ⟨_,_,_,_,valid,_⟩ := tape_clock tree rfl hu he hL z hz
  obtain ⟨_,hM,_,_,harea,_,_,_,_,hexp,_⟩ := valid
  have hm' := (Nat.cast_le.mpr (RecursionNode.all_valid hl tree hw hw' hm he _ hr).1).trans he
  exact ready _ _ hM hm' harea hexp

theorem identified (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (source : Source V₀ lib t K v r) :
    ∃ c : ℕ, ∀ {x : Instance}, valid x →
    let L := clock K x
    let P := (L^2)^e
    let H := scaling x.1 (width x) P v * (L:ℝ)^r
    let V := 2*L^6*x.1*P
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T (lib L) L e z (ts z)) ∧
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
  intro x hx L P H V D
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
  obtain ⟨ready,hw₁⟩ := source L h₀ hKL
  have hs := supplied ready hp' hu hx' hh'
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
  simp only [RowEncoding.names,script,RowEncoding.Driver.output,entries,markers,heq]
  refine ⟨ts,a,u,k,j,s,hts,hi,hr,hb,?_,ln,hperm,hvol,bill,bill.dagger,hk,jmax,?_,act⟩
  · rw [hr] at hbi
    exact hbi
  · linarith only [fee,hk]

theorem transform (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (source : Source V₀ lib t K v r) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧ ∀ x : Instance, valid x →
    let L := clock K x
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T (lib L) L e z (ts z)) ∧
      (RowEncoding.names K x true).Perm (markers K x) ∧ (RowEncoding.names K x true).reverse = RowEncoding.names K x false ∧
      Billed (Extended (Lock T)) u (2*x.1+k) (RowEncoding.names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) (2*x.1+k) (RowEncoding.names K x false) ∧
      u.length = k + (machine K (data T) x).length ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧
      Bounded (2*L^6*x.1*((L^2)^e)) (radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
      Billed (Extended (lib L)) u (2*x.1+j) s ∧ Billed (Extended (lib L)) (dagger u) (2*x.1+j) s.reverse ∧
      natural x ≤ u.length ∧ (u.length:ℝ) ≤ targetCost (weight v) J c x ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by
  obtain ⟨c,run'⟩ := identified layer hv source
  let d := c+7+2*e*(1+⌈v⌉₊)+r+1
  have hd : 0 < d := by unfold d; omega
  refine ⟨factor K ^ d,d,pow_pos (factor_pos K) _,Nat.cast_pos.mpr hd,?_⟩
  intro x hx L D
  obtain ⟨ts,a,u,k,j,s,ha,hp,hr,hb,_,he,hs,hv',hc,_,_,_,hcost,act⟩ := run' hx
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

end FourierSchur.MainSwap.Direct

end
end

-- Main Swap Inside
section

/-! Expand the literal basis, grid and physical library addresses in
the order of the circuit, preserving their original gate matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open RowCircuitGenerator (entries clock depth width valid capacity ticks_bounds precision cap)
open TransformReduction (Machine ready OnClock actual)
open InteractionLayerNext (Slot)
open RowHalvingPrint (decode)
open FourierSchur.Uniform (Instance)
variable {L e t K n m k g a : ℕ} {T V : Machine} {lib : Library}
  {z : RowCircuitGenerator.Ticket} {x : Instance} {c : Circuit n} {d : Circuit m}
  {f : Circuit k} {l : List ℕ}

def Inside (c : Circuit n) (d : Circuit m) :=
  ∃ r : Route m n, ∃ u v : Circuit n, c = u ++ r.apply d ++ v

theorem Inside.trans (hc : Inside c d) (hd : Inside d f) : Inside c f := by
  obtain ⟨r,u,v,rfl⟩ := hc
  obtain ⟨p,hp⟩ := hd
  obtain ⟨u',v',h⟩ := r.inside hp
  exact ⟨p.compose r,u++u',v'++v,by rw [Route.apply_compose,h];simp only [List.append_assoc]⟩

theorem Inside.size (h : Inside c d) : d.length ≤ c.length := by
  obtain ⟨r,u,v,rfl⟩ := h
  rw [List.length_append,List.length_append,Route.length]
  omega

theorem inside_library (hc : Billed (Extended lib) c g l) (ha : a ∈ l) :
    ∃ k : ℕ, ∃ s : Circuit k, lib k a s ∧ Inside c s := by
  obtain ⟨k,s,r,hs,h⟩ := physical hc ha
  exact ⟨k,s,hs,r,h⟩

def requests (V : Machine) (L : ℕ) (z : RowCircuitGenerator.Ticket) : Library :=
  let d := decode z.1
  fun n u c => ∃ j, 0 < u ∧ u ≤ d.change.cap ∧ 0 < j ∧ j ≤ d.change.alphabet ∧
    (⟨n,c⟩ : Σ m, Circuit m) = V (rawKey L u j d.D)

theorem active {r : ℕ} {v : ℝ} {book : ℕ → Library}
    (hs : Source V book t K v r) (hx : valid x) (hz : z ∈ (entries K x).vals) :
    let L := clock K x
    OnClock L z ∧ ready V (book L) t (L^2) (decode z.1) := by
  intro L
  obtain ⟨ht,hl,_⟩ := ticks_bounds K hx
  obtain ⟨hw,hw',heq,_⟩ := cap hx
  obtain ⟨he,he'⟩ := RowCircuitGenerator.precision hx
  obtain ⟨hu,hx',hh,_⟩ := capacity K hx
  obtain ⟨p,hp,_⟩ := RecursionNode.at_precision ht hw hw' he he' hl
  have hp' : RecursionNode.Tree L (depth K x) x.1 (width x) ((1:ℕ):ℝ) p := by
    simpa only [L,clock,depth,Nat.cast_one] using hp
  have hh' : 1000+64*(((1:ℕ):ℝ)+7*(depth K x:ℝ)) ≤ (L:ℝ) := by simpa only [Nat.cast_one] using hh
  have h₀ : 1000 ≤ L := by unfold L clock; omega
  have hKL : K ≤ L := by unfold L clock RowCircuitGenerator.ticks; omega
  simp only [entries,heq] at hz
  exact ⟨TransformReduction.tape_clock hp' rfl hu hx' hh' z hz,
    supplied (hs L h₀ hKL).1 hp' hu hx' hh' z hz⟩

def Access (V T : Machine) (lib : Library) (L t e : ℕ) (z : RowCircuitGenerator.Ticket)
    (l : List ℕ) (c : Circuit n) :=
  let d := decode z.1
  let F := TransformReduction.unit T L z.1
  let B := d.change.cap * (L^2)^e
  Inside c F.2 ∧ actual V T lib L e z l ∧
  (∀ a ∈ l, ∃ k : ℕ, ∃ s : Circuit k, lib k a s ∧ Inside F.2 s ∧ Inside c s) ∧
  ∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧
    Billed (Extended (requests V L z)) F.2 g ks ∧
    ∀ u ∈ ks, ∃ j : ℕ, 0 < u ∧ u ≤ d.change.cap ∧ 0 < j ∧ j ≤ d.change.alphabet ∧
      let Y := V (rawKey L u j d.D)
      Inside F.2 Y.2 ∧ Inside c Y.2 ∧
      ∃ G ≤ (L^2)^t, ∃ δ ≤ RecursionNode.digitalTolerance L,
        Slot Y lib (RecursionNode.dial L) u j d.D G δ

theorem access (hc : Inside c (TransformReduction.unit T L z.1).2)
    (hz : OnClock L z) (hr : ready V lib t (L^2) (decode z.1))
    (h : actual V T lib L e z l) : Access V T lib L t e z l c := by
  let d := decode z.1
  let F := TransformReduction.unit T L z.1
  let B := d.change.cap * (L^2)^e
  unfold Access
  obtain ⟨g,hg,ks,hk,hl⟩ := h.1.2.1
  refine ⟨hc,h,?_,g,hg,ks,hk,hl,?_⟩
  · intro a ha
    obtain ⟨_,_,hb,_⟩ := h.1.2.2.1
    obtain ⟨k,s,hs,hi⟩ := inside_library hb ha
    exact ⟨k,s,hs,hi,hc.trans hi⟩
  intro u hu
  obtain ⟨m,s,⟨j,h₁,h₂,h₃,h₄,hv⟩,hs⟩ := inside_library hl hu
  refine ⟨j,h₁,h₂,h₃,h₄,?_⟩
  let Y := V (rawKey L u j d.D)
  have hi : Inside F.2 Y.2 := by
    change (⟨m,s⟩ : Σ n, Circuit n) = Y at hv
    rw [← hv]
    exact hs
  obtain ⟨G,R,δ,hG,_,hd,_,hslot⟩ := hr
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,_,_,_,hj,_⟩,_⟩ := hz
  exact ⟨hi,hc.trans hi,G,hG,δ,hd,hslot u j h₁ h₂ h₃ (h₄.trans hj)⟩

theorem unlock (hc : Billed (Extended (RowEncoding.Lock T)) c g l)
    (hz : RowEncoding.label L z ∈ l) : Inside c (TransformReduction.unit T L z.1).2 := by
  obtain ⟨m,s,hs,hi⟩ := inside_library hc hz
  cases hs
  rw [(RowEncoding.tag_read L z).2] at hi
  exact hi

end FourierSchur.MainSwap.Direct

end
end

-- Main Swap Wide Entry
section

/-! Preserve the full width of every issued circuit. A literal lock
can be lifted, released or inverted without charging idle wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open TransformReduction (Machine OnClock acts_mono)
open RowCircuitGenerator (restore Ticket)
open InteractionLayerNext (Acts)
open RowHalvingPrint (decode)
open RowEncoding (Segment Lock stamp label tag_read unlabel release total_fee Gives)
open RecursionNode (volume)
open RowHalvingScale (Bounded)
open Recursion (radius)
variable {V₀ T : Machine} {lib : Library} {L e t N₀ n g d m W A : ℕ}
  {l : List ℕ} {u : Circuit n} {ts : RowCircuitGenerator.Ticket → List ℕ}

def Actual (V₀ T : Machine) (lib : Library) (L e : ℕ) (z : RowCircuitGenerator.Ticket) (l : List ℕ) :=
  let a := decode z.1
  let F := TransformReduction.unit T L z.1
  Trace V₀ lib (extra V₀ (L^2) a.change.cap a.D) (L^2)
    a.change.cap a.change.alphabet a.D (a.change.cap*((L^2)^e))
    (max 1 ((a.change.cap:ℝ)/a.D)*((L^2)^e:ℕ)) F l ∧
  ∀ hd : 1 ≤ a.change.alphabet, Acts F a.change.cap a.change.alphabet a.change.limit hd
    (Real.exp (-Real.pi*a.z)) (restore L z).2

def Ready (V₀ : Machine) (lib : Library) (t L : ℕ) (z : RowCircuitGenerator.Ticket) :=
  let a := decode z.1
  ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ Pool V₀ lib (L^2) a.change.cap a.D G δ

theorem serve {z : RowCircuitGenerator.Ticket} (layer : Layer V₀ T t N₀ e) (hN : N₀ ≤ L^2)
    (hz : OnClock L z) (hs : Ready V₀ lib t L z) :
    ∃ l, Actual V₀ T lib L e z l := by
  obtain ⟨G,δ,hG,hv⟩ := hs
  obtain ⟨_,_,hb,hd,valid,hε⟩ := hz
  have hden : (z.1.2.2.2:ℝ) ≤ 2 * Real.exp ((L^2:ℕ):ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hD,_⟩ := valid
    exact (Nat.cast_le.mpr hd).trans (hD.trans (by linarith [Real.exp_pos ((L^2:ℕ):ℝ)]))
  let a := decode z.1
  obtain ⟨⟨l,ht⟩,ha⟩ := layer _ hN a.change.cap a.change.alphabet a.change.limit a.D
    z.1.2.2.1 z.1.2.2.2 lib G δ valid hb hden hG hv

  refine ⟨l,?_,fun h => acts_mono (ha h) hε⟩
  rw [Nat.cast_pow]
  exact ht

theorem lock_shift {z : RowCircuitGenerator.Ticket} (h : Actual V₀ T lib L e z l) :
    Segment (Lock T) L e z (stamp L z) := by
  intro hd
  obtain ⟨hn,act⟩ := h.2 hd
  have bear : Lock T (TransformReduction.unit T L z.1).1 (label L z)
      (TransformReduction.unit T L z.1).2 := by
    unfold TransformReduction.unit
    rw [← (tag_read L z).2]
    exact .print _
  refine ⟨?_,_,hn,hn,_,0,Nat.cast_le.mpr (Nat.zero_le _),.call (.seed bear),?_⟩
  · intro I _ f x
    exact (act I f x).1
  intro I _ f x
  exact (act I f x).2.1

theorem release_tape {xs : List RowCircuitGenerator.Ticket}
    (h : Billed (Extended (Lock T)) u g l) (hp : l.Perm (xs.map (label L)))
    (hs : ∀ z ∈ xs, Actual V₀ T lib L e z (ts z)) :
    ∃ j s, j ≤ g + volume (xs.map (restore L)) * ((L^2)^e) ∧
      s.Perm (xs.flatMap ts) ∧ Billed (Extended lib) u j s := by
  have part (z : RowCircuitGenerator.Ticket) (hz : z ∈ xs) :
      ∃ k : ℕ, k ≤ (decode z.1).change.cap * ((L^2)^e) ∧
        Billed (Extended lib) (TransformReduction.unit T L z.1).2 k (ts z) := by
    obtain ⟨k,hk,hb,_⟩ := (hs z hz).1.2.2.1
    exact ⟨k,hk,hb⟩
  choose! f hf using part
  let F := f ∘ unlabel
  let U := ts ∘ unlabel
  have hv : ∀ j ∈ l, Billed (Extended lib) (T j.unpair.1).2 (F j) (U j) := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hj)
    rw [(tag_read L z).2]
    simp only [F,U,Function.comp_apply,(tag_read L z).1]
    exact (hf z hz).2
  obtain ⟨s,hperm,bill⟩ := release h hv
  have hh : (l.map F).sum = (xs.map f).sum := by
    rw [(hp.map F).sum_eq,List.map_map]
    apply congrArg List.sum
    exact List.map_congr_left (fun z _ => congrArg f (tag_read L z).1)
  have perm := hperm.trans (hp.flatMap_right U)
  rw [List.flatMap_map] at perm
  refine ⟨_,s,Nat.add_le_add_left ?_ g,?_,bill⟩
  · rw [hh]
    exact total_fee _ (fun z hz => (hf z hz).1)
  · rw [show (fun z => U (label L z)) = ts by
      funext z
      exact congrArg ts (tag_read L z).1] at perm
    exact perm

theorem bound_sum (xs : List RowCircuitGenerator.Ticket)
    (h : ∀ z ∈ xs, Actual V₀ T lib L e z (ts z)) :
    squares (xs.flatMap ts) ≤ volume (xs.map (restore L))*((L^2)^e) := by
  induction xs with
  | nil => simp [squares,volume]
  | cons x xs ih =>
    have hx := (h x List.mem_cons_self).1.2.2.2.1
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons,squares_append,List.map_cons,volume,List.map_cons,List.sum_cons,
      Nat.add_mul]
    exact Nat.add_le_add hx hr

theorem bound_logs (h : Gives L d m W A ts l)
    (ha : ∀ z ∈ RowCircuitGenerator.tape L d m W A, Actual V₀ T lib L e z (ts z))
    (hb : volume ((RowCircuitGenerator.tape L d m W A).map (restore L)) ≤ 2*L^6*m)
    (hr : ∀ r ∈ (RowCircuitGenerator.tape L d m W A).map (restore L),
      max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ Recursion.radius m W) :
    Bounded (2*L^6*m*((L^2)^e)) (Recursion.radius m W*((L^2)^e:ℕ)) l := by
  constructor
  · rw [squares,(h.perm.map (fun x => x^2)).sum_eq]
    exact (bound_sum _ ha).trans (Nat.mul_le_mul_right _ hb)
  · intro i hi
    obtain ⟨z,hz,hi⟩ := List.mem_flatMap.mp (h.perm.mem_iff.mp hi)
    have hp := (ha z hz).1.2.2.2.2 i hi
    exact hp.trans (mul_le_mul_of_nonneg_right
      (hr _ (List.mem_map.mpr ⟨z,hz,rfl⟩)) (by positivity))

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Package
section

/-! One clock and one transformer over the whole domain. The two binary
lists are the actual stack and basis-call labels used by both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock width natural eps valid entries machine cost)
open TransformReduction (Machine data)
open InteractionLayerNext (Layer61 Rows52 Printed)
open RowEncoding (names markers Lock)
open SmallUniform (targetCost)
open Recursion (weight radius)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
variable {K t e r L : ℕ} {V T : Machine} {lib : ℕ → Library}
  {x : Instance} {J c v : ℝ}

def Product (V T : Machine) (lib : ℕ → Library) (K t e : ℕ) (v J c : ℝ) (x : Instance) :=
  let L := clock K x
  let D := GateBounds.narrow Main.data x.1 x.2.1
  ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
    (s : List ℕ),
    (∀ z ∈ (entries K x).vals, Access V T (lib L) L t e z (ts z) u ∧
      Access V T (lib L) L t e z (ts z) (dagger u)) ∧
    (RowEncoding.names K x true).Perm (markers K x) ∧ (RowEncoding.names K x true).reverse = RowEncoding.names K x false ∧
    (∃ f, Outline (Lock T) u (2*x.1+k) (RowEncoding.names K x true) f) ∧
    (∃ b, Outline (Lock T) (dagger u) (2*x.1+k) (RowEncoding.names K x false) b) ∧
    u.length = k + (machine K (data T) x).length ∧
    s.Perm ((entries K x).vals.flatMap ts) ∧
    RowHalvingScale.Bounded (2*L^6*x.1*((L^2)^e)) (Recursion.radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
    (∃ f, Outline (lib L) u (2*x.1+j) s f) ∧
    (∃ b, Outline (lib L) (dagger u) (2*x.1+j) s.reverse b) ∧
    natural x ≤ u.length ∧ (u.length:ℝ) ≤ targetCost (weight v) J c x ∧
    ∀ y z, D.valid y z → ‖y‖ = 1 →
      ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
      ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x

theorem assemble (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (source : Source V lib t K v r) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
      ∀ x : Instance, valid x → Product V T lib K t e v J c x := by
  obtain ⟨J,c,hJ,hc,h⟩ := transform layer hv source
  refine ⟨J,c,hJ,hc,?_⟩
  intro x hx
  unfold Product
  intro L D
  obtain ⟨ts,a,u,k,j,s,ha,hp,hr,hb,hi,he,hs,hv',hf,hd,hn,hcost,act⟩ := h x hx
  refine ⟨ts,a,u,k,j,s,?_,hp,hr,trace hb,trace hi,he,hs,hv',trace hf,trace hd,hn,hcost,act⟩
  intro z hz
  have hm : RowEncoding.label L z ∈ RowEncoding.names K x true :=
    hp.mem_iff.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)
  obtain ⟨hz',hR⟩ := active source hx hz
  exact ⟨access (unlock hb hm) hz' hR (ha z hz),
    access (unlock hi (by rw [← hr,List.mem_reverse];exact hm)) hz' hR (ha z hz)⟩

def Public (K : ℕ) :=
  Writes cost (query params) (fun q => code (RowEncoding.Driver.output K q.1)) ∧
  Writes cost (query params) (fun q => code (Rows.mk (markers K q.1)))

theorem public_program (K : ℕ) : Public K :=
  ⟨RowEncoding.Driver.binary K,RowEncoding.markers_print K⟩

theorem advance {K' : ℕ} (h : K ≤ K') (layer : Layer61 V T t K e) :
    Layer61 V T t K' e := fun N hn => layer N (h.trans hn)

theorem Source.advance {K' : ℕ} (hs : Source V lib t K v r) (h : K ≤ K') :
    Source V lib t K' v r := fun L hl hx => hs L hl (h.trans hx)

/-- In addition to the physical circuit the layer widths are computed
from binary input. This result makes no choice of a uniform gate-printer. -/
theorem compile (ht : 2 ≤ t) (hv : 0 ≤ v) (source : Source V lib t K v r) :
    ∃ (K' e : ℕ) (T : Machine) (J c : ℝ),
      0 < J ∧ 0 < c ∧ K ≤ K' ∧ Fast (fun q => (T q).1) ∧
      Layer61 V T t K' e ∧ Rows52 V T t K' e ∧ Public K' ∧
      ∀ x : Instance, valid x → Product V T lib K' t e v J c x := by
  obtain ⟨N,e,T,hw,_,layer,_⟩ := InteractionLayerVoucher.binary_width V ht
  have h := advance (le_max_left N K) layer
  obtain ⟨J,c,hJ,hc,hp⟩ := assemble h hv (source.advance (le_max_right N K))
  exact ⟨_,_,T,J,c,hJ,hc,le_max_right _ _,hw,h,h.rows52,public_program _,hp⟩

theorem delivery (hT : Printed T) (K : ℕ) :
    let C := machine K (data T)
    Generation.Uniform params _ C ∧ Generation.Uniform params _ (fun x => dagger (C x)) ∧
    Writes (charge params C) (query params) (fun q => code (RowEncoding.Driver.output K q.1)) ∧
    Writes (charge params C) (query params) (fun q => code (Rows.mk (markers K q.1))) := by
  obtain ⟨hc,hd⟩ := TransformReduction.machine_uniform hT K
  obtain ⟨h₁,h₂,_⟩ := RowEncoding.charged_delivery K hT
  exact ⟨hc,hd,h₁,h₂⟩

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Flow Dock Route
section

/-! Rearrange the actual registers, without an extra copy of data, seeds,
or clocks. The unused tail of the prepared vacuum is a spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Bits Space Circuit Layout clean)
open Control (flat nest promote pack pack_promote pack_nest)
open GridFlagAux (turn pack_turn pack_zero)
open SmallUniform (widenLayout)
open NandCompiler (zeros ket join clean_ket)
open ShuffleLift (slot slot_ket)
variable {d h v s m n a r : ℕ}

def lanes (d h v s m : ℕ) :=
  promote (flat d (h+(v+(s+m)))) (nest (turn (flat h (v+(s+m)))) (flat v (s+m)))

def keyBits (s m : ℕ) (z : Bits h) : Bits ((s+m)+h) :=
  pack (flat (s+m) h) z (zeros (s+m))

theorem key_injective (s m h : ℕ) : Function.Injective (keyBits (h:=h) s m) := by
  intro z y he
  exact ((GridFlagAux.pack_eq _ _ _ _ _).mp he).1

theorem stage_bits (z : Bits h) (x : Bits d) (v s m : ℕ) :
    pack (lanes d h v s m) (keyBits s m z) (join x (zeros v)) =
      pack (flat d _) (join z (zeros (v+(s+m)))) x := by
  change pack _ _ (pack (flat d v) (zeros v) x) = _
  rw [lanes,keyBits,pack_promote,pack_nest,pack_turn,pack_zero]
  rfl

theorem stage_input (z : Bits h) (x : Space d) (v s m : ℕ) :
    slot (lanes d h v s m) (keyBits s m z) (clean d v x) =
      slot (flat d _) (join z (zeros (v+(s+m)))) x := by
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,clean_ket,slot_ket,stage_bits]

theorem widen_slot (ha : a ≤ n) (x : Space a) :
    slot (widenLayout ha) (zeros _) x = ReachPad ha x := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  have aux (k : ℕ) (hk : a+k = a+b) :
      slot ((flat a k).trans (finCongr hk)) (zeros _) x = ReachPad ha x := by
    obtain rfl := Nat.add_left_cancel hk
    rw [ReachPad_add,← NandCompiler.expand x]
    simp only [map_sum,map_smul,slot_ket,clean_ket]
    rfl
  exact aux _ _

theorem nest_slot (E : Layout r n h) (F : Layout n a v) (z : Bits h) (y : Bits v)
    (x : Space a) :
    slot E z (slot F y x) = slot (nest E F) (pack (flat v h) z y) x := by
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,slot_ket,pack_nest]

def rearrange (E : Layout r a (n+((s+m)+h))) : Layout r (s+a+m+h) n :=
  let head := nest (turn E)
    (nest (turn (flat n ((s+m)+h))) (nest (flat (s+m) h) (flat s m)))
  let inner := promote head (turn (flat ((m+h)+n) a))
  let core := promote inner (nest (flat (m+h) n) (flat m h))
  promote core (flat h n)

theorem rearrange_bits (E : Layout r a (n+((s+m)+h))) (z : Bits h) (v : Bits n)
    (u : Bits s) (x : Bits a) (y : Bits m) :
    pack (rearrange E) v (pack (flat (s+a+m) h) z (join (join u x) y)) =
      pack E (pack (flat n _) (pack (flat (s+m) h) z (pack (flat s m) y u)) v) x := by
  change pack _ _ (pack _ _ (pack (flat (s+a) m) y (pack (flat s a) x u))) = _
  dsimp only [rearrange]
  rw [pack_promote,pack_promote,pack_nest,pack_promote,pack_turn,
    pack_nest,pack_turn,pack_nest,pack_turn,pack_nest]

theorem rearrange_slot (E : Layout r a (n+((s+m)+h))) (z : Bits h) (v : Bits n)
    (x : Space a) :
    slot (rearrange E) v (slot (flat (s+a+m) h) z (Timer.rack m (zeros s) x)) =
      slot E (pack (flat n _) (keyBits s m z) v) x := by
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,slot_ket,Timer.rack_ket,rearrange_bits,pack_zero,keyBits]

def body (d h v s m a : ℕ) (ha : a ≤ d+v) :=
  rearrange (nest (lanes d h v s m) (widenLayout ha))

theorem at_body (ha : a ≤ d+v) (z : Bits h) (x : Space a) :
    slot (body d h v s m a ha) (zeros _)
      (slot (flat (s+a+m) h) z (Timer.rack m (zeros s) x)) =
      slot (lanes d h v s m) (keyBits s m z) (ReachPad ha x) := by
  rw [body,rearrange_slot,← nest_slot,widen_slot]

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Tint Dock Layout
section

/-! Print both the active and passive addresses of an arbitrarily
composed register layout. Each address is calculated from its two
binary inputs without listing all spectator wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit Layout)
open Model.Generation (Uniform)
open Control (flat nest promote place)
open GridFlagAux (turn)
open SmallUniform (widenLayout nplus)
open SmallUniform.MainGrover (place_print promote_left promote_right promote_passive)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)
open EffectiveLibraryBinary (nat_lt nat_sub)
open NandCompiler (left right)
variable {D S V M H R A N B K : ℕ → ℕ}

def Address (p : ℕ → ℕ → ℕ) :=
  ∀ {v i : ℕ → ℕ}, Fast v → Fast i → Fast (fun z => p (v z) (i z))

def mix (N : ℕ → ℕ) (p q : ℕ → ℕ → ℕ) (z i : ℕ) :=
  if i < N z then p z i else q z (i-N z)

theorem mix_fast {p q : ℕ → ℕ → ℕ} (hn : Fast N) (hp : Address p) (hq : Address q) :
    Address (mix N p q) := by
  intro v i hv hi
  have ht := nat_lt.comp (hi.pair (hn.comp hv))
  simpa only [mix,decide_eq_true_eq] using
    ht.branch (hp hv hi) (hq hv (nat_sub.comp (hi.pair (hn.comp hv))))

theorem mix_left {p q : ℕ → ℕ → ℕ} {n m z : ℕ} (hn : N z = n) (i : Fin n) :
    mix N p q z (left n m i).val = p z i.val := by
  change (if i.val < N z then p z i.val else q z (i.val-N z)) = _
  rw [hn,if_pos i.isLt]

theorem mix_right {p q : ℕ → ℕ → ℕ} {n m z : ℕ} (hn : N z = n) (i : Fin m) :
    mix N p q z (right n m i).val = q z i.val := by
  change (if n+i.val < N z then p z (n+i.val) else q z (n+i.val-N z)) = _
  rw [hn,if_neg (by omega),Nat.add_sub_cancel_left]

def Printed (E : ∀ z, Layout (R z) (N z) (A z)) : Prop :=
  ∃ p q : ℕ → ℕ → ℕ, Address p ∧ Address q ∧
    (∀ z i, (E z (.inl i)).val = p z i.val) ∧
    (∀ z i, (E z (.inr i)).val = q z i.val)

variable {E : ∀ z, Layout (R z) (N z) (A z)}

theorem Printed.uniform (he : Printed E) (hr : Fast R)
    {U : ∀ z, Circuit (N z)} (hu : Uniform parameters N U) :
    Uniform parameters R (fun z => place (E z) (U z)) := by
  obtain ⟨p,_,hp,_,hl,_⟩ := he
  exact place_print hu E hr p hp hl

theorem flat_printed (hn : Fast N) (A : ℕ → ℕ) :
    Printed (fun z => flat (N z) (A z)) :=
  ⟨fun _ i => i,fun z i => N z+i,fun _ hi => hi,
    fun hv hi => nplus (hn.comp hv) hi,fun _ _ => rfl,fun _ _ => rfl⟩

theorem wide_printed (hn : Fast N) (h : ∀ z, N z ≤ R z) :
    Printed (fun z => widenLayout (h z)) :=
  ⟨fun _ i => i,fun z i => N z+i,fun _ hi => hi,
    fun hv hi => nplus (hn.comp hv) hi,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Printed.flip (he : Printed E) : Printed (fun z => turn (E z)) := by
  obtain ⟨p,q,hp,hq,hl,hr⟩ := he
  exact ⟨q,p,hq,hp,hr,hl⟩

theorem Printed.restrict (he : Printed E) {F : ∀ z, Layout (N z) (M z) (B z)}
    (hf : Printed F) (hb : Fast B) : Printed (fun z => nest (E z) (F z)) := by
  obtain ⟨p,q,hp,hq,hl,hr⟩ := he
  obtain ⟨a,b,ha,hb',h₀,h₁⟩ := hf
  refine ⟨fun z i => p z (a z i),mix B (fun z i => p z (b z i)) q,
    fun hv hi => hp hv (ha hv hi),mix_fast (p:=fun z i => p z (b z i)) hb (fun hv hi => hp hv (hb' hv hi)) hq,?_,?_⟩
  · intro z i
    change (E z (.inl (F z (.inl i)))).val = _
    rw [hl,h₀]
  · intro z i
    obtain ⟨j,rfl⟩ := (flat (B z) (A z)).surjective i
    cases j with
    | inl j =>
      have h : nest (E z) (F z) (.inr (left _ _ j)) = E z (.inl (F z (.inr j))) := by
        simp [nest,left]
      change (nest (E z) (F z) (.inr (left _ _ j))).val = _
      rw [h,hl,h₁]
      exact (mix_left (N:=B) (z:=z) (m:=A z) (p:=fun z i => p z (b z i))
        (q:=q) rfl j).symm
    | inr j =>
      have h : nest (E z) (F z) (.inr (right _ _ j)) = E z (.inr j) := by
        simp [nest,right]
      change (nest (E z) (F z) (.inr (right _ _ j))).val = _
      rw [h,hr]
      exact (mix_right (N:=B) (z:=z) (p:=fun z i => p z (b z i)) (q:=q) rfl j).symm

theorem Printed.extend (he : Printed E) {F : ∀ z, Layout (A z) (M z) (B z)}
    (hf : Printed F) (hn : Fast N) : Printed (fun z => promote (E z) (F z)) := by
  obtain ⟨p,q,hp,hq,hl,hr⟩ := he
  obtain ⟨a,b,ha,hb,h₀,h₁⟩ := hf
  refine ⟨mix N p (fun z i => q z (a z i)),fun z i => q z (b z i),
    mix_fast (q:=fun z i => q z (a z i)) hn hp (fun hv hi => hq hv (ha hv hi)),fun hv hi => hq hv (hb hv hi),?_,?_⟩
  · intro z i
    obtain ⟨j,rfl⟩ := (flat (N z) (M z)).surjective i
    cases j with
    | inl j =>
      change (promote (E z) (F z) (.inl (left _ _ j))).val = _
      rw [promote_left,hl]
      exact (mix_left (N:=N) (z:=z) (m:=M z) (p:=p)
        (q:=fun z i => q z (a z i)) rfl j).symm
    | inr j =>
      change (promote (E z) (F z) (.inl (right _ _ j))).val = _
      rw [promote_right,hr,h₀]
      exact (mix_right (N:=N) (z:=z) (p:=p)
        (q:=fun z i => q z (a z i)) rfl j).symm
  · intro z i
    rw [promote_passive,hr,h₁]

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Tint Dock Body
section

/-! Instantiate the binary layout calculus for the vacuum lanes
and for the timed data, tape, work and seed registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Layout)
open SmallUniform (nplus)
open EffectiveLibraryBits (Fast)
open EffectiveLibraryBinary (nat_sub)
variable {D H V S M A R N : ℕ → ℕ}

theorem lanes_printed (hd : Fast D) (hh : Fast H) (hv : Fast V) (hs : Fast S) (hm : Fast M) :
    Printed (fun z => lanes (D z) (H z) (V z) (S z) (M z)) := by
  have hsm := nplus hs hm
  exact (flat_printed hd _).extend
    ((flat_printed hh _).flip.restrict (flat_printed hv _) hsm) hd

theorem rearrange_printed {E : ∀ z, Layout (R z) (A z) (N z+((S z+M z)+H z))}
    (he : Printed E) (ha : Fast A) (hn : Fast N) (hs : Fast S) (hm : Fast M) (hh : Fast H) :
    Printed (fun z => rearrange (E z)) := by
  have hmh := nplus hm hh
  have hmh' := nplus hmh hn
  have hsm := nplus hs hm
  have h₁ := (flat_printed hsm H).restrict (flat_printed hs M) hm
  have h₂ := (flat_printed hn (fun z => S z + M z + H z)).flip.restrict h₁ hmh
  have h₃ := he.flip.restrict h₂ hmh'
  have h₄ := h₃.extend (flat_printed hmh' A).flip hs
  have h₅ := h₄.extend ((flat_printed hmh N).restrict (flat_printed hm H) hh) (nplus hs ha)
  exact h₅.extend (flat_printed hh N) (nplus (nplus hs ha) hm)

theorem body_printed (hd : Fast D) (hh : Fast H) (hv : Fast V) (hs : Fast S) (hm : Fast M)
    (ha : Fast A) (h : ∀ z, A z ≤ D z+V z) :
    Printed (fun z => body (D z) (H z) (V z) (S z) (M z) (A z) (h z)) := by
  have hn := nat_sub.comp ((nplus hd hv).pair ha)
  exact rearrange_printed
    ((lanes_printed hd hh hv hs hm).restrict (wide_printed ha h) hn) ha hn hs hm hh

end FourierSchur.ExteriorFlow.Dock

end
end

-- Main Swap Packet
section

/-! Aggregate errors coherently across all pairs of masks and inactive
letters. Mark and unmark each sector in a fresh register. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.MainSwap.Packet
open Model Control
open OriginalAlphabet (dataSize)
open OriginalAlphabet.ActiveKeys (Stamp)
open PulseSlot.Variable PulseSlot.Variable.Physical
open NandCompiler (zeros join)
open PulseCompact (defect)
open HaarLoops (States)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K p w n k l : ℕ} {dual : Bool} {y δ : ℝ}

abbrev extent (K p w : ℕ) := dataWidth K p w + 1

theorem fit (K p w : ℕ) : dataWidth K p w ≤ Masked.total K p w :=
  Nat.le_add_right _ ((K+K)*1)

def check (hk : 0 < K) (h : Masked.total K p w + 1 ≤ n) :
    Stamp n (extent K p w) :=
  Stamp.plan (Nat.add_pos_left hk K) (Nat.succ_pos 0)
    (show (K+K)*(digits p w+1) ≤ Masked.total K p w+0 from fit K p w) h

theorem pad_branch (h : Masked.total K p w ≤ n)
    (i : Sectors p w K) (x : Active i) :
    ReachPad ((fit K p w).trans h) (PulseRoutePlace.transport
      (wires K p w).symm (wordPart i x)) =
    ReachPad h (Masked.loaded K p w (registerPair (Stamp.entry i) (Stamp.exitWord i) x)) := by
  erw [← ReachPad_comp (fit K p w) h]
  have eq : ReachPad (fit K p w) = clean (dataWidth K p w) ((K+K)*1) :=
    ReachPad_add _
  erw [eq]
  rfl

def piece (h : Masked.total K p w ≤ n) (x : inputs p w K) (i : Sectors p w K) :=
  ReachPad h (Masked.loaded K p w
    (registerPair (Stamp.entry i) (Stamp.exitWord i) (wordsAt x i)))

theorem whole (h : Masked.total K p w ≤ n) (x : inputs p w K) :
    ∑ i, piece h x i = ReachPad ((fit K p w).trans h) (state x) := by
  unfold state encodeWords collect
  rw [map_sum]
  erw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (pad_branch h i (wordsAt x i)).symm

def tag (i : Sectors p w K) := Stamp.tagWord i (zeros 1)

theorem tag_injective (K p w : ℕ) : Function.Injective (fun i : Sectors p w K => tag i) := by
  intro i j h
  have he : (zeros 1,i) = (zeros 1,j) := Stamp.tag_injective K p w 1 h
  exact congrArg Prod.snd he

theorem stamped (hk : 0 < K) (h : Masked.total K p w+1 ≤ n) (x : inputs p w K)
    (i : Sectors p w K) :
    (check hk h).Stamped (tag i) (piece ((Nat.le_succ _).trans h) x i) := by
  have hs := Stamp.capture_frame (Nat.add_pos_left hk K) (Nat.succ_pos 0)
    1 le_rfl 0 (show Masked.total K p w+(0+1) ≤ n from h) (zeros 0) (zeros 1) i (wordsAt x i)
  have hz : join (zeros 0) (zeros 1) = zeros (0+1) := GridFlagAux.pack_zero (flat 0 1)
  dsimp only at hs
  rw [hz] at hs
  change (check hk h).Stamped (tag i)
    (ReachPad h (clean _ 1 (Masked.loaded K p w
      (registerPair (Stamp.entry i) (Stamp.exitWord i) (wordsAt x i))))) at hs
  rw [← ReachPad_add] at hs
  erw [ReachPad_comp] at hs
  exact hs

def Uses (F : Circuit n) (h : Masked.total K p w ≤ n) (dual : Bool) (y δ : ℝ) :=
  ∀ (i : Sectors p w K) (v : Active i), PaddedPhysical.SetZero v →
    let e := fun z => Masked.loaded K p w (registerPair (Stamp.entry i) (Stamp.exitWord i) z)
    ‖defect F h (e v) (e (OriginalAlphabet.VacuumGrid.target _ _ (2^p) (2^w) dual y v))‖
      ≤ ‖v‖*δ

theorem aggregate (hk : 0 < K) (h : Masked.total K p w + 1 ≤ n) (hδ : 0 ≤ δ)
    {F : Circuit n} (act : Uses F ((Nat.le_succ _).trans h) dual y δ)
    (x : inputs p w K) :
    let Z := (check hk h).protect F
    let h₀ := ((fit K p w).trans ((Nat.le_succ _).trans h)).trans
      (Nat.le_add_right n (extent K p w))
    let t := evolveAt dual y x
    ‖defect Z h₀ (state x) (state t)‖ ≤ ‖x‖*δ ∧
      ‖defect (dagger Z) h₀ (state t) (state x)‖ ≤ ‖x‖*δ := by
  intro Z h₀ t
  have h₁ := (Nat.le_succ _).trans h
  have hu := (check hk h).protect_estimate F tag (tag_injective K p w) (piece h₁ x)
    (piece h₁ t) (stamped hk h x) (stamped hk h t) (fun i => ‖wordsAt x i‖) hδ
    (fun i => act i (wordsAt x i) (allowed x i).1)
  have hm : Real.sqrt (∑ i, ‖wordsAt x i‖ ^ 2) = ‖x‖ := by
    rw [← collect_square]
    change Real.sqrt (‖encodeWords x‖^2) = _
    rw [encodeWords_norm]
    exact Real.sqrt_sq (norm_nonneg x)
  dsimp only at hu
  have pad (v : Space (dataWidth K p w)) :
      clean n (extent K p w) (ReachPad ((fit K p w).trans h₁) v) =
        ReachPad h₀ v := by
    rw [← ReachPad_add]
    exact ReachPad_comp ((fit K p w).trans h₁) (Nat.le_add_right _ _) v
  rw [whole,whole,hm] at hu
  erw [pad (state x),pad (state t)] at hu
  exact hu

end FourierSchur.MainSwap.Packet

end
end
