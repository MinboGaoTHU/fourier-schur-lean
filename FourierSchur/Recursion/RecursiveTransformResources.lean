import FourierSchur.Permutations.SignedTransposition
import FourierSchur.Permutations.SignCost
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.Recursion.RecursiveTransformMixed

-- Recursive Transform Resources
section

/-! Resource bounds for both directions of the actual interleaved gate
stream. All temporal and dimensional multiplicities are inferred from
the printed program. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open FourierSchur.Uniform (Instance params)
open Model QueryPhysical
open TransformReduction (Machine actual data)
open RowCircuitGenerator (Ticket clock valid entries restore directVolume)
open Recursion (radius)
open RowHalvingScale (Bounded)
open RowEncoding (script)
variable {K e : ℕ} {x : Instance} {V T : Machine} {lib : Library}
  {ts : Ticket → List ℕ}

theorem aggregate (K : ℕ) (hx : valid x) :
    let L := clock K x
    let rs := (entries K x).vals.map (restore L)
    RecursionNode.volume rs ≤ 2*L^6*x.1 ∧
      ∀ r ∈ rs, max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ radius x.1 (RowCircuitGenerator.width x) := by
  obtain ⟨p,ht,_⟩ := RowCircuitGenerator.public_precision K hx
  obtain ⟨hu,he,hL,_⟩ := RowCircuitGenerator.capacity K hx
  obtain ⟨_,hw,hw',hm⟩ := (RecursionNodePrint.usable_iff ..).mp hu
  have h := RecursionNode.basis_geometry ht hw hw' hm he zero_lt_one hL
  rw [← RowCircuitGenerator.tape_eq (p:=p) (A:=1) (by simpa using ht) hu] at h
  simp only [entries,(RowCircuitGenerator.cap hx).2.2.1]
  exact h

theorem expenses (hx : valid x)
    (ht : ∀ z ∈ (entries K x).vals, actual V T lib (clock K x) e z (ts z)) (b : Bool) :
    let L := clock K x
    let P := (L^2)^e
    let G := 2*L^6*x.1*P
    let port := radius x.1 (RowCircuitGenerator.width x) * (P:ℝ)
    let c := interleaved T K b x
    let l := script K x ts b
    ∃ g ≤ 2*x.1 + directVolume K x + G, Bounded G port l ∧
      Billed (Extended lib) c g l ∧ Billed (Extended lib) (dagger c) g l.reverse := by
  intro L P G port c l
  obtain ⟨hg,hr⟩ := aggregate K hx
  have hm := RowEncoding.total_fee (L:=L) (e:=e) (entries K x).vals
    (f:=amountFor L e) (fun _ _ => le_rfl)
  obtain ⟨g,hfee,hb⟩ := payment hx (marks K x b) ht
  rw [(RowCircuitGenerator.cap hx).2.2.1] at hb
  refine ⟨_,?_,?_,hb,hb.dagger⟩
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left (hfee.trans
      (Nat.add_le_add_left (hm.trans (Nat.mul_le_mul_right _ hg)) _)) _
  · have hp : l.Perm ((entries K x).vals.flatMap ts) := by
      obtain ⟨hh,he⟩ := protocol K x ts
      cases b
      · exact (show (script K x ts false).Perm _ from
          by rw [← he]; exact (List.reverse_perm _).trans hh)
      · exact hh
    constructor
    · rw [squares,(hp.map (fun j => j^2)).sum_eq]
      exact (RowEncoding.bound_sum (entries K x).vals ht).trans (Nat.mul_le_mul_right _ hg)
    · intro i hi
      obtain ⟨z,hz,hi⟩ := List.mem_flatMap.mp (hp.mem_iff.mp hi)
      exact ((ht z hz).1.bounded.2 i hi).trans
        (mul_le_mul_of_nonneg_right (hr _ (List.mem_map.mpr ⟨z,hz,rfl⟩)) (Nat.cast_nonneg _))

theorem counted (T : Machine) (K : ℕ) (hx : valid x) (b : Bool) :
    (interleaved T K b x).length =
      (RowCircuitGenerator.machine K (data T) x).length + directVolume K x := by
  rw [interleaved_length T K b hx,length_by_machine T K hx b]

theorem excess :
    ∃ J : ℝ, ∃ r : ℕ, 0 < J ∧ ∀ (T : Machine) (K : ℕ) (x : Instance), valid x → ∀ b,
      ((interleaved T K b x).length:ℝ) ≤
        (RowCircuitGenerator.machine K (data T) x).length + 2*x.1*(J*(clock K x:ℝ)^r) := by
  obtain ⟨J,r,hJ,ht⟩ := RowCircuitGenerator.volume_terminal
  refine ⟨J,r,hJ,?_⟩
  intro T K x hx b
  rw [counted T K hx b,Nat.cast_add]
  exact add_le_add le_rfl (ht K x hx)

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Leaf Enc
section

/-! The ordered encoder and its inverse at each public rectangle are
certified on a single physical circuit. Its Fourier keys are the very
three entries printed by the common-register machine. -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open Model
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (clock traversal valid den)
open RecursionNodePrint (Record usable usable_iff)
open RecursionNode (Site program)
open SmallUniform (rootQFT)
open RowEncoding (Lock)
open RecursiveCompiler.Direct.Hodge (base attached device Device)
open TransformReduction (Box)
variable {K d v L n M : ℕ} {x : Instance} {r : Record}

def Wired (L M d v : ℕ) (hd : 1 ≤ d) (B δ : ℝ) :=
  ∃ E : Box, Device (Lock bank) E M d v hd B δ
    ((plan L (d*v) v).map (fun a => a.2.2)) ∧
    ∃ zs : List (Interval bank E.1), ∃ c : Circuit E.1,
      Interval.fold zs c = E.2 ∧ zs.map Interval.code = plan L (d*v) v ∧
      (Interval.times zs c : ℝ) ≤ B ∧ E.2.length = Interval.times zs c + amount (plan L (d*v) v)

theorem wire {B δ : ℝ} {hd : 1 ≤ d} {E : Box}
    (h : Device (Lock bank) E M d v hd B δ ((plan L (d*v) v).map (fun a => a.2.2))) :
    Wired L M d v hd B δ := by
  obtain ⟨k,hk,hb,_⟩ := h.tickets
  obtain ⟨ps,hu,hg,hl,hv⟩ := MainSwap.Direct.trace hb
  have sync : ∀ a ∈ plan L (d*v) v, a.2.2.unpair.1 = a.1 := by
    simp [plan,slot]
  obtain ⟨zs,t,hr⟩ := Interval.gaps ps hv hl sync
  rw [← hu,← hg] at hr
  obtain ⟨hc,ht,hs⟩ := hr
  refine ⟨E,h,zs,t,hc,hs,by rw [ht]; exact hk,?_⟩
  rw [ht,RowEncoding.locked_length hb,amount,List.map_map]
  refine congrArg (fun v : ℕ => k+v) (congrArg List.sum ?_)
  exact List.map_congr_left (fun a ha =>
    congrArg (fun i => (bank i).2.length) (sync a ha))

theorem ordered :
    ∃ C J : ℝ, ∃ c e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ∀ r ∈ (traversal K x).vals, ∀ d v, Site.leaf d v ∈ program (clock K x) r.1 r.2.1 →
        let n := d*v
        let L := clock K x
        let δ := Real.exp (-(((r.2.2.1+7:ℕ):ℝ)*L))
        Located K x (n,v,den L) (n*J*(L:ℝ)^e) (δ/80) ∧
        ∀ M, 1 ≤ M → ∀ hd : 1 ≤ d, Wired L M d v hd (base M d v (C*n*(L:ℝ)^c)) δ := by
  obtain ⟨C,J,c,e,hJ,h⟩ := ledger
  refine ⟨C,J,c,e,hJ,?_⟩
  intro K x hx r hr d v hq n L δ
  obtain ⟨hu,he,_,ha⟩ := local_bounds hx hr
  have hh := h hu he (A:=r.2.2.1+7) (by omega) (by omega) hq
  refine ⟨locate hx hr hq hh.1,?_⟩
  intro M hm hd
  have h₂ := height hu hq
  obtain ⟨hl,hw,hw',hm'⟩ := (usable_iff ..).mp hu
  obtain ⟨hv,_,_,_,hc⟩ :=
    (RecursionNode.schedule (by omega : 4 ≤ clock K x) hw hw' hm').1 _ hq
  have ht := (hh.2 hd).1
  unfold RowRecursionLedger.Encoder RowRecursionChild.cap at ht
  rw [min_eq_right hc] at ht
  obtain ⟨E,hE⟩ := device hd (attached hm h₂ hv ht)
  exact wire (L:=L) hE

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Recursive Compiler Splice Roles
section

/-! Every valid permutation site has the required simultaneous width and square-root peak bound. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}

theorem raise_peak {n : ℕ} {C : Circuit n} {h : ℝ} (p : Paid lib C J X h) (h' : h≤H) :
    Paid lib C J X H := by
  obtain ⟨g,hg,l,hl,hb⟩ := p
  exact ⟨g,hg,l,⟨hl.1,fun z hz => (hl.2 z hz).trans h'⟩,hb⟩

def peak (L M d e : ℕ) := (3*min (d:ℝ) (Real.sqrt M))*(L:ℝ)^(2*e)

theorem shape (x : Input L M r w) (h : w≤d) :
    (M:ℝ)/r ≤ 3*min (d:ℝ) (Real.sqrt M) := by
  have hr : 0<(r:ℝ) := by exact_mod_cast (by have := (RowHalvingScale.data x).2.2.1;omega : 0<r)
  have hm : (M:ℝ) ≤ (r:ℝ)*w := by exact_mod_cast x.area
  have hw : (M:ℝ)/r ≤ w := (div_le_iff₀ hr).mpr (hm.trans_eq (mul_comm _ _))
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  apply le_min
  · have ht : (w:ℝ)≤d := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  by_cases hs : (r:ℝ) ≤ Real.sqrt M
  · have ht : (w:ℝ)≤3*(r:ℝ) := by exact_mod_cast x.narrow
    linarith
  have hu : (M:ℝ)/r ≤ Real.sqrt M := by
    rw [div_le_iff₀ hr]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) M),
      mul_le_mul_of_nonneg_left (le_of_not_ge hs) (Real.sqrt_nonneg (M:ℝ))]
  linarith [Real.sqrt_nonneg (M:ℝ)]

theorem peak_bound (x : Input L M r w) (h : w≤d) (e : ℕ) :
    ((M:ℝ)/r)*(L:ℝ)^(2*e) ≤ peak L M d e :=
  mul_le_mul_of_nonneg_right (shape x h) (by positivity)

def portFee (L M r w e : ℕ) :=
  Permutation.constant*(M*L^(2*(e+8))) + total L M r w

def siteFee (L M r w e : ℕ) :=
  portFee L M w r e + portFee L M r w e + (SignPost.cost M+SignSort.preCost M)

def gap (a : ℝ) (L : ℕ) := Real.exp (-a*L)

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Gate
section

/-! Compose the actual permutation circuits on the public physical table in both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}

def orient (T : Machine) (q : ℕ) (E : Cell) :=
  steps q E (Permutation.device T (exchanged q)) (Permutation.device T q)

theorem orient_print (ht : Printed T) (hu : Printed U) :
    Printed (fun q => orient T q (U q)) :=
  SignedTransposition.steps_print (E:=U) (P:=fun q => Permutation.device T (exchanged q)) (Q:=Permutation.device T) hu ((Permutation.device_print ht).reindex exchanged_fast)
    (Permutation.device_print ht)

theorem site_port (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (hw : w ≤ d) (i : ℕ) :
    let z := job L M r w ⌈a⌉₊ i
    Permutation.exact_output x (Permutation.device T z) a ∧
    Paid (joinBank table (L^2)) (Permutation.device T z).2
      (portFee L M r w e) (M*L^(2*(e+8))) (peak L M d e) := by
  obtain ⟨_,_,_,_,_,_,hz⟩ := Permutation.finish ht ho h ha hB x hx hL
  have g := hz i
  exact ⟨g.1,raise_peak g.2.1 (peak_bound x hw e)⟩

theorem oriented (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (y : Input L M w r) (hw : w ≤ d) (hr : r ≤ d)
    (i : ℕ) (he : Enc E M w r (by have := (RowHalvingScale.data y).2.2.1; omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J X (peak L M d e)) :
    let z := orient T (job L M r w ⌈a⌉₊ i) E
    Enc z M r w (by have := (RowHalvingScale.data x).2.2.1; omega)
      (δ+gap a L+gap a L) ∧
    bothWays (joinBank table (L^2)) z (J+siteFee L M r w e)
      (X+2*(M*L^(2*(e+8)))) (peak L M d e) := by
  have h₁ := (RowHalvingScale.data x).2.2.1
  have h₂ := (RowHalvingScale.data y).2.2.1
  obtain ⟨f,p⟩ := site_port ht ho h ha hB hx hL x hw i
  rw [Nat.mul_comm] at hx
  obtain ⟨g,q⟩ := site_port ht ho h ha hB hx hL y hr i
  dsimp only [orient]
  rw [exchanged_job]
  refine ⟨SignedTransposition.steps_port L r w ⌈a⌉₊ i h₁ h₂ (e:=E)
    (a:=Permutation.device T (job L M w r ⌈a⌉₊ i)) (b:=Permutation.device T (job L M r w ⌈a⌉₊ i))
    he (fun z => (g z).1) (fun z => (f z).1),?_⟩
  have hf := steps_paid (E:=E) (P:=Permutation.device T (job L M w r ⌈a⌉₊ i))
    (Q:=Permutation.device T (job L M r w ⌈a⌉₊ i)) L r w ⌈a⌉₊ i M hp q p
  apply Permutation.price hf
  · unfold siteFee;omega
  · omega

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Exit
section

/-! From an ordered encoder at full height to one complementary permutation call on the same wires. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}

open RecursionNodeTrans (fourier all_height)
open RectRegisters (W)

def terminal (p u : Cell) := chain p (directed u true)

theorem terminal_move (hm : 2≤M) {p u : Cell} (h : Enc p M M w (by omega) δ)
    (g : ∀ x : Domain M M w, Maps u (InitWires.src x.val) (permuted hm x) ε)
    (x : Domain M M w) :
    Maps (terminal p u) (fourier x) (InitWires.src x.val) (δ+ε) :=
  ((SignedTransposition.port_iff (c:=p) hm).mp h x).seq (g x).reverse

theorem terminal_action (hm : 2≤M) {p u : Cell} (h : Enc p M M w (by omega) δ)
    (g : ∀ x : Domain M M w, Maps u (InitWires.src x.val) (permuted hm x) ε) :
    ∃ hw : W M ≤ (terminal p u).1,
      Direct.Explicit.Restricted.Action (F:=directed (terminal p u) true) w hw (δ+ε) := by
  obtain ⟨y⟩ := SignedTransposition.domain_nonempty M M w
  obtain ⟨a,_,_⟩ := terminal_move hm h g y
  refine ⟨a,?_⟩
  rintro _ _ ⟨x,hx,rfl,rfl⟩ hn
  change ‖GateBounds.load (FourierCode.code M).input x‖ = 1 at hn
  rw [Coherent.load_norm] at hn
  have hs : InitPromise.support M w (⟨x,hn⟩ : InitLayout.Input M) := by
    intro q hq
    exact hx q (not_le.mpr (hq.resolve_left (not_lt.mpr (all_height q))))
  exact (terminal_move hm h g ⟨⟨x,hn⟩,hs⟩).reverse.choose_spec.choose_spec

end FourierSchur.RecursiveCompiler.Splice

end
end
