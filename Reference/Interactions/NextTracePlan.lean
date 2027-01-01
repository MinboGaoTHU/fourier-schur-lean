import Reference.Interactions.NextPrintGrid
import Reference.Interactions.LedgerChosen
import Reference.Interactions.NextBandFinish
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Recursion.RecursionNodeBatch

-- Interaction Layer Next Trace Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact routing around the charged schedule of a batched pulse.
The forward and adjoint estimates use one fixed workspace, and all
relative errors include that workspace. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open SmallUniform (widen widen_run widen_length)
open InteractionLayerPrice (Plan)
variable {X : Type} {A U S f : ℕ} {x y : X → Space n} {u v : X → Space m}
    {ε : ℝ}

namespace RouteBill

theorem exact_pad {n m S : ℕ} {x : X → Space n} {u : X → Space m}
    {c : Circuit U} (hx : n ≤ U) (hu : m ≤ U)
    (hc : ∀ i, run c (ReachPad hx (x i)) = ReachPad hu (u i))
    (hS : U ≤ S) (i : X) :
    run (widen hS c) (ReachPad (hx.trans hS) (x i)) =
      ReachPad (hu.trans hS) (u i) := by sorry

theorem norm_eq {n m S : ℕ} {x : X → Space n} {u : X → Space m}
    {c : Circuit S} (hx : n ≤ S) (hu : m ≤ S)
    (hc : ∀ i, run c (ReachPad hx (x i)) = ReachPad hu (u i))
    (i : X) : ‖x i‖ = ‖u i‖ := by sorry

theorem pulse {a b : Circuit S} {c : Circuit (m+A)}
    (hn : n ≤ S) (hm : m ≤ S) (hw : m+A ≤ S)
    (ha : ∀ i, run a (ReachPad hn (x i)) = ReachPad hm (u i))
    (hb : ∀ i, run b (ReachPad hn (y i)) = ReachPad hm (v i))
    (hc : Slot.correct A c u v ε) :
    ∀ i, ‖x i‖ = ‖y i‖ ∧
      ‖run (a ++ widen hw c ++ dagger b) (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ ε*‖x i‖ ∧
      ‖run (dagger (a ++ widen hw c ++ dagger b)) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤
        ε*‖y i‖ := by sorry

end RouteBill

def routedBudget (n f A M G : ℕ) := max (n+f+A) (f + capBill M*(2+G) + f)

theorem Installed.plan (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) (p : Plan (slotBits N) M d D f x y) :
    let width := n+f+A
    let budget := routedBudget n f A M G
    let err := accuracy (slotBits N) M d D δ
    ∃ c : Circuit width, ∃ l, Trace V lib N M d D budget (max 1 ((M:ℝ)/D)*G)
      ⟨width,c⟩ l ∧ c.length ≤ 2*f + capBill M*(2+G*(1+R)) ∧
      ∀ i, ‖x i‖ = ‖y i‖ ∧
        ‖run c (ReachPad (Nat.le_trans (Nat.le_add_right n f) (Nat.le_add_right _ A)) (x i)) -
          ReachPad (Nat.le_trans (Nat.le_add_right n f) (Nat.le_add_right _ A)) (y i)‖ ≤ err*‖x i‖ ∧
        ‖run (dagger c) (ReachPad (Nat.le_trans (Nat.le_add_right n f) (Nat.le_add_right _ A)) (y i)) -
          ReachPad (Nat.le_trans (Nat.le_add_right n f) (Nat.le_add_right _ A)) (x i)‖ ≤ err*‖y i‖ := by sorry

theorem Installed.plan_port [Fintype X] (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (p : Plan (slotBits N) M d D f
      (fun a : RectShift.UnitVec X => ∑ i, a.val i • x i)
      (fun a : RectShift.UnitVec X => ∑ i, a.val i • y i)) :
    ∃ c : Circuit (n+f+A), ∃ l, Trace V lib N M d D (routedBudget n f A M G)
      (max 1 ((M:ℝ)/D)*G) ⟨_,c⟩ l ∧
      c.length ≤ 2*f + capBill M*(2+G*(1+R)) ∧
      PortAction c x y (accuracy (slotBits N) M d D δ) := by sorry

/-- A routed coherent pulse at a common physical budget. Both directions
share the same wires and the second device ledger is exactly reversed. -/
theorem Installed.precise_plan [Fintype X] {t : ℕ} (h : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hg : G ≤ N^t) (hn : n ≤ M*N^t) (hf : f ≤ M*N^t)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (p : Plan (slotBits N) M d D f
      (fun a : RectShift.UnitVec X => ∑ i, a.val i • x i)
      (fun a : RectShift.UnitVec X => ∑ i, a.val i • y i)) :
    let B := M*N^(t+6)
    let H := max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)
    let ε := Real.exp (-(((1:ℝ)+4+6)+1+QueryPulseThreshold.pulseDegree ((1:ℝ)+4+6) 1 10)*N)
    ∃ c : Circuit (n+f+M*N^t), ∃ l,
      Trace V lib N M d D B H ⟨_,c⟩ l ∧ Trace V lib N M d D B H ⟨_,dagger c⟩ l.reverse ∧
      c.length ≤ B*(1+R) ∧ PortAction c x y ε ∧ PortAction (dagger c) y x ε := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Sort TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single gate printer on binary dimensions for stable sorting and its inverse -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {l z e d : ℕ → ℕ} {A B : ℕ → DataBank}

theorem stableCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => stableCost (z q) (e q) (d q)) := by sorry

theorem stableRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    TableRows (fun q => stableRows (l q) (z q) (e q) (d q) (A q) (B q)) := by sorry

theorem stableBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    BinaryBank (fun q => stableBank (l q) (z q) (e q) (d q) (A q) (B q)) := by sorry

theorem firstPort_fast (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => firstPort (e q) (d q)) := by sorry

theorem secondPort_fast (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => secondPort (e q) (d q)) := by sorry

theorem firstFree_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => firstFree (z q) (e q) (d q)) := by sorry

theorem visible_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => visible (z q) (e q) (d q)) := by sorry

theorem outputPort_fast (hz : Fast z) (he : Fast e) (hl : Fast l) (ha : BinaryBank A) :
    TableBits (fun q => outputPort (z q) (e q) (l q) (A q)) := by sorry

theorem sortedRows_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    TableRows (fun q => sortedRows (z q) (e q) (d q)) := by sorry

theorem sortedOutputs_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => sortedOutputs (z q) (e q) (d q)) := by sorry

theorem sortPhysical_uniform (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Uniform parameters (fun q => sortWidth (z q) (e q) (d q))
      (fun q => sortPhysical (z q) (e q) (d q)) := by sorry

def sortFamily (q : ℕ) := sortPhysical q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2
def sortSpace (q : ℕ) := sortWidth q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem sortFamily_tm : Uniform parameters sortSpace sortFamily ∧
    Uniform parameters sortSpace (fun q => dagger (sortFamily q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Menu
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The outer loop may have any polynomially bounded binary-indexed
alphabet list. It does not depend on occupancies of the quantum data. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot

def menu (c : ℕ) (j : ℕ → ℕ) := (List.range c).map j

abbrev menuBlock (M c : ℕ) (j : ℕ → ℕ) := orderedTable M (menu c j)

theorem menuBlock_eq (M c : ℕ) (j : ℕ → ℕ) :
    menuBlock M c j = (List.range c).flatMap (fun k => perAlphabet M (j k)) := by sorry

theorem menuBlock_space (p M c : ℕ) (j : ℕ → ℕ) :
    footprint p (menuBlock M c j) = ((List.range c).map (fun k => used p M (j k))).sum := by sorry

def ixMenu (c k : ℕ) := min k (c-1)

theorem ixMenu_eq {c k : ℕ} (h : k < c) : ixMenu c k = k := by sorry

theorem ixMenu_lt {c : ℕ} (h : 0 < c) (k : ℕ) : ixMenu c k < c := by sorry

section
variable {c M : ℕ}

def menuSegment (hM : 0 < M) (hc : 0 < c) (j : ℕ → ℕ) (k : ℕ) :
    Segment (menuBlock M c j) M (j (ixMenu c k)) where
  left := menuBlock M (ixMenu c k) j
  right := (range_split (ixMenu_lt hc k)).choose.flatMap (fun k => perAlphabet M (j k))
  positive := hM
  split := by
    rw [menuBlock_eq,menuBlock_eq]
    conv_lhs => rw [(range_split (ixMenu_lt hc k)).choose_spec]
    rw [List.flatMap_append,List.flatMap_cons,List.append_assoc]

theorem menu_sites (hM : 0 < M) (hc : 0 < c) (j : ℕ → ℕ) :
    (List.range c).flatMap (fun k => (menuSegment hM hc j k).sites) =
      (menuBlock M c j).attach := by sorry

theorem menu_jobs (hM : 0 < M) (hc : 0 < c) (j : ℕ → ℕ)
    (p n : ℕ) (hl : (menuBlock M c j).Nodup) :
    tableJobs p n hl = (List.range c).flatMap
      (fun k => (menuSegment hM hc j k).all p n hl) := by sorry

end

section
variable {α : Type} [Data α] {c p M k : α → ℕ} {j : α → ℕ → ℕ}

theorem menuBlock_fast (hp : Fast p) (hm : Fast M) (hc : Small c)
    (hj : Fast (fun q : α × ℕ => j q.1 q.2)) :
    Fast (fun q => footprint (p q) (menuBlock (M q) (c q) (j q))) := by sorry

theorem ixMenu_small (hc : Small c) (hk : Fast k) :
    Small (fun q => ixMenu (c q) (k q)) := by sorry

end

section
variable {c M p N D A n m : ℕ → ℕ} {j : ℕ → ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

theorem menuSegment_uniform (hv : Printed V) (hN : Fast N) (hD : Fast D) (hp : Fast p)
    (ha : Fast A) (hm : Fast M) (hc : Small c)
    (hj : Fast (fun z : ℕ × ℕ => j z.1 z.2)) (hM : ∀ q, 0 < M q) (hC : ∀ q, 0 < c q)
    (hl : ∀ q, (menuBlock (M q) (c q) (j q)).Nodup)
    (L : ∀ q, JobMap (span (p q) (n q) (menuBlock (M q) (c q) (j q))) (p q) (m q))
    (hn : Fast m) (ht' : Fast (fun q => (L q).shift))
    (h : ∀ q, 0 < m q+A q) :
    Uniform parameters (fun z : ℕ => m z.unpair.1+A z.unpair.1)
      (fun z => let q := z.unpair.1
        paddedProgram V (N q) (D q) (A q) (h q)
          (((menuSegment (hM q) (hC q) (j q) z.unpair.2).all (p q) (n q) (hl q)).map (L q).send)) := by sorry

theorem menu_printed (hv : Printed V) (hN : Fast N) (hD : Fast D) (hp : Fast p)
    (hn : Fast m) (ha : Fast A) (hm : Fast M) (hc : Small c)
    (hj : Fast (fun z : ℕ × ℕ => j z.1 z.2)) (hM : ∀ q, 0 < M q) (hC : ∀ q, 0 < c q)
    (hl : ∀ q, (menu (c q) (j q)).Nodup)
    (L : ∀ q, JobMap (span (p q) (n q) (menuBlock (M q) (c q) (j q))) (p q) (m q))
    (ht : Fast (fun q => (L q).shift))
    (h : ∀ q, 0 < m q+A q) :
    Printed (fun q => ⟨m q+A q,
      paddedProgram V (N q) (D q) (A q) (h q)
        ((tableJobs (p q) (n q) (orderedNodup (M q) (hl q))).map (L q).send)⟩) := by sorry

end
end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher Band
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep the installed gates during every signed query of the phase script. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model (Circuit)
open InteractionLayerLedger (digits cycles err evolveAll priceBound Forward wide_price wide_precision script)
open InteractionLayerLedger.Comb (band_price)
open InteractionLayerShare (collect live weight initial finalAmp gateCost)
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (Paid peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

open InteractionLayerNext (Installed)
open InteractionLayerNext.BandTree (BandRoute align table_depth)
variable {M d D N G R t g w : ℕ} {h δ : ℝ} {lib : Library} {X : Type}
    {V : ℕ → Σ n, Circuit n} [Nonempty (Fin d)]

theorem forward (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hV : Installed V lib N M D G R δ)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hg : gateCost M g ≤ M*N^t)
    (hr : BandRoute M d w D N 10 g (1+4) (by omega) X) :
    Forward (book V N M d D G) M d w N 10 D (priceBound M N 10 t (1+4))
      (priceBound M N 10 t (1+4)) (cap M G) (Real.exp (-(1+4)*N)) (by omega) X := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Small Uniform Chronology Sorted Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The single generated gate family copies the stable key, input index and payload then clears every temporary bit -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open RoutingRecord (padded)
open NandCompiler (ket)
variable {a b : ℕ} {x : RoutingRecord.Data a b m}

def initialValue (m a b : ℕ) (s : Bits (sortWidth m a b)) (i : ℕ) :=
  if h : i < firstFree m a b then
    s ((straightBank (firstFree m a b) (visible m a b) (stableCost m a b)).input ⟨i,h⟩) else false

def outputWire (m a b : ℕ) := flatOut (firstFree m a b) (visible m a b) (stableCost m a b)
def sortTemp (m a b : ℕ) := flatTemp (firstFree m a b) (visible m a b) (stableCost m a b)
def stableBit (a b : ℕ) (i : Fin m) (j : Fin (packedSize a b m+1)) : Fin (visible m a b+1) :=
  ⟨rowAddress (packedSize a b m+1) i.val j.val,Nat.lt_succ_of_lt (rowAddress_lt i.isLt j.isLt)⟩

def SortedInputs (x : RoutingRecord.Data a b m) (s : Bits (sortWidth m a b)) :=
  RecordInputs (initialValue m a b s) x (firstPort a b) (secondPort a b) ∧ ZeroOn (sortTemp m a b) s

def SortedOutput (x : RoutingRecord.Data a b m) (s y : Bits (sortWidth m a b)) (σ : Equiv.Perm (Fin m)) :=
  Frame (outputWire m a b) s y ∧ y (outputWire m a b (Fin.last _)) = s (outputWire m a b (Fin.last _)) ∧
    ∀ i j,
      let w := outputWire m a b (stableBit a b i j)
      y w = (s w ^^ (packedCell (RoutingRecord.tag x (σ i).val)).testBit j.val)

theorem restrict_record {v z : ℕ → Bool} {X Y : DataBank} (h : ReadyRows n a b m X Y)
    (hx : RecordInputs v x X Y) (hz : ∀ i < n, z i = v i) :
    RecordInputs z x X Y := by sorry

theorem sort_tape (s : Bits (sortWidth m a b)) (hs : SortedInputs x s) :
    ∃ v, (∀ i < firstFree m a b, v i = initialValue m a b s i) ∧
      Runs (firstFree m a b) (stableCost m a b) (sortedRows m a b) v ∧
      v (firstFree m a b) = false ∧
      ∀ σ, SortedBy x σ → ∀ i j,
        v (sortedOutputs m a b (stableBit a b i j).val) =
          (packedCell (RoutingRecord.tag x (σ i).val)).testBit j.val := by sorry

theorem reverse_exact {C : Circuit n} {v w : Space n} (h : run C v = w) : run (dagger C) w = v := by sorry

theorem sort_run (s : Bits (sortWidth m a b)) (hs : SortedInputs x s)
    (σ : Equiv.Perm (Fin m)) (hσ : SortedBy x σ) :
    ∃ y, SortedOutput x s y σ ∧ run (sortPhysical m a b) (ket s) = ket y ∧
      run (dagger (sortPhysical m a b)) (ket y) = ket s := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Two
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Enumerate the actual widths at a depth once each, merging equal
widths while preserving a nonempty list for every binary request. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot

def twoCount (f g : ℕ) := if f = g then 1 else 2
def twoEntry (f g k : ℕ) := if k = 0 then f else g
def two (f g : ℕ) := menu (twoCount f g) (twoEntry f g)

theorem twoCount_pos (f g : ℕ) : 0 < twoCount f g := by sorry

theorem two_eq (f g : ℕ) : two f g = if f = g then [f] else [f,g] := by sorry

theorem two_nodup (f g : ℕ) : (two f g).Nodup := by sorry

theorem two_length (f g : ℕ) : (two f g).length ≤ 2 := by sorry

theorem two_finset (f g : ℕ) : (two f g).toFinset = {f,g} := by sorry

section
variable {f g M p n : ℕ → ℕ}

theorem twoCount_small (hf : Fast f) (hg : Fast g) :
    Small (fun q => twoCount (f q) (g q)) := by sorry

theorem twoEntry_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun z : ℕ × ℕ => twoEntry (f z.1) (g z.1) z.2) := by sorry

theorem two_span_fast (hp : Fast p) (hn : Fast n) (hm : Fast M) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => span (p q) (n q) (orderedTable (M q) (two (f q) (g q)))) := by sorry

variable {V : ℕ → Σ n, Circuit n} {N D A : ℕ → ℕ}

theorem two_printed (hv : Printed V) (hN : Fast N) (hD : Fast D) (hp : Fast p) (hn : Fast n)
    (ha : Fast A) (hm : Fast M) (hf : Fast f) (hg : Fast g) (hM : ∀ q, 0 < M q)
    (h : ∀ q, 0 < span (p q) (n q) (orderedTable (M q) (two (f q) (g q)))+A q) :
    Printed (fun q =>
      ⟨span (p q) (n q) (orderedTable (M q) (two (f q) (g q)))+A q,
       paddedProgram V (N q) (D q) (A q) (h q)
         (tableJobs (p q) (n q) (orderedNodup (M q) (two_nodup (f q) (g q))))⟩) := by sorry

end
end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All capacities share one bank plan. No bound on device latency is
needed for the charged circuit or the sum of squared dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open InteractionLayerPanel (common_installed control_price)
open Model (Circuit)
open QueryPhysical (Library)
open InteractionLayerNext (Installed)
open InteractionLayerLedger (priceBound)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (collect live weight initial finalAmp)
open QueryPulseThreshold (callBits)
open InteractionLayerPrice (Paid peak)
open PhaseLogRetained (scale)
open PhaseLogResult (program)

variable {M d D w N G R t : ℕ} {h δ : ℝ} {lib : Library}
  {V : ℕ → Σ n, Circuit n}

theorem shared [Nonempty (Fin d)] (n p : ℕ) (hd : 2 ≤ d)
    (hc : RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hV : Installed V lib N M D G R δ) :
    Paid (book V N M d D G) (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4)) (cap M G)
      ((program n p (-1)).length * Real.exp (-((1:ℝ)+4)*N)) := by sorry

open RowHalvingPaid (rank shared_finish)

theorem sector : ∃ B : ℝ, 0 < B ∧
    ∀ {M d D w N G R t : ℕ} {h δ : ℝ} {lib : Library} {V : ℕ → Σ n, Circuit n},
    B ≤ N → ∀ hd : 2 ≤ d, RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩ →
    2 ≤ t → G ≤ N^t → Installed V lib N M D G R δ →
    RowHalvingScale.Sector (book V N M d D G) M d w (by omega) (Real.exp (-Real.pi*h))
      (M*N^rank 1 10 (4*t+51)) (M*N^rank 1 10 (4*t+51))
      (peak M M (M*G)) (Real.exp (-(N:ℝ))) := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Small Uniform Chronology Stable Query
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stable sorting at every binary parameter, in both directions on simultaneous inputs -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket)
variable {a b : ℕ}

def Ordered (x : RoutingRecord.Data a b m) (σ : Equiv.Perm (Fin m)) :=
  SortedBy x σ ∧ (∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) ∧
    (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j)

theorem stable_branch (x : RoutingRecord.Data a b m) (s : Bits (sortWidth m a b))
    (hs : SortedInputs x s) :
    ∃ σ y, Ordered x σ ∧ SortedOutput x s y σ ∧ run (sortPhysical m a b) (ket s) = ket y := by sorry

theorem stable_superposition {I : Type*} [Fintype I] (x : I → RoutingRecord.Data a b m)
    (s : I → Bits (sortWidth m a b)) (hs : ∀ i, SortedInputs (x i) (s i)) :
    ∃ σ : I → Equiv.Perm (Fin m), ∃ y : I → Bits (sortWidth m a b), (∀ i, Ordered (x i) (σ i) ∧ SortedOutput (x i) (s i) (y i) (σ i)) ∧
      ∀ μ : I → ℂ, run (sortPhysical m a b) (∑ i, μ i • ket (s i)) = ∑ i, μ i • ket (y i) ∧
        run (dagger (sortPhysical m a b)) (∑ i, μ i • ket (y i)) = ∑ i, μ i • ket (s i) := by sorry

def fullDescriptor (m a b : ℕ) : Σ n, Circuit n := ⟨sortWidth m a b,sortPhysical m a b⟩
theorem readDescriptor (m a b : ℕ) :
    let q := Nat.pair m (Nat.pair a b)
    (⟨sortSpace q,sortFamily q⟩ : Σ n, Circuit n) = fullDescriptor m a b := by sorry

theorem binary_sort :
    Uniform parameters sortSpace sortFamily ∧
    Uniform parameters sortSpace (fun q => dagger (sortFamily q)) ∧
    ∀ m a b,
      let q := Nat.pair m (Nat.pair a b)
      let w := packedSize a b m+1
      (⟨sortSpace q,sortFamily q⟩ : Σ n, Circuit n) = fullDescriptor m a b ∧
      (1 < m → (sortFamily q).length ≤ 25 + m * (w+24*(1+11*w)*SmallValid.bits m^2)) ∧
      (dagger (sortFamily q)).length = (sortFamily q).length ∧
      ∀ (x : RoutingRecord.Data a b m) (s : Bits (sortWidth m a b)), SortedInputs x s →
        ∃ σ y, Ordered x σ ∧ SortedOutput x s y σ ∧
          run (sortPhysical m a b) (ket s) = ket y ∧
          run (dagger (sortPhysical m a b)) (ket y) = ket s := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The unchanged length label is a true physical prefix. Every
active address is shifted by its width, including the all-zero branch. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot
open SmallCycleControl (registers)

def JobMap.prefixed (n p t : ℕ) : JobMap n p (t+n) :=
  ⟨t,Job.shift t,fun _ => rfl,fun _ => rfl,fun u z => ⟨z,rfl,Job.shift_val t u z⟩⟩

theorem bits_linear (N : ℕ) : bits N = bits 1 * N := by sorry

theorem bits_fast {N : ℕ → ℕ} (hN : Fast N) : Fast (fun q => bits (N q)) := by sorry

theorem shift_room (M u A : ℕ) : 0 < registers M + u + A := by sorry

def pairJobs (M p n f g : ℕ) :=
  (tableJobs p n (orderedNodup M (two_nodup f g))).map (Job.shift (registers M))

def sharedPair (V : ℕ → Σ n, Circuit n) (N D A M n f g : ℕ) : Σ n, Circuit n :=
  ⟨registers M + span (bits N) n (orderedTable M (two f g))+A,
   paddedProgram V N D A (shift_room M _ A) (pairJobs M (bits N) n f g)⟩

variable {V : ℕ → Σ n, Circuit n} {N D A M n f g : ℕ → ℕ}

theorem sharedPair_printed (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (ha : Fast A) (hm : Fast M) (hn : Fast n) (hf : Fast f) (hg : Fast g)
    (hM : ∀ q, 0 < M q) :
    Printed (fun q => sharedPair V (N q) (D q) (A q) (M q) (n q) (f q) (g q)) := by sorry

theorem sharedPair_run (V : ℕ → Σ n, Circuit n) (N D A M n f g : ℕ)
    (x : Space (sharedPair V N D A M n f g).1) :
    run (sharedPair V N D A M n f g).2 x =
      run (program V N D A (pairJobs M (bits N) n f g)) x := by sorry

theorem pairJobs_tags (M p n f g : ℕ) :
    (pairJobs M p n f g).map Job.tag =
      (orderedTable M (two f g)).map InteractionLayerRoute.Slot.key := by sorry

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A circuit family indexed only by public parameters. Both bills,
length, and coherent action are for the same family at all rates.
Classical selection here establishes existence and has no printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model (Circuit)
open InteractionLayerNext
open QueryPulseThreshold (base digits)

theorem points (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N₀, ExistsAt V t N₀ (degree t) := by sorry

theorem layer (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N₀, ∃ T, Layer61 V T t N₀ (degree t+t+1) ∧ Rows52 V T t N₀ (degree t+t+1) := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Small Uniform Chronology Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An addressed forward scan writing the last non-query record at every position -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {w : ℕ} {A : DataBank} {f : ℕ → ℕ} {v : ℕ → Bool}

def scanAddr (n w i : ℕ) := n+2+4*w*i
def scanBank (n w i : ℕ) := moved (scanAddr n w i)
def scanPrev (n w i : ℕ) :=
  if i = 0 then fixedWord n 0 else scanBank n w (i-1)
def scanRows (n w : ℕ) (f : ℕ → ℕ) (A : DataBank) :=
  concatAt 2 firstPair (tile (4*w) (fun i => moveRows (scanAddr n w i) (f i) (scanPrev n w i) (A i)))
def scanCost (m w : ℕ) := 2+4*w*m

theorem scanAddr_step (n w i : ℕ) : scanAddr n w (i+1) = scanAddr n w i+4*w := by sorry

theorem prev_safe (n w i : ℕ) : Accepts (scanAddr n w i) w (scanPrev n w i) := by sorry

theorem scan_safe (hA : Available (n+2) m w A) (hf : Accepts (n+2) m f) :
    Live n (scanCost m w) (scanRows n w f A) := by sorry

theorem scan_before (n m w : ℕ) : Available (n+scanCost m w) m w (scanBank n w) := by sorry

theorem scan_row (h : Runs n (scanCost m w) (scanRows n w f A) v) (i : ℕ) (hi : i < m) :
    Runs (scanAddr n w i) (4*w) (moveRows (scanAddr n w i) (f i) (scanPrev n w i) (A i)) v := by sorry

theorem scan_action {x : ℕ → ℕ} (h : Runs n (scanCost m w) (scanRows n w f A) v)
    (ht : ∀ i < m, v (f i) = true → x (i+1) = x i)
    (hf : ∀ i < m, v (f i) = false → Encodes v w (A i) (x (i+1))) (hz : x 0 = 0)
    (i : ℕ) (hi : i < m) : Encodes v w (scanBank n w i) (x (i+1)) := by sorry

variable {l d z : ℕ → ℕ}
theorem scanCost_fast (hz : Fast z) (hd : Fast d) :
    Fast (fun q => scanCost (z q) (d q)) := by sorry

theorem scanAddr_fast (hl : Fast l) (hd : Fast d) (hz : Fast z) :
    Fast (fun q => scanAddr (l q) (d q) (z q)) := by sorry

theorem scanBank_fast (hl : Fast l) (hd : Fast d) :
    BinaryBank (fun q => scanBank (l q) (d q)) := by sorry

theorem scanPrev_fast (hl : Fast l) (hd : Fast d) :
    BinaryBank (fun q => scanPrev (l q) (d q)) := by sorry

theorem scanRows_fast {B : ℕ → DataBank} {F : ℕ → ℕ → ℕ}
    (hl : Fast l) (hd : Fast d) (hf : TableBits F) (hB : BinaryBank B) :
    TableRows (fun q => scanRows (l q) (d q) (F q) (B q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Depth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print the shared physical pulse for one bisection depth, including
the unchanged length register. Depth zero covers a single alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot
open SmallCycleControl (registers)
open InteractionLayerShare (sizes)

def widthsAt (d e : ℕ) := two (lowerSize d e) (upperSize d e)

theorem widthsAt_perm {d e : ℕ} (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    (widthsAt d e).Perm (sizes d e).toList := by sorry

theorem widthsAt_root {d : ℕ} (hd : 0 < d) : widthsAt d 0 = [d] := by sorry

theorem widthsAt_valid {d e : ℕ} (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    (widthsAt d e).Nodup ∧ (widthsAt d e).length ≤ 2 ∧
      ∀ j ∈ widthsAt d e, 0 < j ∧ j ≤ d := by sorry

theorem tags_exact (M p n : ℕ) {d e : ℕ} (hd : 0 < d) (he : e ≤ Nat.clog 2 d) :
    ((pairJobs M p n (lowerSize d e) (upperSize d e)).map Job.tag).Perm
      (QueryCapacity.requests M (sizes d e)) := by sorry

def depthGrid (V : ℕ → Σ n, Circuit n) (t N D M d e n : ℕ) : Σ n, Circuit n :=
  sharedPair V N D (M*N^t) M n (lowerSize d e) (upperSize d e)

theorem depthGrid_run (V : ℕ → Σ n, Circuit n) (t N D M d e n : ℕ)
    (x : Space (depthGrid V t N D M d e n).1) :
    run (depthGrid V t N D M d e n).2 x =
      run (program V N D (M*N^t)
        (pairJobs M (bits N) n (lowerSize d e) (upperSize d e))) x := by sorry

theorem depthGrid_printed {V : ℕ → Σ n, Circuit n} {N D M d e n : ℕ → ℕ}
    (hv : Printed V) (t : ℕ) (hN : Fast N) (hD : Fast D)
    (hm : Fast M) (hd : Fast d) (he : Fast e) (hn : Fast n)
    (hM : ∀ q, 0 < M q) :
    Printed (fun q => depthGrid V t (N q) (D q) (M q) (d q) (e q) (n q)) := by sorry

def pulseKey (q e n : ℕ) := Nat.pair q (Nat.pair e n)

theorem pulseKey_fast {q e n : ℕ → ℕ} (hq : Fast q) (he : Fast e) (hn : Fast n) :
    Fast (fun z => pulseKey (q z) (e z) (n z)) := by sorry

def pulsePrinter (V : ℕ → Σ n, Circuit n) (t z : ℕ) : Σ n, Circuit n :=
  let q := z.unpair.1
  depthGrid V t (reqN q) (reqD q) (reqM q - 1 + 1) (reqd q)
    z.unpair.2.unpair.1 z.unpair.2.unpair.2

theorem pulsePrinter_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V) (t : ℕ) :
    Printed (pulsePrinter V t) := by sorry

theorem pulsePrinter_eq (V : ℕ → Σ n, Circuit n) (t N M d w D a b e n : ℕ)
    (hM : 0 < M) :
    pulsePrinter V t (pulseKey (request N M d w D a b) e n) =
      depthGrid V t N D M d e n := by sorry

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Delivery
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Three concrete banks, each shared over all positive lengths and the
    vacuum. The machine sees only the ordered list and public dimensions. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerRoute (table table_nodup rotating total)
open InteractionLayerEvolve (rects cutFrame cutWidth clocks)
open InteractionLayerShare (guarded Positive collect)
open QuerySegmentsLayer (Full)
open QueryCapacity (Pulse zone)
open SmallCycleControl (registers)
variable {M d w N R A : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

theorem ordered_one (M d : ℕ) : (orderedTable M (two d d)).Perm (table M {d}) := by sorry

theorem shared_turns (hi : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (e : X × Positive M → Fin (2*M) ≃ Sites M)
    (blank : Fin d) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
    {q w : X × Positive M → ℕ} {c : X × Positive M → Bool}
    {P Q : ∀ x, Fin (q x) → Finset (Sites M)}
    (h : ∀ x, Pulse (rects (P x) (Q x) d)) (he : ∀ x i, P x i ∪ Q x i ⊆ zone M (c x))
    (hw : ∀ x, w x ≤ D) (tag : X × Positive M → Bits n)
    (v : X × Positive M → Full M d)
    (hv : ∀ x U, guarded (w x) (e x) (P x) (Q x)
      (InteractionLayerEvolve.run Prod.fst (rects (P x) (Q x) d) D (τ x) U (v x))) (a : X → ℂ) :
    let hjs := two_nodup d d
    let enc := realize (bits N) n (orderedNodup M hjs) (ordered_one M d)
    delivered V lib N M d D G R A δ (sharedPair V N D A M n d d).2
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x) (v x)))
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (τ x) (v x)))) := by sorry

open QueryKey QueryCutLevel QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {f g : ℕ} {rs : QueryKey.Layer (Sites M) d}
  (hi : Installed V lib N M D G R δ) (hA : M*G ≤ A)
  (hd : 0 < d) (hD : d ≤ D)
  (hsize : ∀ j ∈ ({f,g} : Finset ℕ), 0 < j ∧ j ≤ d)
  (e : Fin (2*M) ≃ Sites M) (hl : Level m rs) (hr : Cuts rs)
  (hj : ∀ r ∈ rs, r.1.I.card ∈ ({f,g} : Finset ℕ))
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n) (u : X × Positive M → QueryFlow.Sector (sector e rs w))
  (a : X → ℂ)

theorem ordered_pair (M f g : ℕ) : (orderedTable M (two f g)).Perm (table M {f,g}) := by sorry

theorem two_card (f g : ℕ) : ({f,g} : Finset ℕ).card ≤ 2 := by sorry

include hi hA hd hD hsize hl hr hj hw ht

theorem shared_cuts :
    let enc := realize (bits N) (cutWidth n M d) (orderedNodup M (two_nodup f g))
      (ordered_pair M f g)
    delivered V lib N M d D G R A δ (sharedPair V N D A M (cutWidth n M d) f g).2
      (collect a fun x => enc (cutFrame (bits N) (clocks (τ x)) e rs m {f,g}
        (tag x) (QueryFlow.embed e _ (u x))))
      (collect a fun x => enc (cutFrame (bits N) (clocks (τ x)) e rs m {f,g}
        (tag x) (QueryPrecision.evolution (hamiltonian rs) D (τ x) (QueryFlow.embed e _ (u x))))) := by sorry

theorem shared_middle (i : Fin 3) :
    let enc := realize (bits N) (cutWidth n M d) (orderedNodup M (two_nodup f g))
      (ordered_pair M f g)
    let v (x : X × Positive M) := rotation (field rs) (-QuerySegments.sample i)
      (QueryFlow.embed e _ (u x))
    delivered V lib N M d D G R A δ (sharedPair V N D A M (cutWidth n M d) f g).2
      (collect a fun x => enc (cutFrame (bits N) (clocks (-τ x)) e rs m {f,g} (tag x) (v x)))
      (collect a fun x => enc (cutFrame (bits N) (clocks (-τ x)) e rs m {f,g}
        (tag x) (QueryPrecision.evolution (hamiltonian rs) D (-τ x) (v x)))) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Voucher Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual circuit admits a binary-computable width on every key.
No additional slot or ordinary gate is introduced. This establishes the
width field of Printed independently of gate-list enumeration. -/
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model Model.Generation EffectiveLibraryBits
open InteractionLayerNext SmallUniform
open scoped Classical

def room (e q : ℕ) := reqM q * reqN q ^ e

def fit (v : Σ n, Circuit n) (B : ℕ) : Circuit B :=
  if h : v.1 ≤ B then widen h v.2 else []

def fixed (T : ℕ → Σ n, Circuit n) (e q : ℕ) : Σ n, Circuit n :=
  ⟨room e q, fit (T q) (room e q)⟩

theorem room_fast (e : ℕ) : Fast (room e) := by sorry

theorem room_at (e N M d w D a b : ℕ) :
    room e (request N M d w D a b) = M*N^e := by sorry

theorem fit_exact (v : Σ n, Circuit n) {B : ℕ} (h : v.1 ≤ B) :
    (⟨B,fit v B⟩ : Σ n, Circuit n) = ⟨B,widen h v.2⟩ ∧
    (fit v B).length = v.2.length := by sorry

theorem fixed_exact (T : ℕ → Σ n, Circuit n) {e N M d w D a b : ℕ}
    (h : (T (request N M d w D a b)).1 ≤ M*N^e) :
    let q := request N M d w D a b
    fixed T e q = ⟨M*N^e,widen h (T q).2⟩ ∧ (fixed T e q).2.length = (T q).2.length := by sorry

theorem fixed_layer {V T : ℕ → Σ n, Circuit n} {t N₀ e : ℕ}
    (ht : Layer61 V T t N₀ e) : Layer61 V (fixed T e) t N₀ e := by sorry

theorem binary_width (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (N₀ e : ℕ) (T : ℕ → Σ n, Circuit n),
      Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = reqM q * reqN q ^ e) ∧
      Layer61 V T t N₀ e ∧ Rows52 V T t N₀ e := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Small Uniform Chronology Recent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The scan selects exactly the last update in SortedJoin's sorted prefix at every record -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open SortedJoin (Input Found Row stream key row updateBit scanAt)
open PrefixCircuit (recent accumulated update)
variable {a b : ℕ} {A : DataBank} {v : ℕ → Bool} {x : Input a b m} {σ : Equiv.Perm (Fin m)}

def reportWidth (a b : ℕ) := b+(a+1)
def reportNumber (y : Found a b) := field b (field a y.1.toNat y.2.1.val) y.2.2.val
def recentNumber (x : Input a b m) (i : ℕ) :=
  reportNumber (recent (SortedJoin.empty a b) (stream x) i)

theorem report_bound (y : Found a b) : reportNumber y < 2^reportWidth a b := by sorry

theorem last_number (x : Input a b m) (i : ℕ) :
    recentNumber x (i+1) = reportNumber (scanAt x i) := by sorry

theorem origin_zero (x : Input a b m) : recentNumber x 0 = 0 := by sorry

def recordFlag (b m : ℕ) (A : DataBank) (i : ℕ) := keyBank b m A i 0
def writeReport (n m a b : ℕ) (A : DataBank) (i : ℕ) :=
  joinAt b (A i) (joinAt a (beyond 1 (keyBank b m A i)) (fixedWord n 1))

theorem plainKey {B : ℕ → ℕ} {u : RoutingRecord.Word (a+1)}
    (h : Encodes v (a+1) B u.val) : Encodes v a (beyond 1 B) (key u).val := by sorry

theorem flag_value (h : StableValues v x σ A) (i : Fin m) :
    v (recordFlag b m A i.val) = (x (σ i)).1.val.testBit 0 := by sorry

theorem scan_skip (hs : SortedBy x σ) (h : StableValues v x σ A) (i : Fin m)
    (hu : v (recordFlag b m A i.val) = true) :
    recentNumber x (i.val+1) = recentNumber x i.val := by sorry

theorem scan_new (hs : SortedBy x σ) (h : StableValues v x σ A) (hz : FixedPair v n)
    (i : Fin m) (hu : v (recordFlag b m A i.val) = false) :
    Encodes v (reportWidth a b) (writeReport n m a b A i.val) (recentNumber x (i.val+1)) := by sorry

def recentRows (n m a b : ℕ) (A : DataBank) :=
  scanRows n (reportWidth a b) (recordFlag b m A) (writeReport n m a b A)
def recentCost (m a b : ℕ) := scanCost m (reportWidth a b)
def recentBank (n a b : ℕ) := scanBank n (reportWidth a b)

theorem recent_action (hs : SortedBy x σ) (h : StableValues v x σ A)
    (he : Runs n (recentCost m a b) (recentRows n m a b A) v) (i : Fin m) :
    Encodes v (reportWidth a b) (recentBank n a b i.val) (reportNumber (scanAt x i.val)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Direction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary input selects forward, inverse, conjugate, or
inverse conjugate, with the same physical depth and scratch bank. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
namespace Slot
open OriginalAlphabet.Hot.Actual (pair_nat bool_nat)

def reflectCall (v : Σ n, Circuit n) : Σ n, Circuit n :=
  ⟨v.1,v.2.map QuerySegmentsConjugate.gate⟩

def undoCall (v : Σ n, Circuit n) : Σ n, Circuit n := ⟨v.1,dagger v.2⟩

def selectCall (v : Σ n, Circuit n) (c b : Bool) : Σ n, Circuit n :=
  let w := if c then reflectCall v else v
  if b then undoCall w else w

theorem selectCall_width (v : Σ n, Circuit n) (c b : Bool) :
    (selectCall v c b).1 = v.1 := by sorry

theorem selectCall_length (v : Σ n, Circuit n) (c b : Bool) :
    (selectCall v c b).2.length = v.2.length := by sorry

theorem undoCall_printed {U : ℕ → Σ n, Circuit n} (hu : Printed U) :
    Printed (fun q => undoCall (U q)) := by sorry

theorem selectCall_printed {U : ℕ → Σ n, Circuit n} {c b : ℕ → Bool}
    (hu : Printed U) (hc : Fast c) (hb : Fast b) :
    Printed (fun q => selectCall (U q) (c q) (b q)) := by sorry

def selectKey (q : ℕ) (c b : Bool) := Nat.pair q (Nat.pair c.toNat b.toNat)

theorem selectKey_fast {q : ℕ → ℕ} {c b : ℕ → Bool}
    (hq : Fast q) (hc : Fast c) (hb : Fast b) :
    Fast (fun z => selectKey (q z) (c z) (b z)) := by sorry

def selectPrinter (V : ℕ → Σ n, Circuit n) (t z : ℕ) : Σ n, Circuit n :=
  selectCall (pulsePrinter V t z.unpair.1)
    (decide (z.unpair.2.unpair.1 = 1)) (decide (z.unpair.2.unpair.2 = 1))

theorem selectPrinter_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V) (t : ℕ) :
    Printed (selectPrinter V t) := by sorry

theorem selectPrinter_eq (V : ℕ → Σ n, Circuit n) (t N M d w D a b e n : ℕ)
    (c inv : Bool) (hM : 0 < M) :
    selectPrinter V t (selectKey (pulseKey (request N M d w D a b) e n) c inv) =
      selectCall (depthGrid V t N D M d e n) c inv := by sorry

/-- The outer input remains exactly the seven-field request. Any local
indices computed from it are paired only internally. -/
def onRequest (V : ℕ → Σ n, Circuit n) (t : ℕ) (e n : ℕ → ℕ) (c b : ℕ → Bool) (q : ℕ) :=
  selectPrinter V t (selectKey (pulseKey q (e q) (n q)) (c q) (b q))

theorem onRequest_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V) (t : ℕ)
    {e n : ℕ → ℕ} {c b : ℕ → Bool} (he : Fast e) (hn : Fast n) (hc : Fast c) (hb : Fast b) :
    Printed (onRequest V t e n c b) := by sorry

theorem onRequest_eq (V : ℕ → Σ n, Circuit n) (t N M d w D a b : ℕ)
    (e n : ℕ → ℕ) (c inv : ℕ → Bool) (hM : 0 < M) :
    let q := request N M d w D a b
    onRequest V t e n c inv q = selectCall (depthGrid V t N D M d (e q) (n q)) (c q) (inv q) := by sorry

theorem constant_request_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V)
    (t e n : ℕ) (c inv : Bool) :
    Printed (onRequest V t (fun _ => e) (fun _ => n) (fun _ => c) (fun _ => inv)) := by sorry

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Depth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One printed depth of the bisection, with a separate rectangle list,
    parent sector, orientation and pulse time on each input branch. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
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

theorem Runs.pointwise {l : List (Job n p)} {x y : X → Space n}
    (h : ∀ i, Runs D l (fun _ : Unit => x i) (fun _ => y i)) :
    Runs D l x y := by sorry

variable {b : ℕ}
  (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t) (hd : 0 < d) (hD : d ≤ D)
  (hb : b ≤ Nat.clog 2 d)
  (e : X × Positive M → Fin (2*M) ≃ Sites M)
  {rs : X × Positive M → QueryKey.Layer (Sites M) d}
  (hl : ∀ i, Level m (rs i)) (hr : ∀ i, Cuts (rs i))
  (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n)
  (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
include hi hg hd hD hb hl hr hj hw ht

theorem depth_cut :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) := by sorry

theorem depth_middle (k : Fin 3) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    let v (i : X × Positive M) := rotation (field (rs i)) (-QuerySegments.sample k)
      (QueryFlow.embed (e i) _ (u i))
    delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (v i)))
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (-τ i) (v i)))) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Depth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printed depth schedule carries the length register unchanged.
Its two possible alphabet sizes share each query slot across all lengths. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open SmallCycleControl (registers)
open Slot (pairJobs sharedPair depthGrid pulseKey pulsePrinter)
variable {t e f A : ℕ}

namespace Installed

theorem shared_pair (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hj : ∀ j ∈ Slot.two f g, 0 < j ∧ j ≤ d) (n : ℕ) (hA : M*G ≤ A) :
    let u := sharedPair V N D A M n f g
    let B := registers M+n+A+capBill M*(2+G)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*G) u l) ∧
      u.2.length ≤ capBill M*(2+G*(1+R)) := by sorry

theorem depth_trace (h : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (he : e ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t) (hn : n ≤ M*N^t) :
    let u := depthGrid V t N D M d e n
    let B := M*N^(t+6)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u l) ∧
      u.2.length ≤ B*(1+R) := by sorry

end Installed

/-- The very same two-sided binary printer meets all budgets throughout
the shared pulse at any legal depth and any spectator width in range. -/
theorem pulse_printer_trace (hV : Printed V) (t : ℕ) :
    Printed (pulsePrinter V t) ∧
      ∀ N M d w D a b e n : ℕ, ∀ lib G R δ,
      Installed V lib N M D G R δ → 0 < d → d ≤ D → e ≤ Nat.clog 2 d →
      (M:ℝ) ≤ Real.exp N → G ≤ N^t → n ≤ M*N^t →
      let u := pulsePrinter V t (pulseKey (request N M d w D a b) e n)
      let B := M*N^(t+6)
      (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u l) ∧
        u.2.length ≤ B*(1+R) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Recent TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All fields of the prefix scan are safe and computable on their binary indices -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
variable {a b : ℕ} {A : DataBank}

def BookReady (n a b m : ℕ) (A : DataBank) := Available n m (packedSize a b m+1) A

theorem fields_ready (h : BookReady n a b m A) (i : ℕ) (hi : i < m) :
    Accepts n b (A i) ∧ Accepts n (bits (m+1)) (placeBank b A i) ∧
      Accepts n a (keyBank b m A i) := by sorry

theorem recent_safe (h : BookReady n (a+1) b m A) :
    Live n (recentCost m a b) (recentRows n m a b A) := by sorry

theorem recent_before (n a b m : ℕ) :
    Available (n+recentCost m a b) m (reportWidth a b) (recentBank n a b) := by sorry

variable {l z e d : ℕ → ℕ} {B : ℕ → DataBank}

theorem placeBank_fast (hd : Fast d) (hb : BinaryBank B) :
    BinaryBank (fun q => placeBank (d q) (B q)) := by sorry

theorem keyBank_fast (hd : Fast d) (hz : Fast z) (hb : BinaryBank B) :
    BinaryBank (fun q => keyBank (d q) (z q) (B q)) := by sorry

theorem recordFlag_fast (hd : Fast d) (hz : Fast z) (hb : BinaryBank B) :
    TableBits (fun q => recordFlag (d q) (z q) (B q)) := by sorry

theorem reportWidth_fast (he : Fast e) (hd : Fast d) :
    Fast (fun q => reportWidth (e q) (d q)) := by sorry

theorem writeReport_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) (hb : BinaryBank B) :
    BinaryBank (fun q => writeReport (l q) (z q) (e q) (d q) (B q)) := by sorry

theorem recentRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) (hb : BinaryBank B) :
    TableRows (fun q => recentRows (l q) (z q) (e q) (d q) (B q)) := by sorry

theorem recentBank_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => recentBank (l q) (e q) (d q)) := by sorry

theorem recentCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => recentCost (z q) (e q) (d q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Slot Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The public query key, price and norm guarantee of a printed depth.
    Its power of N covers the length label and the entire compact bank,
    including work wires, all slots, and all copies of physical calls. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerEvolve (cutFrame cutWidth clocks)
open InteractionLayerShare (Positive collect sizes)
open SmallCycleControl (registers)
open QueryCutLevel QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerWire (hamiltonian)
variable {M d N R w : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

def tolerance (N : ℕ) :=
  Real.exp (-(((1:ℝ)+4+6)+1+QueryPulseThreshold.pulseDegree ((1:ℝ)+4+6) 1 10)*N)

def certifies (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D R t : ℕ)
    (u : Σ n, Circuit n) (x y : X → Space n) : Prop :=
  let B := M*N^(t+6)
  (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u l) ∧
  u.2.length ≤ B*(1+R) ∧
  ∃ hn : n ≤ u.1, ∀ i, ‖x i‖ = ‖y i‖ ∧
    ‖run u.2 (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ tolerance N * ‖x i‖ ∧
    ‖run (dagger u.2) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤ tolerance N * ‖y i‖

theorem delivered_certifies (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    {x y : X → Space n} {c : Circuit (n + M*N^t)}
    (ht : ∃ l, Trace V lib N M d D (M*N^(t+6)) (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6))
      ⟨n + M*N^t, c⟩ l)
    (h : delivered V lib N M d D G R (M*N^t) δ c x y) :
    certifies V lib N M d D R t ⟨n+M*N^t, c⟩ x y := by sorry

theorem depth_precision (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 0 < d) (hD : d ≤ D) (hb : b ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N) (hn : n ≤ M*N^t)
    {x y : X → Space (registers M + span (bits N) n (orderedTable M (widthsAt d b)))}
    (h : delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b n).2 x y) :
    certifies V lib N M d D R t (depthGrid V t N D M d b n) x y := by sorry

theorem printed_cut (hv : Printed V)
    (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 0 < d) (hD : d ≤ D) (hb : b ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    (hn : cutWidth n M d ≤ M*N^t)
    (e : X × Positive M → Fin (2*M) ≃ Sites M)
    {rs : X × Positive M → QueryKey.Layer (Sites M) d}
    (hl : ∀ i, Level m (rs i)) (hr : ∀ i, Cuts (rs i))
    (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
    (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
    (tag : X × Positive M → Bits n)
    (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
    (num den : ℕ) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    Printed (pulsePrinter V t) ∧
    certifies V lib N M d D R t
      (pulsePrinter V t (pulseKey (request N M d w D num den) b (cutWidth n M d)))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) := by sorry

theorem printed_middle (hv : Printed V)
    (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 0 < d) (hD : d ≤ D) (hb : b ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    (hn : cutWidth n M d ≤ M*N^t)
    (e : X × Positive M → Fin (2*M) ≃ Sites M)
    {rs : X × Positive M → QueryKey.Layer (Sites M) d}
    (hl : ∀ i, Level m (rs i)) (hr : ∀ i, Cuts (rs i))
    (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
    (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
    (tag : X × Positive M → Bits n)
    (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
    (num den : ℕ) (k : Fin 3) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    let v (i : X × Positive M) := ModeDecomposition.rotation (InteractionLayerWire.field (rs i))
      (-QuerySegments.sample k) (QueryFlow.embed (e i) _ (u i))
    Printed (pulsePrinter V t) ∧
    certifies V lib N M d D R t
      (pulsePrinter V t (pulseKey (request N M d w D num den) b (cutWidth n M d)))
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (v i)))
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (-τ i)
          (v i)))) := by sorry

open InteractionLayerRoute (rotating total)
open InteractionLayerEvolve (rects)
open InteractionLayerShare (guarded)
open QuerySegmentsLayer (Full)
open QueryCapacity (Pulse zone)

theorem depthGrid_root (V : ℕ → Σ n, Circuit n) (t N D M n : ℕ) (hd : 0 < d) :
    depthGrid V t N D M d 0 n = sharedPair V N D (M*N^t) M n d d := by sorry

theorem printed_turns (hv : Printed V)
    (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 0 < d) (hD : d ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N) (hn : n ≤ M*N^t)
    (e : X × Positive M → Fin (2*M) ≃ Sites M)
    (blank : Fin d) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
    {q w : X × Positive M → ℕ} {c : X × Positive M → Bool}
    {P Q : ∀ x, Fin (q x) → Finset (Sites M)}
    (h : ∀ x, Pulse (rects (P x) (Q x) d)) (hef : ∀ x i, P x i ∪ Q x i ⊆ zone M (c x))
    (hw : ∀ x, w x ≤ D) (tag : X × Positive M → Bits n)
    (v : X × Positive M → Full M d)
    (hvf : ∀ x U, guarded (w x) (e x) (P x) (Q x)
      (InteractionLayerEvolve.run Prod.fst (rects (P x) (Q x) d) D (τ x) U (v x))) (a : X → ℂ) (W num den : ℕ) :
    let hjs := two_nodup d d
    let enc := realize (bits N) n (orderedNodup M hjs) (ordered_one M d)
    Printed (pulsePrinter V t) ∧
    certifies V lib N M d D R t (pulsePrinter V t (pulseKey (request N M d W D num den) 0 n))
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x) (v x)))
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (τ x) (v x)))) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Direction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Four binary choices on a shared gate list, accounted for in execution order. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model QueryPhysical Control OriginalAlphabet
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

open Slot (selectCall selectPrinter selectKey pulseKey)

theorem Trace.selectCall {v : Σ n, Circuit n} (h : Trace V lib N M d D B H v l)
    (c inv : Bool) :
    Trace V lib N M d D B H (Slot.selectCall v c inv) (if inv then l.reverse else l) := by sorry

/-- The bill for a base pulse is shared among all four choices. Reversing
the circuit also reverses the physical order of device calls. -/
theorem select_printer_trace (hV : Printed V) (t : ℕ) :
    Printed (selectPrinter V t) ∧
      ∀ N M d w D a b e n : ℕ, ∀ lib G R δ,
      Installed V lib N M D G R δ → 0 < d → d ≤ D → e ≤ Nat.clog 2 d →
      (M:ℝ) ≤ Real.exp N → G ≤ N^t → n ≤ M*N^t →
      ∃ l : List ℕ, ∀ c inv : Bool,
      let u := selectPrinter V t (selectKey (pulseKey (request N M d w D a b) e n) c inv)
      let B := M*N^(t+6)
      Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u
        (if inv then l.reverse else l) ∧ u.2.length ≤ B*(1+R) := by sorry

open EffectiveLibraryBits

/-- Reindex the very same directed pulses on the seven-field external key. -/
theorem on_request_trace (hV : Printed V) (t : ℕ)
    {e n : ℕ → ℕ} {c inv : ℕ → Bool} (he : Fast e) (hn : Fast n)
    (hc : Fast c) (hi : Fast inv) :
    Printed (Slot.onRequest V t e n c inv) ∧
      ∀ N M d w D a b : ℕ, ∀ lib G R δ,
      let q := request N M d w D a b
      Installed V lib N M D G R δ → 0 < d → d ≤ D → e q ≤ Nat.clog 2 d →
      (M:ℝ) ≤ Real.exp N → G ≤ N^t → n q ≤ M*N^t →
      let u := Slot.onRequest V t e n c inv q
      let B := M*N^(t+6)
      (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) u l) ∧
        u.2.length ≤ B*(1+R) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Archive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Restore the sorted scan to its original order by sorting on the saved positions -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open SortedJoin (Input scanAt predecessor)
variable {a b : ℕ} {A : DataBank} {v : ℕ → Bool} {x : Input a b m} {σ : Equiv.Perm (Fin m)}

theorem perm_ident (e : Equiv.Perm (Fin m)) (h : Monotone e) (i : Fin m) : e i = i := by sorry

def archive (x : Input a b m) (σ : Equiv.Perm (Fin m)) :
    RoutingRecord.Data (bits (m+1)) (reportWidth a b) m := fun i =>
  (⟨(σ i).val,((σ i).isLt.trans (Nat.lt_succ_self _)).trans_le
    (Nat.le_pow_clog (by decide : 1 < 2) _)⟩,⟨reportNumber (scanAt x i.val),report_bound _⟩)

theorem archive_ready (h : BookReady n (a+1) b m A) :
    ReadyRows (n+recentCost m a b) (bits (m+1)) (reportWidth a b) m
      (placeBank b A) (recentBank n a b) := by sorry

theorem archive_read (hs : SortedBy x σ) (h : StableValues v x σ A)
    (he : Runs n (recentCost m a b) (recentRows n m a b A) v) :
    RecordInputs v (archive x σ) (placeBank b A) (recentBank n a b) := by sorry

def archiveCost (m a b : ℕ) := stableCost m (bits (m+1)) (reportWidth a b)
def archiveRows (n m a b : ℕ) (A : DataBank) :=
  stableRows (n+recentCost m a b) m (bits (m+1)) (reportWidth a b) (placeBank b A) (recentBank n a b)
def archiveBank (n m a b : ℕ) (A : DataBank) :=
  stableBank (n+recentCost m a b) m (bits (m+1)) (reportWidth a b) (placeBank b A) (recentBank n a b)

theorem archive_output (hs : SortedBy x σ) (h : StableValues v x σ A)
    (he : Runs n (recentCost m a b) (recentRows n m a b A) v)
    (hu : Runs (n+recentCost m a b) (archiveCost m a b) (archiveRows n m a b A) v) (i : Fin m) :
    Encodes v (reportWidth a b) (archiveBank n m a b A i.val) (reportNumber (predecessor x i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology History
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Every stable predecessor answer in original record order -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open SortedJoin (Input predecessor)
variable {a b : ℕ} {X Y : DataBank} {v : ℕ → Bool} {x : Input a b m}

def historyCost (m a b : ℕ) := stableCost m (a+1) b + (recentCost m a b + archiveCost m a b)
def historyRows (n m a b : ℕ) (X Y : DataBank) :=
  let z := n+stableCost m (a+1) b
  let A := stableBank n m (a+1) b X Y
  concatAt (stableCost m (a+1) b) (stableRows n m (a+1) b X Y)
    (concatAt (recentCost m a b) (recentRows z m a b A) (archiveRows z m a b A))
def historyBank (n m a b : ℕ) (X Y : DataBank) :=
  archiveBank (n+stableCost m (a+1) b) m a b (stableBank n m (a+1) b X Y)

theorem history_safe (h : ReadyRows n (a+1) b m X Y) :
    Live n (historyCost m a b) (historyRows n m a b X Y) := by sorry

theorem history_before (h : ReadyRows n (a+1) b m X Y) :
    Available (n+historyCost m a b) m (reportWidth a b) (historyBank n m a b X Y) := by sorry

theorem history_action (hx : RecordInputs v x X Y)
    (h : Runs n (historyCost m a b) (historyRows n m a b X Y) v) (i : Fin m) :
    Encodes v (reportWidth a b) (historyBank n m a b X Y i.val) (reportNumber (predecessor x i)) := by sorry

variable {l z e d : ℕ → ℕ} {B C : ℕ → DataBank}

theorem archiveCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => archiveCost (z q) (e q) (d q)) := by sorry

theorem archiveRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) (hb : BinaryBank B) :
    TableRows (fun q => archiveRows (l q) (z q) (e q) (d q) (B q)) := by sorry

theorem archiveBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) (hb : BinaryBank B) :
    BinaryBank (fun q => archiveBank (l q) (z q) (e q) (d q) (B q)) := by sorry

theorem historyCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => historyCost (z q) (e q) (d q)) := by sorry

theorem historyRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) :
    TableRows (fun q => historyRows (l q) (z q) (e q) (d q) (B q) (C q)) := by sorry

theorem historyBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) :
    BinaryBank (fun q => historyBank (l q) (z q) (e q) (d q) (B q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Check an exact match with a predecessor validity bit by two strict comparisons -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {a c x y : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

def hitBody (n x y c i : ℕ) : Step :=
  if i = 0 then nand x x else
  if i = 1 then nand y y else
  if i = 2 then nand n (n+1) else
  if i = 3 then nand (n+2) (n+2) else
  if i = 4 then nand (n+3) c else
  nand (n+4) (n+4)
theorem hit_safe (hx : x < n) (hy : y < n) (hc : c < n) :
    Live n 6 (hitBody n x y c) := by sorry

theorem hit_result (h : Runs n 6 (hitBody n x y c) v) :
    v (n+5) = (v c && !v x && !v y) := by sorry

def exactCost (a : ℕ) := (1+7*a)+((1+7*a)+6)
def exactRows (n a : ℕ) (X Y : ℕ → ℕ) (c : ℕ) :=
  let s := 1+7*a
  concatAt s (compareRows n X Y)
    (concatAt s (compareRows (n+s) Y X) (hitBody (n+s+s) (n+7*a) (n+s+7*a) c))
def exactAddr (n a : ℕ) := n+(1+7*a)+(1+7*a)+5

theorem exact_safe (hx : Accepts n a X) (hy : Accepts n a Y) (hc : c < n) :
    Live n (exactCost a) (exactRows n a X Y c) := by sorry

theorem exact_before (n a : ℕ) : exactAddr n a < n+exactCost a := by sorry

theorem exact_result (h : Runs n (exactCost a) (exactRows n a X Y c) v)
    (ha : Encodes v a X x) (hb : Encodes v a Y y) (hx : x < 2^a) (hy : y < 2^a) :
    v (exactAddr n a) = (v c && decide (x = y)) := by sorry

variable {l e d i g : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
theorem hit_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => hitBody (l q) (e q) (d q) (g q) (i q)) := by sorry

theorem exactCost_fast (he : Fast e) : Fast (fun q => exactCost (e q)) := by sorry

theorem exactAddr_fast (hl : Fast l) (he : Fast e) : Fast (fun q => exactAddr (l q) (e q)) := by sorry

theorem exactRows_fast (hl : Fast l) (he : Fast e) (hb : TableBits B) (hc : TableBits C)
    (hg : Fast g) : TableRows (fun q => exactRows (l q) (e q) (B q) (C q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An addressed stable join computes all predecessor fields and exact-match flags -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SortedJoin (Input answer key same predecessor)
variable {a b : ℕ} {X Y A : DataBank} {v : ℕ → Bool} {x : Input a b m}

def matchKeyRows (n a b : ℕ) (X A : DataBank) (i : ℕ) :=
  exactRows (n+exactCost a*i) a (beyond b (A i)) (beyond 1 (X i)) (A i (b+a))

def matchKeyAddr (n a i : ℕ) := exactAddr (n+exactCost a*i) a

theorem matchKey_safe (hx : Available n m (a+1) X) (ha : Available n m (reportWidth a b) A) :
    Live n (exactCost a*m) (tile (exactCost a) (matchKeyRows n a b X A)) := by sorry

theorem matchKey_action (hx : RecordInputs v x X Y)
    (h : ∀ i : Fin m, Encodes v (reportWidth a b) (A i.val) (reportNumber (predecessor x i)))
    (he : Runs n (exactCost a*m) (tile (exactCost a) (matchKeyRows n a b X A)) v) (i : Fin m) :
    v (matchKeyAddr n a i.val) = (answer x i).1 ∧
      Encodes v b (A i.val) (answer x i).2.2.2.val := by sorry

def answerCost (m a b : ℕ) := historyCost m a b + exactCost a*m
def answerRows (n m a b : ℕ) (X Y : DataBank) :=
  concatAt (historyCost m a b) (historyRows n m a b X Y)
    (tile (exactCost a) (matchKeyRows (n+historyCost m a b) a b X (historyBank n m a b X Y)))
def answerAddr (n m a b : ℕ) := matchKeyAddr (n+historyCost m a b) a

theorem answer_safe (h : ReadyRows n (a+1) b m X Y) :
    Live n (answerCost m a b) (answerRows n m a b X Y) := by sorry

theorem answer_before (h : ReadyRows n (a+1) b m X Y) :
    Accepts (n+answerCost m a b) m (answerAddr n m a b) ∧
    Available (n+answerCost m a b) m b (historyBank n m a b X Y) := by sorry

theorem answer_action (hx : RecordInputs v x X Y)
    (h : Runs n (answerCost m a b) (answerRows n m a b X Y) v) (i : Fin m) :
    v (answerAddr n m a b i.val) = (answer x i).1 ∧
      Encodes v b (historyBank n m a b X Y i.val) (answer x i).2.2.2.val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fetch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniformly address all sparse lookups including absent and repeated keys -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SortedJoin (pack)
open SparseLookup (merged Arr Table)
open SmallValid (fetch)
variable {w : ℕ} {X Y A : DataBank} {v : ℕ → Bool}
variable {l z e d i : ℕ → ℕ} {B C D : ℕ → DataBank}

theorem matchKeyRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) (hi : Fast i) :
    TableRows (fun q => matchKeyRows (l q) (e q) (d q) (B q) (C q) (i q)) := by sorry

theorem answerCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => answerCost (z q) (e q) (d q)) := by sorry

theorem answerAddr_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => answerAddr (l q) (z q) (e q) (d q)) := by sorry

theorem answerRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) :
    TableRows (fun q => answerRows (l q) (z q) (e q) (d q) (B q) (C q)) := by sorry

def mixBanks (m : ℕ) (X A : DataBank) (i : ℕ) := if i < m then X i else A (i-m)
def mixKeys (n m : ℕ) (X A : DataBank) (i : ℕ) :=
  joinAt 1 (fixedWord n (if i < m then 0 else 1)) (mixBanks m X A i)

def LookupReady (n w m k : ℕ) (X Y A : DataBank) :=
  ReadyRows n w w m X Y ∧ Available n k w A
def LookupRead (v : ℕ → Bool) (x : Table w m) (q : Arr w k) (X Y A : DataBank) :=
  RecordInputs v x X Y ∧ ∀ i : Fin k, Encodes v w (A i.val) (q i).val

theorem mixBanks_ready (hx : Available n m w X) (ha : Available n k w A) :
    Available n (m+k) w (mixBanks m X A) := by sorry

theorem mix_ready (h : LookupReady n w m k X Y A) :
    ReadyRows (n+2) (w+1) w (m+k) (mixKeys n m X A) (mixBanks m Y A) := by sorry

theorem pack_value {r : RoutingRecord.Word w} {R : ℕ → ℕ} (c : Bool)
    (hz : FixedPair v n) (hr : Encodes v w R r.val) :
    Encodes v (w+1) (joinAt 1 (fixedWord n c.toNat) R) (pack r c).val := by sorry

variable {x : Table w m} {q : Arr w k}
theorem mix_read (h : LookupRead v x q X Y A) (hz : FixedPair v n) :
    RecordInputs v (merged x q) (mixKeys n m X A) (mixBanks m Y A) := by sorry

def fetchCost (m k w : ℕ) := 2 + answerCost (m+k) w w
def fetchRows (n m k w : ℕ) (X Y A : DataBank) :=
  concatAt 2 firstPair (answerRows (n+2) (m+k) w w (mixKeys n m X A) (mixBanks m Y A))
def fetchFlag (n m k w i : ℕ) := answerAddr (n+2) (m+k) w w (m+i)
def fetchBank (n m k w : ℕ) (X Y A : DataBank) (i : ℕ) :=
  historyBank (n+2) (m+k) w w (mixKeys n m X A) (mixBanks m Y A) (m+i)

theorem fetch_safe (h : LookupReady n w m k X Y A) :
    Live n (fetchCost m k w) (fetchRows n m k w X Y A) := by sorry

theorem fetch_before (h : LookupReady n w m k X Y A) :
    Accepts (n+fetchCost m k w) k (fetchFlag n m k w) ∧
    Available (n+fetchCost m k w) k w (fetchBank n m k w X Y A) := by sorry

theorem fetch_action (hx : LookupRead v x q X Y A)
    (h : Runs n (fetchCost m k w) (fetchRows n m k w X Y A) v) (i : Fin k) :
    v (fetchFlag n m k w i.val) = (fetch x q i).1 ∧
      Encodes v w (fetchBank n m k w X Y A i.val) (fetch x q i).2.val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fetch TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary random access to the two addressed sorts, exact flag and payload of the lookup -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {l z e d : ℕ → ℕ} {B C D : ℕ → DataBank}

theorem mixBanks_fast (hz : Fast z) (hb : BinaryBank B) (hd : BinaryBank D) :
    BinaryBank (fun q => mixBanks (z q) (B q) (D q)) := by sorry

theorem mixKeys_fast (hl : Fast l) (hz : Fast z) (hb : BinaryBank B) (hd : BinaryBank D) :
    BinaryBank (fun q => mixKeys (l q) (z q) (B q) (D q)) := by sorry

theorem fetchCost_fast (hz : Fast z) (he : Fast e) (hd : Fast d) :
    Fast (fun q => fetchCost (z q) (e q) (d q)) := by sorry

theorem fetchRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) (hr : BinaryBank D) :
    TableRows (fun q => fetchRows (l q) (z q) (e q) (d q) (B q) (C q) (D q)) := by sorry

theorem fetchFlag_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => fetchFlag (l q) (z q) (e q) (d q)) := by sorry

theorem fetchBank_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hd : Fast d)
    (hb : BinaryBank B) (hc : BinaryBank C) (hr : BinaryBank D) :
    BinaryBank (fun q => fetchBank (l q) (z q) (e q) (d q) (B q) (C q) (D q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Increment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A five-NAND ripple cell for orientation-dependent successor coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {x y w : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}

def overflowAt (x i : ℕ) := decide (2^i ∣ x+1)

theorem overflow_iff (x i : ℕ) : overflowAt x i = true ↔ x%2^i + 1 = 2^i := by sorry

theorem overflow_next (x i : ℕ) :
    overflowAt x (i+1) = (x.testBit i && overflowAt x i) := by sorry

theorem overflow_xor (x i : ℕ) :
    (x+1).testBit i = (x.testBit i != overflowAt x i) := by sorry

def incBody (n x y i : ℕ) :=
  if i = 0 then nand x y else
  if i = 1 then nand x n else
  if i = 2 then nand y n else
  if i = 3 then nand (n+1) (n+2) else
  nand n n

theorem inc_safe (hx : x < n) (hy : y < n) :
    Live n 5 (incBody n x y) := by sorry

theorem inc_result (h : Runs n 5 (incBody n x y) v) :
    v (n+3) = (v x != v y) ∧ v (n+4) = (v x && v y) := by sorry

def incrementCost (w : ℕ) := 1+5*w
def incrementRows (n : ℕ) (X : ℕ → ℕ) :=
  concatAt 1 (fun _ => fixedStep true)
    (tile 5 (fun i => incBody (n+1+5*i) (X i) (n+5*i)))
def incrementAddr (n i : ℕ) := n+1+5*i+3

theorem increment_safe (hx : Accepts n w X) :
    Live n (incrementCost w) (incrementRows n X) := by sorry

theorem increment_before (n w : ℕ) :
    Accepts (n+incrementCost w) w (incrementAddr n) := by sorry

theorem increment_action {r : RoutingRecord.Word w} (hx : Encodes v w X r.val)
    (h : Runs n (incrementCost w) (incrementRows n X) v) :
    Encodes v w (incrementAddr n) (SmallValid.incr r).val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Position
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Point record bit layout agrees with the key in the original encoding -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule Pos key edge depth depth_eq bits)
open BitCircuit (width code)
variable {w : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool} {p : Pos w}

def PosRead (v : ℕ → Bool) (w : ℕ) (X : ℕ → ℕ) (p : Pos w) :=
  Encodes v w X p.1.val ∧ Encodes v w (beyond w X) p.2.val

theorem key_bit (p : Pos w) (i : Fin (depth w)) :
    (key p).val.testBit i.val = code p i := by sorry

theorem key_read (h : PosRead v w X p) : Encodes v (depth w) X (key p).val := by sorry

theorem join_read (h : Encodes v w X p.1.val) (g : Encodes v w Y p.2.val) :
    PosRead v w (joinAt w X Y) p := by sorry

def port (b : Bool) (w : ℕ) (X : ℕ → ℕ) := if b then beyond w X else X
theorem port_read (b : Bool) (hx : PosRead v w X p) : Encodes v w (port b w X) (edge b p) := by sorry

theorem port_safe (b : Bool) (hx : Accepts n (w+w) X) : Accepts n w (port b w X) := by sorry

theorem edge_bound (b : Bool) (p : Pos w) : edge b p < 2^w := by sorry

variable {l d f i j : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
theorem port_fast (b : Bool) (hd : Fast d) (hb : TableBits B) :
    TableBits (fun q => port b (d q) (B q)) := by sorry

theorem incBody_fast (hl : Fast l) (hd : Fast d) (hf : Fast f) (hi : Fast i) :
    Fast (fun q => incBody (l q) (d q) (f q) (i q)) := by sorry

theorem incrementCost_fast (hd : Fast d) :
    Fast (fun q => incrementCost (d q)) := by sorry

theorem incrementRows_fast (hl : Fast l) (hb : TableBits B) :
    TableRows (fun q => incrementRows (l q) (B q)) := by sorry

theorem incrementAddr_fast (hl : Fast l) :
    TableBits (fun q => incrementAddr (l q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Update
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Build each of the four kinds of update keys from an oriented pair of raw coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule Pos key updateKey shifted depth depth_eq)
variable {w : ℕ} {Y : DataBank} {v : ℕ → Bool} {y : Fin m → Pos w}

def orientation : Rule → Bool
  | .prev b => b
  | _ => false

def shiftCost (w m : ℕ) := incrementCost w*m
def shiftRows (n w : ℕ) (r : Rule) (Y : DataBank) :=
  tile (incrementCost w) (fun i =>
    incrementRows (n+incrementCost w*i) (port (orientation r) w (Y i)))
def shiftBank (n w : ℕ) (r : Rule) (Y : DataBank) (i : ℕ) :=
  let u := incrementAddr (n+incrementCost w*i)
  match r with
  | .prev false => joinAt w u (beyond w (Y i))
  | .prev true => joinAt w (Y i) u
  | _ => Y i

theorem shift_safe (r : Rule) (h : Available n m (w+w) Y) :
    Live n (shiftCost w m) (shiftRows n w r Y) := by sorry

theorem shift_before (r : Rule) (h : Available n m (w+w) Y) :
    Available (n+shiftCost w m) m (depth w) (shiftBank n w r Y) := by sorry

theorem shift_action (r : Rule) (hy : ∀ i : Fin m, PosRead v w (Y i.val) (y i))
    (h : Runs n (shiftCost w m) (shiftRows n w r Y) v) (i : Fin m) :
    Encodes v (depth w) (shiftBank n w r Y i.val) (updateKey r (y i)).val := by sorry

variable {l d z : ℕ → ℕ} {B : ℕ → DataBank}

theorem shiftCost_fast (hd : Fast d) (hz : Fast z) :
    Fast (fun q => shiftCost (d q) (z q)) := by sorry

theorem shiftRows_fast (hl : Fast l) (hd : Fast d) (r : Rule) (hb : BinaryBank B) :
    TableRows (fun q => shiftRows (l q) (d q) r (B q)) := by sorry

theorem shiftBank_fast (hl : Fast l) (hd : Fast d) (r : Rule) (hb : BinaryBank B) :
    BinaryBank (fun q => shiftBank (l q) (d q) r (B q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Decision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A NAND test for uniqueness, coverage and both orientations of a predecessor -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule Pos Tag accept edge depth)
variable {w d a b c z i : ℕ} {X A : ℕ → ℕ} {v : ℕ → Bool} {p : Pos w}

def chooseBody (n a b c j : ℕ) := if j = 0 then nand b c else nand a n
theorem chooseBody_safe (ha : a < n) (hb : b < n) (hc : c < n) :
    Live n 2 (chooseBody n a b c) := by sorry

theorem chooseBody_result (h : Runs n 2 (chooseBody n a b c) v) :
    v (n+1) = (!v a || (v b && v c)) := by sorry

def decideBody (n z w d : ℕ) (r : Rule) (c : ℕ) :=
  let e := n+exactCost d
  let u := e+(1+7*w)
  match r with
  | .unique => chooseBody u c (z+1) (exactAddr n d)
  | .cover => chooseBody u (z+1) c (z+1)
  | .prev _ => chooseBody u (e+7*w) c (n+7*d)

def verdictCost (w d : ℕ) := exactCost d + ((1+7*w) + 2)
def verdictRows (n z w d : ℕ) (r : Rule) (X A : ℕ → ℕ) (c i : ℕ) :=
  concatAt (exactCost d) (exactRows n d A (fixedWord z i) (z+1))
    (concatAt (1+7*w) (compareRows (n+exactCost d) (fixedWord z 0) (port (orientation r) w X))
      (decideBody n z w d r c))
def verdictAddr (n w d : ℕ) := n+exactCost d+(1+7*w)+1

theorem decideBody_safe (r : Rule) (hz : z+2 ≤ n) (hc : c < n) :
    Live (n+exactCost d+(1+7*w)) 2 (decideBody n z w d r c) := by sorry

theorem verdict_safe (r : Rule) (hz : z+2 ≤ n) (hx : Accepts n (w+w) X)
    (ha : Accepts n d A) (hc : c < n) :
    Live n (verdictCost w d) (verdictRows n z w d r X A c i) := by sorry

theorem verdict_before (n w d : ℕ) : verdictAddr n w d < n+verdictCost w d := by sorry

theorem verdict_action (r : Rule) {s : Tag w} {y : Bool × Tag w}
    (hz : FixedPair v z) (hx : PosRead v w X p) (ha : Encodes v (depth w) A y.2.val)
    (hc : v c = y.1)
    (h : Runs n (verdictCost w (depth w)) (verdictRows n z w (depth w) r X A c s.val) v) :
    v (verdictAddr n w (depth w)) = accept r s p y := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Verdict
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Print the full block of tests at binary indices -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule depth Pos Tag accept)
variable {z w d : ℕ} {X A : DataBank} {c i : ℕ → ℕ} {v : ℕ → Bool} {x : Fin m → Pos w}

def verdicts (n z w d : ℕ) (r : Rule) (X A : DataBank) (c i : ℕ → ℕ) :=
  tile (verdictCost w d) (fun j =>
    verdictRows (n+verdictCost w d*j) z w d r (X j) (A j) (c j) (i j))
def verdictsOut (n w d j : ℕ) := verdictAddr (n+verdictCost w d*j) w d

theorem verdicts_safe (r : Rule) (hz : z+2 ≤ n) (hx : Available n m (w+w) X)
    (ha : Available n m d A) (hc : Accepts n m c) :
    Live n (verdictCost w d*m) (verdicts n z w d r X A c i) := by sorry

theorem verdicts_before (n m w d : ℕ) :
    Accepts (n+verdictCost w d*m) m (verdictsOut n w d) := by sorry

theorem verdicts_action (r : Rule) {s : Fin m → Tag w} {y : Fin m → Bool × Tag w}
    (hz : FixedPair v z) (hx : ∀ j : Fin m, PosRead v w (X j.val) (x j))
    (ha : ∀ j : Fin m, v (c j.val) = (y j).1 ∧ Encodes v (depth w) (A j.val) (y j).2.val)
    (hi : ∀ j : Fin m, i j.val = (s j).val)
    (h : Runs n (verdictCost w (depth w)*m) (verdicts n z w (depth w) r X A c i) v) (j : Fin m) :
    v (verdictsOut n w (depth w) j.val) = accept r (s j) (x j) (y j) := by sorry

variable {l f e u p t : ℕ → ℕ} {B C : ℕ → ℕ → ℕ} {D E : ℕ → DataBank}
theorem chooseBody_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) (ht : Fast t) :
    Fast (fun q => chooseBody (l q) (f q) (e q) (u q) (t q)) := by sorry

theorem decideBody_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u)
    (r : Rule) (hp : Fast p) : TableRows (fun q => decideBody (l q) (f q) (e q) (u q) r (p q)) := by sorry

theorem verdictCost_fast (he : Fast e) (hu : Fast u) :
    Fast (fun q => verdictCost (e q) (u q)) := by sorry

theorem verdictRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u)
    (r : Rule) (hb : TableBits B) (hc : TableBits C) (hp : Fast p) (ht : Fast t) :
    TableRows (fun q => verdictRows (l q) (f q) (e q) (u q) r (B q) (C q) (p q) (t q)) := by sorry

theorem verdicts_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u)
    (r : Rule) (hd : BinaryBank D) (hg : BinaryBank E) (hb : TableBits B) (hc : TableBits C) :
    TableRows (fun q => verdicts (l q) (f q) (e q) (u q) r (D q) (E q) (B q) (C q)) := by sorry

theorem verdictsOut_fast (hl : Fast l) (he : Fast e) (hu : Fast u) :
    TableBits (fun q => verdictsOut (l q) (e q) (u q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The complete addressed block program for all four local validation rules -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule depth depth_eq Pos Tag updateKey key fetch accept)
variable {w : ℕ} {X Y : DataBank} {s t₀ : ℕ → ℕ} {v : ℕ → Bool}
variable {x y : Fin m → Pos w} {j k₀ : Fin m → Tag w}

def stamps (n : ℕ) (s : ℕ → ℕ) (i : ℕ) := fixedWord n (s i)
def batchMid (n m w : ℕ) := n+2+shiftCost w m
def batchLate (n m w : ℕ) := batchMid n m w + fetchCost m m (depth w)
def batchCost (m w : ℕ) :=
  2 + (shiftCost w m + (fetchCost m m (depth w) + verdictCost w (depth w)*m))

def batchRows (n m w : ℕ) (r : Rule) (X Y : DataBank) (s t : ℕ → ℕ) :=
  let a := batchMid n m w
  let b := batchLate n m w
  let d := depth w
  let U := shiftBank (n+2) w r Y
  let Z := stamps n t
  concatAt 2 firstPair
    (concatAt (shiftCost w m) (shiftRows (n+2) w r Y)
      (concatAt (fetchCost m m d) (fetchRows a m m d U Z X)
        (verdicts b n w d r X (fetchBank a m m d U Z X) (fetchFlag a m m d) s)))
def batchOut (n m w : ℕ) := verdictsOut (batchLate n m w) w (depth w)

theorem data_ready (r : Rule) (hx : Available n m (w+w) X) (hy : Available n m (w+w) Y) :
    LookupReady (batchMid n m w) (depth w) m m (shiftBank (n+2) w r Y) (stamps n t₀) X := by sorry

theorem batch_safe (r : Rule) (hx : Available n m (w+w) X) (hy : Available n m (w+w) Y) :
    Live n (batchCost m w) (batchRows n m w r X Y s t₀) := by sorry

theorem batch_before (n m w : ℕ) : Accepts (n+batchCost m w) m (batchOut n m w) := by sorry

def keyed (r : Rule) (y : Fin m → Pos w) (t : Fin m → Tag w) : SparseLookup.Table (depth w) m :=
  fun i => (updateKey r (y i),t i)

theorem data_read (r : Rule) (hx : ∀ i : Fin m, PosRead v w (X i.val) (x i))
    (hy : ∀ i : Fin m, PosRead v w (Y i.val) (y i))
    (ht : ∀ i : Fin m, t₀ i.val = (k₀ i).val) (hz : FixedPair v n)
    (he : Runs (n+2) (shiftCost w m) (shiftRows (n+2) w r Y) v) :
    LookupRead v (keyed r y k₀) (fun i => key (x i)) (shiftBank (n+2) w r Y) (stamps n t₀) X := by sorry

theorem batch_action (r : Rule) (hx : ∀ i : Fin m, PosRead v w (X i.val) (x i))
    (hy : ∀ i : Fin m, PosRead v w (Y i.val) (y i))
    (hs : ∀ i : Fin m, s i.val = (j i).val) (ht : ∀ i : Fin m, t₀ i.val = (k₀ i).val)
    (h : Runs n (batchCost m w) (batchRows n m w r X Y s t₀) v) (i : Fin m) :
    v (batchOut n m w i.val) = accept r (j i) (x i)
      (fetch (keyed r y k₀) (fun u => key (x u)) i) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Batch TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Time bounds on random access to the whole batch and the seven test choices -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Rule mode depth depth_eq)
variable {l e d u : ℕ → ℕ} {B C : ℕ → DataBank} {S T : ℕ → ℕ → ℕ}

theorem depth_fast (hd : Fast d) : Fast (fun q => depth (d q)) := by sorry

theorem stamps_fast (hl : Fast l) (hs : TableBits S) :
    BinaryBank (fun q => stamps (l q) (S q)) := by sorry

theorem batchMid_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    Fast (fun q => batchMid (l q) (e q) (d q)) := by sorry

theorem batchLate_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    Fast (fun q => batchLate (l q) (e q) (d q)) := by sorry

theorem batchCost_fast (he : Fast e) (hd : Fast d) :
    Fast (fun q => batchCost (e q) (d q)) := by sorry

theorem batchOut_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => batchOut (l q) (e q) (d q)) := by sorry

theorem batchRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (r : Rule)
    (hb : BinaryBank B) (hc : BinaryBank C) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => batchRows (l q) (e q) (d q) r (B q) (C q) (S q) (T q)) := by sorry

theorem modeCases_fast {β : Type} [Data β] {F : ℕ → Rule → β} (hu : Fast u)
    (h : ∀ r, Fast (fun q => F q r)) :
    Fast (fun q => F q (mode (ruleAt (u q)))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Allowance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two explicit networks fit inside the original pair-program budget -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits depth depth_eq lookupPrice flagPrice)

theorem width_bound_batch {w : ℕ} (hm : m ≤ 2^w) :
    bits (m+m+1) ≤ w+2 := by sorry

theorem step_bound_batch {w d : ℕ} (hm : 0 < m) (hj : bits (m+m+1) ≤ w+2)
    (hd : d ≤ 10*(w+1)) :
    sortSteps (m+m) d ≤ (m+m) * (1000*(w+1)^3) := by sorry

theorem allowance (hm : 0 < m) (hk : m ≤ k) :
    batchCost m (bits k) ≤ 16*flagPrice k m := by sorry

theorem pair_allowance (hk : 0 < k) :
    batchCost (subRows k+1) (bits k) ≤ pairNodes k (subRows k) := by sorry

theorem pair_nonempty (k m : ℕ) : 0 < pairNodes k m := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Board
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The binary programs use exactly the clipped cells and both input paths in the validation tests -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Raw RawPath Pos bits mode read stamp)
open BitCircuit (code)
variable {v : ℕ → Bool} {z : Raw k}

def RawBits (z : Raw k) (v : ℕ → Bool) := ∀ a : Fin (labelBits k), code (A:=Raw k) z a = v a.val

theorem item_val {a : ℕ} (j : Fin (a+1)) : item a j.val = j := by sorry

theorem raw_path_read (u : RawPath k) (j : Fin k) (R : ℕ → ℕ)
    (h : ∀ b : Fin (rawStride k), v (R b.val) = code (u.data j) b) :
    PosRead v (bits k) R (SmallValid.decode u j) := by sorry

theorem block_ready (hk : 0 < k) (a : Bool) (i j : ℕ) :
    Available (labelBits k) (subRows k+1) (bits k+bits k) (blockPos a k i j) := by sorry

def blockData (hk : 0 < k) (z : Raw k) (a : Bool) (i : ℕ) (j : Fin (subCols k+1))
    (l : Fin (subRows k+1)) : Pos (bits k) :=
  SmallValid.decode (read (SmallValid.side a (ruleAt i)) z) (blocksOf hk j l)
def blockStamp (hk : 0 < k) (j : Fin (subCols k+1)) (l : Fin (subRows k+1)) :=
  stamp (blocksOf hk j l)

theorem block_read (hk : 0 < k) (h : RawBits z v) (a : Bool) (i : ℕ) (j : Fin (subCols k+1))
    (l : Fin (subRows k+1)) :
    PosRead v (bits k) (blockPos a k i j.val l.val) (blockData hk z a i j l) := by sorry

theorem block_stamp (hk : 0 < k) (j : Fin (subCols k+1)) (l : Fin (subRows k+1)) :
    cellNumber k j.val l.val = (blockStamp hk j l).val := by sorry

def testRows (k i j : ℕ) :=
  let u := (chunkAt (subCols k) i).val
  batchRows (labelBits k) (subRows k+1) (bits k) (mode (ruleAt i))
    (blockPos false k i u) (blockPos true k i j) (cellNumber k u) (cellNumber k j)
def testOut (k : ℕ) := batchOut (labelBits k) (subRows k+1) (bits k)
def testCost (k : ℕ) := batchCost (subRows k+1) (bits k)

theorem test_ready (hk : 0 < k) (i j : ℕ) :
    Live (labelBits k) (testCost k) (testRows k i j) := by sorry

theorem test_before (k : ℕ) :
    Accepts (labelBits k+testCost k) (subRows k+1) (testOut k) := by sorry

theorem test_action (hk : 0 < k) (h : RawBits z v) (i : ℕ) (j : Fin (subCols k+1))
    (he : Runs (labelBits k) (testCost k) (testRows k i j.val) v) (l : Fin (subRows k+1)) :
    v (testOut k l.val) = responsesAt (blocksOf hk) i z j l := by sorry

end FourierSchur.SmallUniform

end
end
