import Reference.Interactions.WindowMarks
import Reference.Recursion.RecursionNodeGlobalCircuit
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.NextTracePlan
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.Uniformity.Program

-- Permutation Network Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Random access to a complete halving round. The high T, packed-word
converter and inverse low T all act at the same deformation parameter.
The bridge action is stated in packed coordinates; the charged conversions
to and from BitCircuit.loc are accounted for by PermutationNetwork.packed. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.PermutationNetwork
open Model InteractionLayerNext EffectiveLibraryBits
open SmallUniform (nplus nprod)
open RowHalvingPrint (bridge bridgeRoom bridgeKey explicitJ initialWidth level)
open RowHalvingScale (Call Input calls high low base)
open RowHalving (state_one state_columns state_norm amplitude liftLabel)
open InitLaunch (Domain)
open InitDecay (parameter)
open HalfPhysical (state)
variable {V T : Driver} {lib : QueryPhysical.Library} {t e L M r v A d j i : ℕ}
  {u : Device} {θ ε : ℝ} {bills : Call → List ℕ}

def jump (q : ℕ) : Device := ⟨_,bridge q⟩

theorem jump_printed : Printed jump := by sorry

def Runs {X : Type} {n m : ℕ} (u : Device) (x : X → Space n) (y : X → Space m) (ε : ℝ) :
    Prop :=
  ∃ hx : n ≤ u.1, ∃ hy : m ≤ u.1,
    ∀ z, ‖run u.2 (ReachPad hx (x z)) - ReachPad hy (y z)‖ ≤ ε ∧
      ‖run (dagger u.2) (ReachPad hy (y z)) - ReachPad hx (x z)‖ ≤ ε

theorem Runs.reverse {X : Type} {n m : ℕ} {x : X → Space n} {y : X → Space m}
    (h : Runs u x y ε) : Runs (Rows.directed u true) y x ε := by sorry

theorem acts_on_words (hd : 2 ≤ d) (hr : r ≤ d)
    (act : Acts u M d v (by omega) θ ε) :
    Runs u (fun x : Domain M r v => state hd hr 1 x) (state hd hr θ) ε := by sorry

theorem paired_actions (h : Input L M r v) (hl : 4 ≤ L)
    (hi : i < explicitJ L M r A)
    (hp : ∀ a ∈ calls L M r v (explicitJ L M r A),
      Paid V T lib t (L^2) L M r v e a (bills a)) :
    let j := level L r (explicitJ L M r A) i
    let θ := parameter (L^5) j L
    let ε := Real.exp (-((L^2:ℕ):ℝ))
    ∃ hj : 2 ≤ j, ∃ hr : r ≤ j,
      Runs (runAt T (job L M r v A (2*i)))
        (fun x : Domain M r v => state (by omega : 2 ≤ 2*j) (by omega) 1 x)
        (state (by omega : 2 ≤ 2*j) (by omega) θ) ε ∧
      Runs (runAt T (job L M r v A (2*i+1)))
        (fun x : Domain M r v => state hj hr θ x) (state hj hr 1) ε := by sorry

open RowHalvingPrint (pairBits room shrink shrink_cost shrink_error)

theorem jump_action {B : ℝ} (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hl : (A:ℝ)+1+B+2 ≤ L) (hi : i < explicitJ L M r A) :
    let j := level L r (explicitJ L M r A) i
    let θ := parameter (L^5) j L
    let b := initialWidth L M r A
    let u := jump (bridgeKey M j)
    ∃ hj : 2 ≤ j, ∃ hr : r ≤ j, u.1 ≤ 12*M*(b+1) ∧ u.2.length ≤ 48*M*(b+1) ∧
    Runs u
      (fun x : Domain M r v => RowHalvingPrint.state (by omega : 2 ≤ 2*j) (by omega) θ x)
      (RowHalvingPrint.state hj hr θ) (Real.exp (-((A:ℝ)+1)*L)) := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Transform Reduction Local Resource
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical transcript at each site, read either forwards or
backwards, with explicit common powers of the logarithmic parameter.
The width one and capacity one cases use the same estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction.Local
open Model RecursionNode Recursion
open QueryPhysical (Library Extended Billed squares)
open RowHalvingPrint (Token decode)
open RecursionNodePrint (tickets)
open RowHalvingScale (Bounded)
open PermutationNetwork (key)

variable {L m W e A : ℕ} {J b : Site → ℕ}
  {V T : ℕ → Σ n, Circuit n} {lib : Library} {ts : Token → List ℕ}

theorem budget_le (hL : 1000 ≤ L) (e : ℕ) :
    22*multiplier L (rate L e) ≤ (L:ℝ)^(8+2*e) := by sorry

theorem copies_reverse {α : Type} (n : ℕ) (l : List α) :
    (copies n l).reverse = copies n l.reverse := by sorry

theorem ticket_order (L m W A : ℕ) (ts : Token → List ℕ) :
    let z := copies 22 (tokens L m W A)
    let a := copies 22 ((tokens L m W A).flatMap (ledger ts))
    z.flatMap (ledger ts) = a ∧
      z.reverse.flatMap (fun x => (ledger ts x).reverse) = a.reverse := by sorry

theorem occurrence {z : List Token}
    (hr : ∀ x ∈ z, Recorded V T lib L e ts x) :
    let f := copies 22 z
    let g := count lib T L ts
    let t := ledger ts
    (∀ x ∈ f, (T (key (L^2) x)).1 ≤ (decode x).change.cap*(L^2)^e ∧
      g x ≤ (decode x).change.cap*(L^2)^e ∧
      Billed (Extended lib) (box T L x) (g x) (t x)) ∧
    (∀ x ∈ f.reverse,
      Billed (Extended lib) (dagger (box T L x)) (g x) (t x).reverse) ∧
    (f.reverse.map g).sum = (f.map g).sum := by sorry

theorem by_dimension {a : List ℕ} {E : ℕ} (D : Node m W ((L:ℝ)^E))
    (ha : List.ofFn D.a = a) :
    Bounded (m*L^E) (radius m W * (L:ℝ)^E) a := by sorry

theorem driven (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    (hr : ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q, Recorded V T lib L e ts x) :
    let t := copies 22 (tokens L m W A)
    let a := t.flatMap (ledger ts)
    let c := copies 22 (fourierChildren L m W)
    let E := 8+2*e
    let H := radius m W * (L:ℝ)^E
    2*(c.map Prod.fst).sum ≤ m ∧
    (∀ j ∈ c, 2 ≤ j.1 ∧ j.1 < m ∧ 1 ≤ j.2 ∧ j.2 = min W j.1) ∧
    (t.map (count lib T L ts)).sum ≤ m*L^E ∧
    Bounded (m*L^E) H a ∧ Bounded (m*L^E) H
      (t.reverse.flatMap (fun x => (ledger ts x).reverse)) := by sorry

end FourierSchur.TransformReduction.Local
end

end

-- Transform Reduction Local Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At a common machine width the real directed tickets use a single
choice of padded gate lists. A different surrounding gate list may follow
each occurrence. This allows the interior of an extension to be billed
without moving its child to the end of the program. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.TransformReduction.Local
open Model RecursionNode
open QueryPhysical (Library Extended Billed)
open RowHalvingPrint (Token decode)
open RecursionNodePrint (tickets tickets_eq)
open PermutationNetwork (key)

variable {N L m W e A : ℕ} {J b : Site → ℕ}
  {V T : ℕ → Σ n, Circuit n} {lib : Library} {ts : Token → List ℕ}
  {z : List Token} {p : Token → Circuit N} {k : Token → ℕ}

def weave (p : Token → Circuit N) (u : List (Token × Circuit N)) : Circuit N :=
  u.flatMap fun r => p r.1 ++ r.2

def span (u : List (Token × Circuit N)) := (u.map fun r => r.2.length).sum

theorem weave_bill (u : List (Token × Circuit N))
    (h : ∀ x ∈ u.map Prod.fst, Billed (Extended lib) (p x) (k x) (ledger ts x)) :
    Billed (Extended lib) (weave p u) (span u + ((u.map Prod.fst).map k).sum)
      ((u.map Prod.fst).flatMap (ledger ts)) := by sorry

theorem weave_length (p : Token → Circuit N) (u : List (Token × Circuit N)) :
    (weave p u).length = span u + ((u.map Prod.fst).map fun x => (p x).length).sum := by sorry

theorem selected (hr : ∀ x ∈ z, Recorded V T lib L e ts x)
    (hs : ∀ x ∈ z, (T (key (L^2) x)).1 ≤ N) :
    ∃ p : Token → Circuit N,
      (∀ x ∈ z, ∃ h : (T (key (L^2) x)).1 ≤ N, (p x).length = (box T L x).length ∧
        ∀ v, run (p x) (ReachPad h v) = ReachPad h (run (box T L x) v) ∧
          run (dagger (p x)) (ReachPad h v) = ReachPad h (run (dagger (box T L x)) v)) ∧
      ∀ u : List (Token × Circuit N), u.map Prod.fst = z →
        let g := span u + (z.map (count lib T L ts)).sum
        (weave p u).length = span u + (z.map (fun x => (box T L x).length)).sum ∧
        Billed (Extended lib) (weave p u) g (z.flatMap (ledger ts)) ∧
        Billed (Extended lib) (dagger (weave p u)) g
          (z.reverse.flatMap (fun x => (ledger ts x).reverse)) := by sorry

theorem workspace (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    (hr : ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q, Recorded V T lib L e ts x) :
    ∀ x ∈ tokens L m W A, (T (key (L^2) x)).1 ≤ m*(L^2)^e := by sorry

end FourierSchur.TransformReduction.Local
end

end

-- Small Uniform Chronology Frame Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A uniform fixed-degree Fourier call in Appendix J's native packet encoding -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallQFT (accuracy)
open SmallConvert (conversion scaled K_pos)

theorem fourierViaPad {a : ℕ} (U : Circuit (W n+a))
    (h : ∀ x : Perm n → ℂ, ‖Krovi.source x‖ = 1 →
      ‖run U (ReachPad (Nat.le_add_right _ a) (Krovi.source x)) -
       ReachPad (Nat.le_add_right _ a) (Krovi.target x)‖ ≤ δ) :
    Krovi.Fourier n a U δ := by sorry

def asPacket {a w : ℕ} (h : w = W n + a) (U : Circuit w) : Circuit (W n + a) := h ▸ U

theorem fourierViaFrame {a w : ℕ} (e : w = W n + a) (h₀ : W n ≤ w)
    (U : Circuit w) (hn : 2≤n)
    (h : ∀ x : Perm n → ℂ, ‖run U (ReachPad h₀ (inSum le_rfl x)) -
      ReachPad h₀ (outSum le_rfl x)‖ ≤ δ * ‖coef x‖) :
    Krovi.Fourier n a (asPacket e U) δ := by sorry

def fullPacket (hn : 2≤n) (q : ℕ) :=
  asPacket (n:=n) (a:=frameExtra n q) (w:=frameWidth n q) rfl (packetQFT hn le_rfl q)

theorem packetQFT_full (hn : 2≤n) (hq : degree q=n)
    (ha : SmallQFT.Action n (work q) (generatedQFT q) δ) :
    Krovi.Fourier n (frameExtra n q) (fullPacket hn q) δ := by sorry

def fixedPacket (q : ℕ) := packetQFT (degree_ge q) le_rfl q
theorem fixedPacket_print :
    Uniform parameters (fun q => frameWidth (degree q) q) fixedPacket := by sorry

theorem fixedPacket_identify (hn : 2≤n) (hq : degree q=n) :
    HEq (fixedPacket q) (packetQFT hn le_rfl q) := by sorry

theorem fixedPacket_dyadic (hn : 2≤n) (D : ℕ) :
    let i := request n D
    HEq (fixedPacket i) (packetQFT hn le_rfl i) ∧
    Krovi.Fourier n (frameExtra n i) (fullPacket hn i) (((2:ℝ)^D)⁻¹) ∧
    (packetQFT hn le_rfl i).length ≤ (generatedQFT i).length+(n+2)*rowCost n := by sorry

theorem packetEstimate {A ε : ℝ} {s : ℕ} (ha : 0<A)
    (hn : 2≤n) (he : 0<ε) (hu : ε ≤ 1/10)
    (hc : ((generatedQFT q).length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*Real.log (n/(ε/6))^s)
    (hq : degree q=n) :
    ((packetQFT hn le_rfl q).length:ℝ) ≤
      (A*2^s+SmallConvert.K)*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^(s+3) := by sorry

theorem fixedPacket_uniform :
    Fast (fun q => frameWidth (degree q) q) ∧
    Uniform parameters (fun q => frameWidth (degree q) q) fixedPacket ∧
    Uniform parameters (fun q => frameWidth (degree q) q) (fun q => dagger (fixedPacket q)) ∧
    ∃ C : ℝ, 0<C ∧ ∃ s : ℕ, ∀ (n : ℕ) (ε : ℝ) (hn : 2≤n), 0<ε → ε≤1/10 →
      let i := request n (SmallQFT.accuracy (ε/6))
      HEq (fixedPacket i) (packetQFT hn le_rfl i) ∧
      Krovi.Fourier n (frameExtra n i) (fullPacket hn i) (ε/6) ∧
      ((packetQFT hn le_rfl i).length:ℝ) ≤ C*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Node
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One occurrence of Algorithm 5.1 charged against the literal
sequence of T keys. The supplied Fourier accuracies may be different
at each position. No assumed bound on the layer's physical rate. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.TransformReduction
open RecursionNode
open RecursionNodePrint (tickets tickets_eq)
open RowHalvingPrint (Token decode)
open RowHalvingScale (tolerance)
open InteractionLayerNext (Layer61)
open QueryPhysical (Library)
open GateBounds (narrow)
open Local (tokens box ledger rate)
open Recursion (Node radius segmentSize)

variable {V T : Machine} {L m W A e t N₀ : ℕ} {J b : Site → ℕ} {lib : Library}

theorem invoice_eq (T : Machine) (hl : 100 ≤ L)
    (qs : List Site) (hv : ∀ q ∈ qs, Site.Valid L m W q)
    (ht : ∀ q ∈ qs, timed L m ((A:ℝ)+4) (J q) (b q) q) :
    basisInvoice L m J (fun _ => fee T L) qs =
      ((qs.flatMap (tickets L m (A+4))).map (fun x => ((box T L x).length:ℝ))).sum := by sorry

def LocalFiles (V T : Machine) (lib : Library) (L m W A e : ℕ) (ts : Token → List ℕ) :=
  ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q,
    actual V T lib L e (x,A+4) (ts x)

theorem collect_node (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    (layer : Layer61 V T t N₀ e) (hN : N₀ ≤ L^2)
    (hs : ∀ x ∈ tokens L m W A, ready V lib t (L^2) (decode x)) :
    ∃ ts : Token → List ℕ, LocalFiles V T lib L m W A e ts ∧
      ∀ q ∈ program L m W,
      feed L m (J q) q (fee T L) (tolerance ((A:ℝ)+4) L) := by sorry

def ChildSupply (L m W A : ℕ) (g : ℕ → ℕ → ℝ) (η : ℕ × ℕ → ℝ) :=
  ∀ i ∈ fourierChildren L m W, η i ≤ Real.exp (-((A:ℝ)+7)*L) ∧
    (narrow Main.data i.1 i.2).has (g i.1 i.2) (η i)

theorem reduction (layer : Layer61 V T t N₀ e) :
    ∃ c : ℕ, ∀ a : ℝ, 0 < a →
    let A := ⌈a⌉₊
    ∀ {L m W : ℕ}, 1000+64*(A:ℝ) ≤ L → N₀ ≤ L^2 →
    1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    ∃ J b : Site → ℕ,
      (∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q) ∧
      (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) ∧
      44*((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
      ∀ {lib : Library}, (∀ x ∈ tokens L m W A, ready V lib t (L^2) (decode x)) →
      ∃ ts : Token → List ℕ, LocalFiles V T lib L m W A e ts ∧
      ∀ B : ℝ, (L:ℝ)^c + 22*multiplier L (rate L e) ≤ B →
      ∃ D : Node m W B,
        List.ofFn D.d = copies 22 (capacities L m W) ∧
        List.ofFn D.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
        ∀ (g : ℕ → ℕ → ℝ) (η : ℕ × ℕ → ℝ), ChildSupply L m W A g η →
          (narrow Main.data m W).both
            (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
              22*invoice g (fourierChildren L m W)) (Real.exp (-a*L)) ∧
          ∀ X p : ℝ, Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
            (narrow Main.data m W).both (D.work p X + D.children X g) (Real.exp (-a*L)) := by sorry

end FourierSchur.TransformReduction

end
end

-- Transform Reduction Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The whole chronological tape of a direct expansion uses one layer
printer T. Every charge is the actual length at its printed key, and
every tensor ledger has the direction of that occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.TransformReduction
open RecursionNode (Tree Deck volume basis_geometry weighted_requests basisArithmetic peakRate
  Weighted priced_at_precision lift_dimension scaling lift_price internal_precision)
open RecursionNodePrint (usable usable_iff)
open InteractionLayerNext (Printed Layer61 Rows52)
open RowCircuitGenerator (Ticket tape restore tape_eq)
open RowHalvingPrint (decode)
open RowHalvingScale (Bounded)
open QueryPhysical (Library)
open Recursion (radius radius_nonneg weight)
open GateBounds (narrow)

variable {V T : Machine} {lib : Library} {L e t N₀ : ℕ} {H K : ℝ}
  {w : ℕ → ℝ} {ts : Ticket → List ℕ}

def worklist (ts : Ticket → List ℕ) (z : Ticket) :=
  ordered (ts z) z.1.1.2.2.2

def lengthAt (T : Machine) (L : ℕ) (z : Ticket) := gates T L z.1

theorem list_audit (hl : 2 ≤ L) (hw : Weighted lib w) (hK : 0 ≤ K)
    (hx : ∀ b : ℕ, (b:ℝ) ≤ H * ((L^2)^e:ℕ) → w b ≤ (b:ℝ)^2*K)
    (zs : List Ticket)
    (hc : ∀ z ∈ zs, OnClock L z)
    (ha : ∀ z ∈ zs, actual V T lib L e z (ts z))
    (hr : ∀ z ∈ zs, max 1 (((decode z.1).change.cap:ℝ) / (decode z.1).D) ≤ H) :
    let P := (L^2)^e
    let rs := zs.map (restore L)
    peakRate (paid T L) rs ≤ P*(1+K) ∧
    ((zs.map (lengthAt T L)).sum:ℝ) ≤ volume rs * ((P:ℝ)*(1+K)) ∧
    Bounded (volume rs * P) (H*P) (zs.flatMap (worklist ts)) := by sorry

def Supply (V : Machine) (lib : Library) (t L : ℕ) (zs : List Ticket) : Prop :=
  ∀ z ∈ zs, ready V lib t (L^2) (decode z.1)

def Record (V T : Machine) (lib : Library) (L e : ℕ) (zs : List Ticket)
    (ts : Ticket → List ℕ) : Prop :=
  ∀ z ∈ zs, actual V T lib L e z (ts z) ∧
    paid T L (restore L z) = (lengthAt T L z:ℝ)

theorem audited_tree (layer : Layer61 V T t N₀ e) (hN : N₀ ≤ L^2)
    {n W d A : ℕ} {p : Deck} (tree : Tree L d n W (A:ℝ) p)
    (hu : usable L n W) (he : (n:ℝ) ≤ Real.exp L)
    (ha : 0 < A) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ))
    (hw : Weighted lib w) (hK : 0 ≤ K)
    (hx : ∀ b : ℕ, (b:ℝ) ≤ radius n W * ((L^2)^e:ℕ) → w b ≤ (b:ℝ)^2*K)
    (hs : Supply V lib t L (tape L d n W A)) :
    let zs := tape L d n W A
    let P := (L^2)^e
    ∃ ts : Ticket → List ℕ, Record V T lib L e zs ts ∧ p.supplied (paid T L) ∧
      peakRate (paid T L) p.requests ≤ P*(1+K) ∧
      ((zs.map (lengthAt T L)).sum:ℝ) ≤ volume p.requests * ((P:ℝ)*(1+K)) ∧
      Bounded (volume p.requests * P) (radius n W*P) (zs.flatMap (worklist ts)) := by sorry

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A clean pair of auxiliary wires routes unused two-qubit gates to the zero input -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

def skipper (s : Bool) : Bits 3 := fun i => if i=0 then s else false
def parked (i j f : Fin n) (hij : i ≠ j) (hfi : f ≠ i) (hfj : f ≠ j) :=
  [controlNot i j hij] ++ triple f j i hfj hfi hij.symm ++ [controlNot i j hij]

def exchangeBits (i j f : Fin n) (x : Bits n) : Bits n :=
  if x f then x ∘ Equiv.swap i j else x

theorem parked_run (i j f : Fin n) (hij : i ≠ j) (hfi : f ≠ i) (hfj : f ≠ j) (x : Bits n) :
    run (parked i j f hij hfi hfj) (ket x) = ket (exchangeBits i j f x) := by sorry

theorem exchange_at {f : Fin n} (x : Bits n) : exchangeBits i j f x i = if x f then x j else x i := by sorry

theorem exchange_away {f u : Fin n} (x : Bits n) (hi : u ≠ i) (hj : u ≠ j) :
    exchangeBits i j f x u = x u := by sorry

theorem exchange_twice {f : Fin n} (x : Bits n) (hfi : f ≠ i) (hfj : f ≠ j) :
    exchangeBits i j f (exchangeBits i j f x) = x := by sorry

def skipWire (n : ℕ) := right n 3 0
def parkedAt (i : Fin n) (j : Fin 3) (hj : j ≠ 0) :=
  parked (left n 3 i) (right n 3 j) (skipWire n) (separate _ _ _ _)
    (separate _ _ _ _).symm (fun h => hj (right_inj _ _ h.symm))
def swapAt (i : Fin n) (j : Fin 3) := exchangeBits (left n 3 i) (right n 3 j) (skipWire n)

theorem parkedAt_run (i : Fin n) (j : Fin 3) (hj : j ≠ 0) (x : Bits (n+3)) :
    run (parkedAt i j hj) (ket x) = ket (swapAt i j x) := by sorry

theorem swapAt_twice (i : Fin n) (j : Fin 3) (hj : j ≠ 0) (x : Bits (n+3)) :
    swapAt i j (swapAt i j x) = x := by sorry

theorem swapAt_skip (i : Fin n) (j : Fin 3) (hj : j ≠ 0) (x : Bits (n+3)) :
    swapAt i j x (skipWire n) = x (skipWire n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Proposition
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Proposition 3.2 with explicit precision padding, actual records,
and a single overhead exponent for the ordinary and controlled calls.
The child accuracy is specified individually before use. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open RecursionNode
open RowHalvingPrint (Token decode)
open InteractionLayerNext (Layer61)
open QueryPhysical (Library)
open GateBounds (narrow)
open Local (tokens count box ledger rate)
open Recursion (Node radius segmentSize)
open RowHalvingScale (Bounded)
variable {V T : Machine} {L m W A e t N₀ : ℕ} {lib : Library}

def degree (c e E : ℕ) := max c (max (8+2*e) E) + 1

theorem overhead (c e E : ℕ) {F : ℝ} (hF : F ≤ (L:ℝ)) (hL : 1000 ≤ L) :
    let b := degree c e E
    F*(L:ℝ)^E ≤ (L:ℝ)^b ∧ (L:ℝ)^b ≤ Real.exp ((b:ℝ)*L) ∧
    (L:ℝ)^c + 22*multiplier L (rate L e) ≤ (L:ℝ)^b := by sorry

def Resources (V T : Machine) (lib : Library) (L m W A e : ℕ)
    (ts : Token → List ℕ) (c b : ℕ) : Prop :=
  let z := copies 22 (tokens L m W A)
  let calls := copies 22 (fourierChildren L m W)
  let cost := (z.map (count lib T L ts)).sum
  let H := radius m W * (L:ℝ)^b
  let B := m * L^b
  LocalFiles V T lib L m W A e ts ∧
  2*(calls.map Prod.fst).sum ≤ m ∧
  (∀ i ∈ calls, 2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) ∧
  m*L^c + cost ≤ B ∧ Bounded B H (z.flatMap (ledger ts)) ∧
    Bounded B H (z.reverse.flatMap (fun x => (ledger ts x).reverse))

theorem resources (c E : ℕ) (hl : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    {J b : Site → ℕ} (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    {ts : Token → List ℕ} (book : LocalFiles V T lib L m W A e ts) :
    Resources V T lib L m W A e ts c (degree c e E) := by sorry

theorem proposition_3_2 (layer : Layer61 V T t N₀ e) (F : ℝ) (E : ℕ) :
    ∃ c : ℕ, ∀ a : ℝ, 0 < a →
    let A := ⌈a⌉₊
    let b := degree c e E
    ∀ {n L m W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ m → m ≤ n →
    0 < ε → ε ≤ 1/10 → Real.log (2*n/ε) ≤ L →
    1000+64*(A:ℝ) ≤ L → N₀ ≤ L^2 → F ≤ L →
    let B := (L:ℝ)^b
    F*(L:ℝ)^E ≤ B ∧ B ≤ Real.exp ((b:ℝ)*L) ∧
    ∀ {lib : Library}, (∀ x ∈ tokens L m W A, ready V lib t (L^2) (decode x)) →
    ∃ (ts : Token → List ℕ) (D : Node m W B),
      Resources V T lib L m W A e ts c b ∧
      List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
      ∀ (g : ℕ → ℕ → ℝ) (η : ℕ × ℕ → ℝ), ChildSupply L m W A g η →
        (narrow Main.data m W).both
          (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
            22*invoice g (fourierChildren L m W)) (Real.exp (-a*L)) ∧
        ∀ X p : ℝ, Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
          (narrow Main.data m W).both (D.work p X + D.children X g) (Real.exp (-a*L)) := by sorry

end FourierSchur.TransformReduction

end
end

-- Transform Reduction Market
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Per-call physical prices. Different (capacity, divisor) pairs may
be installed against different libraries at different rates. Reuse
their original circuits and exact ancilla witnesses in a single
library covering the root. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open Model QueryPhysical
open InteractionLayerNext (Installed)
open RecursionNode (Tree Deck Weighted basis_geometry scaling all_valid)
open RecursionNodePrint (usable usable_iff)
open RowCircuitGenerator (tape restore tape_eq)
open Recursion (radius radius_nonneg)
open RowHalvingPrint (decode)
variable {V : Machine} {L N M D t G R R' d A n W : ℕ} {δ : ℝ}
  {lib : Library} {p : Deck}

def pool (R : ℕ) : Library := fun _ b c => c.length ≤ b^2*R

theorem reprice {n g : ℕ} {c : Circuit n} {l : List ℕ}
    (h : Billed lib c g l) (hR : Priced lib R) (hr : R ≤ R') :
    Billed (pool R') c g l := by sorry

theorem same_installation (h : Installed V lib N M D G R δ)
    (hd : 0 < D) (hr : R ≤ R') :
    Installed V (pool R') N M D G R' δ := by sorry

def LocalRates (V : Machine) (t L : ℕ) (v : ℝ) (r : ℕ) : Prop :=
  ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ (L^2)^t ∧
      (R:ℝ) ≤ max 1 ((M:ℝ)/D) ^ v * (L:ℝ)^r ∧
      Installed V lib (L^2) M D G R δ

theorem pool_weighted (R : ℕ) : Weighted (pool R) (fun b => (b:ℝ)^2 * R) := by sorry

theorem host_price {v : ℝ} {r e : ℕ} (hv : 0 ≤ v)
    (hprice : LocalRates V t L v r) (tree : Tree L d n W (A:ℝ) p)
    (hu : usable L n W) (he : (n:ℝ) ≤ Real.exp L)
    (ha : 0 < A) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ)) :
    let P := (L^2)^e
    let K := scaling n W P v * (L:ℝ)^r
    ∃ (lib : Library) (w : ℕ → ℝ), Weighted lib w ∧
      (∀ a : ℕ, (a:ℝ) ≤ radius n W * P → w a ≤ (a:ℝ)^2 * K) ∧
      Supply V lib t L (tape L d n W A) := by sorry

end FourierSchur.TransformReduction

end
end

-- Transform Reduction Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Match the grouped Algorithm 5.2 output to the cost and the
physical accuracy at every direct row-extension site, at every depth.
The inverse bit and repeated keys are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.TransformReduction
open RowRecursionPrice (Input changes Change deformation)
open InteractionLayerNext (Rows52)
open RecursionNode (Site program schedule row Tree Deck)
open RecursionNodePrint (record table usable usable_iff table_next line_valid child_usable
  tickets planList statement)
open RowCircuitGenerator (Ticket tape sequence)
open RowHalvingPrint (rowToken pack decode decode_row)
open RowHalvingScale (tolerance)
open RowExtension (Book issue key_eq)
open QueryPhysical (Library)
variable {L M n m u s w d W A N₀ e t : ℕ} {V T : Machine}
  {zs : List Ticket} {lib : Library} {p : Deck}

def rowTicket (L u s w A : ℕ) (c : Change) : Ticket :=
  (rowToken L u s w (pack c),A)

theorem row_fee (T : Machine) (h : Input L M u s w) {c : Change}
    (hc : c ∈ changes L M u s w) :
    fee T L (row L u s w c) = (InteractionLayerNext.Rows.cost T (L^2) L M u s w c:ℝ) := by sorry

def FourRows (V T : Machine) (lib : Library) (L M u s w A e : ℕ) : Prop :=
  let P := (L^2)^e
  let H := max 1 ((M:ℝ)/(s+w:ℕ))*(((L^2:ℕ):ℝ)^e)
  let ε := tolerance (A:ℝ) L
  let cs := changes L M u s w
  RowRecursionPrice.Supply L M u s w (fun c => fee T L (row L u s w c)) ε ∧
    ∃ (R : ℕ) (bills : Change → List ℕ),
      Book V T lib (L^2) L M u s w (M*P) R H ε bills ∧
      (∀ c ∈ cs, actual V T lib L e (rowTicket L u s w A c) (bills c)) ∧
      ((cs.map (rowTicket L u s w A)).map (lengthAt T L)).sum ≤ 4*(M*P)*(1+R)

theorem row_group (rows : Rows52 V T t N₀ e) (hN : N₀ ≤ L^2)
    (h : Input L M u s w) (hclock : ∀ z ∈ zs, OnClock L z)
    (hs : Supply V lib t L zs) (hc : ∀ c ∈ changes L M u s w, rowTicket L u s w A c ∈ zs) :
    FourRows V T lib L M u s w A e := by sorry

theorem record_sites (hu : usable L n W) {r : RecursionNodePrint.Record}
    (hr : r ∈ table L d n W A) :
    usable L r.1 r.2.1 ∧ r = record L r.1 r.2.1 r.2.2.1 := by sorry

theorem all_rows (rows : Rows52 V T t N₀ e) (hN : N₀ ≤ L^2)
    (tree : Tree L d n W (A:ℝ) p) (hu : usable L n W)
    (he : (n:ℝ) ≤ Real.exp L) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ))
    (hs : Supply V lib t L (tape L d n W A)) :
    ∀ r ∈ table L d n W A, ∀ u s w : ℕ,
      Site.extend u s w ∈ program L r.1 r.2.1 →
      FourRows V T lib L (min r.1 (s*w)) u s w (r.2.2.1+4) e := by sorry

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park Two
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Conditional execution of every two-qubit gate fixing the all-zero vector -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

def quietGate (g : Gate n) := g.active = 1 ∨ g.U (ket (zeros g.active)) = ket (zeros g.active)
def quiet (c : Circuit n) := ∀ g ∈ c, quietGate g

theorem extend_blank {U : UnitaryOn k} (e : Model.Layout n k a) (x : Bits n)
    (h : U (ket (zeros k)) = ket (zeros k)) (h₀ : ∀ i : Fin k, x (e (.inl i)) = false) :
    extend e U (ket x) = ket x := by sorry

def skipSlot (n : ℕ) (s : Bool) := slot (flat n 3) (skipper s)
theorem skipSlot_ket (s : Bool) (x : Bits n) :
    skipSlot n s (ket x) = ket (join x (skipper s)) := by sorry

theorem park_idle (i : Fin n) (j : Fin 3) (hj : j ≠ 0) (v : Space n) :
    run (parkedAt i j hj) (skipSlot n false v) = skipSlot n false v := by sorry

theorem parked_blank (i j : Fin n) (hij : i ≠ j) (x : Bits n) :
    let z := swapAt j 2 (swapAt i 1 (join x (skipper true)))
    z (left n 3 i) = false ∧ z (left n 3 j) = false := by sorry

def parkTwo (e : Model.Layout n 2 a) (U : UnitaryOn 2) : Circuit (n+3) :=
  let i := e (.inl 0)
  let j := e (.inl 1)
  parkedAt i 1 (by decide) ++ parkedAt j 2 (by decide) ++
    place (flat n 3) [⟨2,.inr rfl,a,e,U⟩] ++
    parkedAt j 2 (by decide) ++ parkedAt i 1 (by decide)

theorem parkTwo_active (e : Model.Layout n 2 a) (U : UnitaryOn 2) (v : Space n) :
    run (parkTwo e U) (skipSlot n false v) = skipSlot n false (extend e U v) := by sorry

theorem parkTwo_skip (e : Model.Layout n 2 a) {U : UnitaryOn 2}
    (h : U (ket (zeros 2)) = ket (zeros 2)) (v : Space n) :
    run (parkTwo e U) (skipSlot n true v) = skipSlot n true v := by sorry

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Global
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The direct recursion with a single layer printer. The clock is
fixed once at the root. All leaf charges are lengths at the exact
addresses on the request tape, including inverse occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open GateBounds (narrow GateTheorem)
open QueryPhysical (Library)
open Recursion (radius weight radius_nonneg radius_one)
open RecursionNode (Tree Deck volume basis_geometry basisArithmetic weighted_requests
  Weighted priced_at_precision internal_precision lift_dimension scaling from_adaptive
  scaleBits scaleBits_bounds)
open RecursionNodePrint (usable usable_iff)
open RowCircuitGenerator (Ticket tape restore tape_eq)
open RowHalvingScale (Bounded)
open InteractionLayerNext (Goal Printed Layer61 Rows52)
variable {V T : Machine} {t N₀ e : ℕ}

theorem direct (layer : Layer61 V T t N₀ e) :
    ∃ b : ℕ, ∀ {u n W : ℕ} {ε : ℝ}, 2 ≤ u → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ u →
    let L := 2000*u
    N₀ ≤ L^2 →
    let zs := tape L (2*u+1) n W 1
    let P := (L^2)^e
    ∃ p : Deck, Tree L (2*u+1) n W 1 p ∧ zs.map (restore L) = p.requests ∧
      volume p.requests ≤ 2*L^6*n ∧
      (∀ v : ℝ, 0 ≤ v → (p.requests.map (basisArithmetic v)).sum ≤
        2*(L:ℝ)^6 * weight v n W) ∧
      ∀ {lib : Library} {w : ℕ → ℝ} {K : ℝ}, 0 ≤ K → Weighted lib w →
      (∀ a : ℕ, (a:ℝ) ≤ radius n W * P → w a ≤ (a:ℝ)^2*K) →
      Supply V lib t L zs →
      ∃ ts : Ticket → List ℕ, Record V T lib L e zs ts ∧
        Bounded (volume p.requests * P) (radius n W * P) (zs.flatMap (worklist ts)) ∧
        ((zs.map (lengthAt T L)).sum:ℝ) ≤ volume p.requests * ((P:ℝ)*(1+K)) ∧
        (narrow Main.data n W).both (p.fee (paid T L)) ε ∧
        p.fee (paid T L) ≤ n*(L:ℝ)^b*(1+P*(1+K)) := by sorry

theorem absorb {n W L : ℕ} {v : ℝ} (hL : 3 ≤ L) (hw : 1 ≤ W)
    (hw' : W ≤ n) (hv : 0 ≤ v) (b e r : ℕ) :
    let P := (L^2)^e
    n * (L:ℝ)^b * (1+P*(1+scaling n W P v*(L:ℝ)^r)) ≤
      weight v n W * (L:ℝ)^(b+2*e*(1+⌈v⌉₊)+r+1) := by sorry

theorem gate_bounds (layer : Layer61 V T t N₀ e) {τ : ℝ} (hτ : Rank.omega < τ)
    (h : ∃ r : ℕ, ∀ L : ℕ, 1000 ≤ L → N₀ ≤ L^2 → LocalRates V t L (τ-2) r) :
    GateTheorem Main.data τ := by sorry

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A controlled one-qubit gate with a readable matrix and exact phase -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open Control (split_promote)

def whenClear (U : UnitaryOn 1) :=
  multiplex (flat 1 1) (fun t => if t 0 then LinearIsometryEquiv.refl ℂ (Space 1) else U)
def antiPair (e : Model.Layout n 1 p) (i : Fin p) (U : UnitaryOn 1) :=
  pairGate (promote e (bitLayout i)) (whenClear U)

theorem antiPair_split (e : Model.Layout n 1 p) (i : Fin p) (U : UnitaryOn 1)
    (ψ : Space n) (t : Bits p) :
    split e (run (antiPair e i U) ψ) t =
      if t i then split e ψ t else U (split e ψ t) := by sorry

def parkOne (e : Model.Layout n 1 a) (U : UnitaryOn 1) :=
  antiPair (nest (flat n 3) e) (right a 3 0) U

theorem parkOne_split (e : Model.Layout n 1 a) (U : UnitaryOn 1)
    (ψ : Space (n+3)) (t : Bits 3) :
    split (flat n 3) (run (parkOne e U) ψ) t =
      if t 0 then split (flat n 3) ψ t else extend e U (split (flat n 3) ψ t) := by sorry

theorem parkOne_run (e : Model.Layout n 1 a) (U : UnitaryOn 1) (s : Bool) (v : Space n) :
    run (parkOne e U) (skipSlot n s v) = skipSlot n s (if s then v else extend e U v) := by sorry

def parkGate : Gate n → Circuit (n+3)
  | ⟨1,_,_,e,U⟩ => parkOne e U
  | ⟨2,_,_,e,U⟩ => parkTwo e U
  | _ => []

theorem parkGate_run (g : Gate n) (h : quietGate g) (s : Bool) (v : Space n) :
    run (parkGate g) (skipSlot n s v) = skipSlot n s (if s then v else g.act v) := by sorry

theorem parkGate_fee (g : Gate n) : 1 ≤ (parkGate g).length ∧ (parkGate g).length ≤ 29 := by sorry

def parkCircuit (c : Circuit n) := c.flatMap parkGate

theorem parkCircuit_run (h : quiet c) (s : Bool) (v : Space n) :
    run (parkCircuit c) (skipSlot n s v) = skipSlot n s (if s then v else run c v) := by sorry

theorem parkCircuit_fee (c : Circuit n) :
    c.length ≤ (parkCircuit c).length ∧ (parkCircuit c).length ≤ 29*c.length := by sorry

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Panel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Gate bounds directly from the common pulse panel, with the
original Compiles ancilla and the installed error. No printed layer
statement or assumption on individual Fourier children is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open GateBounds (narrow GateTheorem)
open RecursionNode (Tree Deck Devices devices_at_precision internal_precision scaling
  from_adaptive scaleBits precision_padding)
open RecursionNodePrint (usable usable_iff)
open RowCircuitGenerator (tape restore tape_eq)
open RowHalvingPrint (decode)
open RowHalvingPaid (rank)
open InteractionLayerPrice (peak)
open Recursion (weight radius_nonneg)
open QueryPhysical (Library)
variable {V : Machine} {t : ℕ}

/-- The polynomial envelope is uniform in the input and in depth.
Every actual request is taken from its occurrence on the tape. -/
theorem panel_devices (ht : 2 ≤ t) :
    ∃ N : ℕ, ∀ {d n W A L : ℕ} {p : Deck} {lib : Library}, N ≤ L^2 →
      Tree L d n W (A:ℝ) p → usable L n W → (n:ℝ) ≤ Real.exp L →
      1000+64*((A:ℝ)+7*d) ≤ (L:ℝ) → Supply V lib t L (tape L d n W A) →
      ∀ q ∈ p.requests, Devices lib ((L^2)^rank 1 10 (4*t+51)) q.2 q.1 := by sorry

theorem panel_gate_bounds {τ : ℝ} (hτ : Rank.omega < τ) (ht' : 2 ≤ t)
    (h : ∃ r N : ℕ, ∀ L : ℕ, 1000 ≤ L → N ≤ L → LocalRates V t L (τ-2) r) :
    GateTheorem Main.data τ := by sorry

end FourierSchur.TransformReduction

end
end

-- Transform Reduction Realized
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single choice of layer circuits across all precision levels,
child error profiles, local node calls and recursive occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open RecursionNode
open RowHalvingPrint (Token decode)
open InteractionLayerNext (Layer61)
open QueryPhysical (Library)
open GateBounds (narrow)
open Local (tokens count box ledger rate)
open Recursion (Node radius segmentSize)
open RowHalvingScale (Bounded)
open InteractionLayerNext (Rows52)
open RowCircuitGenerator (Ticket tape restore)
open Recursion (weight)

theorem realized (V : Machine) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (N₀ e : ℕ) (T : Machine),
    EffectiveLibraryBits.Fast (fun q => (T q).1) ∧
    (∀ q, (T q).1 = InteractionLayerNext.reqM q * InteractionLayerNext.reqN q ^ e) ∧
    Layer61 V T t N₀ e ∧ Rows52 V T t N₀ e ∧
    (∀ (F : ℝ) (E : ℕ),
    ∃ c : ℕ, ∀ a : ℝ, 0 < a →
    let A := ⌈a⌉₊
    let b := degree c e E
    ∀ {n L m W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ m → m ≤ n →
    0 < ε → ε ≤ 1/10 → Real.log (2*n/ε) ≤ L →
    1000+64*(A:ℝ) ≤ L → N₀ ≤ L^2 → F ≤ L →
    let B := (L:ℝ)^b
    F*(L:ℝ)^E ≤ B ∧ B ≤ Real.exp ((b:ℝ)*L) ∧
    ∀ {lib : Library}, (∀ x ∈ tokens L m W A, ready V lib t (L^2) (decode x)) →
    ∃ (ts : Token → List ℕ) (D : Node m W B),
      Resources V T lib L m W A e ts c b ∧
      List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
      ∀ (g : ℕ → ℕ → ℝ) (η : ℕ × ℕ → ℝ), ChildSupply L m W A g η →
        (narrow Main.data m W).both
          (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
            22*invoice g (fourierChildren L m W)) (Real.exp (-a*L)) ∧
        ∀ X p : ℝ, Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
          (narrow Main.data m W).both (D.work p X + D.children X g) (Real.exp (-a*L))) ∧
    ∃ b : ℕ, ∀ {u n W : ℕ} {ε : ℝ}, 2 ≤ u → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ u →
    let L := 2000*u
    N₀ ≤ L^2 →
    let zs := tape L (2*u+1) n W 1
    let P := (L^2)^e
    ∃ p : Deck, Tree L (2*u+1) n W 1 p ∧ zs.map (restore L) = p.requests ∧
      volume p.requests ≤ 2*L^6*n ∧
      (∀ v : ℝ, 0 ≤ v → (p.requests.map (basisArithmetic v)).sum ≤
        2*(L:ℝ)^6 * weight v n W) ∧
      ∀ {lib : Library} {w : ℕ → ℝ} {K : ℝ}, 0 ≤ K → Weighted lib w →
      (∀ a : ℕ, (a:ℝ) ≤ radius n W * P → w a ≤ (a:ℝ)^2*K) →
      Supply V lib t L zs →
      ∃ ts : Ticket → List ℕ, Record V T lib L e zs ts ∧
        Bounded (volume p.requests * P) (radius n W * P) (zs.flatMap (worklist ts)) ∧
        ((zs.map (lengthAt T L)).sum:ℝ) ≤ volume p.requests * ((P:ℝ)*(1+K)) ∧
        (narrow Main.data n W).both (p.fee (paid T L)) ε ∧
        p.fee (paid T L) ≤ n*(L:ℝ)^b*(1+P*(1+K)) := by sorry

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing controlled entries from the matrix digits of a single-qubit gate -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open Toffoli (perm cx)
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry)
variable {α : Type} [Data α]

structure ParkTables where
  E : Ix → Numerators 1
  C : Ix → Numerators 2
  V : Ix → Numerators 2
  B : Ix → Numerators 2
  fe : Fast E
  fc : Fast C
  fv : Fast V
  fb : Fast B
  ae : ∀ q, Accurate (LinearIsometryEquiv.refl ℂ (Space 1)) (E q) q.val
  ac : ∀ q, Accurate (perm cx) (C q) q.val
  av : ∀ q, Accurate rootX (V q) q.val
  ab : ∀ q, Accurate rootXBack (B q) q.val

theorem parkTables : Nonempty ParkTables := by sorry

def parkMatrix (A E : Numerators 1) : Numerators 2 := fun i j =>
  let u := Model.splitBits (flat 1 1) i
  let v := Model.splitBits (flat 1 1) j
  if u.1 = v.1 then (if u.1 0 then E u.2 v.2 else A u.2 v.2) else (0,0)

theorem parkMatrix_fast {A E : α → Numerators 1} (ha : Fast A) (he : Fast E) :
    Fast (fun q => parkMatrix (A q) (E q)) := by sorry

theorem park_entry (U : UnitaryOn 1) (t s x y : Bits 1) :
    entry 2 (whenClear U) (pack (flat 1 1) t x) (pack (flat 1 1) s y) =
    if t=s then (if t 0 then entry 1 (LinearIsometryEquiv.refl ℂ (Space 1)) x y else entry 1 U x y)
    else 0 := by sorry

theorem parkMatrix_acc {A E : Numerators 1} {U : UnitaryOn 1}
    (ha : Accurate U A p) (he : Accurate (LinearIsometryEquiv.refl ℂ (Space 1)) E p) :
    Accurate (whenClear U) (parkMatrix A E) p := by sorry

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Installation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A dimension tariff suffices. Restrict each physical library to
the dimensions actually used in the slot and its adjoint. This yields
the integer quadratic rate required by the panel, including rounding.
No circuit, error or work-register bound is replaced. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open QueryPhysical (Library Billed Proposition71)
open QueryPulseThreshold (threshold)
open RecursionNode (Weighted charges range_charge range_billed onRange dial digitalTolerance)
open InteractionLayerNext (Slot Installed)
open OriginalAlphabet
variable {V : Machine} {t L M D G K j r : ℕ} {lib : Library} {v δ H : ℝ}

/-- Both the general physical compilation and the fixed printable
slot carry the exact constants of the original physical interface. -/
def DigitalSupply (V : Machine) (t L : ℕ) (v : ℝ) (r : ℕ) : Prop :=
  threshold (1+4+6) 1 10 ≤ L^2 ∧
  ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    ∃ (lib : Library) (G : ℕ) (δ : ℝ),
      G ≤ (L^2)^t ∧ 0 ≤ δ ∧ δ ≤ digitalTolerance L ∧
      Weighted lib (charges v ((L:ℝ)^r)) ∧
      Proposition71 lib (dial L) M D D G δ ∧
      ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
        Slot (V (Nat.pair (GridPrinter.Request.key (0,0,K,D,L^2-1)) j)) lib
          (dial L) K j D G δ

def raised (t r : ℕ) (v : ℝ) := 2*t*⌈v⌉₊ + r + 1

theorem rate_ceiling (hL : 2 ≤ L) (hH : 1 ≤ H)
    (hv : 0 ≤ v) (hG : G ≤ (L^2)^t) (r : ℕ) :
    (⌈(H*G)^v * (L:ℝ)^r⌉₊:ℝ) ≤ H^v * (L:ℝ)^raised t r v := by sorry

theorem install_by_dimension (hL : 2 ≤ L) (hv : 0 ≤ v)
    (h : DigitalSupply V t L v r) :
    LocalRates V t L v (raised t r v) := by sorry

open GateBounds (GateTheorem)

theorem panel_by_dimension {τ : ℝ} (hτ : Rank.omega < τ) (ht : 2 ≤ t)
    (h : ∃ r N : ℕ, ∀ L : ℕ, 1000 ≤ L → N ≤ L → DigitalSupply V t L (τ-2) r) :
    GateTheorem Main.data τ := by sorry

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary stream for each seven-gate conditional exchange -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open Toffoli (perm cx)
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry)
variable {α : Type} [Data α]

def parkTape (T : ParkTables) (p : Ix) (i j f : ℕ) :=
  recordTwo i j (T.C p) ++
  (recordTwo j i (T.V p) ++ recordTwo f j (T.C p) ++ recordTwo j i (T.B p) ++
    recordTwo f j (T.C p) ++ recordTwo f i (T.V p)) ++
  recordTwo i j (T.C p)

theorem parkTape_fast {i j f : α → ℕ} {r : α → Ix} (T : ParkTables)
    (hp : Fast r) (hi : Fast i) (hj : Fast j) (hf : Fast f) :
    Fast (fun q => parkTape T (r q) (i q) (j q) (f q)) := by sorry

theorem parkTape_run (T : ParkTables) (r : Ix) (i j f : Fin n)
    (hij : i ≠ j) (hfi : f ≠ i) (hfj : f ≠ j) :
    Stream r.val (parked i j f hij hfi hfj) (parkTape T r i.val j.val f.val) := by sorry

theorem pair_tape (e : Model.Layout n 2 a) (U : UnitaryOn 2) (A : Numerators 2)
    (h : Accurate U A p) :
    Stream p (pairGate e U) (recordTwo (e (.inl 0)).val (e (.inl 1)).val A) := by sorry

def parkTwoTape (T : ParkTables) (r : Ix) (n i j : ℕ) (A : Numerators 2) :=
  parkTape T r i (n+1) n ++ parkTape T r j (n+2) n ++ recordTwo i j A ++
    parkTape T r j (n+2) n ++ parkTape T r i (n+1) n

theorem parkTwoTape_run (T : ParkTables) (r : Ix) (e : Model.Layout n 2 a)
    (U : UnitaryOn 2) (A : Numerators 2) (h : Accurate U A r.val) :
    Stream r.val (parkTwo e U) (parkTwoTape T r n (e (.inl 0)).val (e (.inl 1)).val A) := by sorry

theorem parkOneTape_run (T : ParkTables) (r : Ix) (e : Model.Layout n 1 a)
    (U : UnitaryOn 1) (A : Numerators 1) (h : Accurate U A r.val) :
    Stream r.val (parkOne e U) (recordTwo (e (.inl 0)).val n (parkMatrix A (T.E r))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Park Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From any uniform gate stream to a uniform conditional stream -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open Toffoli (perm cx)
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry)
variable {α : Type} [Data α]

open TMAdjointGate (large fast_raw fast_one fast_two)
open SKInput (Slot)
open TMList (Rows)
open Polynomial (X eval_X)

abbrev ParkEntry := (ℕ × Ix) × Entry
def encodePark (T : ParkTables) (z : ParkEntry) :=
  let a := TMParse.wire z.2.g 0
  let b := TMParse.wire z.2.g 1
  if large z.2 then parkTwoTape T z.1.2 z.1.1 a b (TMAdjointGate.two z.2)
  else recordTwo a z.1.1 (parkMatrix (TMAdjointGate.one z.2) (T.E z.1.2))

theorem encodePark_fast (T : ParkTables) : Fast (encodePark T) := by sorry

theorem encodePark_stream (T : ParkTables) (r : Ix) (g : Gate n) (A : Numerators g.active)
    (h : Accurate g.U A r.val) :
    Stream r.val (parkGate g) (encodePark T ((n,r),⟨n,g,A⟩)) := by sorry

def parkOutput (T : ParkTables) (z : (ℕ × Rows Entry) × Ix) :=
  unsigned (z.1.1+3) ++ z.1.2.vals.flatMap (fun s => encodePark T ((z.1.1,z.2),s))

theorem parkOutput_fast (T : ParkTables) : Fast (parkOutput T) := by sorry

theorem park_stream (T : ParkTables) (L : List (Slot n)) (p : ℕ) :
    Stream p (parkCircuit (L.map Slot.g))
      ((TMAdjoint.rows L p).2.vals.flatMap (fun s => encodePark T ((n,⟨p⟩),s))) := by sorry

variable {w : ℕ → ℕ} {C : ∀ i, Circuit (w i)}
theorem parkCircuit_print (h : Uniform parameters w C) :
    Uniform parameters (fun q => w q+3) (fun q => parkCircuit (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Quiet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The zero-vector condition is invariant under composition, placement and inversion -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

theorem quiet_nil : quiet ([] : Circuit n) := by sorry

theorem quiet_cons (hg : quietGate g) (hc : quiet c) : quiet (g::c) := by sorry

theorem quiet_single (hg : quietGate g) : quiet [g] := by sorry

theorem quiet_cat (hc : quiet c) (hd : quiet d) : quiet (c++d) := by sorry

theorem quiet_dagger (hc : quiet c) : quiet (dagger c) := by sorry

theorem quiet_place (e : Model.Layout N n a) (hc : quiet c) : quiet (place e c) := by sorry

theorem quiet_carry (t : ℕ) (hc : quiet c) : quiet (carry t c) := by sorry

theorem quiet_widen (h : n≤N) (hc : quiet c) : quiet (widen h c) := by sorry

theorem quiet_rows {α : Type} {f : α → Circuit n} (l : List α) (hf : ∀ a, quiet (f a)) :
    quiet (l.flatMap f) := by sorry

theorem quiet_ite {A : Prop} [Decidable A] (hc : quiet c) (hd : quiet d) :
    quiet (if A then c else d) := by sorry

theorem quiet_one (h : g.active = 1) : quiet [g] := by sorry

theorem quiet_not (i : Fin n) : quiet [bitNot i] := by sorry

theorem fixed_cx : Toffoli.perm Toffoli.cx (ket (zeros 2)) = ket (zeros 2) := by sorry

theorem quiet_cnot (i j : Fin n) (h : i ≠ j) : quiet [controlNot i j h] := by sorry

theorem fixed_root : rootX (ket (zeros 2)) = ket (zeros 2) := by sorry

theorem fixed_root_back : rootXBack (ket (zeros 2)) = ket (zeros 2) := by sorry

theorem quiet_triple (i j f : Fin n) (hij : i ≠ j) (hif : i ≠ f) (hjf : j ≠ f) :
    quiet (triple i j f hij hif hjf) := by sorry

theorem fixed_switch : BinaryQFT.switch (ket (zeros 2)) = ket (zeros 2) := by sorry

theorem quiet_switch (i j : Fin n) : quiet (switchWires i j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Quiet Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The reversible compiler, bridges, and both external record codecs satisfy the routing condition -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

theorem quiet_pull (t n j : ℕ) (h : j≤n) : quiet (pull t n j h) := by sorry

theorem quiet_shift (t n : ℕ) : quiet (shift t n) := by sorry

theorem quiet_drop (k : ℕ) : quiet (drop k) := by sorry

theorem quiet_bridge (h : n+m≤N) {F G : Circuit N} (hf : quiet F) (hg : quiet G) :
    quiet (frontBridge h F G) := by sorry

theorem quiet_tap (s : Tap n) : quiet (tapGate s) := by sorry

theorem quiet_plan (r : TracePlan m n) : quiet (emitPlan r) := by sorry

theorem quiet_window {s c : ℕ} {R : ℕ → Step} {O : ℕ → ℕ}
    (h : Windows N a n b s c t) (hr : Live n t R)
    (ho : Accepts (n+t) s O) : quiet (windowEmit h hr ho) := by sorry

theorem quiet_wireBridge (r : WireRule n m t) (s : WireRule m n t)
    (hn : 0<n) (hm : 0<m) (hw : n+m+t<N) :
    quiet (wireBridge r s hn hm hw) := by sorry

theorem quiet_inputCodec (hk : 2≤k) (h : k≤n) : quiet (inputCodec hk h) := by sorry

theorem quiet_labelCodec (hk : 2≤k) (h : k≤n) : quiet (labelCodec hk h) := by sorry

theorem quiet_peelGate (hn : 0<n) (h : k≤n) : quiet (peelGate hn h) := by sorry

theorem quiet_unpeel (q j : ℕ) : quiet (unpeel q j) := by sorry

theorem quiet_peel (q : ℕ) : quiet (peel q) := by sorry

theorem quiet_range {U : ℕ → Circuit n} (h : ∀ i, quiet (U i)) (k : ℕ) :
    quiet (rowRange U k) := by sorry

theorem quiet_packet (hk : 2≤k) (h : k≤n) (q : ℕ) (hq : quiet (generatedQFT q)) :
    quiet (packetQFT hk h q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Put the computed overflow bit on the physical control of the three-wire
parking circuit. The other two wires are zero and can be used by the guard. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model Model.Generation EffectiveLibraryBits A2TM Control ShuffleLift
open SmallUniform SmallEraseTM
open NandCompiler (ket join left right join_left join_right bits_ext)
open BinaryQFT (switchWires switch)
open scoped Classical

variable {n N : ℕ}
def first (h : n < N) : Fin (N+3) := ⟨n,by omega⟩
def dest (N : ℕ) : Fin (N+3) := ⟨N,by omega⟩
def route (h : n < N) : Circuit (N+3) := switchWires (first h) (dest N)

theorem apart (h : n < N) : first h ≠ dest N := by sorry

theorem route_length (h : n < N) : (route h).length = 1 := by sorry

theorem route_print {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v)
    (h : ∀ q, u q < v q) :
    Uniform parameters (fun q => v q + 3) (fun q => route (h q)) := by sorry

theorem route_run (h : n < N) (f : Bool) (y : Bits n) :
    run (route h) (ReachPad (show n+1 ≤ N+3 by omega)
      (slot (flat n 1) (fun _ => f) (ket y))) =
      skipSlot N f (ReachPad h.le (ket y)) := by sorry

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Quiet Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The phase gates, binary Fourier rows, erasure step and real rotations preserve routing -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

open BinaryQFT (diag hGate phaseRow compile tail upper)
theorem quiet_diag {φ : Bits 2 → ℝ} (h : φ (zeros 2)=0) :
    diag φ (ket (zeros 2)) = ket (zeros 2) := by sorry

theorem quiet_sign (i j : Fin n) (h : i ≠ j) : quiet [pairedSign i j h] := by sorry

theorem quiet_phases (a : Fin n) (w : Fin p ↪ Fin n) (h : ∀ i, w i ≠ a) :
    quiet (phaseRow a w h) := by sorry

theorem quiet_binary (w v : Fin p ↪ Fin n) : quiet (compile w v) := by sorry

theorem quiet_digit (m : ℕ) : quiet (SmallErase.digit m) := by sorry

theorem quiet_erase (k : ℕ) : quiet (SmallLayer.erase k) := by sorry

theorem quiet_turnMatrix (a : ℝ) :
    turnMatrix a (ket (zeros 2)) = ket (zeros 2) := by sorry

theorem quiet_turn (i j : Fin n) (h : i ≠ j) (a : ℝ) : quiet (turning i j h a) := by sorry

theorem quiet_reflect {T : Circuit (n+(1+a))} (b : Bool) (h : quiet T) :
    quiet (SmallReflectionTM.reflect b T) := by sorry

theorem quiet_program {A S D : Circuit n} (ha : quiet A) (hs : quiet S) (hd : quiet D)
    (p : ℕ) : quiet (SmallAmplify.program A S D p) := by sorry

theorem quiet_boost {c : Circuit n} {S D : Circuit (n+(1+a))}
    (hc : quiet c) (hs : quiet S) (hd : quiet D) (p : ℕ) : quiet (boost c S D p) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A generated flag in the decoder's control position. The output is
valid for coherent sums with length-dependent skip bits. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model Model.Generation NandCompiler Control ShuffleLift RowRecursion
open SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open BinaryQFT (switchWires switch)
open RowRecursionBoundary (packed)
open RowCut (Words)
open AppendInsert (Source)
open CutWidth (cutoff)
open scoped Classical

variable {M r d h w N : ℕ}

theorem strict (h : room M d ≤ N) : region M d < N := by sorry

def prepare (b : ℕ) (h : room M d ≤ N) : Circuit (N+3) :=
  widen (h.trans (Nat.le_add_right _ 3)) (circuit M d b) ++ route (strict h)

theorem prepare_price (b : ℕ) (h : room M d ≤ N) :
    (prepare b h).length ≤ price M (CosetCode.n M d)+1 := by sorry

theorem prepare_quiet (b : ℕ) (h : room M d ≤ N) : quiet (prepare b h) := by sorry

theorem prepare_print {m e b n : ℕ → ℕ} (hm : Fast m) (he : Fast e) (hb : Fast b)
    (hn : Fast n) (h : ∀ q, room (m q) (e q) ≤ n q) :
    Uniform parameters (fun q => n q+3) (fun q => prepare (b q) (h q)) := by sorry

theorem prepare_basis (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) (i : Upper M r d) :
    run (prepare b hk) (ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3))
      (ket (rawBits hd i))) =
      skipSlot N (overflow b (lengthField i) (lengthField i))
        (ReachPad (strict hk).le (ket (rawBits hd i))) := by sorry

def separated (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) (u : Words (Upper M r d)) :=
  ∑ i, u i • skipSlot N (overflow b (lengthField i) (lengthField i))
    (ReachPad (strict hk).le (ket (rawBits hd i)))

theorem prepare_run (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) (u : Words (Upper M r d)) :
    run (prepare b hk) (ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3))
      (liftWords (rawBits hd) u)) = separated hd b hk u := by sorry

theorem prepare_inverse (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) (u : Words (Upper M r d)) :
    run (dagger (prepare b hk)) (separated hd b hk u) =
      ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3)) (liftWords (rawBits hd) u) := by sorry

theorem prepare_all : Uniform parameters (fun q => requestRoom q + 3)
    (fun q => prepare
      (q.unpair.2.unpair.1*cutoff q.unpair.1.unpair.1
        (q.unpair.1.unpair.2+q.unpair.2.unpair.1) q.unpair.2.unpair.2)
      (M:=q.unpair.1.unpair.1) (d:=q.unpair.2.unpair.1) (le_refl (requestRoom q))) := by sorry

def lastWire (N : ℕ) : Fin (N+3) := ⟨N+2,by omega⟩
def finish (N : ℕ) : Circuit (N+3) := switchWires (dest N) (lastWire N)

theorem finish_apart (N : ℕ) : dest N ≠ lastWire N := by sorry

theorem finish_print {v : ℕ → ℕ} (hv : Fast v) :
    Uniform parameters (fun q => v q + 3) (fun q => finish (v q)) := by sorry

theorem finish_run (f : Bool) (x : Space N) :
    run (finish N) (skipSlot N f x) =
      slot (flat (N+2) 1) (fun _ => f) (ReachPad (Nat.le_add_right N 2) x) := by sorry

def guard (hn : region M d < N) (c : Circuit N) : Circuit (N+3) :=
  route hn ++ parkCircuit c ++ finish N

theorem guard_print {m e n : ℕ → ℕ} {c : ∀ q, Circuit (n q)}
    (hm : Fast m) (he : Fast e) (hn : Fast n)
    (h : ∀ q, region (m q) (e q) < n q) (hc : Uniform parameters n c) :
    Uniform parameters (fun q => n q+3) (fun q => guard (h q) (c q)) := by sorry

theorem guard_cost (hn : region M d < N) (c : Circuit N) :
    (guard hn c).length ≤ 2+29*c.length := by sorry

theorem before_guard (hd : 1 ≤ d) (hn : region M d < N)
    (s : Bool) (u : Words (Upper M r d)) :
    run (route hn) (ReachPad (show RowRecursion.flagged M d ≤ N+3 by
        unfold RowRecursion.flagged; unfold region at hn; omega)
      (liftWords (fun i => branchBits hd i s) u)) =
      skipSlot N s (ReachPad hn.le (liftWords (rawBits hd) u)) := by sorry

theorem guard_run (hd : 1 ≤ d) (hn : region M d < N) {c : Circuit N}
    (hc : quiet c) (s : Bool) (u : Words (Upper M r d)) :
    let x := ReachPad hn.le (liftWords (rawBits hd) u)
    run (guard hn c) (ReachPad (show RowRecursion.flagged M d ≤ N+3 by
        unfold RowRecursion.flagged; unfold region at hn; omega)
      (liftWords (fun i => branchBits hd i s) u)) =
      slot (flat (N+2) 1) (fun _ => s)
        (ReachPad (Nat.le_add_right N 2) (if s then x else run c x)) := by sorry

theorem guarded (hd : 1 ≤ d) (hn : region M d < N) {c : Circuit N} (hc : quiet c)
    (t : ℝ) (v r h w : ℕ) :
    Guarded hd t v (fun ψ : Words (Source M r d h w) =>
      run c (ReachPad hn.le (packed hd t v ψ))) (2+29*c.length) 0 := by sorry

def guardedTest (b : ℕ) (hk : room M d ≤ N) (c : Circuit N) :=
  widen (hk.trans (Nat.le_add_right _ 3)) (circuit M d b) ++ guard (strict hk) c

theorem guardedTest_print {m e b n : ℕ → ℕ} {c : ∀ q, Circuit (n q)}
    (hm : Fast m) (he : Fast e) (hb : Fast b) (hn : Fast n)
    (h : ∀ q, room (m q) (e q) ≤ n q) (hc : Uniform parameters n c) :
    Uniform parameters (fun q => n q+3) (fun q => guardedTest (b q) (h q) (c q)) := by sorry

theorem guardedTest_cost (b : ℕ) (hk : room M d ≤ N) (c : Circuit N) :
    (guardedTest b hk c).length ≤ price M (CosetCode.n M d)+(2+29*c.length) := by sorry

theorem guardedTest_run (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) {c : Circuit N}
    (hc : quiet c) (i : Upper M r d) :
    let s := overflow b (lengthField i) (lengthField i)
    let x := ReachPad (strict hk).le (ket (rawBits hd i))
    run (guardedTest b hk c) (ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3))
        (ket (rawBits hd i))) =
      slot (flat (N+2) 1) (fun _ => s)
        (ReachPad (Nat.le_add_right N 2) (if s then x else run c x)) := by sorry

theorem ideal_action (hd : 1 ≤ d) (hn : region M d < N) {c : Circuit N} (hc : quiet c)
    (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    run (guard hn c) (ReachPad (show RowRecursion.flagged M d ≤ N+3 by
        unfold RowRecursion.flagged; unfold region at hn; omega) (ideal hd t v ψ)) =
      ReachPad (Nat.le_add_right N 3) (run c (ReachPad hn.le (packed hd t v ψ))) := by sorry

theorem guardedTest_error {Δ : ℕ} {L C A : ℝ}
    (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (hk : room M (2*Δ) ≤ N)
    {c : Circuit N} (hc : quiet c) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let t := AppendInsert.parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3)) (input hd t ψ)
    let y := ReachPad (Nat.le_add_right N 3)
      (run c (ReachPad (strict hk).le (packed hd t v ψ)))
    let u := guardedTest (2*Δ*v) hk c
    ‖run u x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger u) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Quiet Tests
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Routing through the actual masked comparators and tableau validity circuits -/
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

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

theorem quiet_negative (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    quiet (negativeAnd i j k hij hik hjk) := by sorry

theorem quiet_testRow (n j : ℕ) : quiet (testRow n j) := by sorry

theorem quiet_blank (n : ℕ) : quiet (blankTest n) := by sorry

theorem quiet_borrow (n d j : ℕ) : quiet (borrowRow n d j) := by sorry

theorem quiet_cmp (n d : ℕ) : quiet (cmp n d) := by sorry

theorem quiet_literal (b : Bool) (n j : ℕ) : quiet (literal b n j) := by sorry

theorem quiet_fold (b : Bool) (n : ℕ) : quiet (foldGate b n) := by sorry

theorem quiet_failure (b : Bool) (n : ℕ) : quiet (failure b n) := by sorry

theorem quiet_copyBack {T : Circuit n} (i j : Fin n) (h : i ≠ j) (ht : quiet T) :
    quiet (copyBack T i j h) := by sorry

theorem quiet_probe {s H : ℕ} {T : Circuit (n+(1+a))}
    (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ H) (r : Fin H)
    (hr : N ≤ r.val ∧ r.val < N+3) (ht : quiet T) : quiet (probe hs hw r hr T) := by sorry

theorem quiet_conjunction {s r H : ℕ} {T : Circuit (n+(1+a))} {U : Circuit (m+(1+b))}
    (hs : s+n ≤ N) (hr : r+m ≤ N) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (ht : quiet T) (hu : quiet U) : quiet (conjunction hs hr ha hb T U) := by sorry

theorem quiet_head {H : ℕ} {T : Circuit (n+(1+a))} (h : n+3+(1+a) ≤ H) (N : ℕ)
    (ht : quiet T) : quiet (headTest h N T) := by sorry

theorem quiet_outer {d H : ℕ} {T : ℕ → Circuit (n+(1+a))}
    (h : d+4+a ≤ H) (h' : d+1+3+(1+(d+1)) ≤ H) (ht : ∀ i, quiet (T i)) :
    quiet (outerTest h h' T) := by sorry

theorem quiet_checker (b : Bool) (m n : ℕ) : quiet (foldCheck b m n) := by sorry

theorem quiet_slot (P : SlotTable k m n) : quiet (slotTable P) := by sorry

theorem quiet_path (k : ℕ) : quiet (rawChecker k) := by sorry

theorem quiet_padded {H : ℕ} {T : Circuit (n+(1+a))} (h : n < N)
    (ha : 3+a ≤ H) (ht : 16*(2*N+2)+3 ≤ H) (he : quiet T) : quiet (paddedTest h ha ht T) := by sorry

theorem quiet_source (h : before k < N) : quiet (sourceCheck h (rawChecker k)) := by sorry

theorem quiet_dest (h : wires k < N) : quiet (destCheck h (rawChecker (k+1))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A chronological scan of a flat sparse path. Each nonzero digit adds
one to the upper word length. The result is the original path clock. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Scan
open Model SmallUniform AppendRoute Finset
open scoped Classical
variable {n M a k : ℕ} {v : ℕ → Bool}

def val (x : Reg M) (i : ℕ) := if h : i<M then (x ⟨i,h⟩).val else 0
def tallied (x : Reg M) (k : ℕ) := ∑ i ∈ range k, if 0 < val x i then 1 else 0

theorem tallied_mono (x : Reg M) (hk : k ≤ M) : tallied x k ≤ tallied x M := by sorry

theorem tallied_all (x : Reg M) :
    tallied x M = (univ.filter fun i => 0 < x i).card := by sorry

def width (M : ℕ) := bits (2*M)
def fee (M : ℕ) := block (width M) + sumFee (bits M)
def size (M : ℕ) := 2 + fee M*M
def base (n M k : ℕ) := n+2+fee M*k
def prior (n M a k j : ℕ) :=
  if k=0 then a+j else sumWord (base n M (k-1)+block (width M)) j
def bit (n M k j : ℕ) :=
  if j=0 then base n M k+7*width M else n
def piece (n M a k : ℕ) :=
  concatAt (block (width M))
    (compareRows (base n M k) (fixedWord n 0) (wordAt 0 (width M) k))
    (sumRows (base n M k+block (width M)) (prior n M a k) (bit n M k))
def program (n M a : ℕ) :=
  concatAt 2 firstPair (tile (fee M) (piece n M a))

theorem prior_safe (ha : a+bits M ≤ n) (k : ℕ) :
    Accepts (base n M k) (bits M) (prior n M a k) := by sorry

theorem last_safe (ha : a+bits M ≤ n) :
    Accepts (n+size M) (bits M) (prior n M a M) := by sorry

theorem safe (ha : a+bits M ≤ n) (hm : M*width M ≤ n) :
    Live n (size M) (program n M a) := by sorry

theorem bit_value (hz : FixedPair v n) (M k : ℕ) :
    Encodes v (bits M) (bit n M k) (if v (base n M k + 7*width M) then 1 else 0) := by sorry

theorem step_run {x y : ℕ} (hz : FixedPair v n)
    (hx : Encodes v (width M) (wordAt 0 (width M) k) x)
    (hy : Encodes v (bits M) (prior n M a k) y)
    (h₁ : x < 2^width M) (h₂ : y+(if 0<x then 1 else 0) < 2^bits M)
    (hr : Runs (base n M k) (fee M) (piece n M a k) v) :
    Encodes v (bits M) (prior n M a (k+1)) (y+(if 0<x then 1 else 0)) := by sorry

theorem scan_run {x : Reg M} {u : ℕ}
    (hx : ∀ i < M, Encodes v (width M) (wordAt 0 (width M) i) (val x i))
    (hu : Encodes v (bits M) (fun j => a+j) u)
    (hc : u+tallied x M ≤ M) (hr : Runs n (size M) (program n M a) v) :
    Encodes v (bits M) (prior n M a M) (u+tallied x M) := by sorry

end FourierSchur.RowRecursionPrint.Scan

/-! A reversible clock-regeneration bridge on the explicit Packed path
layout. Arbitrary payload bits after the upper clock are preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Scan
open Model SmallUniform AppendRoute
open LabelConversion (Packed)
open NandCompiler (ket join)
open BitCircuit (code)
open scoped Classical
variable {M n r d h w : ℕ}

def offset (M : ℕ) := M*width M+M*width M
def span (M n : ℕ) := M*width M+(M*width M+(bits M+n))
def full (M n : ℕ) := bits M+span M n
def space (M n : ℕ) := span M n + full M n + size M + 1

def input (x y : Reg M) (u : Fin (M+1)) (z : Bits n) : Bits (span M n) :=
  join (code (⟨x⟩ : Packed M (Digit M)))
    (join (code (⟨y⟩ : Packed M (Digit M))) (join (code u) z))

theorem ceiling (M n : ℕ) : offset M + bits M ≤ span M n := by sorry

def forward (M n : ℕ) : WireRule (span M n) (full M n) (size M) where
  rows := program (span M n) M (offset M)
  taps := joinAt (bits M) (prior (span M n) M (offset M) M) id
  live := safe (ceiling M n) (Nat.le_add_right _ _)
  before := join_safe (last_safe (ceiling M n)) ((seq_safe _).weaken (Nat.le_add_right _ _))

def backward (M n : ℕ) : WireRule (full M n) (span M n) (size M) where
  rows := fun _ => fixedStep false
  taps := fun i => bits M+i
  live := by intro i _; simp [fixedStep,permitted]
  before := (seq_at (bits M) (span M n)).weaken (Nat.le_add_right _ _)

theorem correct {x : Reg M} (y : Reg M) {u b : Fin (M+1)} (z : Bits n)
    (hc : u.val+tallied x M=b.val) :
    (forward M n).Maps (input x y u z) (join (code b) (input x y u z)) := by sorry

theorem undo (u : Fin (M+1)) (x : Bits (span M n)) :
    (backward M n).Maps (join (code u) x) x := by sorry

theorem positive (hm : 1 ≤ M) (n : ℕ) : 0 < span M n := by sorry

theorem positive_full (hm : 1 ≤ M) (n : ℕ) : 0 < full M n := by sorry

def gates (hm : 1 ≤ M) (n : ℕ) : Circuit (space M n) :=
  wireBridge (forward M n) (backward M n) (positive hm n) (positive_full hm n)
    (Nat.lt_succ_self _)

theorem silent (hm : 1 ≤ M) (n : ℕ) : quiet (gates hm n) := by sorry

theorem cost (hm : 1 ≤ M) (n : ℕ) :
    1 ≤ (gates hm n).length ∧ (gates hm n).length ≤ 24*size M+span M n+2*full M n := by sorry

theorem left (M n : ℕ) : span M n ≤ space M n := by sorry

theorem right (M n : ℕ) : full M n ≤ space M n := by sorry

theorem gate_run (hm : 1 ≤ M) (x y : Reg M) (u b : Fin (M+1)) (z : Bits n)
    (hc : u.val+tallied x M=b.val) :
    run (gates hm n) (ReachPad (left M n) (ket (input x y u z))) =
      ReachPad (right M n) (ket (join (code b) (input x y u z))) := by sorry

open AppendInsert (Source key record restrict)

def lower (x : Source M r d h w) (z : Bits n) :=
  input (record (key (r+d) x) false) (record (key (r+d) x) true) (restrict r d h x).1 z

theorem restore (hm : 1 ≤ M) (x : Source M r d h w) (z : Bits n) :
    let s := ReachPad (left M n) (ket (lower x z))
    let t := ReachPad (right M n) (ket (join (code x.1) (lower x z)))
    run (gates hm n) s = t ∧ run (dagger (gates hm n)) t = s := by sorry

end FourierSchur.RowRecursionPrint.Scan

end
end
end
