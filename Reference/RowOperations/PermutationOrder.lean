import Reference.RowOperations.RowRecursionPrintJoin
import Reference.Uniformity.GeneratedCircuits
import Reference.AlphabetCircuits.DensePair
import Reference.Gaussian.Sign
import Reference.Recursion.RecursionNodeGlobalCircuit
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Recursion.RecursionNodeTreeCost
import Reference.Arithmetic.ConditionalProbabilities
import Reference.RowOperations.RowExtensionStop
import Reference.PulseGeneration.Flag
import Reference.Uniformity.Program

-- Row Encoding Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1 returns the inverse. Its adjoint is the forward
Fourier transform in Main.data. This change of direction reverses the
whole log including the last permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowEncoding
open QueryPhysical Model RecursionNodeTrans
open RowRecursionLedger (Encoder Fourier)
open RowRecursionChild (cap)
open RowHalvingScale (Trace)
open GateBounds (narrow load)
open RecursionNode (signCost signCost_nonneg)
variable {m d v : ℕ} {g G δ ε : ℝ} {lib : Library} {l p : List ℕ}

theorem root (hm : 2 ≤ m) (hv : 1 ≤ v)
    (enc : Encoder lib m m v (by omega) g δ l)
    (perm : V lib (cap m m v) m v hm G ε p) :
    Fourier lib m v (g+G) (δ+ε) (l++p.reverse).reverse := by sorry

theorem upgrade (h : Fourier lib m v g δ l) (hg : g ≤ G) (he : δ ≤ ε) :
    Fourier lib m v G ε l := by sorry

/-- The two directional statements and their ordinary/device costs
use the same work width, gate list and clean ancillary state. -/
theorem both (h : Fourier lib m v g δ l) :
    let T := narrow Main.data m v
    ∃ a : ℕ, ∃ c : Circuit (T.wires+a), ∃ k : ℕ, (k:ℝ) ≤ g ∧
      Billed (Extended lib) c k l ∧ Billed (Extended lib) (dagger c) k l.reverse ∧
      (∀ R, Priced lib R → c.length ≤ k+squares l*R ∧
        (dagger c).length ≤ k+squares l.reverse*R) ∧
      ∀ x y, T.valid x y → ‖x‖ = 1 →
        ‖run c (clean T.wires a x) - clean T.wires a y‖ ≤ δ ∧
        ‖run (dagger c) (clean T.wires a y) - clean T.wires a x‖ ≤ δ := by sorry

end FourierSchur.RowEncoding

/-! The order of tensor calls in Algorithm 5.1. A row site has a hole:
its second group of queries follows the supplied lower encoder. The
flattened site list counts exactly the same occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace FourierSchur.RowEncoding
open RecursionNode (Site convertPair sites program)
open Encoding (up)
open QueryPhysical (squares)
open RowHalvingScale (Bounded)

abbrev Ports := Site → List ℕ × List ℕ

def traffic (P : Ports) : Site → List ℕ
  | .small | .leaf _ _ => []
  | .perm r v inv =>
    let l := (P (.perm r v inv)).1
    if inv then l.reverse else l
  | .extend u s v => (P (.extend u s v)).1 ++ (P (.extend u s v)).2

def insert (p : List ℕ × List ℕ) (a : List ℕ) := p.1 ++ a ++ p.2

def flips (P : Ports) (s v : ℕ) := (convertPair s v).flatMap (traffic P)

def history (P : Ports) (L m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | d+1, s, v =>
    if s ≤ (L^5)^2 then []
    else
      let u := up s 2
      let p := s-u+2*up u (L^5)
      let w := min v (up (2*min m (s*v)) u)
      history P L m d (max u v) (min u v) ++ flips P u v ++
        insert (P (.extend u s v)) (history P L m d (max p w) (min p w) ++ flips P p w)

def inverseLog (P : Ports) (L m W : ℕ) :=
  if m ≤ (L^5)^4 then [] else
    history P L m (12*L) m W ++ (P (.perm m W true)).1.reverse

theorem reorder {a b c d : List ℕ} (ha : a.Perm b) (hc : c.Perm d)
    (p : List ℕ × List ℕ) :
    (a ++ insert p c).Perm (b ++ (p.1++p.2) ++ d) := by sorry

theorem account (P : Ports) (L m d s v : ℕ) :
    (history P L m d s v).Perm ((sites L m d s v).flatMap (traffic P)) := by sorry

theorem account_root (P : Ports) (L m W : ℕ) :
    (inverseLog P L m W).Perm ((program L m W).flatMap (traffic P)) := by sorry

theorem squares_eq (P : Ports) (L m W : ℕ) :
    squares (inverseLog P L m W) =
      ((program L m W).map (fun q => squares (traffic P q))).sum := by sorry

theorem costs (P : Ports) (L m W : ℕ) (S : Site → ℕ) (H : ℝ)
    (hs : ∀ q ∈ program L m W, Bounded (S q) H (traffic P q)) :
    Bounded (((program L m W).map S).sum) H (inverseLog P L m W) := by sorry

end FourierSchur.RowEncoding

end
end

-- Row Encoding Compile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The lower encoder is inside the extension. The cut strips are
decoded by the billed narrow Fourier transform, before that encoder.
Only the normalized comparison vector requires a promise, since the
suffix is an isometry on the whole register. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical RowRecursionLedger
open RowRecursionPrice (Input rows width Change tolerance linearCost dimensions boundary delta)
open RecursionNodeRows (localCost charge)

def around (L M u s w : ℕ) (T : Change → List ℕ) (lF : List ℕ) : List ℕ × List ℕ :=
  let v := width M u w
  let d := 2*delta L u
  (T ⟨M,u,w,false⟩ ++ (T ⟨M,d,v,true⟩).reverse ++ (triple lF).reverse,
   T ⟨M,rows L u s,v,false⟩ ++ (T ⟨M,s,w,true⟩).reverse)

theorem plug (L M u s w : ℕ) (T : Change → List ℕ) (lE lF : List ℕ) :
    insert (around L M u s w T lF) lE = fullScript L M u s w T lE lF := by sorry

theorem node {A B C : ℝ} {c : ℕ} (t : RowExtension.Both A B C c)
    {lib : Library} {L m M u s w : ℕ} {U E g δ η : ℝ} {G : Change → ℝ}
    {T : Change → List ℕ} {lU lE lF : List ℕ} (hm : M = min m (s*w)) (hi : Input L M u s w)
    (hb : ((s*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hl : 7 ≤ (L:ℝ))
    (hL : 840+5*B+(A+1) ≤ (L:ℝ)) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (top : ∀ hx : 1 ≤ u, Encoder lib m u w hx U δ lU)
    (gates : BilledSupply lib L M u s w G (tolerance A L) T)
    (next : ∀ hp : 1 ≤ rows L u s, Encoder lib m (rows L u s) (width M u w) hp E η lE)
    (hf : Fourier lib (boundary L M u w) w g (tolerance A L/80) lF) :
    ∀ hs : 1 ≤ s, Encoder lib m s w hs
      (U + localCost L M u s w G g C c + E) (δ + Real.exp (-A*L) + η)
      (lU ++ insert (around L M u s w T lF) lE) := by sorry

end FourierSchur.RowEncoding

/-! Assemble the actual rooted circuit, with closed leaves, each row
child inserted inside its parent, and the last permutation reversed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical RowRecursionLedger
open RecursionNode (Site convertPair sites program signCost signCost_nonneg)
open RowRecursionPrice (rows width)
open RowRecursionChild (cap)
variable {L m W d s v a : ℕ} {g : Site → ℝ} {δ : ℝ} {lib : Library} {P : Ports}

def Job (lib : Library) (P : Ports) (L m W : ℕ) (δ : ℝ) : Site → ℝ → Prop
  | .small, b => Fourier lib m W b δ []
  | .leaf s v, b => ∀ hs : 1 ≤ s, Encoder lib m s v hs b δ []
  | .perm r v inv, b =>
    ∃ hr : 2 ≤ r, ∃ c : ℝ, V lib (cap m r v) r v hr c δ (P (.perm r v inv)).1 ∧
      c + (if inv then signCost (cap m r v) else 0) ≤ b
  | .extend u s v, b =>
    let M := cap m s v
    ∀ {U E x y : ℝ} {lU lE : List ℕ}, 0 ≤ x → 0 ≤ y →
    (∀ hu : 1 ≤ u, Encoder lib m u v hu U x lU) →
    (∀ hp : 1 ≤ rows L u s, Encoder lib m (rows L u s) (width M u v) hp E y lE) →
    ∀ hs : 1 ≤ s, Encoder lib m s v hs (U+b+E) (x+δ+y) (lU ++ insert (P (.extend u s v)) lE)

theorem orient {B E : ℝ} {l : List ℕ} (hs : 1 ≤ s)
    (enc : Encoder lib m (max s v) (min s v) (by omega) B E l)
    (h : ∀ q ∈ convertPair s v, Job lib P L m W δ q (g q)) :
    Encoder lib m s v hs (B + ((convertPair s v).map g).sum)
      (E + (convertPair s v).length*δ) (l ++ flips P s v) := by sorry

theorem encode (hl : 2 ≤ L) (hd : 0 ≤ δ) (plan : Encoding.Plan (L^5) m W d s v a)
    (h : ∀ q ∈ sites L m d s v, Job lib P L m W δ q (g q)) :
    ∀ hs : 1 ≤ s, Encoder lib m s v hs ((sites L m d s v).map g).sum
      ((sites L m d s v).length*δ) (history P L m d s v) := by sorry

theorem execute (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hd : 0 ≤ δ) (h : ∀ q ∈ program L m W, Job lib P L m W δ q (g q)) :
    Fourier lib m W ((program L m W).map g).sum
      ((program L m W).length*δ) (inverseLog P L m W).reverse := by sorry

end FourierSchur.RowEncoding

/-! Resource constants are fixed across all sites. The two terminal
branches have no tensor calls. All other branches keep the history of
the supplied compiled changes and their billed Fourier children. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical RowRecursionLedger
open RecursionNode (Site Prices program schedule uniform_small uniform_terminal)
open RowRecursionPrice (tolerance boundary Change)
open RecursionNodeRows (localCost)

def physical (lib : Library) (P : Ports) (L m W : ℕ) (A : ℝ) (k : Prices) : Site → ℝ → Prop
  | .small, g => m*(20*(L:ℝ))^k.smallPower ≤ g
  | .leaf s v, g => k.leaf * (min m (s*v) : ℕ) * (L:ℝ)^k.leafPower ≤ g
  | .extend u s v, g =>
    let M := min m (s*v)
    ∃ (G : Change → ℝ) (f : ℝ) (T : Change → List ℕ) (l : List ℕ),
      BilledSupply lib L M u s v G (tolerance A L) T ∧
      Fourier lib (boundary L M u v) v f (tolerance A L / 80) l ∧
      P (.extend u s v) = around L M u s v T l ∧
      localCost L M u s v G f k.row k.rowPower ≤ g
  | .perm r v inv, g => Job lib P L m W (Real.exp (-A*L)) (.perm r v inv) g

theorem realize_uniform : ∃ k : Prices, ∀ A : ℝ, 1 ≤ A →
    ∀ {lib : Library} {P : Ports} {L m W : ℕ}, 100 ≤ L → 855+(A+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ q ∈ program L m W, ∀ g, physical lib P L m W A k q g →
      Job lib P L m W (Real.exp (-A*L)) q g := by sorry

end FourierSchur.RowEncoding

end
end
end
end

-- Row Encoding Driver
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary Turing machine for the chronological control flow.
The extra all-zero cut tag starts the split. A real positive cut
launches the first half of the extension and the matching true marker
executes its tail, after the lower child. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowEncoding.Driver
open RecursionNode RecursionNodePrint A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)
open Polynomial (X eval_add eval_mul eval_X eval_one eval_ofNat eval_pow)
variable {L m W d s v a : ℕ}

def beginSplit (s v : ℕ) := done (.extend 0 s v)
def resume (u s v : ℕ) : Mark := (.extend u s v,true)

def frame (u s v p w : ℕ) :=
  [beginSplit s v] ++ fork u s v p w ++ [resume u s v]

def step (L m : ℕ) (r : Mark) : List Mark :=
  if r.2 then
    if (fields r.1).1 = 1 then
      let x := (fields r.1).2.1
      let y := (fields r.1).2.2.1
      if x ≤ (L^5)^2 then [done (.leaf x y)]
      else
        let u := Encoding.up x 2
        let p := x-u+2*Encoding.up u (L^5)
        let w := min y (Encoding.up (2*min m (x*y)) u)
        frame u x y p w
    else [r]
  else [r]

def trace (L m : ℕ) : ℕ → ℕ → ℕ → List Mark
  | 0, _, _ => []
  | d+1, s, v =>
    if s ≤ (L^5)^2 then [done (.leaf s v)]
    else
      let u := Encoding.up s 2
      let p := s-u+2*Encoding.up u (L^5)
      let w := min v (Encoding.up (2*min m (s*v)) u)
      [beginSplit s v] ++ (trace L m d (max u v) (min u v) ++ pair u v ++ [done (.extend u s v)] ++
        (trace L m d (max p w) (min p w) ++ pair p w)) ++ [resume u s v]

def stream (L m W : ℕ) :=
  if usable L m W then
    if m ≤ (L^5)^4 then [done .small]
    else trace L m (12*L) m W ++ [done (.perm m W true)]
  else []

theorem stable (L m k : ℕ) (q : Site) :
    sweep (step L m) k [done q] = [done q] := by sorry

theorem fixed (L m k u s v : ℕ) :
    sweep (step L m) k [resume u s v] = [resume u s v] := by sorry

theorem signs (L m k s v : ℕ) :
    sweep (step L m) k (pair s v) = pair s v := by sorry

theorem walk (pl : Encoding.Plan (L^5) m W d s v a) :
    sweep (step L m) d [pending s v] = trace L m d s v ∧
    ∀ k ≤ d, mass (sweep (step L m) k [pending s v]) ≤ (sites L m d s v).length * (3*slot m) := by sorry

theorem frame_fast {α : Type} [Data α] {u s v p w : α → ℕ}
    (hu : Fast u) (hs : Fast s) (hv : Fast v) (hp : Fast p) (hw : Fast w) :
    Fast (fun x => Rows.mk (frame (u x) (s x) (v x) (p x) (w x))) := by sorry

theorem step_fast {α : Type} [Data α] {L m : α → ℕ}
    (hL : Fast L) (hm : Fast m) {r : α → Mark} (hr : Fast r) :
    Fast (fun a => Rows.mk (step (L a) (m a) (r a))) := by sorry

theorem root_trace (L m W : ℕ) :
    sweep (step L m) (12*L) (seed L m W) = stream L m W ∧
    ∀ j ≤ 12*L, mass (sweep (step L m) j (seed L m W)) ≤ factor L * m * (3*slot m) := by sorry

theorem machine :
    Fast (fun x : Header => Rows.mk (stream x.1.val x.2.1.val x.2.2.val)) := by sorry

theorem stream_fast {α : Type} [Data α] {L m W : α → ℕ}
    (hl : Small L) (hm : Small m) (hw : Small W) :
    Fast (fun a => Rows.mk (stream (L a) (m a) (W a))) := by sorry

end FourierSchur.RowEncoding.Driver

/-! Read the two phases of every extension at their execution points.
A physical history is recovered from a chronological binary stream
without post-sorting the calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.RowEncoding.Driver
open RecursionNode RecursionNodePrint A2TM EffectiveLibraryBits TMList
open RowHalvingPrint (Token)
open SmallUniform (nplus nprod npow)
variable {L m W d s v a : ℕ}

def readMark (P : Ports) : Mark → List ℕ
  | (.extend u s v,b) =>
    if u = 0 then [] else if b then (P (.extend u s v)).2 else (P (.extend u s v)).1
  | (q,_) => traffic P q

theorem pair_read (P : Ports) (s v : ℕ) :
    (pair s v).flatMap (readMark P) = flips P s v := by sorry

theorem in_order (P : Ports) (pl : Encoding.Plan (L^5) m W d s v a) :
    (trace L m d s v).flatMap (readMark P) = history P L m d s v := by sorry

theorem root_read (P : Ports) (hu : usable L m W) :
    (stream L m W).flatMap (readMark P) = inverseLog P L m W := by sorry

def direction (b : Bool) (xs : List Mark) := if b then xs.reverse else xs
def chunk (P : Ports) (b : Bool) (z : Mark) :=
  if b then (readMark P z).reverse else readMark P z

theorem reversed_read (P : Ports) (xs : List Mark) :
    xs.reverse.flatMap (chunk P true) = (xs.flatMap (readMark P)).reverse := by sorry

abbrev Item := Mark × Rows Token

def keys (L m A : ℕ) (b : Bool) : Site → List Token
  | .extend u s v =>
    if u = 0 then [] else
    let M := min m (s*v)
    let z := RowRecursionPrice.width M u v
    let hdr := fun r w inv => RowHalvingPrint.rowToken L u s v (M,r,w,inv)
    if b then [hdr (RowRecursionPrice.rows L u s) z false,hdr s v true]
    else [hdr u v false,hdr (2*RowRecursionPrice.delta L u) z true]
  | q => tickets L m (A+4) q

theorem both_halves (L m A u s v : ℕ) (hu : 0 < u) :
    keys L m A false (.extend u s v) ++ keys L m A true (.extend u s v) =
      tickets L m (A+4) (.extend u s v) := by sorry

theorem keys_fast {α : Type} [Data α] {L m A : α → ℕ} {q : α → Site} {b : α → Bool}
    (hl : Small L) (hm : Fast m) (ha : Small A) (hb : Fast b) (hq : Fast q) :
    Fast (fun i => Rows.mk (keys (L i) (m i) (A i) (b i) (q i))) := by sorry

def item (L m A : ℕ) (z : Mark) : Item := (z,⟨keys L m A z.2 z.1⟩)
def codebook (L m W A : ℕ) (b : Bool) :=
  (direction b (stream L m W)).map (item L m A)

theorem two_ways (P : Ports) (hu : usable L m W) (A : ℕ) (b : Bool) :
    (codebook L m W A b).flatMap (fun x => chunk P b x.1) =
      if b then (inverseLog P L m W).reverse else inverseLog P L m W := by sorry

theorem codebook_fast {α : Type} [Data α] {L m W A : α → ℕ} {b : α → Bool}
    (hl : Small L) (hm : Small m) (hw : Small W) (ha : Small A) (hb : Fast b) :
    Fast (fun i => Rows.mk (codebook (L i) (m i) (W i) (A i) (b i))) := by sorry

end FourierSchur.RowEncoding.Driver

end
end
end

-- Row Encoding Recursive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Put each occurrence in the exact cells of the schedule. A device
transcript is indexed by the request before any direction reversal. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical Tableaux
open RecursionNode (Site program Rates Prices requestList capacities fourierChildren
  fourier_contraction schedule bill timed row batch threshold_le perm_mem row_fourier_mem)
open RowRecursionChild (cap)
open RowHalvingScale (Call rect Bounded Shift tolerance)
open RowRecursionPrice (boundary)
open RowRecursionLedger (Fourier BilledSupply)
open RowHalvingPrint (explicitJ)
open InteractionLayerPrice (peak)
open RowHalvingPaid (time Compiled fullbook)
variable {L m W A P n v : ℕ} {lib : Library}

def loops (L m A : ℕ) : Site → ℕ
  | .perm r v _ => explicitJ L (cap m r v) r A
  | _ => 0

def promote (W : ℕ) (F : ℕ → ℕ → List ℕ) (z : ℕ) := F z (min W z)

def ports (L m W A : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) : Ports
  | .small | .leaf _ _ => ([],[])
  | .extend u s v =>
    let M := cap m s v
    around L M u s v (fun a => T (row L u s v a)) (promote W F (boundary L M u v))
  | .perm r v _ =>
    let M := cap m r v
    let J := explicitJ L M r A
    (fullbook L M r v J T (promote W F (rect L M r v)) (promote W F (boundary L M r v)),[])

def fee (L m P A : ℕ) (k : Rates) (b : Site → ℕ) (F : ℕ → ℕ → ℝ) (W : ℕ) (q : Site) :=
  bill L m W A k (loops L m A q) (b q) (fun _ => (q.cap m*P:ℕ)) F q

def Have (lib : Library) (L m A P : ℕ) (T : Call → List ℕ) (q : Site) : Prop :=
  ∀ a ∈ batch L m (loops L m A q) q,
    Bounded (q.cap m*P) (peak (q.cap m) a.D P) (T a) ∧
    ∀ h : 1 ≤ a.change.alphabet, Shift lib a.change.cap a.change.alphabet a.change.limit h
      (time a) (q.cap m*P:ℕ) (tolerance A L) (T a)

/-- The very same wiring can instead be audited by integer TM address.
Address magnitudes are unrelated to tensor dimensions. Keep them out of
the ordinary gate budget. -/
def Access (lib : Library) (L m A P : ℕ) (T : Call → List ℕ) (q : Site) : Prop :=
  ∀ a ∈ batch L m (loops L m A q) q,
    ∀ h : 1 ≤ a.change.alphabet, Shift lib a.change.cap a.change.alphabet a.change.limit h
      (time a) (q.cap m*P:ℕ) (tolerance A L) (T a)

theorem finite_bound (xs : List Call) (T : Call → List ℕ) :
    ∃ U H : ℕ, ∀ a ∈ xs, Bounded U H (T a) := by sorry

theorem bigger {g δ : ℝ} {l : List ℕ}
    (h : Fourier lib n (min W n) g δ l) : Fourier lib n W g δ l := by sorry

theorem request (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    {g : ℕ → ℕ → ℝ} {δ : ℝ} {F : ℕ → ℕ → List ℕ}
    (h : ∀ i ∈ fourierChildren L m W, Fourier lib i.1 i.2 (g i.1 i.2) δ (F i.1 i.2)) :
    ∀ i ∈ requestList L m W, Fourier lib i.1 i.2 (g i.1 (min W i.1)) δ (promote W F i.1) := by sorry

theorem site (stop : Bool) (p : Prices) :
    ∃ k : Rates, k.node = p ∧
    ∀ {lib : Library} {L m W A : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) →
    855+((A:ℝ)+1) ≤ (L:ℝ) →
    ∀ q ∈ program L m W, ∃ b : ℕ, timed L m A (loops L m A q) b q ∧
    ∀ {P : ℕ} {T : Call → List ℕ} {F : ℕ → ℕ → List ℕ} {g : ℕ → ℕ → ℝ},
    Access lib L m A P T q →
    (∀ i ∈ fourierChildren L m W, Fourier lib i.1 i.2 (g i.1 i.2) (tolerance A L / 80) (F i.1 i.2)) →
    physical (raise stop lib) (ports L m W A T F) L m W A p q
      (bill L m W A k (loops L m A q) b (fun _ => (q.cap m*P:ℕ)) g q) := by sorry

end FourierSchur.RowEncoding

/-! A single instance of Algorithm 5.1, with the exact schedule in both
directions. Timings are fixed before supplying subcircuits. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical
open RecursionNode (Site Rates program schedule fourierChildren valid_children timed error_sum)
open RowHalvingScale (Call tolerance)
open RowRecursionLedger (Fourier)
open RecursionNodePrint (tickets tickets_eq)
open RowHalvingPrint (decode)
variable {L m W A P n v : ℕ} {lib : Library}

def whole (L m W P A : ℕ) (k : Rates) (b : Site → ℕ) (g : ℕ → ℕ → ℝ) :=
  ((program L m W).map (fee L m P (A+4) k b g W)).sum

def forward (L m W A : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) :=
  (inverseLog (ports L m W (A+4) T F) L m W).reverse

def Schedule (L m W A : ℕ) (b : Site → ℕ) :=
  ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (loops L m (A+4) q) (b q) q

theorem align {b : Site → ℕ} (ht : Schedule L m W A b)
    (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    ∀ q ∈ program L m W, (tickets L m (A+4) q).map decode =
      RecursionNode.batch L m (loops L m (A+4) q) q := by sorry

theorem stable_log (p : Ports) {d s v a : ℕ} (h : Encoding.Plan (L^5) m W d s v a)
    (extra : ℕ) :
    history p L m (d+extra) s v = history p L m d s v := by sorry

theorem exact_depth (p : Ports) (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hbig : (L^5)^4 < m) (extra : ℕ) :
    program L m W = RecursionNode.sites L m (12*L+extra) m W ++ [.perm m W true] ∧
    inverseLog p L m W = history p L m (12*L+extra) m W ++ (p (.perm m W true)).1.reverse := by sorry

theorem recorded (stop : Bool) :
    ∃ k : Rates, ∀ {lib : Library} {L m W A : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) →
    855+((A:ℝ)+4+1) ≤ (L:ℝ) →
    ∃ b : Site → ℕ, Schedule L m W A b ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ {P : ℕ} {T : Call → List ℕ} {F : ℕ → ℕ → List ℕ} {g : ℕ → ℕ → ℝ},
    (∀ q ∈ program L m W, Access lib L m (A+4) P T q) →
    (∀ i ∈ fourierChildren L m W, Fourier lib i.1 i.2 (g i.1 i.2)
      (tolerance ((A:ℝ)+4) L / 80) (F i.1 i.2)) →
    Fourier (raise stop lib) m W (whole L m W P A k b g)
      (Real.exp (-(A:ℝ)*L)) (forward L m W A T F) := by sorry

theorem recursive_circuit (stop : Bool) :
    ∃ k : Rates, ∀ {lib : Library} {L m W A : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) →
    855+((A:ℝ)+4+1) ≤ (L:ℝ) →
    ∃ b : Site → ℕ, Schedule L m W A b ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ {P : ℕ} {T : Call → List ℕ} {F : ℕ → ℕ → List ℕ} {g : ℕ → ℕ → ℝ},
    (∀ q ∈ program L m W, Have lib L m (A+4) P T q) →
    (∀ i ∈ fourierChildren L m W, Fourier lib i.1 i.2 (g i.1 i.2)
      (tolerance ((A:ℝ)+4) L / 80) (F i.1 i.2)) →
    Fourier (raise stop lib) m W (whole L m W P A k b g)
      (Real.exp (-(A:ℝ)*L)) (forward L m W A T F) := by sorry

end FourierSchur.RowEncoding

/-! Exact prices on the nested transcript. The lower child occurs at
the live insertion point and every repeated ticket contributes once. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical Model
open RecursionNode (Site program fourierChildren capacities requestList batch Weighted schedule)
open RowHalvingScale (Call)
open RowRecursionLedger (Fourier triple)
open RowRecursionChild (cap)
open RowHalvingPrint (explicitJ)
variable {L m W A : ℕ} {T : Call → List ℕ} {F : ℕ → ℕ → List ℕ}

theorem site_sum {q : Site} (hL : 4 ≤ L) (hq : q.Valid L m W)
    (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (A : ℕ) (f : ℕ → ℝ) :
    ((traffic (ports L m W A T F) q).map f).sum =
      (((batch L m (loops L m A q) q).flatMap T).map f).sum +
      ((q.requests L m).map (fun x => ((promote W F x.1).map f).sum)).sum := by sorry

theorem grouped (xs : List Site) (hL : 4 ≤ L) (h : ∀ q ∈ xs, q.Valid L m W)
    (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (A : ℕ) (f : ℕ → ℝ) :
    (((xs.flatMap (traffic (ports L m W A T F))).map f).sum) =
      (((xs.flatMap (fun q => batch L m (loops L m A q) q)).flatMap T).map f).sum +
      ((xs.flatMap (Site.requests L m)).map (fun x => ((promote W F x.1).map f).sum)).sum := by sorry

def tape (L m W A : ℕ) :=
  (program L m W).flatMap (fun q => batch L m (loops L m (A+4) q) q)

theorem total_sum (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (A : ℕ) (f : ℕ → ℝ) :
    ((forward L m W A T F).map f).sum =
      (((tape L m W A).flatMap T).map f).sum +
      ((fourierChildren L m W).map (fun i => ((F i.1 i.2).map f).sum)).sum := by sorry

theorem weighted {lib : Library} {g δ : ℝ} {f : ℕ → ℝ} (hf : Weighted lib f)
    (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : Fourier lib m W g δ (forward L m W A T F)) :
    (GateBounds.narrow Main.data m W).both
      (g + (((tape L m W A).flatMap T).map f).sum +
        ((fourierChildren L m W).map (fun i => ((F i.1 i.2).map f).sum)).sum) δ := by sorry

end FourierSchur.RowEncoding

/-! Bound all ordinary gates, including the actual basis-call overhead.
The ticket device weights are charged independently in the transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RowEncoding
open RecursionNode (Site Rates rawPrice treeRate treeRate_nonneg bill_sum_le program
  basisInvoice schedule ordinary_sum batch_size batch batch_valid controlled_mass
  load sum_basis_le sum_batch_le fourierChildren raw_nonneg)
open RowHalvingScale (Call)
variable {L m W A P c : ℕ} {b : Site → ℕ} {k : Rates}

theorem child_total (xs : List (ℕ × ℕ)) (R : ℝ) :
    (xs.map (fun i => 2*R*(i.1:ℝ))).sum = 2*R*((xs.map Prod.fst).sum:ℝ) := by sorry

theorem whole_rate (hl : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (hr : rawPrice L ((A:ℝ)+4) k ≤ (L:ℝ)^c) (ht : Schedule L m W A b) (P : ℕ) :
    let R := treeRate L c P
    whole L m W P A k b (fun n _ => 2*R*n) ≤ 2*R*m := by sorry

end FourierSchur.RowEncoding

end
end
end
end
end
