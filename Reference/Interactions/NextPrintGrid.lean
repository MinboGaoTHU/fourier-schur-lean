import Reference.AlphabetCircuits.GridRequestTM
import Reference.Gaussian.StatePreparation
import Reference.Recursion.RecursionNodeBatch
import Reference.Interactions.LedgerChosen
import Reference.Gaussian.Sign
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.SchurTransform.RefinementCircuit
import Reference.Interactions.PriceChecked
import Reference.RowOperations.RowRecursionPathRead
import Reference.Interactions.SharedLayers
import Reference.Interactions.LedgerNarrow

-- Interaction Layer Next Print Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The contiguous physical schedule for a fixed alphabet. Each
capacity occupies 4 M G wires, and each occurrence uses K G of them.
The address decoder clamps indices outside the schedule. The last wire
supplies two cancelling gates per printed row, including when the
installed gate list itself happens to be empty. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)

def tick (w : ℕ) : Circuit (w+1) :=
  [bitNot (Fin.last w)] ++ dagger [bitNot (Fin.last w)]

theorem tick_length (w : ℕ) : (tick w).length = 2 := by sorry

theorem tick_run (w : ℕ) (x : Space (w+1)) : run (tick w) x = x := by sorry

theorem tick_uniform {w : ℕ → ℕ} (hw : Fast w) :
    Uniform parameters (fun q => w q+1) (fun q => tick (w q)) := by sorry

def gridWidth (B M G : ℕ) := B + bandCount M * (4*M*G)
def gridCopies (M i : ℕ) := 4*M / bandK M i
def gridStart (B M G i : ℕ) := B + min i (Nat.clog 2 M) * (4*M*G)
def gridAddr (B M G i r : ℕ) :=
  gridStart B M G i + min r (gridCopies M i - 1) * (bandK M i * G)

theorem gridCopies_pos {M : ℕ} (h : 0 < M) (i : ℕ) : 0 < gridCopies M i := by sorry

theorem grid_segment (M i r : ℕ) :
    (min r (gridCopies M i - 1)+1)*bandK M i ≤ 4*M := by sorry

theorem grid_band_end (B M G i r : ℕ) :
    gridAddr B M G i r + bandK M i*G ≤ gridStart B M G i + 4*M*G := by sorry

theorem grid_fits (B M G i r : ℕ) :
    gridAddr B M G i r + bandK M i*G ≤ gridWidth B M G + 1 := by sorry

theorem gridAddr_eq (B M G : ℕ) {i r : ℕ} (hi : i < bandCount M) (hr : r < gridCopies M i) :
    gridAddr B M G i r = B + i*(4*M*G) + r*(bandK M i*G) := by sorry

def gridSlot (V : ℕ → Σ n, Circuit n) (N D B M G j i r : ℕ) : Circuit (gridWidth B M G+1) :=
  block (gridAddr B M G i r) (grid_fits B M G i r) (station V N D G (bandK M i) j) ++
    tick (gridWidth B M G)

def gridBand (V : ℕ → Σ n, Circuit n) (N D B M G j i : ℕ) : Circuit (gridWidth B M G+1) :=
  (List.range (gridCopies M i)).flatMap (gridSlot V N D B M G j i) ++ tick (gridWidth B M G)

def grid (V : ℕ → Σ n, Circuit n) (N D B M G j : ℕ) : Circuit (gridWidth B M G+1) :=
  (List.range (bandCount M)).flatMap (gridBand V N D B M G j)

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Dock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The address printer for the very same gate list as Slot.single.
Only the active addresses are evaluated. Wires outside the logical
payload are mapped to the common trailing scratch interval. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)
open Control
open TMPlaceCore (fast_unsigned)
namespace Slot

def accepts (b A m : ℕ) := !decide (m < b) && !decide (A < m-b)
def envelope (n b A m : ℕ) := if accepts b A m then n+(m-b) else 0
def idleWidth (t b A m : ℕ) := if accepts b A m then t else 0
def activeAt (n b : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i < b then f i else n+(i-b)

theorem accepts_iff (b A m : ℕ) : accepts b A m = true ↔ b ≤ m ∧ m-b ≤ A := by sorry

theorem envelope_le (n b A m : ℕ) : envelope n b A m ≤ n+A := by sorry

theorem activeAt_correct {n b t : ℕ} (e : Layout n b t) (A : ℕ)
    (v : Σ m, Circuit m) (f : ℕ → ℕ)
    (he : ∀ i : Fin b, (e (.inl i)).val = f i.val) (h : envelope n b A v.1 ≤ n+A) :
    ∃ E : Layout (envelope n b A v.1) (keepSlot (accepts b A v.1) v).1 (idleWidth t b A v.1),
      (∀ i, (E (.inl i)).val = activeAt n b f i.val) ∧
      SmallUniform.widen h
        (place E (keepSlot (accepts b A v.1) v).2) = single e A v := by sorry

section
variable {n b t A m p K j N D : ℕ → ℕ} {V : ℕ → Σ t, Circuit t}
variable {F : ℕ → ℕ → ℕ}

theorem accepts_fast (hb : Fast b) (ha : Fast A) (hm : Fast m) :
    Fast (fun q => accepts (b q) (A q) (m q)) := by sorry

theorem envelope_fast (hn : Fast n) (hb : Fast b) (ha : Fast A) (hm : Fast m) :
    Fast (fun q => envelope (n q) (b q) (A q) (m q)) := by sorry

theorem activeAt_fast (hn : Fast n) (hb : Fast b)
    (hf : Fast (fun q : ℕ × ℕ => F q.1 q.2)) :
    Fast (fun q : ℕ × ℕ => activeAt (n q.1) (b q.1) (F q.1) q.2) := by sorry

theorem single_uniform (hv : Printed V) (hn : Fast n) (hb : Fast b) (ha : Fast A)
    (e : ∀ q, Layout (n q) (b q) (t q))
    (hf : Fast (fun q : ℕ × ℕ => F q.1 q.2))
    (he : ∀ q (i : Fin (b q)), (e q (.inl i)).val = F q i.val) :
    Uniform parameters (fun q => n q+A q) (fun q => single (e q) (A q) (V q)) := by sorry

theorem width_fast {α : Type} [Data α] {p K j : α → ℕ} (hp : Fast p) (hk : Fast K) (hj : Fast j) :
    Fast (fun q => width (p q) (K q) (j q)) := by sorry

theorem Job.code_uniform (hv : Printed V) (hN : Fast N) (hD : Fast D) (hn : Fast n)
    (hp : Fast p) (ha : Fast A)
    (u : ∀ q, Job (n q) (p q)) (hk : Fast (fun q => (u q).K)) (hj : Fast (fun q => (u q).j))
    (hf : Fast (fun q : ℕ × ℕ => F q.1 q.2))
    (he : ∀ q i, ((u q).e (.inl i)).val = F q i.val) :
    Uniform parameters (fun q => n q+A q) (fun q => Job.code V (N q) (D q) (A q) (u q)) := by sorry

end
end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The gate stream records each occurrence separately, including
empty calls. The two gates on the first wire cancel on every input. -/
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
variable {n p A : ℕ}

def stamp {s : ℕ} (h : 0 < s) : Circuit s :=
  [bitNot ⟨0,h⟩] ++ dagger [bitNot ⟨0,h⟩]

theorem stamp_run {s : ℕ} (h : 0 < s) (x : Space s) : run (stamp h) x = x := by sorry

theorem stamp_length {s : ℕ} (h : 0 < s) : (stamp h).length = 2 := by sorry

theorem stamp_uniform {s : ℕ → ℕ} (hs : Fast s) (h : ∀ q, 0 < s q) :
    Uniform parameters s (fun q => stamp (h q)) := by sorry

def paddedProgram (V : ℕ → Σ n, Circuit n) (N D A : ℕ) (h : 0 < n+A)
    (l : List (Job n p)) : Circuit (n+A) :=
  l.flatMap (fun u => Job.code V N D A u ++ stamp h)

theorem paddedProgram_run (V : ℕ → Σ n, Circuit n) (N D A : ℕ) (h : 0 < n+A)
    (l : List (Job n p)) (x : Space (n+A)) :
    run (paddedProgram V N D A h l) x = run (program V N D A l) x := by sorry

theorem paddedProgram_length (V : ℕ → Σ n, Circuit n) (N D A : ℕ) (h : 0 < n+A)
    (l : List (Job n p)) :
    (paddedProgram V N D A h l).length = (program V N D A l).length + 2*l.length := by sorry

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The *same* installed slot acts on both sides of arbitrary entangled inputs.
    Rounding is charged once for each call. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

variable {A M d : ℕ} {v : Σ n, Circuit n} {X : Type}

theorem digital_error (h : Slot v lib p K j D G δ) (hw : width p K j ≤ v.1)
    (x : Sections p K j) (hx : Supported D x) :
    ‖run v.2 (ReachPad hw (state₀ x)) - ReachPad hw (state₀ (pulse D digital x))‖ ≤
      δ * ‖state₀ x‖ ∧
    ‖run (dagger v.2) (ReachPad hw (state₀ (pulse D digital x))) - ReachPad hw (state₀ x)‖ ≤
      δ * ‖state₀ (pulse D digital x)‖ := by sorry

theorem real_error (h : Slot v lib p K j D G δ) (hw : width p K j ≤ v.1)
    (hD : 0 < D) {x y : Space (wiresCount p K j)} (hs : idealStep p K j D x y) :
    ‖run v.2 (ReachPad hw (roll (order p K j) x)) - ReachPad hw (roll (order p K j) y)‖ ≤
      (δ + roundoff p K j D) * ‖roll (order p K j) x‖ := by sorry

theorem reverse_error (c : Circuit n) (x y : Space n) :
    ‖run (dagger c) y - x‖ = ‖run c x - y‖ := by sorry

theorem real_inverse (h : Slot v lib p K j D G δ) (hw : width p K j ≤ v.1)
    (hD : 0 < D) {x y : Space (wiresCount p K j)} (hs : idealStep p K j D x y) :
    ‖run (dagger v.2) (ReachPad hw (roll (order p K j) y)) - ReachPad hw (roll (order p K j) x)‖ ≤
      (δ + roundoff p K j D) * ‖roll (order p K j) y‖ := by sorry

def Job.acts (u : Job n p) (D : ℕ) (x y : X → Space n) : Prop :=
  ∀ i z, idealStep p u.K u.j D
    (split (view u.e (order p u.K u.j)) (x i) z)
    (split (view u.e (order p u.K u.j)) (y i) z)

theorem Job.step {u : Job n p} {x y : X → Space n} (h : u.acts D x y) :
    Step p u.K u.j D x y := by sorry

theorem step_iff {x y : X → Space n} :
    Step p K j D x y ↔ ∃ u : Job n p, u.tag = (K,j) ∧ u.acts D x y := by sorry

theorem Job.error {u : Job n p} {x y : X → Space n} (hu : u.acts D x y)
    (h : Slot v lib p u.K u.j D G δ) (hA : M*G ≤ A)
    (hk : u.K ≤ M) (hj : u.j ≤ d) (hδ : 0 ≤ δ) (hD : 0 < D) (i : X) :
    ‖run (single u.e A v) (clean n A (x i)) - clean n A (y i)‖ ≤
      (δ + roundoff p M d D) * ‖x i‖ := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physically consecutive block for every table entry. Only the sum
    of the widths of preceding entries is needed to print its addresses. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open GridFlagAux (turn pack_turn)
abbrev Item := InteractionLayerRoute.Slot
variable {l : List Item} {g : Item}

def span (p n : ℕ) : List Item → ℕ
  | [] => n
  | g::l => width p g.K g.j + span p n l

theorem span_sum (p n : ℕ) (l : List Item) :
    span p n l = (l.map (fun g => width p g.K g.j)).sum + n := by sorry

theorem span_append (p n : ℕ) (l r : List Item) :
    span p n (l++r) = span p 0 l + span p n r := by sorry

abbrev Payload (p : ℕ) := ∀ g : Item, Bits (width p g.K g.j)

def rows₀ (p : ℕ) (u : Payload p) (z : Bits n) : (l : List Item) → Bits (span p n l)
  | [] => z
  | g::l => pack (flat (width p g.K g.j) (span p n l)) (rows₀ p u z l) (u g)

theorem rows₀_eq {u v : Payload p} (z : Bits n) (he : ∀ g ∈ l, u g = v g) :
    rows₀ p u z l = rows₀ p v z l := by sorry

theorem lens₀ (p n : ℕ) (hd : l.Nodup) (hg : g ∈ l) :
    ∃ a, ∃ e : Layout (span p n l) (width p g.K g.j) a,
      (∀ i, (e (.inl i)).val = span p 0 (l.takeWhile (· != g)) + i.val) ∧
      ∃ rest : Payload p → Bits n → Bits a,
        (∀ u z, rows₀ p u z l = pack e (rest u z) (u g)) ∧
        (∀ u v z, (∀ h ∈ l, h ≠ g → u h = v h) → rest u z = rest v z) := by sorry

def entry (p n : ℕ) (hd : l.Nodup) (g : {g // g ∈ l}) : Job (span p n l) p :=
  ⟨g.val.K,g.val.j,(lens₀ p n hd g.property).choose,
    (lens₀ p n hd g.property).choose_spec.choose⟩

theorem entry_active (p n : ℕ) (hd : l.Nodup) (g : {g // g ∈ l})
    (i : Fin (width p g.val.K g.val.j)) :
    ((entry p n hd g).e (.inl i)).val = span p 0 (l.takeWhile (· != g.val)) + i.val := by sorry

theorem entry_rest (p n : ℕ) (hd : l.Nodup) (g : {g // g ∈ l}) :
    ∃ rest : Payload p → Bits n → Bits (entry p n hd g).t,
      (∀ u z, rows₀ p u z l = pack (entry p n hd g).e (rest u z) (u g.val)) ∧
      (∀ u v z, (∀ h ∈ l, h ≠ g.val → u h = v h) → rest u z = rest v z) := by sorry

def tableJobs (p n : ℕ) (hd : l.Nodup) := l.attach.map (entry p n hd)

theorem tableJobs_tag (p n : ℕ) (hd : l.Nodup) :
    (tableJobs p n hd).map Job.tag = l.map InteractionLayerRoute.Slot.key := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Dock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual routed schedule on a shared scratch bank. Each slot
is docked in its assigned physical positions and padded to A. -/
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

open Slot (Job program)
open QueryCapacity (requests)
open QueryPulseThreshold (callBits)
variable {A : ℕ}

abbrev slotBits (N : ℕ) := callBits N ((1:ℝ)+4+6) 1 10

namespace Installed

theorem job_receipt (h : Installed V lib N M D G R δ) (hA : M*G ≤ A) (hD : d ≤ D)
    (u : Job n (slotBits N)) (hk : 0 < u.K) (hm : u.K ≤ M)
    (hj : 0 < u.j) (hd : u.j ≤ d) :
    ∃ g ≤ u.K*G, ∃ l : List ℕ, squares l ≤ u.K*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) (u.code V N D A) 0 g [u.K] l := by sorry

theorem program_outer (h : Installed V lib N M D G R δ) (hA : M*G ≤ A) (hD : d ≤ D)
    (s : List (Job n (slotBits N))) (hq : Suitable M d (s.map Job.tag)) :
    Billed (Extended (slotLibrary V N M d D)) (program V N D A s) 0 (s.map Job.K) := by sorry

theorem program_receipt (h : Installed V lib N M D G R δ) (hA : M*G ≤ A) (hD : d ≤ D)
    (s : List (Job n (slotBits N))) (hq : Suitable M d (s.map Job.tag)) :
    ∃ g ≤ work (s.map Job.tag)*G, ∃ l : List ℕ, squares l ≤ work (s.map Job.tag)*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G)
        (program V N D A s) 0 g (s.map Job.K) l := by sorry

theorem program_trace (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    let budget := max (n+A) (work (s.map Job.tag)*G)
    (∃ l, Trace V lib N M d D budget (max 1 ((M:ℝ)/D)*G)
      ⟨n+A,program V N D A s⟩ l) ∧
    (program V N D A s).length ≤ work (s.map Job.tag)*G*(1+R) := by sorry

theorem requests_suitable (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    {sizes : Finset ℕ} (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) :
    Suitable M d (requests M sizes) := by sorry

theorem requests_trace (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) {sizes : Finset ℕ} (hsz : sizes.card ≤ 2)
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (s : List (Job n (slotBits N)))
    (he : s.map Job.tag = requests M sizes) :
    (∃ l, Trace V lib N M d D (max (n+A) (capBill M*G)) (max 1 ((M:ℝ)/D)*G)
      ⟨n+A,program V N D A s⟩ l) ∧
    (program V N D A s).length ≤ capBill M*G*(1+R) := by sorry

end Installed

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The executable trace follows ordinary concatenation of the printed
gate lists. No permutation or deduplication of the capacity list occurs. -/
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

theorem Receipt.block (h : Receipt V lib N M d D H c k g ks l) (a : ℕ) (ha : a+n ≤ m) :
    Receipt V lib N M d D H (SmallUniform.block a ha c) k g ks l := by sorry

theorem Trace.block {v : Σ n, Circuit n} (h : Trace V lib N M d D B H v l)
    (a : ℕ) (ha : a+v.1 ≤ m) (hm : m ≤ B) :
    Trace V lib N M d D B H ⟨m,SmallUniform.block a ha v.2⟩ l := by sorry

namespace Outer
variable {ι : Type}

theorem many (s : List ι) (f : ι → Circuit n) (price : ι → ℕ) (bill : ι → List ℕ)
    (hc : ∀ i ∈ s, Billed lib (f i) (price i) (bill i)) :
    Billed lib (s.flatMap f) (s.map price).sum (s.flatMap bill) := by sorry

theorem fixed (s : List ι) (f : ι → Circuit n)
    (hc : ∀ i ∈ s, Billed lib (f i) k [K]) :
    Billed lib (s.flatMap f) (s.length*k) (List.replicate s.length K) := by sorry

theorem total (s : List ι) (price : ι → ℕ) (bill : ι → List ℕ) :
    (s.map price).sum + (s.flatMap bill).sum*G =
      (s.map fun i => price i + (bill i).sum*G).sum := by sorry

theorem count (s : List ι) (f : ι → Circuit n)
    (hc : ∀ i ∈ s, Billed lib (f i) k ks) :
    Billed lib (s.flatMap f) (s.length*k) (s.flatMap fun _ => ks) := by sorry

theorem repeated (s : List ι) (ks : List ℕ) :
    (s.flatMap fun _ => ks).sum = s.length*ks.sum := by sorry

end Outer

/-- A finite printed schedule. The slot list is used, including
repetitions, in the same order as the circuit concatenations. -/
theorem Installed.schedule {ι : Type} (h : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (s : List ι) (f : ι → Circuit n)
    (price : ι → ℕ) (bill : ι → List ℕ)
    (hc : ∀ i ∈ s, Billed (Extended (slotLibrary V N M d D)) (f i) (price i) (bill i))
    (hn : n ≤ B) (hg : (s.map fun i => price i + (bill i).sum*G).sum ≤ B)
    (hj : max 1 ((M:ℝ)/D)*G ≤ J) :
    (∃ l, Trace V lib N M d D B J ⟨n,s.flatMap f⟩ l) ∧
      (s.flatMap f).length ≤ B*(1+R) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover the actual ordered capacities from the square-root
denominations of a routed circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical InteractionLayerNext

def book (V : ℕ → Σ n, Circuit n) (N M d D G : ℕ) : Library :=
  fun n b c => ∃ K, slotLibrary V N M d D n K c ∧ b = Nat.sqrt (K*G)

variable {V : ℕ → Σ n, Circuit n} {N M d D G n k b : ℕ}
  {c : Circuit n} {l : List ℕ}

theorem sqrt_cost (x : ℕ) : x ≤ 4 * (Nat.sqrt x)^2 := by sorry

theorem recover (hc : Extended (book V N M d D G) n b c) :
    ∃ K, Extended (slotLibrary V N M d D) n K c ∧ b = Nat.sqrt (K*G) := by sorry

theorem pay (hc : Billed (Extended (book V N M d D G)) c k l) :
    ∃ ks, Billed (Extended (slotLibrary V N M d D)) c k ks ∧ ks.sum * G ≤ 4 * squares l := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Order Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All arrays use the same total address convention. A wire beyond
the specified block is left untouched. The only non-arithmetic operation
in the resulting formula is the original choice of function coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open PulseRoutePlace
open BitCircuit (loc width)
open RectRegisters (A)
variable {n m p r M d P : ℕ}

def lookup (f : Fin n ≃ Fin m) (j : ℕ) : ℕ := if h : j < n then (f ⟨j,h⟩).val else j

def stitch (n : ℕ) (f g : ℕ → ℕ) (j : ℕ) :=
  if j < n then f j else n + g (j-n)

theorem lookup_at (f : Fin n ≃ Fin m) (i : Fin n) : lookup f i.val = (f i).val := by sorry

theorem lookup_refl (n : ℕ) : lookup (Equiv.refl (Fin n)) = id := by sorry

theorem stack_left (f : Fin n ≃ Fin m) (g : Fin p ≃ Fin r) (i : Fin n) :
    Slot.stack f g (Fin.castAdd p i) = Fin.castAdd r (f i) := by sorry

theorem stack_right (f : Fin n ≃ Fin m) (g : Fin p ≃ Fin r) (i : Fin p) :
    Slot.stack f g (Fin.natAdd n i) = Fin.natAdd m (g i) := by sorry

theorem lookup_stack (f : Fin n ≃ Fin m) (g : Fin p ≃ Fin r) :
    lookup (Slot.stack f g) = stitch n (lookup f) (lookup g) := by sorry

def letterAddress (M d : ℕ) := lookup (Slot.rowOrder (Fin d) M)

theorem letterAddress_eq (i : Fin M) (b : Fin (Nat.clog 2 d)) :
    letterAddress M d (b.val + Nat.clog 2 d * i.val) =
      (loc (Fin M) (width (Fin d)) (i,b)).val := by sorry

theorem wordAddress_eq (M d : ℕ) :
    lookup (wordOrder M d) =
      stitch (Nat.clog 2 (M+1)) id (letterAddress M d) := by sorry

theorem pairAddress_eq (M d : ℕ) :
    lookup (order M d) = stitch (wordSize M d) (lookup (wordOrder M d))
      (lookup (wordOrder M d)) := by sorry

theorem address_eq (h : pairSize M d ≤ P) (i : Fin P) :
    (address h i).val = lookup (order M d) i.val := by sorry

theorem letter_recover (M d j : ℕ) :
    letterAddress M d j =
      if j < M*Nat.clog 2 d then
        lookup (order M d) (Nat.clog 2 (M+1)+j) - Nat.clog 2 (M+1)
      else j := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Small Uniform Chronology Flat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Contiguous physical registers and complete NAND address formulas in a general data bank -/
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

def scratchSize (m t : ℕ) := m+1+t+1
abbrev flatWidth (n m t : ℕ) := n+(1+scratchSize m t)
def flatOut (n m t : ℕ) (i : Fin (m+1)) : Fin (flatWidth n m t) :=
  ⟨n+1+i.val,by unfold flatWidth scratchSize;omega⟩
def flatTemp (n m t : ℕ) (i : Fin t) : Fin (flatWidth n m t) :=
  ⟨n+1+(m+1)+i.val,by unfold flatWidth scratchSize;omega⟩

def straightBank (n m t : ℕ) : BankMap n m t (flatWidth n m t) :=
  bankWith (n:=0) (H:=scratchSize m t) 0 (flatOut n m t) (flatTemp n m t)
    (fun i => by change n+1+i.val = n+1+(i.val*(0+1)+0);omega)
    (fun i => by change n+1+(m+1)+i.val = n+1+(m+1)*(0+1)+i.val;omega)

theorem flat_minimum (n m t : ℕ) : 3 ≤ flatWidth n m t := by sorry

def directView (n m t i : ℕ) (r : Step) :=
  if i < t then locate n (n+1) (n+1+(m+1)+i) (pointer n (m+1)) r
  else (0,1,2,true,false)

theorem flat_program {r : ℕ → Step} {o : ℕ → ℕ} {p : Program n (m+1) t}
    (hp : Layout id r o p) :
    Issued (flat_minimum n m t) (straightBank n m t) p
      (fun i => directView n m t i (r i)) (fun i => pointer n (m+1) (o i)) := by sorry

variable {l e h i : ℕ → ℕ} {r : ℕ → Step}
theorem flatWidth_fast (hl : Fast l) (he : Fast e) (hh : Fast h) :
    Fast (fun q => flatWidth (l q) (e q) (h q)) := by sorry

theorem directView_fast (hl : Fast l) (he : Fast e) (hh : Fast h) (hi : Fast i) (hr : Fast r) :
    Fast (fun q => directView (l q) (e q) (h q) (i q) (r q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Acts Dispatch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The three idle cases are selected by the binary request before
constructing any live slot. They have no gate or device cost. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model EffectiveLibraryBits QueryPhysical QueryPulseThreshold
open EffectiveLibraryBinary (nat_eq)
open scoped Classical
variable {V T : ℕ → Σ n, Circuit n} {lib : Library} {δ : ℝ} {N M d w D G R a b e : ℕ}

def idleKey (q : ℕ) : Bool :=
  if decide (reqM q = 0) then true else if decide (reqd q = 1) then true else decide (reqa q = 0)

theorem compare_const {m : ℕ → ℕ} (hm : Fast m) (k : ℕ) :
    Fast (fun q => decide (m q = k)) := by sorry

theorem idle_decisions {m d a : ℕ → ℕ} (hm : Fast m) (hd : Fast d) (ha : Fast a) :
    Fast (fun q => if decide (m q = 0) then true else
      if decide (d q = 1) then true else decide (a q = 0)) := by sorry

theorem idleKey_fast : Fast idleKey := by sorry

theorem idleKey_spec :
    idleKey (request N M d w D a b) = true ↔ M = 0 ∨ d = 1 ∨ a = 0 := by sorry

def dispatch (T : ℕ → Σ n, Circuit n) := pick idleKey idlePrinter T

theorem dispatch_printed (ht : Printed T) : Printed (dispatch T) := by sorry

theorem dispatch_live (T : ℕ → Σ n, Circuit n) (hm : 0 < M) (hd : 2 ≤ d) (ha : 0 < a) :
    dispatch T (request N M d w D a b) = T (request N M d w D a b) := by sorry

theorem dispatch_idle (T : ℕ → Σ n, Circuit n) (h : M = 0 ∨ d = 1 ∨ a = 0) :
    dispatch T (request N M d w D a b) = idlePrinter (request N M d w D a b) := by sorry

/-- Exact statement of the idle cases in the installed parameter regime;
the device rate remains independent of all polynomial bounds. -/
theorem dispatch_bill (T : ℕ → Σ n, Circuit n) (h : M = 0 ∨ d = 1 ∨ a = 0)
    (he : 3 ≤ e) (hd : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N) (hi : Installed V lib N M D G R δ) :
    let z := -((a:ℝ)/b)
    let v := dispatch T (request N M d w D a b)
    let B := M*N^e
    let ε := Real.exp (-(N:ℝ))
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l) ∧
    v.2.length ≤ B*(1+R) ∧
    ∀ hp : 1 ≤ d, Acts v M d w hp (Real.exp (-Real.pi*z)) ε ∧
      AppendPort.Change M d w hp (Real.exp (-Real.pi*z)) (B*(1+R):ℕ) ε := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary indexed generator for both loops of the physical schedule.
The machine obtains the bucket, repeat count, first active wire, device
width and installed request from the input rather than a list of jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform
open EffectiveLibraryBinary (nat_sub)

theorem tabulate_length {w : ℕ} (f : ℕ → Circuit w) (h : ∀ i, 1 ≤ (f i).length) (m : ℕ) :
    m ≤ ((List.range m).flatMap f).length := by sorry

section
variable {N D B M G j i r : ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

theorem gridWidth_fast (hb : Fast B) (hm : Fast M) (hg : Fast G) :
    Fast (fun q => gridWidth (B q) (M q) (G q)) := by sorry

theorem gridCopies_fast {α : Type} [Data α] {M i : α → ℕ} (hm : Fast M) (hi : Fast i) :
    Fast (fun q => gridCopies (M q) (i q)) := by sorry

theorem gridStart_fast (hb : Fast B) (hm : Fast M) (hg : Fast G) (hi : Fast i) :
    Fast (fun q => gridStart (B q) (M q) (G q) (i q)) := by sorry

theorem gridAddr_fast (hb : Fast B) (hm : Fast M) (hg : Fast G) (hi : Fast i) (hr : Fast r) :
    Fast (fun q => gridAddr (B q) (M q) (G q) (i q) (r q)) := by sorry

theorem gridSlot_uniform (hv : Printed V) (hn : Fast N) (hD : Fast D) (hb : Fast B)
    (hm : Fast M) (hg : Fast G) (hj : Fast j) (hi : Fast i) (hr : Fast r) :
    Uniform parameters (fun q => gridWidth (B q) (M q) (G q)+1)
      (fun q => gridSlot V (N q) (D q) (B q) (M q) (G q) (j q) (i q) (r q)) := by sorry

theorem gridBand_uniform (hv : Printed V) (hn : Fast N) (hD : Fast D) (hb : Fast B)
    (hm : Fast M) (hg : Fast G) (hj : Fast j) (hi : Fast i) :
    Uniform parameters (fun q => gridWidth (B q) (M q) (G q)+1)
      (fun q => gridBand V (N q) (D q) (B q) (M q) (G q) (j q) (i q)) := by sorry

theorem grid_uniform (hv : Printed V) (hn : Fast N) (hD : Fast D) (hb : Fast B)
    (hm : Fast M) (hg : Fast G) (hj : Fast j) :
    Uniform parameters (fun q => gridWidth (B q) (M q) (G q)+1)
      (fun q => grid V (N q) (D q) (B q) (M q) (G q) (j q)) := by sorry

theorem grid_printed (hv : Printed V) (hn : Fast N) (hD : Fast D) (hb : Fast B)
    (hm : Fast M) (hg : Fast G) (hj : Fast j) :
    Printed (fun q => ⟨gridWidth (B q) (M q) (G q)+1,
      grid V (N q) (D q) (B q) (M q) (G q) (j q)⟩) := by sorry

end

def requestedGrid (V : ℕ → Σ n, Circuit n) (t : ℕ) (q : ℕ) : Σ n, Circuit n :=
  ⟨gridWidth 0 (reqM q) (reqN q^t)+1,grid V (reqN q) (reqD q) 0 (reqM q) (reqN q^t) (reqd q)⟩

theorem requestedGrid_printed {V : ℕ → Σ n, Circuit n} (hv : Printed V) (t : ℕ) :
    Printed (requestedGrid V t) := by sorry

theorem requestedGrid_eq (V : ℕ → Σ n, Circuit n) (t N M d w D a b : ℕ) :
    requestedGrid V t (request N M d w D a b) =
      ⟨gridWidth 0 M (N^t)+1,grid V N D 0 M (N^t) d⟩ := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Print Job
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print the precise map of scheduled jobs. The right half of the
binary index selects a job, the second argument of the address function
selects an active wire. Arbitrary spectator enumerations are harmless. -/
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

variable {n p N D A count : ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

def jobs (count : ℕ → ℕ) (u : ∀ q, ℕ → Job (n q) (p q)) (q : ℕ) :=
  (List.range (count q)).map (u q)

def numbered (u : ∀ q, ℕ → Job (n q) (p q)) (q : ℕ) :=
  u q.unpair.1 q.unpair.2

structure Addressed (u : ∀ q, ℕ → Job (n q) (p q)) where
  addr : ℕ → ℕ → ℕ
  capacity : Fast (fun q => (numbered u q).K)
  alphabet : Fast (fun q => (numbered u q).j)
  fast : Fast (fun z : ℕ × ℕ => addr z.1 z.2)
  valid : ∀ q i, ((numbered u q).e (.inl i)).val = addr q i.val

theorem Addressed.uniform (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (hn : Fast n) (hp : Fast p) (ha : Fast A) (h : ∀ q, 0 < n q + A q)
    (hc : Fast count) {u : ∀ q, ℕ → Job (n q) (p q)} (hu : Addressed u) :
    Uniform parameters (fun q => n q+A q)
      (fun q => paddedProgram V (N q) (D q) (A q) (h q) (jobs count u q)) := by sorry

theorem Addressed.printed (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (hn : Fast n) (hp : Fast p) (ha : Fast A) (h : ∀ q, 0 < n q + A q)
    (hc : Fast count) {u : ∀ q, ℕ → Job (n q) (p q)} (hu : Addressed u) :
    Printed (fun q => ⟨n q+A q,paddedProgram V (N q) (D q) (A q) (h q) (jobs count u q)⟩) := by sorry

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact job lists and the accumulated relative error, with a reusable bank
    of A wires. A may be chosen from the public parameters alone. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open QueryPulseThreshold QueryCapacity
variable {A M N R d : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}
  {x y : X → Space n} {q : List (ℕ × ℕ)}

def Runs (D : ℕ) : List (Job n p) → (X → Space n) → (X → Space n) → Prop
  | [], x, y => x = y
  | u::l, x, y => ∃ z, u.acts D x z ∧ Runs D l z y

theorem Runs.schedule {l : List (Job n p)} (h : Runs D l x y) :
    Schedule p D (l.map Job.tag) x y := by sorry

theorem jobs_iff :
    Schedule p D q x y ↔ ∃ l : List (Job n p), l.map Job.tag = q ∧ Runs D l x y := by sorry

def correct (A : ℕ) (c : Circuit (n+A)) (x y : X → Space n) (ε : ℝ) : Prop :=
  ∀ i, ‖x i‖ = ‖y i‖ ∧
    ‖run c (clean n A (x i)) - clean n A (y i)‖ ≤ ε * ‖x i‖ ∧
    ‖run (dagger c) (clean n A (y i)) - clean n A (x i)‖ ≤ ε * ‖y i‖

theorem correct_mono {c : Circuit (n+A)} {ε ξ : ℝ} (h : correct A c x y ε) (he : ε ≤ ξ) :
    correct A c x y ξ := by sorry

theorem correct_of_forward {c : Circuit (n+A)} {ε : ℝ}
    (h : ∀ i, ‖x i‖ = ‖y i‖ ∧
      ‖run c (clean n A (x i)) - clean n A (y i)‖ ≤ ε * ‖x i‖) :
    correct A c x y ε := by sorry

theorem correct_append {c c' : Circuit (n+A)} {ε ξ : ℝ} {z : X → Space n}
    (h : correct A c x z ε) (h' : correct A c' z y ξ) :
    correct A (c++c') x y (ε+ξ) := by sorry

theorem program_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) {l : List (Job n (bits N))}
    (hq : Suitable M d (l.map Job.tag)) (hs : Runs D l x y) :
    correct A (program V N D A l) x y (l.length * (δ + roundoff (bits N) M d D)) := by sorry

theorem assemble (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) (hq : Suitable M d q)
    (hs : Schedule (bits N) D q x y) :
    ∃ l : List (Job n (bits N)), l.map Job.tag = q ∧
    correct A (program V N D A l) x y (q.length * (δ + roundoff (bits N) M d D)) := by sorry

theorem requests_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) {sizes : Finset ℕ}
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hs : Schedule (bits N) D (requests M sizes) x y) :
    ∃ l : List (Job n (bits N)), l.map Job.tag = requests M sizes ∧
    l.length ≤ work (requests M sizes) ∧ work (requests M sizes) ≤ capBill M ∧
    correct A (program V N D A l) x y (accuracy (bits N) M d D δ) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Chart
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An isometric representation of a logical table on any ordered list
    containing exactly its slots. The tag register is retained verbatim. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open InteractionLayerRoute (SlotBits rows)
variable {l r : List Item}

def payload (u : SlotBits p) : Payload p := fun g => u g ∘ order p g.K g.j

theorem payload_eq (u v : SlotBits p) (g : Item) : payload u g = payload v g ↔ u g = v g := by sorry

theorem logical_eq (u v : SlotBits p) (z w : Bits n) (l : List Item) :
    rows p u z l = rows p v w l ↔ z = w ∧ ∀ g ∈ l, u g = v g := by sorry

theorem physical_eq (u v : SlotBits p) (z w : Bits n) (l : List Item) :
    rows₀ p (payload u) z l = rows₀ p (payload v) w l ↔ z = w ∧ ∀ g ∈ l, u g = v g := by sorry

theorem logical_full (p n : ℕ) (hd : l.Nodup) (x : Bits (InteractionLayerRoute.span p n l)) :
    ∃ (u : SlotBits p) (z : Bits n), rows p u z l = x := by sorry

theorem physical_full (p n : ℕ) (hd : l.Nodup) (x : Bits (span p n l)) :
    ∃ (u : SlotBits p) (z : Bits n), rows₀ p (payload u) z l = x := by sorry

theorem chart_exists (p n : ℕ) (hd : l.Nodup) (hr : l.Perm r) :
    ∃ f : Bits (InteractionLayerRoute.span p n r) ≃ Bits (span p n l),
      ∀ u z, f (rows p u z r) = rows₀ p (payload u) z l := by sorry

def chart (p n : ℕ) (hd : l.Nodup) (hr : l.Perm r) :=
  (chart_exists p n hd hr).choose

theorem chart_rows (hd : l.Nodup) (hr : l.Perm r) (u : SlotBits p) (z : Bits n) :
    chart p n hd hr (rows p u z r) = rows₀ p (payload u) z l := by sorry

def realize (p n : ℕ) (hd : l.Nodup) (hr : l.Perm r) :
    Space (InteractionLayerRoute.span p n r) ≃ₗᵢ[ℂ] Space (span p n l) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (chart p n hd hr)

theorem realize_apply (hd : l.Nodup) (hr : l.Perm r)
    (x : Space (InteractionLayerRoute.span p n r)) (b : Bits (InteractionLayerRoute.span p n r)) :
    realize p n hd hr x (chart p n hd hr b) = x b := by sorry

theorem realize_rows (hd : l.Nodup) (hr : l.Perm r) (u : SlotBits p) (z : Bits n) :
    realize p n hd hr (ket (rows p u z r)) = ket (rows₀ p (payload u) z l) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Stamp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordered bills for the exact code stream of the binary printer,
including the two marker gates following every scheduled job. -/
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

open Slot (Job paddedProgram)
open QueryCapacity (requests)
variable {A t : ℕ}

namespace Installed

theorem padded_outer (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    Billed (Extended (slotLibrary V N M d D)) (paddedProgram V N D A hp s)
      (2*s.length) (s.map Job.K) := by sorry

theorem padded_receipt (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    ∃ g ≤ 2*s.length + work (s.map Job.tag)*G, ∃ l : List ℕ,
      squares l ≤ work (s.map Job.tag)*G ∧ Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G)
        (paddedProgram V N D A hp s) (2*s.length) g (s.map Job.K) l := by sorry

theorem padded_trace (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    let budget := max (n+A) (work (s.map Job.tag)*(2+G))
    (∃ l, Trace V lib N M d D budget (max 1 ((M:ℝ)/D)*G)
      ⟨n+A,paddedProgram V N D A hp s⟩ l) ∧
    (paddedProgram V N D A hp s).length ≤ work (s.map Job.tag)*(2+G*(1+R)) := by sorry

end Installed

theorem padded_budget {t : ℕ} (hN : 4 ≤ N) (hc : Nat.clog 2 M + 1 ≤ N^2)
    (hg : G ≤ N^t) (hn : n ≤ M*N^t) :
    max (n+M*N^t) (capBill M*(2+G)) ≤ M*N^(t+5) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace Reserve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the actual reserved and printable implementation. The physical
charge G can be smaller than the statically chosen reservation F. -/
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

namespace Installed

theorem station_receipt (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hk : 0 < K) (hM : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) :
    ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) (station V N D F K j) 0 g [K] l := by sorry

theorem station_outer (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hk : 0 < K) (hM : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D)
    (a : ℕ) (ha : a + K*F ≤ n) :
    Billed (Extended (slotLibrary V N M d D))
      (SmallUniform.block a ha (station V N D F K j)) 0 [K] := by sorry

end Installed

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical list from a sector is kept unchanged while converting
the denomination ledger and upgrading its action to all linear combinations. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical InteractionLayerNext
open RectRegisters (A)

theorem close {V : ℕ → Σ n, Circuit n} {N M d D G R w B F : ℕ}
    {h δ ε H : ℝ} {lib : Library} (hV : Installed V lib N M D G R δ)
    (hd : 2 ≤ d) (hj : d ≤ D) (ht : 0 < h)
    (hs : RowHalvingScale.Sector (book V N M d D G) M d w (by omega) h B F H ε) :
    ∃ v : Σ n, Circuit n, ∃ l,
      Trace V lib N M d D (A M d+A M d+B+4*F) (max 1 ((M:ℝ)/D)*G) v l ∧
      v.2.length ≤ (A M d+A M d+B+4*F)*(1+R) ∧ Acts v M d w (by omega) h ε := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Order Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Address computation for the length tags, copies and spectators.
For fixed capacity and alphabet the remaining permutation is a finite
lookup. With varying dimensions the two-register address problem is
equivalent to computing the original single-letter coordinate map. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq nat_add nat_mul)
open SmallEraseTM (parameters)
open SmallUniform (uniform_place binary_k width_writes)

section
variable {α : Type} [Data α] {n : α → ℕ} {f g : α → ℕ → ℕ}

theorem stitch_fast (hn : Fast n)
    (hf : Fast (fun z : α × ℕ => f z.1 z.2))
    (hg : Fast (fun z : α × ℕ => g z.1 z.2)) :
    Fast (fun z : α × ℕ => stitch (n z.1) (f z.1) (g z.1) z.2) := by sorry

theorem fixed_lookup_fast {n m : ℕ} (e : Fin n ≃ Fin m) : Fast (lookup e) := by sorry

def recover (a b : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  if j < b then f (a+j) - a else j

theorem recover_fast {a b : α → ℕ} (ha : Fast a) (hb : Fast b)
    (hf : Fast (fun z : α × ℕ => f z.1 z.2)) :
    Fast (fun z : α × ℕ => recover (a z.1) (b z.1) (f z.1) z.2) := by sorry

theorem pair_fast_iff {a b : α → ℕ} (ha : Fast a) (hb : Fast b)
    (F G : α → ℕ → ℕ)
    (hF : ∀ q j, F q j = recover (a q) (b q) (G q) j)
    (hG : ∀ q, G q = stitch (a q+b q) (stitch (a q) id (F q)) (stitch (a q) id (F q))) :
    Fast (fun z : α × ℕ => G z.1 z.2) ↔ Fast (fun z : α × ℕ => F z.1 z.2) := by sorry

theorem address_fast_iff {M d : α → ℕ} (hM : Fast M) (hd : Fast d) :
    Fast (fun z : α × ℕ => lookup (order (M z.1) (d z.1)) z.2) ↔
      Fast (fun z : α × ℕ => letterAddress (M z.1) (d z.1) z.2) := by sorry

end

section
variable {M d : ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

def adapt (V : ℕ → Σ n, Circuit n) (h : ∀ q, pairSize (M q) (d q) ≤ (V q).1) :
    ℕ → Σ n, Circuit n :=
  fun q => ⟨(V q).1,circuit (h q) (V q).2⟩

theorem adapt_printed (hV : Printed V) (h : ∀ q, pairSize (M q) (d q) ≤ (V q).1)
    (hp : Fast (fun z : ℕ × ℕ => lookup (order (M z.1) (d z.1)) z.2)) :
    Printed (adapt V h) := by sorry

/-- Capacity and alphabet are fixed here. The request still ranges over
all parameters, widths, gate lists and precision arguments. -/
theorem adapt_fixed {m j : ℕ} (hV : Printed V) (h : ∀ q, pairSize m j ≤ (V q).1) :
    Printed (adapt (M:=fun _ => m) (d:=fun _ => j) V h) := by sorry

end
end FourierSchur.InteractionLayerNext.Order

end
end

-- Small Uniform Chronology Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A physical forward and reverse gate machine for binary-addressed chronological programs -/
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

variable {r : ℕ → Step} {o : ℕ → ℕ}

def lowerFlat (h : Live n t r) (g : Results n m t o) :=
  (lower_chronology h g id).choose
def emitFlat (h : Live n t r) (g : Results n m t o) :=
  emitPlan (traceOf (lowerFlat h g) (straightBank n m t))

theorem flat_cost (h : Live n t r) (g : Results n m t o) :
    m+1 ≤ (emitFlat h g).length ∧ (emitFlat h g).length ≤ 12*t+(m+1) := by sorry

theorem flat_run (h : Live n t r) (g : Results n m t o)
    (x : Bits (flatWidth n m t)) (v : ℕ → Bool)
    (hx : ∀ i : Fin n, x ((straightBank n m t).input i) = v i.val)
    (hz : ZeroOn (flatTemp n m t) x) (hr : Runs n t r v) :
    ∃ y, run (emitFlat h g) (NandCompiler.ket x) = NandCompiler.ket y ∧
      (∀ i, y (flatOut n m t i) = (x (flatOut n m t i) ^^ v (o i.val))) ∧
      Frame (flatOut n m t) x y := by sorry

variable {l e h : ℕ → ℕ} {R : ℕ → ℕ → Step} {O : ℕ → ℕ → ℕ}

theorem flat_print (hl : Fast l) (he : Fast e) (hh : Fast h)
    (hr : Fast (fun z : ℕ => R z.unpair.1 z.unpair.2))
    (ho : Fast (fun z : ℕ => O z.unpair.1 (min z.unpair.2 (e z.unpair.1)))) (hs : ∀ q, Live (l q) (h q) (R q))
    (hg : ∀ q, Results (l q) (e q) (h q) (O q)) :
    Uniform parameters (fun q => flatWidth (l q) (e q) (h q))
      (fun q => emitFlat (hs q) (hg q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Voucher Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common nonuniform family for all installed libraries. The selection
predicate mentions only the published slot printer and the seven binary
fields. The device ledger is reconstructed for each installation. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical InteractionLayerNext
open scoped Classical

def ExistsAt (V : ℕ → Σ n, Circuit n) (t N₀ e : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ M d w D a b : ℕ, ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ →
    ∃ v : Σ n, Circuit n, ∃ l, Trace V lib N M d D (M*N^e)
      (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l ∧
      ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

def Portable (V : ℕ → Σ n, Circuit n) (e N M d w D a b : ℕ)
    (v : Σ n, Circuit n) : Prop :=
  v.1 ≤ M*N^e ∧
  (∃ k ≤ M*N^e, ∃ ks : List ℕ, ks.sum ≤ M*N^e ∧
    Billed (Extended (slotLibrary V N M d D)) v.2 k ks) ∧
  ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*(-((a:ℝ)/b)))) (Real.exp (-(N:ℝ)))

def select (V : ℕ → Σ n, Circuit n) (e q : ℕ) : Σ n, Circuit n :=
  if h : ∃ v, Portable V e (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (reqa q) (reqb q) v
  then Classical.choose h else ⟨0,[]⟩

variable {V : ℕ → Σ n, Circuit n} {N₀ N M d w D a b e t k G : ℕ}

theorem select_spec (h : ∃ v, Portable V e N M d w D a b v) :
    Portable V e N M d w D a b (select V e (request N M d w D a b)) := by sorry

theorem reprice {ks : List ℕ} (he : 3 ≤ e) (ht : 2 ≤ t) (hn : 4 ≤ N)
    (hg : G ≤ N^t) (hk : k ≤ M*N^e) (hs : ks.sum ≤ M*N^e) :
    M*N^e ≤ M*N^(e+t+1) ∧ k + ks.sum*G ≤ M*N^(e+t+1) ∧
    max 1 ((M:ℝ)/D)*G ≤ max 1 ((M:ℝ)/D)*(N:ℝ)^(e+t+1) := by sorry

theorem select_layer (he : 3 ≤ e) (ht : 2 ≤ t) (hs : ExistsAt V t N₀ e) :
    Layer61 V (select V e) t N₀ (e+t+1) := by sorry

theorem choose_layer (he : 3 ≤ e) (ht : 2 ≤ t) (hs : ExistsAt V t N₀ e) :
    ∃ T, Layer61 V T t N₀ (e+t+1) ∧ Rows52 V T t N₀ (e+t+1) := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Print Offset
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact offsets in the compact register. Compute a sum with at most
clog M + 1 terms, never the entire list of slots. -/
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

abbrev Site := InteractionLayerRoute.Slot

def footprint (p : ℕ) (l : List Site) := (l.map (fun g => width p g.K g.j)).sum
def slab (p M j i : ℕ) := gridCopies M i * width p (bandK M i) j
def subtotal (p M j k : ℕ) := ((List.range k).map (slab p M j)).sum
def used (p M j : ℕ) := subtotal p M j (bandCount M)
def ixBand (M i : ℕ) := min i (Nat.clog 2 M)
def ixCopy (M i r : ℕ) := min r (gridCopies M i - 1)
def beforeBand (p M j i : ℕ) := subtotal p M j (ixBand M i)
def beforeCopy (p M j i r : ℕ) :=
  beforeBand p M j i + ixCopy M i r * width p (bandK M i) j

theorem footprint_append (p : ℕ) (x y : List Site) :
    footprint p (x++y) = footprint p x + footprint p y := by sorry

theorem footprint_map (p K j : ℕ) (l : List ℕ) :
    footprint p (l.map (fun i => (⟨K,j,i⟩ : Site))) = l.length * width p K j := by sorry

theorem footprint_bands (p M j k : ℕ) :
    footprint p ((List.range k).flatMap (fun i => copies M j (bandK M i))) = subtotal p M j k := by sorry

theorem footprint_perAlphabet (p M j : ℕ) : footprint p (perAlphabet M j) = used p M j := by sorry

section
variable {α : Type} [Data α] {p M j i r : α → ℕ}

theorem slab_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) (hi : Fast i) :
    Fast (fun q => slab (p q) (M q) (j q) (i q)) := by sorry

theorem subtotal_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) (hi : Small i) :
    Fast (fun q => subtotal (p q) (M q) (j q) (i q)) := by sorry

theorem used_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) :
    Fast (fun q => used (p q) (M q) (j q)) := by sorry

theorem beforeCopy_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) (hi : Fast i) (hr : Fast r) :
    Fast (fun q => beforeCopy (p q) (M q) (j q) (i q) (r q)) := by sorry

end

def spot (M j i r : ℕ) : Site := ⟨bandK M i,j,ixCopy M i r⟩

theorem range_split {a n : ℕ} (h : a < n) :
    ∃ y, List.range n = List.range a ++ a :: y := by sorry

theorem split_alphabet (p : ℕ) {M : ℕ} (hM : 0 < M) (j i r : ℕ) :
    ∃ x y, perAlphabet M j = x ++ spot M j i r :: y ∧
      footprint p x = beforeCopy p M j i r := by sorry

theorem takeWhile_spot {l x y : List Site} {g : Site} (hl : l.Nodup)
    (he : l = x ++ g :: y) : l.takeWhile (· != g) = x := by sorry

theorem spot_occurs {M j : ℕ} {l a b : List Site} (hM : 0 < M)
    (he : l = a ++ perAlphabet M j ++ b) (i r : ℕ) :
    spot M j i r ∈ l := by sorry

theorem spot_offset (p : ℕ) {M j : ℕ} {l a b : List Site} (hM : 0 < M)
    (hl : l.Nodup) (he : l = a ++ perAlphabet M j ++ b) (i r : ℕ) :
    footprint p (l.takeWhile (· != spot M j i r)) =
      footprint p a + beforeCopy p M j i r := by sorry

end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Slot Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Shared calls on a superposition of lengths. The length label is an
    unchanged prefix. The zero-length component enters every slot with
    empty masks and is included in the same norm estimate. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open GridFlagAux (turn)
open SchurControl (store)
open SmallCycleControl (registers off off_injective)
open InteractionLayerShare (Positive collect channel blank)
variable {u : Job n p} {l : List (Job n p)} {M : ℕ}
  {J X : Type} [Fintype J] {τ : J → Bits t}

theorem view_nest (e : Layout n b t) (f : Layout b k a) (o : Fin k ≃ Fin m) :
    view (nest e f) o = nest e (view f o) := by sorry

theorem Job.shift_view (t : ℕ) (u : Job n p) :
    view (u.shift t).e (order p u.K u.j) =
      nest (turn (flat t n)) (view u.e (order p u.K u.j)) := by sorry

theorem tagged_aux (e : Layout n k a) (d : Layout (t+n) k (a+t))
    (hd : d = nest (turn (flat t n)) e)
    (P : Space k → Space k → Prop) (h₀ : P 0 0)
    {x y : X → J → Space n} (hτ : Function.Injective τ)
    (h : ∀ i : X × J, ∀ z, P (split e (x i.1 i.2) z) (split e (y i.1 i.2) z)) :
    ∀ i s, P (split d (store τ (x i)) s) (split d (store τ (y i)) s) := by sorry

theorem Job.acts.tagged {x y : X → J → Space n} (hτ : Function.Injective τ)
    (h : u.acts D (fun z : X × J => x z.1 z.2) (fun z => y z.1 z.2)) :
    (u.shift t).acts D (fun i => store τ (x i)) (fun i => store τ (y i)) := by sorry

theorem Runs.tagged {x y : X → J → Space n} (hτ : Function.Injective τ)
    (h : Runs D l (fun z : X × J => x z.1 z.2) (fun z => y z.1 z.2)) :
    Runs D (l.map (Job.shift t)) (fun i => store τ (x i)) (fun i => store τ (y i)) := by sorry

theorem Runs.fill {x y : X × Positive M → Space n} (a : X → ℂ)
    (hj : ∀ u ∈ l, 0 < u.j) (h : Runs D l x y) :
    Runs D l (InteractionLayerShare.insert a x) (InteractionLayerShare.insert a y) := by sorry

theorem Runs.shared {x y : X × Positive M → Space n} (a : X → ℂ)
    (hj : ∀ u ∈ l, 0 < u.j) (h : Runs D l x y) :
    Runs D (l.map (Job.shift (registers M))) (collect a x) (collect a y) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Voucher Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each job uses the installed gate list with its own workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Slot (Job)
open InteractionLayerPrice (Paid peak)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {n N M d D G R : ℕ} {δ : ℝ} {X : Type} {x y : X → Space n}

def cap (M G : ℕ) : ℝ := peak M M (M*G)

theorem job (h : Installed V lib N M D G R δ) (hD : d ≤ D)
    (u : Job n (slotBits N)) (hk : 0 < u.K) (hm : u.K ≤ M)
    (hj : 0 < u.j) (hd : u.j ≤ d)
    (hs : u.acts D x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid (book V N M d D G) x y (u.K*G) (u.K*G) (cap M G)
      (δ + roundoff (slotBits N) M d D) := by sorry

theorem schedule (h : Installed V lib N M D G R δ)
    (hD : d ≤ D) {q : List (ℕ × ℕ)} (hq : Suitable M d q)
    (hs : Schedule (slotBits N) D q x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid (book V N M d D G) x y (work q*G) (work q*G) (cap M G)
      (q.length * (δ + roundoff (slotBits N) M d D)) := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Slot Fiber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every spectator fiber of an installed table entry agrees with its
    corresponding fiber in the ideal proof, including all vacant slots. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open InteractionLayerRoute (SlotBits rows)
variable {l r : List Item} {X : Type}

theorem split_entry_at (hd : l.Nodup) (hr : l.Perm r) (g : {g // g ∈ l})
    (f : Layout (InteractionLayerRoute.span p n r) (g.val.width p) a)
    (rest : SlotBits p → Bits n → Bits a)
    (hm : ∀ u z, rows p u z r = pack f (rest u z) (u g.val))
    (hf : ∀ u v z, (∀ h ∈ r, h ≠ g.val → u h = v h) → rest u z = rest v z)
    (e : Layout (span p n l) (width p g.val.K g.val.j) t)
    (R : Payload p → Bits n → Bits t)
    (hR : ∀ u w, rows₀ p u w l = pack e (R u w) (u g.val))
    (hR' : ∀ u v w, (∀ h ∈ l, h ≠ g.val → u h = v h) → R u w = R v w)
    (z : Bits t) :
    ∃ z' : Bits a, ∀ x : Space (InteractionLayerRoute.span p n r),
      split (view e (order p g.val.K g.val.j)) (realize p n hd hr x) z =
      split f x z' := by sorry

theorem split_entry (hd : l.Nodup) (hr : l.Perm r) (g : {g // g ∈ l})
    (f : Layout (InteractionLayerRoute.span p n r) (g.val.width p) a)
    (rest : SlotBits p → Bits n → Bits a)
    (hm : ∀ u z, rows p u z r = pack f (rest u z) (u g.val))
    (hf : ∀ u v z, (∀ h ∈ r, h ≠ g.val → u h = v h) → rest u z = rest v z)
    (z : Bits (entry p n hd g).t) :
    ∃ z' : Bits a, ∀ x : Space (InteractionLayerRoute.span p n r),
      split (view (entry p n hd g).e (order p g.val.K g.val.j)) (realize p n hd hr x) z =
      split f x z' := by sorry

def Hit (p n D : ℕ) (r : List Item) (g : Item)
    (x y : X → Space (InteractionLayerRoute.span p n r)) : Prop :=
  ∀ a (f : Layout (InteractionLayerRoute.span p n r) (g.width p) a)
    (rest : SlotBits p → Bits n → Bits a),
    (∀ u z, rows p u z r = pack f (rest u z) (u g)) →
    (∀ u v z, (∀ h ∈ r, h ≠ g → u h = v h) → rest u z = rest v z) →
    ∀ i z, idealStep p g.K g.j D (split f (x i) z) (split f (y i) z)

theorem hit_acts (hd : l.Nodup) (hr : l.Perm r) (g : {g // g ∈ l})
    {x y : X → Space (InteractionLayerRoute.span p n r)} (h : Hit p n D r g.val x y) :
    (entry p n hd g).acts D (fun i => realize p n hd hr (x i))
      (fun i => realize p n hd hr (y i)) := by sorry

theorem table_run (hd : l.Nodup) (hr : l.Perm r)
    (v : List Item → X → Space (InteractionLayerRoute.span p n r))
    (h : ∀ a g b, a ++ g :: b = l → Hit p n D r g (v a) (v (a++[g]))) :
    Runs D (tableJobs p n hd) (fun i => realize p n hd hr (v [] i))
      (fun i => realize p n hd hr (v l i)) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Trace Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The full pulse block on the chosen scratch width. Error, slot costs,
device calls and the physical length refer to one and the same printed
gate list, including empty slots, clean padding and inverse gates. -/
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

open Slot (Job paddedProgram)
open QueryCapacity (requests)
variable {X : Type} {x y : X → Space n} {A t : ℕ} {ε : ℝ}

theorem padded_correct {p : ℕ} (hp : 0 < n+A) {s : List (Job n p)}
    (hr : Slot.correct A (Slot.program V N D A s) x y ε) :
    Slot.correct A (paddedProgram V N D A hp s) x y ε := by sorry

theorem Installed.printed_requests (h : Installed V lib N M D G R δ)
    (hA : M*G ≤ A) (hd : 0 < d) (hD : d ≤ D) (hp : 0 < n+A)
    {sizes : Finset ℕ} (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hs : Schedule (slotBits N) D (requests M sizes) x y) :
    ∃ s : List (Job n (slotBits N)), s.map Job.tag = requests M sizes ∧
      let u := paddedProgram V N D A hp s
      (∃ l, Trace V lib N M d D (max (n+A) (capBill M*(2+G))) (max 1 ((M:ℝ)/D)*G)
        ⟨n+A,u⟩ l) ∧
      u.length ≤ capBill M*(2+G*(1+R)) ∧
      Slot.correct A u x y (accuracy (slotBits N) M d D δ) := by sorry

theorem Installed.precise_requests (h : Installed V lib N M D G R δ)
    (hg : G ≤ N^t) (hn : n ≤ M*N^t) (hd : 0 < d) (hD : d ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    {sizes : Finset ℕ} (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hs : Schedule (slotBits N) D (requests M sizes) x y) :
    ∃ hp : 0 < n+M*N^t, ∃ s : List (Job n (slotBits N)), s.map Job.tag = requests M sizes ∧
      let u := paddedProgram V N D (M*N^t) hp s
      let B := M*N^(t+5)
      (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+5)) ⟨_,u⟩ l) ∧
      u.length ≤ B*(1+R) ∧
      Slot.correct (M*N^t) u x y
        (Real.exp (-(((1:ℝ)+4+6)+1+QueryPulseThreshold.pulseDegree ((1:ℝ)+4+6) 1 10)*N)) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordered table of real slots, with an independent spectator prefix.
The physical width follows by adding the width promises of the installed
circuits in their actual order. -/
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

open Slot (Job paddedProgram tableJobs orderedTable orderedNodup)
open QueryCapacity (requests)
variable {A t : ℕ} {js : List ℕ}

theorem tagged_permutation (M n p : ℕ) (hu : js.Nodup) :
    ((tableJobs p n (orderedNodup M hu)).map Job.tag).Perm
      (requests M js.toFinset) := by sorry

namespace Installed

theorem calls_width (h : Installed V lib N M D G R δ) (hD : d ≤ D)
    (s : List (ℕ × ℕ)) (hq : Suitable M d s) :
    (s.map fun u => Slot.width (slotBits N) u.1 u.2).sum ≤ work s*G := by sorry

theorem table_terms (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hu : js.Nodup) (hs : js.length ≤ 2) (hj : ∀ j ∈ js, 0 < j ∧ j ≤ d) (n : ℕ) :
    let m := Slot.span (slotBits N) n (orderedTable M js)
    let s := tableJobs (slotBits N) n (orderedNodup M hu)
    Suitable M d (s.map Job.tag) ∧ work (s.map Job.tag) ≤ capBill M ∧
      m ≤ capBill M*G+n := by sorry

theorem table_trace (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hu : js.Nodup) (hs : js.length ≤ 2) (hj : ∀ j ∈ js, 0 < j ∧ j ≤ d)
    (n : ℕ) (hA : M*G ≤ A)
    (hp : 0 < Slot.span (slotBits N) n (orderedTable M js)+A) :
    let s := tableJobs (slotBits N) n (orderedNodup M hu)
    let u := paddedProgram V N D A hp s
    let B := n+A+capBill M*(2+G)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*G) ⟨_,u⟩ l) ∧
      u.length ≤ capBill M*(2+G*(1+R)) := by sorry

theorem table_budget (h : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hu : js.Nodup) (hs : js.length ≤ 2) (hj : ∀ j ∈ js, 0 < j ∧ j ≤ d)
    (hM : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t) (hn : n ≤ M*N^t)
    (hp : 0 < Slot.span (slotBits N) n (orderedTable M js)+M*N^t) :
    let s := tableJobs (slotBits N) n (orderedNodup M hu)
    let u := paddedProgram V N D (M*N^t) hp s
    let B := M*N^(t+6)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) ⟨_,u⟩ l) ∧
      u.length ≤ B*(1+R) := by sorry

end Installed

end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Next Trace Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical grid, including its two cancelling gates after every
slot and after every band. The sum of the capacities of all slots
in a single band is at most 4 M. -/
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

def gridGates (M i : ℕ) := gridCopies M i*2 + 2

def gridLedger (M i : ℕ) := List.replicate (gridCopies M i) (bandK M i)

def gridCost (B M F : ℕ) := B + 1 + bandCount M * (4*M*2+2 + 4*M*F)

theorem tick_bill (w : ℕ) : Billed lib (tick w) 2 [] := by sorry

namespace Installed

theorem grid_slot (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) (B i r : ℕ) :
    Billed (Extended (slotLibrary V N M d D)) (gridSlot V N D B M F j i r) 2 [bandK M i] := by sorry

theorem grid_band (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) (B i : ℕ) :
    Billed (Extended (slotLibrary V N M d D)) (gridBand V N D B M F j i)
      (gridGates M i) (gridLedger M i) := by sorry

theorem grid_outer (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) (B : ℕ) :
    Billed (Extended (slotLibrary V N M d D)) (grid V N D B M F j)
      ((List.range (bandCount M)).map (gridGates M)).sum
      ((List.range (bandCount M)).flatMap (gridLedger M)) := by sorry

end Installed

theorem grid_ledger_le (M : ℕ) (s : List ℕ) :
    (s.flatMap (gridLedger M)).sum ≤ s.length*(4*M) := by sorry

theorem grid_gates_le (M : ℕ) (s : List ℕ) :
    (s.map (gridGates M)).sum ≤ s.length*(4*M*2+2) := by sorry

theorem Installed.grid_trace (h : Installed V lib N M D G R δ) (hf : G ≤ F)
    (hj : 0 < j) (hd : j ≤ d) (hD : d ≤ D) (B : ℕ) :
    (∃ l, Trace V lib N M d D (gridCost B M F) (max 1 ((M:ℝ)/D)*G)
      ⟨_,grid V N D B M F j⟩ l) ∧
    (grid V N D B M F j).length ≤ gridCost B M F * (1+R) := by sorry

theorem grid_cost_bound {t : ℕ} (hN : 4 ≤ N) (hM : 0 < M)
    (hc : bandCount M ≤ N^2) : gridCost 0 M (N^t) ≤ M*N^(t+4) := by sorry

theorem Installed.requested_grid {t : ℕ} (h : Installed V lib N M D G R δ)
    (hG : G ≤ N^t) (hM : (M:ℝ) ≤ Real.exp N) (hd : 0 < d) (hD : d ≤ D)
    (w a b : ℕ) :
    let v := requestedGrid V t (request N M d w D a b)
    (∃ l, Trace V lib N M d D (M*N^(t+4)) (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+4)) v l) ∧
      v.2.length ≤ M*N^(t+4)*(1+R) := by sorry

end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Chronology Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Flat input and output indices for the full stable sorting machine -/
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

variable {a b i d w : ℕ} {X Y : DataBank}

def rowAddress (w i j : ℕ) := w*i+j
def firstPort (a b i j : ℕ) := rowAddress (a+b) i j
def secondPort (a b i j : ℕ) := rowAddress (a+b) i (a+j)
def firstFree (m a b : ℕ) := (a+b)*m

theorem rowAddress_lt {j : ℕ} (hi : i < m) (hj : j < w) : rowAddress w i j < w*m := by sorry

theorem ports_ready (m a b : ℕ) :
    ReadyRows (firstFree m a b) a b m (firstPort a b) (secondPort a b) := by sorry

def outputPort (m w z : ℕ) (A : DataBank) (i : ℕ) :=
  if i < w*m then A (i/w) (i%w) else z

theorem outputPort_result {j : ℕ} (hi : i < m) (hj : j < w) (A : DataBank) (z : ℕ) :
    outputPort m w z A (rowAddress w i j) = A i j := by sorry

theorem outputPort_safe (h : Available (n+t) m w X) (hz : 0 < t) :
    Results n (w*m) t (outputPort m w n X) := by sorry

def visible (m a b : ℕ) := (packedSize a b m+1)*m

def sortedRows (m a b : ℕ) :=
  stableRows (firstFree m a b) m a b (firstPort a b) (secondPort a b)
def sortedOutputs (m a b : ℕ) :=
  outputPort m (packedSize a b m+1) (firstFree m a b)
    (stableBank (firstFree m a b) m a b (firstPort a b) (secondPort a b))

theorem sortedRows_safe (m a b : ℕ) :
    Live (firstFree m a b) (stableCost m a b) (sortedRows m a b) := by sorry

theorem sortedOutputs_safe (m a b : ℕ) :
    Results (firstFree m a b) (visible m a b) (stableCost m a b) (sortedOutputs m a b) := by sorry

def sortWidth (m a b : ℕ) := flatWidth (firstFree m a b) (visible m a b) (stableCost m a b)
def sortPhysical (m a b : ℕ) : Circuit (sortWidth m a b) :=
  emitFlat (sortedRows_safe m a b) (sortedOutputs_safe m a b)

theorem physical_sort_cost (m a b : ℕ) :
    visible m a b+1 ≤ (sortPhysical m a b).length ∧
    (sortPhysical m a b).length ≤ 12*stableCost m a b+(visible m a b+1) := by sorry

theorem physical_sort_bound (hm : 1 < m) (a b : ℕ) :
    let w := packedSize a b m+1
    (sortPhysical m a b).length ≤ 25 + m * (w+24*(1+11*w)*SmallValid.bits m^2) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Next Print Segment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A contiguous sublist of the actual jobs. The address function
uses only widths of smaller dyadic buckets and of earlier alphabets. -/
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
section
variable {l x y : List Site} {M j : ℕ}

structure Segment (l : List Site) (M j : ℕ) where
  left : List Site
  right : List Site
  positive : 0 < M
  split : l = left ++ perAlphabet M j ++ right

namespace Segment

def member (S : Segment l M j) (i r : ℕ) : {g // g ∈ l} :=
  ⟨spot M j i r, spot_occurs S.positive S.split i r⟩

def sites (S : Segment l M j) :=
  (List.range (bandCount M)).flatMap (fun i => (List.range (gridCopies M i)).map (S.member i))

theorem sites_val (S : Segment l M j) :
    S.sites.map Subtype.val = perAlphabet M j := by sorry

def get (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) (i r : ℕ) :=
  entry p n hl (S.member i r)

def one (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) (i : ℕ) :=
  (List.range (gridCopies M i)).map (S.get p n hl i)

def all (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) :=
  S.sites.map (entry p n hl)

theorem all_eq (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) :
    S.all p n hl = (List.range (bandCount M)).flatMap (S.one p n hl) := by sorry

theorem one_pos (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) (i : ℕ) :
    0 < (S.one p n hl i).length := by sorry

theorem all_pos (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) :
    0 < (S.all p n hl).length := by sorry

theorem get_active (S : Segment l M j) (p n : ℕ) (hl : l.Nodup) (i r : ℕ)
    (z : Fin (width p (bandK M i) j)) :
    ((S.get p n hl i r).e (.inl z)).val =
      footprint p S.left + beforeCopy p M j i r + z.val := by sorry

end Segment
end

/-- A lift with an explicitly computable displacement. The spectator
coordinates are unrestricted. -/
structure JobMap (n p m : ℕ) where
  shift : ℕ
  send : Job n p → Job m p
  capacity : ∀ u, (send u).K = u.K
  alphabet : ∀ u, (send u).j = u.j
  active : ∀ u (z : Fin (width p (send u).K (send u).j)), ∃ i : Fin (width p u.K u.j), i.val = z.val ∧ ((send u).e (.inl z)).val = shift + (u.e (.inl i)).val

def JobMap.same (n p : ℕ) : JobMap n p n :=
  ⟨0,id,fun _ => rfl,fun _ => rfl,fun _ z => ⟨z,rfl,(Nat.zero_add _).symm⟩⟩

section
variable {l : ℕ → List Site} {n p N D A M j i m : ℕ → ℕ} {V : ℕ → Σ n, Circuit n}

theorem Segment.one_uniform (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (hp : Fast p) (ha : Fast A) (hm : Fast M) (hj : Fast j) (hi : Fast i)
    (S : ∀ q, Segment (l q) (M q) (j q)) (hl : ∀ q, (l q).Nodup)
    (L : ∀ q, JobMap (span (p q) (n q) (l q)) (p q) (m q)) (hn : Fast m)
    (ht : Fast (fun q => (L q).shift))
    (hs : Fast (fun q => footprint (p q) (S q).left))
    (h : ∀ q, 0 < m q+A q) :
    Uniform parameters (fun q => m q+A q)
      (fun q => paddedProgram V (N q) (D q) (A q) (h q)
        (((S q).one (p q) (n q) (hl q) (i q)).map (L q).send)) := by sorry

theorem Segment.all_uniform (hv : Printed V) (hN : Fast N) (hD : Fast D)
    (hp : Fast p) (ha : Fast A) (hm : Fast M) (hj : Fast j)
    (S : ∀ q, Segment (l q) (M q) (j q)) (hl : ∀ q, (l q).Nodup)
    (L : ∀ q, JobMap (span (p q) (n q) (l q)) (p q) (m q)) (hn : Fast m)
    (ht : Fast (fun q => (L q).shift))
    (hs : Fast (fun q => footprint (p q) (S q).left))
    (h : ∀ q, 0 < m q+A q) :
    Uniform parameters (fun q => m q+A q)
      (fun q => paddedProgram V (N q) (D q) (A q) (h q)
        (((S q).all (p q) (n q) (hl q)).map (L q).send)) := by sorry

end
end Slot
end FourierSchur.InteractionLayerNext

end
end

-- Interaction Layer Voucher Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Serial composition of aligned routing, addressed query batches and
truncation of the digital pulse tables. Errors in a shared query are
charged once for the entire normalized vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerVoucher
open Model QueryPhysical QueryCapacity InteractionLayerShare
open InteractionLayerNext (Installed slotBits)
open SchurControl (store energy)
open SmallCycleControl (off off_injective)
open InteractionLayerPrice (Paid peak)
open QuerySegmentsBank (Bank reach_norm)
variable {V : ℕ → Σ n, Circuit n} {n m N D M d G R g W : ℕ} {X : Type} {δ ε : ℝ} {lib : Library}
  {u : X × Positive M → Space n} {v : X × Positive M → Space m}

theorem path (h : Path (slotBits N) D M d X u v g W ε) (hV : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D)
    (a : X → ℂ) (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid (book V N M d D G) (collect a u) (collect a v) (g + W*G) (W*G) (cap M G)
      (ε + W*(δ + roundoff (slotBits N) M d D)) := by sorry

end FourierSchur.InteractionLayerVoucher

end
end

-- Interaction Layer Next Slot Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bisection in the actual order of the capacity blocks. The sum over
    dynamic keys and all unused entries remains inside each job's fiber. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open Finset QueryKey QueryCutLevel QuerySegmentsStatic QuerySegmentsTemplate QueryCutLevelRows
open PrefixCoordinates (Sites)
open InteractionLayerRoute (table table_nodup table_mem split_sum)
open InteractionLayerEvolve (sweepFrame sweep_fibers cutFrame cutWidth cut_bound cut_mixture
  sweep_start sweep_end phase_stable fiber prior clocks Mixture fiberFrame)
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M d w : ℕ} {X : Type} {l : List Item}
  {rs : Layer (Sites M) d} {sizes : Finset ℕ}
  (p : ℕ) (e : Fin (2*M) ≃ Sites M)
  (hl : Level m rs) (hr : Cuts rs)
  (hsize : ∀ j ∈ sizes, 0 < j) (hj : ∀ r ∈ rs, r.1.I.card ∈ sizes)
  (hw : w ≤ D) (τ : X → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X → Bits n) (u : X → QueryFlow.Sector (sector e rs w))

theorem cut_basis (hd : l.Nodup) (ho : l.Perm (table M sizes))
    (s : Bool → ℝ) (z : Bits n) (v : QueryCapacityPack.Sector (Sites M) d) :
    realize p (cutWidth n M d) hd ho (cutFrame p s e rs m sizes z v) =
      ∑ x, v x • ket (rows₀ p (payload (InteractionLayerEvolve.cutBits p s e Prod.fst rs m
        (encode e rs m (x ∘ e)) x)) (InteractionLayerEvolve.cutTag e (encode e rs m (x ∘ e)) x z) l) := by sorry

include hl hr hsize hw ht in
theorem cut_hit {a : List Item} {g : Item} (hg : g ∈ table M sizes) (hn : g ∉ a) :
    let y (P : List Item) (x : X) :=
      sweepFrame p D (τ x) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)) P
    Hit p (cutWidth n M d) D (table M sizes) g (y a) (y (a ++ [g])) := by sorry

include hl hr hsize hj hw ht

theorem cuts (ho : l.Perm (table M sizes)) :
    let hd := ho.symm.nodup (table_nodup M sizes)
    let enc := realize p (cutWidth n M d) hd ho
    Runs D (tableJobs p (cutWidth n M d) hd)
      (fun x => enc (cutFrame p (clocks (τ x)) e rs m sizes (tag x) (QueryFlow.embed e _ (u x))))
      (fun x => enc (cutFrame p (clocks (τ x)) e rs m sizes (tag x)
        (QueryPrecision.evolution (hamiltonian rs) D (τ x) (QueryFlow.embed e _ (u x))))) := by sorry

theorem middle (ho : l.Perm (table M sizes)) (i : Fin 3) :
    let hd := ho.symm.nodup (table_nodup M sizes)
    let enc := realize p (cutWidth n M d) hd ho
    let v (x : X) := rotation (field rs) (-QuerySegments.sample i) (QueryFlow.embed e _ (u x))
    Runs D (tableJobs p (cutWidth n M d) hd)
      (fun x => enc (cutFrame p (clocks (-τ x)) e rs m sizes (tag x) (v x)))
      (fun x => enc (cutFrame p (clocks (-τ x)) e rs m sizes (tag x)
        (QueryPrecision.evolution (hamiltonian rs) D (-τ x) (v x)))) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rotation banks in execution order. Every branch may choose its own
    partition and clock while using the same physical gate list. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open QueryCapacity (Pulse zone)
open PrefixCoordinates (Sites)
open InteractionLayerEvolve (rects chosen rotStep rota partial_run rotation_run)
open InteractionLayerRoute (table table_nodup table_mem rotating total)
open InteractionLayerShare (guarded rotation_at)
open QuerySegmentsLayer (Full)

variable {M d : ℕ} {l : List Item} {X : Type}

theorem payload_at (u : InteractionLayerRoute.SlotBits p) (g : Item)
    (z : Controls p g.K × Tableaux.Word (g.K+g.K) g.j) (h : u g = BitCircuit.code z) :
    payload u g = code₀ z := by sorry

theorem turn_basis (hd : l.Nodup) (hr : l.Perm (table M {d}))
    {q : ℕ} (e : Fin (2*M) ≃ Sites M) (P Q : Fin q → Finset (Sites M))
    (τ : ℝ) (blank : Fin d) (tag : Bits n) (v : Full M d) :
    realize p n hd hr (rotating p τ e P Q blank tag v) =
      ∑ x, v x • ket (rows₀ p (payload (InteractionLayerRoute.fullBits p (fun _ => τ)
        (InteractionLayerEvolve.rotationKey e P Q) e blank (fun _ => false) x)) tag l) := by sorry

theorem turns (p : ℕ) (hr : l.Perm (table M {d})) (e : X → Fin (2*M) ≃ Sites M)
    (blank : Fin d) (τ : X → ℝ) (ht : ∀ x, |τ x| ≤ 1) (hD : 0 < D)
    {q w : X → ℕ} {c : X → Bool} {P Q : ∀ x, Fin (q x) → Finset (Sites M)}
    (h : ∀ x, Pulse (rects (P x) (Q x) d)) (he : ∀ x i, P x i ∪ Q x i ⊆ zone M (c x))
    (hw : ∀ x, w x ≤ D) (tag : X → Bits n)
    (v : X → Full M d)
    (hv : ∀ x U, guarded (w x) (e x) (P x) (Q x)
      (InteractionLayerEvolve.run Prod.fst (rects (P x) (Q x) d) D (τ x) U (v x))) :
    let hd := hr.symm.nodup (table_nodup M {d})
    let enc := realize p n hd hr
    Runs D (tableJobs p n hd)
      (fun x => enc (rotating p (τ x) (e x) (P x) (Q x) blank (tag x) (v x)))
      (fun x => enc (rotating p (τ x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (τ x) (v x)))) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Interaction Layer Next Slot Table Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! End-to-end bounds for the gate list in execution order. The padded
    program is precisely the one used by the uniform printer. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open QueryCapacity (requests)
open InteractionLayerRoute (table table_map)
open InteractionLayerShare (Positive collect)
open SmallCycleControl (registers)
variable {M N d R A : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}
  {sizes : Finset ℕ} {l : List Item}

theorem table_permutation (p n : ℕ) (hl : l.Nodup) (hr : l.Perm (table M sizes)) :
    ((tableJobs p n hl).map Job.tag).Perm (requests M sizes) := by sorry

theorem permuted_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {s : List (Job n (bits N))} (hp : (s.map Job.tag).Perm (requests M sizes))
    {x y : X → Space n} (hs : Runs D s x y) :
    correct A (program V N D A s) x y (accuracy (bits N) M d D δ) := by sorry

theorem table_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hl : l.Nodup) (hr : l.Perm (table M sizes))
    {x y : X → Space (span (bits N) n l)}
    (hs : Runs D (tableJobs (bits N) n hl) x y) :
    correct A (program V N D A (tableJobs (bits N) n hl)) x y (accuracy (bits N) M d D δ) := by sorry

def delivered (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G R A : ℕ)
    (δ : ℝ) (c : Circuit (n+A)) (x y : X → Space n) : Prop :=
  (∃ b, Trace V lib N M d D (max (n+A) (capBill M*(2+G))) (max 1 ((M:ℝ)/D)*G) ⟨n+A,c⟩ b) ∧
  c.length ≤ capBill M*(2+G*(1+R)) ∧
  correct A c x y (accuracy (bits N) M d D δ)

theorem padded_permuted (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {s : List (Job n (bits N))} (hp : (s.map Job.tag).Perm (requests M sizes))
    {x y : X → Space n} (hs : Runs D s x y) (hw : 0 < n+A) :
    delivered V lib N M d D G R A δ (paddedProgram V N D A hw s) x y := by sorry

theorem padded_table_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hl : l.Nodup) (hr : l.Perm (table M sizes))
    {x y : X → Space (span (bits N) n l)}
    (hs : Runs D (tableJobs (bits N) n hl) x y) (hw : 0 < span (bits N) n l+A) :
    delivered V lib N M d D G R A δ
      (paddedProgram V N D A hw (tableJobs (bits N) n hl)) x y := by sorry

theorem padded_shared_error (h : Installed V lib N M D G R δ) (hA : M*G ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hl : l.Nodup) (hr : l.Perm (table M sizes))
    {x y : X × Positive M → Space (span (bits N) n l)}
    (hs : Runs D (tableJobs (bits N) n hl) x y)
    (hw : 0 < registers M+span (bits N) n l+A) (a : X → ℂ) :
    delivered V lib N M d D G R A δ
      (paddedProgram V N D A hw ((tableJobs (bits N) n hl).map (Job.shift (registers M))))
      (collect a x) (collect a y) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end
