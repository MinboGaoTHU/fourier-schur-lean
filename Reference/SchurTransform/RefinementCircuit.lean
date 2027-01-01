import Reference.RowOperations.LastRow
import Reference.CircuitPrimitives.CapacityInput
import Reference.CircuitPrimitives.SmallAmplify
import Reference.CircuitPrimitives.CBuildPadding
import Reference.AlphabetCircuits.DensePair
import Reference.SchurTransform.LabelConversion
import Reference.RowOperations.RowsRealize
import Reference.Interactions.QueryCapacity
import Reference.SchurTransform.Padding
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.QueryCircuits.QueryKeyCost
import Reference.SchurTransform.MultisetShuffles
import Reference.Synthesis.EffectiveLibrary
import Reference.Uniformity.LetterEncoding
import Reference.RepresentationTheory.SchurEncoding
import Reference.Foundations.RegisterBlocks
import Mathlib.Data.Nat.Choose.Multinomial
import Reference.CircuitPrimitives.WidthSubset
import Reference.Interactions.PhaseLogBounds
import Reference.Interactions.PhaseLogarithm
import Reference.SchurTransform.TrimmingCost
import Reference.Fourier.CosetCircuits
import Reference.Hecke.InitialState
import Reference.RepresentationTheory.YoungClassification
import Reference.CircuitPrimitives.CountPhase

-- Refine Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Undoing the route while appending the next bits
The inverse extracts one low bit from each key, restores the order
expected by Lemma C.1, and reproduces its classical input. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RefineRoute
open RefineCode RefineBitStep RefineShift Model BitCircuit RoutingCircuit
open FisherParallel (Raw)
variable {n d h r : ℕ} {I : Type} [Encoding I]

abbrev State (n d h : ℕ) := Slice n d h × Bits n

def fee (n d h r : ℕ) := 3*r + RefineSort.cost n d h 1

variable (A : Label n d → Sites n d) (input : COneLaw.Lists n n → I)
    (hc : From (fun l => data l) (fun l => ((A l).letter,(A l).col)) r)
    (hi : From (saved (h:=h)) (fun x => input (blocks A x)) r)

include hc in
theorem forward (h : ℕ) :
    From (packed A input (h:=h)) RefineBitStep.next (fee n d h r) := by sorry

include hc hi in
theorem inverse : From (RefineBitStep.next (h:=h)) (packed A input) (fee n d h r) := by sorry

theorem step_mono {A : Label n d → Sites n d} {h a b : ℕ} {δ : ℝ}
    (hs : RefineBitStep.Step A h a δ) (hb : a ≤ b) : RefineBitStep.Step A h b δ := by sorry

include hc hi in
theorem one_step {δ : ℝ} {b : ℕ} (hprep : COne.Prepared input COneLaw.P
    (fun _ _ => true) δ b) :
    Step A h (stepPrice n d h b (fee n d h r) (width I)) δ := by sorry

open Polynomial
open RefineInput (cap cost cap_low cap_sort)

def tariff : Polynomial ℕ := 10000 * cost + COne.fee

theorem tariff_eval (n d L : ℕ) :
    n * Nat.clog 2 d * tariff.eval L =
      50000 * cap n d L + n * Nat.clog 2 d * COne.fee.eval L := by sorry

theorem cap_records {L : ℕ} (n : ℕ) (hd : 2 ≤ d) :
    n * (Nat.clog 2 d + 20*L + 20) ≤ cap n d L := by sorry

theorem width_list (n L : ℕ) : width (CBuildBase.RawInput n L) =
    n * (2*(L+2)+2*1) := by sorry

theorem width_saved {L : ℕ} (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L+1) :
    width (Data n d × Keys n h) ≤ cap n d L := by sorry

theorem cost_le {L : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L)
    (hh : h ≤ 4*L) :
    stepPrice n d h (n*COne.fee.eval L) (fee n d h (n * Nat.clog 2 d * cost.eval L))
      (width (CBuildBase.RawInput n L)) ≤ n * Nat.clog 2 d * tariff.eval L := by sorry

theorem actual {L : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L)
    (hh : h ≤ 4*L) :
    Step (sites (n:=n) (d:=d)) h (n * Nat.clog 2 d * tariff.eval L) (COne.epsilon n L) := by sorry

theorem reference {L : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L)
    (hh : h ≤ 4*L) :
    Step (consecutive (n:=n) (d:=d)) h (n * Nat.clog 2 d * tariff.eval L) (COne.epsilon n L) := by sorry

end FourierSchur.RefineRoute

/-! # Composing and reversing key preparations on coherent inputs -/
set_option autoImplicit false
open scoped Classical
namespace FourierSchur.RefineBridge
open RefineCode Model NandCompiler BitCircuit
variable {X : Type} [Fintype X] {m n d B : ℕ}

theorem full {x : X → Space n} {y : X → Space m} (h : Reach x y B) :
    ∃ hm : m ≤ n+B, ∃ c : Circuit (n+B), c.length ≤ B ∧ ∀ ψ : X → ℂ,
      run c (clean n B (∑ i, ψ i • x i)) = ReachPad hm (∑ i, ψ i • y i) := by sorry

theorem finish {x y : Label n d → Space m}
    (h₁ : Reach source x B) (h₂ : Reach target y B) (δ : ℝ)
    (he : ∀ ψ : Label n d → ℂ,
      ‖(∑ l, ψ l • x l) - (∑ l, ψ l • y l)‖ ≤ δ * ‖WithLp.toLp 2 ψ‖) :
    Prepared n d (2*B) δ := by sorry

theorem weaken {a b : ℕ} {δ ε : ℝ} (h : Prepared n d a δ)
    (hab : a ≤ b) (he : δ ≤ ε) : Prepared n d b ε := by sorry

end FourierSchur.RefineBridge

end
end

-- Small Batch Fork
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Realize a pair of reversible XOR outputs while reusing one scratch area. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section
namespace FourierSchur.SmallBatch
open Model BitCircuit NandCompiler
variable {A B C : Type} [Encoding A] [Encoding B] [Encoding C]
  {t u G H : ℕ} {f : A → B} {g : A → C}

theorem Realizes.fork (hf : Realizes f t G) (hg : Realizes g u H) :
    Realizes (fun x => (f x,g x)) (max t u) (G+H) := by sorry

end FourierSchur.SmallBatch

end
end

-- Small Column Pull
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Compute a table in spare wires, prepare a quantum address,
then uncompute the table without disturbing the address. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.SmallColumn
open Model Control NandCompiler GridFlagAux BitCircuit ShuffleLift SmallBatch COneCost
open scoped Classical
variable {m n b w t G : ℕ} {A B X : Type} [Encoding A] [Encoding B]

theorem load (m : ℕ) {g : A → B} (hg : Realizes g w G) :
    ∃ c : Circuit (width A+m+(width B+w)), c.length ≤ G ∧
    ∀ (x : A) (y : Bits m),
      run c (ket (join (join (code x) y) (zeros (width B+w)))) =
        ket (join (join (code x) y) (join (code (g x)) (zeros w))) := by sorry

theorem pull (a : X → A) {g : A → B} (hg : Realizes g t G)
    (f : X → Bits m → ℂ) (c : Circuit (width B+m+w))
    (hc : Column (fun j => g (a j)) f w c) :
    ∃ C : Circuit (width A+m+(width B+max t w)),
      C.length ≤ 2*G+c.length ∧ Column a f (width B+max t w) C := by sorry

end FourierSchur.SmallColumn

end
end

-- Small Batch Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The physical inputs include arbitrary binary strings. Validity
tests read the intended wires independent of the function-space encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.SmallBatch
open BitCircuit Model NandCompiler SmallReflection SmallLayer
open scoped Classical
variable {A : Type} [Encoding A] {G H t u n m k : ℕ} {f : A → Bool}

theorem Realizes.weaken (hf : Realizes f t G) (ht : t ≤ u) (hg : G ≤ H) :
    Realizes f u H := by sorry

def physical (n : ℕ) (i : Fin n) : Fin (width (Bits n)) :=
  loc (Fin n) (width Bool) (i,0)

theorem physical_bit (x : Bits n) (i : Fin n) : code x (physical n i) = x i := by sorry

theorem Realizes.read (hf : Realizes f t G) (a : Wires (width A) n)
    {g : Bits n → Bool} (e : ∀ z : Bits n, ∃ x, z ∘ a = code x ∧ f x = g z) :
    Realizes g t G := by sorry

theorem Realizes.select {p : Bits n → Bool} (hp : Realizes p t G) (a : Wires n m) :
    Realizes (fun x : Bits m => p (x ∘ a)) t G := by sorry

def room (t u : ℕ) := 2 + (max t u + 64)
def price (G H : ℕ) := 4 * max G H + 769

theorem Realizes.conj {g : A → Bool} (hf : Realizes f t G) (hg : Realizes g u H) :
    Realizes (fun x => f x && g x) (room t u) (price G H) := by sorry

theorem word_iff {I : Type} (r : I → Bits n) (z : Bits n) :
    isWord r z = true ↔ ∃ i, r i = z := by sorry

theorem label_test (hk : 0 < k) :
    ∃ t G, t ≤ 4000000000 * (k + SmallValid.blocks k) ∧
      G ≤ 2000000000000 * SmallValid.blocks k ^ 2 * (k + SmallValid.blocks k) ∧
      Realizes (isWord (code ∘ (SmallValid.label (k:=k)))) t G := by sorry

end FourierSchur.SmallBatch

end
end

-- Small Layer Overlap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Projecting the binary register onto its clean word implements
the induction step with the amplification angle and the correct phase. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallFourier SmallYoung SmallCycleControl Model Control BitCircuit
open SmallValid (label Label)
open SmallReflection NandCompiler GridFlagAux ShuffleLift SmallErase
open scoped Classical InnerProductSpace
variable {n N k t : ℕ}

theorem transpose (b : Bits t) (x : Space n) (j : Bits n) :
    split (flat t n) (tagged b x) j = x j • ket b := by sorry

theorem block (c : Circuit t) (a b : Bits t) (x : Space n) :
    split (turn (flat t n)) (run (place (flat t n) c) (tagged a x)) b =
      run c (ket a) b • x := by sorry

theorem inner_tag (z : Space (t+n)) (x : Space n) (b : Bits t) :
    ⟪tagged b x,z⟫_ℂ = ⟪x,split (turn (flat t n)) z b⟫_ℂ := by sorry

def goal (k : ℕ) : Vec (k+1) →ₗᵢ[ℂ] Space (wires k) :=
  (slot (turn (flat (registers k) (after k))) (blank k)).comp (fourier (k+1))

def destination (L : FourierLabel (k+1)) : Bits (wires k) :=
  pack (turn (flat (registers k) (after k))) (blank k) (code (label L))

theorem goal_range (h : wires k ≤ N) :
    Range (fun x => ReachPad h (goal k x)) (isWord (extend h ∘ destination)) := by sorry

def erase (k : ℕ) : Circuit (wires k) :=
  place (flat (registers k) (after k)) (digit (bits k))

theorem erase_cost (k : ℕ) : (erase k).length ≤ 1+(bits k ^ 2 + bits k) := by sorry

theorem collapse (x : Vec (k+1)) :
    ∑ d, input (prepare x d) = fourier (k+1) x := by sorry

theorem overlap (v x : Vec (k+1)) :
    ⟪goal k v,run (erase k) (joint (prepare x))⟫_ℂ =
      (Real.sin (GridAmplification.angle (rounds (bits k))) : ℂ) * ⟪v,x⟫_ℂ := by sorry

end FourierSchur.SmallLayer

end
end

-- TM Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A polynomial-time printer for each occurrence of a target gate -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.TMEmit
open Model Generation Library TMIndex TMNet TMList TMStage EffectiveLibraryBits
open SKCompiler SKInput TMPiece
variable {n k : ℕ} {G : Alphabet} {B : SKCompiler.Data G}

def single (hc : Closed G) (Y : Access) (T : Books B) (z : Args × Piece) : Tape :=
  let x := z.2
  TMPlace.emit Y x.k (z.1.1,x.a,x.b,z.1.2.1,
    TMPart.word hc Y (T.table x.k x.valid) (z.1.2.2,x.nums))

def branch (hc : Closed G) (Y : Access) (T : Books B) (hk : k=1 ∨ k=2)
    (f : Piece → Input k) (z : Args × Piece) : Tape :=
  TMPlace.emit Y k (z.1.1,z.2.a,z.2.b,z.1.2.1,
    TMPart.word hc Y (T.table k hk) (z.1.2.2,f z.2))

theorem branch_fast (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : Supplied G Y) (T : Books B) (hk : k=1 ∨ k=2) {f : Piece → Input k} (hf : Fast f) :
    Fast (branch hc Y T hk f) := by sorry

theorem single_fast (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : Supplied G Y) (T : Books B) :
    Fast (single hc Y T) := by sorry

theorem emit_eq (hc : Closed G) (Y : Access) (T : Books B) (s : Slot n) (N p : ℕ) :
    single hc Y T ((n,u p,u (Nat.log 2 N)),piece (Nat.log 2 N) s) =
    (SKComplete.item B Y N s).flatMap (TMPlace.print Y p) := by sorry

def many (hc : Closed G) (Y : Access) (T : Books B) (z : Args × Rows Piece) :=
  z.2.vals.flatMap (fun x => single hc Y T (z.1,x))

theorem many_fast (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : Supplied G Y) (T : Books B) :
    Fast (many hc Y T) := by sorry

theorem many_eq (hc : Closed G) (Y : Access) (T : Books B) (L : List (Slot n)) (N p : ℕ) :
    many hc Y T ((n,u p,u (Nat.log 2 N)),⟨L.map (piece (Nat.log 2 N))⟩) =
    (L.flatMap (SKComplete.item B Y N)).flatMap (TMPlace.print Y p) := by sorry

end FourierSchur.TMEmit

end
end

-- A2 TM Eval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Uniform Turing evaluation of dyadic polynomial approximants

Work in exact fractions and round only the final output.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary Polynomial Finset

variable {α : Type} [Data α] {f g : α → ℝ} {z : α → ℤ}
variable {n d p R : α → ℕ} {P : α → ℝ[X]}

theorem Exact.le (hf : Exact f) (hg : Exact g) :
    Fast (fun a => decide (f a ≤ g a)) := by sorry

theorem Exact.abs (hf : Exact f) : Exact (fun a => |f a|) := by sorry

theorem Coeffs.value (hP : Coeffs P) (hn : Small n)
    (hd : ∀ a, (P a).natDegree < n a) (hf : Exact f) :
    Exact (fun a => (P a).eval (f a)) := by sorry

def dyad (d : ℕ) (z : ℤ) : ℝ := (z:ℝ)/2^d

def quantize (p : ℕ) (x : ℝ) : ℤ := ⌊x * 2^(p+1)⌋

theorem exact_dyad (hd : Small d) (hz : Fast z) :
    Exact (fun a => dyad (d a) (z a)) := by sorry

theorem Exact.quantize (hf : Exact f) (hp : Small p) :
    Fast (fun a => A2TM.quantize (p a) (f a)) := by sorry

theorem quantize_error (p : ℕ) {x y : ℝ} (h : |x-y| ≤ ((2:ℝ)^(p+1))⁻¹) :
    |dyad (p+1) (quantize p x) - y| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem choose {β : Type} [Data β] {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Fast (fun a => decide (p a))) (hf : Fast f) (hg : Fast g) :
    Fast (fun a => if p a then f a else g a) := by sorry

def window (d p R : ℕ) (P : ℝ[X]) (z : ℤ) : ℤ :=
  if |dyad d z| ≤ R then quantize p (P.eval (dyad d z)) else 0

theorem Coeffs.window (hP : Coeffs P) (hn : Small n)
    (h : ∀ a, (P a).natDegree < n a)
    (hd : Small d) (hp : Small p) (hR : Small R) (hz : Fast z) :
    Fast (fun a => A2TM.window (d a) (p a) (R a) (P a) (z a)) := by sorry

theorem window_error (d p R : ℕ) (P : ℝ[X]) (z : ℤ) (f : ℝ → ℝ)
    (he : ∀ x : ℝ, |x| ≤ R → |P.eval x - f x| ≤ ((2:ℝ)^(p+1))⁻¹) :
    (|dyad d z| ≤ R →
      |dyad (p+1) (window d p R P z) - f (dyad d z)| ≤ ((2:ℝ)^p)⁻¹) ∧
    (¬ |dyad d z| ≤ R → window d p R P z = 0) := by sorry

def logarithmic (d p : ℕ) (z : ℤ) : ℤ :=
  if 0 < z then quantize p ((A2TMLog.logPoly p d (Nat.log 2 z.natAbs)).eval (dyad d z)) else 0

theorem fast_logarithmic (hd : Small d) (hp : Small p) (hz : Fast z) :
    Fast (fun a => logarithmic (d a) (p a) (z a)) := by sorry

theorem log_accuracy (d p : ℕ) (z : ℤ) :
    (0 < dyad d z →
      |dyad (p+1) (logarithmic d p z) - Real.log (dyad d z)| ≤ ((2:ℝ)^p)⁻¹) ∧
    (dyad d z ≤ 0 → logarithmic d p z = 0) := by sorry

end FourierSchur.A2TM

end
end

-- A2 TM Horner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2 and E.3. Uniform generation of all Horner constants in Algorithm 8.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.A2TMHorner
open A2TM EffectiveLibraryBits EffectiveLibraryBinary TMList
open ShearGatesWords ShearGatesNumbers ShearGatesTaylor ShearGatesHorner

variable {α : Type} [Data α] {κ j d : α → ℕ}

theorem rounded {f : α → ℝ} (hf : Exact f) : Fast (fun a => round (f a)) := by sorry

theorem coefficients (hk : Small κ) (hj : Small j) :
    Fast (fun a => coeff (κ a) (j a)) := by sorry

theorem depth_small (hk : Small κ) : Small (fun a => depth (κ a)) := by sorry

def word (κ d j : ℕ) := coeff κ j * 2^(d*(depth κ-j))

def words (κ d : ℕ) := Rows.mk ((List.range (depth κ)).map (word κ d))

theorem print (hk : Small κ) (hd : Small d) : Fast (fun a => words (κ a) (d a)) := by sorry

theorem machine : Fast (fun t : Ix × Ix => words t.1.val t.2.val) := by sorry

theorem step (κ d m j : ℕ) (h : m+1+j = depth κ) :
    lookup (words κ d) j = coeff κ j * 2^(d*(m+1)) := by sorry

def replay {n : ℕ} (t : Rows ℤ) (X : ZPair n) : ℕ → ℕ → ZPair n
  | 0, _ => 0
  | m+1, j => constant n (lookup t j) + zmul (timesI X) (replay t X m (j+1))

theorem replay_eq {n : ℕ} (κ d : ℕ) (X : ZPair n) (m j : ℕ) (h : m+j = depth κ) :
    replay (words κ d) X m j = horner κ d X m j := by sorry

end FourierSchur.A2TMHorner

end
end

-- Interaction Layer Ledger Chunks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit addresses for all sibling masks. Each comb row uses the
same shift and parity tests at every length where that depth occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open Finset TwistTree TwistSites PrefixCoordinates QueryCapacity

variable {k n e : ℕ} {b : Bool} {xs : List (Site (Sites k))}

def has (xs : List (Site (Sites k))) (i : ℕ) (a : Sites k) : Prop :=
  ∃ h : i < xs.length, a ∈ xs[i].support

theorem first (x : Site (Sites k)) (a : Sites k) :
    has (x :: xs) 0 a ↔ a ∈ x.support := by sorry

theorem later (x : Site (Sites k)) (i : ℕ) (a : Sites k) :
    has (x :: xs) (i+1) a ↔ has xs i a := by sorry

theorem pair_has (b : Bool) (xs : List (Site (Sites k))) (i : ℕ) (a : Sites k) :
    has (pairSites b xs) i a ↔ has xs (2*i) a ∨ has xs (2*i+1) a := by sorry

theorem row_info (b : Bool) (xs : List (Site (Sites k))) :
    (shape b xs).n = xs.length/2 ∧ (shape b xs).b = b ∧
      ∀ i : Fin (shape b xs).n, ∀ a : Sites k,
        (a ∈ (shape b xs).A i ↔ has xs (2*i.val) a) ∧
        (a ∈ (shape b xs).B i ↔ has xs (2*i.val+1) a) := by sorry

def Chunks (b : Bool) (xs : List (Site (Sites k))) (e : ℕ) :=
  (∀ i, i < xs.length ↔ i * 2^e < k) ∧
  (∀ i a, has xs i a ↔ a.1 = b ∧ a.2.val / 2^e = i)

theorem chunks_word (k : ℕ) (b : Bool) : Chunks b ((word k b).map Site.leaf) 0 := by sorry

theorem Chunks.next (h : Chunks b xs e) : Chunks b (pairSites b xs) (e+1) := by sorry

def Dyadic (r : Row (Sites k)) (e : ℕ) :=
  (∀ i, i < r.n ↔ (2*i+1)*2^e < k) ∧
    ∀ (i : Fin r.n) (a : Sites k),
      (a ∈ r.A i ↔ a.1 = r.b ∧ a.2.val / 2^e = 2*i.val) ∧
      (a ∈ r.B i ↔ a.1 = r.b ∧ a.2.val / 2^e = 2*i.val+1)

theorem Chunks.dyadic (h : Chunks b xs e) : Dyadic (shape b xs) e := by sorry

theorem levels (h : Chunks b xs e) (n : ℕ) :
    ∀ r ∈ balance b xs n, ∃ l < e+n, Dyadic r l := by sorry

theorem dyadic {r : Row (Sites k)} (h : r ∈ rotations k) :
    ∃ l < Nat.clog 2 k, Dyadic r l := by sorry

theorem Dyadic.address {r : Row (Sites k)} (h : Dyadic r e)
    (hl : r.n ≤ 2^n) (a : Sites k) (ha : ∃ i, a ∈ r.A i ∪ r.B i) :
    (QueryRotation.label hl (fun i => r.A i ∪ r.B i) a).val = a.2.val / 2^(e+1) := by sorry

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Query Cut Level Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The ordered balanced tree agrees with integer bisection -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace FourierSchur.QueryCutLevel
open Finset TwistSites QueryKey
variable {S : Type*} [DecidableEq S] {d k m : ℕ} {I J : Finset (Fin d)}

def region (d lo hi : ℕ) :=
  univ.filter (fun j : Fin d => lo ≤ j.val ∧ j.val < hi)

theorem mem_region (lo hi : ℕ) (j : Fin d) :
    j ∈ region d lo hi ↔ lo ≤ j.val ∧ j.val < hi := by sorry

theorem region_card {lo hi : ℕ} (h : hi ≤ d) : (region d lo hi).card = hi-lo := by sorry

theorem interval_card (k : ℕ) (j : Fin d) :
    (interval k j).card = (window k j).2 - (window k j).1 := by sorry

theorem window_lo {i j : Fin d} (h : interval k j = interval k i) :
    (window k i).1 ≤ (window k j).1 := by sorry

theorem window_eq {i j : Fin d} (h : interval k j = interval k i) :
    window k j = window k i := by sorry

end FourierSchur.QueryCutLevel

end

-- Query Segments Width Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Width on the occupied defining and dual subwords -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QuerySegmentsWidth
open Finset QueryFlow PrefixCoordinates WordCasimir QueryCut
open QuerySegmentsParents QueryCapacity BlockWidth

variable {k d w : ℕ} {A : Finset (Sites k)}

theorem solid_card (ha : Solid Prod.fst A) : A.card ≤ k := by sorry

theorem zone_card (k : ℕ) (b : Bool) : (zone k b).card = k := by sorry

theorem free_bound (v : V k d) (s : Finset (Fin k)) (hs : s.card ≤ w) :
    Bound s w v := by sorry

theorem sector_all (e : Fin (2*k) ≃ Sites k) (T : Submodule ℂ (V (2*k) d))
    (hT : ∀ v, v ∈ T) (u : MixedConnection.Space (Sites k) (Fin d)) :
    ∃ z : Sector T, embed e T z = u := by sorry

theorem parent_card {ι : Type} [Fintype ι] (B C : ι → Finset (Sites k))
    (e : Fin (2*k) ≃ Sites k) (hh : ∀ i, Solid Prod.fst (B i) ∧ Solid Prod.fst (C i))
    (j : Parent B C) : (blocks B C e j).card ≤ k := by sorry

end FourierSchur.QuerySegmentsWidth

end
end

-- Query Cut Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. A single static schedule for the whole two-group family -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCutSchedule
open Finset PrefixCoordinates TwistTree
open QueryCapacity (Rect Row Wire plan plan_length template zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (Row (Sites k))) (rows : List (List (Rect (Sites k) (Fin d) × Finset (Fin d)))),
      rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by sorry

end FourierSchur.QueryCutSchedule

end
end

-- Rect Create
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Preparation of the full rectangular call

The source permutation-picture label is converted to a copy of Q, coherent
metadata and the rectangular Fourier-register label. The inverse conversion
only reads the stored Q and the active prefix of the completed tableau.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.RectCreate
open RectRegisters RectWire NandCompiler
variable {N d v : ℕ}

theorem reach (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    Reach (fun i : Item N d v => ket i.input)
      (fun i => ket (join i.tag i.first)) (fee N d v) := by sorry

end FourierSchur.RectCreate

end
end

-- Hodge Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Coherent Hodge circuit at all live sizes simultaneously

The two approximate stages each have error at most δ/2 in the full
direct sum, irrespective of the number of sectors. The intervening
complement is exact. All costs include cleanup and additional wires.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeCircuit
open Model NandCompiler BitCircuit HodgeData HodgeLift
variable {N d v : ℕ}

theorem central (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    Reach (mix (leftSorted (N:=N) (d:=d) (v:=v)) leftCoeff)
      (mix rightSorted rightCoeff) (HodgeMiddle.cost N d v) := by sorry

theorem port_bound (hd : d ≤ N) (hv : v ≤ N) :
    HodgePort.cost N d v ≤ 50000 * overhead N := by sorry

theorem parity_bound (N : ℕ) :
    HodgeParity.cost N ≤ 100000000 * overhead N := by sorry

theorem route_bound (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) (δ : ℝ) :
    spreadBill N d v δ ≤
      21000000000000 * overhead N + SchurFront.cosetBill N (v+N) δ := by sorry

theorem overall_bound (hN : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) (δ : ℝ) :
    HodgePort.cost N d v + spreadBill N d v (δ/2) + HodgeMiddle.cost N d v +
      spreadBill N d v (δ/2) + HodgePort.cost N d v ≤ cost N d v δ := by sorry

theorem implement (N d v : ℕ) (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (source (N:=N) (v:=v) hd) (target hd) (cost N d v δ) δ := by sorry

end FourierSchur.HodgeCircuit

end
end

-- Cut Insert Gram
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pulling a weighted column Gram matrix through bottom-row insertion. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

open CutRatioUnique

theorem sum_match {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → ℂ) (g : Y → ℂ) (R : X → Y → Prop)
    (hx : ∀ x, f x ≠ 0 → ∃ y, R x y)
    (hy : ∀ y, g y ≠ 0 → ∃ x, R x y)
    (hx' : ∀ x y y', R x y → R x y' → y = y')
    (hy' : ∀ y x x', R x y → R x' y → x = x')
    (he : ∀ x y, R x y → f x = g y) :
    ∑ x, f x = ∑ y, g y := by sorry

variable {p q : Labels k (r+d+1)} {a a' : Labels m (r+d)}
    {e e' : Bool → Fin m → Fin k}

theorem gram_expand {X Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y X ℂ)
    (G : Y → ℂ) (p q : X) :
    (Aᴴ * Matrix.diagonal G * A) p q = ∑ y, star (A y p) * G y * A y q := by sorry

theorem V_of_A_aligned {A : Family r d} {y : Residual k r (d+1)}
    (h : V_of_A k r d A y p ≠ 0) : Aligned p y := by sorry

theorem V_of_A_short {A : Family r d} {y : Residual k r (d+1)}
    (ha : Deletes (r+d) p a e) (h : V_of_A k r d A y p ≠ 0) :
    ∃ z : Residual m r d, Inserts p y a z := by sorry

theorem lift_columns (ht : 1 < t) (A : Family r d)
    (hs : ∀ a z, A m z a ≠ 0 → Interlaces a z)
    (ha : Deletes (r+d) p a e) (ha' : Deletes (r+d) q a' e')
    (h : pattern p = pattern q)
    (G : Residual k r (d+1) → ℂ) (H : Residual m r d → ℂ)
    (he : ∀ y z, Inserts p y a z → G y = H z) :
    ((V_of_A k r d A)ᴴ * Matrix.diagonal G * V_of_A k r d A) p q =
      ((A m)ᴴ * Matrix.diagonal H * A m) a a' := by sorry

theorem gram_off (h : pattern p ≠ pattern q) (G : Residual k r (d+1) → ℂ) (A : Family r d) :
    (∑ y, star (V_of_A k r d A y p) * G y * V_of_A k r d A y q) = 0 := by sorry

theorem lift_gram (ht : 1 < t) (A : Family r d)
    (hs : ∀ a z, A m z a ≠ 0 → Interlaces a z)
    (ha : Deletes (r+d) p a e)
    (G : Residual k r (d+1) → ℂ) (H : Residual m r d → ℂ)
    (he : ∀ y z, Inserts p y a z → G y = H z)
    (D : Labels m (r+d) → ℂ)
    (hd : (A m)ᴴ * Matrix.diagonal H * A m = Matrix.diagonal D) :
    ((V_of_A k r d A)ᴴ * Matrix.diagonal G * V_of_A k r d A) p q =
    if p = q then D a else 0 := by sorry

end FourierSchur.CutInsert

end
end

-- Append Route Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.2. A flat encoding of the residual and the recorded lower rows

Zero denotes an unused slot. Positive codes store one plus the original
letter, or one plus the residual row offset by the alphabet cut. The
lower-row register is sparse in the original clock of the full tableau.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.AppendRoute
open HeckeEncoding HeckeSplit CutRatioDelete CutInsert
variable {k m r c d M : ℕ}

abbrev Digit (M : ℕ) := Fin (2*M+1)
abbrev Reg (M : ℕ) := Fin M → Digit M

def digit (M x : ℕ) : Digit M := if h : x ≤ 2*M then ⟨x,Nat.lt_succ_of_le h⟩ else 0

theorem digit_val {x : ℕ} (h : x ≤ 2*M) : (digit M x).val = x := by sorry

def value (y : Residual k r c) (b : Bool) (i : Fin k) : ℕ :=
  Sum.elim Fin.val (r+·) (flat y b i)

theorem value_lt (y : Residual k r c) (b : Bool) (i : Fin k) :
    value y b i < r+c := by sorry

def stream (M : ℕ) (y : Residual k r c) (b : Bool) : Reg M :=
  fun i => if h : i.val < k then digit M (value y b ⟨i.val,h⟩ + 1) else 0

def sparse (M u : ℕ) (p : Labels k c) (b : Bool) : Reg M :=
  fun i => if h : i.val < k then
    if u ≤ row p b ⟨i.val,h⟩ then digit M (row p b ⟨i.val,h⟩ + 1) else 0
  else 0

def residual (M : ℕ) (y : Residual k r c) : Reg M × Reg M :=
  (stream M y false, stream M y true)

def lower (M u : ℕ) (p : Labels k c) : Reg M × Reg M :=
  (sparse M u p false, sparse M u p true)

theorem stream_at (y : Residual k r c) (b : Bool) (hk : k ≤ M) (hc : r+c ≤ 2*M)
    (i : Fin k) :
    (stream M y b (Fin.castLE hk i)).val = value y b i + 1 := by sorry

theorem sparse_at (p : Labels k c) (u : ℕ) (b : Bool) (hk : k ≤ M) (hc : c ≤ 2*M)
    (i : Fin k) :
    (sparse M u p b (Fin.castLE hk i)).val = if u ≤ row p b i then row p b i + 1 else 0 := by sorry

end FourierSchur.AppendRoute

end
end

-- Cut Law Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appending one row in the threshold split -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Matrix
open HeckeEncoding (Labels)
open HeckeFactor (U U_spec)
open HeckeSplit (Residual)
open AlphabetMask (low)
open RowCut (Words filters)
open CutInsert (V trim)
open CutRatioSmall (small)
variable {k r d Δ M : ℕ} {t : ℝ}

/-- The conditional output law with the two prescribed sets of bottom
positions fixed. The retained paths can be shorter than the input. -/
def Trimmed (k r d : ℕ) (t : ℝ) : Prop :=
  ∀ p : Labels k (r+d+1), ∃ (m : ℕ) (x : Labels m (r+d)),
    ∀ f b i, i < d → input (trim f b p) b x (r+i) = input f b p (r+i) ∧
      ∀ (g : ℕ → ℝ) (u : Labels k (r+d+1)),
      ((V k r d t)ᴴ * Matrix.diagonal (fun z : Residual k r (d+1) => (g (output f b z i):ℂ)) * V k r d t) p u =
        if p = u then (expect (t⁻¹^2) d (fun l => g (l i)) r
          (input (trim f b p) b x) : ℂ) else 0

set_option maxHeartbeats 800000 in
theorem v_bound (ht : 1 < t) (hV : (V k r d t)ᴴ * V k r d t = 1)
    (hT : Trimmed k r d t) (f : ℕ) (b : Bool) {i : ℕ} (hi : Δ ≤ i) (hid : i ≤ d) :
    Bound (V k r d t) (left k r d f b i) (right k r d f b i) (tail t r Δ) := by sorry

theorem matched_comparison (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M) (hV : (V k r d t)ᴴ * V k r d t = 1)
    (hT : Trimmed k r d t) :
    RowCut.Comparison (t⁻¹^2) Δ r (count k d) (4*M+4*M*M)
      (act (U (low r (d+1)) k t)) (act (V k r d t)) := by sorry

/-- Explicit polynomial factors for a single step and the whole row cut. -/
def cost (M : ℕ) : ℕ := 2*((M+1)*(2*(2*M+1)))*(2*M+1)+4*(4*M+4*M*M)

def scale (t : ℝ) (Δ : ℕ) : ℝ := (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)

theorem scale_nonneg (ht : 1 < t) (Δ : ℕ) : 0 ≤ scale t Δ := by sorry

theorem step_bound (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M) (hV : (V k r d t)ᴴ * V k r d t = 1)
    (hT : Trimmed k r d t) :
    ‖act (U (low r (d+1)) k t) - act (V k r d t)‖ ≤ (cost M:ℝ) * scale t Δ := by sorry

end FourierSchur.CutLaw

end
end

-- Init Packing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Algorithm 5.3. Encoding the flag and the two words on the full output space

Inactive slots contain pairwise distinct letters beyond the real alphabet.
These are fixed points of the extended permutation, so the test at capacity
M detects exactly the collisions in the live prefix.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitPacking
open Tableaux Model NandCompiler InitLayout Matrix
open BitCircuit (code)
open GateBounds (load)

variable {k M d : ℕ}

abbrev Sample (M d : ℕ) := Σ z : Index M, Word z.1.val d
abbrev Out (M d : ℕ) := Σ i : Fin (M+1), InitFlag.Register i.val d
abbrev Tail (M d : ℕ) := Word M (d+M) × Word M (d+M) × Bool × CosetRoute.V M
abbrev Output (M d : ℕ) := Fin (M+1) × Tail M d
abbrev Wide (M d : ℕ) := Data M × Word M (d+M)

def padded (z : Sample M d) : Wide M d :=
  (data z.1,CosetPad.pad (Nat.le_of_lt_succ z.1.1.isLt) z.2)

def words (h : k ≤ M) : InitFlag.Register k d → Tail M d
  | Sum.inl (y,x) => (CosetPad.pad h y,CosetPad.pad h x,false,fun _ => 0)
  | Sum.inr (g,y,x) => (CosetPad.pad h y,CosetPad.pad h x,true,
      CosetCode.images (CosetPad.perm h g))

def frame (v : Out M d) : Output M d :=
  (v.1,words (Nat.le_of_lt_succ v.1.isLt) v.2)

def addr (z : Sample M d) : Out M d := ⟨z.1.1,InitFlag.label z.1.2 z.2⟩

theorem words_injective (h : k ≤ M) : Function.Injective (words (d:=d) h) := by sorry

theorem frame_injective : Function.Injective (@frame M d) := by sorry

def enc (M d : ℕ) : Out M d ↪ Bits (BitCircuit.width (Output M d)) :=
  ⟨fun v => code (frame v),fun _ _ he => frame_injective (BitCircuit.Encoding.inj he)⟩

theorem collision (h : k ≤ M) (x : Word k d) :
    Function.Injective (CosetPad.pad h x) ↔ Function.Injective x := by sorry

theorem entry (z : Index M) (v : Out M d) :
    InitCoherent.start M d v z =
      ∑ x : Word z.1.val d, if addr ⟨z,x⟩ = v then InitFlag.amplitude z.1.val d else 0 := by sorry

abbrev state (M d : ℕ) := Space (BitCircuit.width (Output M d))

def signal (d : ℕ) (x : Input M) : state M d :=
  load (enc M d) ((InitCoherent.start M d) *ᵥ x.val)

def desired (d : ℕ) (x : Input M) : state M d :=
  load (enc M d) ((InitCoherent.target M d) *ᵥ x.val)

theorem expansion (d : ℕ) (x : Input M) :
    signal d x =
      ∑ z : Index M, x.val z • ∑ y : Word z.1.val d,
        InitFlag.amplitude z.1.val d • ket (code (frame (addr ⟨z,y⟩))) := by sorry

theorem difference (d : ℕ) (x : Input M) :
    signal d x - desired d x =
      load (enc M d) ((InitCoherent.start M d - InitCoherent.target M d) *ᵥ x.val) := by sorry

theorem error (hd : 0 < d) (hm : M ≤ d) (x : Input M) :
    ‖signal d x - desired d x‖ ≤ 2*(M:ℝ)/Real.sqrt d := by sorry

end FourierSchur.InitPacking

end
end

-- Query Rotation Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The two-pole model of an entire chronological comb round -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.QueryRotation
open Finset QueryCapacity WordCasimir TransportNorm TransportLevel PrefixCoordinates
open MixedConnection ConnectionCommute
variable {d k K : ℕ} {h D : ℝ}

theorem round (e : Fin K ≃ Sites k) (hD : 0 < D)
    {fs : List (HilbertConnection.Op (Space (Sites k) (Fin d)))}
    (hr : Round univ h fs) :
    ∃ (b : Bool) (H : Fin (Nat.clog 2 k+1) → Op (V K d)),
      (∀ j, Fixed ((zone k b).map e.symm.toEmbedding) (Prod.fst ∘ e) (D:ℂ)⁻¹ (H j)) ∧
      (∀ j, Routed e (Nat.clog 2 k) (zone k b) Prod.fst (D:ℂ)⁻¹ (H j)) ∧
      Phi ((-D*h) • ∑ i : Fin (Nat.clog 2 k), Complex.I • QueryFlow.global e (H i.succ))
        ((-D*h) • (Complex.I • QueryFlow.global e (H 0))) fs.reverse.prod := by sorry

end FourierSchur.QueryRotation

end
end

-- Interaction Layer Width Axis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A specified pair of masks for the actual generator, without choosing a routing. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Finset QueryRotation QueryCapacity WordCasimir QueryFlow MixedConnection
open TransportWords TransportBracket DyadicPrefix
variable {S : Type} [Fintype S] [DecidableEq S] {k d n : ℕ} {E : Finset S}

def blocks (P : Fin (2^n) → S → ℂ) (j : Fin (2^n)) := univ.filter (fun s => P j s ≠ 0)

theorem exact_masks (e : Fin k ≃ S) (o : S → Bool) (δ : ℂ) (d : ℕ)
    (P Q : Fin (2^n) → S → ℂ) (hp : ∀ j, BitsOn E (P j)) (hq : ∀ j, BitsOn E (Q j))
    (hc : Pulse (QueryCapacity.mask (univ : Finset (Fin d)) P Q)) :
    Pulse (fun j => ⟨blocks P j,blocks Q j,(univ : Finset (Fin d))⟩) ∧
    (∀ j, blocks P j ∪ blocks Q j ⊆ E) ∧
    global e (∑ j, ham (letters (d := d) (o ∘ e)) δ (P j ∘ e) (Q j ∘ e) 1 1) =
      δ • ∑ j, coupling o (blocks P j) (blocks Q j) univ := by sorry

variable {m : ℕ} (hl : m ≤ 2^n) (A B : Fin m → Finset S)

def family (i : Fin (n+1)) :
    (Fin (2^n) → S → ℂ) × (Fin (2^n) → S → ℂ) :=
  let C := fun l => A l ∪ B l
  let f := label hl C
  Fin.cases (oneBlock f (active A),oneBlock f (active B))
    (fun l => (leftHalf f (active C) l,rightHalf f (active A) l)) i

omit [Fintype S] in
theorem exclusive (hd : ∀ i, Disjoint (A i) (B i))
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) (s : S) :
    active A s * active B s = 0 := by sorry

def left (i : Fin (n+1)) := blocks (family hl A B i).1
def right (i : Fin (n+1)) := blocks (family hl A B i).2

theorem binary (d : ℕ) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)))
    (i : Fin (n+1)) :
    (∀ j, BitsOn E ((family hl A B i).1 j)) ∧
    (∀ j, BitsOn E ((family hl A B i).2 j)) ∧
    Pulse (QueryCapacity.mask (univ : Finset (Fin d))
      (family hl A B i).1 (family hl A B i).2) := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Tensor Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Pushing tensor coefficients into the joint occupation space -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorAction
open Matrix Finset Tableaux ShearGatesFactors ShearEndAction ShearEndUnitary
open scoped Classical
variable {k l a : ℕ}

/-- Count the labelled letters in each row, leaving the auxiliary modes empty. -/
def tagcount (hk : k ≤ l) (r z : Word k a) : ↥(cutoff a l) :=
  (ShearEndJoint.signal a l).symm
    ⟨Shears.counts (fun i => (r i,z i)), by rw [Shears.counts_total]; exact hk⟩

theorem count_apply (hk : k ≤ l) (r z : Word k a) (i j : Fin a) :
    (tagcount hk r z).val (Sum.inl (i,j)) = #{b | r b = i ∧ z b = j} := by sorry

def weight (hk : k ≤ l) (r z : Word k a) : ℂ :=
  ∏ i, (Real.sqrt (Nat.multinomial univ
    (fun j => (tagcount hk r z).val (Sum.inl (i,j)))) : ℂ)

theorem weight_ne (hk : k ≤ l) (r z : Word k a) : weight hk r z ≠ 0 := by sorry

def compress (hk : k ≤ l) (r : Word k a) (f : Word k a → ℂ) : Occupation a l :=
  WithLp.toLp 2 fun u => ∑ z, if tagcount hk r z = u then f z / weight hk r z else 0

theorem compress_apply (hk : k ≤ l) (r : Word k a) (f : Word k a → ℂ)
    (u : ↥(cutoff a l)) : compress hk r f u =
    ∑ z, if tagcount hk r z = u then f z / weight hk r z else 0 := by sorry

theorem sum_compress {E : Type} [AddCommMonoid E] [Module ℂ E] (hk : k ≤ l)
    (r : Word k a) (f : Word k a → ℂ) (H : ↥(cutoff a l) → E) :
    ∑ u, compress hk r f u • H u = ∑ z, (f z / weight hk r z) • H (tagcount hk r z) := by sorry

end FourierSchur.TensorAction

end
end

-- Tensor Shear Labels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. The data array is letter-major. Its coordinate in the
two-array shear simulation has the row first and the letter second. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorShear
open LabelConversion LinearOccupationParallel LinearOccupationSort
open ShearEndWires (modes)
variable {l a : ℕ}

def label (u : ↥(ShearEndAction.cutoff a l)) : Labels (a*a) :=
  fun i => BitVec.ofNat _ (u.val (Sum.inl ((coord i).2,(coord i).1)))

theorem label_slot (u : ↥(ShearEndAction.cutoff a l)) (j r : Fin a) :
    label u (slot j r) = BitVec.ofNat _ (u.val (Sum.inl (r,j))) := by sorry

def fee (a : ℕ) := modes a * (bits (modes a)*2+2)

end FourierSchur.TensorShear

end
end

-- Interaction Layer Width Tables
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same branch address stores every signed clock needed by a word.
The reads below use the very same index for each coherent branch. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Model BitCircuit QueryPulse ElementaryFixed
open InteractionLayerEvolve (Copies)
variable {J : Type} {a q m l : ℕ} {τ : J → Bits a}

def clocks (p l : ℕ) (z : J → RegisterWord q m) (j : J) (i : Fin l) : W p :=
  match (z j)[i.val]? with
  | some w => quant p (-val w.2)
  | none => 0

def labelWithClocks (τ : J → Bits a) (p l : ℕ) (z : J → RegisterWord q m) (j : J) :=
  NandCompiler.join (τ j) (code (clocks p l z j))

theorem retains (hτ : Function.Injective τ) (p l : ℕ) (z : J → RegisterWord q m) :
    Function.Injective (labelWithClocks τ p l z) := by sorry

theorem clock_read (p : ℕ) (z : J → RegisterWord q m) (hl : ∀ j, (z j).length ≤ l)
    (i : Fin q) (t : J → W m) (ht : Tables z i t) :
    Copies (labelWithClocks τ p l z) (fun j => code (quant p (-val (t j)))) := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Query Pulse Threshold Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Explicit simultaneous thresholds for the routed pulse reduction -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryPulseThreshold
open QuerySegments QueryPhysical QuerySegmentsBank

variable {k L p m r d w M b G R f t : ℕ} {C D A h δ Z : ℝ}

def threshold (A C : ℝ) (r : ℕ) : ℕ :=
  max (max 4 (2*⌈C⌉₊ + 2))
    (max ⌈2*((A+1) + 1 + (1+12*(C+1)))⌉₊
      (2 * Nat.factorial (depth 2 9 r (A+1) (5*(C+1)+1) + 4)))

theorem base (hL : threshold A C r ≤ L) : 4 ≤ L ∧ 2*⌈C⌉₊ + 2 ≤ L := by sorry

theorem params (hA : 1 ≤ A) (hC : 1 ≤ C) (hL : threshold A C r ≤ L) :
    Parameters L 2 9 r (A+1) (5*(C+1)+1) (1+12*(C+1)) := by sorry

theorem binary (hM : (M:ℝ) ≤ Real.exp (C*L)) : M ≤ 2^(2*⌈C⌉₊*L) := by sorry

theorem digits (hL : threshold A C r ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    Nat.clog 2 M + 1 ≤ L^2 ∧ Nat.clog 2 (2*(2*M)) ≤ L^2 := by sorry

theorem doubled (hL : 1 ≤ L) (hk : (k:ℝ) ≤ Real.exp (C*L)) :
    ((2*k:ℕ):ℝ) ≤ Real.exp ((C+1)*L) := by sorry

def bits (L : ℕ) (A C : ℝ) (e : ℕ) := QueryPrecision.bits (A+1+e+6*C+6) L

theorem call_accuracy {D : ℕ} (hL : 1 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (hd : (d:ℝ) ≤ Real.exp (C*L)) (hD : 0 < D) (e : ℕ)
    (hδ : δ ≤ Real.exp (-(A+1+e+2*C+6)*L)) :
    accuracy (bits L A C e) M d D δ ≤ Real.exp (-(A+1+e)*L) := by sorry

theorem price_estimate {y : ℕ} (hy : 1 ≤ y) (hc : Nat.clog 2 M+1 ≤ y)
    (hr : Nat.clog 2 (2*(2*M)) ≤ y) (hb : b ≤ y) (hG : G ≤ y)
    (hR : R ≤ y) (hf : f ≤ M*y) :
    price M b G R f ≤ M * y^4 * 16080018 := by sorry

theorem cost_bound (hL : threshold A C r ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hb : b ≤ L^t) (hG : G ≤ L^t) (hR : R ≤ L^t) (hf : f ≤ M*L^t) :
    price M b G R f ≤ M * L^(4*t+12) := by sorry

theorem total_cost (hL : threshold A C r ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hb : b ≤ L^t) (hG : G ≤ L^t) (hR : R ≤ L^t)
    (hf : f ≤ M*L^t) (e : ℕ) :
    L^e * price M b G R f ≤ M * L^(e+4*t+12) := by sorry

end FourierSchur.QueryPulseThreshold

end
end

-- Query Segments Flags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One forward table implements all four orientations of a phase-correction query -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QuerySegmentsFlags
open QuerySegmentsConjugate PrefixCoordinates QueryPhysical QueryPulse Model
open PhaseLogCalls PhaseLogRetained
open Matrix HeckeEncoding HeckeTensor PhaseLogHecke
open scoped ComplexConjugate

abbrev U (k d : ℕ) := MixedConnection.Space (Sites k) (Fin d)
abbrev Mat (k d : ℕ) := Matrix (Register k d) (Register k d) ℂ

variable {k d n B : ℕ} {X J : Type} {δ : ℝ}

theorem op_conj (S : Mat k d) (v : U k d) :
    op k d (S.map star) (bar v) = bar (op k d S v) := by sorry

theorem adjoint (S : Mat k d) (hs : S ∈ unitary (Mat k d)) (v : U k d) :
    op k d S (op k d Sᴴ v) = v := by sorry

def mirror (b : Bool) (v : U k d) := if b then bar v else v

def start (q : Query) (S : ℝ → Mat k d) (v : U k d) :=
  mirror q.conjugate (if q.inverse then op k d (PhaseLogCalls.gate S q) v else v)

theorem gate_start (q : Query) (S : ℝ → Mat k d)
    (hs : S q.parameter ∈ unitary (Mat k d)) (v : U k d) :
    op k d (S q.parameter) (start q S v) =
      mirror q.conjugate (if q.inverse then v else op k d (PhaseLogCalls.gate S q) v) := by sorry

variable [Fintype J] (P : PiLp 2 (fun _ : J => U k d) →ₗᵢ[ℂ] Model.Space n)

def RealEncoding : Prop :=
  ∀ v : J → U k d, pack P (fun j => bar (v j)) = bar (pack P v)

theorem mirrored_io (hP : RealEncoding P) (b : Bool) (x y : X → J → U k d)
    (h : TwoWay (fun i => pack P (fun j => mirror b (x i j)))
      (fun i => pack P (fun j => mirror b (y i j))) B δ) :
    TwoWay (fun i => pack P (x i)) (fun i => pack P (y i)) B δ := by sorry

theorem oriented (hP : RealEncoding P) (c b : Bool) (q : J → Query)
    (hc : ∀ j, (q j).conjugate = c) (hb : ∀ j, (q j).inverse = b)
    (S : ℝ → Mat k d) (hs : ∀ j, S (q j).parameter ∈ unitary (Mat k d))
    (v : X → J → U k d)
    (h : TwoWay (fun x => pack P (fun j => start (q j) S (v x j)))
      (fun x => pack P (fun j => op k d (S (q j).parameter)
        (start (q j) S (v x j)))) B δ) :
    TwoWay (fun x => pack P (v x))
      (fun x => pack P (fun j => op k d (PhaseLogCalls.gate S (q j)) (v x j))) B δ := by sorry

end FourierSchur.QuerySegmentsFlags

end
end

-- Interaction Layer Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Already addressed pulse slots on the retained wires of the bank.
The cost of preparing those wires is charged to the two Reach witnesses.
The unused routing array is initialized exactly and counted at its full
width. Every slot in requests, including each inactive one, still runs. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model Control QueryPhysical QueryCapacity BitCircuit ShuffleLift
open NandCompiler (zeros ket join expand clean_ket)
variable {p K j D n m t a b M r f : ℕ} {X : Type}
  {q : List (ℕ × ℕ)} {x y : X → Space n}

theorem zero_pair (p K j D : ℕ) : idealStep p K j D 0 0 := by sorry

theorem step_slot (h : Step p K j D x y) (e : Model.Layout m n a) (z : Bits a) :
    Step p K j D (fun i => slot e z (x i)) (fun i => slot e z (y i)) := by sorry

theorem schedule_slot (h : Schedule p D q x y) (e : Model.Layout m n a) (z : Bits a) :
    Schedule p D q (fun i => slot e z (x i)) (fun i => slot e z (y i)) := by sorry

def vacant (m b : ℕ) : Capacity.Layout m b :=
  ⟨fun _ => 0,fun _ _ => 0,by simp,
    ⟨fun i => Fin.elim0 i.2,fun i => Fin.elim0 i.2⟩⟩

def retained (m b : ℕ) (s : Bits t) : RecordSet m b t := (s,vacant m b,fun _ _ => 0)

theorem code_zero (d : ℕ) [NeZero d] :
    code (0 : Fin d) = zeros (width (Fin d)) := by sorry

theorem raw_zero (m b : ℕ) :
    code (CapacityInput.input (vacant m b)) = zeros (width (Raw m b)) := by sorry

theorem packed (m b : ℕ) (u : X → Space t) :
    Reach u (packedState (fun _ s => retained m b s) (fun x s => u x s)) (width (Raw m b)) := by sorry

def sortedBits (m b : ℕ) :=
  code (CapacityPayload.replace (vacant m b) (fun _ _ => 0))

theorem sorted_eq (m b : ℕ) (u : X → Space t) :
    sortedState (fun _ s => retained m b s) (fun x s => u x s) =
      fun i => slot (flat t (width (Sorted m b))) (sortedBits m b) (u i) := by sorry

theorem of_schedule {u v : X → Space t} {sizes : Finset ℕ}
    (hs : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r)
    (hx : Reach x u f) (hy : Reach y v f) (hz : Schedule p D (requests M sizes) u v) :
    QuerySegmentsBank.Layout p M r D b (f+width (Raw (2*M) b)) x y := by sorry

theorem overhead (M b : ℕ) :
    width (Raw (2*M) b) = 2*M * (3*Nat.clog 2 (4*M+1)+b) := by sorry

end FourierSchur.InteractionLayerLayout

end
end

-- Interaction Layer Price Paid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent error and physical charges for one and the same circuit.
Ordinary gates and auxiliary wires have bound B, the sum of squared
dimensions has bound F, and each dimension has bound H. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.InteractionLayerPrice
open Model QueryPhysical
variable {X Y : Type} {n m k B C F G R : ℕ} {H J δ ε : ℝ} {lib : QueryPhysical.Library}
    {x : X → Space n} {y : X → Space m} {z : X → Space k}

def Paid (lib : QueryPhysical.Library) (x : X → Space n) (y : X → Space m)
    (B F : ℕ) (H δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, N ≤ n+B ∧ N ≤ m+B ∧
    ∃ c : Circuit N, ∃ g ≤ B, ∃ l : List ℕ, squares l ≤ F ∧
    (∀ b ∈ l, (b:ℝ) ≤ H) ∧ Billed (Extended lib) c g l ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

theorem Paid.close (h : Paid lib x y B F H δ) (hp : Priced lib R) :
    Close x y (B+F*R) δ := by sorry

theorem Paid.ordinary (h : Close x y B δ) : Paid lib x y B 0 H δ := by sorry

theorem Paid.reindex (h : Paid lib x y B F H δ) (f : Y → X) :
    Paid lib (fun i => x (f i)) (fun i => y (f i)) B F H δ := by sorry

theorem Paid.mono (h : Paid lib x y B F H δ) (hb : B ≤ C) (hf : F ≤ G)
    (hm : H ≤ J) (hδ : δ ≤ ε) : Paid lib x y C G J ε := by sorry

theorem Paid.symm (h : Paid lib x y B F H δ) : Paid lib y x B F H δ := by sorry

theorem Paid.trans (h : Paid lib x y B F H δ) (h' : Paid lib y z C G H ε) :
    Paid lib x z (B+C) (F+G) H (δ+ε) := by sorry

end FourierSchur.InteractionLayerPrice

end
end

-- Query Pulse Registers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Signed angle registers and approximate calls on a reference -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse
open Duhamel Pulse QuerySegments ElementaryFixed
variable {E U K κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup K] [NormedSpace ℂ K] {q L p m r n d k : ℕ}
  {Y : Fin q → End E} {A Z : ℝ}
  (e : E →ₗᵢ[ℂ] U) (j : U →ₗᵢ[ℂ] K)

omit [CompleteSpace U] in
theorem register_call (F : Flow Y) (hL : 4 ≤ L)
    (call : Fin q → W k → K → K)
    (hc : ∀ i t, |val t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |val t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i (val t) v))‖ ≤
      Real.exp (-(A+1+d)*L) * ‖v‖)
    (w : RegisterWord q k) (hw : ∀ a ∈ decode w, |a.2| ≤ 1) (hl : w.length ≤ L^d)
    (v : E) (y : U)
    (hp : ‖e (evolve F (decode w) 1 v) - y‖ ≤ 2 * Real.exp (-(A+1)*L) * ‖v‖) :
    ‖runRegisters call w (j (e v)) - j y‖ ≤ Real.exp (-A*L) * ‖v‖ := by sorry

theorem retained_registers (F : Flow Y) (hL : 4 ≤ L)
    (call : Fin q → W (segmentBits L p m r (A+1) Z) → K → K)
    (hc : ∀ i t, |val t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |val t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i (val t) v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (T : κ → U →L[ℂ] U) (hu : ∀ i, Compiled e F L p m r n (A+1) Z (T i))
    (b : Bool) :
    ∃ z : κ → RegisterWord q (segmentBits L p m r (A+1) Z),
      (∀ i, (z i).map Prod.fst =
          orientedPattern b L p q (n * meshSize L p m r (A+1) Z) ∧
        (z i).length ≤ L^lengthExponent p m r (A+1) Z ∧ (∀ a ∈ z i, |val a.2| ≤ 1)) ∧
      ∀ {J : Type*} (c : J → κ) (v : J → E), Summable (fun a => ‖v a‖^2) →
        let err := fun a => runRegisters call (z (c a)) (j (e (v a))) -
          j (target b (T (c a)) (e (v a)))
        (Summable fun a => ‖err a‖^2) ∧
          Real.sqrt (square err) ≤ Real.exp (-A*L) * Real.sqrt (square v) := by sorry

end FourierSchur.QueryPulse

end
end

-- Refine Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Layer iteration and gate estimates

Two runs of the key algorithm are compared on the same set of wires.
The second run uses consecutive contents and is reversed. This clears
the sorted keys up to the collision error and the two arithmetic errors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Classical
namespace FourierSchur.Refine
open RefineCode RefineRepeat Model BitCircuit Polynomial
open DecodePhysical (Decoded)
variable {n d L : ℕ}

def work (n d L : ℕ) :=
  4*L*(n*Nat.clog 2 d*RefineRoute.tariff.eval L) + start n d

def error (n L : ℕ) := ((4*L:ℕ):ℝ) * COne.epsilon n L

theorem error_bound (hn : 2 ≤ n) (hN : 32*n ≤ 2^L) :
    (n:ℝ)/((2:ℝ)^L)^2 + 2*error n L ≤ 2*(n:ℝ)/((2:ℝ)^L)^2 := by sorry

theorem build (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    Built (sites (n:=n) (d:=d)) (4*L) (work n d L) (error n L) ∧
    Built (consecutive (n:=n) (d:=d)) (4*L) (work n d L) (error n L) := by sorry

def prepCost (n d L : ℕ) := 2*(work n d L + RefineEnd.fee n d (4*L))

def front : Polynomial ℕ :=
  2 * (4*X * RefineRoute.tariff + 100*RefineInput.cost + RefineEnd.tariff)

def tariff : Polynomial ℕ := 4000000000*(X+1)^3 + 4*front

theorem start_le (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    start n d ≤ 100 * (n*Nat.clog 2 d*RefineInput.cost.eval L) := by sorry

theorem front_le (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    prepCost n d L ≤ n*Nat.clog 2 d*front.eval L := by sorry

theorem tariff_eval (n d L : ℕ) :
    n*Nat.clog 2 d*tariff.eval L =
      4000000000*n*Nat.clog 2 d*(L+1)^3 + 4*(n*Nat.clog 2 d*front.eval L) := by sorry

theorem larger {a b : ℕ} {δ ε : ℝ} (h : Decoded n d a δ) (hab : a ≤ b) (he : δ ≤ ε) :
    Decoded n d b ε := by sorry

def price (n d : ℕ) (ε : ℝ) := n * Nat.clog 2 d * tariff.eval (Coset.keyBits n ε)

theorem precision_size (n : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10) :
    32*n ≤ 2^Coset.keyBits n ε := by sorry

theorem gate_bound :
    ∃ c : ℕ, ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d → 0 < ε → ε ≤ 1/10 →
      (price n d ε : ℝ) ≤ n * (Nat.clog 2 d:ℝ) * Real.log (2*n/ε)^c := by sorry

end FourierSchur.Refine

end
end

-- Small Batch Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compute one output, rotate it to the leading wires, and erase the
input by reversing a clean computation in the opposite direction. -/
set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace FourierSchur.SmallBatch
open Model BitCircuit NandCompiler
variable {A B X : Type} [Encoding A] [Encoding B]
  {t u G H n : ℕ} {f : A → B} {g : B → A}

theorem Realizes.write (hf : Realizes f t G)
    (h : width A + width B + t ≤ n) :
    ∃ c : Circuit n, c.length ≤ G ∧ ∀ x : A,
      run c (ReachPad (show width A ≤ n by omega) (ket (code x))) =
        ReachPad (show width A + width B ≤ n by omega) (ket (join (code x) (code (f x)))) := by sorry

theorem bridge {a : X → A} {b : X → B}
    (hf : Realizes f t G) (hg : Realizes g u H)
    (ef : ∀ x, f (a x) = b x) (eg : ∀ x, g (b x) = a x)
    (h : width A+width B+max t u ≤ n) :
    ∃ c : Circuit n, c.length ≤ G+(width A+width B)+H ∧ ∀ x : X,
      run c (ReachPad (show width A ≤ n by omega) (ket (code (a x)))) =
        ReachPad (show width B ≤ n by omega) (ket (code (b x))) := by sorry

end FourierSchur.SmallBatch

end
end

-- Small Column Book
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. From a sorted corner book to an address superposition, leaving
only the book and address. The entries of the work table are genuine
integer circuit outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallColumn
open Model SmallCornersBits Tableaux SmallProbability
open SmallPrepare (precision digits Scores Addr spread)
open scoped Classical

def tableCost (k L : ℕ) := cap k * (192 * scorePrice k (precision L) + (precision L+1))
def space (k L : ℕ) :=
  BitCircuit.width (Scores (cap k) L) +
  max (16 * scorePrice k (precision L)) (SmallPrepare.price (cap k) L)
def cost (k L : ℕ) := 2 * tableCost k L + SmallPrepare.price (cap k) L

theorem prepare_book (k L : ℕ) (h : cap k ≤ 2^L) :
    ∃ c : Circuit (BitCircuit.width (Data k) + digits (cap k) + space k L),
      c.length ≤ cost k L ∧
        ∃ f : Shape k → Addr (cap k) → ℂ,
        COneCost.Column book f (space k L) c ∧
          ∀ s, ∑ z, ‖f s z - (Real.sqrt (spread (prob s) z) : ℂ)‖^2 ≤
            (5*(cap k:ℝ)*COneError.scale L)^2 := by sorry

end FourierSchur.SmallColumn

end
end

-- Small Batch Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Predicates on concatenated registers and clean padding, including
their values off the valid subspace. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallBatch
open BitCircuit Model NandCompiler SmallReflection SmallLayer
open scoped Classical
variable {I J : Type} {G H t u n m : ℕ} {p : I → Bits n} {q : J → Bits m}

theorem pair_test (hp : Realizes (isWord p) t G) (hq : Realizes (isWord q) u H) :
    Realizes (isWord (fun z : I × J => join (p z.1) (q z.2)))
      (room t u) (price G H) := by sorry

def clear (S : Finset (Fin n)) (v : Bits n) : Bool :=
  SmallValid.reduce true S (fun i => !(v i))

theorem clear_iff (S : Finset (Fin n)) (v : Bits n) :
    clear S v = true ↔ ∀ i ∈ S, v i = false := by sorry

theorem clear_cost (S : Finset (Fin n)) :
    HasCost (clear S) (2*n+2) := by sorry

def tail (n m : ℕ) := Finset.univ.filter (fun i : Fin m => n ≤ i.val)

theorem extend_iff (h : n ≤ m) (z : Bits m) :
    isWord (extend h ∘ p) z = true ↔
    isWord p (z ∘ Fin.castLE h) = true ∧ clear (tail n m) z = true := by sorry

theorem extend_test (h : n ≤ m) (hp : Realizes (isWord p) t G) :
    Realizes (isWord (extend h ∘ p)) (room t (16*(2*m+2)))
      (price G (192*(2*m+2)+1)) := by sorry

theorem zero_test (z : Bits n) (hz : z = zeros n) :
    Realizes (isWord (fun _ : Unit => z)) (16*(2*n+2)) (192*(2*n+2)+1) := by sorry

end FourierSchur.SmallBatch

end
end

-- Small Rows Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Expand the three gathered fields into sorted lists of addable
and removable corners. An extra copy of the first row supplies the
unique addable corner of row zero. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCornersBits BitCircuit RoutingCircuit RoutingRecord SparseLookup SmallBatch
open LabelConversion (idx digits idx_val Index)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ}

abbrev Bundle (k : ℕ) := Fin 4 → Arr (digits k) (cap k)

def packet (hk : 0 < k) (x : Profile k) : Bundle k
  | 0 => get hk none x
  | 1 => get hk (some false) x
  | 2 => get hk (some true) x
  | _ => fun _ => x ⟨0,hk⟩

theorem loosen {A B : Type} [Encoding A] [Encoding B]
    {u t G H : ℕ} {f : A → B} (hf : Realizes f t G) (ht : t ≤ u) (hg : G ≤ H) :
    Realizes f u H := by sorry

theorem packet_cost (hk : 0 < k) :
    Realizes (packet hk) (fieldRoom k) (4*(fieldPrice k + width (Arr (digits k) (cap k)))) := by sorry

def narrow (z : Index k) : Fin (k+1) :=
  if h : z.val ≤ k then ⟨z.val,Nat.lt_succ_of_le h⟩ else 0

theorem narrow_idx (i : ℕ) (hi : i ≤ k) : (narrow (idx k i)).val = i := by sorry

theorem narrow_cost (k : ℕ) :
    HasCost (@narrow k) (digits k * (4*digits k+8)) := by sorry

def unpack (v : Bundle k) (b : Bool) (i : Fin (cap k)) : Item k :=
  (decide (0 < v 0 i),narrow (v (if b then 2 else 1) i),narrow (v 0 i))

def prev (i : Fin (cap k)) : Fin (cap k) :=
  ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩

def render (v : Bundle k) : SmallCornersBits.Data k :=
  (fun i => if i.val = 0 then (true,narrow (v 3 i),0) else unpack v true (prev i),
   fun i => unpack v false i)

end FourierSchur.SmallRows

end
end

-- Small Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coset digits in decreasing order of the prefix length. A zero wire
immediately after each digit serves as the flag in the induction step. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
noncomputable section
namespace FourierSchur.SmallDigits
open Model NandCompiler BitCircuit Tableaux SmallFourier SmallCycleControl
open Control GridFlagAux ShuffleLift
open SmallLayer (Vec)
open scoped Classical
variable {k : ℕ}

def size : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k+2 => registers (k+1) + size (k+1)

def digits : (k : ℕ) → Perm k → Bits (size k)
  | 0,_ => zeros 0
  | 1,_ => zeros 0
  | k+2,g =>
    let a := Errors.removeDigit (k+1) g
    join (off a.1) (digits (k+1) a.2)

theorem step (d : Digit (k+1)) (g : Perm (k+1)) :
    digits (k+2) (cycle d * lift g) = join (off d) (digits (k+1) g) := by sorry

theorem injective (k : ℕ) : Function.Injective (digits k) := by sorry

def input (x : Vec k) : Space (size k) := ∑ g, x g • ket (digits k g)

theorem input_norm (x : Vec k) : ‖input x‖ = ‖x‖ := by sorry

def slice (x : Vec (k+1)) (d : Digit k) : Vec k :=
  WithLp.toLp 2 fun g => x (cycle d * lift g)

theorem decompose (x : Vec (k+2)) :
    input x = SchurControl.store off (fun d => input (slice x d)) := by sorry

theorem after_child (x : Vec (k+1)) :
    SchurControl.store off (fun d => SmallLayer.fourier k (slice x d)) =
      SmallLayer.first k x := by sorry

end FourierSchur.SmallDigits

end
end

-- Small Digits Drop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Move a cleared prefix behind the path output. The extra cost is at
most the number of wires before padding. -/
set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace FourierSchur.SmallDigits
open Model NandCompiler SmallLayer SmallCycleControl SmallErase
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k n t N : ℕ}

theorem rotate (t n : ℕ) : ∃ c : Circuit (t+n), c.length ≤ t+n ∧ ∀ v : Space n,
    run c (slot (turn (flat t n)) (zeros t) v) =
      ReachPad (Nat.le_add_left n t) v := by sorry

theorem blank_zero (k : ℕ) : blank k = zeros (registers k) := by sorry

theorem drop (h : wires k ≤ N) :
    ∃ c : Circuit N, c.length ≤ wires k ∧ ∀ x : Vec (k+1),
      run c (ReachPad h (goal k x)) =
        ReachPad ((Nat.le_add_left _ _).trans h) (fourier (k+1) x) := by sorry

end FourierSchur.SmallDigits

end
end

-- Small Layer Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The exact clean row gives a matrix element estimate on the full
input subspace for the implemented operation and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallFourier SmallYoung SmallCycleControl SmallAmplify
open Model SmallErase
open scoped Classical InnerProductSpace
variable {k n p : ℕ} {δ : ℝ}

def src (h : before k ≤ n) := (ReachPad h).comp (first k)
def dst (h : wires k ≤ n) := (ReachPad h).comp (goal k)
def branched (x : Vec (k+1)) : Space (wires k) :=
  joint (fun d => branch (source x d))

def err (k p : ℕ) : ℝ := k * ((2:ℝ)^p)⁻¹

theorem assembled (hx : before k ≤ n) (hy : wires k ≤ n)
    (hc : wires k + budget k p ≤ n)
    (b : Circuit n)
    (hb : ∀ x : Vec (k+1), ‖run b (src hx x) - ReachPad hy (branched x)‖ ≤ δ * ‖x‖) :
    ∃ c : Circuit n, c.length ≤ b.length + k * budget k p + (1+(bits k ^ 2 + bits k)) ∧
      ∀ x : Vec (k+1), ‖run c (src hx x) -
        ReachPad hy (run (erase k) (joint (prepare x)))‖ ≤ (δ + err k p) * ‖x‖ := by sorry

theorem success (hx : before k ≤ n) (hy : wires k ≤ n) (c : Circuit n)
    (hc : ∀ x : Vec (k+1), ‖run c (src hx x) -
        ReachPad hy (run (erase k) (joint (prepare x)))‖ ≤ δ * ‖x‖) :
    Accuracy (run c) (src hx) (dst hy) (rounds (bits k)) δ := by sorry

end FourierSchur.SmallLayer

end
end

-- TM Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The final printer of the polynomial-time universal synthesis algorithm -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.TMPrint
open Model Generation Library TMIndex TMNet TMList TMStage EffectiveLibraryBits
open SKCompiler SKInput TMPiece TMEmit EffectiveLibraryTime EffectiveLibraryLoop
variable {n : ℕ} {G : Alphabet} {B : SKCompiler.Data G}

abbrev Job := Args × Rows Piece

def write (hc : Closed G) (Y : Access) (T : Books B) (z : Job) : Tape :=
  unsigned (z.1.1+1) ++ (many hc Y T z ++
    TMPlace.extra B Y (z.1.1,z.1.2.1,u z.2.vals.length))

theorem fast (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : Supplied G Y) (T : Books B) :
    Fast (write hc Y T) := by sorry

def request (L : List (Slot n)) (j p : ℕ) : Job :=
  ((n,u p,u j),⟨L.map (piece j)⟩)

theorem write_eq (hc : Closed G) (Y : Access) (T : Books B) (L : List (Slot n)) (r p : ℕ) :
    write hc Y T (request L (Nat.log 2 (L.length*(r+3))) p) =
    unsigned (n+1) ++ (SKComplete.render B Y L r).flatMap (TMPlace.print Y p) := by sorry

theorem job {σ : Type} {w : σ → ℕ} {x : σ → Tape} {N : σ → ℕ}
    (L : ∀ i, List (Slot (N i))) (k p : σ → ℕ)
    (hn : Writes w x (fun i => code (N i))) (hk : Writes w x (fun i => unary (k i)))
    (hp : Writes w x (fun i => unary (p i)))
    (ht : Writes w x (fun i => code (Rows.mk ((List.range (k i+33)).map (description (L i)))))) :
    Writes w x (fun i => code (request (L i) (k i) (p i))) := by sorry

end FourierSchur.TMPrint

end
end

-- A2 TM Compact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Uniform evaluation on arbitrary compact intervals and all positive logarithm inputs -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits ElementarySeries

abbrev Request := (Ix × Ix × Ix) × ℤ

def request (d p R : ℕ) (x : ℤ) : Request := ((⟨d⟩,⟨p⟩,⟨R⟩),x)

def Computes (f : ℝ → ℝ) (valid : ℕ → ℝ → Prop) : Prop :=
  ∃ F : Request → ℤ, Fast F ∧ ∀ (d p R : ℕ) (x : ℤ),
    (valid R (dyad d x) →
      |dyad (p+1) (F (request d p R x)) - f (dyad d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
    (¬ valid R (dyad d x) → F (request d p R x) = 0)

def radius (R : ℕ) (x : ℝ) : Prop := |x| ≤ R

def argument (i : Request) := i.1.1.val
def accuracy (i : Request) := i.1.2.1.val
def interval (i : Request) := i.1.2.2.val

theorem small_arg : Small argument := by sorry

theorem small_acc : Small accuracy := by sorry

theorem small_range : Small interval := by sorry

theorem compact (f : ℝ → ℝ) (P : ℕ → ℕ → Polynomial ℝ) (n : ℕ → ℕ → ℕ)
    (hn : Small (fun s => n (accuracy s) (interval s)))
    (hp : Coeffs (fun s => P (accuracy s) (interval s)))
    (hd : ∀ p R, (P p R).natDegree < n p R)
    (he : ∀ (p R : ℕ) (x : ℝ), |x| ≤ R → |(P p R).eval x - f x| ≤ ((2:ℝ)^(p+1))⁻¹) :
    Computes f radius := by sorry

theorem exp_machine : Computes Real.exp radius := by sorry

theorem sine_machine : Computes Real.sin radius := by sorry

theorem cosine_machine : Computes Real.cos radius := by sorry

theorem arctangent_machine : Computes Real.arctan radius := by sorry

theorem log_machine : Computes Real.log (fun _ x => 0 < x) := by sorry

end FourierSchur.A2TM

end
end

-- Discrete Gaussian Arithmetic Pi
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A rational approximation of pi from the polynomial arctangent machine.
The precision parameter is unary. All numerator and denominator arithmetic is binary. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits ElementarySeries
open scoped Real

def piHat (p : ℕ) : ℝ := 4 * (arcPoly (p+1) 1).eval 1

theorem pi_exact {α : Type} [Data α] {p : α → ℕ} (hp : Small p) :
    Exact (fun a => piHat (p a)) := by sorry

theorem pi_error (p : ℕ) : |piHat p - π| ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.DiscreteGaussianArithmetic

end
end

-- Discrete Gaussian Arithmetic Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The fourth root of two using two integer square roots, with no real advice. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits
open A2TMSqrt (numerator)
open scoped Real

def rootHat (p : ℕ) : ℝ :=
  dyad (p+1) (numerator (p+1) p (numerator 0 p 2))

theorem root_exact {α : Type} [Data α] {p : α → ℕ} (hp : Small p) :
    Exact (fun a => rootHat (p a)) := by sorry

theorem root_error (p : ℕ) :
    |rootHat p - √(√2)| ≤ 2 * ((2:ℝ)^p)⁻¹ := by sorry

theorem root_bound : √(√2) ≤ 2 := by sorry

end FourierSchur.DiscreteGaussianArithmetic

end
end
