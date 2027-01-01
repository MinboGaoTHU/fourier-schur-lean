import Reference.QueryCircuits.QueryScanSort
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.SchurTransform.TrimmingCost
import Reference.Hecke.SuccessiveMeasurements
import Reference.Arithmetic.ConditionalProbabilities
import Reference.SchurTransform.TrimmingCircuit
import Reference.Encodings.RectCorner
import Reference.CircuitPrimitives.SmallAmplify
import Reference.Uniformity.LetterEncoding
import Reference.CircuitPrimitives.CountPhase
import Reference.Uniformity.ReversibleEvaluation
import Reference.CircuitPrimitives.WidthSubset
import Reference.Interactions.ApproximateDesigns
import Reference.SchurTransform.LabelConversion
import Reference.SchurTransform.MultisetShuffles
import Reference.RowOperations.LastRow
import Reference.Hecke.InitialState
import Reference.CircuitPrimitives.DyadicFlag
import Reference.Discretization.GridGroverInput
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.Fourier.CosetCircuits
import Reference.Synthesis.DenseLibrary
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Query Key Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Uniform cubic logarithmic factor for the layer keys -/
set_option autoImplicit false
namespace FourierSchur.QueryKey
open RoutingCircuit

def size (n d : ℕ) := Nat.clog 2 (n+1) + Nat.clog 2 d + 3

theorem keyBits_le (n d : ℕ) : keyBits n d ≤ 3*size n d := by sorry

theorem rate_le (n d k : ℕ) (hk : k ≤ Nat.clog 2 d) :
    rate n d k ≤ 100*(size n d)^3 := by sorry

theorem encode_near_linear {n d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin n ≃ S) (row : Layer S d) (hk : k ≤ Nat.clog 2 d) :
    From (fun x : Fin n → Fin d => x) (encode e row k) (n * (100 * size n d ^ 3)) := by sorry

end FourierSchur.QueryKey

end

-- Interaction Layer Route Fields
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Projection of a valid segment key onto the actual flag and interval
endpoints. The ignored index need not have a power-of-two alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open RectMark (addr)
open LabelRankBits (toWord)
variable {A B : Type} [Encoding A] [Encoding B] {w d n j : ℕ}

theorem project {P : A → B} (s : Function.Surjective (code (A:=B)))
    (a : Fin (width B) → Fin (width A)) (ha : ∀ x, code x ∘ a = code (P x)) :
    From (fun x => addr x) P 0 := by sorry

theorem code_bijective (A : Type) [Encoding A] [Fintype A]
    (h : Fintype.card A = 2 ^ width A) : Function.Surjective (code (A:=A)) := by sorry

local instance finiteVec (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

theorem vector_card (w : ℕ) : Fintype.card (BitVec w) = 2^w := by sorry

theorem flag_projection (n d : ℕ) :
    From (fun x : Raw n d => addr x) (fun x => x.1.1) 0 := by sorry

theorem payload_projection (n d : ℕ) :
    From (fun x : Raw n d => addr x) (fun x => x.2) 0 := by sorry

abbrev Fields (d : ℕ) := Bool × BitVec (bits d) × BitVec (bits d)

def fields (x : Raw n d) : Fields d := (x.1.1,x.2)

theorem fields_from (n d : ℕ) :
    From (fun x : Raw n d => addr x) fields 0 := by sorry

def valBits (a : Word w) : BitVec w := BitVec.ofNat w a.val

theorem valBits_cost (w : ℕ) : HasCost (@valBits w) 0 := by sorry

theorem valBits_toWord (a : BitVec w) : valBits (toWord a) = a := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Seed Wrap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Exact action of the tree wrapping matching pairs -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedWrap
open PrefixCoordinates MixedConnection TwistTree TwoGroupsFrameSites SeedFrame SeedNeutral
open Finset TwoGroupsWeights TwoGroupsSibling
variable {k d : ℕ} [Nonempty (Fin d)] {l : List (Fin k)} {f : V k d}
  (h : ℝ) {t : TwistTree.Tree (univ : Finset (Fin d))}

def factors (h : ℝ) (d : ℕ) (j : Fin d) : ℂ := ((Real.exp (-Real.pi*h) : ℂ)⁻¹)^j.val

theorem step (ht : Ordered t) {r : Fin k} (hr : r ∉ l) (hl : l.Nodup)
    (hf : Spectator f (r::l)) :
    eval Prod.fst h t (wrap (r::l)) (state (r::l) 1 f) =
      scalar h d • ∑ j : Fin d, factors h d j •
        eval Prod.fst h t (wrap l) (outer l r f j j) := by sorry

theorem matched (ht : Ordered t) (hl : l.Nodup) (hf : Spectator f l) :
    eval Prod.fst h t (wrap l) (state l 1 f) =
      scalar h d ^ l.length • state l (factors h d) f := by sorry

end FourierSchur.SeedWrap

end
end

-- Seed Classical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. The classical image projector and the unweighted matching vector -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedClassical
open Tableaux HeckeTensor HeckeEncoding PhaseLogHecke PhaseLogImage PhaseLogJucys
open PrefixCoordinates SeedFrame Matrix

variable {k d n u : ℕ} (T : Realization k d)

def pack (f : Register k d → ℂ) : V k d := WithLp.toLp 2 (f ∘ β k d)

def vec (M : Mat k d) : V k d := pack (Hecke.vec M)

def P : O k d := op k d (atParameter T 0 * (atParameter T 0)ᴴ)

theorem pack_apply (f : Register k d → ℂ) (x : Sites k → Fin d) :
    pack f x = f (β k d x) := by sorry

theorem pack_injective : Function.Injective (pack (k:=k) (d:=d)) := by sorry

theorem pack_mul (M : Matrix (Register k d) (Register k d) ℂ) (f : Register k d → ℂ) :
    op k d M (pack f) = pack (M *ᵥ f) := by sorry

theorem vec_left (B M : Mat k d) :
    op k d (left B) (vec M) = vec (B * M) := by sorry

theorem vec_one (k d : ℕ) : vec (1 : Mat k d) =
    state (List.finRange k) 1 (WithLp.toLp 2 fun _ => 1) := by sorry

theorem vec_add (X Y : Mat k d) : vec (X + Y) = vec X + vec Y := by sorry

theorem vec_smul (c : ℂ) (X : Mat k d) : vec (c • X) = c • vec X := by sorry

theorem vec_sum {ι : Type*} [Fintype ι] (X : ι → Mat k d) :
    vec (∑ i, X i) = ∑ i, vec (X i) := by sorry

theorem P_star : star (P T) = P T := by sorry

theorem P_col (x : Labels k d) :
    P T (pack (PrefixTableau.col T x)) = pack (PrefixTableau.col T x) := by sorry

theorem P_unit {s : Shape k} (U W : SYT s) :
    P T (vec (T.L 1 (unit U W))) = vec (T.L 1 (unit U W)) := by sorry

theorem units_sum (k : ℕ) : (∑ s : Shape k, ∑ U : SYT s, unit U U) = 1 := by sorry

theorem P_identity : P T (vec 1) = vec 1 := by sorry

theorem commutes {R : O k d} (hr : star R = R)
    (h : ∀ x : Labels k d, P T (R (pack (PrefixTableau.col T x))) =
      R (pack (PrefixTableau.col T x))) : Commute R (P T) := by sorry

theorem classical (b : Bool) (u : ℕ) : Commute (G 1 k d b u) (P T) := by sorry

end FourierSchur.SeedClassical

end
end

-- Hodge Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Converting variable length words to suffix-padded registers

The control stores the live length k of the retained word. Its reflection
inside Fin (N+1) recovers N-k, the length of the complementary word.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HodgePort
open Tableaux Model NandCompiler BitCircuit RoutingCircuit
open HodgeCode (reg)
open HodgeData (Config)
open SchurFront (VarWord)
variable {N d v : ℕ}

def cost (N d v : ℕ) :=
  9000*SchurFront.overhead N d +
    (192*(13*Nat.clog 2 (N+1)+8) +
      3*(width (HodgeCode.Control N d v × Fin (N+1) × Word N (d+N)) +
         width (HodgeCode.Control N d v × Word N (d+N))))

theorem port {I : Type} (hN : 2 ≤ N) (hd : 2 ≤ d) (c : I → HodgeCode.Control N d v)
    (z : I → VarWord N d) (hl : From c (fun i => (z i).1) (13*Nat.clog 2 (N+1)+8)) :
    Reach (fun i => ket (join (code (c i)) (SchurFront.variableWord hd (z i).1 (z i).2)))
      (fun i => ket (code (c i,CosetPad.pad (Nat.le_of_lt_succ (z i).1.isLt) (z i).2)))
      (cost N d v) := by sorry

theorem input (N d v : ℕ) (hN : 2 ≤ N) (hd : 2 ≤ d) :
    Reach (fun p : Σ i : Config N d v, Word i.n d => ket (reg hd p.1.C p.1.hn p.2))
      (fun p => ket (code (p.1.C,CosetPad.pad p.1.hn p.2))) (cost N d v) := by sorry

theorem output (N d v : ℕ) (hN : 2 ≤ N) (hd : 2 ≤ d) :
    Reach (fun p : Σ i : Config N d v, Word i.k d => ket (reg hd p.1.C p.1.hk p.2))
      (fun p => ket (code (p.1.C,CosetPad.pad p.1.hk p.2))) (cost N d v) := by sorry

theorem cost_le (hd : d ≤ N) (hv : v ≤ N) :
    cost N d v ≤ 50000*(N+1)*(Nat.clog 2 (N+1)+1) := by sorry

end FourierSchur.HodgePort

end
end

-- Hodge Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Exact phase of the complementary pair
Compute both parities, apply their XOR as a phase and erase the workspace.
The control, two padded words, and all inactive entries are unchanged. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgePhase
open Tableaux hiding width
open RectSpec HodgeCode BitCircuit RoutingCircuit Model
open NandCompiler (ket)
open RefineSort (payload packed)
variable {N d v : ℕ}

abbrev Reg (N d v : ℕ) := HodgeCode.Control N d v × Word N (d+N) × Word N (d+N)
def input (p : Pair N d v) : Reg N d v := (p.C,p.Y,p.Z)
def per (N d v : ℕ) := 4*Nat.clog 2 (N+1)+7+length N d v * 3
def one (N d v : ℕ) := N*per N d v + SignSort.cost N (length N d v)
def fee (N d v : ℕ) := one N d v + one N d v + 1
def cost (N d v : ℕ) := 384*fee N d v + 3

theorem cost_le (hd : d ≤ N) (hv : v ≤ N) :
    cost N d v ≤ 1000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 := by sorry

theorem flag (i : Fin N) :
    From (@input N d v) (fun p => decide (i.castSucc < p.C.1)) (4*Nat.clog 2 (N+1)+7) := by sorry

theorem pack_cost (A : Type) [Encoding A] : HasCost (payload (P:=A)) 0 := by sorry

theorem parity_cost (x : ∀ p : Pair N d v, Word p.k d) (z : ∀ p : Pair N d v, Word p.n d)
    (hl : From input (fun p => CosetPad.pad p.hk (x p)) 0)
    (hr : From input (fun p => CosetPad.pad p.hn (z p)) 0) :
    From input (fun p => SignSort.parity (keys p (x p) (z p))) (one N d v) := by sorry

def bit (p : Pair N d v) :=
  SignSort.parity (keys p p.a p.b) ^^ SignSort.parity (keys p p.y p.z)

theorem bit_cost (N d v : ℕ) : From input (@bit N d v) (fee N d v) := by sorry

theorem value (p : Pair N d v) :
    (if bit p then (-1:ℂ) else 1) = kernel p.m p.u p.a p.b p.y p.z := by sorry

theorem bits_from {X A : Type} [Encoding A] {a : X → A} {b : X → Bool} {s : ℕ}
    (h : From a b s) : From (fun x => code (a x)) b s := by sorry

theorem reach (N d v : ℕ) :
    Reach (fun p : Pair N d v => ket (code (p.C,CosetPad.pad p.hk p.y,CosetPad.pad p.hn p.z)))
      (fun p => kernel p.m p.u p.a p.b p.y p.z •
        ket (code (p.C,CosetPad.pad p.hk p.y,CosetPad.pad p.hn p.z))) (cost N d v) := by sorry

end FourierSchur.HodgePhase

end
end

-- Hodge Mate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Ordered suffixes correspond bijectively to ordered prefixes -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeData
open Tableaux RectSpec RectHodge HodgeOrbit HodgeCode
variable {N v d k n : ℕ} {m : Word k v} {u : Word n v}

abbrev Ordered (m : Word k v) (d : ℕ) := {x : Word k d // ordered m x}

theorem ordered_fill {a : Word k d} {b : Word n d} (hf : fills m u a b)
    (hm : Monotone m) (hu : Monotone u) (z : Ordered u d) :
    ∃! y : Ordered m d, fills m u y.val z.val := by sorry

namespace Config
variable (i : Config N d v)

def mate : Ordered i.u d ≃ Ordered i.m d where
  toFun z := (ordered_fill i.hf i.hm i.hu z).choose
  invFun y := (ordered_fill (RectHodge.flip i.hf) i.hu i.hm y).choose
  left_inv z := by
    have h := (ordered_fill i.hf i.hm i.hu z).choose_spec.1
    exact (ordered_fill (RectHodge.flip i.hf) i.hu i.hm _).unique
      (ordered_fill (RectHodge.flip i.hf) i.hu i.hm _).choose_spec.1 (RectHodge.flip h)
  right_inv y := by
    have h := (ordered_fill (RectHodge.flip i.hf) i.hu i.hm y).choose_spec.1
    exact (ordered_fill i.hf i.hm i.hu _).unique
      (ordered_fill i.hf i.hm i.hu _).choose_spec.1 (RectHodge.flip h)

theorem mate_full (z : Ordered i.u d) : fills i.m i.u (i.mate z).val z.val := by sorry

def joined (z : Ordered i.u d) : HodgeCode.Pair N d v :=
  ⟨i.k,i.n,i.hk,i.hn,i.size,i.m,i.u,i.a,i.b,i.hm,i.hu,i.ha,i.hb,i.hf,
    (i.mate z).val,z.val,(i.mate z).property,z.property,i.mate_full z⟩

end Config

end FourierSchur.HodgeData

end
end

-- Rect Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Coherent extension of the signed complement operation -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open scoped Classical
namespace FourierSchur.RectBatch
open RectSpec HodgeData HodgeCode Model NandCompiler Tableaux RectShift
open COneCoherent (join_inj)
variable {N d v K : ℕ} {δ : ℝ} {I : Type} [Fintype I]

abbrev Batch (N d v : ℕ) :=
  {f : ∀ i : Config N d v, Word i.n d → ℂ // ∀ i, alt i.u (f i)}

def start (hd : 2 ≤ d) (f : Batch N d v) :=
  ∑ i, ∑ z, f.val i z • ket (reg hd i.C i.hn z)

def finish (hd : 2 ≤ d) (f : Batch N d v) :=
  ∑ i, ∑ y, hodge i.m i.u i.a i.b (f.val i) y • ket (reg hd i.C i.hk y)

theorem energy (hd : 2 ≤ d) (r : Config N d v → ℕ) (hr : ∀ i, r i ≤ N)
    (f : ∀ i, Word (r i) d → ℂ) :
    ‖∑ i, ∑ z, f i z • ket (reg hd i.C (hr i) z)‖^2 = ∑ i, ∑ z, ‖f i z‖^2 := by sorry

theorem input_norm (hd : 2 ≤ d) (f : Batch N d v) :
    ‖start hd f‖^2 = ∑ i, ∑ z, ‖f.val i z‖^2 := by sorry

theorem output_norm (hd : 2 ≤ d) (f : Batch N d v) : ‖finish hd f‖ = ‖start hd f‖ := by sorry

def combine (f : I → Batch N d v) (a : I → ℂ) : Batch N d v :=
  ⟨fun i z => ∑ j, a j * (f j).val i z,by
    intro i p hp z
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(f j).property i p hp,mul_left_comm]⟩

theorem start_sum (hd : 2 ≤ d) (f : I → Batch N d v) (a : I → ℂ) :
    start hd (combine f a) = ∑ j, a j • start hd (f j) := by sorry

theorem finish_sum (hd : 2 ≤ d) (f : I → Batch N d v) (a : I → ℂ) :
    finish hd (combine f a) = ∑ j, a j • finish hd (f j) := by sorry

theorem lift (hd : 2 ≤ d)
    (h : Close (source (N:=N) (v:=v) hd) (target hd) K δ) :
    Move (start (N:=N) (v:=v) hd) (finish hd) K δ := by sorry

def single (i : Config N d v) (f : Word i.n d → ℂ) (ha : alt i.u f) : Batch N d v :=
  ⟨Pi.single i f,by
    intro j
    by_cases he : j = i
    · subst j
      simpa only [Pi.single_eq_same] using ha
    rw [Pi.single_eq_of_ne he]
    intro p _ x
    simp⟩

theorem single_start (hd : 2 ≤ d) (i : Config N d v) (f : Word i.n d → ℂ) (ha : alt i.u f) :
    start hd (single i f ha) = ∑ z, f z • ket (reg hd i.C i.hn z) := by sorry

theorem single_finish (hd : 2 ≤ d) (i : Config N d v) (f : Word i.n d → ℂ) (ha : alt i.u f) :
    finish hd (single i f ha) =
      ∑ y, hodge i.m i.u i.a i.b f y • ket (reg hd i.C i.hk y) := by sorry

end FourierSchur.RectBatch

end
end

-- Rect Image
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. The rectangular Hodge transformation has positive phase -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.RectImage
open Tableaux RectSpec RectTrace HeckeTensor HeckeCharacter Matrix
variable {k n d v : ℕ} {r : Shape k} {P : SYT r} {hd : height r ≤ d}
  {hv : width r ≤ v} (L : Layout n P hd hv)

def blocks := cols L.C hv
def tail := suffix (k:=k) (n:=n) (cols L.S L.wr)
def bottom := suffix (k:=k) (n:=n) (rows L.S L.hr)

def stage : Mat k d :=
  Matrix.of fun x y => hodge (blocks L) (tail L) (rows L.C hd) (bottom L)
    (fun z => schur L.S L.hr (Fin.append x z)) y

theorem perfect : full (Fin.append (blocks L) (tail L)) (Fin.append (rows L.C hd) (bottom L)) := by sorry

theorem reorder_T (y : Word k d) (z : Word n d) :
    schur L.T L.hr ((Fin.append y z) ∘ L.π) =
    schur L.T L.hr (rows L.T L.hr) *
      kernel (blocks L) (tail L) (rows L.C hd) (bottom L) y z := by sorry

theorem norm : ∑ x, ∑ y, ‖stage L x y‖^2 = 1 := by sorry

theorem center :
    ∃ c : ℝ, 0 < c ∧ stage L (rows P hd) (rows L.C hd) = (c:ℂ) := by sorry

theorem alternating : RectCorner.RightAlt L.C (stage L) := by sorry

theorem contraction (x y : Word k d) :
    stage L x y =
      (factor (blocks L) (tail L) * star (schur L.T L.hr (rows L.T L.hr)))⁻¹ *
        ∑ z : Word n d, lift (k+n) d 1 (unit L.S L.T)
          (Fin.append x z) ((Fin.append y z) ∘ L.π) := by sorry

theorem stage_eq : stage L = W1 P L.C hd := by sorry

end FourierSchur.RectImage

end
end

-- Threshold Pullback
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Residual prefix pullbacks for every threshold, Lemma D.4

Entrywise evaluation of the actual pullback U* P U through (5.6).
The length of the residual prefix depends on the recorded mask.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ThresholdPullback
open HeckeTensor HeckeCharacter HeckeEncoding HeckeFactor Matrix ThresholdBasis
open ThresholdProject ThresholdTrace
open ResidualTrace (select)
open AlphabetMask (Pair Paired Tag Mask)
open Tableaux (Word)
open HeckeSplit (Residual)
open PathMarginals (marginal prefixPath side amplitude)

variable {k n r d c m : ℕ} {t : ℝ}
variable (C : AlphabetMask.Cut r d c)

def appendWords (k n c : ℕ) : Word k c × Word n c ≃ Word (k+n) c where
  toFun p := Fin.append p.1 p.2
  invFun x := (x ∘ Fin.castAdd n, x ∘ Fin.natAdd k)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp
  right_inv x := Fin.append_castAdd_natAdd

theorem insert_append (x u : Word k c) (y : Word n c) :
    BottomPrefix.insert (Fin.append x y) u = Fin.append u y := by sorry

theorem orient_sum (b : Bool) (F : Pair k c → ℂ) :
    ∑ w, F w = ∑ x, ∑ y, F (orient b x y) := by sorry

theorem split_sum (k n : ℕ) (b : Bool) (F : Pair (k+n) c → ℂ) :
    ∑ w, F w = ∑ u : Slot k r, ∑ z : Word u.1.val d, ∑ h : Word n c, ∑ y : Word (k+n) c,
      F (orient b (Fin.append (Hecke.fill C.l C.r u.2.val z) h) y) := by sorry

theorem side_encode (b : Bool) (x y : Word k c) (p : Labels k c) :
    side b (amplitude t p) x y = encode k c t (orient b x y) p := by sorry

theorem marginal_entry (k n : ℕ) (t : ℝ) (b : Bool) (i j : Labels (k+n) c)
    (x z : Word k c) :
    marginal k n t b j i x z = ∑ h : Word n c, ∑ y : Word (k+n) c,
      encode (k+n) c t (orient b (Fin.append x h) y) j *
      star (encode (k+n) c t (orient b (Fin.append z h) y) i) := by sorry

theorem evaluate_append (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (i : Labels (k+n) c) (w : Slot k r) (z : Word w.1.val d) (h : Word n c)
    (y : Word (k+n) c) :
    filtered C k n t b a (orient b (Fin.append (Hecke.fill C.l C.r w.2.val z) h) y) i =
      ∑ u : Word w.1.val d, lift w.1.val d t (select w.1.val a) z u *
        encode (k+n) c t (orient b (Fin.append (Hecke.fill C.l C.r w.2.val u) h) y) i := by sorry

theorem measure_eq (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ) (i j : Labels (k+n) c) :
    measure C t a (marginal k n t b j i) =
      ∑ w, star (encode (k+n) c t w i) * filtered C k n t b a w j := by sorry

theorem projection_idem (k n r : ℕ) (b : Bool) (a : Fin d → ℕ) :
    IsIdempotentElem (projection k n r b a) := by sorry

theorem projection_star (k n r : ℕ) (b : Bool) (a : Fin d → ℕ) :
    (projection k n r b a)ᴴ = projection k n r b a := by sorry

theorem through_split (ht : 0 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ) :
    (U C (k+n) t)ᴴ * (projection k n r b a * U C (k+n) t) = pullback C k n t b a := by sorry

/-- Lemma D.4 for any interval cut, both words and every prefix. The
scalar on the diagonal depends on the selected original prefix shape. -/
theorem lemma_D_4 (ht : 1 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (ha : Antitone a) :
    (U C (k+n) t)ᴴ * projection k n r b a * U C (k+n) t =
      diagonal (fun p => law C t (ResidualLaw.weights (t⁻¹^2) c) a (prefixPath k n b p).1) := by sorry

/-- The one-letter probability identities use the same projection as the
arbitrary-threshold theorem. -/
theorem one_letter (E : AlphabetMask.Cut 1 d (d+1)) (ht : 0 < t)
    (k n : ℕ) (b : Bool) (a : Fin d → ℕ) :
    (U E (k+n) t)ᴴ * projection k n 1 b a * U E (k+n) t =
      ResidualPrefixes.pullback E k n t b a := by sorry

end FourierSchur.ThresholdPullback

end
end

-- Query Capacity Pack Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Exact clean compilation from letters to paired records
The retained time bits bypass every gate. The price therefore includes
neither the dimension of a reference system nor the number of terms in
the superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingCircuit RoutingRecord LabelRankBits Model NandCompiler QueryPhysical
variable {n d w t K H : ℕ}

abbrev Seq (n d : ℕ) := Fin n → Fin d
abbrev Meta (n w : ℕ) := QueryScan.Input n w × Marks n
abbrev Bundle (n d w : ℕ) := Meta n w × Raw n (Nat.clog 2 d)

def digits (u : Seq n d) (i : Fin n) := widen (u i)
def annotations (z : QueryScan.Input n w) : Meta n w := (z,QueryScan.marks z)

def bundle (key : Seq n d → QueryScan.Input n w) (u : Seq n d) : Bundle n d w :=
  (annotations (key u),output (QueryScan.marks (key u)) (digits u))

theorem digits_cost (n d : ℕ) : From (fun u : Seq n d => u) digits 0 := by sorry

theorem bundle_cost {key : Seq n d → QueryScan.Input n w}
    (hk : From (fun u => u) key K)
    (hs : From (fun z : QueryScan.Input n w => z) QueryScan.marks H) :
    From (fun u => u) (bundle key) (K+H+forward n (Nat.clog 2 d)) := by sorry

def backCost (n d : ℕ) :=
  backward n (Nat.clog 2 d) + n*(7*Nat.clog 2 d+9)

theorem recover_cost (hd : 0 < d) (key : Seq n d → QueryScan.Input n w) :
    From (bundle key) (fun u => u) (backCost n d) := by sorry

def rawFee (n d w K H : ℕ) :=
  192*(K+H+forward n (Nat.clog 2 d)+backCost n d) +
    3*(width (Seq n d)+width (Bundle n d w))

def records (key : Seq n d → QueryScan.Input n w) (τ : Bits t) (u : Seq n d) :
    RecordSet n (bits (Nat.clog 2 d)) (t+width (Meta n w)) :=
  let ℓ := layout (valid (key u)) (digits u)
  (join τ (code (annotations (key u))), ℓ, ℓ.value)

theorem initial_eq (key : Seq n d → QueryScan.Input n w) (τ : Bits t) (u : Seq n d) :
    initial (records key τ u) =
      join (join τ (code (annotations (key u)))) (code ((bundle key u).2)) := by sorry

theorem join_at {a b : ℕ} (x : Bits a) (y : Bits b) (i : Fin (a+b)) :
    join x y i = if h : i.val < a then x ⟨i.val,h⟩ else y ⟨i.val-a,by omega⟩ := by sorry

theorem assoc {a b c N : ℕ} (h : a+(b+c) ≤ N) (g : a+b+c ≤ N)
    (x : Bits a) (y : Bits b) (z : Bits c) :
    ReachPad h (ket (join x (join y z))) = ReachPad g (ket (join (join x y) z)) := by sorry

theorem code_bundle (key : Seq n d → QueryScan.Input n w) (u : Seq n d) :
    code (bundle key u) = join (code (annotations (key u))) (code (bundle key u).2) := by sorry

theorem add_controls {X : Type} {a b c G : ℕ} {x : X → Bits a}
    {y : X → Bits b} {z : X → Bits c}
    (h : Reach (fun i => ket (x i)) (fun i => ket (join (y i) (z i))) G)
    (f : X → Bits t) :
    Reach (fun i => ket (join (f i) (x i)))
      (fun i => ket (join (join (f i) (y i)) (z i))) G := by sorry

theorem on_words (hd : 0 < d) {key : Seq n d → QueryScan.Input n w}
    (hk : From (fun u => u) key K)
    (hs : From (fun z : QueryScan.Input n w => z) QueryScan.marks H) (t : ℕ) :
    Reach (fun i : Bits t × Seq n d => ket (join i.1 (code i.2)))
      (fun i => ket (initial (records key i.1 i.2))) (rawFee n d w K H) := by sorry

theorem coherent_raw {X I : Type} [Fintype I] (hd : 0 < d)
    {key : Seq n d → QueryScan.Input n w} (hk : From (fun u => u) key K)
    (hs : From (fun z : QueryScan.Input n w => z) QueryScan.marks H)
    (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (fun x => ∑ i, β x i • ket (join (time x i) (code (u x i))))
      (packedState (fun x i => records key (time x i) (u x i)) β) (rawFee n d w K H) := by sorry

end FourierSchur.QueryCapacityPack

end
end

-- Query Segments Conjugate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Conjugated physical queries use exactly the same wires and number of gates -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QuerySegmentsConjugate
open Model QueryPhysical
open scoped ComplexConjugate

variable {I : Type*} {n a k B : ℕ}

def bar (v : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => conj (v i))

theorem bar_apply (v : EuclideanSpace ℂ I) (i : I) : bar v i = conj (v i) := by sorry

theorem bar_zero : bar (0 : EuclideanSpace ℂ I) = 0 := by sorry

theorem bar_twice (v : EuclideanSpace ℂ I) : bar (bar v) = v := by sorry

theorem bar_add (u v : EuclideanSpace ℂ I) : bar (u+v) = bar u + bar v := by sorry

theorem bar_sub (u v : EuclideanSpace ℂ I) : bar (u-v) = bar u - bar v := by sorry

theorem bar_smul (c : ℂ) (v : EuclideanSpace ℂ I) : bar (c • v) = conj c • bar v := by sorry

theorem bar_norm [Fintype I] (v : EuclideanSpace ℂ I) : ‖bar v‖ = ‖v‖ := by sorry

def mirrored (U : UnitaryOn k) : UnitaryOn k where
  toFun v := bar (U (bar v))
  invFun v := bar (U.symm (bar v))
  left_inv v := by simp only [bar_twice,LinearIsometryEquiv.symm_apply_apply]
  right_inv v := by simp only [bar_twice,LinearIsometryEquiv.apply_symm_apply]
  map_add' u v := by simp only [bar_add,map_add]
  map_smul' c v := by simp [bar_smul]
  norm_map' v := by change ‖bar (U (bar v))‖ = ‖v‖; rw [bar_norm,U.norm_map,bar_norm]

def gate (g : Gate n) : Gate n := {g with U := mirrored g.U}

theorem split_bar (l : Model.Layout n k a) (v : Space n) (r : Bits a) :
    split l (bar v) r = bar (split l v r) := by sorry

theorem act_bar (g : Gate n) (v : Space n) :
    (gate g).act (bar v) = bar (g.act v) := by sorry

theorem run_bar (c : Circuit n) (v : Space n) : run (c.map gate) (bar v) = bar (run c v) := by sorry

theorem clean_bar (v : Space n) : clean n a (bar v) = bar (clean n a v) := by sorry

theorem conjugated {X : Type} {u v : X → Space n} {δ : ℝ} (h : TwoWay u v B δ) :
    TwoWay (fun x => bar (u x)) (fun x => bar (v x)) B δ := by sorry

end FourierSchur.QuerySegmentsConjugate

end
end

-- Row Recursion Price Bills
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equations (6.1), (7.1) and (5.4) for the actual slot occurrences in a
row extension. Retain the Billed witness of each circuit. In particular the
maximum tensor dimension is bounded with denominator D, not the smaller
alphabet size at the call site. No implementation of 7.1 is assumed in the
unconditional bound on any list of compiled slot circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RowRecursionPrice
open Model QueryPhysical
variable {L M u s w H p D G R : ℕ} {δ : ℝ} {lib : QueryPhysical.Library}

/-- The same local circuit witnesses the price and the norm bound, with the
gate count for tensor powers split off from the remaining elementary gates. -/
structure Ticket (lib : QueryPhysical.Library) (p D G : ℕ) (δ : ℝ) where
  key : ℕ × ℕ
  aux : ℕ
  code : Circuit (wiresCount p key.1 key.2 + aux)
  ordinary : ℕ
  calls : List ℕ
  aux_le : aux ≤ key.1 * G
  gate_le : ordinary ≤ key.1 * G
  mass_le : squares calls ≤ key.1 * G
  size_le : ∀ b ∈ calls, (b:ℝ) ≤ max 1 ((key.1:ℝ)/D)*G
  charges : Billed lib code ordinary calls
  correct : ∀ x y, idealStep p key.1 key.2 D x y →
    ‖run code (clean _ aux x) - clean _ aux y‖ ≤
      (δ + roundoff p key.1 key.2 D) * ‖x‖

theorem Ticket.inverse (a : Ticket lib p D G δ) (x y : Space (wiresCount p a.key.1 a.key.2))
    (h : idealStep p a.key.1 a.key.2 D x y) :
    ‖run (dagger a.code) (clean _ a.aux y) - clean _ a.aux x‖ ≤
      (δ + roundoff p a.key.1 a.key.2 D) * ‖x‖ := by sorry

/-- Extract the individual circuits at the actual §7 interface before
placement. Repeated slot requests result in repeated tickets. -/
theorem tickets (hc : Proposition71 lib p M s D G δ) (hd : 0 < D)
    {q : Slots} (hq : Suitable M s q) :
    ∃ l : List (Ticket lib p D G δ), l.map Ticket.key = q := by sorry

theorem accumulated (l : List (Ticket lib p D G δ)) :
    (l.map Ticket.ordinary).sum ≤ work (l.map Ticket.key)*G ∧
    squares (l.flatMap Ticket.calls) ≤ work (l.map Ticket.key)*G ∧
    (l.map Ticket.aux).sum ≤ work (l.map Ticket.key)*G := by sorry

theorem maximum (l : List (Ticket lib p D G δ))
    (hq : Suitable M s (l.map Ticket.key)) (b : ℕ) (hb : b ∈ l.flatMap Ticket.calls) :
    (b:ℝ) ≤ max 1 ((M:ℝ)/D)*G := by sorry

theorem gate_total (hR : Priced lib R) (l : List (Ticket lib p D G δ)) :
    (l.map fun a => a.code.length).sum ≤
      (l.map Ticket.ordinary).sum + squares (l.flatMap Ticket.calls)*R := by sorry

/-- Same external D for all four blocks. The sums exclude the separate
recursive encoder and the local reindexing operations outside the slots. -/
theorem eq_5_4 (h : Input L M u s w) {ts : List Table}
    (ht : List.Forall₂ (TableOK H) (changes L M u s w) ts)
    (l : List (Ticket lib p (s+w) G δ)) (hl : l.map Ticket.key = ledger (changes L M u s w) ts) :
    (l.map Ticket.ordinary).sum ≤ allowance M H*G ∧
    squares (l.flatMap Ticket.calls) ≤ allowance M H*G ∧
    (∀ b ∈ l.flatMap Ticket.calls, (b:ℝ) ≤ max 1 ((M:ℝ)/(s+w:ℕ))*G) ∧
    (l.map Ticket.aux).sum ≤ allowance M H*G ∧
    (∀ R, Priced lib R → (l.map fun a => a.code.length).sum ≤ allowance M H*G*(1+R)) := by sorry

end FourierSchur.RowRecursionPrice

end
end

-- Count Encoder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. The occupation encoder on all superpositions of the promised
arrays. The low wires contain the Gaussian grid. The high wires
initially store occupation counts and are cleared at the output. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.CountEncoder
open Model Control BitCircuit GridFlagAux
open ExactThree (ket zeroBits)
open OccupationPreparation LinearOccupationParallel LinearOccupationSort
open LinearOccupationArray (N B)
open CountBudget (slope)

variable {m κ : ℕ} {ε : ℝ}

/-- Explicit polynomial in the binary grid precision. -/
def fee (κ : ℕ) :=
  LinearOccupationArray.fee κ + CountReadout.scratch κ + CountReadout.cost κ (κ+1)

open LinearOccupationRetained (Growth var_growth const_growth add_growth mul_growth pow_growth)

theorem fee_growth : Growth fee 22 := by sorry

theorem size (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    CountArray.charge m κ (bits m) ≤ m*CountReadout.cost κ (κ+1) := by sorry

theorem encode (hm : 0 < m) (hκ : 2 ≤ κ) (hε : ε ≤ 1)
    (hs : CountBudget.budget κ (2^bits m) ≤ ε) (S : Finset (Labels m))
    (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ m*fee κ ∧ ∃ H : Circuit (N m κ+t+B m), H.length ≤ m*fee κ ∧
      (dagger H).length ≤ m*fee κ ∧ ∀ α : Labels m → ℂ,
      ‖run H (∑ x ∈ S, α x • branch (code x) (ket (zeroBits (N m κ+t)))) -
        branch (zeroBits (B m)) (clean (N m κ) t (∑ x ∈ S, α x • CountArray.output κ x))‖ ≤
          ε * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

theorem physical (hm : 1 < m) (hκ : 2 ≤ κ) {A c L : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L)
    (h : (m:ℝ) ≤ Real.exp (2*c*L)) (hk : slope A c * L ≤ (κ:ℝ))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ m*fee κ ∧ ∃ H : Circuit (N m κ+t+B m), H.length ≤ m*fee κ ∧
      (dagger H).length ≤ m*fee κ ∧ ∀ α : Labels m → ℂ,
      ‖run H (∑ x ∈ S, α x • branch (code x) (ket (zeroBits (N m κ+t)))) -
        branch (zeroBits (B m)) (clean (N m κ) t (∑ x ∈ S, α x • CountArray.output κ x))‖ ≤
          Real.exp (-A*L) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

end FourierSchur.CountEncoder

end
end

-- Shear End Aggregate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3, identifying the actual encoder with the finite cell averages

The tensor of single-coordinate averages agrees with the cell average
on all signals, including the zero occupations of the second array.
All equalities are on the actual binary Hilbert spaces.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ShearEndAggregate

open Model Control BitCircuit GridFlagAux MeasureTheory Finset
open ShearGatesWords (Block)
open ShearGatesNumbers ShearGatesReference ShearGatesPhysical ShearGatesFactors
open ShearEndWires ShearEndLayout FiniteShears
open ExactThree (zeroBits ket)
open LinearOccupationArray (N B)

variable {n p q κ t : ℕ}

theorem controls_bijective (n p : ℕ) :
    Function.Bijective (code : Block n p → Bits (controlWidth n p)) := by sorry

def controls (n p : ℕ) : Block n p ≃ Bits (controlWidth n p) :=
  Equiv.ofBijective code (controls_bijective n p)

theorem present_onto (n q : ℕ) :
    Function.Surjective (present (n:=n) (q:=q)) := by sorry

abbrev SumWidth (n κ t : ℕ) := N (modes n) κ + t + B (modes n)

def start (κ t : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (SumWidth n κ t) :=
  ∑ u ∈ s, x u • branch (code (ShearEndWires.label u)) (ket (zeroBits (N (modes n) κ + t)))

def sampled (κ : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (N (modes n) κ) :=
  ∑ u ∈ s, x u • out κ u

def stored (κ t : ℕ) (s : Finset (Levels n)) (x : Levels n → ℂ) : Space (SumWidth n κ t) :=
  branch (zeroBits (B (modes n))) (clean (N (modes n) κ) t (sampled κ s x))

theorem cell (s : Finset (Levels n)) (x : Levels n → ℂ) (j : Label n q) :
    ShearCells.amplitude j (input s x) = ∑ u ∈ s,
      x u * ShearCells.amplitude j (fun p => Shears.array u (ShearTranslation.join p)) := by sorry

theorem sample_at (hn : 1 ≤ n) (s : Finset (Levels n))
    (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) (x : Levels n → ℂ) (z : Plane n (2*κ)) :
    sampled κ s x (present z) = ShearCells.amplitude (identify n (2*κ) z) (input s x) := by sorry

def atCell (q : ℕ) (s : Finset (Levels n)) (μ : Block n p → ℂ)
    (x : Block n p → Levels n → ℂ) : Space (size n p q) :=
  vector (q:=q) (fun h j => μ h * ShearCells.amplitude j (input s (x h)))

theorem index_identify (h : Block n p) (z : Plane n q) :
    ShearGatesReference.index n p q (h, identify n q z) = code (h,z) := by sorry

theorem match_cells (hn : 1 ≤ n) (s : Finset (Levels n))
    (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) (μ : Block n p → ℂ) (x : Block n p → Levels n → ℂ)
    (h : Block n p) :
    split (flat (N (modes n) κ) (controlWidth n p))
      (rearrange (arrange n p (2*κ)) (atCell (2*κ) s μ x)) (code h) =
      μ h • sampled κ s (x h) := by sorry

abbrev widthAll (n p κ t : ℕ) := SumWidth n κ t + controlWidth n p

def register (κ t : ℕ) (s : Finset (Levels n)) (μ : Block n p → ℂ)
    (x : Block n p → Levels n → ℂ) : Space (widthAll n p κ t) :=
  (split (flat _ _)).symm (WithLp.toLp 2 (fun i =>
    μ ((controls n p).symm i) • start κ t s (x ((controls n p).symm i))))

theorem read_register (s : Finset (Levels n)) (μ : Block n p → ℂ)
    (x : Block n p → Levels n → ℂ) (h : Block n p) :
    split (flat (SumWidth n κ t) (controlWidth n p)) (register κ t s μ x) (code h) =
      μ h • start κ t s (x h) := by sorry

end FourierSchur.ShearEndAggregate

end
end

-- Tensor Rows Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. Eliminating the length register as well. The occupation
array contains the exact integral length at the final prefix endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorRows
open Finset LabelConversion BitCircuit RoutingCircuit NandCompiler
open LinearOccupationParallel (Labels)
variable {X : Type} {l a : ℕ}

theorem final_cut (y : Source l a) : cut (address y) (a*a) = y.1.val := by sorry

theorem length_price (ha : 2 ≤ a) (hl : l ≤ a^2) :
    2+a*a*(6*bits (a*a)+2) + trimPrice (l+1) ≤ budget a := by sorry

theorem length_from (ha : 2 ≤ a) (hl : l ≤ a^2) :
    From (counts (l:=l) (a:=a)) (fun y => y.1) (budget a) := by sorry

theorem encode_flat (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    From y (fun x => flat (counts (y x))) (budget a) := by sorry

theorem decode_flat (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    From (fun x => flat (counts (y x))) y (2*budget a) := by sorry

theorem clean (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    Reach (fun x => ket (code (y x))) (fun x => ket (code (flat (counts (y x)))))
      (600*budget a) := by sorry

theorem coherent (ha : 2 ≤ a) (hl : l ≤ a^2)
    (J : X → Type) [∀ x, Fintype (J x)] (y : ∀ x, J x → Source l a)
    (hy : ∀ x i, Valid (y x i)) (z : ∀ x, J x → ℂ) :
    Reach (fun x => ∑ i, z x i • ket (code (y x i)))
      (fun x => ∑ i, z x i • ket (code (flat (counts (y x i))))) (600*budget a) := by sorry

theorem flat_injective (ha : 2 ≤ a) (hl : l ≤ a^2)
    {y z : Source l a} (hy : Valid y) (hz : Valid z)
    (h : flat (counts y) = flat (counts z)) : y = z := by sorry

end FourierSchur.TensorRows

end
end

-- Tensor Call Four
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Four shared Schur calls with one coherent matrix register -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorCall
open Model SchurFront
open scoped Classical

variable {l a t : ℕ} [NeZero l] [NeZero a] {I : Type} [Fintype I]
  {P : I → Mat a → Prop} {B C δ ε : ℝ}

/-- The two Schur calls on the incoming states are reversed, with the
same wires and gates, on the outgoing states. Neither the number of
controls nor the number of tableau blocks enters the error bound. -/
theorem four_calls (ha : 2 ≤ a) (p : I → Bits t) (hp : Function.Injective p) (hδ : 0 ≤ δ)
    (h : RoutedBoth (variableSource ha) (@tableauState l a _ _) B δ)
    (mid : Routed
      (fun w : Data l a I P => controlled p (encoded ha ∘ w.src) w.weight)
      (fun w => controlled p (encoded ha ∘ w.dst) w.weight) C ε) :
    RoutedBoth
      (fun w : Data l a I P => controlled p (variableSource ha ∘ w.src) w.weight)
      (fun w => controlled p (variableSource ha ∘ w.dst) w.weight)
      (4*B+2*(exchange l a : ℝ)+C) (4*δ+ε) := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Call Small
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Capacity one, including the vacuum branch -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorCall
open Model GateBounds BitCircuit NandCompiler RoutingCircuit
open Tableaux (Shape SYT Word)
open SchurFront (variableSource VariableInput variableWord zeroWord)
open LabelConversion (Packed)
open scoped Classical

variable {a k : ℕ}

theorem tiny_card (hk : k ≤ 1) :
    (Finset.univ : Finset (Fin k × Fin k)).card = k := by sorry

def tinyShape (k : Fin 2) : Shape k.val :=
  ⟨Finset.univ,tiny_card (by omega),fun _ _ _ _ => Finset.mem_univ _⟩

theorem tiny_unique (hk : k ≤ 1) (s t : Shape k) : s = t := by sorry

theorem tiny_syt (hk : k ≤ 1) {s : Shape k} (P Q : SYT s) : P = Q := by sorry

theorem tiny_block (x : VariableInput 1 a) (r : Key 1) : block x r = x.val r.1 := by sorry

def tiny (k : Fin 2) : Header 1 := header ⟨k,tinyShape k,Bypass.rowTableau _⟩

theorem tiny_state (ha : 2 ≤ a) (x : VariableInput 1 a) :
    encoded ha x = ∑ k, ∑ y, x.val k y • ket (join (code (tiny k)) (variableWord ha k y)) := by sorry

abbrev Tiny (a : ℕ) := Fin 2 × Word 1 a

def tinySave (x : Tiny a) := (tiny x.1,x)

theorem tiny_cost (a : ℕ) : From (fun x : Tiny a => x) tinySave 0 := by sorry

theorem tiny_wire (a : ℕ) :
    Reach (fun x : Tiny a => ket (code x))
      (fun x => ket (code (tinySave x))) (exchange 1 a) := by sorry

theorem tiny_encode (ha : 2 ≤ a) :
    Reach (variableSource ha) (encoded (l:=1) ha) (exchange 1 a) := by sorry

end FourierSchur.TensorCall

end
end

-- Refine Input Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 4.2. Gate count linear in the alphabet word length.
Only the payload and the alphabet-key comparison charge that length. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineInput
open BitCircuit ElementarySize
open GateBounds (bits)

variable {n d h L b : ℕ}

def base (L : ℕ) := (6*L+7)*100000000*(5*L+1)^5 + 2*(32*L+31) + 2*oneTick L + 4

theorem tick_poly : IsPolynomial oneTick := by sorry

theorem base_poly : IsPolynomial base := by sorry

theorem cost_poly : IsPolynomial (fun L => 5*base L) := by sorry

def cost : Polynomial ℕ := cost_poly.choose

def cap (n d L : ℕ) := n*Nat.clog 2 d*base L

theorem cost_eq (n d L : ℕ) : n*Nat.clog 2 d*cost.eval L = 5*cap n d L := by sorry

theorem cap_low (hn : 2 ≤ n) (hd : 2 ≤ d) (L : ℕ) : 4 ≤ cap n d L := by sorry

theorem cap_ticks (hd : 2 ≤ d) (n L : ℕ) : n*(2*oneTick L) ≤ cap n d L := by sorry

theorem cap_flags (hd : 2 ≤ d) (n : ℕ) (hh : h ≤ 4*L) :
    n*(2*flagCost d h) ≤ cap n d L := by sorry

theorem cap_sort (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L)
    (hb : b ≤ Nat.clog 2 d + 6*L+4) : RefineSort.cost n d h b ≤ cap n d L := by sorry

theorem record_width (hh : h ≤ 4*L) (d : ℕ) :
    width (Record d h L) ≤ Nat.clog 2 d + 6*L+4 := by sorry

end FourierSchur.RefineInput

end
end

-- C Build Blocks Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Boolean gate count for the three signed blocks at one site -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildBlocks
open CBuildBase CBuildFixed BitCircuit
open CBuildLists (Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open ElementaryFixed (cost ofNatWord sub_cost)

variable {L : ℕ}

def entryBill (L : ℕ) : ℕ :=
  4 + CBuildValues.budget.eval L + cost (p L) + cost (p L) + (2*p L+4)*3

theorem static_cost (L : ℕ) (v : Scalar L) :
    HasCost (fun _ : Context L => v) (entryBill L) := by sorry

theorem negative_cost {f : Context L → Scalar L}
    (hf : HasCost f (CBuildValues.budget.eval L)) :
    HasCost (fun x => 0 - f x) (entryBill L) := by sorry

theorem negative_power_cost (L : ℕ) (b : Bool) (a : Deg L) :
    HasCost (fun x : Context L => 0 - ofNatWord (p L) ((x b).1.1.2 a)) (entryBill L) := by sorry

theorem edge_cost (L : ℕ) (b : Bool) (t s : Code L) :
    HasCost (fun x : Context L => if (x b).2 t s then 0 - one L else 0) (entryBill L) := by sorry

theorem home_cost (L : ℕ) (h : Option Bool) (i j : Lane L) :
    HasCost (fun x => home L h x i j) (entryBill L) := by sorry

theorem next_cost (L : ℕ) (d : Bool) (i j : Lane L) :
    HasCost (fun x => nextTo L d x i j) (entryBill L) := by sorry

theorem entry_cost (L : ℕ) (h : Option Bool) (k : Fin 3) (i j : Lane L) :
    HasCost (fun x => blocks L h x k i j) (entryBill L) := by sorry

theorem row_cost (L : ℕ) (h : Option Bool) (k : Fin 3) (i : Lane L) :
    HasCost (fun x => blocks L h x k i) (Fintype.card (Lane L)*entryBill L) := by sorry

theorem block_cost (L : ℕ) (h : Option Bool) (k : Fin 3) :
    HasCost (fun x => blocks L h x k)
      (Fintype.card (Lane L)*(Fintype.card (Lane L)*entryBill L)) := by sorry

theorem lane_card (L : ℕ) :
    Fintype.card (Lane L) = 1+(2+2*(((L+1)*3+1)*(100*L+1))) := by sorry

open Polynomial

def budget : Polynomial ℕ :=
  let r : Polynomial ℕ := 5000*X^2
  let c := 100000*(r+1)^4
  let e := 4 + CBuildValues.budget + c + c + (2*r+4)*3
  let n : Polynomial ℕ := 1+(2+2*(((X+1)*3+1)*(100*X+1)))
  3*(n*(n*e))

theorem budget_eval (L : ℕ) :
    budget.eval L = 3*(Fintype.card (Lane L)*(Fintype.card (Lane L)*entryBill L)) := by sorry

theorem blocks_cost (L : ℕ) (h : Option Bool) : HasCost (blocks L h) (budget.eval L) := by sorry

end FourierSchur.CBuildBlocks

end
end

-- C Build Lists Valid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each link is controlled by the flag of its target. Both traversals restart
at every list boundary even though they are shared across the entire array. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildLists
open COneLaw CBuildBase CFourKernel CFourSlots CFourCoeff CBuildScan
variable {m n L : ℕ}

abbrev Half (L : ℕ) := (SiteInfo L × SlotState L) × (Code L → Code L → Bool)
abbrev Bundle (m L : ℕ) := CBuildScan.Chain m L × (Fin m → SlotState L)

def chain (m L : ℕ) (b : Bool) (x : RawInput m L) : CBuildScan.Chain m L :=
  fun i => (CBuildPower.site L ((x i).1 b),(x i).2 b)

def snapshot (m L : ℕ) (b : Bool) (x : CBuildScan.Chain m L) : Bundle m L :=
  (x,CBuildScan.all m L b x)

def record (m L : ℕ) (b : Bool) (i : Fin m) (z : Bundle m L) : Half L :=
  (((z.1 i).1,z.2 i),if (z.1 i).2 then route L (z.2 (previous b i),(z.1 i).1)
    else fun _ _ => false)

def directional (m L : ℕ) (b : Bool) (x : RawInput m L) (i : Fin m) : Half L :=
  record m L b i (snapshot m L b (chain m L b x))

def contexts (m L : ℕ) (x : RawInput m L) (i : Fin m) : Context L :=
  fun b => directional m L b x i

variable (s : Lists m n) (hN : 32*n ≤ 2^L) (k : Fin s.count)

theorem flag (L : ℕ) (i : Fin (s.len k)) (b : Bool) :
    (chain m L b (encoded s L) (s.ix ⟨k,i⟩)).2 = decide (0 < rank b i) := by sorry

theorem state_good (b : Bool) (i : Fin (s.len k)) :
    Good (sites s hN k) b i (CBuildScan.all m L b (chain m L b (encoded s L)) (s.ix ⟨k,i⟩)) := by sorry

theorem valid (i : Fin (s.len k)) :
    Valid (sites s hN k) i (contexts m L (encoded s L) (s.ix ⟨k,i⟩)) := by sorry

end FourierSchur.CBuildLists

end
end

-- Small Prepare Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. A coherent score table is retained as the base of the binary
tree. Decisions at depth i use only the strictly earlier address bits. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallPrepare
open Model BitCircuit Finset RoutingCircuit COneFlow
open scoped Classical
variable {N L : ℕ}

def seen (z : Addr N) (n : ℕ) : Addr N :=
  fun t => if t.val < n then z t else false

theorem test_before (z y : Addr N) (i : Fin (digits N)) (b : Bool) :
    test (seen z i.val) i b y ↔ test z i b y := by sorry

theorem reading_before (x : Scores N L) (z : Addr N) (i : Fin (digits N)) :
    reading x (seen z i.val) i = reading x z i := by sorry

theorem seen_init (N L : ℕ) : From (fun z : Scores N L × Addr N => z.1)
    (fun z => (z.1,seen z.2 0)) 2 := by sorry

theorem seen_next (N L : ℕ) (i : Fin (digits N)) :
    From (fun z : Scores N L × Addr N => (z.1,seen z.2 i.val,z.2 i))
      (fun z => seen z.2 (i.val+1)) (ratioPrice N L) := by sorry

def plan (N L : ℕ) :
    Plan (fun x : Scores N L => x) (m:=digits N) (L:=L) reading 2 (ratioPrice N L)
      (Scores N L) (Addr N) where
  base x := x
  state _ := seen
  init := seen_init N L
  current i := ⟨_,ratio_cost i,fun z => reading_before z.1 z.2 i⟩
  next := seen_next N L

end FourierSchur.SmallPrepare

end
end

-- Small Cycle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The last-image coset cycle as an ordered chain of adjacent
transpositions. Each intermediate action is norm-preserving. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux YoungForm Finset
open scoped Classical
variable {k : ℕ}

theorem cycle_step (i : Fin k) :
    cycle i.castSucc = Equiv.swap i.castSucc i.succ * cycle i.succ := by sorry

theorem action_mul (r s : Perm k) (z : FourierLabel k → ℂ) :
    action (r*s) z = action r (action s z) := by sorry

theorem action_transform (r : Perm k) (z : Perm k → ℂ) :
    action r (transform z) = transform (fun g => z (r⁻¹*g)) := by sorry

theorem action_norm (r : Perm k) (z : FourierLabel k → ℂ) :
    ‖SmallYoung.input (action r z)‖ = ‖SmallYoung.input z‖ := by sorry

def partialCycle (i d : Fin (k+1)) : Perm (k+1) := cycle (max i d)

theorem start (d : Fin (k+1)) : partialCycle (Fin.last k) d = 1 := by sorry

theorem finish (d : Fin (k+1)) : partialCycle 0 d = cycle d := by sorry

theorem advance (i : Fin k) (d : Fin (k+1)) :
    partialCycle i.castSucc d =
      if d < i.succ then Equiv.swap i.castSucc i.succ * partialCycle i.succ d
      else partialCycle i.succ d := by sorry

end FourierSchur.SmallFourier

end
end

-- Schur Pad Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain the length field and the padded sorted word while changing
the layout of the two Fourier indices. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPad
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open Tableaux hiding width
open LabelConversion (digits Packed pack_cost_zero unpack_cost_zero)
open DecodeWiring (Frame Slot slot)
variable {n k d : ℕ}

abbrev Key (n d : ℕ) := Pairs n × Word n (d+n)
abbrev Port (n d : ℕ) := Fin (n+1) × Word n (d+n) × Frame n

def port (f : Pairs n → Pairs n) (x : Key n d) : Port n d :=
  (x.1.1,x.2,frame (f x.1))

theorem port_code (f : Pairs n → Pairs n) (x : Key n d) :
    code (port f x) = join (code x.1.1) (join (code x.2) ((FourierCode.code n).output (f x.1))) := by sorry

theorem write {s : ℕ} {f g : Pairs n → Pairs n}
    (hc : From (fun p : Pairs n => (p.1,frame (f p))) (fun p => (p.1,frame (g p))) s) :
    From (@port n d f) (port g) s := by sorry

def routePrice (n d : ℕ) := 192*((scanPrice n + frameBill n)+frameBill n) +
  3*(width (Port n d)+width (Port n d))

theorem route (n d : ℕ) :
    Reach (fun x : Key n d => ket (join (code x.1.1)
      (join (code x.2) ((FourierCode.code n).output x.1))))
      (fun x => ket (join (code x.1.1) (join (code x.2)
        ((FourierCode.code n).output (full x.1))))) (routePrice n d) := by sorry

theorem width_port (n d : ℕ) :
    width (Port n d) = digits n + (n*Nat.clog 2 (d+n)+(n*4+1)*digits n) := by sorry

end FourierSchur.SchurPad

end
end

-- Query Scan Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Return the scan fields to the original sites -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingCircuit RoutingRecord Capacity BitCircuit CosetRoute
open CosetCode (sortCost address Addr)
variable {n w d : ℕ}

theorem frame_cost (hn : 0 < n) (w : ℕ) :
    From (@src n w) frame (13*budget n w) := by sorry

/-- Route any field back from the stable permutation, retaining only the
requested outputs. -/
theorem unroute [NeZero d] (hd : CosetCode.w d ≤ bits n) (f : Input n w → Fin n → Fin d)
    {p : ℕ} (h : From (@frame n w) (fun z => f z ∘ perm z) p) :
    From (@frame n w) f (p+budget n w) := by sorry

theorem pair_cost (n w : ℕ) :
    From (@frame n w) (fun z i => address (pair z i)) (charge n w+budget n w) := by sorry

def counters (z : Input n w) :=
  (fun i => address (pair z i),
   fun i => idx n (before z i false),
   fun i => idx n (before z i true),
   fun i => idx n (freq z i false),
   fun i => idx n (freq z i true))

theorem counter_cost (n w : ℕ) :
    From (@frame n w) counters (7*charge n w + 5*budget n w) := by sorry

end FourierSchur.QueryScan

end
end

-- Small Rows Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The running number of drops fits the row index word. The scan
shares all previous sums, including the initial zero. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCorner BitCircuit RoutingCircuit RoutingRecord RoutingNetwork Finset
open LabelConversion (idx digits idx_val idx_le Index plus plus_idx)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ}

abbrev Profile (k : ℕ) := Fin k → Index k
def readRow (x : Profile k) (i : ℕ) : Index k := if h : i < k then x ⟨i,h⟩ else idx k 0
def dropAt (x : Profile k) (i : ℕ) : Bool := decide (readRow x (i+1) < readRow x i)
def ranks (x : Profile k) : ℕ → Index k
  | 0 => idx k 0
  | n+1 => plus (ranks x n, if dropAt x n then idx k 1 else idx k 0)

theorem read_profile (s : Shape k) (i : ℕ) :
    readRow (profile s) i = idx k (lengths s i) := by sorry

theorem drop_profile (s : Shape k) (i : ℕ) :
    dropAt (profile s) i = true ↔ lengths s (i+1) < lengths s i := by sorry

theorem rank_profile (s : Shape k) (n : ℕ) (hn : n ≤ k) :
    ranks (profile s) n = idx k (prior s n).card := by sorry

theorem read_cost (k i : ℕ) : HasCost (fun x : Profile k => readRow x i) 2 := by sorry

theorem drop_cost (k i : ℕ) :
    HasCost (fun x : Profile k => dropAt x i) (2+2+(4*digits k+5)) := by sorry

def rankStep (k : ℕ) := 2+2+(4*digits k+5) + (2+2) + digits k*3 + (6*digits k+2)

theorem rank_cost (k : ℕ) :
    HasCost (fun x : Profile k => take (k+1) (ranks x)) (2+k*rankStep k) := by sorry

end FourierSchur.SmallRows

end
end

-- Shuffle Encoding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.4 in the isometric circuit model

The target coding includes the entire pair of a content and a word. The
logical map restricts the output to pairs with matching content.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.NandCompiler
open FourierSchur.ShuffleRow FourierSchur.ShuffleControl
namespace FourierSchur.ShuffleEncoding

variable {I : Type} [Fintype I] {N k d u r : ℕ}

def encode (f : I → Bits N) (hf : Function.Injective f) : State I →ₗᵢ[ℂ] Space N where
  toFun ψ := ∑ i, ψ i • ket (f i)
  map_add' ψ φ := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
  norm_map' ψ := ShuffleLift.norm_basis f hf (fun i => ψ i)

def startBits (u r : ℕ) (μ : Contents k d) : Bits (wires k d u r) :=
  join (code μ.val) (zeros _)

def pairBits (u r : ℕ) (p : Contents k d × Letters k d) : Bits (wires k d u r) :=
  join (code p.1.val) (payload u r p.2)

theorem start_inj (k d u r : ℕ) : Function.Injective (startBits (k := k) (d := d) u r) := by sorry

theorem data_inj (k d u r : ℕ) : Function.Injective (payload (k := k) (d := d) u r) := by sorry

theorem pair_inj (k d u r : ℕ) : Function.Injective (pairBits (k := k) (d := d) u r) := by sorry

def input (k d u r : ℕ) := encode _ (start_inj k d u r)
def paired (k d u r : ℕ) := encode _ (pair_inj k d u r)
def data (k d u r : ℕ) := encode _ (data_inj k d u r)

def output (k d u r : ℕ) := (paired k d u r).comp
  ((Coset.retain k (Fin d)).comp (symmetric k (Fin d)))

theorem output_eq (u r : ℕ) (ψ : Row k d) :
    output k d u r ψ = ∑ μ, ψ μ • saved u r μ := by sorry

theorem data_eq (u r : ℕ) (ψ : Row k d) :
    data k d u r (symmetric k (Fin d) ψ) = ∑ μ, ψ μ • uniformRow u r μ := by sorry

def rowStart (k d u r : ℕ) : Row k d →ₗᵢ[ℂ] Space (body k d u r) :=
  encode (fun μ : Contents k d => payload u r μ.val)
    ((data_inj k d u r).comp Subtype.val_injective)

def rowEnd (k d u r : ℕ) := (data k d u r).comp (symmetric k (Fin d))

theorem rowStart_eq (u r : ℕ) (ψ : Row k d) :
    rowStart k d u r ψ = clean _ r (initial u ψ) := by sorry

theorem plain (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r, body k d u r ≤ MultisetShuffle.budget k d δ ∧
      Within (rowStart k d u r) (rowEnd k d u r) (MultisetShuffle.budget k d δ) δ ∧
      Within (rowEnd k d u r) (rowStart k d u r) (MultisetShuffle.budget k d δ) δ := by sorry

theorem physical (k d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ u r, wires k d u r ≤ MultisetShuffle.budget k d δ ∧
      Within (input k d u r) (output k d u r) (MultisetShuffle.budget k d δ) δ ∧
      Within (output k d u r) (input k d u r) (MultisetShuffle.budget k d δ) δ := by sorry

end FourierSchur.ShuffleEncoding

end
end

-- Tensor Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Cost of the two row-compression passes

Each pass retains the original standard tableau and its shape. The two
shuffle calls are kept explicit. All other routing and count conversions
are bounded by one polynomial in the bit width of the square array. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace FourierSchur.TensorBill
open BitCircuit TensorBundle
open TensorCall (Header)
open GateBounds (bits)
variable {l a : ℕ}

def exchange (l a : ℕ) :=
  3*(width ((Header l × Data l a) × RowWord l a) +
    width (Header l × TensorStable.Pair l a))

def routing (l a : ℕ) :=
  exchange l a + TensorStable.cost l a + 1000000000000*a^2*(Nat.clog 2 a+1)^3

def compression (l a : ℕ) (δ : ℝ) :=
  MultisetShuffle.budget l (a+1) δ + routing l a +
    MultisetShuffle.budget l ((a+1)*a) δ

def pass (l a : ℕ) (δ : ℝ) :=
  100000*l*(bits a+1) + compression l a δ +
    2000000000000*a^2*(bits a+1)^3 + 600*TensorRows.budget a

def fee (l a : ℕ) (δ : ℝ) := 2*pass l a δ

theorem exchange_bound (ha : 2 ≤ a) (hl : l ≤ a^2) :
    exchange l a ≤ 42*a^2*(Nat.clog 2 (a*a+1)+1) := by sorry

theorem powers (ha : 2 ≤ a) (hl : l ≤ a^2) {i : ℕ} (hi : i ≤ 8) :
    l*(bits a+1)^i ≤ a^2*(Nat.clog 2 (a*a+1)+1)^8 := by sorry

theorem fee_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (δ : ℝ) :
    fee l a δ ≤ 10^22*a^2*(Nat.clog 2 (a*a+1)+1)^8 +
      2*(MultisetShuffle.budget l (a+1) δ + MultisetShuffle.budget l ((a+1)*a) δ) := by sorry

end FourierSchur.TensorBill

end
end

-- Hodge Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. A uniform size budget for both alternating preparations and the signed complement -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeCircuit

def overhead (N : ℕ) := (N+1)*(Nat.clog 2 (N+1)+1)^3

def cost (N _d v : ℕ) (δ : ℝ) :=
  100000000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 +
    2*SchurFront.cosetBill N (v+N) (δ/2)

theorem estimate {N v : ℕ} (hv : v ≤ N) (d : ℕ) (δ : ℝ) :
    cost N d v δ ≤ (N+1)*(Nat.clog 2 (N+1)+1)^3 *
      (100000000000000 + 2*CosetFirst.polynomial (SchurFront.prec N (δ/2))) := by sorry

theorem image_width (N : ℕ) : CosetCode.m N ≤ 2*overhead N := by sorry

end FourierSchur.HodgeCircuit

end
end

-- Hodge Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Lifting controlled preparations with no factor depending on the number of controls -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.HodgeLift
open Model NandCompiler Control GridFlagAux ShuffleLift BitCircuit
variable {I X : Type} [Fintype I] {t n m N B : ℕ} {δ : ℝ}

theorem orthogonal (e : Layout N n t) {r s : Bits t} (hne : r ≠ s) (x y : Space n) :
    ⟪slot e r x,slot e s y⟫_ℂ = 0 := by sorry

theorem norm_sq (e : Layout N n t) (r : I → Bits t) (hr : Function.Injective r)
    (x : I → Space n) :
    ‖∑ i, slot e (r i) (x i)‖^2 = ∑ i, ‖x i‖^2 := by sorry

theorem error (e : Layout N n t) (r : I → Bits t) (hr : Function.Injective r)
    (x : I → Space n) (h : ∀ i, ‖x i‖ ≤ δ) (hδ : 0 ≤ δ)
    (a : I → ℂ) (ha : ∑ i, ‖a i‖^2 = 1) :
    ‖∑ i, a i • slot e (r i) (x i)‖ ≤ δ := by sorry

def mix (u : I → Space n) (a : X → I → ℂ) (x : X) := ∑ i, a x i • u i

theorem exact_mix {u : I → Space n} {v : I → Space m}
    (h : Reach u v B) (a : X → I → ℂ) : Reach (mix u a) (mix v a) B := by sorry

def passive (r : I → Bits t) (u : I → Space n) (i : I) :=
  slot (turn (flat t n)) (r i) (u i)

theorem coherent {u : I → Space n} {v : I → Space m}
    (h : Close u v B δ) (hδ : 0 ≤ δ) (r : I → Bits t) (hr : Function.Injective r)
    (a : X → I → ℂ) (ha : ∀ x, ∑ i, ‖a x i‖^2 = 1) :
    Close (mix (passive r u) a) (mix (passive r v) a) B δ := by sorry

theorem code_prod {A B : Type} [Encoding A] [Encoding B] (a : A) (b : B) :
    code (a,b) = join (code a) (code b) := by sorry

end FourierSchur.HodgeLift

end
end

-- Hodge Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 5.2 and (D.6). Unsigned preparation of all column orders.
A sorted input has a single occupied content block. Its support inside
the permutation register is exactly the subgroup preserving that input. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgePrepare
open Model NandCompiler BitCircuit Coset CosetCode
open RectSpec (Stab)
open SchurFront (UnitInput letters imageState cosetBill)
variable {k N v : ℕ} (hk : k ≤ N) (m : Letters k v)

def delta (x : Letters k v) : ℂ := if x = m then 1 else 0

theorem single {E : Type} [AddCommMonoid E] [Module ℂ E] (f : Letters N (v+N) → E) :
    ∑ x, CosetPad.input hk (delta m) x • f x = f (CosetPad.pad hk m) := by sorry

def basis : UnitInput N (v+N) :=
  ⟨CosetPad.input hk (delta m),by
    rw [SchurFront.input_expansion,single]
    simp [ket]⟩

theorem basis_letters : letters (basis hk m).val = ket (code (CosetPad.pad hk m)) := by sorry

theorem stabilizer_amp (hm : Monotone m) :
    amp (Stabilizer (⟨m,hm⟩ : Sorted k (Fin v))) = amp (Stab m) := by sorry

theorem recover (hm : Monotone m) (g : Perm k) :
    (Coset.recover (⟨m,hm⟩ : Sorted k (Fin v)) g).val = m ↔ m ∘ g = m := by sorry

theorem block {E : Type} [AddCommMonoid E] [Module ℂ E] (hm : Monotone m)
    (f : Sorted k (Fin v) → Perm k → E) :
    ∑ μ, ∑ g, fullJ (delta m) μ g • f μ g =
      ∑ p : Stab m, amp (Stab m) • f ⟨m,hm⟩ p.val := by sorry

theorem code_pair {A B : Type} [Encoding A] [Encoding B] (x : A) (y : B) :
    code (x,y) = join (code x) (code y) := by sorry

theorem basis_output (hm : Monotone m) :
    imageState (basis hk m).val =
      ∑ p : Stab m, amp (Stab m) •
        ket (code (CosetPad.pad hk m,images (CosetPad.perm hk p.val))) := by sorry

theorem prepare {X : Type} {N v : ℕ} (hN : 2 ≤ N) (k : X → ℕ)
    (hk : ∀ i, k i ≤ N) (m : ∀ i, Tableaux.Word (k i) v) (hm : ∀ i, Monotone (m i))
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (fun i => ket (code (CosetPad.pad (hk i) (m i))))
      (fun i => ∑ p : Stab (m i), amp (Stab (m i)) •
        ket (code (CosetPad.pad (hk i) (m i),images (CosetPad.perm (hk i) p.val))))
      (CosetCode.m N + cosetBill N (v+N) δ) δ := by sorry

end FourierSchur.HodgePrepare

end
end

-- Schur Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. From a normalized input word to coherent full-size Fourier frames -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler GateBounds BitCircuit
open Tableaux (Word)
open Coset (Sorted Perm fullJ)
open CosetCode (images)
open ShuffleLift (slot_ket)
open GridFlagAux (pack_turn)
open scoped Classical

def budget (n d : ℕ) (δ : ℝ) :=
  n*Nat.clog 2 d*CosetFirst.polynomial (Nat.clog 2 ⌈((n:ℝ)+2)/δ⌉₊+5)
    + 6*n*Nat.clog 2 d + 2715*n*Nat.clog 2 (n+1)

theorem framing (n d : ℕ) :
    Reach (fun a : UnitInput n d => imageState a.val)
      (fun a => ∑ μ : Sorted n (Fin d), ∑ g : Perm n, fullJ a.val μ g •
        ket (join (code μ.val) ((FourierCode.code n).input ⟨Fin.last n,g⟩)))
      (2709*n*Nat.clog 2 (n+1)) := by sorry

theorem price (n d : ℕ) (δ : ℝ) :
    4*n*bits n+6*n*bits d+(CosetCode.m n+cosetBill n d δ)+2709*n*Nat.clog 2 (n+1) ≤
      budget n d δ := by sorry

theorem front (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (fun a : UnitInput n d => load (SchurCode.code n d).input a.val)
      (fun a => ∑ μ : Sorted n (Fin d), ∑ g : Perm n, fullJ a.val μ g •
        ket (join (code μ.val) ((FourierCode.code n).input ⟨Fin.last n,g⟩)))
      (budget n d δ) δ := by sorry

end FourierSchur.SchurFront

end
end

-- Krovi Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix J. The single unrestricted F_n on the image-list and
entry-ordered tableau codes, with the length field fixed to n. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.Krovi
open scoped Classical
open Model Tableaux GateBounds SchurSlice NandCompiler
variable {n a : ℕ} {δ : ℝ}

def embed (x : Perm n → ℂ) : Images n → ℂ :=
  slice (A:=fun i : Fin (n+1) => Perm i.val) x

def source (x : Perm n → ℂ) : Space (W n) := load (FourierCode.code n).input (embed x)
def target (x : Perm n → ℂ) : Space (W n) :=
  load (FourierCode.code n).output (qft YoungForm.young (embed x))

theorem image_list (x : Perm n → ℂ) :
    source x = ∑ g, x g • ket ((FourierCode.code n).input ⟨Fin.last n,g⟩) := by sorry

theorem tableau_pairs (x : Perm n → ℂ) :
    target x = ∑ L : FourierLabel n, (∑ g : Perm n,
      (fourier (YoungForm.young n) L g : ℂ) * x g) •
      ket ((FourierCode.code n).output ⟨Fin.last n,L⟩) := by sorry

/-- The input ranges over all n-permutation amplitudes. There is no
width, height, or support promise within that length. -/
def Fourier (n a : ℕ) (c : Circuit (W n+a)) (δ : ℝ) : Prop :=
  ∀ x : Perm n → ℂ, ‖source x‖ = 1 →
    ‖run c (clean _ a (source x)) - clean _ a (target x)‖ ≤ δ

theorem from_full {g : ℝ} (h : (full Main.data n).has g δ) :
    ∃ a, ∃ c : Circuit (W n+a), (c.length:ℝ) ≤ g ∧ Fourier n a c δ := by sorry

theorem relative {c : Circuit (W n+a)} (hc : Fourier n a c δ) (x : Perm n → ℂ) :
    ‖run c (clean _ a (source x)) - clean _ a (target x)‖ ≤ δ * ‖source x‖ := by sorry

/-- Existence of a physical oracle, independent of any fast-QFT theorem.
Exact synthesis here is exponential and is charged only to the oracle. -/
def fullIsometry (n : ℕ) :
    Physical.support (FourierCode.code n).input →ₗᵢ[ℂ] Space (W n) where
  toFun x := load (FourierCode.code n).output
    (qft YoungForm.young (Physical.read (FourierCode.code n).input x.val))
  map_add' x y := by
    have hr : Physical.read (FourierCode.code n).input (x+y).val =
        Physical.read (FourierCode.code n).input x.val +
          Physical.read (FourierCode.code n).input y.val := rfl
    rw [hr,← Coherent.transform_apply,Matrix.mulVec_add,Coherent.transform_apply,
      Coherent.transform_apply,Physical.load_add]
  map_smul' z x := by
    have hr : Physical.read (FourierCode.code n).input (z • x).val =
        z • Physical.read (FourierCode.code n).input x.val := rfl
    rw [hr,← Coherent.transform_apply,Matrix.mulVec_smul,Coherent.transform_apply,
      Physical.load_smul,RingHom.id_apply]
  norm_map' x := by
    change ‖load (FourierCode.code n).output (qft YoungForm.young
      (Physical.read (FourierCode.code n).input x.val))‖ = _
    rw [Coherent.load_norm,Coherent.qft_norm,← Coherent.load_norm (FourierCode.code n).input,
      Physical.load_read _ x.property]
    rfl

theorem exact_oracle (hn : 2 ≤ n) :
    ∃ c : Circuit (W n + 0), c.length ≤ 90^(W n) ∧ Fourier n 0 c 0 := by sorry

end FourierSchur.Krovi

end
end

-- Schur Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Orthogonal control of a single circuit at all lengths and weights -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SchurControl
open Model Control NandCompiler GridFlagAux
open ShuffleLift (slot slot_run slot_block slot_ket)
open scoped InnerProductSpace Classical
variable {I : Type} [Fintype I] {n N t : ℕ}

def store (r : I → Bits t) (x : I → Space n) :=
  ∑ i, slot (turn (flat t n)) (r i) (x i)

def carry (t : ℕ) (c : Circuit N) := place (turn (flat t N)) c

theorem length (t : ℕ) (c : Circuit N) : (carry t c).length = c.length := by sorry

theorem energy (r : I → Bits t) (hr : Function.Injective r) (x : I → Space n) :
    ‖store r x‖^2 = ∑ i, ‖x i‖^2 := by sorry

theorem difference (h : n ≤ N) (r : I → Bits t) (hr : Function.Injective r)
    (x y : I → Space n) (c : Circuit N) :
    ‖run (carry t c) (ReachPad (Nat.add_le_add_left h t) (store r x)) -
       ReachPad (Nat.add_le_add_left h t) (store r y)‖^2 =
       ∑ i, ‖run c (ReachPad h (x i)) - ReachPad h (y i)‖^2 := by sorry

end FourierSchur.SchurControl

end
end

-- Decode Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. A physical decoder

Pre- and postprocessing are exact. The sole error is the coherent
preparation error for the adjoint operation. The second Fourier index
remains a spectator throughout this inverse preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.DecodePhysical
open Model BitCircuit NandCompiler Control
open Tableaux hiding width
open DecodeBridge
open LabelConversion (tableau)
open RefineCode (Label Tab Data tab data Prepared)
open ShuffleLift (slot slot_ket)
open GridFlagAux (turn pack_turn code_pair)
open CosetPhysical (back front)
variable {n d a K : ℕ} {δ : ℝ}

abbrev W (n d : ℕ) := width (Input n d)
abbrev Q (n d a : ℕ) := width (Data n d)+width (Tab n)+a
abbrev M (n d a : ℕ) := width (Stage n d a)
abbrev R (n d a : ℕ) := width (Tab n) + cost n d a + W n d
abbrev extra (n d a : ℕ) := M n d a + cost n d a

def layout (n d a : ℕ) : Layout (W n d + extra n d a) (Q n d a) (R n d a) :=
  nest (turn (flat (W n d) (extra n d a)))
    (nest (flat (M n d a) (cost n d a)) (flat (Q n d a) (width (Tab n))))

def held (a : ℕ) (l : SchurLabel n d) : Bits (R n d a) :=
  pack (flat (width (Tab n)+cost n d a) (W n d)) (zeros (W n d))
    (pack (flat (width (Tab n)) (cost n d a)) (zeros (cost n d a)) (code (tab l.2.2)))

theorem held_label (n d a : ℕ) :
    Function.Injective (fun l : SchurLabel n d => (held a l,tableau l)) := by sorry

theorem placement (a : ℕ) (l : SchurLabel n d) (T : Tab n) :
    slot (layout n d a) (held a l)
      (clean _ a (ket (join (code (data (tableau l))) (code T)))) =
    back (code ((((data (tableau l),T),FisherParallel.Raw.mk (zeros a)),tab l.2.2)))
      (W n d) (cost n d a) := by sorry

def srcBit (l : SchurLabel n d) (T : SYT l.1) : Bits (W n d) :=
  join (code (letters l.2.1)) ((FourierCode.code n).output ⟨Fin.last n,l.1,T,l.2.2⟩)

/-- The exact joint coset/Fourier output before the decoder. -/
def src (l : SchurLabel n d) : Space (W n d) :=
  ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
    ket (srcBit l T)

def dst (l : SchurLabel n d) : Space (W n d) := ket (endCode l)

def act (a : ℕ) (f : Label n d → Space (width (Data n d)+width (Tab n))) (l : SchurLabel n d) :=
  slot (layout n d a) (held a l) (clean _ a (f (tableau l)))

theorem in_bridge (hn : 2 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    ∃ c : Circuit (W n d + extra n d a), c.length ≤ cost n d a ∧
      ∀ l, run c (clean _ (extra n d a) (src l)) = act a RefineCode.target l := by sorry

theorem out_bridge (n d a : ℕ) :
    ∃ c : Circuit (W n d + extra n d a), c.length ≤ cost n d a ∧
      ∀ l, run c (clean _ (extra n d a) (dst l)) = act a RefineCode.source l := by sorry

theorem compile (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 ≤ δ) (hp : Prepared n d K δ) :
    ∃ a, a ≤ K ∧ ∃ c : Circuit (W n d + extra n d a),
      c.length ≤ 2*cost n d a + K ∧
      ∀ α : SchurLabel n d → ℂ,
        ‖run c (clean _ (extra n d a) (∑ l, α l • src l)) -
          clean _ (extra n d a) (∑ l, α l • dst l)‖ ≤ δ * ‖WithLp.toLp 2 α‖ := by sorry

end FourierSchur.DecodePhysical

end
end
