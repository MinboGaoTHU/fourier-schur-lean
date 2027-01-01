import Reference.Synthesis.EffectiveLibrary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.BitVec
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Reference.Foundations.GateBounds
import Reference.RepresentationTheory.SchurEncoding
import Reference.Foundations.Interpolation
import Reference.Synthesis.DenseLibrary
import Reference.Uniformity.GeneratedCircuits
import Reference.Fourier.BinaryTransform
import Reference.MainResults.TransformDefinitions
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.HarmonicAnalysis.FockExpansion
import Reference.Foundations.RegisterBlocks
import Reference.Fourier.CosetCircuits
import Reference.Foundations.FreeWords
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Reference.RepresentationTheory.YoungClassification
import Reference.Interactions.PhaseLogBounds

-- Twist Flat Chart
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # F.2. A common frame for all four sides of the truncated wedge -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFlatChart
open Set Filter
open scoped Topology

variable {A : Type*} [CStarAlgebra A] {X Y Z : ℝ → A} {a b R x t y : ℝ}

def pos (b x t : ℝ) := b+t*(x-2*b)

def F (X Y : ℝ → A) (b x t : ℝ) := (x-2*b) • (X (pos b x t)-Y (x-pos b x t))

def G (X Y Z : ℝ → A) (b x t : ℝ) :=
  Z x + Y (x-pos b x t) + t • (X (pos b x t)-Y (x-pos b x t))

def H (X Y : ℝ → A) (b x t : ℝ) :=
  (x-2*b) • (t • deriv X (pos b x t) - (1-t) • deriv Y (x-pos b x t)) +
    (X (pos b x t)-Y (x-pos b x t))

theorem cross
    (hx : HasDerivAt X (deriv X (pos b x t)) (pos b x t))
    (hy : HasDerivAt Y (deriv Y (x-pos b x t)) (x-pos b x t)) :
    HasDerivAt (fun r => F X Y b r t) (H X Y b x t) x ∧
    HasDerivAt (G X Y Z b x) (H X Y b x t) t := by sorry

theorem compatibility
    (hX : star (X (pos b x t)) = -X (pos b x t))
    (hY : star (Y (x-pos b x t)) = -Y (x-pos b x t))
    (hZ : star (Z x) = -Z x)
    (hc : Commute (X (pos b x t)-Y (x-pos b x t)) (Z x + Y (x-pos b x t))) :
    star (F X Y b x t) = -F X Y b x t ∧ star (G X Y Z b x t) = -G X Y Z b x t ∧
    Commute (F X Y b x t) (G X Y Z b x t) := by sorry

def horiz (b R : ℝ) := Ioo (2*b) (R+1)
def vert (b R : ℝ) := Ioo (-(b/(R+1))) (1+b/(R+1))

theorem bounds (hb : 0 < b) (hx : x ∈ horiz b R) (ht : t ∈ vert b R) :
    0 < pos b x t ∧ pos b x t < x := by sorry

theorem continuity (hx : ContDiffOn ℝ 1 X (Ioi 0)) (hy : ContDiffOn ℝ 1 Y (Ioi 0))
    (hz : ContDiffOn ℝ 1 Z (Ioi 0)) (hb : 0 < b) (R : ℝ) :
    ContinuousOn (Function.uncurry (F X Y b)) (horiz b R ×ˢ vert b R) ∧
    ContinuousOn (Function.uncurry (G X Y Z b)) (horiz b R ×ˢ vert b R) ∧
    ContinuousOn (Function.uncurry (H X Y b)) (horiz b R ×ˢ vert b R) := by sorry

theorem chart [Nontrivial A] (X Y Z : ℝ → A)
    (hx : ContDiffOn ℝ 1 X (Ioi 0)) (hy : ContDiffOn ℝ 1 Y (Ioi 0))
    (hz : ContDiffOn ℝ 1 Z (Ioi 0))
    (hsk : ∀ t > 0, star (X t) = -X t ∧ star (Y t) = -Y t ∧ star (Z t) = -Z t)
    (hcom : ∀ x y : ℝ, 0 < y → y < x → Commute (X y - Y (x-y)) (Z x + Y (x-y)))
    {a R b : ℝ} (hb : 0 < b) (ha : 2*b < a) (hR : a ≤ R) :
    ∃ U : ℝ → ℝ → A, ∀ x ∈ Icc a R,
      (∀ y ∈ Icc b (x-b), U x y ∈ unitary A ∧
        HasDerivAt (U x) ((X y - Y (x-y)) * U x y) y) ∧
      HasDerivAt (fun t => U t b) ((Z x + Y (x-b)) * U x b) x ∧
      HasDerivAt (fun t => U t (t-b)) ((X (x-b) + Z x) * U x (x-b)) x := by sorry

end FourierSchur.TwistFlatChart

end
end

-- Twist Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algebra of the endpoint frames in Lemma F.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFrame

open Filter Topology Set NormedSpace
open FourierSchur.Infinity FourierSchur.Connection FourierSchur.TwistNear

variable {A : Type*} [CStarAlgebra A] {X Y U V W : A}

theorem frame_add (h : Commute X Y) (t : ℝ) : frame (X+Y) t = frame X t * frame Y t := by sorry

theorem frame_mul (X : A) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    frame X (r*s) = frame X r * frame X s := by sorry

theorem frame_star (h : star X = -X) (s : ℝ) :
    star (frame X s) = exp ((-Real.log s) • X) := by sorry

theorem frame_inv (h : star X = -X) (s : ℝ) :
    frame X s⁻¹ = star (frame X s) := by sorry

theorem frame_div (h : star X = -X) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    frame X (s/r) = frame X s * star (frame X r) := by sorry

def trim (X Y M : A) (t : ℝ) : A := star (frame Y t) * M * frame X t

theorem trim_unit (hx : star X = -X) (hy : star Y = -Y) (hu : U ∈ unitary A) (t : ℝ) :
    trim X Y U t ∈ unitary A := by sorry

theorem trim_dist (hx : star X = -X) (hy : star Y = -Y) (U V : A) (t : ℝ) :
    ‖trim X Y U t - trim X Y V t‖ = ‖U-V‖ := by sorry

theorem trim_coord (hx : star X = -X) (hy : star Y = -Y) (U : A)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    trim X Y U s = trim X Y (trim X Y U (s/r)) r := by sorry

end FourierSchur.TwistFrame

end
end

-- C One Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1–C.2. The shared offline/online interface for sequential preparation. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneFlow
open Model BitCircuit RoutingCircuit

abbrev Prob (L : ℕ) := BitVec (12*L+2)

def val {L : ℕ} (p : Prob L) : ℝ := (p.toNat:ℝ) / 2^(12*L+1)

structure Plan {X I : Type} [Encoding I] {m L : ℕ}
    (input : X → I) (out : X → Bits m → Fin m → Prob L) (s t : ℕ)
    (B S : Type) [Encoding B] [Encoding S] where
  base : X → B
  state : X → Bits m → ℕ → S
  init : From (fun z : X × Bits m => input z.1)
    (fun z => (base z.1,state z.1 z.2 0)) s
  current : ∀ i : Fin m, From (fun z : X × Bits m => (base z.1,state z.1 z.2 i.val))
    (fun z => out z.1 z.2 i) t
  next : ∀ i : Fin m, From (fun z : X × Bits m => (base z.1,state z.1 z.2 i.val,z.2 i))
    (fun z => state z.1 z.2 (i.val+1)) t

end FourierSchur.COneFlow

end
end

-- Elementary Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.2. Boolean circuits for signed words and extraction of integer quotients -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ElementaryBits
open FourierSchur.BitCircuit

theorem abs_word {w : ℕ} (x : BitVec w) : |x.toInt| ≤ (2:ℤ)^w := by sorry

theorem abs_word_real {w : ℕ} (x : BitVec w) : |(x.toInt:ℝ)| ≤ (2:ℝ)^w := by sorry

theorem exact_cast {w : ℕ} (hw : 0 < w) {x : ℤ} (hx : |x| < (2:ℤ)^(w-1)) :
    (BitVec.ofInt w x).toInt = x := by sorry

theorem exact_real {w : ℕ} (hw : 0 < w) {x : ℤ} (hx : |(x:ℝ)| < (2:ℝ)^(w-1)) :
    (BitVec.ofInt w x).toInt = x := by sorry

theorem compare (w : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : BitVec w × BitVec w => decide (z.1.toInt < z.2.toInt)) (4*w+7) := by sorry

theorem subtract (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1 - z.2)
      (2 + 16*(w+1)^3 + 8*(w+1)^2) := by sorry

theorem zero_extend (w n : ℕ) :
    HasCost (fun x : BitVec w => x.setWidth n) (n*2) := by sorry

theorem shift_cost (w s : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => x.sshiftRight s) 0 := by sorry

theorem floor_shift (n : ℕ) (x : ℤ) : ⌊(x:ℝ)/2^n⌋ = x >>> n := by sorry

theorem shave_cost (w s v : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => BitVec.ofInt v ⌊(x.toInt:ℝ)/2^s⌋) 0 := by sorry

theorem signed_mul {w : ℕ} (x y : BitVec w) :
    ((x.signExtend (2*w+2)) * (y.signExtend (2*w+2))).toInt = x.toInt * y.toInt := by sorry

end FourierSchur.ElementaryBits

end
end

-- Refine Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Retained labels, physical code and sorting keys -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefineCode
open Tableaux hiding width
open Model BitCircuit NandCompiler Finset

abbrev Label (n d : ℕ) := Σ s : Shape n, SSYT s d
abbrev Data (n d : ℕ) := Fin n → (Fin n × Fin n) × Fin d
abbrev Tab (n : ℕ) := Fin n → Fin n × Fin n
abbrev Keys (n h : ℕ) := Fin n → Fin (2^h)

structure Sites (n d : ℕ) where
  letter : Fin n → Fin d
  col : Fin n → Fin n
  pos : Fin n → ℤ
  unique : ∀ i j, letter i = letter j → col i = col j → i = j
  strict : ∀ i j, letter i = letter j → col i < col j → pos i < pos j
  bound : ∀ i, -(n:ℤ) ≤ pos i ∧ pos i ≤ n

variable {n d h : ℕ}

def data (l : Label n d) : Data n d := fun i =>
  let c := SchurCode.rowMajor l.1 i
  (c.val,l.2.val c)

def tab {s : Shape n} (T : SYT s) : Tab n := fun i => (T.val.symm i).val

def sites (l : Label n d) : Sites n d where
  letter i := (data l i).2
  col i := (data l i).1.2
  pos i := content (SchurCode.rowMajor l.1 i)
  unique i j he hc := (SchurCode.rowMajor _).injective (equal_letter_strip l.2 _ _ he hc)
  strict i j he hc := by
    change col (SchurCode.rowMajor l.1 i) < col (SchurCode.rowMajor l.1 j) at hc
    have hr := Strip.same_strip_rows l.2 _ _ he hc
    unfold content
    omega
  bound i := by
    unfold content
    omega

def consecutive (l : Label n d) : Sites n d where
  letter := letters l.2
  col := id
  pos i := i.val
  unique _ _ _ h := h
  strict i j _ h := by exact_mod_cast h
  bound i := by omega

def priority (A : Sites n d) (K : Keys n h) (i : Fin n) :=
  toLex (A.letter i, toLex (K i,A.col i))

def order (A : Sites n d) (K : Keys n h) : Equiv.Perm (Fin n) :=
  Tuple.sort (priority A K)

theorem priority_injective (A : Sites n d) (K : Keys n h) :
    Function.Injective (priority A K) := by sorry

theorem priority_mono (A : Sites n d) (K : Keys n h) :
    StrictMono (priority A K ∘ order A K) := by sorry

def factor (A : Sites n d) (K : Keys n h) (z : Bits n) (i j : Fin n) : ℝ :=
  if A.letter i = A.letter j ∧ K i = K j then
    ((A.pos j + (if z j then 1 else 0) : ℝ) - (A.pos i + (if z i then 1 else 0) : ℝ)) /
      ((A.pos j:ℝ) - A.pos i)
  else 1

def layer (A : Sites n d) (K : Keys n h) (z : Bits n) : ℝ :=
  ((2:ℝ)^n)⁻¹ * ∏ i, ∏ j ∈ Ioi i, factor A K z i j

def source (l : Label n d) :=
  ket (join (code (data l)) (zeros (width (Tab n))))

def target (l : Label n d) :=
  ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T : ℂ) •
    ket (join (code (data l)) (code (tab T)))

def Prepared (n d budget : ℕ) (δ : ℝ) : Prop :=
  ∃ a, a ≤ budget ∧ ∃ c : Circuit (width (Data n d)+width (Tab n)+a),
    c.length ≤ budget ∧ ∀ ψ : Label n d → ℂ,
      ‖run c (clean _ a (∑ l, ψ l • source l)) - clean _ a (∑ l, ψ l • target l)‖ ≤
        δ * ‖WithLp.toLp 2 ψ‖

end FourierSchur.RefineCode

end
end

-- Routing Network
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. Compile the full network, including ordinary and odd-even
parallelism. The forward path emits the actual comparison bits. The
backward path does not use the order and works on arbitrary payloads. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Primitives FourierSchur.RoutingCircuit
open FourierSchur.BitCircuit (Encoding)
namespace FourierSchur.RoutingNetwork

variable {A B C X : Type} [Encoding A] [Encoding B] [Encoding C]
  {n m k s t : ℕ} {a : X → A}

def take (n : ℕ) (x : ℕ → B) : Fin n → B := fun i => x i.val

theorem combine {u : X → LogBits n} {v : X → LogBits m}
    (hu : From a u 0) (hv : From a v 0) :
    From a (fun x => joinBits (u x) (v x)) 0 := by sorry

/-- One implementation of a fixed parallel layer, including any two
unpaired endpoints. -/
theorem last_bound (n r : ℕ) :
    2*n*(if n ≤ 1 then 0 else r) ≤ 4*(n-1)*r := by sorry

theorem forward [LinearOrder B] (net : Net n) (h : Compare B k)
    (x : X → ℕ → B) (hx : ∀ i, i < n → From a (fun z => x z i) 0) :
    From a (fun z => (take n (net.run (x z)),net.trace (x z)))
      (net.cost * (5*(k+BitCircuit.width B*3))) := by sorry

theorem leftLog {u : X → LogBits (n+m)} (hu : From a u 0) :
    From a (fun x => leftBits (u x)) 0 := by sorry

theorem rightLog {u : X → LogBits (n+m)} (hu : From a u 0) :
    From a (fun x => rightBits (u x)) 0 := by sorry

theorem backward (net : Net n)
    (x : X → ℕ → B) (hx : ∀ i, i < n → From a (fun z => x z i) 0)
    (w : X → LogBits net.cost) (hw : From a w 0) :
    From a (fun z => take n (net.undo (w z) (x z))) (net.cost * (4*(BitCircuit.width B*3))) := by sorry

/-- The two directions hold for the very same trace, with no assumptions
on inputs. Each leg is an independent DAG. -/
theorem both [LinearOrder B] (net : Net n) (h : Compare B k) :
    let input := fun x : ℕ → B => take n x
    let output := fun x : ℕ → B => (take n (net.run x),net.trace x)
    From input output (net.cost * (5*(k+BitCircuit.width B*3))) ∧
    From output input (net.cost * (4*(BitCircuit.width B*3))) := by sorry

end FourierSchur.RoutingNetwork

end
end

-- Shuffle Copy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.4. Recovering and retaining the sorted word without disturbing a row -/
set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.BitCircuit
open FourierSchur.RoutingCircuit FourierSchur.Control
namespace FourierSchur.ShuffleCopy

variable {A B X : Type} [Encoding A] [Encoding B] {n m t b : ℕ}

/-- Run a Boolean circuit on a fixed subregister of a larger state. The
unselected bits are restored, even if they are not initialized. -/
theorem readout {f : X → A} {g : X → B} (h : From f g b)
    (p : Wires (width A) n) (z : X → Bits n) (hz : ∀ x, z x ∘ p = code (f x)) :
    ∃ u, u ≤ 16*b ∧ ∃ c : Circuit (n+width B+u), c.length ≤ 192*b+width B ∧
      ∀ x, run c (ket (join (join (z x) (zeros (width B))) (zeros u))) =
        ket (join (join (z x) (code (g x))) (zeros u)) := by sorry

def inject (m : ℕ) (c : Circuit n) := place (flat n m) c

theorem length (m : ℕ) (c : Circuit n) : (inject m c).length = c.length := by sorry

theorem apply_clean (m : ℕ) (c : Circuit n) (v : Space n) :
    run (inject m c) (clean n m v) = clean n m (run c v) := by sorry

def Error (c : Circuit n) (x y : Space n) (r : ℝ) := ‖run c x - y‖ ≤ r

variable {x y z : Space n} {c d : Circuit n} {r s : ℝ}

theorem Error.reverse (h : Error c x y r) : Error (dagger c) y x r := by sorry

theorem Error.trans (h : Error c x y r) (g : Error d y z s) :
    Error (c ++ d) x z (r+s) := by sorry

theorem Error.lift (h : Error c x y r) (m : ℕ) :
    Error (inject m c) (clean n m x) (clean n m y) r := by sorry

theorem Error.post (h : Error c x y r) (g : run d y = z) : Error (c ++ d) x z r := by sorry

theorem Error.weaken (h : Error c x y r) (hr : r ≤ s) : Error c x y s := by sorry

end FourierSchur.ShuffleCopy

end
end

-- Shear Gates Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Modular complex matrix arithmetic for E.3

Every complex matrix uses two little-endian matrices of two's-complement
words. Products use four instances of the fast signed multiplier of 8.2,
followed by a static truncation of each entry. The congruence lemmas
allow any intermediate computation to overflow.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.ShearGatesWords

open BitCircuit IntegerGates Rank ModularProduct
variable {n w p s : ℕ}

abbrev ZPair (n : ℕ) := ZMat n × ZMat n
abbrev Block (n w : ℕ) := Inputs n w

def pack (w : ℕ) (X : ZPair n) : Block n w := (bits w X.1, bits w X.2)
def read (x : Block n w) : ZPair n := (signed x.1,signed x.2)

theorem pack_read (x : Block n w) : pack w (read x) = x := by sorry

theorem pack_add (w : ℕ) (X Y : ZPair n) : pack w (X + Y) = pack w X + pack w Y := by sorry

theorem pack_neg (w : ℕ) (X : ZPair n) : pack w (-X) = -pack w X := by sorry

def lowProduct (z : Inputs n w) : Words n w :=
  fun i j => ∑ k, z.1 i k * z.2 k j

theorem lowProduct_bits (w : ℕ) (X Y : ZMat n) :
    lowProduct (bits w X, bits w Y) = bits w (X * Y) := by sorry

theorem lowProduct_signed (z : Inputs n w) :
    lowProduct z = bits w (signed z.1 * signed z.2) := by sorry

theorem extract_low (z : ℤ) (h : w ≤ p) :
    BitVec.extractLsb' 0 w (BitVec.ofInt p z) = BitVec.ofInt w z := by sorry

theorem lowProduct_cost (hp : HasCost (product (n:=n) (p:=w)) s) :
    HasCost (lowProduct (n:=n) (w:=w)) s := by sorry

def zmul (X Y : ZPair n) : ZPair n :=
  (X.1 * Y.1 - X.2 * Y.2, X.1 * Y.2 + X.2 * Y.1)

def bmul (X Y : Block n w) : Block n w :=
  (lowProduct (X.1,Y.1) - lowProduct (X.2,Y.2),
   lowProduct (X.1,Y.2) + lowProduct (X.2,Y.1))

theorem bmul_pack (w : ℕ) (X Y : ZPair n) :
    bmul (pack w X) (pack w Y) = pack w (zmul X Y) := by sorry

def unitCost (n w s : ℕ) : ℕ := n^2 * (wordCost w + 2) + s + 2

theorem cost_ge (n w s : ℕ) :
    n^2 * (wordCost w + 2) ≤ unitCost n w s ∧ s ≤ unitCost n w s ∧ 2 ≤ unitCost n w s := by sorry

variable {A : Type} [Encoding A]

theorem table_cost {f : A → Words n w} {t : ℕ}
    (hf : ∀ i j, HasCost (fun z => f z i j) t) (ht : t ≤ wordCost w + 2) :
    HasCost f (unitCost n w s) := by sorry

theorem add_cost {f g : A → Words n w} {a b : ℕ}
    (hf : HasCost f a) (hg : HasCost g b) :
    HasCost (fun x => f x + g x) (a + b + unitCost n w s) := by sorry

theorem neg_cost {f : A → Words n w} {a : ℕ}
    (hf : HasCost f a) : HasCost (fun x => -f x) (a + unitCost n w s) := by sorry

theorem left_real (n w : ℕ) : HasCost (fun z : Block n w × Block n w => z.1.1) 0 := by sorry

theorem left_imag (n w : ℕ) : HasCost (fun z : Block n w × Block n w => z.1.2) 0 := by sorry

theorem right_real (n w : ℕ) : HasCost (fun z : Block n w × Block n w => z.2.1) 0 := by sorry

theorem right_imag (n w : ℕ) : HasCost (fun z : Block n w × Block n w => z.2.2) 0 := by sorry

theorem basic_plus (n w s : ℕ) :
    HasCost (fun z : Block n w × Block n w => z.1 + z.2) (2 * unitCost n w s) := by sorry

theorem plus_cost {f g : A → Block n w} {a b : ℕ} (hf : HasCost f a) (hg : HasCost g b) :
    HasCost (fun x => f x + g x) (a + b + 2 * unitCost n w s) := by sorry

theorem negative_cost {f : A → Block n w} {a : ℕ} (hf : HasCost f a) :
    HasCost (fun x => -f x) (a + 2 * unitCost n w s) := by sorry

theorem basic_multiply (hp : HasCost (product (n:=n) (p:=w)) s) :
    HasCost (fun z : Block n w × Block n w => bmul z.1 z.2) (7 * unitCost n w s) := by sorry

theorem multiply_cost (hp : HasCost (product (n:=n) (p:=w)) s)
    {f g : A → Block n w} {a b : ℕ} (hf : HasCost f a) (hg : HasCost g b) :
    HasCost (fun x => bmul (f x) (g x)) (a + b + 7 * unitCost n w s) := by sorry

def widen (w : ℕ) (X : Block n p) : Block n w := pack w (read X)

theorem widen_cost (hp : 1 ≤ p) : HasCost (widen (n:=n) (p:=p) w) 0 := by sorry

end FourierSchur.ShearGatesWords

end
end

-- Effective Library Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Subroutine calls for finite stack machines
A caller adds disjoint stack banks and translates a halt into a return.
Each simulated transition uses exactly one transition of the caller.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.EffectiveLibraryFrame
open Computability Turing StateTransition Model.Generation

abbrev Machine := TM2ComputableAux Γ' Γ'
abbrev Stack {K : Type} (Γ : K → Type) := ∀ k, List (Γ k)

def Runs {X : Type} (f : X → Option X) (b : ℕ) (x y : X) : Prop :=
  Nonempty (EvalsToInTime f x (some y) b)

variable {X Y : Type} {f : X → Option X} {b c : ℕ} {x y z : X}

theorem Runs.step (h : f x = some y) : Runs f 1 x y := by sorry

theorem Runs.trans (h : Runs f b x y) (g : Runs f c y z) : Runs f (b+c) x z := by sorry

theorem Runs.mono (h : Runs f b x y) (hbc : b ≤ c) : Runs f c x y := by sorry

theorem exact_induction (P : ℕ → X → X → Prop)
    (hr : ∀ x, P 0 x x)
    (hs : ∀ n x y z, f x = some y → P n y z → P (n+1) x z)
    (h : (flip bind f)^[b] (some x) = some y) : P b x y := by sorry

theorem Runs.lift (h : Runs f b x y) (g : Y → Option Y) (e : X → Y)
    (hs : ∀ u v, f u = some v → g (e u) = some (e v)) : Runs g b (e x) (e y) := by sorry

/-- A finite machine can push only a fixed number of letters in one transition. -/
def writes {K : Type} {Γ : K → Type} {L S : Type} : TM2.Stmt Γ L S → ℕ
  | .push _ _ q => writes q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => writes q
  | .branch _ q r => max (writes q) (writes r)
  | .goto _ | .halt => 0

theorem step_growth {K : Type} [DecidableEq K] {Γ : K → Type} {L S : Type}
    (q : TM2.Stmt Γ L S) (v : S) (s : Stack Γ) (k : K) :
    ((TM2.stepAux q v s).stk k).length ≤ (s k).length + writes q := by sorry

def pace (M : FinTM2) : ℕ :=
  let _ := M.ΛFin
  Finset.univ.sup (fun l => writes (M.m l))

theorem machine_growth (M : FinTM2) (s t : TM2.Cfg M.Γ M.Λ M.σ) (k : M.K)
    (h : Runs (TM2.step M.m) b s t) :
    (t.stk k).length ≤ (s.stk k).length + pace M * b := by sorry

def Prints (M : Machine) (x y : Tape) (b : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) b)

theorem Prints.length {M : Machine} {a d : Tape} (h : Prints M a d b) :
    d.length ≤ a.length + pace M.tm * b := by sorry

variable {K : Type} {Γ : K → Type} {L S : Type} {M : FinTM2}

/-- The calling convention for one bank of the combined machine. -/
structure Frame (M : FinTM2) {K : Type} (Γ : K → Type) (L S : Type) where
  index : M.K → K
  letter : ∀ i, M.Γ i ≃ Γ (index i)
  label : Option M.Λ → L
  save : M.σ → S
  read : S → M.σ
  read_save : ∀ v, read (save v) = v

variable (e : Frame M Γ L S)

def Frame.translate : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt Γ L S
  | .push i f q => .push (e.index i) (fun s => e.letter i (f (e.read s))) (Frame.translate q)
  | .peek i f q => .peek (e.index i)
    (fun s a => e.save (f (e.read s) (a.map (e.letter i).symm))) (Frame.translate q)
  | .pop i f q => .pop (e.index i)
    (fun s a => e.save (f (e.read s) (a.map (e.letter i).symm))) (Frame.translate q)
  | .load f q => .load (fun s => e.save (f (e.read s))) (Frame.translate q)
  | .branch f q r => .branch (fun s => f (e.read s)) (Frame.translate q) (Frame.translate r)
  | .goto f => .goto (fun s => e.label (some (f (e.read s))))
  | .halt => .goto (fun _ => e.label none)

structure Storage [DecidableEq K] (e : Frame M Γ L S) where
  store : Stack M.Γ → Stack Γ
  at_index : ∀ s i, store s (e.index i) = (s i).map (e.letter i)
  update : ∀ s i w, store (Function.update s i w) =
    Function.update (store s) (e.index i) (w.map (e.letter i))

variable [DecidableEq K] (st : Storage e)

def Frame.embed (st : Storage e) (u : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg Γ L S :=
  ⟨some (e.label u.l),e.save u.var,st.store u.stk⟩

theorem Frame.step (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : Stack M.Γ) :
    TM2.stepAux (e.translate q) (e.save v) (st.store s) =
      e.embed st (TM2.stepAux q v s) := by sorry

theorem Frame.simulate (F : L → TM2.Stmt Γ L S)
    (hF : ∀ l, F (e.label (some l)) = e.translate (M.m l))
    {u v : TM2.Cfg M.Γ M.Λ M.σ} (h : Runs (TM2.step M.m) b u v) :
    Runs (TM2.step F) b (e.embed st u) (e.embed st v) := by sorry

end FourierSchur.EffectiveLibraryFrame

end
end

-- Design Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Exact local synthesis on a short interval

The column-elimination circuit uses no ancillas. Move one endpoint of
each nonlocal pair along the path and undo the moves after applying the
two-qubit gate. A one-qubit gate uses the identity on its neighbour.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignLocal
open Model
open Control (pack pack_left pack_right split_pack nest nested_action)
variable {b k a : ℕ}

def evaluate (c : List (Letter b)) : UnitaryOn b :=
  (c.map fun p => place b p.1 p.2).prod

theorem evaluate_append (c d : List (Letter b)) :
    evaluate (c++d) = evaluate c * evaluate d := by sorry

theorem evaluate_one (p : Letter b) : evaluate [p] = place b p.1 p.2 := by sorry

theorem on_edge (e : Layout b k a) (U : UnitaryOn k) (i : Fin (b-1))
    (h : ∀ j, i.val ≤ (e (.inl j)).val ∧ (e (.inl j)).val ≤ i.val+1) :
    ∃ V : UnitaryOn 2, place b i V = extend e U := by sorry

def swap (i j : Fin b) : UnitaryOn b :=
  Toffoli.perm (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool))

theorem swap_apply (i j : Fin b) (ψ : Space b) (x : Bits b) :
    swap i j ψ x = ψ (x ∘ Equiv.swap i j) := by sorry

theorem swap_extend (e : Layout b 2 a) :
    extend e (swap 0 1) = swap (e (.inl 0)) (e (.inl 1)) := by sorry

theorem split_swap (e : Layout b k a) (i j : Fin b) (ψ : Space b) (t : Bits a) :
    split e (swap i j ψ) t = split (e.trans (Equiv.swap i j)) ψ t := by sorry

theorem move (e : Layout b k a) (U : UnitaryOn k) (i j : Fin b) :
    swap i j * extend (e.trans (Equiv.swap i j)) U * swap i j = extend e U := by sorry

def gap (i j : Fin b) := (i.val - j.val) + (j.val - i.val)

theorem swap_one (i j : Fin b) (h : gap i j = 1) :
    ∃ p : Letter b, place b p.1 p.2 = swap i j := by sorry

theorem step (i j : Fin b) (h : 1 < gap i j) :
    ∃ m : Fin b, gap i m = 1 ∧ m ≠ j ∧ gap m j + 1 = gap i j := by sorry

theorem pair (U : UnitaryOn 2) (s : ℕ) (e : Layout b 2 a)
    (hs : gap (e (.inl 0)) (e (.inl 1)) ≤ s+1) :
    ∃ c : List (Letter b), c.length ≤ 2*s+1 ∧ evaluate c = extend e U := by sorry

theorem single (hb : 2 ≤ b) (e : Layout b 1 a) (U : UnitaryOn 1) :
    ∃ p : Letter b, place b p.1 p.2 = extend e U := by sorry

theorem gate (hb : 2 ≤ b) (g : Gate b) :
    ∃ c : List (Letter b), c.length ≤ 2*b-3 ∧ evaluate c = g.act := by sorry

theorem compile (hb : 2 ≤ b) (d : Circuit b) :
    ∃ c : List (Letter b), c.length ≤ (2*b-3)*d.length ∧ evaluate c = run d := by sorry

theorem line_bound (b : ℕ) : 2*b ≤ 2^b := by sorry

/-- Exact universality of adjacent pairs with an explicit exponential bound.
The product convention agrees with multiplication in the unitary group. -/
theorem synthesize (hb : 2 ≤ b) (U : UnitaryOn b) :
    ∃ c : List (Fin (b-1) × UnitaryOn 2), c.length ≤ 256^b ∧
      (c.map (fun p => place b p.1 p.2)).prod = U := by sorry

def physical (c : List (Letter b)) : Circuit b := (c.map localGate).reverse

theorem physical_run (c : List (Letter b)) : run (physical c) = evaluate c := by sorry

theorem synthesize_circuit (hb : 2 ≤ b) (U : UnitaryOn b) :
    ∃ c : Circuit b, c.length ≤ 256^b ∧ run c = U ∧
      ∀ g ∈ c, ∃ i : Fin (b-1), ∃ V, g = localGate (i,V) := by sorry

theorem matrix (hb : 2 ≤ b) (U : ExactThree.UnitaryMatrix b) :
    ∃ c : List (Letter b), c.length ≤ 256^b ∧ evaluate c = ExactThree.ofMatrix U := by sorry

abbrev Special := {V : UnitaryOn 2 // LinearMap.det V.toLinearEquiv.toLinearMap = 1}

def unit (p : Letter b) : Fin (b-1) × Special :=
  (p.1,⟨SpecialNormalize.normalized p.2,SpecialNormalize.normalized_det p.2⟩)

theorem apply_unit (p : Letter b) (x : Space b) :
    place b (unit p).1 (unit p).2.val x =
      SpecialNormalize.phase p.2 • place b p.1 p.2 x := by sorry

theorem special_word (w : List (Letter b)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space b,
      ((w.map unit).map (fun p => place b p.1 p.2.val)).prod x = z • evaluate w x := by sorry

/-- Normalizing every local determinant costs no gates and leaves a single
global phase independent of the input. -/
theorem synthesize_special (hb : 2 ≤ b) (U : UnitaryOn b) :
    ∃ c : List (Fin (b-1) × {V : UnitaryOn 2 // LinearMap.det V.toLinearEquiv.toLinearMap = 1}),
      c.length ≤ 256^b ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space b,
        (c.map (fun p => place b p.1 p.2.val)).prod x = z • U x := by sorry

/-- Explicit polynomial overhead for an interval of logarithmic size. -/
theorem interval_cost {t r : ℕ} (ht : 1 ≤ t) (hr : b ≤ r*Nat.clog 2 (t+1)) :
    256^b ≤ (2*t)^(8*r) := by sorry

end FourierSchur.DesignLocal

end
end

-- C Build Blank Probability
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Applying the single-list estimate at a position of the joint
conditioning problem. No extra loss arises from joining the lists. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}
open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

variable [Fintype ι] [DecidableEq ι] (A : Bands s ι) {L N : ℕ}

theorem output_cond (h : ∀ b, Stable (A b) L) (hN : 32*n ≤ N)
    (u v : ι) {ε : ℝ}
    (ha : ∀ b p i, |CTwoSystem.output (A b) p i u v -
      estimate (s.nodes b) (N:ℝ) p (Ioi i) i| ≤ ε)
    (p : Bits m) (i : Fin m) :
    |CTwoSystem.output (fuse s A) p i u v - COneLaw.cond s N p i| ≤ ε := by sorry

theorem precision_preserved (h : ∀ b, Stable (A b) L) (hN : 32*n ≤ N)
    (u v : ι)
    (ha : ∀ b p i, |CTwoSystem.output (A b) p i u v -
      estimate (s.nodes b) (N:ℝ) p (Ioi i) i| ≤ 1/(N:ℝ)^20) :
    Stable (fuse s A) L ∧ ∀ p i,
      |CTwoSystem.output (fuse s A) p i u v - COneLaw.cond s N p i| ≤ 1/(N:ℝ)^20 := by sorry

end FourierSchur.CBuildBlank

end
end

-- C Build Blank Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identity blanks for the concatenated band. The selected inverse
entries do not change. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}
open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

variable [DecidableEq ι] [Fintype ι] {L : ℕ}

theorem padded_lists (A : Bands s ι)
    (h : ∀ b p U J, Interval J → Bounds (full (A b) p U J) (scale L))
    {k : ℕ} (e : Fin m → Fin k) (he : StrictMono e)
    (p : Bits m) (U : Finset (Fin m)) (J : Finset (Fin k)) (hJ : Interval J) :
    Bounds (restrict (enlarged e (original (fuse s A) p U)) J) (scale L) := by sorry

theorem padded_output (A : Bands s ι) (h : ∀ b, Stable (A b) L)
    {k : ℕ} (e : Fin m → Fin k) (he : StrictMono e)
    (p : Bits m) (b : Fin s.count) (j : Fin (s.len b)) (u v : ι) :
    let i := s.ix ⟨b,j⟩
    (restrict (enlarged e (original (fuse s A) p (Ici i))) univ)⁻¹
      (idx (e i) u) (idx (e i) v) / 2 =
      CTwoSystem.output (A b) (s.read p b) j u v := by sorry

end FourierSchur.CBuildBlank

end
end

-- Fock Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual pulses in Lemma 7.2
Apply (7.4), including the change of alphabet basis, to both words.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockPhysical

open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields
open FourierSchur.FockWords FourierSchur.Collective FourierSchur.FockCoupling
open FourierSchur.FockBasis FourierSchur.FockLie FourierSchur.FockExpansion

variable {S : Type*} {g r : ℕ}

def oscillatorBlock (S : Type*) (g r : ℕ) (a p : Bool) :
    Full (Op (Register S g r)) g r :=
  if a then raw₂ (fun k v => raw S p (Sum.inr (k,v) : Entry g r))
  else raw₁ (fun u k => raw S p (Sum.inl (u,k) : Entry g r))

def H (A : FockCoupling.Units S g r) (a p c : Bool) : Op (Register S g r) :=
  J A (change (if a then M₂ _ g r else M₁ _ g r)
    (phase (if c then Complex.I else 1) (oscillatorBlock S g r a p)))

variable [DecidableEq S]

def representation (g r : ℕ) (s : Finset S) (d : Bool) : FockCoupling.Units S g r :=
  if d then dual (wordUnits (Occupation g r) s) else wordUnits (Occupation g r) s

theorem rep_adjoint (s : Finset S) (d : Bool) :
    AdjointUnits (representation g r s d) := by sorry

theorem word_creator (a : S) (u v : Alphabet g r) (m : Entry g r × Bool) :
    Commute (wordSite (Occupation g r) a u v) (create m) := by sorry

theorem word_annihilator (a : S) (u v : Alphabet g r) (m : Entry g r × Bool) :
    Commute (wordSite (Occupation g r) a u v) (star (create m)) := by sorry

theorem word_raw (a : S) (u v : Alphabet g r) (p : Bool) (e : Entry g r) :
    Commute (wordSite (Occupation g r) a u v) (raw S p e) := by sorry

theorem word_oriented (s : Finset S) (d a p : Bool) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (representation g r s d u v) (oriented S a p i j) := by sorry

/-- The nonzero block formula for each skew generator is exactly (7.4). -/
theorem physical_pulse (s : Finset S) (d a p c : Bool) :
    (-Complex.I) • H (representation g r s d) a p c =
      pulse (representation g r s d) a p c := by sorry

theorem physical_skew (s : Finset S) (d a p c : Bool) :
    star ((-Complex.I) • H (representation g r s d) a p c) =
      -((-Complex.I) • H (representation g r s d) a p c) := by sorry

def elementary (s t : Finset S) (d : Bool) (x : Op (Register S g r)) : Prop :=
  ∃ a p c, x = (-Complex.I) • H (representation g r s false) a p c ∨
    x = (-Complex.I) • H (representation g r t d) a p c

theorem elementary_iff (s t : Finset S) (d : Bool) :
    elementary (g := g) (r := r) s t d =
      Allowed (representation g r s false) (representation g r t d) := by sorry

/-- Last assertion of Lemma 7.2 in terms of the pre-conjugation fields. -/
theorem physical_expansion (s t : Finset S) (d : Bool) :
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Register S g r)),
      Fintype.card I = 128 ∧ (∀ i, Signed (elementary s t d) 4 (f i)) ∧
      (-Complex.I) • interaction (representation g r s false) (representation g r t d) =
        (64:ℂ)⁻¹ • ∑ i, f i := by sorry

end FourierSchur.FockPhysical

end
end

-- Krovi Channel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix J. The physical Schur isometry in diamond norm,
with the clean ancillas either retained or traced out. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.Krovi
open Model GateBounds Control
open Physical (Source Target)
variable {n d a : ℕ} {ε : ℝ}

abbrev B (n d : ℕ) := (SchurCode.code n d).wires

def start (n d a : ℕ) : Source n d →ₗᵢ[ℂ] Space (B n d+a) :=
  (clean _ a).comp (Source n d).subtypeₗᵢ

def finish (n d a : ℕ) : Source n d →ₗᵢ[ℂ] Space (B n d+a) :=
  (clean _ a).comp (Bridge.ideal n d)

section Generic
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {m : ℕ}

def channels (m a : ℕ) (u v : E →ₗᵢ[ℂ] Space (m+a)) (ε : ℝ) : Prop :=
  Diamond.diamond u.toContinuousLinearMap v.toContinuousLinearMap ≤ ε ∧
  DiamondDual.reducedDiamond
    (((split (flat m a)).toLinearIsometry.comp u).toContinuousLinearMap)
    (((split (flat m a)).toLinearIsometry.comp v).toContinuousLinearMap) ≤ ε

theorem channels_le (u v : E →ₗᵢ[ℂ] Space (m+a)) (he : 0 ≤ ε)
    (h : ∀ x, ‖x‖ = 1 → ‖u x - v x‖ ≤ ε/2) : channels m a u v ε := by sorry

end Generic

/-- The same circuit and its adjoint, on the true source and target
supports. Every reference dimension is allowed in each assertion. -/
def Accurate (n d a : ℕ) (c : Circuit (B n d+a)) (ε : ℝ) : Prop :=
  channels (E:=↥(Source n d)) (B n d) a ((run c).toLinearIsometry.comp (start n d a)) (finish n d a) ε ∧
  channels (E:=↥(Target n d)) (B n d) a
    ((run (dagger c)).toLinearIsometry.comp ((clean _ a).comp (Target n d).subtypeₗᵢ))
    ((start n d a).comp (Physical.unitary n d).symm.toLinearIsometry) ε

theorem accurate (c : Circuit (B n d+a)) (he : 0 ≤ ε)
    (hc : CleanImplements c (Source n d) (Bridge.ideal n d) (ε/2)) :
    Accurate n d a c ε := by sorry

theorem channel_of_task {g : ℝ} (he : 0 ≤ ε)
    (h : (schur Main.data n d).has g (ε/2)) :
    ∃ a, ∃ c : Circuit (B n d+a), (c.length:ℝ) ≤ g ∧ Accurate n d a c ε := by sorry

end FourierSchur.Krovi

end
end

-- Bypass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ideal four Schur calls in Figure 4. Arbitrary complex word amplitudes
and arbitrary letter matrices, with the actual row-reading tableau. -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks
noncomputable section
namespace FourierSchur.Bypass

variable {k d : ℕ} {s t : Shape k}

def rowTableau (s : Shape k) : SYT s :=
  ⟨(SchurCode.rowMajor s).symm, by
    intro a b h
    apply (SchurCode.rowMajor_order s).lt_iff_lt.mp
    simp only [Equiv.apply_symm_apply]
    exact Prod.Lex.toLex_strictMono (show a.val < b.val from h)⟩

def substitute (x : words k d) (P : SYT s) (l : SchurLabel k d) : ℂ :=
  if h : l.1 = s then
    if l.2.2 = rowTableau l.1 then S k d x ⟨s,h ▸ l.2.1,P⟩ else 0
  else 0

def encode (x : words k d) (P : SYT s) : words k d := (S k d).symm (substitute x P)
abbrev Retained (k d : ℕ) := ∀ s : Shape k, SYT s → words k d

def decode (y : Retained k d) : words k d :=
  (S k d).symm (fun l => S k d (y l.1 l.2.2) ⟨l.1,l.2.1,rowTableau l.1⟩)

theorem retained (x : words k d) (P : SYT s) (G : SSYT s d) (Q : SYT s) :
    S k d (encode x P) ⟨s,G,Q⟩ =
      if Q = rowTableau s then S k d x ⟨s,G,P⟩ else 0 := by sorry

theorem other (x : words k d) (P : SYT s) (H : SSYT t d) (Q : SYT t) (hne : t ≠ s) :
    S k d (encode x P) ⟨t,H,Q⟩ = 0 := by sorry

theorem restored (x : words k d) : decode (fun _ P => encode x P) = x := by sorry

theorem action (U : Matrix (Fin d) (Fin d) ℂ) (x : words k d) (P : SYT s) :
    tensor k U (encode x P) = encode (tensor k U x) P := by sorry

theorem four_calls (U : Matrix (Fin d) (Fin d) ℂ) (x : words k d) :
    decode (fun _ P => tensor k U (encode x P)) = tensor k U x := by sorry

theorem row_entry (T Q : SYT s) (i j : Fin k) (h : i.val + 1 = j.val)
    (hr : row (T.val.symm i) = row (T.val.symm j)) :
    generator s i j Q T = if Q = T then 1 else 0 := by sorry

theorem row_fixed (x : words k d) (P : SYT s) (i j : Fin k)
    (h : i.val + 1 = j.val)
    (hr : row (SchurCode.rowMajor s i) = row (SchurCode.rowMajor s j)) :
    slots (Equiv.swap i j) (encode x P) = encode x P := by sorry

theorem block_inner (x y : words k d) (P : SYT s) :
    Coset.ip (encode x P) (encode y P) =
      ∑ G : SSYT s d, star (S k d x ⟨s,G,P⟩) * S k d y ⟨s,G,P⟩ := by sorry

theorem isometry (x y : words k d) :
    ∑ s : Shape k, ∑ P : SYT s, Coset.ip (encode x P) (encode y P) = Coset.ip x y := by sorry

end FourierSchur.Bypass

end
end

-- Refinement Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 3.1. The entire positive refinement vector under length padding

The padded word is the word used by the coset isometry. The refinement
correspondence includes all nonzero coordinates, even for k = 0 and k = n.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux Finset

variable {k n d : ℕ} {s : Shape k} (hn : k ≤ n) (G : SSYT s d)

theorem pad_refinement (T : SYT s) (ht : Refines G T) :
    CosetPad.pad hn (letters G) ∘ (syt hn T).val = (ssyt hn G).val := by sorry

theorem letters_eq : letters (ssyt hn G) = CosetPad.pad hn (letters G) := by sorry

theorem letters_val (i : Fin n) :
    (letters (ssyt hn G) i).val =
      if hi : i.val < k then (letters G ⟨i.val,hi⟩).val else d + i.val := by sorry

theorem letters_old (i : Fin k) :
    (letters (ssyt hn G) (Fin.castLE hn i)).val = (letters G i).val := by sorry

theorem letters_eq_iff (i j : Fin k) :
    letters (ssyt hn G) (Fin.castLE hn i) = letters (ssyt hn G) (Fin.castLE hn j) ↔
      letters G i = letters G j := by sorry

theorem letters_singleton (i j : Fin n) (hi : k ≤ i.val)
    (he : letters (ssyt hn G) i = letters (ssyt hn G) j) : i = j := by sorry

theorem refines_iff (T : SYT s) :
    Refines G T ↔ Refines (ssyt hn G) (syt hn T) := by sorry

theorem image (U : SYT (shape hn s)) (hu : Refines (ssyt hn G) U) :
    ∃ T : SYT s, syt hn T = U := by sorry

theorem refinement_equiv (U : SYT (shape hn s)) :
    Refines (ssyt hn G) U ↔ ∃ T : SYT s, Refines G T ∧ syt hn T = U := by sorry

variable {R : YoungSystem k} {R' : YoungSystem n}

theorem coeff (v : Positive R G) (w : Positive R' (ssyt hn G)) (T : SYT s) :
    w.coeff (syt hn T) = v.coeff T := by sorry

theorem off (w : Positive R' (ssyt hn G)) (U : SYT (shape hn s))
    (hu : U ∉ Set.range (syt hn (s:=s))) : w.coeff U = 0 := by sorry

theorem vector (v : Positive R G) (w : Positive R' (ssyt hn G))
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (F : SYT (shape hn s) → E) :
    (∑ U, w.coeff U • F U) = ∑ T, v.coeff T • F (syt hn T) := by sorry

end FourierSchur.RefinementPad

end
end

-- Grid Moments
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Exact exponential moments and pointwise bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open MeasureTheory
open scoped Real
namespace FourierSchur.GridMoments
open FourierSchur.GridGaussian FourierSchur.GridDeficit FourierSchur.WaveDerivative
open FourierSchur.Shears

theorem real_half_moment :
    (∫ x : ℝ, Real.exp (x^2/2) * ‖gaussian x‖^2) = √2 := by sorry

theorem scaled_occupation (u : ℕ) (z : ℂ) :
    Real.exp (‖z‖^2/2) * ‖occupation u z‖^2 =
      2^u * ‖occupation u ((√2)⁻¹ • z)‖^2 := by sorry

theorem complex_half_moment (u : ℕ) :
    (∫ z : ℂ, Real.exp (‖z‖^2/2) * ‖occupation u z‖^2) = 2^(u+1) := by sorry

theorem plane_half_moment (u : ℕ) :
    (∫ p : ℝ × ℝ, Real.exp ((p.1^2+p.2^2)/2) * ‖wave u p‖^2) = 2^(u+1) := by sorry

theorem gaussian_modulus (x : ℝ) : ‖gaussian x‖ ≤ 1 := by sorry

theorem occupation_modulus (u : ℕ) (z : ℂ) : ‖occupation u z‖ ≤ 1 := by sorry

theorem gaussian_gradient (x : ℝ) : ‖-(x • gaussian x)‖ ≤ 2 := by sorry

theorem wave_gradient (u : ℕ) {v : ℂ} (hv : ‖v‖ = 1) (p : ℝ × ℝ) :
    ‖directional u v p‖ ≤ 2 * ((u:ℝ)+1) := by sorry

end FourierSchur.GridMoments

end
end

-- Gaussian Preparation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.1. Physical Gaussian preparation

We use the finite-rank polynomial approximation and compress it directly.
There is no postselection and there are no garbage wires. Both ascending
indices and signed residues are supported. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.GaussianPreparation
open FourierSchur.Model FourierSchur.MPS FourierSchur.MPSCoordinates
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridWindow
open FourierSchur.ExactThree (ket zeroBits)

def realCost (κ : ℕ) : ℕ := lineCost (2*κ) (122*(κ+3))

def occupationCost (κ u : ℕ) : ℕ := planeCost (2*κ) (122*(κ+u+3))

def realState (κ : ℕ) : Space (2*κ) :=
  line (2*κ) (lineSample (2^(2*κ)/2) (spacing (2^(2*κ))))

def occupationState (κ u : ℕ) : Space (2*κ+2*κ) :=
  plane (2*κ) (planeSample u (2^(2*κ)/2) (spacing (2^(2*κ))))

theorem gaussian_circuit (κ : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ), c.length ≤ realCost κ ∧
      ‖run c (ket (zeroBits (2*κ))) - realState κ‖ ≤ 5 * spacing (2^(2*κ)) := by sorry

/-- A final high-bit flip converts the output to the Fourier circuit's
signed representation. -/
theorem gaussian_signed (κ : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ), c.length ≤ realCost κ + 1 ∧
      ‖run c (ket (zeroBits (2*κ))) - BinaryQFT.encode (2*κ)
        (fun j => encode (spacing (2^(2*κ))) gaussian (signed j))‖ ≤
       5 * spacing (2^(2*κ)) := by sorry

theorem occupation_circuit (κ u : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ+2*κ), c.length ≤ occupationCost κ u ∧
      ‖run c (ket (zeroBits (2*κ+2*κ))) - occupationState κ u‖ ≤
        2 * tolerance κ + |1 - ‖occupationState κ u‖| := by sorry

end FourierSchur.GaussianPreparation

end
end

-- MPS Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Retaining an occupation register

The control occupies the high wires. We prove the estimate on the
entire input space of coherent control amplitudes. A spectator register
may remain entangled with that input. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MPSControl
open FourierSchur.Model FourierSchur.Control FourierSchur.MPSCoordinates
open FourierSchur.ExactThree (ket ket_norm zeroBits)
open FourierSchur.MPS
open Polynomial

variable {n a m r K : ℕ}

/-- The control wires remain in the same position after the preparation. -/
def loaded (v : Bits a → Space n) (α : Space a) : Space (n+a) :=
  (split (flat n a)).symm (WithLp.toLp 2 (fun i => α i • v i))

def start (n : ℕ) (α : Space a) : Space (n+a) :=
  loaded (fun _ => ket (zeroBits n)) α

theorem loaded_at (v : Bits a → Space n) (α : Space a) (i : Bits a) :
    split (flat n a) (loaded v α) i = α i • v i := by sorry

theorem start_norm (n : ℕ) (α : Space a) : ‖start n α‖ = ‖α‖ := by sorry

theorem loaded_error (v w : Bits a → Space n) (α : Space a) :
    ‖loaded v α - loaded w α‖^2 = ∑ i, ‖α i‖^2 * ‖v i - w i‖^2 := by sorry

theorem loaded_bound (v w : Bits a → Space n) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i, ‖v i - w i‖ ≤ δ) (α : Space a) :
    ‖loaded v α - loaded w α‖ ≤ δ*‖α‖ := by sorry

theorem controlled_action (c : Bits a → Circuit n) (d : Circuit (n+a))
    (hd : run d = multiplex (flat n a) (fun i => run (c i))) (α : Space a) :
    run d (start n α) = loaded (fun i => run (c i) (ket (zeroBits n))) α := by sorry

theorem controlled (v : Bits a → Space n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i, ∃ c : Circuit n, c.length ≤ K ∧ ‖run c (ket (zeroBits n)) - v i‖ ≤ δ) :
    ∃ d : Circuit (n+a), d.length ≤ 2^a * (18*(a+2)^4*K) ∧
      ∀ α : Space a, ‖run d (start n α) - loaded v α‖ ≤ δ * ‖α‖ := by sorry

/-- The same error on an arbitrary reference register, with no gate charge. -/
theorem with_reference (e : Layout m (n+a) r) (v : Bits a → Space n)
    (d : Circuit (n+a)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ α, ‖run d (start n α) - loaded v α‖ ≤ δ * ‖α‖)
    (α : Blocks a r) :
    ‖run (place e d) ((split e).symm (WithLp.toLp 2 (fun j => start n (α j)))) -
      (split e).symm (WithLp.toLp 2 (fun j => loaded v (α j)))‖ ≤ δ * ‖α‖ := by sorry

theorem coherent_polynomial (p d : ℕ) (hp : 0 < p) (l u : Bits a → ℕ)
    (P : Bits a → (ℂ[X])[X]) (hP : ∀ i, (P i).natDegree ≤ d)
    (hQ : ∀ i j, ((P i).coeff j).natDegree ≤ d)
    (hne : ∀ i, plane p (planePoly (l i) (u i) (P i)) ≠ 0) :
    ∃ c : Circuit (p+p+a), c.length ≤ 2^a * (18*(a+2)^4*planeCost p d) ∧
      ∀ α : Space a, run c (start (p+p) α) =
        loaded (fun i => ‖plane p (planePoly (l i) (u i) (P i))‖⁻¹ •
          plane p (planePoly (l i) (u i) (P i))) α := by sorry

end FourierSchur.MPSControl

end
end

-- Grid Seed Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. A coefficient bound charged by the unscaled seed word -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelPower DuhamelComparison PowerSeries Finset

variable {ι : Type*}

theorem word_mass (v : Word ι) (D : ℝ) (hd : 0 < D) (hv : 8*charge id v ≤ D)
    (n : ℕ) : mass (coeff n (series v)) ≤ D^n := by sorry

theorem charge_flip (v : Word ι) : charge id v.reverse = charge id v := by sorry

end FourierSchur.GridSeed

end
end

-- Duhamel Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma G.4 for the time-dependent linear generator
Use the joint first variation to approximate the real trajectory at
amplitude s and the formal trajectory at amplitude one, then remove
the auxiliary approximation by an arbitrary precision argument.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelLinear

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelPower
open FourierSchur.DuhamelRemainder FourierSchur.DuhamelClosure FourierSchur.FreeWords
open FourierSchur.DuhamelTangent FourierSchur.DuhamelApprox FourierSchur.DuhamelComparison
open Set

variable {ι E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedRing R] [NormedAlgebra ℂ R] [NormOneClass R]
variable {L : ℕ} {ρ B W M K s A Z r : ℝ}
variable (T : Series ι →ₐ[ℂ] R) {Y : ι → End E} (F : Flow Y)

theorem joint_approximation (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : ℝ → Word ι) (hB : 0 ≤ B)
    (hw : ∀ t ∈ Ico (0:ℝ) 1, charge id (w t) ≤ B)
    (y : ℝ → E) (f : ℝ → R) (h₀ : f 0 = 1)
    (cy : ContinuousOn y (Icc 0 1)) (cf : ContinuousOn f (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear Y (w t) (y t)) t)
    (hf : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt f (T (linear generator (w t)) * f t) t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Word ι, charge id a ≤ B+3 ∧
      ‖evolve F a s (y 0) - y 1‖ < ε ∧ ‖T (series a) - f 1‖ < ε := by sorry

/-- The ideal physical and formal paths satisfy the same nonautonomous
equation at amplitudes s and one respectively. The real coefficient
list w t is expressed as pairs of generator labels and coefficients. -/
theorem linear_transfer (hL : 1 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (a : Word ι) (hc : charge id a * M ≤ K)
    (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : ℝ → Word ι) (hB : 0 ≤ B)
    (hw : ∀ t ∈ Ico (0:ℝ) 1, charge id (w t) ≤ B)
    (hκ : (B+3)*M ≤ K) (hσ : (B+3)*ρ ≤ 1/8)
    (y : ℝ → E) (f : ℝ → R) (h₀ : f 0 = 1)
    (cy : ContinuousOn y (Icc 0 1)) (cf : ContinuousOn f (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear Y (w t) (y t)) t)
    (hf : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt f (T (linear generator (w t)) * f t) t)
    (hr' : 0 < r) (hrL : r^L ≤ 1/4)
    (he : ‖T (series a) - f 1‖ ≤ r^L/2)
    (hv : ‖y 0‖ = 1) (h : Uniform Y L W M) :
    ‖evolve F a s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.DuhamelLinear

end
end

-- Free Words Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. The scheduled pulse word acts by the signed grid product

The schedule is in left-to-right multiplication order. The Duhamel
derivative uses chronological lists. Reversing the list once converts
between the two conventions, without changing the unscaled durations.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open PowerSeries Pulse DuhamelJet DuhamelPower DuhamelSeries

variable {ι : Type*} {L : ℕ}

theorem slope_commute (i : ι) (b : ℝ) :
    DuhamelSeries.slope i b * pulseSeries i b = pulseSeries i b * DuhamelSeries.slope i b := by sorry

theorem pulse_inverse (i : ι) (b : ℝ) : pulseSeries i b * pulseSeries i (-b) = 1 := by sorry

def pulseUnit (L : ℕ) (i : ι) (b : ℝ) : (Jet ι L)ˣ where
  val := cut L (pulseSeries i b)
  inv := cut L (pulseSeries i (-b))
  val_inv := by rw [← map_mul, pulse_inverse, map_one]
  inv_val := by
    have h := pulse_inverse i (-b)
    rw [neg_neg] at h
    rw [← map_mul, h, map_one]

theorem pulseUnit_neg (i : ι) (b : ℝ) : pulseUnit L i (-b) = (pulseUnit L i b)⁻¹ := by sorry

theorem series_last (w : Word ι) (i : ι) (b : ℝ) :
    series (w ++ [(i,b)]) = pulseSeries i b * series w := by sorry

theorem run_cut (L : ℕ) (v : Word ι) :
    (↑(run (pulseUnit L) v) : Jet ι L) = cut L (series v.reverse) := by sorry

theorem run_range {G : Type*} [Group G] (U : ι → ℝ → G) (f : ℕ → Word ι) (n : ℕ) :
    run U ((List.range n).flatMap f) = ordered (fun i => run U (f i)) n := by sorry

abbrev Seed (ι : Type*) := ℝ → ℝ → ℝ → ℝ → Word ι

def table (S : Seed ι) (L k : ℕ) (ν z e : ℝ) : SeedTable ι L :=
  fun i m =>
    let w := scale L (i+1) z
    let x := 1/(1+ν) + w
    let b := ν/(1+ν)
    let h := w^k
    run (pulseUnit L) (S (max (-1) (e - (m+1:ℝ)*h*x)) (ν*e - (m+1:ℝ)*h*b) x w)

theorem run_gridWord (S : Seed ι) (L k : ℕ) (ν z e : ℝ) (i : ℕ) :
    run (pulseUnit L) (gridWord S (steps L k z) k ν e (scale L (i+1) z)) =
      loop k z (table S L k ν z e) i := by sorry

theorem run_ratioWord (S : Seed ι) (L k : ℕ) (ν z : ℝ) (i : ℕ) :
    run (pulseUnit L) (ratioWord S (steps L k z) k ν (scale L (i+1) z)) =
      gridUnit k z (table S L k ν z 1) (table S L k ν z 0) i := by sorry

theorem pulseWord_series (S : Seed ι) (L k : ℕ) (ν z : ℝ) :
    cut L (series (pulseWord S L k ν z).reverse) =
      gridProduct k z (table S L k ν z 1) (table S L k ν z 0) := by sorry

end FourierSchur.FreeWords

end
end

-- Grid Cutoff Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix G. Global Fourier modes for locally specified coefficients -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridCutoff
open GridSymbol Set
variable {L n : ℕ} {P : ℝ} {a : ℤ → ℝ → ℂ} {c : ℝ → ℝ → ℝ}

def signal (a : ℤ → ℝ → ℂ) (t θ : ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m t).re

theorem signal_eq {t θ : ℝ}
    (h : (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m t).im = 0) :
    (signal a t θ : ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m t := by sorry

theorem signal_agrees {s : Set ℝ} {b : ℤ → ℝ → ℂ}
    (hc : ∀ x ∈ s, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x)
    (hb : ∀ m, EqOn (b m) (a m) s) : EqOn (signal b) c s := by sorry

theorem signal_extend (hP : 0 < P)
    (hf : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ContDiffOn ℝ (4*L:ℕ) (a m) (Icc 0 1))
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x) :
    let b := fun m => globalExt L P (a m)
    EqOn (signal b) c (Icc 0 1) ∧
    ∀ t θ, (signal b t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * b m t := by sorry

theorem signal_rep
    (hf : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ContDiffOn ℝ n (a m) (Icc (-1) 1))
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x) :
    let b := fun m => GridSeed.globalRep n (a m)
    EqOn (signal b) c (Icc (-1) 1) ∧
    ∀ t θ, (signal b t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * b m t := by sorry

end FourierSchur.GridCutoff

end
end
