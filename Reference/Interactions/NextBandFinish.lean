import Reference.Gaussian.Sign
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.Interactions.LedgerChosen
import Reference.Interactions.ShareNarrow
import Reference.Interactions.LedgerNarrow
import Reference.Interactions.PriceChecked
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.Synthesis.UniformSynthesis
import Reference.Interactions.SharedLayers
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.Interactions.SharePulse
import Reference.RowOperations.RowRecursionPathRead
import Reference.CircuitPrimitives.SmallAmplify
set_option Elab.async true

-- Interaction Layer Next Band Finish
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Enumerating the complete band table, with idle branches retained,
and billing the actual simultaneous plan for each entry. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger.Comb (Band enumerate dyadic)
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed
open InteractionLayerShare (FullFamily Positive)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {M D w m k d n : ℕ} {X : Type}

theorem classify {x y : X → Full k d} (hk : k ≤ M) (h : Tick D w m x y) :
    ∃ b : Band M d, Slot D w m b x y := by sorry

def Column (D w m : ℕ) (x y : FullFamily M d X) :=
  ∀ k, Tick D w m (x k) (y k)

theorem grouped {x y : FullFamily M d X} (h : Column D w m x y) :
    ∃ z : ℕ → FullFamily M d X, z 0 = x ∧ z (Fintype.card (Band M d)) = y ∧
      ∀ j : Fin (Fintype.card (Band M d)), ∀ k,
        Slot D w m ((enumerate M d).symm j) (z j.val k) (z (j.val+1) k) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open QueryPhysical
open InteractionLayerShare (FullFamily Positive stacked layerFee)
open InteractionLayerLedger.Comb (Band enumerate)
variable {n m p D M d g w b : ℕ} {X : Type} {ε : ℝ}
  {x y : FullFamily M d X}

theorem columns_norm (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    ∀ k i, ‖y k i‖ = ‖x k i‖ := by sorry

def Line (D w m n : ℕ) (ε : ℝ) (x y : FullFamily M d X) :=
  ∀ k : Positive M, Row D w m n ε (x k) (y k)

theorem panel_column (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Bus p D w m M d g X hd) (h : Column D w m x y) :
    InteractionLayerShare.Path p D M d X (stacked hd x) (stacked hd y)
      ((Fintype.card (Band M d))*layerFee M g) ((Fintype.card (Band M d))*capBill M) 0 := by sorry

theorem columns_depth (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Bus p D w m M d g X hd)
    (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    InteractionLayerShare.Path p D M d X (stacked hd x) (stacked hd y)
      (n*((Fintype.card (Band M d))*layerFee M g)) (n*((Fintype.card (Band M d))*capBill M)) 0 := by sorry

theorem line_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Bus p D w m M d g X (by omega)) (h : Line D w m n ε x y) :
    InteractionLayerShare.Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (n*((Fintype.card (Band M d))*layerFee M g)) (n*((Fintype.card (Band M d))*capBill M)) ε := by sorry

theorem table_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Bus p D w m M d g X (by omega))
    (h : InteractionLayerLedger.Path (Line D w m n ε) b x y) :
    InteractionLayerShare.Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (b*(n*((Fintype.card (Band M d))*layerFee M g))) (b*(n*((Fintype.card (Band M d))*capBill M))) (b*ε) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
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

variable {M d D L r G R t g w : ℕ} {A h δ : ℝ} {lib : Library} {X : Type}
  [Nonempty (Fin d)]

def BandRoute (M d w D L r g : ℕ) (A : ℝ) (hd : 1 ≤ d) (X : Type) :=
  Bus (callBits L (A+6) 1 r) D w (digits L r A) M d g X hd

theorem shared_forward (hd : 2 ≤ d) (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : BandRoute M d w D L r g A (by omega) X) :
    Forward lib M d w L r D (priceBound M L r t A) (priceBound M L r t A)
      (peak M D G) (Real.exp (-A*L)) (by omega) X := by sorry

theorem shared {n p : ℕ} (hd : 2 ≤ d) (hA : 0 ≤ A)
    (hL : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : BandRoute M d w D L r g (A+4) (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*priceBound M L r t (A+4))
      ((program n p (-1)).length*priceBound M L r t (A+4)) (peak M D G)
      ((program n p (-1)).length*Real.exp (-(A+4)*L)) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Interaction Layer Panel Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! In a pairing round only one threshold at a fixed wire decides whether
the next parent is a genuine binary join or just the unpaired tail. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerPanel
open TwistTree
open InteractionLayerLedger.Comb (Chunks chunks_word root branch)
open InteractionLayerShare (Clock addSites)
open PrefixCoordinates (Sites)
variable {M e n : ℕ} {b : Bool} {k l : Clock M} {a : Sites M}
  {xs : List (Site (Sites k.val))} {ys : List (Site (Sites l.val))}

def splitAt (a : Sites M) (e : ℕ) := (2*(a.2.val / 2^(e+1))+1)*2^e

def Together (k l : Clock M) (a : Sites M) (xs : List (Site (Sites k.val)))
    (ys : List (Site (Sites l.val))) :=
  ∀ (i : ℕ) s u, xs[i]? = some s → ys[i]? = some u → Match k l a s u

theorem next (hx : Chunks b xs e) (hy : Chunks b ys e)
    (h : Together k l a xs ys) (ha : a.2.val < k.val ↔ a.2.val < l.val)
    (he : splitAt a e < k.val ↔ splitAt a e < l.val) :
    Together k l a (pairSites b xs) (pairSites b ys) := by sorry

theorem stem_one {s : Site (Sites k.val)} {u : Site (Sites l.val)}
    (h : Match k l a s u) (b : Bool) :
    Match k l a (joinSide b .empty s) (joinSide b .empty u) := by sorry

theorem finish (hx : Chunks b xs e) (hy : Chunks b ys e)
    (h : Together k l a xs ys) (ha : a.2.val < k.val ↔ a.2.val < l.val)
    (hk : 0 < k.val) (hl : 0 < l.val) (hn : xs.length ≤ 2^n) (hm : ys.length ≤ 2^n)
    (he : ∀ j, e ≤ j → j < e+n → (splitAt a j < k.val ↔ splitAt a j < l.val)) :
    Match k l a (root b xs n) (root b ys n) := by sorry

theorem branch_match (b : Bool) (hk : 0 < k.val) (hl : 0 < l.val)
    (hn : Nat.clog 2 k.val = n) (hm : Nat.clog 2 l.val = n)
    (ha : a.2.val < k.val ↔ a.2.val < l.val)
    (he : ∀ j < n, splitAt a j < k.val ↔ splitAt a j < l.val) :
    Match k l a (branch k.val b) (branch l.val b) := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Dock Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reversible embedding of all length sectors in one table. Retrieval
uses the post-query letters, with the key copied out of the live tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerDock
open Model RoutingCircuit BitCircuit
open NandCompiler (join ket)
open PrefixCoordinates (Sites)
open InteractionLayerRoute (rows fullFrame table span)
open InteractionLayerShare (Clock Positive FullFamily ordering enter stacked ordered inflate loadFee)
open InteractionLayerAddress (size readKeys)
open ElementaryFixed (W)
open QueryScan (Input len)
variable {M d n : ℕ} {X : Type}

def tagWidth (p M n : ℕ) := width (Panel M p) + width (Input (2*M) (size M n))

def frameCost (p M d n : ℕ) :=
  192 * ((R M n + (0 + (0 + (0 + R M n))) + InteractionLayerDynamic.fee p M d (size M n)) +
    (2 + ((2+0) + InteractionLayerReturn.fee M (size M n) d) + 0)) +
  3 * ((width (Panel M p) + width (Tableaux.Word (2*M) d)) +
    span p (tagWidth p M n) (table M {d}))

def cost (p M d n : ℕ) := loadFee M d (width (W p × Bool)) + frameCost p M d n

variable (t : ℕ) (b : Bool) (i : Fin (n+1)) (en : Clock M → Bool)
  (f : Clock M → ℝ) (k : X → Clock M) (u : X → Sites M → Fin d)
  (p : ℕ) (hd : 1 ≤ d)

/-- The same physical wire layout is used for every value of the length. -/
theorem basis (hz : ∀ x a, len (keys t b i en k x) a ≤ M) :
    Reach (fun x => ket (join (code (k x,dial en f p (k x))) (code (u x ∘ ordering M))))
      (fun x => ket (output t b i en f k u p hd x).bits) (frameCost p M d n) := by sorry

def branch (x : X × Positive M) := x.2.val

def packed (x : FullFamily M d X) (z : X × Positive M) :=
  fullFrame p (fun _ => f z.2.val) (keys t b i en branch z) (ordering M)
    ⟨0,hd⟩ (fun _ => false) (stamp t b i en f branch p z) (inflate hd z.2.val (x z.2 z.1))

theorem dock (hz : ∀ (k : Positive M) a,
    len (readKeys (ordering M) t b i (en k.val) k.val) a ≤ M) (x : FullFamily M d X) :
    Reach (stacked hd x) (packed t b i en f p hd x) (cost p M d n) := by sorry

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Dock Sizes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit bounds on the packed panel and scan key. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.InteractionLayerDock
open BitCircuit
open QueryPulseThreshold (threshold digits base)
open InteractionLayerShare (loadFee fetchFee)
open InteractionLayerAddress (size keyFee)
open QueryScan (Input)
open ElementaryFixed (W)
variable {M d p H L n t r : ℕ} {A : ℝ}

theorem address_bits (hn : n ≤ Nat.clog 2 M) :
    size M n ≤ Nat.clog 2 M + 2 := by sorry

theorem panel_bits (p M : ℕ) :
    width (Panel M p) = Nat.clog 2 (M+1) + (2*p+4+1) := by sorry

theorem scan_bits (M n : ℕ) :
    width (Input (2*M) (size M n)) = 2*M*(size M n+1) := by sorry

theorem word_bits (M d : ℕ) :
    width (Tableaux.Word (2*M) d) = 2*M*Nat.clog 2 d := by sorry

theorem addresses (hM : 0 < M) (hH : 1 ≤ H) (hn : n ≤ Nat.clog 2 M)
    (hv : Nat.clog 2 M + 2 ≤ H) (hd : Nat.clog 2 d ≤ H) (hp : p ≤ H) :
    R M n ≤ 80*(M*H) ∧
    loadFee M d (width (W p × Bool)) ≤ 12000*(M*H) ∧
    width (Panel M p) + width (Input (2*M) (size M n)) ≤ 16*(M*H) ∧
    width (Tableaux.Word (2*M) d) ≤ 2*(M*H) := by sorry

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Link Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One query list for a complete alphabet-cut band. Idle amplitudes
remain unconstrained. Active branches retain ordered sibling coverage. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model (Bits)
open QueryKey (Layer)
open PrefixCoordinates (Sites)
open QueryCutLevel (Level)
open QueryCutLevelRows (Cuts)
open QueryPhysical (Schedule)
open QueryCapacity (requests)
open QuerySegmentsLayer (Full)
open InteractionLayerShare (Positive FullFamily ordering)
open InteractionLayerRoute (panel)
open RoutingCircuit (From)
open InteractionLayerLedger.Comb (tree)
open InteractionLayerNext.BandTree (Complete Cut)
variable {X : Type} {M d D w n i m k : ℕ} {j : Fin 3}

def Panels (rs : Strips M d) (R : ℕ) :=
  From (fun k : Positive M => k.val) (fun k => panel (ordering M) Prod.fst (full rs k)) R

def Pick (n i : ℕ) (rs : Layer (Sites k) d) :=
  rs = [] ∨ Nat.clog 2 k = n ∧ i < (Nat.clog 2 k+2)*Nat.clog 2 d ∧
    Complete (tree k) (Nat.clog 2 d) i rs

theorem Pick.level {rs : Layer (Sites k) d} (h : Pick n i rs) :
    Level (i % Nat.clog 2 d) rs := by sorry

theorem choose_branch {x y : X → Full k d}
    (h : x = y ∨ Nat.clog 2 k = n ∧ Cut D w m i j x y) :
    ∃ rs t, Pick n i rs ∧ Branch D w j rs t x y := by sorry

theorem cut_bank (p : ℕ) (hd : 1 ≤ d) (hw : w ≤ D)
    {x y : FullFamily M d X}
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Cut D w m i j (x k) (y k)) :
    ∃ (rs : Strips M d) (t : Positive M → ℝ),
      (∀ k, Pick n i (rs k)) ∧ (∀ k, Cuts (rs k)) ∧ (∀ k, |t k| ≤ 1) ∧
      ∀ {a : ℕ} (tag : X × Positive M → Bits a),
        Schedule p D (requests M (pool d (i % Nat.clog 2 d)))
          (shortFrame p hd rs (i % Nat.clog 2 d) t tag (phased rs j x))
          (shortFrame p hd rs (i % Nat.clog 2 d) t tag (phased rs j y)) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fixed-length physical compiler on the original tableau amplitudes.
The intermediate layer list, the time lookup and all layout evidence
are internal. The only oracle is the priced physical query bank. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model
open QueryPulseThreshold (base threshold callBits callExponent pulseDegree)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open QuerySegmentsRotation (source)
open QuerySegmentsTargets (Coeff data energy)
open QueryCapacityPack (embed real_encoding)
open InteractionLayerWire (enc)
open InteractionLayerPrice (peak Paid)
variable {J X : Type} [Fintype J] [Nonempty J] {M d n w r : ℕ}
  {A : ℝ} {τ : J → Bits n}

def degree (A : ℝ) (r t : ℕ) := pulseDegree (A+4+6) 1 r + 4*(4*t+52) + 21

theorem narrow [Nonempty (Fin d)] (hτ : Function.Injective τ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+4+6) 1 r ≤ L → B ≤ L →
    ∀ {D G R t : ℕ} {δ : ℝ} {lib : Library},
    (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
    ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
    Bank lib (callBits L (A+4+6) 1 r) M d D G R δ →
    δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L) → 2 ≤ t → G ≤ L^t → R ≤ L^t →
    ∀ x : X → Coeff J M d, (∀ i, energy (x i) ≤ 1) →
    (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
    Paid lib (enc (X:=X) (k:=M) d hτ (fun i => data (fun _ => 0) (x i)))
      (enc (X:=X) (k:=M) d hτ (fun i => data h (x i)))
      (M * L^(degree A r t)) (M * L^(degree A r t)) (peak M D G) (Real.exp (-A*L)) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A direct transform on all lengths at once. The same circuit works
for every subset of labels in the promise, forward and backward. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler GateBounds SchurSlice
open SmallCycleControl (Digit)
open SchurControl (store)
open scoped Classical
variable {n : ℕ} {G δ : ℝ}

def gates (n : ℕ) (G : ℝ) :=
  tagCost n+((n:ℝ)+1)*(fee n+22*(changeFee n+G+changeFee n)+fee n)+tagCost n

theorem family (hd : 0 ≤ δ)
    (p : ∀ i : Digit n, ∃ z, ∃ c : Circuit (W i.val+z),
      Krovi.Fourier i.val z c δ ∧ (c.length:ℝ) ≤ G) :
    Approx (fun x : Inputs n => load (FourierCode.code n).input x.val)
      (fun x => load (FourierCode.code n).output (qft YoungForm.young x.val))
      (gates n G) (((n:ℝ)+1)*δ) := by sorry

theorem physical (hd : 0 ≤ δ)
    (p : ∀ i : Digit n, ∃ z, ∃ c : Circuit (W i.val+z),
      Krovi.Fourier i.val z c δ ∧ (c.length:ℝ) ≤ G)
    (cut : Pairs n → Prop) :
    (fourierTask YoungForm.young (FourierCode.code n) cut).both (gates n G) (((n:ℝ)+1)*δ) := by sorry

theorem fixed_all {A : ℝ} {s : ℕ}
    (ha : 0 < A)
    (h : ∀ (k : ℕ) (ε : ℝ), 2 ≤ k → 0 < ε → ε ≤ 1/10 →
      ∃ a, ∃ c : Circuit (W k+a), Krovi.Fourier k a c (ε/6) ∧
        (c.length:ℝ) ≤ A*(k:ℝ)^2*Real.sqrt k*Real.log (k/ε)^s)
    (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/10) (i : Digit n) :
    ∃ a, ∃ c : Circuit (W i.val+a), Krovi.Fourier i.val a c (δ/6) ∧
      (c.length:ℝ) ≤ A*(n:ℝ)^3*Real.log (n/δ)^s := by sorry

end FourierSchur.SmallCapacity

end
end

-- Discrete Gaussian Splice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complete a tail generator on the four small precisions with
the legal empty circuit, writing its true width. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianFamily
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (uniform_reindex binary_k)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
open Polynomial (X eval_add eval_X eval_C)
variable {w : ℕ → ℕ}

def splice (w : ℕ → ℕ) (D : ∀ q : ℕ, Circuit (w (q+4))) : ∀ c, Circuit (w c)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | q+4 => D q

theorem splice_small (D : ∀ q : ℕ, Circuit (w (q+4))) (c : ℕ) (h : c < 4) :
    splice w D c = [] := by sorry

theorem splice_uniform (hw : Fast w) {D : ∀ q : ℕ, Circuit (w (q+4))}
    (hD : Uniform parameters (fun q => w (q+4)) D) :
    Uniform parameters w (splice w D) := by sorry

end FourierSchur.DiscreteGaussianFamily

end
end

-- Discrete Gaussian Match
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Calibrate the actual threshold mean against the signed grid amplitudes.
All errors below are for complex amplitudes with their absolute phase. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DiscreteGaussianMatch
open Model BinaryQFT GridGaussian DiscreteGaussianError
open FlagFourier (coeff)
open DiscreteGaussianArithmetic GridAmplification
open GridFlagAux (bitvec)
open DiscreteGaussianMain (average below below_mean prepareSigned scratch)
open NandCompiler (ket zeros)
open scoped Real

def rounds (c : ℕ) := 2^(extra c+1)

def factor (c : ℕ) : ℝ := Real.sin (angle (rounds c))

theorem rounds_pos (c : ℕ) : 1 ≤ rounds c := by sorry

theorem factor_lower (c : ℕ) : (2 * (rounds c:ℝ) + 1)⁻¹ ≤ factor c := by sorry

theorem factor_pos (c : ℕ) : 0 < factor c := by sorry

theorem inverse_bound (c : ℕ) : ‖(factor c:ℂ)⁻¹‖ ≤ (2:ℝ)^(c+3) := by sorry

theorem real_scale (c : ℕ) : prefactor c * (√2)^c = √(√2) := by sorry

theorem calibration (c : ℕ) :
    coeff (width c) * (gain (extra c):ℂ) = (factor c:ℂ) * prefactor c := by sorry

def cutoff (c : ℕ) (x : Bits (2*c)) : ℕ :=
  threshold c (extra c) (digits c) (bitvec (2*c) x)

def predicate (c : ℕ) := below (cutoff c) (digits c+1)

def matched (c : ℕ) : Space (2*c) := WithLp.toLp 2
  (fun x => (factor c:ℂ)⁻¹ * (character c (2*c) x * average (predicate c) x))

theorem phase_mean (c : ℕ) (x : Bits (2*c)) :
    average (predicate c) x = (mean (digits c) (cutoff c x) : ℂ) := by sorry

theorem mean_approx (c : ℕ) (hc : 4 ≤ c) (x : Bits (2*c)) :
    ‖average (predicate c) x -
      (wanted c (extra c) (Grid.signed (label _ x)) : ℂ)‖ ≤ 2 * ((2:ℝ)^digits c)⁻¹ := by sorry

theorem exact_coeff (c : ℕ) (hc : 4 ≤ c) (x : Bits (2*c)) :
    character c (2*c) x * (wanted c (extra c) (Grid.signed (label _ x)):ℂ) =
    (factor c:ℂ) * vector c x := by sorry

theorem multiply (c : ℕ) (x : Bits (2*c)) :
    character c (2*c) x * average (predicate c) x = (factor c:ℂ) * matched c x := by sorry

theorem coordinate_error (c : ℕ) (hc : 4 ≤ c) (x : Bits (2*c)) :
    ‖matched c x - vector c x‖ ≤ tolerance (2*c+6) := by sorry

theorem vector_error (c : ℕ) (hc : 4 ≤ c) :
    ‖matched c - vector c‖ ≤ tolerance (c+4) := by sorry

theorem signed_bound (c : ℕ) (hc : 4 ≤ c) :
    ‖matched c - signedState (2*c)‖ ≤ tolerance (c+3) := by sorry

theorem physical (c a : ℕ) (hc : 4 ≤ c) (C : Circuit (2*c))
    (hC : ∀ x, run C (ket (zeros (2*c))) x = character c (2*c) x)
    {D : Circuit (2*c+(digits c+1)+(1+a))} (hd : SmallReflectionTM.Sets (predicate c) D) :
    ‖run (prepareSigned C D (rounds c)) (ket (zeros (2*c + scratch (2*c) (digits c+1) a))) -
      clean (2*c) (scratch (2*c) (digits c+1) a) (signedState (2*c))‖ ≤
        5 * Grid.spacing (2^(2*c)) := by sorry

theorem actual_error (q a : ℕ) (hq : 2 ≤ q)
    {D : Circuit (2*(q+2)+(digits (q+2)+1)+(1+a))}
    (hd : SmallReflectionTM.Sets (predicate (q+2)) D) :
    ‖run (prepareSigned (DiscreteGaussianWindow.actual q) D (rounds (q+2)))
        (ket (zeros (2*(q+2) + scratch (2*(q+2)) (digits (q+2)+1) a))) -
      clean (2*(q+2)) (scratch (2*(q+2)) (digits (q+2)+1) a) (signedState (2*(q+2)))‖ ≤
        5 * Grid.spacing (2^(2*(q+2))) := by sorry

end FourierSchur.DiscreteGaussianMatch

end
end

-- Small Uniform Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The comparison restores every work bit by reversing its own prefix -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open NandCompiler (separate right_inj)
open SmallReflectionTM (wire)
open SmallCycleControl (bits registers)
variable {j : ℕ}

def BorrowState (x d : BitVec (n+1)) (j : ℕ) (y : Bits (testWidth n)) : Prop :=
  (∀ i : Fin (n+1), y (left _ _ i) = x.getLsbD i.val) ∧
  (∀ i : Fin (1+(n+1)), i.val < n+1-j → y (right _ _ i) = false) ∧
  y (right _ _ (current n j)) = borrow x d j

def cmpInput (x : BitVec (n+1)) : Bits (testWidth n) :=
  join (BitCircuit.code x) (zeros (1+(n+1)))

theorem zero_borrow (x d : BitVec (n+1)) : BorrowState x d 0 (cmpInput x) := by sorry

theorem borrow_value (x d : BitVec (n+1)) (hj : j < n+1) {y : Bits (testWidth n)}
    (h : BorrowState x d j y) :
    run (borrowRow n d.toNat j) (ket y) =
      ket (Function.update y (right _ _ (current n (j+1))) (borrow x d (j+1))) := by sorry

theorem cmpPrefix_correct (x d : BitVec (n+1)) (hj : j ≤ n+1) :
    ∃ y, run (cmpPrefix n d.toNat j) (ket (cmpInput x)) = ket y ∧ BorrowState x d j y := by sorry

theorem ket_inj {x y : Bits n} (h : ket x = ket y) : x = y := by sorry

def cmp (n d : ℕ) := cmpPrefix n d (n+1) ++ dagger (cmpPrefix n d n)

theorem cmp_action (x d : BitVec (n+1)) :
    run (cmp n d.toNat) (ket (cmpInput x)) =
      ket (Function.update (cmpInput x) (cmpWire n) (x.ult d)) := by sorry

theorem cmpPrefix_length (n d j : ℕ) :
    7*j ≤ (cmpPrefix n d j).length ∧ (cmpPrefix n d j).length ≤ 8*j := by sorry

theorem cmp_length (n d : ℕ) :
    7*(n+1)+7*n ≤ (cmp n d).length ∧ (cmp n d).length ≤ 8*(n+1)+8*n := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One quantitative family with the explicit binary request map -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallQFT (accuracy ratio_two digits_ok memory_le poly_log)

theorem action_relax {N n : ℕ} {c : Circuit N} {δ ε : ℝ}
    (h : SmallQFT.Action n N c δ) (he : δ ≤ ε) : SmallQFT.Action n N c ε := by sorry

def Bounds (C : Stages) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/2 →
    let i := request n (accuracy δ)
    (work i:ℝ) ≤ K * ((n:ℝ)*Real.log n + Real.log (n/δ)^d) ∧
    ((assemble C i).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log (n/δ)^d ∧
    SmallQFT.Action n (work i) (assemble C i) δ

theorem bounds {C : Stages} (hc : Correct C) : Bounds C := by sorry

theorem growth_family : ∃ C : Stages, Correct C ∧ Bounds C := by sorry

theorem generated_bounds {C : Stages} (h : Correct C) (hu : GeneratedStages C) :
    Uniform parameters work (assemble C) ∧
    Uniform parameters work (fun i => dagger (assemble C i)) ∧ Bounds C := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3. Lift the charged full-length actions of Lemma 6.1
to the actual sequence of basis changes. Keep the external denominator
in each device charge, including for the two small alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (changes delta rows width)
open InteractionLayerPrice (peak)
open QueryPhysical (Library)
open InitSchedule (size)
open InitCapacity (factor)
variable {L M r v J b Q F G : ℕ} {A C δ H : ℝ} {lib : Library}

theorem alphabet (h : Input L M r v) (a : Call) (ha : a ∈ calls L M r v J) :
    2 ≤ a.change.alphabet := by sorry

theorem peak_le (h : Input L M r v) {D : ℕ} (hd : r ≤ D) (G : ℕ) :
    peak M D G ≤ ((M:ℝ)/r)*G := by sorry

abbrev time (a : Call) := Real.exp (-Real.pi*a.z)
def allot (A : ℝ) (L : ℕ) := Real.exp (-((A+1+1+1)*L))

/-- The stored list for each call is the forward list. -/
def Compiled (lib : Library) (L M r v J Q F : ℕ) (H δ : ℝ) (T : Call → List ℕ) : Prop :=
  ∀ a ∈ calls L M r v J,
    Bounded F H (T a) ∧
    ∀ ha : 1 ≤ a.change.alphabet, Shift lib a.change.cap a.change.alphabet
      a.change.limit ha (time a) Q δ (T a)

def Units (lib : Library) (L M r v J Q F G : ℕ) (δ : ℝ) : Prop :=
  ∀ a ∈ calls L M r v J, ∀ ha : 1 ≤ a.change.alphabet,
    Sector lib a.change.cap a.change.alphabet a.change.limit ha
      (time a) Q F (peak M a.D G) δ

theorem compile_units (h : Input L M r v) (he : ∀ a ∈ calls L M r v J, r ≤ a.D)
    (hp : Units lib L M r v J Q F G δ) :
    ∃ T, Compiled lib L M r v J Q F (((M:ℝ)/r)*G) δ T := by sorry

theorem allot_le (hA : 0 ≤ A) (L : ℕ) (C : ℝ) :
    Real.exp (-(A+1+1)*scale A C L) ≤ allot A L := by sorry

theorem weaken {n m : ℕ} {X : Type} {x : X → Model.Space n} {y : X → Model.Space m}
    {g e : ℝ} {l : List ℕ} (hc : TracedMove lib x y g δ l) (he : δ ≤ e) :
    TracedMove lib x y g e l := by sorry

theorem normalize (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hA : 0 ≤ A) (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (he : size (base L r) J + M ≤ 2^b)
    (hp : Units lib L M r v J Q F G (Real.exp (-(A+1+1)*scale A C L))) :
    ∃ T, Compiled lib L M r v J Q F (((M:ℝ)/r)*G) (allot A L) T := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Shared
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shared phase program on the real length clock. Both adapters
are paid for in ordinary gates; neither issues tensor requests. The
zero-length amplitude passes unchanged through the shared operation. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingPaid
open InteractionLayerLength (UnitInput tagFee basis result common_script)
open InteractionLayerShare (collect live initial finalAmp weight forward backward)
open InteractionLayerPrice (Paid peak)
open QueryPhysical (Library)
open InteractionLayerLedger (priceBound)
open QueryPulseThreshold (threshold pulseDegree)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open SmallCycleControl (bits registers)
open RectRegisters (A)
variable {M d w L r t D G : ℕ} {a h : ℝ} {lib : Library}

abbrev rank (a : ℝ) (r t : ℕ) := pulseDegree (a+4+6) 1 r + 4*t + 22

theorem tag_price (hl : threshold (a+4+6) 1 r ≤ L)
    (hm : 1 ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    tagFee M d + tagFee M d ≤ M*L^8 := by sorry

theorem shared_finish (ha : 0 ≤ a) : ∃ B : ℝ, 0 < B ∧
    ∀ L r : ℕ, threshold (a+4+6) 1 r ≤ L → B ≤ L →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧ Inside (-1) (program n p (-1)) ∧
    ∀ {M d w D G t : ℕ} {lib : Library} [Nonempty (Fin d)], ∀ hd : 2 ≤ d,
      1 ≤ M → (M:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L → ∀ h ∈ Set.Icc (-1:ℝ) 0,
      Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega : 1 ≤ d) initial))
        (collect weight (live (by omega : 1 ≤ d) (finalAmp ((program n p (-1)).map (scale (-h))))))
        ((program n p (-1)).length * priceBound M L r t (a+4))
        ((program n p (-1)).length * priceBound M L r t (a+4))
        (peak M D G) ((program n p (-1)).length * Real.exp (-(a+4)*L)) →
      RowHalvingScale.Sector lib M d w (by omega) (Real.exp (-Real.pi*h))
        (M*L^rank a r t) (M*L^rank a r t) (peak M D G) (Real.exp (-a*L)) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Interaction Layer Ledger Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compilation with one shared choice of the phase program for all
lengths. The direct implementation sums ordinary costs and squared
dimensions over the selected branches, with no change to the peak. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerLength
open InteractionLayerPrice (peak)
open QuerySegmentsBank QueryPulseThreshold
open QueryPhysical (Library)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)

theorem joint {a : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L r : ℕ}, threshold (a+4+6) 1 r ≤ L →
      B ≤ L → ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧
      Inside (-1) (program n p (-1)) ∧
      ∀ {M d w D G R t : ℕ} [Nonempty (Fin d)] {δ h : ℝ} {lib : Library},
      ∀ hd : 2 ≤ d, (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
      (-1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) →
      Bank lib (callBits L (a+4+6) 1 r) M d D G R δ →
      δ ≤ Real.exp (-callExponent (a+4+6) 1 r * L) →
      2 ≤ t → G ≤ L^t → R ≤ L^t →
      ∃ ys : Schedule M d w L r a, Valid D (program n p (-1)) ys ∧
        (Paid D t (program n p (-1)) ys →
          RowHalvingScale.Sector (Guard lib) M d w (by omega) (Real.exp (-Real.pi*h))
            (fee M d (bill M L r t a (program n p (-1))))
            ((M+1)*bill M L r t a (program n p (-1))) (peak M D G) (Real.exp (-a*L))) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Row Recursion Ledger Move
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A coherent approximation with a physical bill keeps the same transcript
with an entangled spectator. Each composition pads and concatenates both
circuits, and the adjoint reverses their physical bills. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale.TracedMove
open Model Control NandCompiler GridFlagAux ShuffleLift RectShift QueryPhysical
variable {X Y : Type} {n m k t : ℕ} {B C δ ε : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space k}
  {lib : Library} {l r : List ℕ}

theorem local_gates (lib : Library) (h : Move x y B δ) : TracedMove lib x y B δ [] := by sorry

theorem symm (h : TracedMove lib x y B δ l) : TracedMove lib y x B δ l.reverse := by sorry

theorem trans (h : TracedMove lib x y B δ l) (g : TracedMove lib y z C ε r) : TracedMove lib x z (B+C) (δ+ε) (l++r) := by sorry

theorem reindex (h : TracedMove lib x y B δ l) (e : Y → X) :
    TracedMove lib (fun j => x (e j)) (fun j => y (e j)) B δ l := by sorry

theorem superpose (h : TracedMove lib x y B δ l) {J : Y → Type} [∀ j, Fintype (J j)]
    (e : ∀ j, J j → X) (b : ∀ j, J j → ℂ) :
    TracedMove lib (fun j => ∑ u, b j u • x (e j u)) (fun j => ∑ u, b j u • y (e j u)) B δ l := by sorry

theorem left (h : TracedMove lib x y B δ l) (hd : 0 ≤ δ) (b : X → Bits t) :
    TracedMove lib (fun i => front (b i) (x i)) (fun i => front (b i) (y i)) B δ l := by sorry

end FourierSchur.RowHalvingScale.TracedMove

namespace FourierSchur.RowRecursionLedger
open Model QueryPhysical RowHalvingScale
variable {X : Type} {n m k : ℕ} {G H δ ε : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space k} {weight : X → ℝ}
  {lib : Library} {l r : List ℕ}

def Step (lib : Library) (weight : X → ℝ) (x : X → Space n) (y : X → Space m)
    (G δ : ℝ) (l : List ℕ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g : ℝ) ≤ G ∧
    Billed (Extended lib) c g l ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ * weight i

theorem Step.local_gates (lib : Library) (h : RowRecursion.Step weight x y G δ) :
    Step lib weight x y G δ [] := by sorry

theorem Step.trans (s : Step lib weight x y G δ l) (q : Step lib weight y z H ε r) :
    Step lib weight x z (G+H) (δ+ε) (l++r) := by sorry

theorem Step.of_move (s : TracedMove lib x y G δ l) (hn : ∀ i, ‖x i‖ = weight i) :
    Step lib weight x y G δ l := by sorry

theorem Step.weighted (a : TracedMove lib x y G δ l) (hδ : 0 ≤ δ) (hy : ∀ i, ‖y i‖ ≤ weight i) :
    Step lib weight x y G δ l := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Interaction Layer Panel Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Comparing two length sectors at every depth of the full tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open Finset TwistTree
open PrefixCoordinates (Sites)
open QueryCapacity (zone)
open QueryKey (index)
open InteractionLayerLedger.Comb (tree branch_zone)
open InteractionLayerShare (Clock Positive ordering grow addSites)
variable {M n d i : ℕ} {k l : Clock M} {a : Sites M}

theorem zone_mem (k : Clock M) (a : Sites M) (b : Bool) :
    a ∈ addSites k (zone k.val b) ↔ a.2.val < k.val ∧ a.1 = b := by sorry

theorem zone_first (hk : 0 < k.val) :
    (index (ordering M) (addSites k (zone k.val false ∪ zone k.val true))).val = 0 := by sorry

theorem zone_shade (hk : 0 < k.val) (b : Bool) : shade (zone k.val b) = b := by sorry

theorem tree_match (hk : 0 < k.val) (hl : 0 < l.val)
    (hn : Nat.clog 2 k.val = n) (hm : Nat.clog 2 l.val = n)
    (ha : a.2.val < k.val ↔ a.2.val < l.val)
    (he : ∀ j < n, splitAt a j < k.val ↔ splitAt a j < l.val) :
    Match k l a (tree k.val) (tree l.val) := by sorry

def breaks (n : ℕ) (a : Sites M) :=
  a.2.val :: (List.range n).map (splitAt a)

theorem match_of_tests (k l : Positive M)
    (hn : Nat.clog 2 k.val.val = n) (hm : Nat.clog 2 l.val.val = n)
    (ht : ∀ t ∈ breaks n a, t < k.val.val ↔ t < l.val.val) :
    Match k.val l.val a (tree k.val.val) (tree l.val.val) := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Dock Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One bank for a mixed-radix rotation band, including every inactive
length in the same sector. The bound is independent of the number of
active lengths and of the number of input amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerDock
open InteractionLayerShare (FullFamily stacked Positive)
open InteractionLayerPrice (Plan)
open InteractionLayerLedger.Comb (Turn Cut Slot Bus)
variable {M d D w m n e j g : ℕ} {b : Bool} {X : Type}

theorem turn (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    (hg : cost p M d n ≤ g) {x y : FullFamily M d X}
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Turn D w m b e j (x k) (y k)) :
    Plan p M d D g (stacked hd x) (stacked hd y) := by sorry

theorem assemble (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    (hg : ∀ n ≤ Nat.clog 2 M, cost p M d n ≤ g)
    (hc : ∀ (n : Fin (Nat.clog 2 M + 1))
      (i : Fin ((Nat.clog 2 M + 2)*Nat.clog 2 d)) (j : Fin 3)
      (x y : FullFamily M d X), (∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n.val ∧
        Cut D w m i.val j (x k) (y k)) →
      Plan p M d D g (stacked hd x) (stacked hd y)) :
    Bus p D w m M d g X hd := by sorry

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Dock Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cost per common rotation band. There is no multiplier for the
number of clock sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.InteractionLayerDock
open QueryPulseThreshold (threshold digits base)
open InteractionLayerAddress (size)
open InteractionLayerRoute (table_bound)
variable {M d p L n t r : ℕ} {A : ℝ}

theorem price (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (hn : n ≤ Nat.clog 2 M) : cost p M d n ≤ M * L^(4*t+35) := by sorry

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Link Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A branch-dependent bank is loaded and erased coherently. The panel
is synthesized once per basis input from the physical length register. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open NandCompiler (ket join)
open PrefixCoordinates (Sites)
open QueryCutLevel (Level)
open QueryCutLevelRows (Cuts)
open InteractionLayerShare (Positive Clock FullFamily stacked enter inflate ordering)
open InteractionLayerEvolve (clocks cutRow)
open InteractionLayerRoute (branch panel programmable digitFee forwardFee)
variable {M d m R : ℕ} {X : Type}

def panelFee (p M d m R : ℕ) :=
  (digitFee (M+1) + R) + forwardFee p M d m (pool d m)

def frameFee (p M d m R : ℕ) :=
  rowFee p M d (width (Clock M × Dial p)) (pool d m) (panelFee p M d m R)
    (InteractionLayerUnpack.fee M d (pool d m))

def dockFee (p M d m R : ℕ) :=
  InteractionLayerShare.loadFee M d (width (Dial p)) + frameFee p M d m R

variable (p : ℕ) (hd : 1 ≤ d) {rs : Strips M d} (hl : ∀ k, Level m (rs k))
  (hr : ∀ k, Cuts (rs k)) (hp : Panels rs R) (t : Positive M → ℝ)
include hd hl hr hp

theorem basis (k : X → Positive M) (u : X → Sites M → Fin d) :
    Reach (fun x => ket (join (stamp p t (k x)) (code (u x ∘ ordering M))))
      (fun x => ket (cutRow p (clocks (t (k x))) (ordering M) (full rs (k x)) m
        (pool d m) (stamp p t (k x)) (u x))) (frameFee p M d m R) := by sorry

theorem dock (x : FullFamily M d X) :
    Reach (stacked hd x)
      (shortFrame p hd rs m t (fun z => stamp p t z.2) x) (dockFee p M d m R) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial base-case cost with an explicit charge for the test,
work registers, changes of word size and coherent length register. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model GateBounds SchurSlice LabelConversion
open SmallCycleControl (Digit)
variable {n : ℕ} {A L δ : ℝ}

def overhead (n : ℕ) :=
  tagCost n+(n+1)*(fee n+22*(changeFee n+changeFee n)+fee n)+tagCost n

private theorem arithmetic (n b : ℕ) (h : b ≤ n) :
    let W := (n*4+1)*b
    let t := 192*2+3*(W+(b+1+W))
    let r := (n*4+1)*(b*2+b*(4*b+8)+2)
    let f := 192*(0+(0+2+(b*2+2))+(0+2))+3*(b+1+(b+1))
    let p := 192*(r+r)+3*(W+W)
    t+(n+1)*(f+22*(p+p)+f)+t ≤ 4000000*(n+1)^4 := by
  intro W t r f p
  unfold t f p r W
  have he (m : ℕ) : m ≤ n → m*m ≤ n*n := fun a => Nat.mul_le_mul a a
  have hh := he b h
  nlinarith [Nat.mul_le_mul_left n h,Nat.mul_le_mul_left n hh,
    Nat.mul_le_mul_left (n^2) h,Nat.mul_le_mul_left (n^2) hh,Nat.zero_le (n^3),
    Nat.zero_le (n^4)]

theorem overhead_bound (n : ℕ) : overhead n ≤ 4000000*(n+1)^4 := by sorry

theorem price (n : ℕ) (g : ℝ) :
    gates n g ≤ 4000000*((n:ℝ)+1)^4+22*((n:ℝ)+1)*g := by sorry

theorem adjusted (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    0 < δ/((n:ℝ)+1) ∧ δ/((n:ℝ)+1) ≤ 1/10 ∧
    Real.log (n/(δ/((n:ℝ)+1))) ≤ 3 * Real.log (n/δ) := by sorry

theorem total_bound (s : ℕ) (hA : 0 < A) (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    gates n (A*(n:ℝ)^3*Real.log (n/(δ/((n:ℝ)+1)))^s) ≤
      (64000000+44*A*3^s)*(n:ℝ)^4*Real.log (n/δ)^s := by sorry

end FourierSchur.SmallCapacity

end
end

-- Small Capacity Skip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherently omit calls of capacity zero or one, including the
all-empty case in a segmented tensor product. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler GateBounds Tableaux
open SmallCycleControl (Digit)
open scoped Classical
variable {m w : ℕ}

theorem identical (x : Images m → ℂ) (i : Digit m) (hi : i.val < 2) :
    src x i = dst x i := by sorry

theorem skip (hm : m ≤ 1) : (narrow Main.data m w).both 0 0 := by sorry

end FourierSchur.SmallCapacity

end
end

-- Discrete Gaussian Oracle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A reversible implementation of the signed Gaussian threshold. The first
ancilla is the answer bit. Every other wire, including all Bennett work
bits, is restored exactly before applying the phase marker. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DiscreteGaussianOracle
open Model NandCompiler SmallReflectionTM
open GridFlagAux (bitvec code_bitvec bitvec_toNat)
open BitCircuit (HasCost code)
open DiscreteGaussianArithmetic (digits fee threshold_cost)
open DiscreteGaussianError (extra)
variable {n t a g : ℕ}

def unpack (n t : ℕ) (x : Bits (n+t)) : BitVec n × BitVec t :=
  (bitvec n (x ∘ left n t), bitvec t (x ∘ right n t))

theorem unpack_code (x : Bits (n+t)) : code (unpack n t x) = x := by sorry

def CleanTest (f : Bits n → Bool) (D : Circuit (n+(1+a))) : Prop :=
  ∀ x : Bits n, run D (ket (join x (zeros (1+a)))) =
    ket (join x (join (fun _ : Fin 1 => f x) (zeros a)))

theorem sets {f : Bits n → Bool} {D : Circuit (n+(1+a))} (h : CleanTest f D) :
    Sets f D := by sorry

theorem compile {f : BitVec n × BitVec t → Bool} (hf : HasCost f g) :
    ∃ D : Circuit ((n+t)+(1+16*g)), D.length ≤ 192*g+1 ∧
      CleanTest (fun x => f (unpack n t x)) D := by sorry

abbrev test := DiscreteGaussianMatch.predicate

def work (c : ℕ) := 16 * fee (2*c) c (digits c)
def price (c : ℕ) := 192 * fee (2*c) c (digits c) + 1

theorem clean_test (c : ℕ) (hc : 1 ≤ c) :
    ∃ D : Circuit (2*c+(digits c+1)+(1+work c)),
      D.length ≤ price c ∧ CleanTest (test c) D := by sorry

theorem oracle (c : ℕ) (hc : 1 ≤ c) :
    ∃ D : Circuit (2*c+(digits c+1)+(1+work c)),
      D.length ≤ price c ∧ Sets (test c) D := by sorry

open ElementarySize (IsPolynomial const index precision_size gates_size)
open EffectiveLibraryBits (Fast)

theorem fee_poly : IsPolynomial (fun c => fee (2*c) c (digits c)) := by sorry

theorem work_poly : IsPolynomial work := by sorry

theorem price_poly : IsPolynomial price := by sorry

theorem work_fast : Fast work := by sorry

theorem price_fast : Fast price := by sorry

end FourierSchur.DiscreteGaussianOracle

end
end

-- Small Uniform Compare TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform, output-sensitive comparison on arbitrary binary address families -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

variable {w a b d : ℕ → ℕ} {i j k : ∀ q, Fin (w q)}

theorem uniform_negativeAnd (hw : Fast w) (hi : Fast (fun q => (i q).val))
    (hj : Fast (fun q => (j q).val)) (hk : Fast (fun q => (k q).val))
    (hij : ∀ q, i q ≠ j q) (hik : ∀ q, i q ≠ k q) (hjk : ∀ q, j q ≠ k q) :
    Uniform parameters w (fun q => negativeAnd (i q) (j q) (k q) (hij q) (hik q) (hjk q)) := by sorry

theorem readAt_family (ha : Fast a) (hb : Fast b) :
    Fast (fun q => (readAt (a q) (b q)).val) := by sorry

theorem accAt_family (ha : Fast a) (hb : Fast b) :
    Fast (fun q => (accAt (a q) (b q)).val) := by sorry

theorem destAt_family (ha : Fast a) (hb : Fast b) :
    Fast (fun q => (destAt (a q) (b q)).val) := by sorry

theorem uniform_borrowRow (ha : Fast a) (hd : Fast d) (hb : Fast b) :
    Uniform parameters (fun q => testWidth (a q))
      (fun q => borrowRow (a q) (d q) (b q)) := by sorry

theorem uniform_cmpPrefix (ha : Fast a) (hd : Fast d) (hb : Fast b) :
    Uniform parameters (fun q => testWidth (a q))
      (fun q => cmpPrefix (a q) (d q) (b q)) := by sorry

theorem uniform_cmp (ha : Fast a) (hd : Fast d) :
    Uniform parameters (fun q => testWidth (a q)) (fun q => cmp (a q) (d q)) := by sorry

theorem uniform_cmp_pair :
    Uniform parameters (fun q => testWidth q.unpair.1) (fun q => cmp q.unpair.1 q.unpair.2) := by sorry

theorem uniform_cmp_pair_inverse :
    Uniform parameters (fun q => testWidth q.unpair.1)
      (fun q => dagger (cmp q.unpair.1 q.unpair.2)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid History
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The transcript obtained by concatenating the actual forward and
adjoint device lists of all 2J + 4 calls in execution order. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (changes delta width retained)
open InitSchedule (size)
open RowHalving (loss)
open QueryPhysical (Library)
variable {L M r v J Q F : ℕ} {A H : ℝ} {lib : Library} {T : Call → List ℕ}

def emit (T : Call → List ℕ) (a : Call) :=
  if a.change.inverse then (T a).reverse else T a

def logbook (L M r v J : ℕ) (T : Call → List ℕ) :=
  (calls L M r v J).flatMap (emit T)

def upper (L M r v : ℕ) (T : Call → List ℕ) (i : ℕ) :=
  T (high M v L (size (base L r) i))

def lower (L M r v : ℕ) (T : Call → List ℕ) (i : ℕ) :=
  T (low M v L (size (base L r) i))

def last (L M r v : ℕ) (T : Call → List ℕ) (d w : ℕ) (inv : Bool) :=
  T (undo L r v ⟨M,d,w,inv⟩)

def forward (L M r v : ℕ) (T : Call → List ℕ) :=
  let p := last L M r v T
  let w := width M r v
  p r v false ++ (p (2*delta L r) w true).reverse ++ [] ++
    p (height L r) w false ++ (p (base L r) v true).reverse

theorem loop_eq (L M r v J : ℕ) (T : Call → List ℕ) :
    (loop L M r v J).flatMap (emit T) = history (upper L M r v T) (lower L M r v T) J := by sorry

theorem exact_order (h : Input L M r v) (J : ℕ) (T : Call → List ℕ) :
    logbook L M r v J T =
      history (upper L M r v T) (lower L M r v T) J ++ (forward L M r v T).reverse := by sorry

theorem bound_entries {as : List Call} (h : ∀ a ∈ as, Bounded F H (T a)) :
    Bounded (as.length*F) H (as.flatMap (emit T)) := by sorry

theorem book_bound (hs : Compiled lib L M r v J Q F H (allot A L) T) :
    Bounded ((2*J+4)*F) H (logbook L M r v J T) := by sorry

theorem pairs (h : Input L M r v)
    (hs : Compiled lib L M r v J Q F H (allot A L) T) :
    Receipts lib (upper L M r v T) (lower L M r v T) M v (L^5)
      (base L r) (A+1) L (fun _ => Q) (fun _ => Q) J
      (le_trans (data h).2.2.1 (Nat.le_add_right ..)) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Recursion Ledger Fourier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep the bill of one actual Fourier circuit through the two spectator
registers and the variable-length coset isometry. The control fields do
not duplicate this call. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model QueryPhysical GateBounds
open RowHalvingScale (Trace TracedMove)
variable {lib : Library} {l : List ℕ} {n v w : ℕ} {g η : ℝ}

def Fourier (lib : Library) (n w : ℕ) (g η : ℝ) (l : List ℕ) : Prop :=
  let T := narrow Main.data n w
  ∃ a : ℕ, ∃ c : Circuit (T.wires+a), ∃ k : ℕ, (k:ℝ) ≤ g ∧
    Billed (Extended lib) c k l ∧
    ∀ x y, T.valid x y → ‖x‖ = 1 →
      ‖run c (clean T.wires a x) - clean T.wires a y‖ ≤ η

theorem Fourier.local_gates (lib : Library) (h : (narrow Main.data n w).has g η) :
    Fourier lib n w g η [] := by sorry

theorem Fourier.restrict (h : Fourier lib n w g η l) (hvw : v ≤ w) :
    Fourier lib n v g η l := by sorry

theorem Fourier.has (h : Fourier lib n w g η l) {R : ℕ} (hr : Priced lib R) :
    (narrow Main.data n w).has (g+((squares l*R:ℕ):ℝ)) η := by sorry

section
open RectShift
variable {X : Type} {m : ℕ} {x : X → Space n} {y : X → Space m} {B δ : ℝ}

theorem normalized [Fintype X]
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (h : Trace lib (fun a : UnitVec X => ∑ i, a.val i • x i)
      (fun a => ∑ i, a.val i • y i) B δ l) :
    TracedMove lib x y B δ l := by sorry

end
end FourierSchur.RowRecursionLedger

namespace FourierSchur.RectFJ
open QueryPhysical (Library)
open RowRecursionLedger (Fourier)
open RowHalvingScale (Trace)
variable {lib : Library} {l : List ℕ}
open Model NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable
open RectRegisters (Branch)
variable {n d v : ℕ} {g η : ℝ}

theorem joint_billed (hη : 0 ≤ η) (hf : Fourier lib n v g η l) :
    Trace lib (fun a : UnitVec n d v => keep (contents n d) (input a) src)
      (fun a => keep (contents n d) (input a) dst) g η l := by sorry

theorem execute_billed (hη : 0 ≤ η) (hf : Fourier lib n v g η l) (d : ℕ) :
    Trace lib (fun a : UnitVec n d v => onImages (contents n d) (input a))
      (fun a => ∑ i, a.val i • RectRegisters.dst i) g η l := by sorry

end FourierSchur.RectFJ

namespace FourierSchur.RowRecursionLedger
open Model RectRegisters
open SchurFront (wiringBudget)
open RowHalvingScale (Trace TracedMove)
variable {lib : QueryPhysical.Library} {l : List ℕ} {n d v : ℕ} {g δ η : ℝ}

theorem fj (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (hη : 0 ≤ η) (hf : Fourier lib n v g η l) :
    TracedMove lib (src (N:=n) (v:=v) hd) dst
      ((wiringBudget n d δ:ℝ)+g) (δ+η) l := by sorry

end FourierSchur.RowRecursionLedger

/-! The compressed rectangle uses the same billed Fourier circuit three
times. The first and third uses are adjoints. Each call retains its own
copy of the complete tensor history. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open scoped Classical
namespace FourierSchur.RectWalk
open Tableaux RectRegisters RectShift Model NandCompiler
open RectMiddle (front_sum front_smul)
open SchurFront (variableWord)
open RowHalvingScale (TracedMove)
variable {N d v K : ℕ} {B δ : ℝ} {lib : QueryPhysical.Library} {l : List ℕ}

theorem prepare_billed (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : TracedMove lib (src (N:=N) (v:=v) hd) dst B δ l) :
    TracedMove lib initial (RectMiddle.full (N:=N) (v:=v) hd) B δ l.reverse := by sorry

theorem project_billed (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : TracedMove lib (src (N:=N) (v:=v) hd) dst B δ l) (T : ∀ i : Item N d v, SYT i.r) :
    TracedMove lib (fun i => columns hd i (T i)) (fun i => projected hd i (T i)) B δ l := by sorry

theorem change_column_billed (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : TracedMove lib (src (N:=N) (v:=v) hd) dst B δ l)
    (r : Reach (RectReplace.source (N:=N) (v:=v) hd) (RectReplace.target hd) K) :
    TracedMove lib (RectMiddle.lower (N:=N) (v:=v) hd) (fun i => i.final hd)
      (B+K+B) (δ+δ) (l ++ l.reverse) := by sorry

end FourierSchur.RectWalk

namespace FourierSchur.RowRecursionLedger
open Model NandCompiler RectRegisters
open RowHalvingScale (TracedMove Bounded)
open SchurFront (wiringBudget)
open RectEncoder (Label input output complete)
variable {N d v K : ℕ} {g g' δ δ' : ℝ} {l : List ℕ} {lib : QueryPhysical.Library}

def triple (l : List ℕ) := l.reverse ++ l ++ l.reverse

theorem triple_bound {F : ℕ} {H : ℝ} (h : Bounded F H l) : Bounded (3*F) H (triple l) := by sorry

theorem label_move (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (h : TracedMove lib (fun i : Item N d v => ket i.input) (RectOne.final hd) g δ l) :
    TracedMove lib (fun q : Label N d v => ket (input q)) (output hd) g δ l := by sorry

theorem weaken_move {X : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b}
    (h : TracedMove lib x y g δ l) (hg : g ≤ g') (hδ : δ ≤ δ') : TracedMove lib x y g' δ' l := by sorry

theorem join_three (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10)
    (f : Fourier lib N v g δ l)
    (h : Close (HodgeData.source (N:=N) (v:=v) hd) (HodgeData.target hd) K δ) :
    TracedMove lib (fun i : Item N d v => ket i.input) (fun i => i.final hd)
      (3*g + ↑(RectBudget.static N d v + (3*wiringBudget N d δ+K))) (7*δ) (triple l) := by sorry

open RectEncoder (fee bound depth)

theorem rect_raw (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (f : Fourier lib N v g (δ/8) l) :
    TracedMove lib (fun q : Label N d v => ket (input q)) (output (by omega))
      (3*g+↑(fee N d v δ)) δ (triple l) := by sorry

theorem rect_encode : ∃ C c : ℕ, ∀ {lib : QueryPhysical.Library} {l : List ℕ}
    {N d v : ℕ} {δ g : ℝ}, N = d*v → ∀ hd : 2 ≤ d,
    1 ≤ v → 0 < δ → δ ≤ 1/2 → Fourier lib N v g (δ/8) l →
      TracedMove lib (fun q : Label N d v => ket (input q)) (output (by omega))
        (3*g+↑(C*N*(Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊+1)^c)) δ (triple l) := by sorry

theorem rectangle (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : QueryPhysical.Library} {l : List ℕ} {N d v : ℕ} {L g : ℝ}, N = d*v → ∀ hd : 2 ≤ d, 1 ≤ v →
    1 ≤ L → (N:ℝ) ≤ Real.exp (B*L) →
    Fourier lib N v g (Real.exp (-(A*L))/80) l →
      TracedMove lib (fun q : Label N d v => ket (input q)) (output (by omega))
        (3*g+C*N*L^c) (Real.exp (-(A*L))) (triple l) := by sorry

end FourierSchur.RowRecursionLedger

end
end
end

-- Row Recursion Ledger Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compile the zero-controlled suffix separately on each part of the
physical bill. Only one controlled copy of each tensor invocation occurs.
The inactive branch is unchanged on arbitrary (also unnormalized) vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model NandCompiler Control ShuffleLift QueryPhysical
open RowRecursionBoundary (branches packed zero_control)
open RowRecursion (flagged region ideal liftWords Upper branchBits rawBits positioned empty_last)
open RowCut (Words)
open AppendInsert (Source)
variable {M r d h w v N m g R : ℕ} {t G δ : ℝ}
  {lib : Library} {l : List ℕ} {c : Circuit N}

inductive Under (lib : Library) : ∀ n : ℕ, ℕ → Circuit n → Prop
  | plain {k b : ℕ} {u : Circuit k} (hc : Extended lib k b u) :
      Under lib k b u
  | guarded {k b : ℕ} {u : Circuit k} {D : Circuit (k+1)}
      (hc : Extended lib k b u) (hD : D.length ≤ 22*u.length)
      (he : ∀ x z, run D (branches x z) = branches (run u x) z) :
      Under lib (k+1) b D

theorem under_priced (hr : Priced lib R) : Priced (Under lib) (22*R) := by sorry

theorem plain_bill (h : Billed (Extended lib) c g l) :
    Billed (Extended (Under lib)) c g l := by sorry

theorem guard_bill (h : Billed (Extended lib) c g l) :
    ∃ D : Circuit (N+1), ∃ k ≤ 22*g, Billed (Extended (Under lib)) D k l ∧
      ∀ x z, run D (branches x z) = branches (run c x) z := by sorry

theorem Step.plain {X : Type} {weight : X → ℝ} {x : X → Space N} {y : X → Space m}
    (h : Step lib weight x y G δ l) : Step (Under lib) weight x y G δ l := by sorry

def Guarded (lib : Library) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (y : Words (Source M r d h w) → Space m) (G δ : ℝ) (l : List ℕ) : Prop :=
  ∃ K, ∃ hx : region M d ≤ K, ∃ hy : m ≤ K, ∃ u : Circuit (K+1), ∃ j : ℕ,
    let hp : flagged M d ≤ K+1 := by unfold flagged; unfold region at hx; omega
    (j:ℝ) ≤ G ∧ Billed (Extended lib) u j l ∧
    (∀ ψ, ‖run u (ReachPad hp (ideal hd t v ψ)) -
      ReachPad (hy.trans (Nat.le_add_right K 1)) (y ψ)‖ ≤ δ * ‖ψ‖) ∧
    (∀ z : Words (Upper M r d),
        run u (ReachPad hp (liftWords (fun i => branchBits hd i true) z)) =
          slot (flat K 1) (fun _ => true) (ReachPad hx (liftWords (rawBits hd) z)))

theorem guard_suffix (hd : 1 ≤ d) {y : Words (Source M r d h w) → Space m}
    (s : Step lib (fun ψ => ‖ψ‖) (packed hd t v) y G δ l) :
    Guarded (Under lib) hd t v y (1+22*G) δ l := by sorry

theorem Guarded.step {hd : 1 ≤ d} {y : Words (Source M r d h w) → Space m}
    (s : Guarded lib hd t v y G δ l) :
    Step lib (fun ψ => ‖ψ‖) (ideal hd t v) y G δ l := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Row Recursion Ledger Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One charged invocation for each alphabet change and one invocation of
the child, even on a superposition of lower paths, masks and lengths. The
narrow Fourier cost belongs to the gates of the ordinary rectangular
decoder. Only tensor library calls are recorded in the dimension list. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model NandCompiler RectShift AppendInsert QueryPhysical
open RowHalvingScale (TracedMove Shift Extend)
open RowCut (Words)
open CutWidthProjection (Inputs)
open AppendPort (resize column)
open GateBounds (narrow)
open RowRecursion (start start_norm lowerClock)
open RowRecursionBoundary (packed decoded price path)
open RowRecursionChild (cap fits)
variable {M r d c h w v Δ : ℕ} {A B C L G g t δ ε : ℝ}
  {lib : Library} {l lE : List ℕ}

def Encoder (lib : Library) (M c v : ℕ) (hc : 1 ≤ c) (g δ : ℝ) (l : List ℕ) : Prop :=
  TracedMove lib (fun q : RectEncoder.Label (cap M c v) c v => ket (RectEncoder.input q))
    (RectEncoder.output hc) g δ l

theorem encoder_of_local {hc : 1 ≤ c} (lib : Library) (h : RowRecursionChild.Encoder M c v hc g δ) :
    Encoder lib M c v hc g δ [] := by sorry

theorem shift (hu : 1 ≤ r+d) (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (h : ℕ)
    (hδ : 0 ≤ δ) (hc : Shift lib M (r+d) w hu t G δ l) :
    Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (start hu 1) (start hu t) G δ l := by sorry

theorem projected (hd : 1 ≤ d) (hδ : 0 ≤ δ)
    (hc : TracedMove lib (column hd t) (fun q : Inputs M d v => ket (path q)) g δ l) :
    TracedMove lib (packed (M:=M) (r:=r) (h:=h) (w:=w) hd t v)
      (decoded t v) g δ l := by sorry

theorem projected_wide (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : Library} {l : List ℕ} {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Shift lib M d v hd t G δ l →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
    ∀ {r h W : ℕ},
      TracedMove lib (packed (M:=M) (r:=r) (h:=h) (w:=W) hd t v) (decoded t v)
        (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) l.reverse := by sorry

theorem insert_child (hc : 1 ≤ c) (he : Encoder lib M c v hc g δ lE)
    (ht : Shift lib M c v hc t G ε l) :
    TracedMove lib (fun q : Inputs M c v => ket (RectEncoder.input (resize q (fits q))))
      (column hc t) (g + price M (cap M c v) c + G) (δ+ε) (lE++l) := by sorry

theorem child (hc : 1 ≤ d+h) (hδ : 0 ≤ δ+ε)
    (he : Encoder lib M (d+h) v hc g δ lE)
    (ht : Shift lib M (d+h) v hc t G ε l) :
    TracedMove lib (RowRecursionChild.start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v)
      (RowRecursionChild.finish hc t v)
      (g + price M (cap M (d+h) v) (d+h) + G) (δ+ε) (lE++l) := by sorry

open RowRecursionTail (state target output state_norm unsplit)
open RowRecursionChild (finish_le finish_error)
open CutWidth (cutoff)

theorem child_step (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    0 ≤ δ+ε → Encoder lib M (2*Δ+h) v (by omega) g δ lE →
    Shift lib M (2*Δ+h) v (by omega) t G ε l →
    Step lib (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖)
      (RowRecursionChild.start t v) (state (by omega) t)
      (g + price M (cap M (2*Δ+h) v) (2*Δ+h) + G) (δ+ε+Real.exp (-A*L)) (lE++l) := by sorry

theorem tail_step (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (chg : Shift lib M (r+(d+h)) w (by omega) t G δ l) :
    Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (state (by omega) t)
      (target (by omega)) (↑(2*AppendRoute.fee M : ℕ)+G) δ l.reverse := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Interaction Layer Panel Build
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One clock lookup supplies the enable flag for the entire cut.
Each site then uses only the thresholds on its own ancestral path. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open PrefixCoordinates (Sites)
open InteractionLayerShare (Positive ordering)
open InteractionLayerRoute (panel Instruction)
open InteractionLayerLedger.Comb (tree)
open InteractionLayerLink (Strips Pick Panels full)
open InteractionLayerNext.BandTree (Complete)
open QueryCutLevelRows (Cuts)
open QueryKey (interval)
open BitCircuit (width)
variable {M d n i : ℕ} {k l : Positive M} {a : Sites M} {rs : Strips M d}

theorem visible (h : Complete (tree k.val.val) (Nat.clog 2 d) i (rs k))
    (hc : Cuts (rs k)) (hw : ∃ j : Fin d, 2 ≤ (interval (i%Nat.clog 2 d) j).card)
    (v : Instruction (2*M)) :
    read k.val (rs k) a ≠ idle M ∧ read k.val (rs k) a = v ↔
    View k.val a (tree k.val.val) (i/Nat.clog 2 d) v := by sorry

def enabled (rs : Strips M d) (k : Positive M) := decide (rs k ≠ [])

theorem same (h : ∀ k, Pick n i (rs k)) (hc : ∀ k, Cuts (rs k))
    (hf : enabled rs k = enabled rs l)
    (ht : ∀ t ∈ breaks n a, t < k.val.val ↔ t < l.val.val) :
    read k.val (rs k) a = read l.val (rs l) a := by sorry

def price (M n : ℕ) := flagCost M (n+1) (width (Instruction (2*M)))

theorem panels (hM : 0 < M) (h : ∀ k, Pick n i (rs k)) (hc : ∀ k, Cuts (rs k)) :
    Panels rs (price M n) := by sorry

end FourierSchur.InteractionLayerPanel

end
end
