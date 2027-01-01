import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.CircuitPrimitives.WidthSubset
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.CircuitPrimitives.CountPhase
import Reference.PulseGeneration.Flag

-- Original Alphabet Hot Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual one-hot controlled walk on the full seed register -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Control DesignLocal
open RationalPair (library controlled controlled_action controlled_length)
open scoped Classical
variable {n m a b t : ℕ}

def trigger (e : Layout b 2 t) (q : Fin a) : Layout (b+a) 3 (t+a-1) :=
  promote (nest (flat b a) e) (bitLayout (flat t a (.inr q)))

set_option maxRecDepth 6000 in
theorem trigger_action (e : Layout b 2 t) (q : Fin a) (v : RationalPair.Label)
    (x : Space (b+a)) (c : Bits a) :
    split (flat b a) (run (Control.place (trigger e q) (controlled v)) x) c =
      if c q then extend e (RationalPair.gate v) (split (flat b a) x c)
      else split (flat b a) x c := by sorry

theorem trigger_data (e : Layout b 2 t) (q : Fin a) (j : Fin 2) :
    trigger e q (.inl (flat 2 1 (.inl j))) = flat b a (.inl (e (.inl j))) := by sorry

theorem trigger_seed (e : Layout b 2 t) (q : Fin a) :
    trigger e q (.inl (flat 2 1 (.inr 0))) = flat b a (.inr q) := by sorry

def pin (i : Fin n) (v : Fin m) := rows n m ⟨i,v⟩

theorem pin_value (i : Fin n) (v : Fin m) :
    (pin i v).val = v.val + m*i.val := by sorry

theorem label_at (z : Fin n → Fin m) (i : Fin n) (v : Fin m) :
    label z (pin i v) = decide (v = z i) := by sorry

abbrev Word (b n : ℕ) := Fin n → Fin (library.choices b)
abbrev width (b n : ℕ) := b+n*library.choices b

def edgeAt (v : Fin (library.choices b)) := (library.digitEquiv b).symm v

def piece (i : Fin n) (v : Fin (library.choices b)) : Circuit (width b n) :=
  Control.place (trigger (edge b (edgeAt v).1) (pin i v))
    (controlled (RationalPair.code.symm (edgeAt v).2))

theorem piece_length (i : Fin n) (v : Fin (library.choices b)) : (piece i v).length = 9 := by sorry

theorem piece_action (i : Fin n) (v : Fin (library.choices b))
    (x : Space (width b n)) (z : Word b n) :
    split (flat b _) (run (piece i v) x) (label z) =
      if v = z i then (library.gateAt (edgeAt v)).act (split (flat b _) x (label z))
      else split (flat b _) x (label z) := by sorry

theorem pieces (i : Fin n) (l : List (Fin (library.choices b))) (hl : l.Nodup)
    (x : Space (width b n)) (z : Word b n) :
    split (flat b _) (run (l.flatMap (piece i)) x) (label z) =
      if z i ∈ l then (library.gateAt (edgeAt (z i))).act (split (flat b _) x (label z))
      else split (flat b _) x (label z) := by sorry

def rowControl (b : ℕ) (i : Fin n) : Circuit (width b n) :=
  (List.finRange (library.choices b)).flatMap (piece i)

theorem row_action (i : Fin n) (x : Space (width b n)) (z : Word b n) :
    split (flat b _) (run (rowControl b i) x) (label z) =
      (library.gateAt (edgeAt (z i))).act (split (flat b _) x (label z)) := by sorry

def walk (b n : ℕ) : Circuit (width b n) :=
  (List.finRange n).reverse.flatMap (rowControl b)

theorem flat_length {X Y : Type} (l : List X) (c : X → List Y) (m : ℕ)
    (h : ∀ i, (c i).length = m) : (l.flatMap c).length = l.length*m := by sorry

theorem walk_length (b n : ℕ) : (walk b n).length = n*(library.choices b*9) := by sorry

theorem walk_action (b n : ℕ) :
    Branches (label (n:=n) (m:=library.choices b)) (walk b n)
      (fun z => run (library.circuit (fun i => edgeAt (z i)))) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Comparison
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact coherent threshold phase for the original-alphabet parity

Removing the least significant bit reduces the threshold to its ceiling
half. A single extra point phase is needed exactly at an odd boundary.
The construction needs no comparator work register.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control BinaryQFT NandCompiler
open scoped Classical
variable {n j s b : ℕ}

theorem threshold_point (n j : ℕ) (hn : 0 < n) :
    ∃ c : Circuit n, c.length ≤ 4*n^4 ∧
      ∀ (v : Space n) (x : Bits n), run c v x =
        if j % 2 = 1 ∧ number x = j then -v x else v x := by sorry

theorem threshold_step (x : Bits (n+1)) (j : ℕ) :
    (j ≤ number x ↔ (j+1)/2 ≤ number (fun i : Fin n => x i.succ) ∨
      j % 2 = 1 ∧ number x = j) ∧
    (j % 2 = 1 ∧ number x = j → ¬ (j+1)/2 ≤ number (fun i : Fin n => x i.succ)) := by sorry

theorem threshold_phase (n j : ℕ) (hj : 1 ≤ j) :
    ∃ c : Circuit n, c.length ≤ n*(4*n^4) ∧
      ∀ (v : Space n) (x : Bits n), run c v x = if j ≤ number x then -v x else v x := by sorry

theorem inside_val (h : j ≤ s) (i : Fin j) : (inside h i).val = i.val := by sorry

theorem inside_range (h : j ≤ s) (a : Fin (2*s)) :
    a ∈ Set.range (inside h) ↔ a.val < j := by sorry

theorem letterIndex_val (e : s = 2^b) (x : Bits (b+1)) :
    (letterIndex e x).val = number x := by sorry

theorem outside_phase (e : s = 2^b) (h : j ≤ s) (hj : 1 ≤ j) :
    ∃ c : Circuit (b+1), c.length ≤ (b+1)*(4*(b+1)^4) ∧
      ∀ (v : Space (b+1)) (x : Bits (b+1)),
        run c v x = sign (inside h) (letterIndex e x) * v x := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold Check
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Check every rectangular response block for the cover, predecessor and uniqueness rules -/
set_option autoImplicit false
set_option maxHeartbeats 217000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallValid (Rule Comb combine)

theorem last_room (m n : ℕ) :
    area m n+1+(m+1)+3+(1+(m+1)) ≤ foldWidth m n := by sorry

def lastLayout (m n : ℕ) :=
  probeLayout (s:=area m n+1) (n:=m+1) le_rfl (last_room m n)

theorem before_last (m n : ℕ) (j : Fin (testWidth m)) :
    lastLayout m n (.inl j) ≠ wire (area m n) (foldRoom m n) := by sorry

def lastCheck (m n : ℕ) :=
  copyBack (place (lastLayout m n) (blankTest m)) _
    (wire (area m n) (foldRoom m n)) (before_last m n (wire (m+1) (m+1)))

def foldCheck (b : Bool) (m n : ℕ) := checkRows b m n (m+1) ++ lastCheck m n

def foldAccept (b : Bool) (x : Bits (area m n)) :=
  SmallLayer.isWord (fun _ : Unit => zeros (m+1)) (failures b x)

theorem foldCheck_sets (b : Bool) (m n : ℕ) : Sets (foldAccept b) (foldCheck b m n) := by sorry

def unanimity : Rule → Bool
  | .unique => true
  | _ => false

theorem failed_iff (a : Rule) (x : Bits n) :
    failed (unanimity a) x = false ↔ Comb a x := by sorry

def unpackRows (x : Bits (area m n)) : Fin (n+1) → Fin (m+1) → Bool :=
  fun j i => x (rowBit n i j)

theorem fold_semantics (a : Rule) (x : Bits (area m n)) :
    foldAccept (unanimity a) x = combine a (unpackRows x) := by sorry

theorem merge_sets (a : Rule) (m n : ℕ) :
    Sets (fun x : Bits (area m n) => combine a (unpackRows x)) (foldCheck (unanimity a) m n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact wire and amplitude conventions on the entire grid register -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}

theorem grid_surj (g r κ : ℕ) :
    Function.Surjective (gridCode (g:=g) (r:=r) (κ:=κ)) := by sorry

theorem cells_at (u : (Axis g r → ZMod (2^κ)) → Space n)
    (z : Axis g r → ZMod (2^κ)) (y : Bits n) :
    allCells u (Control.pack (Control.flat (gridBits g r κ) n) y (gridCode z)) = u z y := by sorry

def axisWires (κ : ℕ) (m : Axis g r) : Fin κ ↪ Fin (gridBits g r κ) :=
  ⟨fun j => loc (Axis g r) κ (m,j), fun _ _ h =>
    congrArg Prod.snd ((loc (Axis g r) κ).injective h)⟩

theorem grid_at (z : Axis g r → ZMod (2^κ)) (i : Axis g r) (j : Fin κ) :
    gridCode z (loc (Axis g r) κ (i,j)) = code ((toMod κ).symm (z i)) j := by sorry

theorem active_label (z : Axis g r → ZMod (2^κ)) (m : Axis g r) :
    BinaryQFT.label κ (splitBits (BinaryQFT.localLayout (axisWires κ m)) (gridCode z)).2 = z m := by sorry

theorem axis_replace (z : Axis g r → ZMod (2^κ)) (m : Axis g r) (x : Bits κ) :
    let e := BinaryQFT.localLayout (axisWires κ m)
    Control.pack e (splitBits e (gridCode z)).1 x =
      gridCode (Function.update z m (BinaryQFT.label κ x)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Hot Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A specified circuit for coherent basis changes on both words

The list of slots is in the computational wire order. Every slot uses
the same one-hot seed. The right hand slots are mirrored precisely in
the contraction case.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Control GridTensorCore
open RationalPair (library)
open HaarPair (PairSpace basisChange)
open scoped Classical
variable {b n k l s : ℕ}

def siteOrder (k l : ℕ) : List (Site k l) :=
  (List.finRange (k+l)).map finSumFinEquiv.symm

theorem sites_nodup (k l : ℕ) : (siteOrder k l).Nodup := by sorry

theorem sites_full (i : Site k l) : i ∈ siteOrder k l := by sorry

def digitCircuit (z : Word b n) := library.circuit (fun i => edgeAt (z i))

def localData (dual : Bool) (i : Site k l) (z : Word b n) :=
  plainLetter (oriented (onRight dual i) (digitCircuit z))

def data (k l : ℕ) (dual : Bool) (z : Word b n) :=
  batch (dataWires k l b) (fun i => localData dual i z) (siteOrder k l)

theorem data_action (k l : ℕ) (dual : Bool) (z : Word b n) :
    tensorAction k l dual (digitCircuit z) (data k l dual z) := by sorry

abbrev total (k l b n : ℕ) := dataSize k l b + n*library.choices b

def atSite (b n : ℕ) (dual : Bool) (i : Site k l) : Circuit (total k l b n) :=
  place (QueryPhysical.wires (bankLayout (dataWires k l b) i) (n*library.choices b))
    (codedLetter (b:=b) (a:=n*library.choices b) (oriented (onRight dual i) (walk b n)))

def change (k l b n : ℕ) (dual : Bool) : Circuit (total k l b n) :=
  (siteOrder k l).flatMap (atSite b n dual)

theorem change_length (k l b n : ℕ) (dual : Bool) :
    (change k l b n dual).length = (k+l)*(n*(library.choices b*9)) := by sorry

theorem change_action (k l b n : ℕ) (dual : Bool) :
    Branches (label (n:=n) (m:=library.choices b)) (change k l b n dual)
      (fun z => run (data k l dual z)) := by sorry

theorem basis_both (k l : ℕ) (dual : Bool) (e : s = 2^b) (z : Word b n)
    (v : PairSpace k l s) :
    let U := PairLibrary.matrixCast e (run (digitCircuit z))
    let input := register k l e label z
    run (change k l b n dual) (input v) = input (basisChange k l dual U v) ∧
    run (dagger (change k l b n dual)) (input v) = input (star (basisChange k l dual U) v) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Parity Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Digital parity and seed-dependent parity for the contraction average

A prefix comparison on each letter of word A implements the outside
count phase. Its conjugate by the shared walk circuit is precisely the
operator used between adjacent calls in the continuous construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore HaarFinalParam
open PaddedPhysical (countPower)
open HaarPair (PairSpace)
open scoped Classical
variable {I : Type} {a b k l s j g r L d : ℕ}

def parityCost (k b : ℕ) := k*((b+1)*(4*(b+1)^4))

theorem parity_partial (l : ℕ) (e : s = 2^b) (h : j ≤ s) (hj : 1 ≤ j)
    (S : Finset (Fin k)) :
    ∃ c : Circuit (dataSize k l b), c.length ≤ parityCost S.card b ∧
      ∀ (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)), run c v x =
        (∏ i ∈ S, sign (inside h) ((pairIndex k l e x).1 i)) * v x := by sorry

theorem parity_circuit (k l : ℕ) (e : s = 2^b) (h : j ≤ s) (hj : 1 ≤ j) :
    ∃ c : Circuit (dataSize k l b), c.length ≤ parityCost k b ∧
      ∀ v : PairSpace k l s, run c (pairEncode k l e v.val) =
        pairEncode k l e (parity k l s (inside h) v).val := by sorry

theorem parity_packets [Fintype I] (k l : ℕ) (e : s = 2^b) (h : j ≤ s) (hj : 1 ≤ j)
    (key : I → Bits a) :
    ∃ c : Circuit (dataSize k l b+a), c.length ≤ parityCost k b ∧
      ∀ v : I → PairSpace k l s, run c (packets e key v) =
        packets e key (fun z => parity k l s (inside h) (v z)) := by sorry

namespace PairLibrary
variable (G : PairLibrary)

theorem dressed_circuit (k l : ℕ) (e : g*r = 2^bits L countPower d)
    (h : j ≤ g*r) (hj : 1 ≤ j) (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    let b := bits L countPower d
    let n := G.length L d a
    let key := G.seedBits e hL a q
    let D := G.sampler e hL a
    ∃ c : Circuit (dataSize k l b + seedWidth n (G.choices b) q),
      c.length ≤ parityCost k b + 2*((k+l)*G.controlCost b n q) ∧
      ∀ v : Fin D.n → PairSpace k l (g*r), run c (packets e key v) =
        packets e key (fun z => dressed (g:=g) (r:=r) k l h D z (v z)) := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold Check TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing every physical row and the final signed result of a path-response batch -/
set_option autoImplicit false
set_option maxHeartbeats 195000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {v r j : ℕ → ℕ} {f : ℕ → Bool}

theorem area_fast (hr : Fast r) (hv : Fast v) : Fast (fun q => area (r q) (v q)) := by sorry

theorem foldRoom_fast (hr : Fast r) (hv : Fast v) : Fast (fun q => foldRoom (r q) (v q)) := by sorry

theorem foldWidth_fast (hr : Fast r) (hv : Fast v) : Fast (fun q => foldWidth (r q) (v q)) := by sorry

theorem row_cost (b : Bool) (m n j : ℕ) :
    0 < (checkRow b m n j).length ∧ (checkRow b m n j).length ≤ 7+14*(n+1) := by sorry

theorem uniform_checkRow (hf : Fast f) (hr : Fast r) (hv : Fast v) (hj : Fast j) :
    Uniform parameters (fun q => foldWidth (r q) (v q))
      (fun q => checkRow (f q) (r q) (v q) (j q)) := by sorry

theorem uniform_checkRows (hf : Fast f) (hr : Fast r) (hv : Fast v) :
    Uniform parameters (fun q => foldWidth (r q) (v q))
      (fun q => checkRows (f q) (r q) (v q) (r q+1)) := by sorry

theorem uniform_lastCheck (hr : Fast r) (hv : Fast v) :
    Uniform parameters (fun q => foldWidth (r q) (v q))
      (fun q => lastCheck (r q) (v q)) := by sorry

theorem uniform_foldCheck (hf : Fast f) (hr : Fast r) (hv : Fast v) :
    Uniform parameters (fun q => foldWidth (r q) (v q))
      (fun q => foldCheck (f q) (r q) (v q)) := by sorry

theorem foldCheck_cost (b : Bool) (m n : ℕ) : (foldCheck b m n).length ≤ 38*area m n := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Axis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A centered Fourier transform on one selected coordinate -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}

def centered : (κ : ℕ) → Circuit κ
  | 0 => []
  | p+1 => BinaryQFT.gridTransform p

theorem centered_entry (hκ : 0 < κ) (x y : Bits κ) :
    Generation.entry κ (run (centered κ)) y x =
      Grid.gridDFT (BinaryQFT.label κ y) (BinaryQFT.label κ x) := by sorry

theorem centered_length (κ : ℕ) : (centered κ).length ≤ κ^2 + 3*κ + 2 := by sorry

def axisCircuit (κ : ℕ) (m : Axis g r) : Circuit (gridBits g r κ) :=
  Control.place (BinaryQFT.localLayout (axisWires κ m)) (centered κ)

theorem axis_at (hκ : 0 < κ) (m : Axis g r) (u : Space (gridBits g r κ))
    (z : Axis g r → ZMod (2^κ)) :
    run (axisCircuit κ m) u (gridCode z) =
      ∑ j, Grid.gridDFT (z m) j * u (gridCode (Function.update z m j)) := by sorry

theorem axis_eval {M V : Type} [Fintype M] [DecidableEq M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {N : ℕ} [NeZero N] (m : M) (u : SamplesOn M N V) (z : M → ZMod N) :
    axisDFT N V m u z = ∑ j, Grid.gridDFT (z m) j • u (Function.update z m j) := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Site Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Tape addresses of one coherent basis change -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation Control SmallEraseTM
open RationalPair (library controlled Renders)
open scoped Classical
variable {b n k l a r t p : ℕ}

theorem stream_nested (e : Layout n b a) (f : Layout b k r) (c : Circuit k) {T : Tape}
    (h : Stream p (place (nest e f) c) T) : Stream p (place e (place f c)) T := by sorry

theorem orient_place (e : Layout n b a) (d : Bool) (c : Circuit b) :
    oriented d (place e c) = place e (oriented d c) := by sorry

theorem wires_left (e : Layout n b a) (i : Fin b) :
    QueryPhysical.wires e r (.inl (flat b r (.inl i))) = flat n r (.inl (e (.inl i))) := by sorry

theorem wires_right (e : Layout n b a) (i : Fin r) :
    QueryPhysical.wires e r (.inl (flat b r (.inr i))) = flat n r (.inr i) := by sorry

def siteBlock (b n : ℕ) (i : Site k l) :=
  nest (QueryPhysical.wires (bankLayout (dataWires k l b) i) (n*library.choices b))
    (QueryPhysical.wires (flat b 1) (n*library.choices b))

theorem site_data (i : Site k l) (j : Fin b) :
    (siteBlock b n i (.inl (flat b _ (.inl j)))).val =
      j.val+(b+1)*(finSumFinEquiv i).val := by sorry

theorem site_seed (i : Site k l) (j : Fin (n*library.choices b)) :
    (siteBlock b n i (.inl (flat b _ (.inr j)))).val = dataSize k l b + j.val := by sorry

def ports (off edge control : ℕ) (p : Fin 3) :=
  if p.val = 2 then control else edge+p.val+off

def tripleLayout (i : Site k l) (j : Fin n) (v : Fin (library.choices b)) :=
  nest (siteBlock b n i) (trigger (DesignLocal.edge b (edgeAt v).1) (pin j v))

theorem ports_correct (i : Site k l) (j : Fin n) (v : Fin (library.choices b)) :
    (fun r => (tripleLayout i j v (.inl r)).val) =
      ports ((b+1)*(finSumFinEquiv i).val) (v.val / 64)
        (dataSize k l b + (v.val + library.choices b*j.val)) := by sorry

def smallBlock (d : Bool) (v : Fin (library.count+1)) :=
  oriented d (controlled (RationalPair.code.symm v))

abbrev Writer := Bool → Fin (library.count+1) → (Fin 3 → ℕ) → ℕ → Tape

def Sound (F : Writer) := ∀ d v, Renders (smallBlock d v) (F d v)

theorem writer_exists : ∃ F, Sound F := by sorry

def pieceTape (F : Writer) (d : Bool) (b size i j v p : ℕ) :=
  F d (WalkPrinter.choice v)
    (ports ((b+1)*i) (v/64) (size+(v+library.choices b*j))) p

theorem piece_stream {F : Writer} (hf : Sound F) (d : Bool) (i : Site k l) (j : Fin n)
    (v : Fin (library.choices b)) (p : ℕ) :
    Stream p (place (siteBlock b n i) (oriented d (piece j v)))
      (pieceTape F d b (dataSize k l b) (finSumFinEquiv i).val j.val v.val p) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Hot Design
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The exact sampler of Lemma 7.3 on the one-hot encoding

The same physical ordered word prepares each basis-change branch and
its adjoint. The full probability amplitudes are prepared exactly.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Control HaarFinalParam
open PaddedPhysical (countPower)
open HaarPair (PairSpace basisChange)
open RationalPair (library)
open scoped Classical
variable {L d s b n m k l : ℕ}

def seeds (n : ℕ) : (m : ℕ) → Circuit (n*m)
  | 0 => []
  | u+1 => seed n u

theorem seeds_length (n m : ℕ) : (seeds n m).length = n*m := by sorry

theorem seeds_action (n m : ℕ) (hm : 0 < m) :
    run (seeds n m) (NandCompiler.ket (NandCompiler.zeros _)) =
      ∑ z : Fin n → Fin m, (mass m)⁻¹ ^ n • NandCompiler.ket (label z) := by sorry

def key (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) :=
  label ∘ library.sampleDigits e hL a

theorem key_injective (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) :
    Function.Injective (key e hL a) := by sorry

theorem weight (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ)
    (z : Fin (library.sampler e hL a).n) :
    (Real.sqrt ((library.sampler e hL a).p z) : ℂ) =
      (mass (library.choices (bits L countPower d)))⁻¹ ^ library.length L d a := by sorry

theorem exact_seed (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) :
    let n := library.length L d a
    let m := library.choices (bits L countPower d)
    let D := library.sampler e hL a
    run (seeds n m) (NandCompiler.ket (NandCompiler.zeros _)) =
      ∑ z : Fin D.n, (Real.sqrt (D.p z) : ℂ) • NandCompiler.ket (key e hL a z) := by sorry

theorem branch_matrix (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ)
    (z : Fin (library.sampler e hL a).n) :
    PairLibrary.matrixCast e (run (digitCircuit (library.sampleDigits e hL a z))) =
      (library.sampler e hL a).U z := by sorry

theorem exact_basis (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a : ℝ) :
    let b := bits L countPower d
    let n := library.length L d a
    let D := library.sampler e hL a
    let c := change k l b n dual
    ∀ v : Fin D.n → PairSpace k l s,
      run c (packets e (key e hL a) v) = packets e (key e hL a)
        (fun z => basisChange k l dual (D.U z) (v z)) ∧
      run (dagger c) (packets e (key e hL a) v) = packets e (key e hL a)
        (fun z => star (basisChange k l dual (D.U z)) (v z)) := by sorry

def preludeGates (k l b n : ℕ) (d : Bool) : Circuit (total k l b n) :=
  place (GridFlagAux.turn (flat (dataSize k l b) _)) (seeds n (library.choices b)) ++
  change k l b n d

theorem prelude_length (k l b n : ℕ) (dual : Bool) :
    (preludeGates k l b n dual).length =
      n*library.choices b + (k+l)*(n*(library.choices b*9)) := by sorry

theorem prelude_action (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a : ℝ) (v : PairSpace k l s) :
    let b := bits L countPower d
    let n := library.length L d a
    let D := library.sampler e hL a
    let x := clean _ (n*library.choices b) (pairEncode k l e v.val)
    let y := packets e (key e hL a) (seededData dual D v)
    let c := preludeGates k l b n dual
    run c x = y ∧ run (dagger c) y = x := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Small Uniform Response
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Enumerate the seven tableau tests and their blocks by Euclidean division -/
set_option autoImplicit false
set_option maxHeartbeats 197000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallValid (Test Rule mode Pass read side combine result decode Raw accepted tests chunks
  spanSize blocks)
open Tableaux (FourierLabel)

def ruleOf (j : ℕ) : Test :=
  if j = 0 then none else
  if j = 1 then some (false,none) else
  if j = 2 then some (true,none) else
  if j = 3 then some (false,some false) else
  if j = 4 then some (false,some true) else
  if j = 5 then some (true,some false) else some (true,some true)

theorem rule_cover (a : Test) : ∃ j < 7, ruleOf j = a := by sorry

def ruleAt (i : ℕ) := ruleOf (i%7)
def ruleBit (i : ℕ) := unanimity (mode (ruleAt i))

theorem ruleBit_fast : Fast ruleBit := by sorry

def chunkAt (r i : ℕ) : Fin (r+1) := ⟨min (i/7) r,by omega⟩

theorem chunkAt_fast {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Fast (fun q => (chunkAt (u q) (v q)).val) := by sorry

theorem schedule_covers (a : Test) (b : Fin (n+1)) :
    ∃ i : Fin (7*(n+1)), ruleAt i.val = a ∧ chunkAt n i.val = b := by sorry

def packedRows (f : Fin (n+1) → Fin (m+1) → Bool) : Bits (area m n) :=
  fun i => f (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1

theorem unpack_packed (f : Fin (n+1) → Fin (m+1) → Bool) :
    unpackRows (packedRows f) = f := by sorry

def responsesAt (c : SmallValid.Chunks k (n+1) (m+1)) (i : ℕ) (z : Raw k) :
    Fin (n+1) → Fin (m+1) → Bool :=
  let a := ruleAt i
  result c (mode a) (SmallValid.decode (read (side false a) z)) (SmallValid.decode (read (side true a) z)) (chunkAt n i)

def responseFlag (c : SmallValid.Chunks k (n+1) (m+1)) (i : ℕ) (z : Raw k) :=
  foldAccept (ruleBit i) (packedRows (responsesAt c i z))

theorem response_iff (c : SmallValid.Chunks k (n+1) (m+1)) (i : ℕ) (z : Raw k) :
    responseFlag c i z = true ↔ ∀ a, SmallValid.Comb (mode (ruleAt i))
      (fun j => responsesAt c i z j a) := by sorry

theorem response_valid (c : SmallValid.Chunks k (n+1) (m+1)) (hc : SmallValid.Covers c) (z : Raw k) :
    (∀ i : Fin (7*(n+1)), responseFlag c i.val z = true) ↔
      ∃ L : FourierLabel k, BitCircuit.code (SmallValid.label L) = BitCircuit.code z := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact DFT and adjoint on all grid labels beside arbitrary coherent data -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def onGrid (g r κ : ℕ) (J : V →ₗᵢ[ℂ] Space n) :
    SamplesOn (Axis g r) (2^κ) V →ₗᵢ[ℂ] Space (gridBits g r κ + n) where
  toFun v := allCells (κ:=κ) (fun z => J (v z))
  map_add' x y := by
    simp only [allCells,PulseCompact.join,TensorCall.controlled,PiLp.add_apply,one_smul,
      map_add,sum_add_distrib]
  map_smul' c x := by
    simp only [allCells,PulseCompact.join,TensorCall.controlled,PiLp.smul_apply,one_smul,
      map_smul,RingHom.id_apply,smul_sum]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖PulseCompact.join (gridCode (κ:=κ)) (fun z => J (x z))‖^2 = ‖x‖^2
    rw [join_mass _ (grid_inj g r κ),PiLp.norm_sq_eq_of_L2]
    simp only [LinearIsometry.norm_map]

def gridSequence (κ : ℕ) : List (Axis g r) → Circuit (gridBits g r κ)
  | [] => []
  | m :: ms => gridSequence κ ms ++ axisCircuit κ m

theorem sequence_at (hκ : 0 < κ) (ms : List (Axis g r)) (J : V →ₗᵢ[ℂ] Space n)
    (u : SamplesOn (Axis g r) (2^κ) V) (y : Bits n) (w : Space (gridBits g r κ))
    (hw : ∀ z, w (gridCode z) = J (u z) y) (z : Axis g r → ZMod (2^κ)) :
    run (gridSequence κ ms) w (gridCode z) = J (gridDFTList (2^κ) V ms u z) y := by sorry

def forwardCircuit (κ n : ℕ) (ms : List (Axis g r)) : Circuit (gridBits g r κ + n) :=
  Control.place (Control.flat (gridBits g r κ) n) (gridSequence κ ms)

theorem forward_exact (hκ : 0 < κ) (ms : List (Axis g r)) (J : V →ₗᵢ[ℂ] Space n)
    (u : SamplesOn (Axis g r) (2^κ) V) :
    run (forwardCircuit κ n ms) (onGrid g r κ J u) =
      onGrid g r κ J (gridDFTList (2^κ) V ms u) := by sorry

def switchCircuit (κ n : ℕ) (ms : List (Axis g r)) (q q' : Bool) :
    Circuit (gridBits g r κ + n) :=
  if q = q' then [] else if q' then forwardCircuit κ n ms else dagger (forwardCircuit κ n ms)

theorem switch_exact (hκ : 0 < κ) (ms : List (Axis g r)) (J : V →ₗᵢ[ℂ] Space n)
    (q q' : Bool) (u : SamplesOn (Axis g r) (2^κ) V) :
    run (switchCircuit κ n ms q q') (onGrid g r κ J u) =
      onGrid g r κ J (switch (gridDFTList (2^κ) V ms) q q' u) := by sorry

theorem allCells_switch (hκ : 0 < κ) (ms : List (Axis g r)) (q q' : Bool)
    (u : SamplesOn (Axis g r) (2^κ) (Space n)) :
    run (switchCircuit κ n ms q q') (allCells fun z => u z) =
      allCells (fun z => switch (gridDFTList (2^κ) (Space n) ms) q q' u z) := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Basis Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All gate records for the ordered coherent basis program -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation Control SmallEraseTM
open RationalPair (library)
variable {b n m k l a p : ℕ} {F : Writer}

theorem stream_list {I : Type} (l : List I) (c : I → Circuit m) (f : I → Tape)
    (h : ∀ i, Stream p (c i) (f i)) :
    Stream p (l.flatMap c) (l.flatMap f) := by sorry

theorem stream_range (c : Fin n → Circuit m) (f : ℕ → Tape)
    (h : ∀ i, Stream p (c i) (f i.val)) :
    Stream p ((List.finRange n).flatMap c) ((List.range n).flatMap f) := by sorry

theorem stream_reverse (c : Fin n → Circuit m) (f : ℕ → Tape)
    (h : ∀ i, Stream p (c i) (f i.val)) :
    Stream p ((List.finRange n).reverse.flatMap c) ((List.range n).flatMap (fun i => f (n-1-i))) := by sorry

theorem place_flatMap {I : Type} (e : Layout m b a) (d : Bool) (c : I → Circuit b)
    (l : List I) :
    place e (oriented d (l.flatMap c)) = l.flatMap (fun i => place e (oriented d (c i))) := by sorry

def rowProgram (F : Writer) (d : Bool) (b size i j p : ℕ) :=
  (List.range (library.choices b)).flatMap (fun v => pieceTape F d b size i j v p)

def siteTape (F : Writer) (d : Bool) (b n size i p : ℕ) :=
  (List.range n).flatMap (fun j => rowProgram F d b size i (n-1-j) p)

theorem site_stream (hf : Sound F) (b n : ℕ) (dual : Bool) (i : Site k l) (p : ℕ) :
    Stream p (atSite b n dual i)
      (siteTape F (onRight dual i) b n (dataSize k l b) (finSumFinEquiv i).val p) := by sorry

def side (k i : ℕ) (d : Bool) : Bool := if i < k then false else d

theorem side_eq (i : Site k l) (d : Bool) :
    side k (finSumFinEquiv i).val d = onRight d i := by sorry

def basisTape (F : Writer) (k l b n : ℕ) (d : Bool) (p : ℕ) :=
  (List.range (k+l)).flatMap (fun i => siteTape F (side k i d) b n (dataSize k l b) i p)

theorem basis_stream (hf : Sound F) (k l b n : ℕ) (d : Bool) (p : ℕ) :
    Stream p (change k l b n d) (basisTape F k l b n d p) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Small Uniform Response Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From outputs of the chunk lookups to both valid Young paths and the common shape -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallValid (Rule Raw chunks blocks spanSize)
open Tableaux (FourierLabel)

def subRows (k : ℕ) := spanSize k - 1
def subCols (k : ℕ) := blocks k - 1

theorem subRows_eq (k : ℕ) : subRows k + 1 = spanSize k := by sorry

theorem subCols_eq (k : ℕ) : subCols k + 1 = blocks k := by sorry

theorem subRows_fast : Fast subRows := by sorry

theorem subCols_fast : Fast subCols := by sorry

def blocksOf (hk : 0 < k) : SmallValid.Chunks k (subCols k+1) (subRows k+1) :=
  fun a b => chunks hk (Fin.cast (subCols_eq k) a) (Fin.cast (subRows_eq k) b)

theorem blocks_covering (hk : 0 < k) : SmallValid.Covers (blocksOf hk) := by sorry

def mergeRows (k i : ℕ) := foldCheck (ruleBit i) (subRows k) (subCols k)
def mergeWidth (k : ℕ) := foldWidth (subRows k) (subCols k)
def responseBits (hk : 0 < k) (i : ℕ) (z : Raw k) :=
  packedRows (responsesAt (blocksOf hk) i z)

def passed (hk : 0 < k) (i : ℕ) (z : Raw k) : Prop :=
  ∃ y, run (mergeRows k i)
    (ket (join (responseBits hk i z) (zeros (1+foldRoom (subRows k) (subCols k))))) = ket y ∧
      y (wire (area (subRows k) (subCols k)) (foldRoom (subRows k) (subCols k))) = true

theorem passed_iff (hk : 0 < k) (i : ℕ) (z : Raw k) :
    passed hk i z ↔ responseFlag (blocksOf hk) i z = true := by sorry

theorem path_decision (hk : 0 < k) (z : Raw k) :
    (∀ i : Fin (7*blocks k), passed hk i.val z) ↔
      ∃ L : FourierLabel k, BitCircuit.code (SmallValid.label L) = BitCircuit.code z := by sorry

theorem merge_cost (k i : ℕ) :
    (mergeRows k i).length ≤ 38*(k + blocks k) ∧ mergeWidth k ≤ 12*(k + blocks k) := by sorry

theorem uniform_mergeRows : Uniform parameters (fun z => mergeWidth z.unpair.1)
    (fun z => mergeRows z.unpair.1 z.unpair.2) := by sorry

theorem uniform_mergeRows_inverse : Uniform parameters (fun z => mergeWidth z.unpair.1)
    (fun z => dagger (mergeRows z.unpair.1 z.unpair.2)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gate counts of the full grid transform, including the dense regime -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}

open HaarFinalParam
variable {K p c L : ℕ} {a A : ℝ}

theorem sequence_length (κ : ℕ) (ms : List (Axis g r)) :
    (gridSequence κ ms).length ≤ ms.length * (κ^2+3*κ+2) := by sorry

theorem switch_length (κ n : ℕ) (ms : List (Axis g r)) (q q' : Bool) :
    (switchCircuit κ n ms q q').length ≤ ms.length * (κ^2+3*κ+2) := by sorry

theorem full_length (g r κ n : ℕ) (q q' : Bool) :
    (switchCircuit κ n (univ : Finset (Axis g r)).toList q q').length ≤
      4*(g*r)*r * (κ^2+3*κ+2) := by sorry

theorem dense_length (hg : g = Moments.groupCount K p) (hr : r = Moments.groupSize K p)
    (hd : 2^p ≤ K) (κ n : ℕ) (q q' : Bool) :
    (switchCircuit κ n (univ : Finset (Axis g r)).toList q q').length ≤
      8*K * (κ^2+3*κ+2) := by sorry

def clockFactor (a A : ℝ) (c : ℕ) : ℝ :=
  (A+1+2+4*(a+(degree c:ℝ)+2)+2)/Real.log 2 + 4

theorem clock_upper (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) :
    ((clockDepth a A L c + 3 : ℕ):ℝ) ≤ clockFactor a A c * L := by sorry

theorem dense_price (hg : g = Moments.groupCount K p) (hr : r = Moments.groupSize K p)
    (hd : 2^p ≤ K) (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    (n : ℕ) (q q' : Bool) :
    ((switchCircuit (2*clockDepth a A L c) n (univ : Finset (Axis g r)).toList q q').length:ℝ) ≤
      32 * K * (clockFactor a A c)^2 * (L:ℝ)^2 := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Digital Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint data words in the standard binary encoding, with no product-state restriction -/
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l : ℕ}

abbrev pairBits (k l g r : ℕ) :=
  width (Word k (2*(g*r)) × Word l (2*(g*r)))

theorem pair_width (k l g r : ℕ) :
    pairBits k l g r = (k+l) * Nat.clog 2 (2*(g*r)) := by sorry

def wordRegister (I : Type) [Fintype I] [Encoding I] :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] Space (width I) where
  toFun v := ∑ i, v i • NandCompiler.ket (code i)
  map_add' v w := by simp only [PiLp.add_apply,add_smul,sum_add_distrib]
  map_smul' c v := by simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sum]
  norm_map' v := by
    exact ShuffleLift.norm_basis (code (A:=I)) (fun _ _ h => Encoding.inj h) (fun i => v i)

def jointData (k l g r : ℕ) : States k l g r →ₗᵢ[ℂ] Space (pairBits k l g r) :=
  (wordRegister (Word k (2*(g*r)) × Word l (2*(g*r)))).comp
    (HaarPair.space k l (2*(g*r)) (g*r)).subtypeₗᵢ

def digitalWires (κ k l g r : ℕ) :=
  onGrid (V:=States k l g r) (n:=pairBits k l g r) g r κ (jointData k l g r)

def initialGrid (κ k l g r : ℕ) (q : Bool) (v : W k l g r) :=
  digitalWires κ k l g r (encodeBasis (2^κ) k l g r q v)

def unpackWire {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (J : E →ₗᵢ[ℂ] F) :=
  ContinuousLinearMap.adjoint J.toContinuousLinearMap

theorem unpackWire_apply {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (J : E →ₗᵢ[ℂ] F) (x : E) :
    unpackWire J (J x) = x := by sorry

def reconstruct (κ k l g r : ℕ) (w : Space (gridBits g r κ + pairBits k l g r)) :=
  ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=Field (Axis g r) (States k l g r))
    (F:=Digital (2^κ) k l g r) (boxE (Axis g r) (2^κ) (States k l g r))
    (unpackWire (E:=Digital (2^κ) k l g r) (F:=Space (gridBits g r κ + pairBits k l g r))
      (digitalWires κ k l g r) w)

theorem run_wires (hκ : 0 < κ) (ms : List (Axis g r)) (q q' : Bool) (x : Digital (2^κ) k l g r) :
    Model.run (switchCircuit κ (pairBits k l g r) ms q q') (digitalWires κ k l g r x) =
      digitalWires κ k l g r (switch (gridDFTList (2^κ) (States k l g r) ms) q q' x) := by sorry

theorem circuit_defect (hκ : 0 < κ) (ms : List (Axis g r)) (q q' : Bool) (v : W k l g r) :
    ‖Model.run (switchCircuit κ (pairBits k l g r) ms q q') (initialGrid κ k l g r q v) -
        initialGrid κ k l g r q' v‖ =
      ‖changeDefect (k:=k) (l:=l) (2^κ) ms q q' v‖ := by sorry

theorem circuit_decoded (hκ : 0 < κ) (ms : List (Axis g r)) (q q' : Bool) (v : W k l g r) :
    reconstruct κ k l g r (Model.run (switchCircuit κ (pairBits k l g r) ms q q')
      (initialGrid κ k l g r q v)) - basisMap k l g r q' v =
      inverseDefect (k:=k) (l:=l) (2^κ) ms q q' v := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Basis Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial-time emission of all coherent basis blocks -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation SmallEraseTM A2TM EffectiveLibraryBits EffectiveLibraryBinary
open RationalPair (library)
variable {α : Type} [Data α] {k l b n s i j v p : α → ℕ} {d : α → Bool} {F : Writer}

theorem choices_small (hb : Small b) : Small (fun a => library.choices (b a)) := by sorry

theorem ports_fast (hb : Fast b) (hs : Fast s) (hi : Fast i) (hj : Fast j) (hv : Fast v)
    (t : Fin 3) : Fast (fun a => ports ((b a+1)*i a) (v a/64)
      (s a + (v a + library.choices (b a)*j a)) t) := by sorry

theorem piece_fast (hf : Sound F) (hd : Fast d) (hb : Fast b) (hs : Fast s)
    (hi : Fast i) (hj : Fast j) (hv : Fast v) (hp : Small p) :
    Fast (fun a => pieceTape F (d a) (b a) (s a) (i a) (j a) (v a) (p a)) := by sorry

theorem rowProgram_fast (hf : Sound F) (hd : Fast d) (hb : Small b)
    (hs : Fast s) (hi : Fast i) (hj : Fast j) (hp : Small p) :
    Fast (fun a => rowProgram F (d a) (b a) (s a) (i a) (j a) (p a)) := by sorry

theorem site_fast (hf : Sound F) (hd : Fast d) (hb : Small b) (hn : Small n)
    (hs : Fast s) (hi : Fast i) (hp : Small p) :
    Fast (fun a => siteTape F (d a) (b a) (n a) (s a) (i a) (p a)) := by sorry

theorem basis_fast (hf : Sound F) (hk : Small k) (hl : Small l) (hb : Small b)
    (hn : Small n) (hd : Fast d) (hp : Small p) :
    Fast (fun a => basisTape F (k a) (l a) (b a) (n a) (d a) (p a)) := by sorry

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Small Uniform Response Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The rectangular response table is written with its two indices in the order of the fold -/
set_option autoImplicit false
set_option maxHeartbeats 230000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open BitCircuit (width loc Encoding)
open NandCompiler (Apart ZeroOn)
abbrev ReplyTable (m n : ℕ) := Fin (n+1) → Fin (m+1) → Bool

def replyIndex (m n : ℕ) (i : Fin (area m n)) : Fin (width (ReplyTable m n)) :=
  let p : Fin (m+1) × Fin (n+1) := finProdFinEquiv.symm i
  loc (Fin (n+1)) _ (p.2,loc (Fin (m+1)) _ (p.1,0))

theorem replyIndex_bijective (m n : ℕ) : Function.Bijective (replyIndex m n) := by sorry

def replyEquiv (m n : ℕ) := Equiv.ofBijective _ (replyIndex_bijective m n)

theorem reply_index_code (x : ReplyTable m n) (j : Fin (area m n)) :
    BitCircuit.code x (replyEquiv m n j) = packedRows x j := by sorry

def putAt {s z W : ℕ} (h : s+z ≤ W) (i : Fin z) : Fin W := ⟨s+i.val,by omega⟩

theorem put_inj {s z W : ℕ} (h : s+z ≤ W) : Function.Injective (putAt h) := by sorry

variable {A : Type} [Encoding A] {H D G : ℕ}

def Records (F : A → ReplyTable m n)
    (U : Circuit (width A+(1+H))) : Prop :=
  ∀ z, ∃ v, run U (ket (join (BitCircuit.code z) (zeros (1+H)))) = ket v ∧
    v (wire (width A) H) = false ∧
    (∀ i : Fin (area m n), ∀ j, j.val = width A+1+i.val → v j = packedRows (F z) i) ∧
    ∀ j, width A+1+area m n ≤ j.val → v j = false

theorem record_exists {F : A → ReplyTable m n} (h : SmallBatch.Realizes F D G)
    (hh : area m n+D ≤ H) :
    ∃ U : Circuit (width A+(1+H)), U.length ≤ G ∧ Records F U := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Integral
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The exact cell averages of vacuum in the physical oscillator coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open MeasureTheory Grid
theorem gaussian_same (x : ℝ) :
    (HermiteState.gaussian x : ℂ) = GridGaussian.gaussian x := by sorry

def cellAmplitude (N : ℕ) [NeZero N] (j : ZMod N) : ℂ :=
  Grid.encode (spacing N) GridGaussian.gaussian (signed j)

theorem product_average {M V : Type} [Fintype M] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {N : ℕ} [NeZero N]
    (z : M → ZMod N) (v : V) :
    PulseGrid.average (fun x : M → ℝ => (∏ i, GridGaussian.gaussian (x i)) • v) z =
      (∏ i, cellAmplitude N (z i)) • v := by sorry

theorem projection {N : ℕ} [NeZero N] (q : Bool) (v : States k l g r)
    (z : Axis g r → ZMod N) :
    encodeBasis N k l g r q ((family k l g r).incl (initial g r v)) z =
      (∏ i, cellAmplitude N (z i)) • v := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Digital Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual design seeds and reference systems at the precision of the physical circuit -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open scoped Classical
variable {g r κ n : ℕ}
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l : ℕ}

set_option maxHeartbeats 1200000
open HaarFinalParam
variable {K D L c h : ℕ} {a A : ℝ}

theorem physical_grid {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q q' : Bool) (hA : 0 < A) :
    let κ := clockDepth a A L c
    let b := 2*κ
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
    let ms := (univ : Finset (Axis g r)).toList
    let U := switchCircuit b (pairBits k l g r) ms q q'
    let w := fun i z => Model.run U (initialGrid b k l g r q (v i z))
    let e := fun i => ∑ z, ‖w i z - initialGrid b k l g r q' (v i z)‖^2
    let f := fun i => ∑ z, ‖reconstruct b k l g r (w i z) - basisMap k l g r q' (v i z)‖^2
    (Summable e ∧ √(∑' i, e i) ≤ Real.exp (-(A*L))) ∧
      (Summable f ∧ √(∑' i, f i) ≤ 2 * Real.exp (-(A*L))) := by sorry

theorem wordRegister_at {I : Type} [Fintype I] [Encoding I] (x : EuclideanSpace ℂ I) (i : I) :
    wordRegister I x (code i) = x i := by sorry

theorem wires_at (x : Digital (2^κ) k l g r) (z : Axis g r → ZMod (2^κ))
    (i : Word k (2*(g*r)) × Word l (2*(g*r))) :
    digitalWires κ k l g r x
        (Control.pack (Control.flat (gridBits g r κ) (pairBits k l g r)) (code i) (gridCode z)) =
      (x z).val i := by sorry

theorem padded_clock (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    bits L c D ≤ clockDepth a A L c := by sorry

theorem dense_wires (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ K) (hl : l ≤ K) :
    ((gridBits g r (2*clockDepth a A L c) + pairBits k l g r : ℕ):ℝ) ≤
      18 * K * clockFactor a A c * L := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Basis Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary input parameters for the basis program

All four sizes are binary and the orientation is one bit. In the empty
cases the machine only prints the binary width. No unary register is
expanded at the expense of an empty circuit.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot.Basis
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryBinary
open EffectiveLibraryTime A2TM
open RationalPair (library)
open TMPlaceCore (fast_unsigned)
open Polynomial (X eval_X)

abbrev Input := ℕ × ℕ × ℕ × ℕ × Bool

def toNum (x : Input) :=
  Nat.pair (Nat.pair x.1 x.2.1) (Nat.pair (Nat.pair x.2.2.1 x.2.2.2.1) x.2.2.2.2.toNat)

def ofNum (z : ℕ) : Input :=
  (z.unpair.1.unpair.1,z.unpair.1.unpair.2,z.unpair.2.unpair.1.unpair.1,
    z.unpair.2.unpair.1.unpair.2,decide (z.unpair.2.unpair.2 = 1))

theorem of_to (x : Input) : ofNum (toNum x) = x := by sorry

def parameters : Encoding Input Bool where
  encode x := encodeNat (toNum x)
  decode s := some (ofNum (decodeNat s))
  decode_encode x := by simp [of_to]

def size (x : Input) := total x.1 x.2.1 x.2.2.1 x.2.2.2.1
def program (x : Input) : Circuit (size x) := change x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def count (x : Input) := (x.1+x.2.1)*(x.2.2.2.1*(library.choices x.2.2.1*9))
def cap (r : ℕ) (x : Input) := if count x = 0 then 0 else r

theorem program_count (x : Input) : (program x).length = count x := by sorry

theorem fast_ofNum : Fast ofNum := by sorry

theorem fast_choices : Fast (fun x : Input => library.choices x.2.2.1) := by sorry

theorem fast_size : Fast size := by sorry

theorem fast_count : Fast count := by sorry

theorem fast_cap {r : Input → ℕ} (hr : Fast r) : Fast (fun x => cap (r x) x) := by sorry

theorem cap_bound (x : Input) :
    cap x.1 x ≤ count x ∧ cap x.2.1 x ≤ count x ∧ cap x.2.2.1 x ≤ count x ∧
    cap x.2.2.2.1 x ≤ count x := by sorry

abbrev Cost := charge parameters program
abbrev Query := query parameters

theorem query_eq (t : Input × ℕ) : Query t = unsigned (toNum t.1) ++ unsigned t.2 := by sorry

theorem read_input : Writes Cost Query (fun t => code t.1) := by sorry

theorem read_field {r : Input → ℕ} (hr : Fast r) (h : ∀ x, cap (r x) x ≤ count x) :
    Writes Cost Query (fun t => code (Ix.mk (cap (r t.1) t.1))) := by sorry

theorem read_p : Writes Cost Query (fun t => code (Ix.mk t.2)) := by sorry

end FourierSchur.OriginalAlphabet.Hot.Basis

end
end

-- Small Uniform Head Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Feed the tested response block into the reserved first flag, then undo the test -/
set_option autoImplicit false
set_option maxHeartbeats 160000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {H : ℕ}

def headLayout (h : n+3+(1+a) ≤ H) (N : ℕ) :=
  probeLayout (s:=N+1) (n:=n) (a:=a) (W:=N+(1+H)) le_rfl
    (show N+1+n+3+(1+a) ≤ N+(1+H) by omega)

theorem head_fresh (h : n+3+(1+a) ≤ H) (N : ℕ) (j : Fin (n+(1+a))) :
    headLayout h N (.inl j) ≠ wire N H := by sorry

def headTest (h : n+3+(1+a) ≤ H) (N : ℕ) (T : Circuit (n+(1+a))) :=
  copyBack (place (headLayout h N) T) _ (wire N H) (head_fresh h N (wire n a))

theorem head_length (h : n+3+(1+a) ≤ H) (N : ℕ) (T : Circuit (n+(1+a))) :
    (headTest h N T).length = 2*T.length+1 := by sorry

theorem head_run (h : n+3+(1+a) ≤ H) {T : Circuit (n+(1+a))} {f : Bits n → Bool}
    (hT : Sets f T) {v : Bits (N+(1+H))} {x : Bits n}
    (hv : v (wire N H) = false)
    (hx : ∀ i : Fin n, ∀ j, j.val = N+1+i.val → v j = x i)
    (hz : ∀ j, N+1+n ≤ j.val → v j = false) :
    run (headTest h N T) (ket v) = ket (Function.update v (wire N H) (f x)) := by sorry

theorem uniform_headTest {s w v u : ℕ → ℕ} {T : ∀ q, Circuit (v q+(1+u q))}
    (hs : Fast s) (hw : Fast w) (hv : Fast v)
    (h : ∀ q, v q+3+(1+u q) ≤ w q)
    (hT : Uniform parameters (fun q => v q+(1+u q)) T) :
    Uniform parameters (fun q => s q+(1+w q)) (fun q => headTest (h q) (s q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Vacuum at the actual digital grid interface and simultaneous signed preparation -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open Grid GridGaussian GridOperators GaussianDeficit GridFourier
open ExactThree (ket zeroBits)
open GaussianPreparation (realCost gaussian_signed)

def oneLine (κ : ℕ) := BinaryQFT.encode κ (cellAmplitude (2^κ))

theorem oneLine_norm (κ : ℕ) : ‖oneLine κ‖ ≤ 1 := by sorry

def bank (κ g r : ℕ) : Space (gridBits g r κ) :=
  GridTensor.tensor (fun _ : Axis g r => oneLine κ)

theorem bank_norm (κ g r : ℕ) : ‖bank κ g r‖ ≤ 1 := by sorry

theorem bank_at (z : Axis g r → ZMod (2^κ)) :
    bank κ g r (gridCode z) = ∏ i, cellAmplitude (2^κ) (z i) := by sorry

theorem vacuum (κ : ℕ) (d : Bool) (v : States k l g r) :
    initialGrid κ k l g r d ((family k l g r).incl (initial g r v)) =
      withSeed (bank κ g r) (jointData k l g r v) := by sorry

def prepPrice (p g r : ℕ) := Fintype.card (Axis g r) * (realCost p + 1)
def prepError (p g r : ℕ) : ℝ := Fintype.card (Axis g r) * (5 * spacing (2^(2*p)))

theorem prepare_bank (p g r : ℕ) (hp : 2 ≤ p) :
    ∃ c : Circuit (gridBits g r (2*p)), c.length ≤ prepPrice p g r ∧
      ‖run c (ket (zeroBits _)) - bank (2*p) g r‖ ≤ prepError p g r := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Basis Walsh
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical Walsh matrix on binary group addresses -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}

def bitProduct (x y : Bits b) (i : Fin b) : ℂ :=
  (-1:ℂ)^((x i).toNat * (y i).toNat) / Real.sqrt 2

def transformBits : List (Fin b) → Circuit b
  | [] => []
  | i :: is => transformBits is ++ [hGate i]

theorem partial_walsh (x y : Bits b) (is : List (Fin b)) (hd : is.Nodup) :
    run (transformBits is) (ket x) y =
      if ∀ i ∉ is.toFinset, y i = x i then ∏ i ∈ is.toFinset, bitProduct x y i else 0 := by sorry

def addressBits (hg : g = 2^b) : Fin g ≃ Bits b :=
  (finCongr hg).trans (MPSCoordinates.index b).symm

theorem address_number (hg : g = 2^b) (x : Fin g) :
    number (addressBits hg x) = x.val := by sorry

theorem address_digit (hg : g = 2^b) (x : Fin g) (i : Fin b) :
    addressBits hg x i = x.val.testBit i.val := by sorry

theorem sqrt_count (b : ℕ) : Real.sqrt ((2:ℝ)^b) = (Real.sqrt 2)^b := by sorry

theorem bitProduct_walsh (hg : g = 2^b) (x y : Fin g) :
    (∏ i : Fin b, bitProduct (addressBits hg x) (addressBits hg y) i) =
      FockCoupling.walsh y x := by sorry

theorem walsh_entry (hg : g = 2^b) (x y : Fin g) :
    run (transformBits (List.finRange b)) (ket (addressBits hg x)) (addressBits hg y) =
      FockCoupling.walsh y x := by sorry

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Basis TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 for the full coherent word-pair basis circuit and its adjoint -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot.Basis
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open TMPlaceCore (fast_unsigned)
open EffectiveLibraryInteger (tuple)

abbrev Arg := Ix × Ix × Ix × Ix × Bool × Ix

def arg (t : Input × ℕ) : Arg :=
  (⟨cap t.1.1 t.1⟩,⟨cap t.1.2.1 t.1⟩,⟨cap t.1.2.2.1 t.1⟩,⟨cap t.1.2.2.2.1 t.1⟩,
    t.1.2.2.2.2,⟨t.2⟩)

theorem parse_arg : Writes Cost Query (fun t => code (arg t)) := by sorry

def emit (F : Writer) (a : Arg) : Tape :=
  basisTape F a.1.val a.2.1.val a.2.2.1.val a.2.2.2.1.val a.2.2.2.2.1 a.2.2.2.2.2.val

theorem emit_fast {F : Writer} (hf : Sound F) : Fast (emit F) := by sorry

theorem emit_correct {F : Writer} (hf : Sound F) (t : Input × ℕ) :
    SmallEraseTM.Stream t.2 (program t.1) (emit F (arg t)) := by sorry

theorem uniform : Generation.Uniform parameters size program := by sorry

theorem inverse_uniform : Generation.Uniform parameters size (fun x => dagger (program x)) := by sorry

end FourierSchur.OriginalAlphabet.Hot.Basis

end
end

-- Small Uniform Outer Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sequential clean probes on a common input with a reusable row workspace -/
set_option autoImplicit false
set_option maxHeartbeats 190000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {H d r : ℕ}

def checkAddr (n : ℕ) (j : Fin (d+1)) := n+1+j.val

theorem check_input (n : ℕ) (j : Fin (d+1)) : 0+n ≤ checkAddr n j := by sorry

theorem check_work (h : d+4+a ≤ H) (n : ℕ) (j : Fin (d+1)) :
    checkAddr n j+3+(1+a) ≤ n+(1+H) := by sorry

def checkBit (h : d+4+a ≤ H) (n : ℕ) (j : Fin (d+1)) : Fin (n+(1+H)) :=
  ⟨checkAddr n j,by have := check_work h n j;omega⟩

theorem check_zone (h : d+4+a ≤ H) (n : ℕ) (j : Fin (d+1)) :
    checkAddr n j ≤ (checkBit h n j).val ∧ (checkBit h n j).val < checkAddr n j+3 := by sorry

def outerStep (h : d+4+a ≤ H) (T : ℕ → Circuit (n+(1+a))) (j : ℕ) :=
  probe (check_input n (item d j)) (check_work h n (item d j))
    (checkBit h n (item d j)) (check_zone h n (item d j)) (T j)

def outerRows (h : d+4+a ≤ H) (T : ℕ → Circuit (n+(1+a))) (r : ℕ) :=
  (List.range r).flatMap (outerStep h T)

def Seen (h : d+4+a ≤ H) (f : ℕ → Bits n → Bool) (x : Bits n) (r : ℕ) (v : Bits (n+(1+H))) :=
  (∀ i : Fin n, v (left _ _ i) = x i) ∧
  v (wire n H) = false ∧
  (∀ i : Fin (d+1), i.val < r → v (checkBit h n i) = f i.val x) ∧
  ∀ i, n+1+r ≤ i.val → v i = false

theorem seen_base (h : d+4+a ≤ H) (f : ℕ → Bits n → Bool) (x : Bits n) :
    Seen h f x 0 (join x (zeros (1+H))) := by sorry

variable {T : ℕ → Circuit (n+(1+a))} {f : ℕ → Bits n → Bool}
theorem seen_step {h : d+4+a ≤ H} (hr : r < d+1) (hT : Sets (f r) (T r))
    {x : Bits n} {v : Bits (n+(1+H))} (hs : Seen h f x r v) :
    ∃ y, run (outerStep h T r) (ket v) = ket y ∧ Seen h f x (r+1) y := by sorry

theorem outerRows_run (h : d+4+a ≤ H) (hT : ∀ j, Sets (f j) (T j))
    (x : Bits n) (hr : r ≤ d+1) :
    ∃ y, run (outerRows h T r) (ket (join x (zeros (1+H)))) = ket y ∧ Seen h f x r y := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Response Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Width and cost of a reversible response-table query with one row per tested cell -/
set_option autoImplicit false
set_option maxHeartbeats 225000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallValid (flagPrice Raw Chunks)
open BitCircuit (width)
def replyScratch (k m n : ℕ) :=
  area m n+3+(1+foldRoom m n)+16*flagPrice k (m+1)
def replyFee (k m n : ℕ) := (n+1)*(192*flagPrice k (m+1)+(m+1))
def replyLimit (k m n : ℕ) := replyFee k m n+2*(38*area m n)+1

theorem flag_fast {s r : ℕ → ℕ} (hs : Fast s) (hr : Fast r) :
    Fast (fun q => flagPrice (s q) (r q)) := by sorry

theorem replyScratch_fast {s r v : ℕ → ℕ} (hs : Fast s) (hr : Fast r) (hv : Fast v) :
    Fast (fun q => replyScratch (s q) (r q) (v q)) := by sorry

theorem responses_realize (c : Chunks k (n+1) (m+1)) (hm : m+1 ≤ k) (i : ℕ) :
    SmallBatch.Realizes (responsesAt c i) (16*flagPrice k (m+1)) (replyFee k m n) := by sorry

abbrev ReplyGate (k m n : ℕ) := Circuit (labelBits k+(1+replyScratch k m n))
def ReplyCorrect (c : Chunks k (n+1) (m+1)) (i : ℕ) (U : ReplyGate k m n) :=
  U.length ≤ replyFee k m n ∧ Records (responsesAt c i) U

theorem reply_exists (c : Chunks k (n+1) (m+1)) (hm : m+1 ≤ k) (i : ℕ) :
    ∃ U, ReplyCorrect c i U := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The set bit controls a single two-wire Hadamard on each group bit -/
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}

open Control (nest last promote)

def markedH : Circuit 2 :=
  Control.pairGate (Equiv.sumEmpty _ (Fin 0))
    (multiplex (flat 1 1) (fun s => if s 0 then hadamard else LinearIsometryEquiv.refl _ _))

theorem markedH_run (ψ : Space 2) (v : Bits 1) :
    split (flat 1 1) (run markedH ψ) v =
      if v 0 then hadamard (split (flat 1 1) ψ v) else split (flat 1 1) ψ v := by sorry

def conditionBit (i : Fin b) : Circuit (b+1) :=
  place (promote (nest (flat b 1) (localLayout (oneWire i))) (last _)) markedH

theorem conditionBit_run (i : Fin b) (ψ : Space (b+1)) (v : Bits 1) :
    split (flat b 1) (run (conditionBit i) ψ) v =
      if v 0 then (hGate i).act (split (flat b 1) ψ v) else split (flat b 1) ψ v := by sorry

def conditionList : List (Fin b) → Circuit (b+1)
  | [] => []
  | i :: is => conditionList is ++ conditionBit i

theorem conditionList_length (is : List (Fin b)) : (conditionList is).length = is.length := by sorry

theorem conditionList_run (is : List (Fin b)) (ψ : Space (b+1)) (v : Bits 1) :
    split (flat b 1) (run (conditionList is) ψ) v =
      if v 0 then run (transformBits is) (split (flat b 1) ψ v) else split (flat b 1) ψ v := by sorry

def setChange (b : ℕ) (array : Bool) : Circuit (b+1) :=
  if array then conditionList (List.finRange b) else place (last b) Flip.circuit

theorem set_length (b : ℕ) (array : Bool) : (setChange b array).length =
    if array then b else 1 := by sorry

def setAddress (hg : g = 2^b) (s : Fin 2) (x : Fin g) :=
  Control.pack (flat b 1) (addressBits (g:=2) (b:=1) rfl s) (addressBits hg x)

theorem set₁_entry (hg : g = 2^b) (u v : Fin 2) (x y : Fin g) :
    run (setChange b false) (ket (setAddress hg u x)) (setAddress hg v y) =
      if y = x then if v = u then 0 else 1 else 0 := by sorry

theorem set₂_entry (hg : g = 2^b) (u v : Fin 2) (x y : Fin g) :
    run (setChange b true) (ket (setAddress hg u x)) (setAddress hg v y) =
      if v = u then if v = 0 then if y = x then 1 else 0 else FockCoupling.walsh y x
      else 0 := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Outer Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One final all-success test, its physical gate count and its uniform printer -/
set_option autoImplicit false
set_option maxHeartbeats 190000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {H d G : ℕ} {T : ℕ → Circuit (n+(1+a))} {f : ℕ → Bits n → Bool}

def outerTest (h : d+4+a ≤ H) (h' : d+1+3+(1+(d+1)) ≤ H)
    (T : ℕ → Circuit (n+(1+a))) :=
  outerRows h T (d+1) ++ headTest h' n (foldGate true d)

theorem outerTest_sets (h : d+4+a ≤ H) (h' : d+1+3+(1+(d+1)) ≤ H)
    (hT : ∀ j, Sets (f j) (T j)) {g : Bits n → Bool}
    (hg : ∀ x, (∀ i : Fin (d+1), f i.val x = true) ↔ g x = true) :
    Sets g (outerTest h h' T) := by sorry

def outerLimit (d G : ℕ) := (d+1)*(2*G+1)+2*(1+(d+1)*7)+1

theorem outerTest_cost (h : d+4+a ≤ H) (h' : d+1+3+(1+(d+1)) ≤ H)
    (hT : ∀ j, (T j).length ≤ G) :
    (outerTest h h' T).length ≤ outerLimit d G := by sorry

theorem uniform_outerTest {s w r v : ℕ → ℕ} (hs : Fast s) (hw : Fast w) (hr : Fast r)
    (h : ∀ q, r q+4+v q ≤ w q) (h' : ∀ q, r q+1+3+(1+(r q+1)) ≤ w q)
    {A : ∀ q, ℕ → Circuit (s q+(1+v q))}
    (ha : Uniform parameters (fun z => s z.unpair.1+(1+v z.unpair.1)) (indexed A)) :
    Uniform parameters (fun q => s q+(1+w q)) (fun q => outerTest (h q) (h' q) (A q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Response Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A physical lookup, fold and copy for each chunk of the two input paths -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallValid (flagPrice Raw Chunks raw_surjective)
open BitCircuit (width)

theorem reply_room (k m n : ℕ) : area m n+3+(1+foldRoom m n) ≤ replyScratch k m n := by sorry

def responseRow (k m n i : ℕ) (U : ReplyGate k m n) : ReplyGate k m n :=
  U ++ headTest (reply_room k m n) (labelBits k) (foldCheck (ruleBit i) m n)

def responseRead (c : Chunks k (n+1) (m+1)) (i : ℕ) (x : Bits (labelBits k)) :=
  responseFlag c i (raw_surjective k x).choose

theorem responseRow_cost {c : Chunks k (n+1) (m+1)} {i : ℕ} {U : ReplyGate k m n}
    (h : ReplyCorrect c i U) : (responseRow k m n i U).length ≤ replyLimit k m n := by sorry

theorem responseRow_sets {c : Chunks k (n+1) (m+1)} {i : ℕ} {U : ReplyGate k m n}
    (h : ReplyCorrect c i U) : Sets (responseRead c i) (responseRow k m n i U) := by sorry

theorem responses_all (c : Chunks k (n+1) (m+1)) (hc : SmallValid.Covers c)
    (x : Bits (labelBits k)) :
    (∀ i : Fin (7*(n+1)), responseRead c i.val x = true) ↔
      SmallLayer.isWord (BitCircuit.code ∘ (SmallValid.label (k:=k))) x = true := by sorry

theorem uniform_responseRow {s r v i : ℕ → ℕ} {U : ∀ q, ReplyGate (s q) (r q) (v q)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v) (hi : Fast i)
    (hU : Uniform parameters (fun q => labelBits (s q)+(1+replyScratch (s q) (r q) (v q))) U) :
    Uniform parameters (fun q => labelBits (s q)+(1+replyScratch (s q) (r q) (v q)))
      (fun q => responseRow (s q) (r q) (v q) (i q) (U q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Letter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Letter registers in the order offset, group, set, from low to high -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}

open HaarPulse

def highLayout (h : n = t+(b+1)) : Layout n (b+1) t :=
  (GridFlagAux.turn (flat t (b+1))).trans (finCongr h.symm)

theorem high_number (h : n = t+(b+1)) (u : Bits t) (x : Bits (b+1)) :
    number (Control.pack (highLayout h) u x) = number u + 2^t * number x := by sorry

theorem letter_width (hg : g = 2^b) (hr : r = 2^t) :
    width (Letter g r) = t+(b+1) := by sorry

theorem number_fin {d : ℕ} (x : Fin d) : number (code x) = x.val := by sorry

theorem letter_code (hg : g = 2^b) (hr : r = 2^t) (s : Fin 2) (i : Fin g) (j : Fin r) :
    code (letterIndex (s,i,j)) = Control.pack (highLayout (letter_width hg hr))
      (addressBits hr j) (setAddress hg s i) := by sorry

def letterCircuit (hg : g = 2^b) (hr : r = 2^t) (a : Bool) :
    Circuit (width (Letter g r)) :=
  place (highLayout (letter_width hg hr)) (setChange b a)

theorem letter_length (hg : g = 2^b) (hr : r = 2^t) (a : Bool) :
    (letterCircuit hg hr a).length = if a then b else 1 := by sorry

theorem letter_at (hg : g = 2^b) (hr : r = 2^t) (a : Bool)
    (u v : Fin 2) (x y : Fin g) (j k : Fin r) :
    run (letterCircuit hg hr a) (ket (code (letterIndex (u,x,j)))) (code (letterIndex (v,y,k))) =
      if k = j then run (setChange b a) (ket (setAddress hg u x)) (setAddress hg v y)
      else 0 := by sorry

theorem letter_block (hg : g = 2^b) (hr : r = 2^t) (a : Bool)
    (x y : FockBasis.Alphabet g r) :
    run (letterCircuit hg hr a) (ket (code (PaddedPhysical.full g r x)))
      (code (PaddedPhysical.full g r y)) =
        (if a then FockBasis.M₂ ℂ g r else FockBasis.M₁ ℂ g r) y x := by sorry

theorem letter_chosen (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (x y : Letter g r) :
    run (letterCircuit hg hr q.2.1) (ket (code x)) (code y) =
      (chosen r ⟨b,hg⟩ dual q).change.val y x := by sorry

theorem chosen_real (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (q : PulseChoice) (x y : Letter g r) :
    star ((chosen r hg dual q).change.val y x) = (chosen r hg dual q).change.val y x := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Path Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Charging the clean path checker to the original width and gate budgets -/
set_option autoImplicit false
set_option maxHeartbeats 240000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallValid (scratch gates flagPrice spanSize blocks)
open SmallLayer (pathRoom pathCost)

def lastRule (n : ℕ) := 7*n+6

theorem lastRule_succ (n : ℕ) : lastRule n + 1 = 7*(n+1) := by sorry

theorem lastRule_fast {r : ℕ → ℕ} (hr : Fast r) : Fast (fun q => lastRule (r q)) := by sorry

theorem replyFits (k m n : ℕ) :
    lastRule n+4+replyScratch k m n ≤ scratch k (n+1) (m+1) := by sorry

theorem lastFits (k m n : ℕ) :
    lastRule n+1+3+(1+(lastRule n+1)) ≤ scratch k (n+1) (m+1) := by sorry

theorem checkerFits (k m n : ℕ) :
    outerLimit (lastRule n) (replyLimit k m n) ≤ gates k (n+1) (m+1) := by sorry

def lastStep (k : ℕ) := lastRule (subCols k)
def checkScratch (k : ℕ) := replyScratch k (subRows k) (subCols k)

theorem lastStep_fast : Fast lastStep := by sorry

theorem checkScratch_fast : Fast checkScratch := by sorry

theorem checkerSpace (k : ℕ) : lastStep k + 4 + checkScratch k ≤ pathRoom k := by sorry

theorem lastSpace (k : ℕ) : lastStep k+1+3+(1+(lastStep k+1)) ≤ pathRoom k := by sorry

theorem checkerBudget (k : ℕ) :
    outerLimit (lastStep k) (replyLimit k (subRows k) (subCols k)) ≤ pathCost k := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Tensor powers in the actual word layout used by the paired data register -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}

open Tableaux GridTensorCore HighestWeight
variable {d : ℕ}

def letterWires (k d : ℕ) :
    GridTensorCore.Wires (fun _ : Fin k => width (Fin d)) (width (Word k d)) :=
  (Equiv.sigmaEquivProd _ _).trans (loc (Fin k) (width (Fin d)))

theorem read_word (x : Word k d) (i : Fin k) :
    read (letterWires k d) (code x) i = code (x i) := by sorry

def siteWires (d : ℕ) (i : Fin k) : Fin (width (Fin d)) ↪ Fin (width (Word k d)) :=
  ⟨fun j => loc (Fin k) _ (i,j),fun _ _ h => congrArg Prod.snd ((loc (Fin k) _).injective h)⟩

def siteList (d : ℕ) (C : Circuit (width (Fin d))) :
    List (Fin k) → Circuit (width (Word k d))
  | [] => []
  | i :: is => siteList d C is ++ place (localLayout (siteWires d i)) C

theorem siteList_length (d : ℕ) (C : Circuit (width (Fin d))) (is : List (Fin k)) :
    (siteList d C is).length = is.length * C.length := by sorry

theorem site_action (d : ℕ) (C : Circuit (width (Fin d))) (is : List (Fin k)) (hd : is.Nodup)
    (u : Fin k → Space (width (Fin d))) :
    run (siteList d C is) (state (letterWires k d) u) =
      state (letterWires k d) (fun i => if i ∈ is then run C (u i) else u i) := by sorry

def tensorSites (k d : ℕ) (C : Circuit (width (Fin d))) : Circuit (width (Word k d)) :=
  siteList d C (List.finRange k)

theorem tensor_length (k d : ℕ) (C : Circuit (width (Fin d))) :
    (tensorSites k d C).length = k * C.length := by sorry

theorem tensor_at (U : Haar.Mat d) (C : Circuit (width (Fin d)))
    (h : ∀ x y : Fin d, run C (ket (code x)) (code y) = U y x)
    (x y : Word k d) :
    run (tensorSites k d C) (ket (code x)) (code y) = powerMatrix k U y x := by sorry

def pairedCircuit (k l d : ℕ) (C D : Circuit (width (Fin d))) :
    Circuit (width (Word k d × Word l d)) :=
  let e := flat (width (Word k d)) (width (Word l d))
  place e (tensorSites k d C) ++ place (GridFlagAux.turn e) (tensorSites l d D)

theorem pair_length (k l d : ℕ) (C D : Circuit (width (Fin d))) :
    (pairedCircuit k l d C D).length = k * C.length + l * D.length := by sorry

theorem pair_coeff {m : ℕ} (C : Circuit n) (D : Circuit m) (x y : Bits n) (u v : Bits m) :
    let e := flat n m
    run (place e C ++ place (GridFlagAux.turn e) D) (ket (Control.pack e u x))
      (Control.pack e v y) = run C (ket x) y * run D (ket u) v := by sorry

theorem pair_at (U T : Haar.Mat d) (C D : Circuit (width (Fin d)))
    (hC : ∀ x y : Fin d, run C (ket (code x)) (code y) = U y x)
    (hD : ∀ x y : Fin d, run D (ket (code x)) (code y) = T y x)
    (x y : Word k d × Word l d) :
    run (pairedCircuit k l d C D) (ket (code x)) (code y) =
      powerMatrix k U y.1 x.1 * powerMatrix l T y.2 x.2 := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Path From
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complete two-path circuit, using the same local table query for both stage sizes -/
set_option autoImplicit false
set_option maxHeartbeats 255000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallValid (flagPrice Raw Chunks raw_surjective)
open SmallLayer (pathRoom)
open BitCircuit (width)

abbrev QueryList (k : ℕ) := ℕ → ReplyGate k (subRows k) (subCols k)
abbrev QueryLists := ∀ k, QueryList k

def QueryValid (U : QueryLists) : Prop :=
  ∀ k, ∀ hk : 0 < k, ∀ i, ReplyCorrect (blocksOf hk) i (U k i)

def QueryGenerated (U : QueryLists) : Prop :=
  Uniform parameters (fun z => labelBits z.unpair.1+(1+checkScratch z.unpair.1)) (indexed U)

theorem queries_exist : ∃ U, QueryValid U := by sorry

def pathRows (U : QueryLists) (k i : ℕ) :=
  responseRow k (subRows k) (subCols k) i (U k i)

def pathFrom (U : QueryLists) (k : ℕ) : PathTest k :=
  outerTest (checkerSpace k) (lastSpace k) (pathRows U k)

theorem pathFrom_valid {U : QueryLists} (h : QueryValid U) (hk : 0 < k) :
    PathValid k (pathFrom U k) := by sorry

theorem uniform_pathFrom {U : QueryLists} (hu : QueryGenerated U) :
    PathMachine (fun k => k) (pathFrom U) := by sorry

theorem pathFrom_reindex {U : QueryLists} (hu : QueryGenerated U) {s : ℕ → ℕ} (hs : Fast s) :
    PathMachine s (fun q => pathFrom U (s q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Route either original word, including the conjugate representation -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}
open HaarPulse HaarTail Tableaux HighestWeight
attribute [local instance 9000] space_complete
set_option maxRecDepth 4500

theorem pair_surj (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) :
    Function.Surjective (code (A:=PairWords k l g r)) := by sorry

theorem paired_amplitude {d : ℕ} (U T : Haar.Mat d) (v : HaarPair.Joint k l d)
    (y : Word k d × Word l d) :
    HaarPair.changeLeft U (HaarPair.changeRight T v) y =
      ∑ x : Word k d × Word l d, (powerMatrix k U y.1 x.1 * powerMatrix l T y.2 x.2) * v x := by sorry

theorem paired_qubits (hg : g = 2^b) (hr : r = 2^t)
    (U T : Haar.Mat (2*(g*r))) (C D : Circuit (width (Letter g r)))
    (hC : ∀ x y : Letter g r, run C (ket (code x)) (code y) = U y x)
    (hD : ∀ x y : Letter g r, run D (ket (code x)) (code y) = T y x)
    (v : States k l g r) :
    run (pairedCircuit k l (2*(g*r)) C D) (jointData k l g r v) =
      jointData k l g r (HaarPair.paired U T v) := by sorry

def routeCircuit (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) :
    Circuit (pairBits k l g r) :=
  let C := letterCircuit hg hr q.2.1
  pairedCircuit k l (2*(g*r)) (if q.1 then [] else C) (if q.1 then C else [])

theorem idle_entry {d : ℕ} (x y : Fin d) :
    run ([] : Circuit (width (Fin d))) (ket (code x)) (code y) =
      (1 : Haar.Mat d) y x := by sorry

theorem route_physical (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (v : States k l g r) :
    run (routeCircuit k l hg hr q) (jointData k l g r v) =
      jointData k l g r (routeBasis k l (chosen r ⟨b,hg⟩ dual q) v) := by sorry

theorem undo_physical (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (v : States k l g r) :
    run (dagger (routeCircuit k l hg hr q))
      (jointData k l g r (routeBasis k l (chosen r ⟨b,hg⟩ dual q) v)) =
      jointData k l g r v := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Query Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Wiring a shared lookup program through both path checks in each direction of the transform -/
set_option autoImplicit false
set_option maxHeartbeats 205000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

abbrev LocalLists := ∀ q j,
  GrowthParts (level q j) (timeBits q) (stageBank q j) × Circuit (cellBank (level q j) (timeBits q))

def LocalValid (R : LocalLists) : Prop :=
  ∀ q j, GrowthValid (level_pos q j) (growth_fits (level q j) (timeBits q) (timeBits q))
    (R q j).1 ∧ CellReady (level q j) (timeBits q) (R q j).2

def LocalPrinted (R : LocalLists) : Prop :=
  PrintGrowth (fun z => level z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => stageBank z.unpair.1 z.unpair.2) (fun z => (R z.unpair.1 z.unpair.2).1) ∧
  Uniform parameters (fun z => cellBank (level z.unpair.1 z.unpair.2) (timeBits z.unpair.1))
    (fun z => (R z.unpair.1 z.unpair.2).2)

theorem local_lists_exist : ∃ R, LocalValid R := by sorry

def withChecks (R : LocalLists) (U : QueryLists) : DataLists :=
  fun q j => ⟨(R q j).1,(R q j).2,pathFrom U (level q j),pathFrom U (level q j+1)⟩

theorem withChecks_valid {R : LocalLists} {U : QueryLists} (h : LocalValid R) (hu : QueryValid U) :
    DataValid (withChecks R U) := by sorry

theorem withChecks_generated {R : LocalLists} {U : QueryLists} (h : LocalPrinted R)
    (hu : QueryGenerated U) : DataGenerated (withChecks R U) := by sorry

def withQueries (R : LocalLists) (U : QueryLists) := machineLists (withChecks R U)

theorem physical_queries : ∃ R U, LocalValid R ∧ QueryValid U ∧
    Correct (withQueries R U) ∧ Bounds (withQueries R U) := by sorry

theorem printed_queries {R : LocalLists} {U : QueryLists} (h : LocalValid R) (hu : QueryValid U)
    (hp : LocalPrinted R) (hq : QueryGenerated U) :
    Uniform parameters work (assemble (withQueries R U)) ∧
    Uniform parameters work (fun q => dagger (assemble (withQueries R U) q)) ∧
    Bounds (withQueries R U) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Inverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact inverse on arbitrary data, and the forward and reverse gate counts -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}
open HaarPulse HaarTail Tableaux HighestWeight
attribute [local instance 9000] space_complete
set_option maxRecDepth 4500

open scoped InnerProductSpace
open HaarFinalParam
variable {K p c D L : ℕ} {a A : ℝ}

theorem adjoint_right {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (U : E →L[ℂ] E)
    (hU : ∀ v w : E, ⟪U v,U w⟫_ℂ = ⟪v,w⟫_ℂ) (x : E) :
    U (ContinuousLinearMap.adjoint U x) = x := by sorry

def backBasis (k l : ℕ) (p : Pulse g r) :=
  ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=States k l g r) (F:=States k l g r) (routeBasis k l p)

theorem route_back (p : Pulse g r) (v : States k l g r) :
    routeBasis k l p (backBasis k l p v) = v := by sorry

theorem unroute_physical (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (v : States k l g r) :
    run (dagger (routeCircuit k l hg hr q)) (jointData k l g r v) =
      jointData k l g r (backBasis k l (chosen r ⟨b,hg⟩ dual q) v) := by sorry

def wordChange (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) (undo : Bool) :=
  if undo then dagger (routeCircuit k l hg hr q) else routeCircuit k l hg hr q

def wordAction (k l : ℕ) (p : Pulse g r) (undo : Bool) :=
  if undo then backBasis k l p else routeBasis k l p

theorem change_physical (hg : g = 2^b) (hr : r = 2^t) (dual : Bool) (q : PulseChoice)
    (undo : Bool) (v : States k l g r) :
    run (wordChange k l hg hr q undo) (jointData k l g r v) =
      jointData k l g r (wordAction k l (chosen r ⟨b,hg⟩ dual q) undo v) := by sorry

theorem route_length (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) :
    (routeCircuit k l hg hr q).length =
      (if q.1 then l else k) * (if q.2.1 then b else 1) := by sorry

theorem word_length (k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) (undo : Bool) :
    (wordChange k l hg hr q undo).length =
      (if q.1 then l else k) * (if q.2.1 then b else 1) := by sorry

theorem pulse_word_price (hg : g = Moments.groupCount K p) (hr : r = Moments.groupSize K p)
    (hk : k ≤ K) (hl : l ≤ K) (q : PulseChoice) (undo : Bool) :
    (wordChange k l (b:=p - Moments.groupBits K p) (t:=Moments.groupBits K p)
      hg hr q undo).length ≤ K * (p+1) := by sorry

theorem physical_price (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ K) (hl : l ≤ K) (q : PulseChoice) :
    let C := routeCircuit k l (b:=bits L c D - Moments.groupBits K (bits L c D))
      (t:=Moments.groupBits K (bits L c D)) hg hr q
    ((C.length + (dagger C).length : ℕ):ℝ) ≤ 2 * K * clockFactor a A c * L := by sorry

end FourierSchur.PulseGrid

end
end
