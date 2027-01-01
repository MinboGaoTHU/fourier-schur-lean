import Reference.SchurTransform.MultisetShuffles
import Reference.Arithmetic.ConditionalProbabilities
import Reference.SchurTransform.TrimmingCircuit
import Reference.ExteriorPowers.MomentEstimates
import Reference.Interactions.PhaseLogCalls
import Reference.Uniformity.LetterEncoding
import Reference.Fourier.BinaryTransform
import Reference.QueryCircuits.QueryScanSort
import Reference.Interactions.ApproximateDesigns
import Reference.Hecke.InitialState
import Reference.Hecke.SuccessiveMeasurements
import Reference.QueryCircuits.QueryKeyCost
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.CircuitPrimitives.SmallAmplify
import Reference.RowOperations.LastRow

-- Original Alphabet Dense Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fixed inverse-closed family in SU(4)

Each ordinary ray gate has determinant exp(4 i t). Multiplication by
exp(-i t) normalizes its determinant, with no root extraction. Any
special unitary is a commutator. The factors can be approximated by
ordinary ray words and both correcting phases then cancel.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open DenseLibrary Matrix Model SpecialLibrary
open scoped Matrix.Norms.L2Operator

abbrev Label := Tag (Bits 2) × Bool

def signed (b : Bool) := if b then -angle else angle

theorem signed_flip (b : Bool) : signed (!b) = -signed b := by sorry

def plain (u : Label) : UnitaryOn 2 :=
  gateEquiv 2 (rotate (axis u.1) (4 * signed u.2))

theorem plain_closed : DesignSK.closed plain := by sorry

theorem plain_dense (U : UnitaryOn 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : List Label, Near (DesignSK.value plain w) U δ := by sorry

def corrected (u : Label) : DesignSK.Four :=
  let U := rotate (axis u.1) (4 * signed u.2)
  let a := signed u.2
  ⟨phase (-a) • U.val,by
    have h : star (phase (-a)) = phase a := by rw [← phase_neg,neg_neg]
    constructor
    · rw [star_smul,h,smul_mul_assoc,mul_smul_comm,smul_smul,← phase_add,add_neg_cancel,
        phase_0,one_smul,U.property.1]
    · rw [star_smul,h,smul_mul_assoc,mul_smul_comm,smul_smul,← phase_add,neg_add_cancel,
        phase_0,one_smul,U.property.2]⟩

theorem corrected_det (u : Label) : (corrected u).val.det = 1 := by sorry

def gate (u : Label) : UnitaryOn 2 := gateEquiv 2 (corrected u)

theorem gate_special (u : Label) : DesignSK.special (gate u) := by sorry

theorem corrected_flip (u : Label) : corrected (u.1,!u.2) = (corrected u)⁻¹ := by sorry

theorem gate_closed : DesignSK.closed gate := by sorry

theorem gate_action (u : Label) (x : Space 2) : gate u x = phase (-signed u.2) • plain u x := by sorry

theorem word_phase (w : List Label) : ∃ z : ℂ, ‖z‖ = 1 ∧
    ∀ x, DesignSK.value gate w x = z • DesignSK.value plain w x := by sorry

theorem gate_dense : DesignSK.dense gate := by sorry

def code : Label ≃ Fin (63+1) := Fintype.equivFinOfCardEq (by simp [Label,Tag,Bits])

def library : PairLibrary where
  count := 63
  gate := gate ∘ code.symm
  special i := gate_special (code.symm i)
  closed := by
    intro i
    obtain ⟨j,hj⟩ := gate_closed (code.symm i)
    exact ⟨code j,by simp [hj]⟩
  dense := by
    intro V hV δ hδ
    obtain ⟨w,hw⟩ := gate_dense V hV δ hδ
    refine ⟨w.map code,?_⟩
    simpa [DesignSK.value,List.map_map,Function.comp_def] using hw

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- SK Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Applying the integer-only selection procedure to generated target records -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKComplete
open Model Generation Library SpecialLibrary SKCompiler EffectiveLibrary EffectiveLibraryTime
open SKInput Computability LibrarySynthesis Control
variable {G : Alphabet} {n : ℕ} {Y : Access}

def item (B : Data G) (Y : Access) (N : ℕ) (s : Slot n) : Circuit (n+1) :=
  place (withFlag s.g.wires) (localWord B Y s.g.active s.g.arity s.read N)

theorem replace (hc : Closed G) (B : Data G) (hy : Reliable G Y)
    (N : ℕ) (s : Slot n) :
    Allowed G (item B Y N s) ∧ (item B Y N s).length ≤ bound B N ∧
    Implements (item B Y N s) (clean n 1) ((clean n 1).comp s.g.act.toLinearIsometry)
      (1 / (N+1:ℝ)) := by sorry

def render (B : Data G) (Y : Access) (L : List (Slot n)) (r : ℕ) : Circuit (n+1) :=
  let w := SKAlgorithm.extra B n L.length
  (L.flatMap (item B Y (L.length*(r+3))) ++ w) ++ dagger w

theorem sequence (hc : Closed G) (B : Data G) (hy : Reliable G Y) (N : ℕ) (L : List (Slot n)) :
    let D := L.flatMap (item B Y N)
    Allowed G D ∧ D.length ≤ L.length * bound B N ∧
    Implements D (clean n 1) ((clean n 1).comp (run (L.map Slot.g)).toLinearIsometry)
      (L.length * (1 / (N+1:ℝ))) := by sorry

theorem correct (hc : Closed G) (B : Data G) (hy : Reliable G Y)
    (L : List (Slot n)) (r : ℕ) :
    Witness G (B.b+2) 26 r (L.map Slot.g) (render B Y L r) := by sorry

/-- The generated records on both sides of the input interface determine
one word per request, with no choice of a new net for any request. -/
theorem all_requests (hG : Good G) :
    ∃ (B : Data G) (Y : Access), Reliable G Y ∧ Supplied G Y ∧
    ∀ (ι : Type) (params : Encoding ι Bool) (width : ι → ℕ)
      (C : ∀ i, Circuit (width i)), Generation.Uniform params width C →
    ∃ L : ∀ i, List (Slot (width i)), (∀ i, (L i).map Slot.g = C i) ∧
      Writes (charge params C) (query params) (fun t => description (L t.1) t.2) ∧
      ∀ i r, Witness G (B.b+2) 26 r (C i) (render B Y (L i) r) ∧
        EffectiveLibraryOutput.Fixed (render B Y (L i) r) := by sorry

end FourierSchur.SKComplete

end
end

-- TM Eval Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Right-to-left evaluation by a decreasing unary index

After k steps the accumulator is the exact raw product for the final k
gates. The same precision and original list are kept throughout.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMEval
open Model Model.Generation Library SKCompiler TMLetter TMList SKEvaluateCore

variable {G : Alphabet} {n : ℕ}

abbrev Input (G : Alphabet) (n : ℕ) := List Bool × Rows (Letter G n)
abbrev State (G : Alphabet) (n : ℕ) := Input G n × List Bool × Numerators n

def feed (Y : Access) (n : ℕ) : Source n := fun g => Y g.active g.U

def initial (n : ℕ) (q : ℕ) : Numerators n :=
  fun i j => if i = j then (2^q,0) else 0

def beginState (t : Input G n) : State G n :=
  (t, List.replicate t.2.vals.length false, initial n t.1.length)

def advance (Y : Access) (d : Letter G n) (s : State G n) : State G n :=
  let k := s.2.1.tail
  let g := (s.1.2.vals[k.length]?.getD d).g
  (s.1, k, multiply s.2.2 (place g.wires (Y g.active g.U s.1.1.length)))

def snapshot (Y : Access) (t : Input G n) (j : ℕ) : State G n :=
  (t, List.replicate j false,
    raw (feed Y n) t.1.length ((t.2.vals.drop j).map Letter.g))

theorem advance_snapshot (Y : Access) (d : Letter G n) (t : Input G n)
    (j : ℕ) (hj : j < t.2.vals.length) :
    advance Y d (snapshot Y t (j+1)) = snapshot Y t j := by sorry

theorem run_snapshot (Y : Access) (d : Letter G n) (t : Input G n)
    (k : ℕ) (hk : k ≤ t.2.vals.length) :
    (advance Y d)^[k] (beginState t) = snapshot Y t (t.2.vals.length-k) := by sorry

theorem run_raw (Y : Access) (d : Letter G n) (t : Input G n) :
    ((advance Y d)^[t.2.vals.length] (beginState t)).2.2 =
      raw (feed Y n) t.1.length (t.2.vals.map Letter.g) := by sorry

theorem snapshot_size (hn : n ≤ 3) (Y : Access) (hy : Reliable G Y)
    (t : Input G n) (j : ℕ) (i k : Bits n) :
    ((snapshot Y t j).2.2 i k).1.natAbs < 2^width t.1.length t.2.vals.length ∧
    ((snapshot Y t j).2.2 i k).2.natAbs < 2^width t.1.length t.2.vals.length := by sorry

end FourierSchur.TMEval

end
end

-- TM Parse Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Polynomial-time parsing of the target circuit stream

The escaped row format preserves both brackets of every target record.
Commas inside a row survive the conversion. The readers are total on
arbitrary alphabet strings. Correctness is proved on the canonical
descriptions of Definition 2.1. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMParse
open Computability Model Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryBits TMList SKInput

variable {n : ℕ}

/-- Select the part before or after the first occurrence of a fixed delimiter. -/
def cut (d : Γ') (after : Bool) : Reader Bool where
  initial := false
  next b a := b || decide (a = d)
  emit b a := if after then (if b then [a] else [])
    else (if b || decide (a = d) then [] else [a])
  finish _ := []

theorem cut_rest (d : Γ') (b : Bool) (y : Tape) :
    scan (cut d b) true y = if b then y else [] := by sorry

theorem cut_at (d : Γ') (b : Bool) (x y : Tape) (hd : d ∉ x) :
    read (cut d b) (x ++ d :: y) = if b then y else x := by sorry

def bit (c : Γ') : Bool := decide (c = .bit true)
def bits (t : Tape) := t.map bit
def fieldBits (t : Tape) := bits (read (cut .comma false) t)
def number (t : Tape) := FlipTM.value (fieldBits t)
def rest (t : Tape) := read (cut .comma true) t
def body (t : Tape) := read (cut .ket false) t

theorem bits_fast : Fast bits := by sorry

theorem fieldBits_fast : Fast fieldBits := by sorry

theorem number_fast : Fast number := by sorry

theorem rest_fast : Fast rest := by sorry

theorem body_fast : Fast body := by sorry

theorem fieldBits_unsigned (k : ℕ) (t : Tape) :
    fieldBits (unsigned k ++ t) = encodeNat k := by sorry

theorem number_unsigned (k : ℕ) (t : Tape) : number (unsigned k ++ t) = k := by sorry

theorem rest_unsigned (k : ℕ) (t : Tape) : rest (unsigned k ++ t) = t := by sorry

/-- An unfinished final fragment on a malformed input is still made a row. -/
def chunks : Tape → Tape → List Tape
  | a, [] => if a = [] then [] else [a]
  | a, c::t => if c = Γ'.ket then (a++[c]) :: chunks [] t else chunks (a++[c]) t

def rows (t : Tape) : Rows Tape := ⟨chunks [] t⟩

def escaping : Reader Bool where
  initial := false
  next _ c := decide (c ≠ Γ'.ket)
  emit _ c := tag c ++ if c = .ket then [Γ'.comma] else []
  finish b := if b then [Γ'.comma] else []

theorem escape_chunks (a t : Tape) :
    store id (chunks a t) = a.flatMap tag ++ scan escaping (decide (a ≠ [])) t := by sorry

theorem rows_fast : Fast rows := by sorry

def split (t : Tape) : ℕ × Rows Tape := (number t,rows (rest t))

theorem split_fast : Fast split := by sorry

theorem chunks_record (x t a : Tape) (h : Γ'.ket ∉ x) :
    chunks a (x ++ Γ'.ket :: t) = (a ++ x ++ [Γ'.ket]) :: chunks [] t := by sorry

theorem clean_unsigned (k : ℕ) : Γ'.ket ∉ unsigned k := by sorry

theorem clean_signed (z : ℤ) : Γ'.ket ∉ signed z := by sorry

theorem clean_heading (g : Gate n) : Γ'.ket ∉ EffectiveLibraryOutput.heading g := by sorry

theorem clean_entries (A : Numerators n) :
    Γ'.ket ∉ (bitOrder n).flatMap (fun i => (bitOrder n).flatMap
      (fun j => signed (A i j).1 ++ signed (A i j).2)) := by sorry

theorem one_record (g : Gate n) (A : Numerators g.active) (t : Tape) :
    chunks [] (record g A ++ t) = record g A :: chunks [] t := by sorry

theorem chunk_slots (L : List (Slot n)) (p : ℕ) :
    chunks [] (L.flatMap (fun s => s.tape p)) = L.map (fun s => s.tape p) := by sorry

theorem split_description (L : List (Slot n)) (p : ℕ) :
    split (description L p) = (n,Rows.mk (L.map (fun s => s.tape p))) := by sorry

def wire (g : Gate n) (i : ℕ) :=
  if h : i < g.active then (g.wires (.inl ⟨i,h⟩)).val else 0

def extract (t : Tape) : Bool × ℕ × ℕ × Tape :=
  let u := t.drop 1
  let two := head (fieldBits u).tail
  let v := rest u
  let z := rest v
  (two,number v,(if two then number z else 0),body (if two then rest z else z))

theorem extract_fast : Fast extract := by sorry

theorem one_heading (g : Gate n) (h : g.active = 1) :
    EffectiveLibraryOutput.heading g = [Γ'.bra] ++ unsigned 1 ++ unsigned (wire g 0) ∧
      wire g 1 = 0 := by sorry

theorem two_heading (g : Gate n) (h : g.active = 2) :
    EffectiveLibraryOutput.heading g = [Γ'.bra] ++ unsigned 2 ++
      (unsigned (wire g 0) ++ unsigned (wire g 1)) := by sorry

theorem body_end (t : Tape) (ht : Γ'.ket ∉ t) :
    body (t ++ [Γ'.ket]) = t := by sorry

theorem extract_heading (g : Gate n) (t : Tape) (ht : Γ'.ket ∉ t) :
    extract (EffectiveLibraryOutput.heading g ++ t ++ [Γ'.ket]) =
      (decide (g.active = 2),wire g 0,wire g 1,t) := by sorry

end FourierSchur.TMParse

end
end

-- TM Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A.6, typed polynomial-time access to an embedded library matrix

The position of each active wire is a part of the letter. Selecting a
fixed matrix entry after dispatch either returns the indicated local entry
or zero, according to equality on the inactive wires.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMRead
open Model Model.Generation Library EffectiveLibraryBits

theorem fast_printed {k : ℕ} {hk : k=1 ∨ k=2} {U : UnitaryOn k} {Y : ℕ → Numerators k}
    (h : SKAccess.Printed hk U Y) : Fast (fun a : List Bool => Y a.length) := by sorry

theorem fast_place {α : Type} [Data α] {n k a : ℕ}
    (e : Layout n k a) {f : α → Numerators k} (hf : Fast f) :
    Fast (fun x => SKEvaluateCore.place e (f x)) := by sorry

theorem fast_placed (n : ℕ) {G : Alphabet} (Y : SKCompiler.Access) (hp : SKInput.Supplied G Y) :
    Fast (fun z : TMLetter.Letter G n × List Bool =>
      SKEvaluateCore.place z.1.g.wires (Y z.1.g.active z.1.g.U z.2.length)) := by sorry

theorem of_good {G : Alphabet} (hG : EffectiveLibrary.Good G) :
    ∃ Y : SKCompiler.Access, SKCompiler.Reliable G Y ∧ SKInput.Supplied G Y ∧
      ∀ n : ℕ, Fast (fun z : TMLetter.Letter G n × List Bool =>
        SKEvaluateCore.place z.1.g.wires (Y z.1.g.active z.1.g.U z.2.length)) := by sorry

end FourierSchur.TMRead

end
end

-- TM Place Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Printing a local library gate at dynamically supplied addresses

Only the active wire names change upon placement. A fixed library letter
therefore uses its native entry printer, with a separately computed header.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMPlaceCore
open Computability Model Model.Generation Library EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryOutput TMLetter TMList
open SKCompiler (Access)
variable {G : Alphabet} {n k a : ℕ} {α ι : Type} [Data α]

theorem cat {f g : α → Tape} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x ++ g x) := by sorry

theorem fast_unsigned : Fast unsigned := by sorry

theorem many (l : List ι) (f : α → ι → Tape) (h : ∀ i, Fast (fun x => f x i)) :
    Fast (fun x => l.flatMap (f x)) := by sorry

def render (Y : Access) (g : Gate k) (u : Fin k → ℕ) (p : ℕ) : Tape :=
  [Γ'.bra] ++ unsigned g.active ++
    (List.finRange g.active).flatMap (fun i => unsigned (u (g.wires (.inl i)))) ++
    entries (Y g.active g.U p)

theorem render_eq (Y : Access) (e : Layout n k a) (g : Gate k) (p : ℕ) :
    render Y g (fun i => (e (.inl i)).val) p =
      record (Control.placeGate e g) (Y g.active g.U p) := by sorry

theorem fast_render (Y : Access) (h : SKInput.Supplied G Y) (g : Gate k)
    (hg : g.U ∈ G g.active) {u : α → Fin k → ℕ} {p : α → List Bool}
    (hu : ∀ i, Fast (fun x => u x i)) (hp : Fast p) :
    Fast (fun x => render Y g (u x) (p x).length) := by sorry

abbrev Header := ℕ × ℕ × ℕ × List Bool

/-- A local word on k data wires plus the flag uses the first two input
addresses in order, and the overall input width as the flag address. -/
def addr (k : ℕ) (x : Header) (i : Fin (k+1)) : ℕ :=
  if i.val = k then x.1 else if i.val = 0 then x.2.1 else x.2.2.1

theorem fast_addr (k : ℕ) (i : Fin (k+1)) : Fast (fun x => addr k x i) := by sorry

def localGate (Y : Access) (k : ℕ) (x : Header × Letter G (k+1)) : Tape :=
  render Y x.2.g (addr k x.1) x.1.2.2.2.length

theorem dispatch_right {β : Type} [Data β] (f : α × Letter G n → β)
    (hf : ∀ l, Fast (fun x => f (x,l))) : Fast f := by sorry

theorem fast_localGate (Y : Access) (h : SKInput.Supplied G Y) (k : ℕ) :
    Fast (localGate (G:=G) Y k) := by sorry

/-- The unary input is converted into the list of that many empty records,
one comma per symbol. -/
def copies (t : List Bool) : Rows Tape := ⟨List.replicate t.length []⟩

theorem copies_code (t : List Bool) :
    (code t).map (fun _ => Γ'.comma) = code (copies t) := by sorry

theorem fast_copies : Fast copies := by sorry

theorem replicate {t : α → List Bool} {f : α → Tape} (ht : Fast t) (hf : Fast f) :
    Fast (fun x => (List.replicate (t x).length (f x)).flatten) := by sorry

end FourierSchur.TMPlaceCore

end
end

-- TM Search Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Matrix comparisons and typed selection by TM2 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.TMSearch
open Model Model.Generation Library SKCompiler TMList TMNet
open EffectiveLibraryBits EffectiveLibraryBinary

variable {α β ι : Type} [Data α] [Data β] {n : ℕ}

theorem fast_all (l : List ι) (p : α → ι → Bool) (h : ∀ i, Fast (fun a => p a i)) :
    Fast (fun a => l.all (p a)) := by sorry

theorem fast_entries (l : List ι) (f : α → ι → β) (h : ∀ i, Fast (fun a => f a i)) :
    Fast (fun a => Rows.mk (l.map (f a))) := by sorry

theorem fast_filter {p : α × β → Bool} (h : Fast p) :
    Fast (fun z : α × Rows β => Rows.mk (z.2.vals.filter (fun b => p (z.1,b)))) := by sorry

theorem fast_delta (t : ℕ) :
    Fast (fun z : ℤ × ℤ => decide (|z.1 - z.2| ≤ (t:ℤ))) := by sorry

theorem fast_close (n t : ℕ) :
    Fast (fun z : Numerators n × Numerators n => decide (SKReadout.Close z.1 z.2 t)) := by sorry

theorem fast_encode (a : SKSelect.Address n) :
    Fast (fun B : Numerators n => SKSelect.encode B a) := by sorry

end FourierSchur.TMSearch

end
end

-- TM Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A bottom-up implementation with one table per scale -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMStage
open Model Generation Library TMNet TMList SKSelect SKDictionary
variable {G : Alphabet} {n : ℕ}

theorem stable (M : Read n) (D : Table n) (k j l : ℕ) (hj : k ≤ j) (hl : k ≤ l) :
    SKBuild.build M D j k = SKBuild.build M D l k := by sorry

abbrev History (G : Alphabet) (n : ℕ) := Rows (Book G n)
abbrev State (G : Alphabet) (n : ℕ) := History G n × W G n
abbrev Input (n : ℕ) := Rows (Numerators n)

def atScale (T : Book G n) (L : History G n) (k : ℕ) := (L.vals[k]?).getD T
def fresh (h : Closed G) (M : Read n) (T : Book G n) (L : History G n) : Book G n :=
  let k := L.vals.length
  if k < 100 then T else
    improve h M k (atScale T L (k/2-2)) (atScale T L (k/2+14)) (atScale T L (k/2+30))

def feed (A : Input n) (p : ℕ) := (A.vals[p]?).getD (fun _ _ => (0,0))

def advance (h : Closed G) (M : Read n) (T : Book G n) (A : Input n) (s : State G n) :
    State G n :=
  let k := s.1.vals.length
  let b := fresh h M T s.1
  let d := if k = 0 then T else join ⟨[s.2]⟩ b
  (⟨s.1.vals ++ [b]⟩,TMNet.find M (k+32) (65536+2) (feed A (k+32)) d)

def initial (G : Alphabet) (n : ℕ) : State G n := (⟨[]⟩,⟨[]⟩)

def stage (h : Closed G) (M : Read n) (T : Book G n) (A : Input n) (k : ℕ) :=
  (advance h M T A)^[k] (initial G n)

theorem succ (h : Closed G) (M : Read n) (T : Book G n) (A : Input n) (k : ℕ) :
    stage h M T A (k+1) = advance h M T A (stage h M T A k) := by sorry

def Good (M : Read n) (T : Book G n) (k : ℕ) (L : History G n) :=
  L.vals.length = k ∧
    ∀ j < k, view (atScale T L j) = SKBuild.build M (view T) j j

theorem next_eq (h : Closed G) {M : Read n} {T : Book G n} {L : History G n}
    {k : ℕ} (hl : Good M T k L) :
    view (fresh h M T L) = SKBuild.build M (view T) k k := by sorry

theorem history (h : Closed G) (M : Read n) (T : Book G n) (A : Input n) (k : ℕ) :
    Good M T k (stage h M T A k).1 := by sorry

theorem realizes (h : Closed G) (M : Read n) (T : Book G n) (A : Input n)
    (z : ℕ → Numerators n) (k : ℕ) (hz : ∀ j ≤ k, feed A (j+32) = z (j+32)) :
    out (stage h M T A (k+1)).2 = SKProgram.program M (view T) z k := by sorry

end FourierSchur.TMStage

end
end

-- TM Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Computing dictionary products, inverse words and the fixed-order
commutator enumeration used by the local synthesis machine in A.6. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMWord
open Library EffectiveLibraryBits TMList TMNet
variable {G : Alphabet} {α β γ : Type} [Data α] [Data β] [Data γ]

theorem fast_cross {f : α × β → γ} (hf : Fast f) :
    Fast (fun z : Rows α × Rows β =>
      Rows.mk (z.1.vals.flatMap fun a => z.2.vals.map fun b => f (a,b))) := by sorry

theorem fast_map_each {f : α → β} (hf : Fast f) :
    Fast (fun z : Rows α => Rows.mk (z.vals.map f)) := by sorry

theorem fast_cat (G : Alphabet) (n : ℕ) :
    Fast (fun z : W G n × W G n => cat z.1 z.2) := by sorry

theorem fast_inv (hc : Closed G) (n : ℕ) : Fast (TMNet.inv (n := n) hc) := by sorry

theorem fast_comm (hc : Closed G) (n : ℕ) :
    Fast (fun z : W G n × W G n => TMNet.comm hc z.1 z.2) := by sorry

theorem fast_join (G : Alphabet) (n : ℕ) :
    Fast (fun z : Book G n × Book G n => TMNet.join z.1 z.2) := by sorry

theorem fast_pairs (hc : Closed G) (n : ℕ) :
    Fast (fun t : Book G n => TMNet.pairs hc t) := by sorry

theorem fast_words (hc : Closed G) (n j : ℕ) :
    Fast (fun t : Book G n => TMNet.words hc t j) := by sorry

end FourierSchur.TMWord

end
end

-- A2 TM Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Uniform unary indices and tabulation on the finite-alphabet machine -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryLoop EffectiveLibraryTime
open TMList

/-- Unary precision and degree parameters. Data and numerators use binary. -/
structure Ix where
  val : ℕ

instance : Data Ix := ⟨fun i => unary i.val⟩

theorem size_ix (i : Ix) : size i = i.val := by sorry

variable {α β : Type} [Data α] [Data β] {m n : α → ℕ}

/-- Computing all of the indicated unary counter in polynomial time. -/
def Small (n : α → ℕ) : Prop := Fast (fun a => Ix.mk (n a))

theorem Small.of_fast {f : α → Ix} (hf : Fast f) : Small (fun a => (f a).val) := by sorry

theorem Small.const (n : ℕ) : Small (fun _ : α => n) := by sorry

theorem Small.comp {f : β → α} (hn : Small n) (hf : Fast f) :
    Small (fun b => n (f b)) := by sorry

theorem Small.add (hm : Small m) (hn : Small n) :
    Small (fun a => m a + n a) := by sorry

theorem Small.sub (hm : Small m) (hn : Small n) :
    Small (fun a => m a - n a) := by sorry

theorem Small.mul (hm : Small m) (hn : Small n) :
    Small (fun a => m a * n a) := by sorry

theorem Small.pow (hm : Small m) (k : ℕ) : Small (fun a => m a ^ k) := by sorry

theorem Small.binary (hn : Small n) : Fast n := by sorry

theorem Small.eq (hm : Small m) (hn : Small n) :
    Fast (fun a => decide (m a = n a)) := by sorry

theorem Small.lt (hm : Small m) (hn : Small n) :
    Fast (fun a => decide (m a < n a)) := by sorry

theorem Small.le (hm : Small m) (hn : Small n) :
    Fast (fun a => decide (m a ≤ n a)) := by sorry

theorem Small.digits (hn : Small n) :
    Fast (fun a => List.replicate (n a) false) := by sorry

theorem Small.bound (hn : Small n) :
    ∃ P : Polynomial ℕ, ∀ a, n a ≤ P.eval (size a) := by sorry

theorem Small.rows (hn : Small n) :
    Fast (fun a => Rows.mk ((List.range (n a)).map Ix.mk)) := by sorry

theorem Small.tabulate (hn : Small n) {f : α → ℕ → β}
    (hf : Fast (fun s : α × Ix => f s.1 s.2.val)) :
    Fast (fun a => Rows.mk ((List.range (n a)).map (f a))) := by sorry

end FourierSchur.A2TM

end
end

-- Two Groups Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform polynomial number and size bounds on the comb product -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsCount
open Finset TwistTree TwoGroupsProduct PrefixCoordinates

theorem arm_count {S : Type*} (b : Bool) (xs : List S) (s : Site S) :
    sites (arm b xs s) = xs.length + sites s := by sorry

theorem comb_count (k : ℕ) : sites (comb k) = 2*k + 1 := by sorry

theorem letter_count {α : Type*} [LinearOrder α] {I : Finset α}
    {t : TwistTree.Tree I} (hb : Balanced t) : TwoGroupsProduct.letters t = I.card - 1 := by sorry

def budget (k d : ℕ) : ℝ :=
  size (Sites k) (Fin d) + ((2*k + 1 : ℕ) * (d - 1):ℕ)

theorem budget_ge (k d : ℕ) : 2 ≤ budget k d := by sorry

theorem budget_le (k d : ℕ) :
    budget k d ≤ 2 + (d:ℝ) + 4*k*d + 4*k^2*d^2 := by sorry

theorem program (k : ℕ) {d : ℕ} [Nonempty (Fin d)]
    {t : TwistTree.Tree (univ : Finset (Fin d))} (hb : Balanced t) :
    Program (budget k d) ((2*k+1)*(d-1)) (fun h => eval Prod.fst h t (comb k)) := by sorry

end FourierSchur.TwoGroupsCount

end
end

-- Two Groups Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The sibling identity on the entire tree

The ordered site pair can occur at arbitrary depth. Disjoint branches
commute with the corresponding generator. Ancestors see only the
classical generator on the input side.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsTree
open Finset TwistTree PrefixCoordinates TwoGroupsProjector TwoGroupsLines TwoGroupsAncestor

variable {k d u : ℕ} {b : Bool} {i j : Fin k} {q : ℝ} {W Z : O k d}

def Relation (q : ℝ) (b : Bool) (u : ℕ) (W : O k d) :=
  (2:ℂ) • (shift q k d b u * W) = traceValue q • (W * shift 1 k d b u)

theorem Relation.post (hw : Relation q b u W) (hz : Commute (shift q k d b u) Z) :
    Relation q b u (Z * W) := by sorry

theorem Relation.pre (hw : Relation q b u W) (hz : Commute (shift 1 k d b u) Z) :
    Relation q b u (W * Z) := by sorry

theorem Relation.pull (hw : Relation q b u W) (hU : W ∈ unitary (O k d)) :
    star W * shift q k d b u * W = (traceValue q / 2) • shift 1 k d b u := by sorry

theorem here_sites {S : Type*} [DecidableEq S] {x y : S} {s : Site S}
    (hs : Sibling x y s) : x ∈ s.support ∧ y ∈ s.support := by sorry

theorem both_sites {s : Site (Sites k)} (hs : Sibling (first b i j) (second b i j) s) :
    (b,i) ∈ s.support ∧ (b,j) ∈ s.support := by sorry

variable [Nonempty (Fin d)] {t : TwistTree.Tree (univ : Finset (Fin d))}

theorem sibling (h : ℝ) (ht : TwoGroupsSibling.Ordered t) (hij : i.val+1 = j.val)
    {s : Site (Sites k)} (hs : Sibling (first b i j) (second b i j) s) (hv : s.Valid) :
    Relation (Real.exp (-Real.pi*h)) b i.val (eval Prod.fst h t s) := by sorry

end FourierSchur.TwoGroupsTree

end
end

-- Interaction Layer Route Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integer range tests and reversible alphabet shifts for one scan key. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open LabelRankBits (toWord toWord_cost narrow narrow_cost narrow_widen)
variable {w d n j : ℕ}

def same (x y : BitVec w) : Bool := !(x.ult y || y.ult x)

theorem same_true (x y : BitVec w) :
    same x y = true ↔ x.toNat = y.toNat := by sorry

theorem same_cost (w : ℕ) (y : BitVec w) :
    HasCost (fun x => same x y) (8*w+15) := by sorry

def differenceCost (w : ℕ) := 2 + 16*(w+1)^3 + 8*(w+1)^2

def fitsCard (j : ℕ) (r : Fields d) :=
  r.1 && same (r.2.2-r.2.1) (BitVec.ofNat (bits d) j)

theorem fitsCard_true {r : Fields d} (hj : j ≤ d) (h : r.2.1.toNat ≤ r.2.2.toNat) :
    fitsCard j r = true ↔ r.1 = true ∧ r.2.2.toNat - r.2.1.toNat = j := by sorry

def testCost (d : ℕ) := differenceCost (bits d) + (8*bits d+15) + 1

theorem fitsCard_cost (j d : ℕ) :
    HasCost (fun x : Fields d => fitsCard j x) (testCost d) := by sorry

def down (x : Fin d) (lo : BitVec (bits d)) : Word (bits d) :=
  toWord (BitVec.ofNat (bits d) x.val - lo)

theorem down_val (x : Fin d) (lo : BitVec (bits d)) (h : lo.toNat ≤ x.val) :
    (down x lo).val = x.val-lo.toNat := by sorry

def downFee (d : ℕ) := bits d*2 + differenceCost (bits d)

theorem down_cost (d : ℕ) :
    HasCost (fun q : Fin d × BitVec (bits d) => down q.1 q.2) (downFee d) := by sorry

def digit (hj : 0 < j) (x : Word w) : Fin j :=
  narrow hj (toWord ((valBits x).setWidth (Nat.clog 2 j)))

theorem digit_eq (hj : 0 < j) (x : Word w) (a : Fin j) (h : x.val = a.val) :
    digit hj x = a := by sorry

def digitFee (j : ℕ) := 9*Nat.clog 2 j+9

theorem digit_cost (hj : 0 < j) (w : ℕ) :
    HasCost (digit (w:=w) hj) (digitFee j) := by sorry

def up (hd : 0 < d) (x : Fin j) (lo : BitVec (bits d)) : Fin d :=
  digit hd (toWord ((toBits x).setWidth (bits d) + lo))

theorem up_eq (hd : 0 < d) (x : Fin j) (lo : BitVec (bits d))
    (a : Fin d) (h : x.val+lo.toNat = a.val) : up hd x lo = a := by sorry

def upFee (d : ℕ) := bits d*2 + 8*(bits d+1)^2 + digitFee d

theorem up_cost (hd : 0 < d) (j : ℕ) :
    HasCost (fun a : Fin j × BitVec (bits d) => up hd a.1 a.2) (upFee d) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Seed Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. The wrapping tree sends the unweighted identity to the principal seed -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedBasis

open PrefixCoordinates SeedFrame SeedClassical SeedWrap HeckeTensor HeckeEncoding
open PhaseLogHecke PhaseLogImage TwistTree TwoGroupsSibling TwoGroupsWeights Matrix

variable {k d : ℕ} (T : Realization k d)

theorem principal_state (h : ℝ) (k d : ℕ) :
    pack (Hecke.vec (half k (principal (Real.exp (-Real.pi*h)) d))) =
      state (List.finRange k) (factors h d) (WithLp.toLp 2 fun _ => 1) := by sorry

theorem wrapped [Nonempty (Fin d)] (k : ℕ) (h : ℝ)
    {t : TwistTree.Tree (Finset.univ : Finset (Fin d))} (ht : Ordered t) :
    eval Prod.fst h t (wrap (List.finRange k)) (vec 1) =
      scalar h d ^ k • pack (Hecke.vec (half k (principal (Real.exp (-Real.pi*h)) d))) := by sorry

theorem from_image {S : O k d} {t : ℝ} {v : V k d} {c : ℂ}
    (hS : S ∈ unitary (O k d)) (hv : P T v = v) (hc : c ≠ 0)
    (he : S v = c • pack (Hecke.vec (half k (principal t d)))) :
    Seed t ((op k d).symm S * atParameter T 0) := by sorry

end FourierSchur.SeedBasis

end
end

-- Seed Coupling
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Pair couplings on the matching vector -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedCoupling
open PrefixCoordinates PrefixWords SeedFrame SeedClassical MixedConnection
open HeckeTensor SiteConnection Finset TwistSites

variable {k d : ℕ} {b : Bool} {i j : Fin k}

def atom (d : ℕ) (r s : Sites k) : O k d :=
  omega (oriented Prod.fst r) (oriented Prod.fst s) univ

theorem atom_comm {r s : Sites k} (d : ℕ) (hrs : r ≠ s) :
    atom d r s = atom d s r := by sorry

theorem initial_cancel (r : Fin k) (u v : Fin d) :
    oriented Prod.fst (true,r) u v (vec (1 : Mat k d)) =
      -oriented Prod.fst (false,r) u v (vec (1 : Mat k d)) := by sorry

theorem mixed (i j : Fin k) :
    atom d (false,i) (true,j) (vec 1) = -atom d (false,i) (false,j) (vec 1) := by sorry

theorem coincide (i : Fin k) (v : V k d) :
    atom d (false,i) (false,i) v = (d:ℂ) • v := by sorry

theorem same (T : Realization k d) (b : Bool) (hne : i ≠ j) :
    Commute (atom d (b,i) (b,j)) (P T) := by sorry

theorem initial (T : Realization k d) (i j : Fin k) :
    P T (atom d (false,i) (true,j) (vec 1)) = atom d (false,i) (true,j) (vec 1) := by sorry

theorem letter_reindex (σ : Equiv.Perm (Sites k)) (M : O k d)
    (hm : ∀ f x, M f x = f (x ∘ σ)) (r : Sites k) (u v : Fin d) :
    letter r u v * M = M * letter (σ.symm r) u v := by sorry

theorem covariant (p q : Fin k) (hpq : p.val+1 = q.val) (i j : Fin k) :
    atom d (false,i) (true,j) * G 1 k d false p.val =
      G 1 k d false p.val * atom d (false,Equiv.swap p q i) (true,j) := by sorry

end FourierSchur.SeedCoupling

end
end

-- Hodge Middle Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Reversibly compute both halves, apply the sign, and erase the input -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeMiddle
open HodgeCode RectSpec Model NandCompiler BitCircuit RoutingCircuit
open HodgePhase (Reg)
variable {N d v s : ℕ}

abbrev Side (N d v : ℕ) := HodgeCode.Control N d v × Tableaux.Word N (d+N)

def start (p : Pair N d v) : Side N d v := (p.C,p.Z)
def stop (p : Pair N d v) : Side N d v := (p.C,p.Y)
def both (p : Pair N d v) : Reg N d v := (p.C,p.Y,p.Z)
def signOf (p : Pair N d v) : ℂ := kernel p.m p.u p.a p.b p.y p.z

def passage (N d v s : ℕ) :=
  192*s+3*(width (Side N d v)+width (Reg N d v))

def bill (N d v s : ℕ) :=
  passage N d v s + HodgePhase.cost N d v + passage N d v s

theorem entering (h : From (@start N d v) stop s) :
    Reach (fun p : Pair N d v => ket (code (start p))) (fun p : Pair N d v => ket (code (both p))) (passage N d v s) := by sorry

theorem leaving (h : From (@stop N d v) start s) :
    Reach (fun p : Pair N d v => signOf p • ket (code (both p)))
      (fun p : Pair N d v => signOf p • ket (code (stop p))) (passage N d v s) := by sorry

theorem assemble (hf : From (@stop N d v) start s) (hr : From (@start N d v) stop s) :
    Reach (fun p : Pair N d v => ket (code (start p)))
      (fun p : Pair N d v => signOf p • ket (code (stop p))) (bill N d v s) := by sorry

theorem widths (hd : d ≤ N) (hv : v ≤ N) :
    width (Side N d v)+width (Reg N d v) ≤ 32*(N+1)*(Nat.clog 2 (N+1)+1)^3 := by sorry

theorem bill_le (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (hs : s ≤ 10000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3) :
    bill N d v s ≤ 10000000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 := by sorry

end FourierSchur.HodgeMiddle

end
end

-- Rect Registers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Register interfaces for a coherent rectangular call -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RectRegisters
open Tableaux Model NandCompiler RectSpec
open BitCircuit (code)

variable {N d v : ℕ}

abbrev W (N : ℕ) := (FourierCode.code N).wires
abbrev A (N d : ℕ) := BitCircuit.width (Fin (N+1)) + CosetCode.n N d
abbrev B (N d : ℕ) := BitCircuit.width (Fin (N+1)) + (CosetCode.n N (d+N) + W N)

def pad (l : Fin (N+1)) (x : Word l.val d) : Word N (d+N) :=
  fun i => if hi : i.val < l.val then Fin.castLE (Nat.le_add_right d N) (x ⟨i.val,hi⟩)
    else Fin.natAdd d i

def fj (l : Fin (N+1)) {s : Shape l.val} (μ : Word l.val d) (T P : SYT s) : Bits (B N d) :=
  join (code l) (join (code (pad l μ)) ((FourierCode.code N).output ⟨l,s,T,P⟩))

def basis (hd : 2 ≤ d) (l : Fin (N+1)) (L : SchurLabel l.val d) : Space (A N d) :=
  ∑ x, Canonical.basis L x • ket (SchurFront.variableWord hd l x)

def image (l : Fin (N+1)) (L : SchurLabel l.val d) : Space (B N d) :=
  ∑ T : SYT L.1, ((Canonical.vectors L.1 L.2.1).coeff T:ℂ) •
    ket (fj l (SchurBasis.μ L.2.1).val T L.2.2)

abbrev Branch (N d v : ℕ) :=
  {i : Σ l : Fin (N+1), SchurLabel l.val d // width i.2.1 ≤ v}

def src (hd : 2 ≤ d) (i : Branch N d v) := basis hd i.val.1 i.val.2
def dst (i : Branch N d v) := image i.val.1 i.val.2

/-- Full completion data. No choice function for shapes enters an implemented circuit. -/
structure Item (N d v : ℕ) where
  l : Fin (N+1)
  r : Shape l.val
  hd : height r ≤ d
  hv : width r ≤ v
  P : SYT r
  Q : SYT r
  n : ℕ
  size : l.val+n = N
  L : RectSpec.Layout n P hd hv

namespace Item
variable (i : Item N d v)
def last : Fin (N+1) := ⟨i.l.val+i.n,by rw [i.size]; omega⟩
def input : Bits (W N) := (FourierCode.code N).output ⟨i.l,i.r,i.P,i.Q⟩
def copyQ : Bits (W N) := (FourierCode.code N).output ⟨i.l,i.r,i.Q,i.Q⟩
def top := HighestWeight.highest i.L.R i.L.hr
def first : Bits (B N d) :=
  fj i.last (SchurBasis.μ i.top).val (standardize i.top) i.L.S
def ms := RectImage.blocks i.L
def us := RectImage.tail i.L
def a := rows i.L.C i.hd
def b := RectImage.bottom i.L
def short : Fin (N+1) := ⟨i.n,by have := i.size; omega⟩
def metaData :=
  (i.l,pad i.l i.ms,pad i.short i.us,pad i.l i.a,pad i.short i.b)
def tag := join i.copyQ (code i.metaData)
def final (hd : 2 ≤ d) : Space (A N d + A N d) :=
  ∑ x, ∑ y, RectTrace.W1 i.P i.Q i.hd x y •
    ket (join (SchurFront.variableWord hd i.l x) (SchurFront.variableWord hd i.l y))
end Item

end FourierSchur.RectRegisters

end
end

-- Cut Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Iterated residual measurements -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open HeckeEncoding (Labels)
open HeckeSplit (Residual)
open AlphabetMask (Mask)
open AlphabetRestriction (lengths lengths_zero lengths_mono)
open PathMarginals (turn)
open ThresholdProject (chosenMask)

variable {k d c m r : ℕ}

/-- Conditional expectation under the successive single-letter kernels. -/
def expect (q : ℝ) (d : ℕ) (g : RowCut.Shape → ℝ) : ℕ → RowCut.Shape → ℝ
  | 0, l => g l
  | r+1, l => ∑ u ∈ RowCut.supportSet (d+r) l, RowCut.prob (d+r) q l u * expect q d g r u

def input (f : ℕ) (b : Bool) (p : Labels k c) : RowCut.Shape :=
  lengths (YoungPrefix.shape (Nat.min_le_right f k) (turn b p).2.1)

def time (f : ℕ) (u : Mask k r m) : ℕ :=
  (Finset.univ.filter (fun a => ∃ i : Fin k, i.val < f ∧ u.val i = Sum.inr a)).card

def output (f : ℕ) (b : Bool) (z : Residual k r d) : RowCut.Shape :=
  input (time f (chosenMask b z.1)) b z.2

end FourierSchur.CutLaw

end
end

-- Cut Width Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The joint Cartan component in the auxiliary split of Lemma 5.6

Embed two tensor algebras on disjoint contiguous intervals, then compute
the joint character of the two path projections and the central projection
onto the sum of their highest weights. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthJoint
open Tableaux HeckeTensor HeckeCharacter Matrix ResidualTrace
open HighestWeight (shapeWeight shapeWeight_antitone)
open ThresholdPullback (appendWords)

variable {k n m d : ℕ} {t : ℝ}

def Restricts {I : Type} (J : I → Word k d → Word m d) (X : Mat m d) (U : Mat k d) : Prop :=
  ∀ i f, (X *ᵥ f) ∘ J i = U *ᵥ (f ∘ J i)

theorem extends_interval {I : Type} (ht : 0 < t) (J : I → Word k d → Word m d)
    (e : Fin k → Fin m)
    (hs : ∀ i j : Fin k, i.val+1 = j.val → (e i).val+1 = (e j).val)
    (hj : ∀ z x i, J z x (e i) = x i)
    (he : ∀ z x i j, Hecke.exchange (e i) (e j) (J z x) = J z (Hecke.exchange i j x))
    (A : Blocks k) :
    ∃ B : Blocks m, Restricts J (lift m d t B) (lift k d t A) := by sorry

theorem extend_left (ht : 0 < t) (d n : ℕ) (A : Blocks k) :
    ∃ B : Blocks (k+n), Restricts (fun z x => Fin.append x z)
      (lift (k+n) d t B) (lift k d t A) := by sorry

theorem extend_right (ht : 0 < t) (d k : ℕ) (A : Blocks n) :
    ∃ B : Blocks (k+n), Restricts (fun x z => Fin.append x z)
      (lift (k+n) d t B) (lift n d t A) := by sorry

theorem diagonal_entry {X Y : Mat (k+n) d} {U : Mat k d} {V : Mat n d}
    (hx : Restricts (fun z x => Fin.append x z) X U)
    (hy : Restricts (fun x z => Fin.append x z) Y V)
    (x y : Word k d) (z w : Word n d) :
    (X * Y) (Fin.append x z) (Fin.append y w) = U x y * V z w := by sorry

theorem separated_trace {X Y : Mat (k+n) d} {U : Mat k d} {V : Mat n d}
    (hx : Restricts (fun z x => Fin.append x z) X U)
    (hy : Restricts (fun x z => Fin.append x z) Y V) (v : Fin d → ℂ) :
    (D (k+n) v * (X*Y)).trace = (D k v * U).trace * (D n v * V).trace := by sorry

def parallel (U : Mat k d) (V : Mat n d) : Mat (k+n) d :=
  Matrix.of fun x y => U (x ∘ Fin.castAdd n) (y ∘ Fin.castAdd n) *
    V (x ∘ Fin.natAdd k) (y ∘ Fin.natAdd k)

theorem parallel_entry (U : Mat k d) (V : Mat n d) (x y : Word k d) (z w : Word n d) :
    parallel U V (Fin.append x z) (Fin.append y w) = U x y * V z w := by sorry

theorem parallel_mem (ht : 0 < t) (d : ℕ) (A : Blocks k) (B : Blocks n) :
    ∃ C : Blocks (k+n), lift (k+n) d t C = parallel (lift k d t A) (lift n d t B) ∧
      ∀ v : Fin d → ℂ, (D (k+n) v * lift (k+n) d t C).trace =
        (D k v * lift k d t A).trace * (D n v * lift n d t B).trace := by sorry

theorem parallel_mul (U X : Mat k d) (V Y : Mat n d) :
    parallel U V * parallel X Y = parallel (U*X) (V*Y) := by sorry

theorem parallel_star (U : Mat k d) (V : Mat n d) :
    (parallel U V)ᴴ = parallel Uᴴ Vᴴ := by sorry

theorem central (t : ℝ) (A : Blocks k) (a : Fin d → ℕ) :
    Commute (lift k d t (select k a)) (lift k d t A) := by sorry

variable {a : Shape k} {b : Shape n} {s : Shape (k+n)}

/-- The disjoint path projections acting simultaneously on two blocks. -/
def pair (d : ℕ) (t : ℝ) (P : SYT a) (Q : SYT b) : Mat (k+n) d :=
  parallel (lift k d t (unit P P)) (lift n d t (unit Q Q))

/-- Intersection with total type s. -/
def joint (d : ℕ) (t : ℝ) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) : Mat (k+n) d :=
  lift (k+n) d t (select (k+n) (shapeWeight s d)) * pair d t P Q

theorem joint_idem (ht : 0 < t) (d : ℕ) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    IsIdempotentElem (joint d t P Q s) := by sorry

theorem joint_star (ht : 0 < t) (d : ℕ) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    (joint d t P Q s)ᴴ = joint d t P Q s := by sorry

theorem joint_character (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) (v : Fin d → ℂ) :
    (D (k+n) v * joint d t P Q s).trace = character s v := by sorry

theorem joint_rank (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) :
    Module.finrank ℂ (LinearMap.range (joint d t P Q s).toLin') = Fintype.card (SSYT s d) := by sorry

/-- The selected summand exists for every positive t, including the
classical specialization. -/
theorem joint_nonzero (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) : joint d t P Q s ≠ 0 := by sorry

end FourierSchur.CutWidthJoint

end
end

-- Query Capacity Pack Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Slot correspondence before the capacity sort -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingRecord QueryScan
variable {n d b w t : ℕ} (z : Input n w)

def nth (i : Fin n) (c : Bool) (p : ℕ) (h : p < freq z i c) : Fin n :=
  (rank_filled (strand z i c) p h).choose

theorem nth_spec (i : Fin n) (c : Bool) (p : ℕ) (h : p < freq z i c) :
    (z (nth z i c p h)).1 = (z i).1 ∧ (z (nth z i c p h)).2 = c ∧
      QueryScan.pos z (nth z i c p h) = p := by sorry

def entry (x : Letters n b) (i : Fin n) (c : Bool) (p : ℕ) : Bool × Word b :=
  if h : p < freq z i c then (true,x (nth z i c p h)) else (false,0)

theorem read_eq (x : Letters n b) (i j : Fin n) (c : Bool)
    (h : row (marks z) j = row (marks z) i) :
    read (marks z) x c j = entry z x i c (QueryScan.pos z j) := by sorry

theorem pair_len (i : Fin n) : extent (marks z) (pair z i) = QueryScan.len z i := by sorry

theorem payload_eq (x : Letters n b) (i : Fin n) (p : ℕ) (hp : p < QueryScan.len z i) :
    payload (valid z) x (pair z i) p =
      pairCode b (entry z x i false p, entry z x i true p) := by sorry

theorem recorded_length (key : Seq n d → Input n w) (τ : Model.Bits t)
    (u : Seq n d) (i : Fin n) :
    (records key τ u).2.1.len (pair (key u) i) = QueryScan.len (key u) i := by sorry

theorem recorded_pair (key : Seq n d → Input n w) (τ : Model.Bits t)
    (u : Seq n d) (i : Fin n) (p : ℕ) (hp : p < QueryScan.len (key u) i) :
    (records key τ u).2.2 (pair (key u) i) p =
      pairCode (Nat.clog 2 d) (entry (key u) (digits u) i false p,
        entry (key u) (digits u) i true p) := by sorry

theorem fixed (key : Seq n d → Input n w) (τ : Model.Bits t)
    {u v : Seq n d} (h : key u = key v) :
    (records key τ v).1 = (records key τ u).1 ∧
      (records key τ v).2.1 =
        CapacityPayload.write (records key τ u).2.1 (records key τ v).2.2 := by sorry

theorem recorded_update (key : Seq n d → Input n w) (τ : Model.Bits t)
    {u v : Seq n d} (h : key u = key v) :
    QueryPhysical.initial (records key τ v) =
      QueryPhysical.initial ((records key τ u).1,(records key τ u).2.1,
        (records key τ v).2.2) := by sorry

theorem word_zero (b : ℕ) : code (0 : Word b) = NandCompiler.zeros _ := by sorry

theorem product_zero {A B : Type} [Encoding A] [Encoding B] {x : A} {y : B}
    (hx : code x = NandCompiler.zeros _) (hy : code y = NandCompiler.zeros _) :
    code (x,y) = NandCompiler.zeros _ := by sorry

theorem pair_zero (b : ℕ) : pairCode b ((false,0),(false,0)) = 0 := by sorry

theorem past_end (x : Letters n b) (i : Fin n) (c : Bool) (p : ℕ)
    (hp : QueryScan.len z i ≤ p) : entry z x i c p = (false,0) := by sorry

theorem slots (key : Seq n d → Input n w) (τ : Model.Bits t)
    (u : Seq n d) (i : Fin n) (p : ℕ) :
    let y := records key τ u
    let ℓ := CapacityPayload.write y.2.1 y.2.2
    (ofLex (ofLex (ofLex (Capacity.slot ℓ (pair (key u) i) p)).2).2).2 =
      pairCode (Nat.clog 2 d) (entry (key u) (digits u) i false p,
        entry (key u) (digits u) i true p) := by sorry

theorem bounded {M : ℕ} (key : Seq n d → Input n w) (τ : Model.Bits t)
    (u : Seq n d) (h : ∀ i, QueryScan.len (key u) i ≤ M) :
    ∀ j, (records key τ u).2.1.len j ≤ M := by sorry

theorem sorted_payload {M K : ℕ}
    (key : Seq (2*M) d → Input (2*M) w) (τ : Model.Bits t)
    (u : Seq (2*M) d) (i : Fin (2*M))
    (h : ∀ j, QueryScan.len (key u) j ≤ M)
    (hK : K ∈ QueryCapacity.buckets M)
    (hi : pair (key u) i ∈ QueryCapacity.bucket M (records key τ u).2.1.len K)
    (p : ℕ) (hp : p < K) :
    let y := records key τ u
    let r := pair (key u) i
    let j := CapacityOrder.rank y.2.1 (QueryCapacity.stride K) r
    j < 4*M/K ∧
      ∃ q : Fin (CapacityCircuit.N (2*M)), q.val = j * QueryCapacity.stride K + p ∧
        (ofLex (ofLex (ofLex
          (((CapacityPayload.replace y.2.1 y.2.2).2 (QueryCapacity.bank hK)).1 q)).2).2).2 =
        pairCode (Nat.clog 2 d) (entry (key u) (digits u) i false p,
          entry (key u) (digits u) i true p) := by sorry

end FourierSchur.QueryCapacityPack

end
end

-- Row Halving Scale Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The placement, conjugation and adjoint closure of a slot library.
There is no increase in device price or call dimension. The certificate
records the order of the actual subcircuits, including in the adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryPhysical
open Model Control
variable {k n t g R : ℕ} {lib : Library} {l : List ℕ} {c : Circuit k}

inductive Extended (lib : Library) : ∀ n : ℕ, ℕ → Circuit n → Prop
  | seed {n b : ℕ} {c : Circuit n} (hc : lib n b c) : Extended lib n b c
  | inverse {n b : ℕ} {c : Circuit n} (hc : Extended lib n b c) :
      Extended lib n b (Model.dagger c)
  | conjugate {n b : ℕ} {c : Circuit n} (hc : Extended lib n b c) :
      Extended lib n b (c.map QuerySegmentsConjugate.gate)
  | layout {n k a b : ℕ} (e : Layout n k a) {c : Circuit k} (hc : Extended lib k b c) :
      Extended lib n b (Control.place e c)

theorem extended_priced (hr : Priced lib R) : Priced (Extended lib) R := by sorry

namespace Billed

theorem extend (h : Billed lib c g l) : Billed (Extended lib) c g l := by sorry

theorem dagger (h : Billed (Extended lib) c g l) :
    Billed (Extended lib) (Model.dagger c) g l.reverse := by sorry

theorem conjugate (h : Billed (Extended lib) c g l) :
    Billed (Extended lib) (c.map QuerySegmentsConjugate.gate) g l := by sorry

theorem place (h : Billed (Extended lib) c g l) (e : Layout n k t) :
    Billed (Extended lib) (Control.place e c) g l := by sorry

theorem pad (h : Billed (Extended lib) c g l) (hk : k ≤ n) :
    ∃ d : Circuit n, d.length = c.length ∧ Billed (Extended lib) d g l ∧
      ∀ v, run d (ReachPad hk v) = ReachPad hk (run c v) := by sorry

end Billed
end FourierSchur.QueryPhysical

end
end

-- Count Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma E.2. Physical finite occupation encoder on the full subspace

The array labels carry no promise beyond the stated total degree bound.
The ideal output is a coherent sum of normalized cell integrals, evaluated
at all physical addresses by 'CountEncoding.image_at'. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.CountFull
open Model Control BitCircuit GridFlagAux
open ExactThree (ket zeroBits ket_norm)
open CountEncoding
open CountEncoder (fee fee_growth encode)
open LinearOccupationParallel
open LinearOccupationArray (N B)
open Finset
open scoped Classical

variable {a m κ t : ℕ} {A C c L ε : ℝ}

open MeasureTheory ShearCells

/-- The continuous occupation embedding Bₐ before sampling. -/
def wave (α : Occ a → ℂ) (z : Coord a → ℂ) :=
  ∑ u, α u * Shears.array u.val z

/-- Every physical coordinate agrees with normalized cell averaging Eₐ
on the coherent superposition, including cells at the signed wrap. -/
theorem image_integral (α : Occ a → ℂ) (k : Code (2^(2*κ)) (Coord a)) :
    CountEncoding.image κ α (address a κ k) =
      CellPermutation.sample (Grid.spacing (2^(2*κ)) ^ (a^2)) (boxC k) (wave α) := by sorry

theorem input_norm (κ t : ℕ) (α : Occ a → ℂ) :
    ‖input κ t α‖ = Real.sqrt (∑ u, ‖α u‖^2) := by sorry

theorem empty (κ : ℕ) (S : Finset (Labels 0)) :
    ∃ H : Circuit (N 0 κ+0+B 0), H.length = 0 ∧ ∀ β : Labels 0 → ℂ,
      run H (∑ x ∈ S, β x • branch (code x) (ket (zeroBits (N 0 κ+0)))) =
        branch (zeroBits (B 0)) (clean (N 0 κ) 0 (∑ x ∈ S, β x • CountArray.output κ x)) := by sorry

theorem all_sizes (hκ : 2 ≤ κ) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (h : (m:ℝ) ≤ Real.exp (2*c*L)) (hk : CountBudget.slope A c * L ≤ (κ:ℝ))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ m*fee κ ∧ ∃ H : Circuit (N m κ+t+B m), H.length ≤ m*fee κ ∧
      (dagger H).length ≤ m*fee κ ∧ ∀ α : Labels m → ℂ,
      ‖run H (∑ x ∈ S, α x • branch (code x) (ket (zeroBits (N m κ+t)))) -
        branch (zeroBits (B m)) (clean (N m κ) t (∑ x ∈ S, α x • CountArray.output κ x))‖ ≤
          Real.exp (-A*L) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

def threshold (A c : ℝ) := max 2 (CountBudget.slope A c)

def precision (C L : ℝ) := ⌈C * L⌉₊

def polynomial (a : ℕ) (C L : ℝ) := (a:ℝ)^2 * (fee 1:ℝ) * ((C+2)*L)^22

theorem resources (a : ℕ) (hC : 2 ≤ C) (hL : 1 ≤ L) :
    ((a^2 * fee (precision C L) : ℕ):ℝ) ≤ polynomial a C L := by sorry

theorem schedule (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (a:ℝ) ≤ Real.exp (c*L))
    (hC : threshold A c ≤ C) :
    ∃ t : ℕ, (t:ℝ) ≤ polynomial a C L ∧
      ∃ H : Circuit (size a (precision C L) t), (H.length:ℝ) ≤ polynomial a C L ∧
        ((dagger H).length:ℝ) ≤ polynomial a C L ∧
        ∀ α : Occ a → ℂ,
          ‖run H (input (precision C L) t α) - desired (precision C L) t α‖ ≤
            Real.exp (-A*L) * Real.sqrt (∑ u, ‖α u‖^2) := by sorry

/-- Spectator registers may contain arbitrary coherent correlations. -/
def Reference (H : Circuit (size a κ t)) (ε : ℝ) : Prop :=
  ∀ {n r : ℕ} (e : Layout n (size a κ t) r) (v : Bits r → Occ a → ℂ),
    ‖run (place e H) ((split e).symm (WithLp.toLp 2 (fun j => input κ t (v j)))) -
      (split e).symm (WithLp.toLp 2 (fun j => desired κ t (v j)))‖ ≤
      ε * Real.sqrt (∑ j, ∑ u, ‖v j u‖^2) ∧
    ‖run (dagger (place e H)) ((split e).symm (WithLp.toLp 2 (fun j => desired κ t (v j)))) -
      (split e).symm (WithLp.toLp 2 (fun j => input κ t (v j)))‖ ≤
      ε * Real.sqrt (∑ j, ∑ u, ‖v j u‖^2)

theorem lemma_E_2 (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (a:ℝ) ≤ Real.exp (c*L))
    (hC : threshold A c ≤ C) :
    ∃ t : ℕ, (t:ℝ) ≤ polynomial a C L ∧
      ∃ H : Circuit (size a (precision C L) t), (H.length:ℝ) ≤ polynomial a C L ∧
        ((dagger H).length:ℝ) ≤ polynomial a C L ∧ Reference H (Real.exp (-A*L)) ∧
        ∀ α : Occ a → ℂ, ‖input (precision C L) t α‖ = 1 →
          ‖run H (input (precision C L) t α) - desired (precision C L) t α‖ ≤
            Real.exp (-A*L) ∧
          ‖run (dagger H) (desired (precision C L) t α) - input (precision C L) t α‖ ≤
            Real.exp (-A*L) := by sorry

end FourierSchur.CountFull

end
end

-- Shear End Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3, full gate and wire budgets

The count encoder is used twice, once in each direction. We charge all
wires including the retained Hamiltonian, both arrays, counts and all
workspace. The degree of the polynomial in precision is 22.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearEndBudget

open ShearEndWires ShearGatesBudget CountEncoder
open LinearOccupationSort (bits)
open LinearOccupationArray (N B)

variable {n p κ t a : ℕ} {τ K : ℝ}

def bound (K τ : ℝ) (n p κ : ℕ) := K * (n:ℝ)^τ * (parameter n p κ:ℝ)^22

def constant (K : ℝ) := K + 2*(7+2*(fee 1:ℝ))

theorem labels_bits (n : ℕ) : bits (modes n) ≤ 2 + Nat.clog 2 n * 2 := by sorry

theorem width_eq (n p κ : ℕ) :
    N (modes n) κ + B (modes n) + controlWidth n p =
      modes n * (4*κ + bits (modes n) + p) := by sorry

theorem small_charge (n p κ : ℕ) :
    N (modes n) κ + B (modes n) + controlWidth n p + 2 * (modes n * fee κ) ≤
      modes n * ((7 + 2*fee 1)*parameter n p κ ^ 22) := by sorry

theorem constant_pos (hK : 0 < K) : 0 < constant K := by sorry

theorem charge (hn : 1 ≤ n) (hτ : Rank.omega < τ) (hK : 0 < K) :
    ((N (modes n) κ + B (modes n) + controlWidth n p + 2*(modes n * fee κ) : ℕ) : ℝ) +
      budget K τ n p κ ≤ bound (constant K) τ n p κ := by sorry

theorem price {j s : ℕ} (hn : 1 ≤ n) (hτ : Rank.omega < τ) (hK : 0 < K)
    (ht : t ≤ modes n * fee κ) (hj : j ≤ modes n * fee κ)
    (ha : (a:ℝ) ≤ budget K τ n p κ) (hs : (s:ℝ) ≤ budget K τ n p κ) :
    ((N (modes n) κ + t + B (modes n) + controlWidth n p + a : ℕ) : ℝ) ≤
      bound (constant K) τ n p κ ∧
    ((2*j+s : ℕ):ℝ) ≤ bound (constant K) τ n p κ := by sorry

end FourierSchur.ShearEndBudget

end
end

-- Shear End Encoder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3, applying the occupation encoder once to both arrays

The second half of the occupations is zero. The actual E.2 encoder
therefore prepares the vacuum in parallel with the occupied array.
The count wires of that half start and finish at zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.ShearEndEncoder

open Model Finset Real
open ShearGatesReference ShearEndWires ShearEndAggregate
open LinearOccupationParallel
open LinearOccupationArray (B N)

variable {n κ t : ℕ} {A c L : ℝ}

def threshold (A c : ℝ) := max 2
  (max (CountBudget.slope (A+2) (c+1)) (ShearGatesDecay.slope A c))

theorem threshold_bound (hL : 1 ≤ L) (hk : threshold A c * L ≤ (κ:ℝ)) :
    2 ≤ κ ∧ CountBudget.slope (A+2) (c+1) * L ≤ (κ:ℝ) ∧
      ShearGatesDecay.slope A c * L ≤ (κ:ℝ) := by sorry

theorem room (hL : 1 ≤ L) (hn : (n:ℝ) ≤ exp (c*L)) :
    (modes n:ℝ) ≤ exp (2*(c+1)*L) := by sorry

theorem spare (hL : 1 ≤ L) (A : ℝ) :
    exp (-(A+2)*L) ≤ exp (-A*L)/5 := by sorry

def Tested (s : Finset (Levels n)) (δ : ℝ) (J : Circuit (SumWidth n κ t)) : Prop :=
  ∀ x : Levels n → ℂ, ‖run J (start κ t s x) - stored κ t s x‖ ≤
    δ * Real.sqrt (∑ u ∈ s, ‖x u‖^2)

def extendBy (s : Finset (Levels n)) (x : Levels n → ℂ) (v : Labels (modes n)) :=
  ∑ u ∈ s, if label u = v then x u else 0

theorem inject (hn : 1 ≤ n) {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) :
    Set.InjOn (label (n:=n)) s := by sorry

theorem extension (hn : 1 ≤ n) {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) (u : Levels n) (hu : u ∈ s) : extendBy s x (label u) = x u := by sorry

theorem reindex {X : Type} [AddCommMonoid X] (hn : 1 ≤ n)
    {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) (f : Labels (modes n) → ℂ → X) :
    ∑ v ∈ s.image label, f v (extendBy s x v) = ∑ u ∈ s, f (label u) (x u) := by sorry

theorem physical (hn : 1 ≤ n) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ exp (c*L)) (hk : threshold A c * L ≤ (κ:ℝ))
    (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) :
    ∃ t, t ≤ modes n * CountEncoder.fee κ ∧ ∃ J : Circuit (SumWidth n κ t),
      J.length ≤ modes n * CountEncoder.fee κ ∧
      Tested (κ:=κ) (t:=t) s (exp (-A*L)/5) J := by sorry

end FourierSchur.ShearEndEncoder

end
end

-- Refine Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. From retained labels to the input of C.1
The same list constructor works for cell contents and for numbered
positions in the sorted sequence of letters. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineInput
open BitCircuit RoutingCircuit RefineCode

variable {n d h L : ℕ}

theorem site_controls (_hn : 2 ≤ n) (_hd : 2 ≤ d) (_hN : 32*n ≤ 2^L) :
    From (fun l : Label n d => data l) (fun l => ((sites l).letter,(sites l).col))
      (n*Nat.clog 2 d*cost.eval L) := by sorry

theorem consecutive_key (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    From (fun l : Label n d => data l)
      (fun l => ((consecutive l).letter,(consecutive l).col)) (2*cap n d L) := by sorry

theorem consecutive_controls (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    From (fun l : Label n d => data l)
      (fun l => ((consecutive l).letter,(consecutive l).col)) (n*Nat.clog 2 d*cost.eval L) := by sorry

abbrev Pair (n d h : ℕ) := Label n d × Keys n h

def keys (z : Pair n d h) := (data z.1,z.2)

def gather (A : Label n d → Sites n d) (L : ℕ) (z : Pair n d h) :=
  (((A z.1).letter,(A z.1).col),z.2,fun i => tick n L ((A z.1).pos i))

theorem gather_cost (A : Label n d → Sites n d)
    (hk : From (fun l => data l) (fun l => ((A l).letter,(A l).col)) (2*cap n d L))
    (ht : From (fun l => data l) (fun l i => tick n L ((A l).pos i)) (cap n d L)) :
    From (@keys n d h) (gather A L) (3*cap n d L) := by sorry

theorem arrange (A : Label n d → Sites n d) (L : ℕ) :
    From (gather (h:=h) A L)
      (fun z => ((A z.1).letter,(A z.1).col,z.2,row (A z.1) z.2 L)) 0 := by sorry

theorem input_cost (A : Label n d → Sites n d)
    (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L)
    (hk : From (fun l => data l) (fun l => ((A l).letter,(A l).col)) (2*cap n d L))
    (ht : From (fun l => data l) (fun l i => tick n L ((A l).pos i)) (cap n d L)) :
    From (@keys n d h)
      (fun z => CBuildLists.encoded (RefineLists.lists (A z.1) z.2) L)
      (n*Nat.clog 2 d*cost.eval L) := by sorry

theorem site_input (_hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L) :
    From (fun z : Label n d × Keys n h => (data z.1,z.2))
      (fun z => CBuildLists.encoded (RefineLists.lists (sites z.1) z.2) L)
      (n*Nat.clog 2 d*cost.eval L) := by sorry

theorem consecutive_input (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L) :
    From (fun z : Label n d × Keys n h => (data z.1,z.2))
      (fun z => CBuildLists.encoded (RefineLists.lists (consecutive z.1) z.2) L)
      (n*Nat.clog 2 d*cost.eval L) := by sorry

end FourierSchur.RefineInput

end
end

-- C Build Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Exact decoding of the finite signed blocks. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildDecode
open CBuildBase CBuildBand CBuildFixed CBuildValues CBuildBlocks
open CBuildLists (Context)
open CFourSlots CFourKernel
open CFourCoeff (Deg)
open ElementaryFixed (val ofNatWord)
open CFourNumeric (L_pos)
variable {m L : ℕ} {A : Sites m L} {y : Fin m → Context L} {i : Fin m}

theorem grid (L : ℕ) : CFourNumeric.budget L ≤ (2:ℝ)^p L := by sorry

theorem neg_base (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (c : Bool) :
    val (0 - base L c (y i)) = -val (base L c (y i)) := by sorry

theorem neg_coeff (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (c b : Bool)
    (s : Code L) (a : Deg L) :
    val (0 - coeff L c b s a (y i)) = -val (coeff L c b s a (y i)) := by sorry

theorem neg_power (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (b : Bool) (a : Deg L) :
    val (0 - ofNatWord (p L) ((y i b).1.1.2 a)) = -CFourCoeff.power A b i a := by sorry

set_option maxHeartbeats 900000 in
theorem home_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (h : Option Bool) :
    CTwoRound.decode (home L h (y i)) = (band A (weights y)).diag i h := by sorry

theorem adjacent {x : Context L} (hx : CBuildLists.Valid A i x) (j : Fin m) (d : Bool)
    (h : ∀ c, rank c i = rank c j + 1 ↔ c = d) :
    CTwoRound.decode (nextTo L d x) = Matrix.of (nearEntry A i j) := by sorry

theorem boundary {x : Context L} (hx : CBuildLists.Valid A i x) (d : Bool)
    (h : rank d i = 0) :
    CTwoRound.decode (nextTo L d x) = 0 := by sorry

theorem lower_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) :
    CTwoRound.decode (nextTo L true (y i)) =
      if i.val = 0 then 0 else (band A (weights y)).lo i := by sorry

theorem upper_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) :
    CTwoRound.decode (nextTo L false (y i)) =
      if i.val + 1 = m then 0 else (band A (weights y)).hi i := by sorry

end FourierSchur.CBuildDecode

end
end

-- C Build Lists
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both directional scans are shared. Each site reads its own state and its
neighboring state through wires. No scan is repeated for individual targets. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildLists
open COneLaw CBuildBase CFourKernel CFourSlots CFourCoeff CBuildScan
variable {m n L : ℕ}

open Polynomial BitCircuit

def tablePrice : Polynomial ℕ := CBuildScan.budget + 2 + ((X+1)*3+1)^2 * 3

def budget : Polynomial ℕ := 2 * (CBuildPower.budget + CBuildScan.allBudget + tablePrice)

theorem tablePrice_eval (L : ℕ) :
    tablePrice.eval L = CBuildScan.budget.eval L + 2 + width (Code L → Code L → Bool)*3 := by sorry

theorem chain_one_cost (L : ℕ) (b : Bool) (i : Fin m) :
    HasCost (fun x => chain m L b x i) (CBuildPower.budget.eval L) := by sorry

theorem chain_cost (m L : ℕ) (b : Bool) :
    HasCost (chain m L b) (m * CBuildPower.budget.eval L) := by sorry

theorem snapshot_cost (m L : ℕ) (b : Bool) :
    HasCost (snapshot m L b) (m * CBuildScan.allBudget.eval L) := by sorry

theorem record_cost (L : ℕ) (b : Bool) (i : Fin m) :
    HasCost (record m L b i) (tablePrice.eval L) := by sorry

theorem directional_cost (m L : ℕ) (b : Bool) :
    HasCost (directional m L b)
      (m * CBuildPower.budget.eval L + m * CBuildScan.allBudget.eval L + m * tablePrice.eval L) := by sorry

theorem exchange_cost (m L : ℕ) :
    HasCost (fun z : Bool → Fin m → Half L => fun i b => z b i) 0 := by sorry

theorem contexts_cost (m L : ℕ) : HasCost (contexts m L) (m * budget.eval L) := by sorry

end FourierSchur.CBuildLists

end
end
