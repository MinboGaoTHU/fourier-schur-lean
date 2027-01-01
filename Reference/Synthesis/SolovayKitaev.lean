import Reference.SchurTransform.TrimmingCircuit
import Reference.MatrixMultiplication.RationalRank
import Reference.Arithmetic.ModularOperations

-- SK Dictionary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Finite lists for the local approximation step of A.6 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDictionary
open Model Library SpecialLibrary SKScales
variable {n : ℕ} {G : Alphabet}

abbrev Table (n : ℕ) := List (Circuit n)
def SU (U : UnitaryOn n) := LinearMap.det U.toLinearEquiv.toLinearMap = 1
def Valid (G : Alphabet) (D : Table n) (b : ℕ) : Prop :=
  ∀ c ∈ D, Allowed G c ∧ SU (run c) ∧ c.length ≤ b
def Covers (D : Table n) (ρ ε : ℝ) : Prop :=
  ∀ U : UnitaryOn n, SU U → (∀ x, ‖x‖ = 1 → ‖U x - x‖ ≤ ρ) →
    ∃ c ∈ D, Near (run c) U ε
def Net (D : Table n) (k : ℕ) : Prop := Covers D (r k) (r k / 2^16)

def combine (D E : Table n) : Table n :=
  D.flatMap fun c => E.map fun d => c ++ d

theorem mem_combine {D E : Table n} {w : Circuit n} :
    w ∈ combine D E ↔ ∃ c ∈ D, ∃ d ∈ E, c ++ d = w := by sorry

theorem residual {U V : UnitaryOn n} (hu : SU U) (hv : SU V) : SU (V.symm.trans U) := by sorry

theorem concat {c d : Circuit n} (hc : SU (run c)) (hd : SU (run d)) : SU (run (c++d)) := by sorry

theorem complete {c d : Circuit n} {U : UnitaryOn n} {ε : ℝ}
    (h : Near (run d) ((run c).symm.trans U) ε) : Near (run (c++d)) U ε := by sorry

variable {D E F : Table n} {b d f : ℕ}

theorem Valid.combine_tables (hD : Valid G D b) (hE : Valid G E d) :
    Valid G (combine D E) (b+d) := by sorry

theorem Covers.chain {a t u v : ℝ} (hD : Covers D a t) (hE : Covers E u v)
    (hd : Valid G D b) (ht : t ≤ u) : Covers (combine D E) a v := by sorry

def triple (D E F : Table n) := combine D (combine E F)

theorem triples {l : ℕ} (hl : 2 ≤ l) (hd : Valid G D b) (he : Valid G E d)
    (hD : Net D (l-2)) (hE : Net E (l+14)) (hF : Net F (l+30)) :
    Covers (triple D E F) (4*r l) (r l / 2^46) := by sorry

end FourierSchur.SKDictionary

end
end

-- SK Readout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Comparing special-unitary words by their fixed-point matrix entries -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKReadout
open Model Generation SpecialLibrary SKScales
open scoped Matrix.Norms.L2Operator

variable {n p : ℕ} {U V : UnitaryOn n}

theorem matrix_eq (A : UnitaryOn n) (x : Space n) :
    Matrix.toEuclideanLin (Matrix.of (entry n A)) x = A x := by sorry

theorem entry_near (hn : n ≤ 3) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i j, ‖entry n U i j - entry n V i j‖ ≤ ε) : Near U V (8 * ε) := by sorry

theorem entry_of_near {ε : ℝ} (h : Near U V ε) (i j : Bits n) :
    ‖entry n U i j - entry n V i j‖ ≤ ε := by sorry

def Close (A B : Numerators n) (t : ℕ) : Prop :=
  ∀ i j, |(A i j).1 - (B i j).1| ≤ (t:ℤ) ∧ |(A i j).2 - (B i j).2| ≤ (t:ℤ)

instance (A B : Numerators n) (t : ℕ) : Decidable (Close A B t) := by
  unfold Close
  infer_instance

theorem close_real {x y : ℝ} {a b : ℤ} {t : ℕ}
    (ha : AccurateReal x a p) (hb : AccurateReal y b p) (h : |a-b| ≤ (t:ℤ)) :
    |x-y| ≤ ((t:ℝ)+2) * r p := by sorry

theorem compare {A B : Numerators n} {t : ℕ} (hn : n ≤ 3)
    (ha : Accurate U A p) (hb : Accurate V B p) (h : Close A B t) :
    Near U V (16 * ((t:ℝ)+2) * r p) := by sorry

theorem match_real {x y : ℝ} {a b : ℤ} {t : ℕ}
    (ha : AccurateReal x a p) (hb : AccurateReal y b p) (h : |x-y| ≤ (t:ℝ) * r p) :
    |a-b| ≤ ((t+2:ℕ):ℤ) := by sorry

theorem matches_grid {A B : Numerators n} {t : ℕ}
    (ha : Accurate U A p) (hb : Accurate V B p) (h : Near U V (t * r p)) :
    Close A B (t+2) := by sorry

end FourierSchur.SKReadout

end
end

-- SK Candidates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The next table is selected from a fixed number of word templates.
The algorithm never has to identify the spectral coordinates. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKCandidates
open Model Library SpecialLibrary SKScales SKDictionary
variable {n b k : ℕ} {G : Alphabet} {D : Table n}

def pairs (D : Table n) : Table n :=
  D.flatMap fun c => D.map fun d => circuitComm c d

def words (D : Table n) : ℕ → Table n
  | 0 => [[]]
  | j+1 => combine (pairs D) (words D j)

theorem mem_pairs {w : Circuit n} :
    w ∈ pairs D ↔ ∃ c ∈ D, ∃ d ∈ D, circuitComm c d = w := by sorry

theorem empty : SU (run ([] : Circuit n)) := by sorry

theorem det_dagger {w : Circuit n} (hw : SU (run w)) : SU (run (dagger w)) := by sorry

theorem valid_pairs (hc : Closed G) (hd : Valid G D b) : Valid G (pairs D) (4*b) := by sorry

theorem valid_words (hc : Closed G) (hd : Valid G D b) (j : ℕ) :
    Valid G (words D j) (j*(4*b)) := by sorry

def discrepancy (δ : ℝ) : ℝ := 2 * (δ / 2^46) * (2 * (4*δ) + δ/2^46)

theorem pair_cover {δ : ℝ} (hp : 0 < δ)
    (hD : Covers D (4*δ) (δ/2^46)) (p : UnitaryOn n × UnitaryOn n)
    (hg : SKDecompose.Good δ p) :
    ∃ c ∈ pairs D, Near (run c) (SKDecompose.comm p) (discrepancy δ) := by sorry

theorem word_cover {δ : ℝ} (hp : 0 < δ)
    (hD : Covers D (4*δ) (δ/2^46)) (l : List (UnitaryOn n × UnitaryOn n))
    (hg : ∀ p ∈ l, SKDecompose.Good δ p) :
    ∃ c ∈ words D l.length, Near (run c) (SKDecompose.run l) (l.length * discrepancy δ) := by sorry

theorem cover (hn : n ≤ 3) (hk : 100 ≤ k)
    (hD : Covers D (4*r (k/2)) (r (k/2)/2^46)) :
    Covers (words D (2^n-1)) (r k) (r k/2^32) := by sorry

end FourierSchur.SKCandidates

end
end

-- SK Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Resource inequalities for three recursive table calls -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKSchedule
open Model Library SKDictionary

theorem shrink {k j : ℕ} (hk : 100 ≤ k) (hj : j ≤ k/2+30) :
    84 * (j+1)^25 ≤ (k+1)^25 := by sorry

def limit (b k : ℕ) := b * (k+1)^25

theorem grow (b : ℕ) {k : ℕ} (hk : 100 ≤ k) :
    84 * limit b (k/2+30) ≤ limit b k := by sorry

theorem monotone (b : ℕ) {k j : ℕ} (hj : j ≤ k) : limit b j ≤ limit b k := by sorry

theorem base (b k : ℕ) : b ≤ limit b k := by sorry

theorem increase {G : Alphabet} {n b d : ℕ} {D : Table n} (hd : Valid G D b) (h : b ≤ d) :
    Valid G D d := by sorry

def visits : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, k =>
    if k < 100 then 1 else
      visits j (k/2-2) + visits j (k/2+14) + visits j (k/2+30) + 1

theorem calls (j k : ℕ) : visits j k ≤ limit 1 k := by sorry

end FourierSchur.SKSchedule

end
end

-- SK Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Integer decisions for table compression and target selection

A representative is determined by a fixed finite address around the
identity. An address is a matrix of pairs of bounded offsets. Only the
integer description of the circuit is inspected at run time.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKSelect
open Model Generation Library SpecialLibrary SKScales SKDictionary SKReadout

variable {n b p : ℕ} {G : Alphabet} {D : Table n}

def pick (ok : Circuit n → Bool) : Table n → Circuit n
  | [] => []
  | a :: l => if ok a then a else pick ok l

theorem picked {ok : Circuit n → Bool} {a : Circuit n} (ha : a ∈ D) (h : ok a) :
    pick ok D ∈ D ∧ ok (pick ok D) := by sorry

theorem pick_ok (ok : Circuit n → Bool) (hd : Valid G D b) :
    Allowed G (pick ok D) ∧ SU (run (pick ok D)) ∧ (pick ok D).length ≤ b := by sorry

abbrev Read (n : ℕ) := Circuit n → ℕ → Numerators n
def Sound (G : Alphabet) (M : Read n) : Prop :=
  ∀ c, Allowed G c → ∀ q, Accurate (run c) (M c q) q

def search (M : Read n) (p t : ℕ) (A : Numerators n) (D : Table n) :=
  pick (fun c => decide (Close (M c p) A t)) D

theorem search_near {M : Read n} (hm : Sound G M) (hd : Valid G D b) (hn : n ≤ 3)
    {A : Numerators n} {t : ℕ} {U : UnitaryOn n} (ha : Accurate U A p)
    (h : ∃ c ∈ D, Near (run c) U (t * r p)) :
    Near (run (search M p (t+2) A D)) U (16 * ((t:ℝ)+4) * r p) := by sorry

abbrev Offset := Fin 17179869185
abbrev Address (n : ℕ) := Bits n → Bits n → Offset × Offset
def decode (a : Offset) : ℤ := a.val - (8589934592 : ℤ)

theorem represent (a : ℤ) (h : |a| ≤ 8589934592) : ∃ i : Offset, decode i = a := by sorry

def encode (B : Numerators n) (a : Address n) : Numerators n :=
  fun i j => ((B i j).1 + decode (a i j).1,(B i j).2 + decode (a i j).2)

theorem address {A B : Numerators n} (h : Close A B (2^32+2)) :
    ∃ a : Address n, encode B a = A := by sorry

def compress (M : Read n) (k : ℕ) (D : Table n) : Table n :=
  (Finset.univ : Finset (Address n)).toList.map
    fun a => search M (k+32) 3 (encode (M [] (k+32)) a) D

theorem length (M : Read n) (k : ℕ) (D : Table n) :
    (compress M k D).length = Fintype.card (Address n) := by sorry

theorem valid (M : Read n) (k : ℕ) (hd : Valid G D b) : Valid G (compress M k D) b := by sorry

end FourierSchur.SKSelect

end
end

-- SK Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fixed initial dictionary consisting of special words over G -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKSeed
open Model Library SpecialLibrary SKDictionary DenseLibrary
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {G : Alphabet}

theorem comm_special (A B : UnitaryOn n) : SU (comm A B) := by sorry

theorem special_word (hG : Universal G) (hC : Closed G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (U : UnitaryOn n) (hu : SU U) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : Circuit n, Allowed G w ∧ SU (run w) ∧ Near (run w) U δ := by sorry

theorem finite (hG : Universal G) (hC : Closed G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (δ : ℝ) (hδ : 0 < δ) : ∃ (s : Table n) (b : ℕ), Valid G s b ∧ ∀ U : UnitaryOn n, SU U → ∃ c ∈ s, Near (run c) U δ := by sorry

end FourierSchur.SKSeed

end
end

-- SK Refine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Word selection by integer comparison at each scale -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKRefine
open Model Generation Library SpecialLibrary SKScales SKDictionary SKReadout SKSelect SKCandidates

variable {n b k : ℕ} {G : Alphabet} {D : Table n} {M : Read n}

theorem sound (hn : n ≤ 3) (num : ∀ g : Gate n, ℕ → Numerators g.active)
    (h : ∀ g : Gate n, g.U ∈ G g.active → ∀ q, Accurate g.U (num g q) q) :
    Sound G (SKEvaluate.eval num) := by sorry

theorem net (hm : Sound G M) (hd : Valid G D b) (hn : n ≤ 3)
    (hc : Covers D (r k) (r k / 2^32)) :
    Net (compress M k D) k := by sorry

def make (M : Read n) (k : ℕ) (D E F : Table n) :=
  compress M k (words (triple D E F) (2^n-1))

theorem refine_table (hm : Sound G M) (hc : Closed G) (hn : n ≤ 3) (hk : 100 ≤ k)
    {E F : Table n} (hd : Valid G D b) (he : Valid G E b) (hf : Valid G F b)
    (hD : Net D (k/2-2)) (hE : Net E (k/2+14)) (hF : Net F (k/2+30)) :
    Valid G (make M k D E F) (84*b) ∧ Net (make M k D E F) k := by sorry

end FourierSchur.SKRefine

end
end

-- SK Build
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Recursive construction of the full sequence of local tables -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKBuild
open Model Generation Library SpecialLibrary SKScales SKDictionary SKReadout SKSelect SKRefine SKSchedule
variable {n b k : ℕ} {G : Alphabet} {D : Table n} {M : Read n}

def Seed (G : Alphabet) (D : Table n) (b : ℕ) : Prop :=
  Valid G D b ∧ ∀ U : UnitaryOn n, SU U → ∃ c ∈ D, Near (run c) U (r 120)

theorem start (hu : Universal G) (hc : Closed G) (h : 1 ≤ n) (hn : n ≤ 3) :
    ∃ (D : Table n) (b : ℕ), Seed G D b := by sorry

theorem seed_net (hd : Seed G D b) (hk : k < 100) : Net D k := by sorry

def build (M : Read n) (D : Table n) : ℕ → ℕ → Table n
  | 0, _ => D
  | j+1, k =>
    if k < 100 then D else
      make M k (build M D j (k/2-2)) (build M D j (k/2+14)) (build M D j (k/2+30))

theorem size (M : Read n) (D : Table n) (j k : ℕ) :
    (build M D j k).length ≤ D.length + Fintype.card (Address n) := by sorry

theorem correct (hm : Sound G M) (hc : Closed G) (hn : n ≤ 3) (hd : Seed G D b)
    (j k : ℕ) (hj : k ≤ j) :
    Valid G (build M D j k) (limit b k) ∧ Net (build M D j k) k := by sorry

end FourierSchur.SKBuild

end
end

-- SK Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A finite-precision search for a word approximating a prescribed target -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKProgram
open Model Generation Library SpecialLibrary SKScales SKDictionary SKReadout SKSelect SKSchedule SKBuild
variable {n b k : ℕ} {G : Alphabet} {D : Table n} {M : Read n} {U : UnitaryOn n}

def lookup (M : Read n) (A : ℕ → Numerators n) (k : ℕ) (D : Table n) : Circuit n :=
  search M (k+32) (65536+2) (A (k+32)) D

theorem choose (hm : Sound G M) (hn : n ≤ 3) (A : ℕ → Numerators n)
    (ha : ∀ p, Accurate U (A p) p) (hd : Valid G D b)
    (h : ∃ c ∈ D, Near (run c) U (r k / 2^16)) :
    let c := lookup M A k D
    Allowed G c ∧ SU (run c) ∧ c.length ≤ b ∧ Near (run c) U (r (k+1)) := by sorry

def program (M : Read n) (D : Table n) (A : ℕ → Numerators n) : ℕ → Circuit n
  | 0 => lookup M A 0 D
  | k+1 =>
      let c := program M D A k
      lookup M A (k+1) (combine [c] (build M D (k+1) (k+1)))

theorem stages (hm : Sound G M) (hc : Closed G) (hn : n ≤ 3) (hd : Seed G D b)
    (A : ℕ → Numerators n) (hu : SU U) (ha : ∀ p, Accurate U (A p) p) (k : ℕ) :
    let c := program M D A k
    Allowed G c ∧ SU (run c) ∧ c.length ≤ (k+1) * limit b k ∧
      Near (run c) U (r (k+1)) := by sorry

theorem inverse_precision (N : ℕ) : r (Nat.log 2 N+1) ≤ 1 / (N+1:ℝ) := by sorry

end FourierSchur.SKProgram

end
end
