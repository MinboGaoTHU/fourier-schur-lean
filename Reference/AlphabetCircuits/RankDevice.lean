import Reference.AlphabetCircuits.RankScan

-- Original Alphabet Rank Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A real reversible gate family for the sorted position and
group-length scan, using consecutive little-endian inputs and outputs. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RankScan
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

variable {A : ℕ → DataBank} {L M P I : ℕ → ℕ}

open NandCompiler (ket ZeroOn Frame)
def length (m p : ℕ) := p*m
def count (m : ℕ) := widthN m*m
def src (p : ℕ) := firstPort p 0
def dst (m p : ℕ) := outputPort m (widthN m) (length m p) (ports (length m p) m p (src p))
def width (m p : ℕ) := flatWidth (length m p) (count m) (fee m p)

theorem given (m p : ℕ) : Available (length m p) m p (src p) := by sorry

theorem result (m p : ℕ) : Results (length m p) (count m) (fee m p) (dst m p) := by sorry

def device (m p : ℕ) : Circuit (width m p) := emitFlat (live (given m p)) (result m p)

theorem charge (m p : ℕ) : count m+1 ≤ (device m p).length ∧
    (device m p).length ≤ 12*fee m p+(count m+1) := by sorry

theorem uniform (hm : Fast M) (hp : Fast P) :
    Generation.Uniform parameters (fun q => width (M q) (P q))
      (fun q => device (M q) (P q)) := by sorry

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent use of the same reversible rank scan on arbitrary superpositions
of masks and queries. Source wires and clean work bits survive unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RankScan
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open RoutingRecord (Word)
open PulseRoute (rank rank_start rank_step rank_perm widthN)
open scoped Classical
variable {p m n i : ℕ} {X : DataBank} {v : ℕ → Bool} {x : Fin m → Word p}

variable {A : ℕ → DataBank} {L M P I : ℕ → ℕ}

open NandCompiler (ket ZeroOn Frame)
def before (m p : ℕ) (s : Bits (width m p)) (i : ℕ) :=
  if h : i < length m p then
    s ((straightBank (length m p) (count m) (fee m p)).input ⟨i,h⟩) else false

def line (m p : ℕ) := flatOut (length m p) (count m) (fee m p)
def scratch (m p : ℕ) := flatTemp (length m p) (count m) (fee m p)
def bit (i : Fin m) (j : Fin (widthN m)) : Fin (count m+1) :=
  ⟨rowAddress (widthN m) i.val j.val,Nat.lt_succ_of_lt (rowAddress_lt i.isLt j.isLt)⟩

def Loads (s : Bits (width m p)) (x : Fin m → Word p) :=
  values (before m p s) (src p) x ∧ ZeroOn (scratch m p) s

def Gives (s y : Bits (width m p)) (x : Fin m → Word p) :=
  Frame (line m p) s y ∧ y (line m p (Fin.last _)) = s (line m p (Fin.last _)) ∧
    ∀ i j, y (line m p (bit i j)) =
      (s (line m p (bit i j)) ^^ (rank x i).val.testBit j.val)

theorem computes {s : Bits (width m p)} (hx : Loads s x) :
    ∃ y, run (device m p) (ket s) = ket y ∧ Gives s y x ∧
      run (dagger (device m p)) (ket y) = ket s := by sorry

theorem linear {I : Type*} [Fintype I] (x : I → Fin m → Word p) (s : I → Bits (width m p))
    (hx : ∀ i, Loads (s i) (x i)) :
    ∃ y : I → Bits (width m p), (∀ i, Gives (s i) (y i) (x i)) ∧ ∀ c : I → ℂ,
      run (device m p) (∑ i, c i • ket (s i)) = ∑ i, c i • ket (y i) ∧
      run (dagger (device m p)) (∑ i, c i • ket (y i)) = ∑ i, c i • ket (s i) := by sorry

end FourierSchur.OriginalAlphabet.RankScan

end
end
