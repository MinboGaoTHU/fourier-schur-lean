import FourierSchur.AlphabetCircuits.RankScan

-- Original Alphabet Rank Device
section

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

theorem given (m p : ℕ) : Available (length m p) m p (src p) := by
  have h := (ports_ready m p 0).1
  rwa [firstFree,Nat.add_zero] at h

theorem result (m p : ℕ) : Results (length m p) (count m) (fee m p) (dst m p) :=
  outputPort_safe (legible (given m p)) (by unfold fee cost; omega)

def device (m p : ℕ) : Circuit (width m p) := emitFlat (live (given m p)) (result m p)

theorem charge (m p : ℕ) : count m+1 ≤ (device m p).length ∧
    (device m p).length ≤ 12*fee m p+(count m+1) := flat_cost _ _

theorem uniform (hm : Fast M) (hp : Fast P) :
    Generation.Uniform parameters (fun q => width (M q) (P q))
      (fun q => device (M q) (P q)) := by
  have h := TMPair.unpair.fst
  have hl := nprod hp hm
  have hv := nprod (width_fast hm) hm
  have hu := hm.comp h
  have he := hp.comp h
  have hs : BinaryBank (fun z : ℕ => src (P z.unpair.1)) :=
    fun {_} hi => firstPort_fast he (fast_const 0) hi
  exact flat_print (R:=fun q => tape (length (M q) (P q)) (M q) (P q) (src (P q)))
    (O:=fun q => dst (M q) (P q)) (l:=fun q => length (M q) (P q))
    (e:=fun q => count (M q)) (h:=fun q => fee (M q) (P q))
    hl hv (fee_fast hm hp)
    (tape_fast (hl.comp h) hu he hs TMPair.unpair.snd)
    (outputPort_fast hu (width_fast hu) (hl.comp h) (ports_fast (hl.comp h) hu he hs)
      (min_binary TMPair.unpair.snd (hv.comp h)))
    (fun q => live (given (M q) (P q))) (fun q => result (M q) (P q))

end FourierSchur.OriginalAlphabet.RankScan

end
end

-- Original Alphabet Rank Action
section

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
      run (dagger (device m p)) (ket y) = ket s := by
  obtain ⟨v,hv,he⟩ := SmallUniform.execute (live (given m p)) (before m p s)
  have h : values v (src p) x := by
    intro i j hj
    rw [hv _ (given m p _ i.isLt _ hj)]
    exact hx.1 i j hj
  have hr := read h he
  have h₀ : v (length m p) = false := by
    obtain ⟨hh,_⟩ := concat_run he
    exact (firstPair_run (concat_run hh).1).1
  have hi (i : Fin (length m p)) :
      s ((straightBank (length m p) (count m) (fee m p)).input i) = v i.val := by
    rw [hv _ i.isLt,before,dif_pos i.isLt]
  obtain ⟨y,hy,ho,hf⟩ := flat_run (live (given m p)) (result m p) s v hi hx.2 he
  refine ⟨y,hy,⟨hf,?_,?_⟩,?_⟩
  · erw [line,ho,Fin.val_last,dst,outputPort,if_neg (Nat.lt_irrefl (count m)),h₀,Bool.xor_false]
  · intro i j
    rw [line,ho,dst,bit,outputPort_result i.isLt j.isLt,hr i j.val j.isLt]
  · change run (device m p) (ket s) = ket y at hy
    erw [← hy,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem linear {I : Type*} [Fintype I] (x : I → Fin m → Word p) (s : I → Bits (width m p))
    (hx : ∀ i, Loads (s i) (x i)) :
    ∃ y : I → Bits (width m p), (∀ i, Gives (s i) (y i) (x i)) ∧ ∀ c : I → ℂ,
      run (device m p) (∑ i, c i • ket (s i)) = ∑ i, c i • ket (y i) ∧
      run (dagger (device m p)) (∑ i, c i • ket (y i)) = ∑ i, c i • ket (s i) := by
  choose y h₁ h₂ h₃ using fun i => computes (hx i)
  exact ⟨y,h₂,fun c => by simp only [map_sum,map_smul,h₁,h₃,and_self]⟩

end FourierSchur.OriginalAlphabet.RankScan

end
end
