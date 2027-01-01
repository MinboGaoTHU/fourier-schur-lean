import Reference.PulseCircuits.FlexMask
import Reference.PulseGeneration.RouteInsertRateDense
import Reference.TensorPowers.Rate
import Reference.ExteriorPowers.ExteriorDualWoven
import Reference.CollectiveSwaps.Seed

-- Exterior Sparse Ask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary uniform reversible extraction of the ordered requests
of one masked data word. The output has exactly the prefix layout
of the one-mode sorted directory. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed.Ask
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open DigitalPulse.Edge.Directory (prefixSize prefix_fast)
open DigitalPulse.Edge.Directory.Feed (ports entry initial ports_fast)
open DigitalPulse.Edge.Directory
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd)
open OriginalAlphabet.GroupFlat (buffer words get front state)
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (asks)
open PulseSparse (codeQ)
open NandCompiler (ket)
open scoped Classical
variable {K p : ℕ}

abbrev width (K p : ℕ) := GroupFlat.width (Feed.ports K p) (DigitalPulse.Edge.Directory.prefixSize K p) (Feed.fee K p)
def base (K p : ℕ) := Feed.ports K p + DigitalPulse.Edge.Directory.prefixSize K p
def rows (K p : ℕ) := Feed.collect (base K p) K p (entry p)
def output (K p : ℕ) :=
  buffer (base K p) (DigitalPulse.Edge.Directory.prefixSize K p) (interleave (p+1) (Feed.requests (base K p) p))

theorem valid (K p : ℕ) : Live (base K p) (Feed.fee K p) (rows K p) ∧
    Results (base K p) (DigitalPulse.Edge.Directory.prefixSize K p) (Feed.fee K p) (output K p) := by sorry

def circuit (K p : ℕ) : Circuit (width K p) :=
  GroupFlat.device (s:=Feed.ports K p) (n:=DigitalPulse.Edge.Directory.prefixSize K p) (valid K p).1 (valid K p).2 le_rfl

def tape (u : Initial p 0 K) (h : ℕ → Bool) : Bits (width K p) :=
  state (Feed.ports K p) (DigitalPulse.Edge.Directory.prefixSize K p) (Feed.fee K p) (words (initial u)) (fun _ => false) h

theorem run_tape (u : Initial p 0 K) :
    run (circuit K p) (ket (tape u (fun _ => false))) =
      ket (tape u (words (codeQ (asks u)))) := by sorry

theorem release_tape (u : Initial p 0 K) :
    run (dagger (circuit K p)) (ket (tape u (words (codeQ (asks u))))) =
      ket (tape u (fun _ => false)) := by sorry

theorem cost (K p : ℕ) : (circuit K p).length ≤ 12*(2+4*(p+1)*K)+(K*(p+1)+1) := by sorry

open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Flex (same_asks requested)
open PulseRoute (Source mask)
open PulseSparse (occupied request)
variable {k l : ℕ}

def masked (c : Frame p 0 K k) (d : Frame p 0 K l) (w : Bool)
    (u : Source p 0 k) (v : Source p 0 l) := if w then d.fill v else c.fill u

theorem occupied_eq (c : Frame p 0 K k) (d : Frame p 0 K l) (w : Bool)
    (u : Source p 0 k) (v : Source p 0 l) :
    occupied (asks (masked c d w u v)) = occupied (PulseSparse.requests K (w,u,v)) := by sorry

theorem mask_eq (c : Frame p 0 K k) (u v : Source p 0 k) (h : request K u = request K v) :
    mask u = mask v := by sorry

theorem masked_eq (c : Frame p 0 K k) (d : Frame p 0 K l) (w : Bool)
    (u u' : Source p 0 k) (v v' : Source p 0 l)
    (h : PulseSparse.requests K (w,u,v) = PulseSparse.requests K (w,u',v')) :
    asks (masked c d w u v) = asks (masked c d w u' v') := by sorry

theorem unwrite_changed (c : Frame p 0 K k) (d : Frame p 0 K l) (w : Bool)
    (u u' : Source p 0 k) (v v' : Source p 0 l)
    (h : PulseSparse.requests K (w,u,v) = PulseSparse.requests K (w,u',v')) :
    let A := masked c d w u v
    let B := masked c d w u' v'
    run (dagger (circuit K p)) (ket (tape B (words (codeQ (asks A))))) =
      ket (tape B (fun _ => false)) := by sorry

variable {D P : ℕ → ℕ}

theorem base_fast (hk : Fast D) (hp : Fast P) :
    Fast (fun z => base (D z) (P z)) := by sorry

theorem rows_fast (hk : Fast D) (hp : Fast P) :
    TableRows (fun z => rows (D z) (P z)) := by sorry

theorem output_fast (hk : Fast D) (hp : Fast P) :
    TableBits (fun z => output (D z) (P z)) := by sorry

theorem uniform (hk : Fast D) (hp : Fast P) :
    Uniform parameters (fun z => width (D z) (P z)) (fun z => circuit (D z) (P z)) := by sorry

end FourierSchur.ExteriorJoin.Indexed.Ask

end
end

-- Exterior Sparse Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Partition the actual two data words by replacing just the letters
of a selected group. All coefficients in each resulting block have
the same ordered request list, even for repeated group labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (groupOf request)
open PulseCompact (OutsideOnly insert inside outside mask mask_insert unpack_surjective)
open SiteWidth (Outside)
open HaarTail (groupCountWord)
open ExteriorTint.Local (letters in_group Clause Data takeL takeR clauseL clauseR)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l : ℕ}

abbrev LocalWord (j : ℕ) := Tableaux.Word j (1+1)

theorem size_insert (a : Fin (2^p)) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1)))
    (hx : OutsideOnly (letters 1 a) s x) (u : LocalWord s.card) :
    s.card = groupCountWord a (insert (letters 1 a) s x u) := by sorry

theorem same_request (K : ℕ) (a : Fin (2^p)) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1)))
    (u v : LocalWord s.card) :
    request K (insert (letters 1 a) s x u) = request K (insert (letters 1 a) s x v) := by sorry

theorem insert_injective (a : Fin (2^p)) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1))) :
    Function.Injective (insert (letters 1 a) s x) := by sorry

theorem select_word (K : ℕ) (w : Bool) (a : Fin (2^p)) (u : Digits p k) (v : Digits p l) :
    ∃ (j : ℕ) (T : Data k l (2^p) 1 j)
        (A : LocalWord j → Digits p k × Digits p l) (u₀ : LocalWord j),
      j = (if w then groupCountWord a v else groupCountWord a u) ∧
      Clause a w T ∧ Function.Injective A ∧ A u₀ = (u,v) ∧
      (∀ c, requests K w (A c).1 (A c).2 = requests K w u v) ∧
      (∀ φ c, T φ c = φ.val (A c)) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Unitary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each local column preserves its squared mass even when the data
are entangled with the other words and the exterior slots. This
identity precedes any filtration or occupancy restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open HaarPair (Joint first second read_first read_second first_left second_right)
open OriginalAlphabet (fullEntries fullHamiltonian)
open ExteriorHaar (W standardHamilton)
open ExteriorTint.Local (Fiber slice_phase)
open ExteriorFlow (phase)
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance 9000] HaarLoops.space_complete
variable {k l g r b : ℕ} {q w : Bool} {a : Fin g}

theorem first_product (x y : Joint k l b) :
    inner ℂ x y = ∑ t, Haar.ip (first t x) (first t y) := by sorry

theorem second_product (x y : Joint k l b) :
    inner ℂ x y = ∑ t, Haar.ip (second t x) (second t y) := by sorry

theorem full_entry_star (k l b : ℕ) (w : Bool) (i j : Fin b) :
    star (fullEntries k l b w i j) = fullEntries k l b w j i := by sorry

theorem full_self (k l b : ℕ) (d : Bool) :
    IsSelfAdjoint (fullHamiltonian k l b d) := by sorry

theorem fiber_norm (z : Fiber k l r q w a) (d : Bool) (t : ℝ) (x : W k l g r) :
    ‖Fiber.read z (phase (standardHamilton k l r d w q a) (-t) x)‖ =
      ‖Fiber.read z x‖ := by sorry

theorem fiber_sum (z : Fiber k l r q w a) (x : W k l g r) :
    ∑ s : Fiber.Payload z, ‖(x (Fiber.restore z s).1).val (Fiber.restore z s).2‖^2 =
      ‖Fiber.read z x‖^2 := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end
