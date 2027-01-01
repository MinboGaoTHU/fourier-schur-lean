import Reference.PulseCircuits.PhysicalGuard
import Reference.PulseGeneration.MatrixOutside

-- Pulse Slot Prepare Routes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary addresses for conditional seed exchange and for carrying the two seed copies past arbitrary spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

open EffectiveLibraryBinary (nat_eq nat_lt nat_sub)

def sw (b a j : ℕ) := if j = a+a then b else b+1+j

theorem sw_val (j : Fin (a+a+1)) : sw b a j.val = (routing b a (.inl j)).val := by sorry

theorem sw_fast (hb : Fast B) (ha : Fast A) :
    Fast (fun z : ℕ × ℕ => sw (B z.1) (A z.1) z.2) := by sorry

theorem swapper_uniform (hb : Fast B) (ha : Fast A) (hp : ∀ i, 0 < A i) :
    Uniform parameters (fun i => B i+1+(A i+A i)) (fun i => swapper (B i) (hp i)) := by sorry

theorem active_val (j : Fin (b+a)) : j.val = (active b a (.inl j)).val := by sorry

def extendAddr (n b : ℕ) (addr : ℕ → ℕ) (j : ℕ) :=
  if j < b then addr j else n+(j-b)

theorem extended_val (e : Layout n b m) (addr : ℕ → ℕ)
    (h : ∀ j : Fin b, addr j.val = (e (.inl j)).val) (j : Fin (b+a)) :
    extendAddr n b addr j.val = (QueryPhysical.wires e a (.inl j)).val := by sorry

theorem extended_fast (hn : Fast N) (hb : Fast B) {addr : ℕ → ℕ → ℕ}
    (h : Fast (fun z : ℕ × ℕ => addr z.1 z.2)) :
    Fast (fun z : ℕ × ℕ => extendAddr (N z.1) (B z.1) (addr z.1) z.2) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Switch TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single machine prints the doubly controlled letter and both seed exchanges from binary parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

theorem wired {R : ℕ → ℕ} {C : ∀ i, Circuit (B i+A i)}
    (hb : Fast B) (ha : Fast A) (hn : Fast N) (e : ∀ i, Layout (N i) (B i) (R i))
    (addr : ℕ → ℕ → ℕ) (h : Fast (fun z : ℕ × ℕ => addr z.1 z.2))
    (he : ∀ i j, addr i j.val = (e i (.inl j)).val)
    (hu : Uniform parameters (fun i => B i+A i) C) :
    Uniform parameters (fun i => N i+A i) (fun i => place (QueryPhysical.wires (e i) (A i)) (C i)) := by sorry

theorem central_uniform {C : ∀ i, Circuit (B i+A i)} (hb : Fast B) (ha : Fast A)
    (hu : Uniform parameters (fun i => B i+A i) C) :
    Uniform parameters (fun i => B i+1+(A i+A i)) (fun i => central (B i) (A i) (C i)) := by sorry

theorem toggle_uniform {C : ∀ i, Circuit (B i+A i)} (hb : Fast B) (ha : Fast A)
    (hp : ∀ i, 0 < A i) (hu : Uniform parameters (fun i => B i+A i) C) :
    Uniform parameters (fun i => B i+1+(A i+A i)) (fun i => toggle (B i) (hp i) (C i)) := by sorry

theorem seed_fast (hb : Fast B) (hn : Fast N) : Fast (fun i => seed (B i) (N i)) := by sorry

theorem seeds_uniform (hb : Fast B) (hn : Fast N) : Uniform parameters
    (fun i => seed (B i) (N i)) (fun i => Hot.seeds (N i) (library.choices (B i))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two words use one shared design distribution. Only right-hand sites are conjugated in the dual case. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

def row (b n : ℕ) (h : 0 < seed b n) (d : Bool) :=
  toggle (b+1) h (one b n d)

abbrev effort (b n : ℕ) := seed b n + seed b n

theorem row_count (h : 0 < seed b n) (d : Bool) :
    (row b n h d).length = 23*seed b n := by sorry

def sheet (K b n : ℕ) (h : 0 < seed b n) (d : Bool) :=
  sweep (dataWires K K (b+1)) (effort b n) (fun i => row b n h (onRight d i)) (Hot.siteOrder K K)

theorem sheet_count (K : ℕ) (h : 0 < seed b n) (d : Bool) :
    (sheet K b n h d).length = (K+K)*(23*seed b n) := by sorry

def payload (z : Hot.Word b n) (d : Bool) := plainLetter (oriented d (Hot.digitCircuit z))

def controlled (E : Site K K → Circuit (b+2)) (d : Bool) (z : Hot.Word b n) :=
  ∀ i, PulseSparsePlace.Controls (payload z (onRight d i)) (E i)

theorem sheet_action (K : ℕ) (h : 0 < seed b n) (d : Bool) :
    ∃ E : Hot.Word b n → Site K K → Circuit (b+2),
      (∀ z, controlled (E z) d z) ∧
      Branches (branchKey Hot.label) (sheet K b n h d)
        (fun z => run (Hot.batch (dataWires K K (b+1)) (E z) (Hot.siteOrder K K))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Lane
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact matrix entries for each occupied letter with the untouched high mask bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open BitCircuit (width code Encoding)
open BinaryQFT (number number_injective)
open VacuumGrid (number_rename number_letter)

theorem read_letter (e : 2^p*2^w = 2^(p+w)) (x : CharAt p w) :
    letterIndex e (code x ∘ low p w) = x := by sorry

theorem same_mask (x y : Bool) :
    (code x : Bits 1) = code y ↔ x = y := by sorry

theorem lane_entry {e : 2^p*2^w = 2^(p+w)} {d : Bool} {z : Hot.Word (p+w) n}
    {E : Circuit (p+w+2)} {C : Circuit (width (CharAt p w))}
    (he : PulseSparsePlace.Controls (payload z d) E)
    (hc : Variable.Letter (p:=p) (w:=w) C (digitChange e d z))
    (x y : Initial p w K) (i : Fin K) :
    run E (ket (lane x i)) (lane y i) =
      if y.1 i = x.1 i then
        if x.1 i then run C (ket (code (x.2 i))) (code (y.2 i))
        else ket (code (x.2 i)) (code (y.2 i))
      else 0 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Enumerate both words in physical order using a bounded binary site counter. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

open Hot (bankLayout)
open OriginalAlphabet.PulseAddress (fmod)
open SmallUniform (indexed)
variable {G : ℕ → ℕ} {hn : ∀ i, 0 < G i+G i} {hs : ∀ i, 0 < seed (B i) (N i)}

def pos (h : 0 < K+K) (j : ℕ) : Site K K :=
  finSumFinEquiv.symm ⟨j%(K+K),Nat.mod_lt j h⟩

theorem pos_value (h : 0 < K+K) (j : ℕ) :
    (finSumFinEquiv (pos h j)).val = j%(K+K) := by sorry

def piece (hn : ∀ i, 0 < G i+G i) (hs : ∀ i, 0 < seed (B i) (N i)) (D : ℕ → Bool)
    (i j : ℕ) :=
  let u := pos (hn i) j
  place (QueryPhysical.wires (bankLayout (dataWires (G i) (G i) (B i+1)) u)
    (effort (B i) (N i))) (row (B i) (N i) (hs i) (onRight (D i) u))

theorem listed (i : ℕ) :
    SmallUniform.rows (piece hn hs D) (fun i => G i+G i) i =
      sheet (G i) (B i) (N i) (hs i) (D i) := by sorry

theorem hand_fast (hn : ∀ i, 0 < G i+G i) (hg : Fast G) (hd : Fast D) :
    Fast (fun z : ℕ => onRight (D z.unpair.1) (pos (hn z.unpair.1) z.unpair.2)) := by sorry

theorem row_uniform (hb : Fast B) (hN : Fast N) (hs : ∀ i, 0 < seed (B i) (N i))
    (hd : Fast D) :
    Uniform parameters (fun i => B i+2+effort (B i) (N i))
      (fun i => row (B i) (N i) (hs i) (D i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The product over the occupied set equals the variable-length word action, including every inactive coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open BitCircuit (width code Encoding)
open GridTensorCore (read)
open HaarLoops (States)
variable {e : 2^p*2^w = 2^(p+w)} {d : Bool} {z : Hot.Word (p+w) n}

theorem line_entry {E : Fin K → Circuit (p+w+2)} {C : Circuit (width (CharAt p w))}
    {D : Circuit (width (Initial p w K))}
    (he : ∀ i, PulseSparsePlace.Controls (payload z d) (E i))
    (hc : Variable.Letter (p:=p) (w:=w) C (digitChange e d z))
    (hd : gated K (2*(2^p*2^w)) C D)
    (x y : Initial p w K) :
    (∏ i, run (E i) (ket (lane x i)) (lane y i)) = run D (ket (code x)) (code y) := by sorry

theorem pair_entry {E : Site K K → Circuit (p+w+2)}
    {C D : Circuit (width (CharAt p w))} {A B : Circuit (width (Initial p w K))}
    (he : controlled E d z)
    (hc : Variable.Letter (p:=p) (w:=w) C (digitChange e false z))
    (hd : Variable.Letter (p:=p) (w:=w) D (digitChange e d z))
    (ha : gated K (2*(2^p*2^w)) C A) (hb : gated K (2*(2^p*2^w)) D B)
    (x y : Pair p w K) :
    run (Hot.batch (dataWires K K (p+w+1)) E (Hot.siteOrder K K)) (ket (words x)) (words y) =
      run (both A B) (ket (code x)) (code y) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Whole TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Definition 2.1 for one shared label across both words, with both iteration counts read in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

open Hot (bankLayout)
open OriginalAlphabet.PulseAddress (fmod)
open SmallUniform (indexed)
variable {G : ℕ → ℕ} {hn : ∀ i, 0 < G i+G i} {hs : ∀ i, 0 < seed (B i) (N i)}

theorem effort_fast (hb : Fast B) (hN : Fast N) :
    Fast (fun i => effort (B i) (N i)) := by sorry

theorem piece_uniform (hg : Fast G) (hb : Fast B) (hN : Fast N) (hd : Fast D)
    (hn : ∀ i, 0 < G i+G i) (hs : ∀ i, 0 < seed (B i) (N i)) :
    Uniform parameters (fun z => dataSize (G z.unpair.1) (G z.unpair.1) (B z.unpair.1+1)+
      effort (B z.unpair.1) (N z.unpair.1)) (indexed (piece hn hs D)) := by sorry

theorem sheet_uniform (hg : Fast G) (hb : Fast B) (hN : Fast N) (hd : Fast D)
    (hn : ∀ i, 0 < G i) (hs : ∀ i, 0 < seed (B i) (N i)) :
    Uniform parameters (fun i => dataSize (G i) (G i) (B i+1)+effort (B i) (N i))
      (fun i => sheet (G i) (B i) (N i) (hs i) (D i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Transport
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unitary transport from the variable-length word encoding onto the ordered two-word register. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open BitCircuit (width code Encoding)
open GridTensorCore (read)
open HaarLoops (States)
variable {e : 2^p*2^w = 2^(p+w)} {d : Bool} {z : Hot.Word (p+w) n}

open PulseRoutePlace (transport transport_ket)

def ordered (K p w : ℕ) := (transport (wires K p w).symm).toLinearIsometry

theorem ordered_ket (x : Pair p w K) : ordered K p w (ket (code x)) = ket (words x) := by sorry

theorem arbitrary {E : Site K K → Circuit (p+w+2)}
    (he : controlled E d z)
    (A₀ : Frame p w K k) (A₁ : Frame p w K l) (v : States k l (2^p) (2^w))
    (e : 2^p*2^w = 2^(p+w)) :
    run (Hot.batch (dataWires K K (p+w+1)) E (Hot.siteOrder K K))
      (ordered K p w (registerPair A₀ A₁ v)) =
      ordered K p w (registerPair A₀ A₁ (HaarPair.basisChange k l d
        (PairLibrary.matrixCast e (run (Hot.digitCircuit z))) v)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Draw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Build a pair of seed registers in order. The first bank starts blank and returns blank on every sample. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open PulseCompact (beside)
open ShuffleLift (slot slot_ket slot_run)
open HaarFinalParam (bits cut_pos)
open PaddedPhysical (countPower)
open OriginalAlphabet.VacuumGrid (seedSize)
variable {L D : ℕ} {u : ℝ}

theorem seed_pos (hL : 240 ≤ L) (hu : 0 ≤ u) (D : ℕ) : 0 < seedSize L D u := by sorry

def double (C : Circuit a) := beside a C

theorem draw_sum [Fintype I] {C : Circuit a} {key : I → Bits a} {f : I → ℂ}
    (h : run C (ket (zeros a)) = ∑ i, f i • ket (key i)) :
    run (double C) (ket (zeros (a+a))) = ∑ i, f i • ket (branchKey key i) := by sorry

def design (K b n : ℕ) (h : 0 < seed b n) (d : Bool) :=
  beside (dataSize K K (b+1)) (double (Hot.seeds n (library.choices b))) ++ sheet K b n h d

theorem design_length (K : ℕ) (h : 0 < seed b n) (d : Bool) :
    (design K b n h d).length = seed b n + (K+K)*(23*seed b n) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end
