import Reference.Recursion.RecursiveTransformFrontOrder
set_option Elab.async true

-- Small Uniform Chronology Alphabet Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The occupied alphabet is an exact sector label of the canonical Schur transform -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

def tableauSymbols (G : SSYT s d) : Word n d := G.val ∘ SchurCode.rowMajor s
def occupiedCells (G : SSYT s d) := LabelRank.letters (tableauSymbols G)
theorem symbols_agree (l : SchurLabel n d) :
    tableauSymbols l.2.1 = LabelConversion.symbols (LabelConversion.tableau l) := by sorry

theorem in_occupiedCells (G : SSYT s d) (c : Cell s) : G.val c ∈ occupiedCells G := by sorry

theorem letters_perm (x : Word n d) (σ : Perm n) :
    LabelRank.letters (x ∘ σ) = LabelRank.letters x := by sorry

theorem letters_cells (G : SSYT s d) :
    LabelRank.letters (letters G) = occupiedCells G := by sorry

theorem alphabet_support (P : SYT s) (h : CanonicalGT.amplitude G P x ≠ 0) :
    LabelRank.letters x = occupiedCells G := by sorry

theorem alphabet_zero (P : SYT s) (h : LabelRank.letters x ≠ occupiedCells G) :
    CanonicalGT.amplitude G P x = 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The occupied alphabet rank commutes with the positive coefficient system -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

def rankWithin (A : Finset (Fin d)) (z : Fin d) (hz : z ∈ A) : Fin A.card :=
  (A.orderIsoOfFin rfl).symm ⟨z,hz⟩

theorem unrankWithin (z : Fin d) (hz : z ∈ A) :
    A.orderEmbOfFin rfl (rankWithin A z hz) = z := by sorry

def restrictedWord (hx : ∀ i, x i ∈ A) : Word n A.card :=
  fun i => rankWithin A (x i) (hx i)

def restrictedGT (hG : ∀ c, G.val c ∈ A) : SSYT s A.card :=
  ⟨fun c => rankWithin A (G.val c) (hG c),
    fun a b hab => (A.orderIsoOfFin rfl).symm.monotone
      (show (⟨G.val a,hG a⟩ : A) ≤ ⟨G.val b,hG b⟩ from G.property.1 hab),
    fun a b hc hr => (A.orderIsoOfFin rfl).symm.strictMono
      (show (⟨G.val a,hG a⟩ : A) < ⟨G.val b,hG b⟩ from G.property.2 a b hc hr)⟩

theorem restore_word (hx : ∀ i, x i ∈ A) :
    (A.orderEmbOfFin rfl) ∘ restrictedWord hx = x := by sorry

theorem restore_GT (hG : ∀ c, G.val c ∈ A) :
    letterLift (A.orderEmbOfFin rfl).strictMono (restrictedGT hG) = G := by sorry

theorem strict_cast (h : m ≤ k) : StrictMono (Fin.castLE h) := by sorry

def rankedWord (x : Word n d) : Word n (min n d) :=
  Fin.castLE (LabelRank.card_le x) ∘ LabelRank.position x

def rankGT (G : SSYT s d) : SSYT s (min n d) :=
  letterLift (strict_cast (LabelRank.card_le (tableauSymbols G))) (restrictedGT (in_occupiedCells G))

def rankLabel (l : SchurLabel n d) : SchurLabel n (min n d) :=
  ⟨l.1,rankGT l.2.1,l.2.2⟩

theorem rankGT_symbols (G : SSYT s d) :
    tableauSymbols (rankGT G) = rankedWord (tableauSymbols G) := by sorry

theorem same_sector_word (he : LabelRank.letters x = A) (hA : A.card ≤ min n d)
    (hx : ∀ i, x i ∈ A) :
    rankedWord x = Fin.castLE hA ∘ restrictedWord hx := by sorry

theorem amplitude_compressed (P : SYT s) (he : LabelRank.letters x = occupiedCells G) :
    CanonicalGT.amplitude (rankGT G) P (rankedWord x) = CanonicalGT.amplitude G P x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Ranked input and output encodings retain the register of occupied letters -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

abbrev Occupation (n d : ℕ) :=
  Fin (min n d) → Bool × RoutingRecord.Word (Nat.clog 2 d)

def wordPacket (x : Word n d) : Occupation n d × Word n (min n d) :=
  (LabelRank.alphabet x,rankedWord x)

def labelPacket (l : SchurLabel n d) : Occupation n d × SchurLabel n (min n d) :=
  (LabelRank.alphabet (tableauSymbols l.2.1),rankLabel l)

theorem packet_spec (x : Word n d) (i : Fin n) :
    ((wordPacket x).1 ((wordPacket x).2 i)).1 = true ∧
      ((wordPacket x).1 ((wordPacket x).2 i)).2.val = (x i).val := by sorry

theorem wordPacket_injective : Function.Injective (@wordPacket n d) := by sorry

theorem decodeCellPacket {H : SSYT s d}
    (ha : LabelRank.alphabet (tableauSymbols G) = LabelRank.alphabet (tableauSymbols H))
    (hg : rankGT G = rankGT H) : G = H := by sorry

theorem labelPacket_injective : Function.Injective (@labelPacket n d) := by sorry

theorem alphabet_eq_of_support {y : Word n d} (he : LabelRank.letters x = LabelRank.letters y) :
    LabelRank.alphabet x = LabelRank.alphabet y := by sorry

theorem support_of_subpacket {y : Word n d} (he : LabelRank.alphabet x = LabelRank.alphabet y) :
    LabelRank.letters x ⊆ LabelRank.letters y := by sorry

theorem alphabet_eq_iff {y : Word n d} :
    LabelRank.alphabet x = LabelRank.alphabet y ↔ LabelRank.letters x = LabelRank.letters y := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packet Isometry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact isometric bookkeeping including amplitudes at invalid packets -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y]

def pktPush (f : X → Y) (v : X → ℂ) (y : Y) : ℂ :=
  ∑ x, if f x = y then v x else 0

def pktMass (v : X → ℂ) : ℝ := ∑ x, Complex.normSq (v x)

theorem pktPush_at {f : X → Y} (hf : Function.Injective f) (v : X → ℂ) (x : X) :
    pktPush f v (f x) = v x := by sorry

theorem pktPush_absent {f : X → Y} (v : X → ℂ) {y : Y}
    (hy : y ∉ Finset.univ.image f) : pktPush f v y = 0 := by sorry

theorem pktPush_mass {f : X → Y} (hf : Function.Injective f) (v : X → ℂ) :
    pktMass (pktPush f v) = pktMass v := by sorry

theorem pktPush_unique {f : X → Y} (hf : Function.Injective f)
    {v : X → ℂ} {w : Y → ℂ} (hm : pktMass w = pktMass v)
    (ha : ∀ x, w (f x) = v x) :
    w = pktPush f v := by sorry

theorem pktMass_schur {d : ℕ} (v : Tableaux.Word n d → ℂ) :
    pktMass (Canonical.transform v) = pktMass v := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent compression through a single smaller-alphabet Schur transform -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

theorem packet_sum {X Y Z : Type} [Fintype X] [Fintype Z]
    (f : X → Y × Z) (v : X → ℂ) (a : Y) (w : Z → ℂ) :
    (∑ z, w z * pktPush f v (a,z)) =
      ∑ x, if (f x).1 = a then w (f x).2 * v x else 0 := by sorry

def packetSchur {B : Type} (v : B × Word n d → ℂ) (p : B × SchurLabel n d) :=
  Canonical.transform (fun x => v (p.1,x)) p.2

theorem packetSchur_mass {B : Type} [Fintype B] (v : B × Word n d → ℂ) :
    pktMass (packetSchur v) = pktMass v := by sorry

theorem packetSchur_entry (v : Word n d → ℂ) (l : SchurLabel n d) :
    packetSchur (pktPush wordPacket v) (labelPacket l) = Canonical.transform v l := by sorry

theorem coherent_alphabet_compression (v : Word n d → ℂ) :
    packetSchur (pktPush wordPacket v) = pktPush labelPacket (Canonical.transform v) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Resize
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible rank width changes with a total decoder for unused binary words -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

def sliceRank (n d : ℕ) (x : Index n) : RoutingRecord.Word (Nat.clog 2 (min n d)) :=
  ⟨x.val % _,Nat.mod_lt _ (by positivity)⟩

def extendRank (n d : ℕ) (x : Fin (min n d)) : Index n :=
  ⟨x.val,(x.isLt.trans_le (min_le_left _ _)).trans (LabelConversion.fits n)⟩

theorem sliceRank_cost (n d : ℕ) : HasCost (sliceRank n d) 0 := by sorry

theorem extendRank_cost (n d : ℕ) : HasCost (extendRank n d) (digits n*2) := by sorry

def rankDecoder (h : 0 < min n d) (x : Index n) :=
  LabelRankBits.narrow h (sliceRank n d x)

theorem rankDecoder_cost (h : 0 < min n d) :
    HasCost (rankDecoder h) (7*digits n+9) := by sorry

theorem rankDecoder_correct (h : 0 < min n d) (y : Word n d) (i : Fin n) :
    rankDecoder h (LabelRank.rank y i) = rankedWord y i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Padded binary input routed to occupied records and true min(n,d)-ary letters -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)
abbrev Ledger (n d : ℕ) := Packed (min n d) (AlphabetEntry d)

def rankReady (x : Word n d) : Ledger n d × Word n (min n d) :=
  (⟨(wordPacket x).1⟩,(wordPacket x).2)

def rankForwardCost (n d : ℕ) := 2*LabelRank.budget n d + n*(7*digits n+9)
def rankReverseCost (n d : ℕ) := LabelRank.budget n d + n*(digits n*2)

theorem rankForward (hn : 2≤n) (hd : 2≤d) :
    From (fun x : Word n d => x) rankReady (rankForwardCost n d) := by sorry

theorem rankReverse (hn : 2≤n) (hd : 2≤d) :
    From rankReady (fun x : Word n d => x) (rankReverseCost n d) := by sorry

def digitInput (x : Word n d) : Packed n (Fin d) := ⟨x⟩

def digitCompressed (x : Word n d) : Ledger n d × Packed n (Fin (min n d)) :=
  ((rankReady x).1,digitInput (rankedWord x))

theorem digits_forward (hn : 2≤n) (hd : 2≤d) :
    From (@digitInput n d) digitCompressed (rankForwardCost n d) := by sorry

theorem digits_reverse (hn : 2≤n) (hd : 2≤d) :
    From (@digitCompressed n d) digitInput (rankReverseCost n d) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Label Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Routing the compact output and leaving both cell lists in their original order -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

def rawLabel (l : SchurLabel n d) := raw (tableau l)
def addresses (l : SchurLabel n d) (i : Fin n) := (rawLabel l i).1
def splitLabel (l : SchurLabel n d) := (addresses l,tableauSymbols l.2.1,LabelConversion.standard l)

theorem splitLabel_cost (n d : ℕ) : From (@fullInput n d) splitLabel 0 := by sorry

theorem fuseLabel_cost (n d : ℕ) : From (@splitLabel n d) fullInput 0 := by sorry

def labelCompressed (l : SchurLabel n d) :=
  ((rankReady (tableauSymbols l.2.1)).1,fullInput (rankLabel l))

theorem labels_forward (hn : 2≤n) (hd : 2≤d) :
    From (@fullInput n d) labelCompressed (2*rankForwardCost n d) := by sorry

theorem labels_reverse (hn : 2≤n) (hd : 2≤d) :
    From (@labelCompressed n d) fullInput (rankReverseCost n d) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Padding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lifting the reversible packet conversions to the exact leading-wire encodings -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

def ledgerBits (a : Occupation n d) : Bits (width (Ledger n d)) := code (Packed.mk a)

def physicalWord (x : Word n d) :=
  join (ledgerBits (wordPacket x).1) (input (wordPacket x).2)

def physicalLabel (l : SchurLabel n d) :=
  join (ledgerBits (labelPacket l).1) (output (labelPacket l).2)

theorem digitPad (x : Word n d) :
    ReachPad (SchurCode.word_fits n d) (ket (code (digitInput x))) = ket (input x) := by sorry

theorem digitReach (n d : ℕ) :
    Reach (fun x : Word n d => ket (code (digitInput x)))
      (fun x => ket (input x)) (wires n d) := by sorry

theorem compressedDigits_code (x : Word n d) :
    code (digitCompressed x) =
      join (ledgerBits (wordPacket x).1) (code (digitInput (wordPacket x).2)) := by sorry

theorem compressedLabels_code (l : SchurLabel n d) :
    code (labelCompressed l) = physicalLabel l := by sorry

abbrev ledgerEntryCost (n d : ℕ) :=
  wires n d + (192*(rankForwardCost n d+rankReverseCost n d) +
    3*(width (Packed n (Fin d))+width (Ledger n d × Packed n (Fin (min n d))))) +
      wires n (min n d)

abbrev ledgerExitCost (n d : ℕ) :=
  192*(2*rankForwardCost n d+rankReverseCost n d) +
    3*(wires n d + (width (Ledger n d)+wires n (min n d)))

theorem packetWordReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun x : Word n d => ket (input x)) (fun x => ket (physicalWord x))
      (ledgerEntryCost n d) := by sorry

theorem packetLabelReach (hn : 2≤n) (hd : 2≤d) :
    Reach (fun l : SchurLabel n d => ket (output l)) (fun l => ket (physicalLabel l))
      (ledgerExitCost n d) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical columns of the canonical positive Schur basis change -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

def packetAmp (x : Word n d) (l : SchurLabel n d) : ℂ :=
  CanonicalGT.amplitude l.2.1 l.2.2 x

def columnSchur (x : Word n d) : Space (wires n d) :=
  ∑ l, packetAmp x l • ket (output l)

theorem packet_superposed (v : Word n d → ℂ) :
    (∑ x, v x • columnSchur x) = load (SchurCode.code n d).output (Canonical.transform v) := by sorry

theorem packet_source (v : Word n d → ℂ) :
    (∑ x, v x • ket (input x)) = load (SchurCode.code n d).input v := by sorry

theorem packet_source_norm (v : Word n d → ℂ) :
    ‖∑ x, v x • ket (input x)‖^2 = ∑ x, ‖v x‖^2 := by sorry

theorem packet_column_norm (v : Word n d → ℂ) :
    ‖∑ x, v x • columnSchur x‖^2 = ∑ x, ‖v x‖^2 := by sorry

theorem packet_valid (v : Word n d → ℂ) :
    (schur Main.data n d).valid (∑ x, v x • ket (input x)) (∑ x, v x • columnSchur x) := by sorry

theorem packet_move (h : (schur Main.data n d).has g δ) :
    Move (fun x : Word n d => ket (input x)) columnSchur g δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The smaller Schur transform on each physical compressed basis vector -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

def singletonCoeff {X : Type} (x y : X) : ℂ := if x = y then 1 else 0

theorem pktPush_singleton {X Y : Type} [Fintype X] (f : X → Y) (x : X) :
    pktPush f (singletonCoeff x) = singletonCoeff (f x) := by sorry

theorem transform_singleton (x : Word n d) :
    Canonical.transform (singletonCoeff x) = packetAmp x := by sorry

theorem compressed_singleton (x : Word n d)
    (p : Occupation n d × SchurLabel n (min n d)) :
    pktPush labelPacket (packetAmp x) p =
      if (wordPacket x).1 = p.1 then packetAmp (wordPacket x).2 p.2 else 0 := by sorry

theorem pktPush_sum {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y) (v : X → ℂ) (w : Y → Space m) :
    (∑ y, pktPush f v y • w y) = ∑ x, v x • w (f x) := by sorry

theorem packet_basis_action (x : Word n d) :
    (∑ l, packetAmp x l • ket (physicalLabel l)) =
      RectShift.front (ledgerBits (wordPacket x).1) (columnSchur (wordPacket x).2) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single smaller Schur circuit between the two reversible packet routes -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

theorem packet_valid_expand {v w : Space (wires n d)}
    (h : (schur Main.data n d).valid v w) :
    ∃ a : Word n d → ℂ, v = ∑ x, a x • ket (input x) ∧ w = ∑ x, a x • columnSchur x := by sorry

theorem packet_both (h : Move (fun x : Word n d => ket (input x)) columnSchur g δ) :
    (schur Main.data n d).both g δ := by sorry

theorem packet_operation (hd : 0≤δ) (h : (schur Main.data n (min n d)).has g δ) :
    Move (fun x : Word n d => ket (physicalWord x))
      (fun x => ∑ l, packetAmp x l • ket (physicalLabel l)) g δ := by sorry

theorem packet_lift (hn : 2≤n) (hd : 2≤d) (he : 0≤δ)
    (h : (schur Main.data n (min n d)).has g δ) :
    (schur Main.data n d).both (↑(ledgerEntryCost n d)+g+↑(ledgerExitCost n d)) δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear occupied-alphabet gate and scratch overhead independent of the row cutoff -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

def packetVolume (n d : ℕ) := n * Nat.clog 2 d * (digits n)^4
def packetCharge (n d : ℕ) := 400000000000 * packetVolume n d

theorem ledgerWidth (n d : ℕ) :
    width (Ledger n d) = min n d*(1+Nat.clog 2 d) := by sorry

theorem packet_counts (hn : 2≤n) (hd : 2≤d) :
    n * Nat.clog 2 d ≤ packetVolume n d ∧ n * digits n ≤ packetVolume n d ∧
      n ≤ packetVolume n d := by sorry

theorem packet_hardware (hn : 2≤n) (hd : 2≤d) :
    wires n d ≤ 5*packetVolume n d ∧ wires n (min n d) ≤ 5*packetVolume n d ∧
      width (Ledger n d) ≤ 2*packetVolume n d ∧
      width (Packed n (Fin d)) + width (Ledger n d × Packed n (Fin (min n d))) ≤
        4*packetVolume n d := by sorry

theorem packet_cost (hn : 2≤n) (hd : 2≤d) :
    ledgerEntryCost n d + ledgerExitCost n d ≤ packetCharge n d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single bound for rank compression, restoration and both native label conversions -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

variable {ε β K L : ℝ}

def packetBenchmark (n d : ℕ) : ℝ := (n:ℝ)^2 * Real.sqrt n + n * Nat.clog 2 d

theorem packet_overheads (hn : 2≤n) (hd : 2≤d) :
    ledgerEntryCost n d + ledgerExitCost n d + comparisonOrder n d ≤
      100000000000000 * (n^2+n*Nat.clog 2 d) * (digits n)^4 := by sorry

theorem packet_digits (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) :
    (digits n:ℝ) ≤ 4 * Real.log (n/ε) := by sorry

theorem packet_benchmark_bound (hn : 2≤n) (d : ℕ) :
    (n:ℝ)^2 + n * Nat.clog 2 d ≤ packetBenchmark n d := by sorry

theorem packet_overhead_rate (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10) :
    (ledgerEntryCost n d:ℝ)+ledgerExitCost n d+comparisonOrder n d ≤
      25600000000000000 * packetBenchmark n d * Real.log (n/ε)^4 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Alphabet Comparison
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform-in-d gate bound for full Schur via actual compression and the RRZ block -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (SYT Shape Cell SSYT SchurLabel Perm Word sorted letters Refines stabilizer coset)
variable {d D r : ℕ} {s : Shape n} {e : Fin d → Fin D}

variable {A : Finset (Fin d)} {G : SSYT s d} {x : Word n d}

open LabelConversion (digits Index Packed)
open BitCircuit (HasCost code width Encoding)
open RoutingCircuit (From)

open LabelConversion (AlphabetEntry pack_cost_zero unpack_cost_zero fullInput cellInput tableau raw)
open NandCompiler (ket join)

open RectShift (front Move)
open SchurCode (wires input output)

open GateBounds (schur load)
variable {δ g : ℝ}

variable {ε β K L : ℝ}

theorem packet_combined_rate (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10)
    (hK : 0<K) (p : ℕ) :
    (ledgerEntryCost n d:ℝ) + K*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^p +
      ledgerExitCost n d + comparisonOrder n d ≤
      (K+25600000000000000) * packetBenchmark n d * Real.log (n/ε)^(p+4) := by sorry

theorem all_alphabets_schur :
    ∃ K : ℝ, 0<K ∧ ∃ p : ℕ, ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n) (hd : 2≤d),
      0<ε → ε≤1/10 →
      (schur Main.data n d).both (K*packetBenchmark n d*Real.log (n/ε)^p) (ε/2) ∧
        OccupiedBound hn hd (K*packetBenchmark n d*Real.log (n/ε)^p) ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Restore Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact inverse stable routing by a second generated sort on the original indices -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

def WordBank (v : ℕ → Bool) {m w : ℕ} (A : DataBank) (y : Fin m → Word w) :=
  ∀ i : Fin m, Encodes v w (A i.val) (y i).val

theorem shrink_bank (h : Available n m w A) (hw : t ≤ w) : Available n m t A := by sorry

theorem lift_bank (h : Available n m w A) (hn : n ≤ t) : Available t m w A := by sorry

theorem stable_ranges (h : Available n m (packedSize a b m+1) A) :
    Available n m b A ∧ Available n m (bits (m+1)) (placeBank b A) ∧
      Available n m a (keyBank b m A) := by sorry

def restoreInput (σ : Equiv.Perm (Fin m)) (y : Fin m → Word w) :
    RoutingRecord.Data (bits (m+1)) w m :=
  fun i => (⟨(σ i).val,(σ i).isLt.trans_le
    ((Nat.le_succ m).trans (Nat.le_pow_clog (by decide) _))⟩,y i)

theorem sorted_inverse {y : Fin m → Word w} {τ : Equiv.Perm (Fin m)}
    (h : ∀ i j, i≤j → (restoreInput σ y (τ i)).1 ≤ (restoreInput σ y (τ j)).1) (i : Fin m) :
    τ i = σ.symm i := by sorry

theorem restore_action (hs : StableValues v x σ A) (hσ : SortedBy x σ)
    {y : ℕ → Word w} (hy : ∀ i : Fin m, Encodes v w (B i.val) (y i.val).val)
    (h : Runs n (stableCost m (bits (m+1)) w)
      (stableRows n m (bits (m+1)) w (placeBank b A) B) v) :
    WordBank v (stableBank n m (bits (m+1)) w (placeBank b A) B)
      (RestoreRouting.restore x y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Rank Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Prefix scan of strict increases on a sorted array of arbitrary-width letters -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

def tallySpan (a w : ℕ) := 1+7*a + (incrementCost w+4*w)
def tallyBase (n a w i : ℕ) := n+2+tallySpan a w*i
def tallyNext (n a w i : ℕ) := tallyBase n a w i+(1+7*a)
def tallyMove (n a w i : ℕ) := tallyNext n a w i+incrementCost w
def tallyBank (n a w i : ℕ) :=
  if i=0 then fixedWord n 0 else moved (tallyMove n a w (i-1))
def tallyBody (n a w : ℕ) (A : DataBank) (i : ℕ) :=
  concatAt (1+7*a) (compareRows (tallyBase n a w i) (A i) (A (i+1)))
    (concatAt (incrementCost w) (incrementRows (tallyNext n a w i) (tallyBank n a w i))
       (moveRows (tallyMove n a w i) (tallyBase n a w i+7*a)
         (incrementAddr (tallyNext n a w i)) (tallyBank n a w i)))
def tallyCost (m a w : ℕ) := 2+tallySpan a w*(m-1)
def tallyRows (n a w : ℕ) (A : DataBank) :=
  concatAt 2 firstPair (tile (tallySpan a w) (tallyBody n a w A))

theorem tally_step (n a w i : ℕ) : tallyBase n a w (i+1) = tallyMove n a w i + 4*w := by sorry

theorem tally_available (n a w i : ℕ) : Accepts (tallyBase n a w i) w (tallyBank n a w i) := by sorry

theorem tally_before (n m a w : ℕ) :
    Available (n+tallyCost m a w) m w (tallyBank n a w) := by sorry

theorem tally_safe (h : Available n m a A) (w : ℕ) :
    Live n (tallyCost m a w) (tallyRows n a w A) := by sorry

theorem tally_result {r : Fin m → Word w} {y : Fin m → Word a}
    (hs : WordBank v A y)
    (h₀ : ∀ i : Fin m, i.val=0 → (r i).val=0)
    (hr : ∀ i j : Fin m, i.val+1=j.val →
      (r j).val=(r i).val+if y i<y j then 1 else 0)
    (h : Runs n (tallyCost m a w) (tallyRows n a w A) v) :
    WordBank v (tallyBank n a w) r := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Rank Bank TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary printing all strict increase counters and their original-order slots -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

theorem tallySpan_fast (he : Fast e) (hd : Fast d) :
    Fast (fun q => tallySpan (e q) (d q)) := by sorry

theorem tallyBase_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => tallyBase (l q) (e q) (d q) (f q)) := by sorry

theorem tallyNext_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => tallyNext (l q) (e q) (d q) (f q)) := by sorry

theorem tallyMove_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => tallyMove (l q) (e q) (d q) (f q)) := by sorry

theorem tallyBank_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => tallyBank (l q) (e q) (d q)) := by sorry

theorem tallyBody_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hS : BinaryBank S)
    (hf : Fast f) :
    TableRows (fun q => tallyBody (l q) (e q) (d q) (S q) (f q)) := by sorry

theorem tallyRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hS : BinaryBank S) :
    TableRows (fun q => tallyRows (l q) (e q) (d q) (S q)) := by sorry

theorem tallyCost_fast (hf : Fast f) (he : Fast e) (hd : Fast d) :
    Fast (fun q => tallyCost (f q) (e q) (d q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Letter Ranks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A generated rank network on all input letters with original-order output -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

def innerRankSize (m a : ℕ) := stableCost m a 0 + tallyCost m a (bits (m+1))
def letterRankSize (m a : ℕ) := innerRankSize m a + stableCost m (bits (m+1)) (bits (m+1))
def rankSortBank (n m a : ℕ) (X : DataBank) := stableBank n m a 0 X X
def letterRankRows (n m a : ℕ) (X : DataBank) :=
  let w := bits (m+1)
  let M := rankSortBank n m a X
  concatAt (innerRankSize m a)
    (concatAt (stableCost m a 0) (stableRows n m a 0 X X)
      (tallyRows (n+stableCost m a 0) a w (keyBank 0 m M)))
    (stableRows (n+innerRankSize m a) m w w (placeBank 0 M)
      (tallyBank (n+stableCost m a 0) a w))
def letterRankBank (n m a : ℕ) (X : DataBank) :=
  let w := bits (m+1)
  stableBank (n+innerRankSize m a) m w w (placeBank 0 (rankSortBank n m a X))
    (tallyBank (n+stableCost m a 0) a w)

theorem letterRank_init (hx : Available n m a X) : ReadyRows n a 0 m X X := by sorry

theorem letterRank_mid (hx : Available n m a X) :
    ReadyRows (n+innerRankSize m a) (bits (m+1)) (bits (m+1)) m
      (placeBank 0 (rankSortBank n m a X))
      (tallyBank (n+stableCost m a 0) a (bits (m+1))) := by sorry

theorem letterRank_safe (hx : Available n m a X) :
    Live n (letterRankSize m a) (letterRankRows n m a X) := by sorry

theorem letterRank_before (hx : Available n m a X) :
    Available (n+letterRankSize m a) m (bits (m+1)) (letterRankBank n m a X) := by sorry

theorem restore_index {r : Fin m → Word w} (hs : StableValues v x σ A)
    (hy : ∀ i : Fin m, Encodes v w (B i.val) (r (σ i)).val)
    (h : Runs n (stableCost m (bits (m+1)) w)
      (stableRows n m (bits (m+1)) w (placeBank b A) B) v) :
    WordBank v (stableBank n m (bits (m+1)) w (placeBank b A) B) r := by sorry

theorem letterRank_action {D : ℕ} {y : Tableaux.Word m D}
    (hx : ∀ i : Fin m, Encodes v (bits D) (X i.val) (y i).val)
    (h : Runs n (letterRankSize m (bits D)) (letterRankRows n m (bits D) X) v) :
    WordBank v (letterRankBank n m (bits D) X) (LabelRank.rank y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Letter Ranks TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Output-sensitive generation of both large alphabet sorts and the rank scan -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

theorem innerRankSize_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => innerRankSize (f q) (e q)) := by sorry

theorem letterRankSize_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => letterRankSize (f q) (e q)) := by sorry

theorem rankSortBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hS : BinaryBank S) :
    BinaryBank (fun q => rankSortBank (l q) (f q) (e q) (S q)) := by sorry

theorem letterRankBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hS : BinaryBank S) :
    BinaryBank (fun q => letterRankBank (l q) (f q) (e q) (S q)) := by sorry

theorem letterRankRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hS : BinaryBank S) :
    TableRows (fun q => letterRankRows (l q) (f q) (e q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A generated sorted join with different address and data widths for the GT arrays -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

def ledgerPayload (n m : ℕ) (Y : DataBank) := mixBanks m Y (fun _ => fixedWord n 0)
def ledgerJoinSize (m k a b : ℕ) := 2 + answerCost (m+k) a b
def ledgerJoinRows (n m k a b : ℕ) (X Y A : DataBank) :=
  concatAt 2 firstPair
    (answerRows (n+2) (m+k) a b (mixKeys n m X A) (ledgerPayload n m Y))
def ledgerJoinFlag (n m k a b i : ℕ) := answerAddr (n+2) (m+k) a b (m+i)
def ledgerJoinBank (n m k a b : ℕ) (X Y A : DataBank) (i : ℕ) :=
  historyBank (n+2) (m+k) a b (mixKeys n m X A) (ledgerPayload n m Y) (m+i)

theorem ledgerJoin_ready (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    ReadyRows (n+2) (a+1) b (m+k) (mixKeys n m X A) (ledgerPayload n m Y) := by sorry

theorem ledgerJoin_read (hp : RecordInputs v p X Y) (hq : WordBank v A q)
    (hz : FixedPair v n) :
    RecordInputs v (LabelConversion.tagged p q) (mixKeys n m X A) (ledgerPayload n m Y) := by sorry

theorem ledgerJoin_safe (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Live n (ledgerJoinSize m k a b) (ledgerJoinRows n m k a b X Y A) := by sorry

theorem ledgerJoin_before (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Accepts (n+ledgerJoinSize m k a b) k (ledgerJoinFlag n m k a b) ∧
    Available (n+ledgerJoinSize m k a b) k b (ledgerJoinBank n m k a b X Y A) := by sorry

theorem ledgerJoin_action (hp : RecordInputs v p X Y) (hq : WordBank v A q)
    (h : Runs n (ledgerJoinSize m k a b) (ledgerJoinRows n m k a b X Y A) v) :
    WordBank v (ledgerJoinBank n m k a b X Y A) (LabelConversion.lookup p q) ∧
    ∀ i : Fin k, v (ledgerJoinFlag n m k a b i.val) =
      (LabelRankJoin.lookup (p,q) i).1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact-match payloads including invalid zero rows of the occupied-letter ledger -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

def keepBank (n b i : ℕ) := moved (n+4*b*i)
def keepRows (n z b : ℕ) (F : ℕ → ℕ) (A : DataBank) :=
  tile (4*b) (fun i => moveRows (n+4*b*i) (F i) (A i) (fixedWord z 0))

theorem keep_safe {F : ℕ → ℕ} (hz : z+2 ≤ n) (hf : Accepts n k F) (ha : Available n k b A) :
    Live n (4*b*k) (keepRows n z b F A) := by sorry

theorem keep_before (n b k : ℕ) :
    Available (n+4*b*k) k b (keepBank n b) := by sorry

def ledgerExactSize (m k a b : ℕ) := ledgerJoinSize m k a b + 4*b*k
def ledgerExactRows (n m k a b : ℕ) (X Y A : DataBank) :=
  concatAt (ledgerJoinSize m k a b) (ledgerJoinRows n m k a b X Y A)
    (keepRows (n+ledgerJoinSize m k a b) n b
      (ledgerJoinFlag n m k a b) (ledgerJoinBank n m k a b X Y A))
def ledgerExactBank (n m k a b : ℕ) := keepBank (n+ledgerJoinSize m k a b) b

theorem ledgerExact_safe (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Live n (ledgerExactSize m k a b) (ledgerExactRows n m k a b X Y A) := by sorry

theorem ledgerExact_before (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Accepts (n+ledgerExactSize m k a b) k (ledgerJoinFlag n m k a b) ∧
      Available (n+ledgerExactSize m k a b) k b (ledgerExactBank n m k a b) := by sorry

theorem ledgerExact_action (hp : RecordInputs v p X Y) (hq : WordBank v A q)
    (h : Runs n (ledgerExactSize m k a b) (ledgerExactRows n m k a b X Y A) v) :
    ∀ i : Fin k, v (ledgerJoinFlag n m k a b i.val) = (LabelRankJoin.lookup (p,q) i).1 ∧
      Encodes v b (ledgerExactBank n m k a b i.val) (LabelRankJoin.lookup (p,q) i).2.val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Join TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary gate access to variable-width predecessor and exact joins -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

theorem ledgerPayload_fast (hl : Fast l) (hf : Fast f) (hT : BinaryBank T) :
    BinaryBank (fun q => ledgerPayload (l q) (f q) (T q)) := by sorry

theorem ledgerJoinSize_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d) :
    Fast (fun q => ledgerJoinSize (f q) (g q) (e q) (d q)) := by sorry

theorem ledgerJoinRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableRows (fun q => ledgerJoinRows (l q) (f q) (g q) (e q) (d q) (S q) (T q) (R q)) := by sorry

theorem ledgerJoinFlag_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d) :
    TableBits (fun q => ledgerJoinFlag (l q) (f q) (g q) (e q) (d q)) := by sorry

theorem ledgerJoinBank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    BinaryBank (fun q => ledgerJoinBank (l q) (f q) (g q) (e q) (d q) (S q) (T q) (R q)) := by sorry

theorem keepRows_fast {F : ℕ → ℕ → ℕ} (hl : Fast l) (hr : Fast r) (hd : Fast d)
    (hF : TableBits F) (hS : BinaryBank S) :
    TableRows (fun q => keepRows (l q) (r q) (d q) (F q) (S q)) := by sorry

theorem ledgerExactSize_fast (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d) :
    Fast (fun q => ledgerExactSize (f q) (g q) (e q) (d q)) := by sorry

theorem ledgerExactRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableRows (fun q => ledgerExactRows (l q) (f q) (g q) (e q) (d q) (S q) (T q) (R q)) := by sorry

theorem ledgerExactBank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hd : Fast d) :
    BinaryBank (fun q => ledgerExactBank (l q) (f q) (g q) (e q) (d q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Gather
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gathering a sorted occupied-letter ledger and attaching the ranks of every cell -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}
def storesLetters (v : ℕ → Bool) (X : DataBank) (y : Tableaux.Word m D) :=
  ∀ i : Fin m, Encodes v (bits D) (X i.val) (y i).val
def storesLedger (v : ℕ → Bool) (F : ℕ → ℕ) (Y : DataBank) (y : Tableaux.Word m D) :=
  ∀ i : Fin (min m D), v (F i.val) = (LabelRank.alphabet y i).1 ∧
    Encodes v (bits D) (Y i.val) (LabelRank.alphabet y i).2.val

def slotBank (n i : ℕ) := fixedWord n i
theorem slotBank_ready (n m D : ℕ) :
    Available (n+2) (min m D) (bits (m+1)) (slotBank n) := by sorry

theorem slotBank_read (h : FixedPair v n) (m D : ℕ) :
    WordBank v (slotBank n) (@LabelRank.slot m D) := by sorry

def ledgerRank (n m D : ℕ) (X : DataBank) := letterRankBank (n+2) m (bits D) X
def ledgerPrep (m D : ℕ) := 2+letterRankSize m (bits D)
def ledgerGatherSize (m D : ℕ) :=
  ledgerPrep m D + ledgerExactSize m (min m D) (bits (m+1)) (bits D)
def ledgerGatherRows (n m D : ℕ) (X : DataBank) :=
  concatAt (ledgerPrep m D) (concatAt 2 firstPair (letterRankRows (n+2) m (bits D) X))
    (ledgerExactRows (n+ledgerPrep m D) m (min m D) (bits (m+1)) (bits D)
      (ledgerRank n m D X) X (slotBank n))
def ledgerGatherFlag (n m D : ℕ) :=
  ledgerJoinFlag (n+ledgerPrep m D) m (min m D) (bits (m+1)) (bits D)
def ledgerGatherBank (n m D : ℕ) :=
  ledgerExactBank (n+ledgerPrep m D) m (min m D) (bits (m+1)) (bits D)

theorem ledgerPrep_ready (hx : Available n m (bits D) X) :
    ReadyRows (n+ledgerPrep m D) (bits (m+1)) (bits D) m (ledgerRank n m D X) X ∧
      Available (n+ledgerPrep m D) (min m D) (bits (m+1)) (slotBank n) := by sorry

theorem ledgerGather_safe (hx : Available n m (bits D) X) :
    Live n (ledgerGatherSize m D) (ledgerGatherRows n m D X) := by sorry

theorem ledgerGather_before (hx : Available n m (bits D) X) :
    Available (n+ledgerGatherSize m D) m (bits (m+1)) (ledgerRank n m D X) ∧
      Accepts (n+ledgerGatherSize m D) (min m D) (ledgerGatherFlag n m D) ∧
      Available (n+ledgerGatherSize m D) (min m D) (bits D) (ledgerGatherBank n m D) := by sorry

theorem ledgerGather_action (hx : storesLetters v X y)
    (h : Runs n (ledgerGatherSize m D) (ledgerGatherRows n m D X) v) :
    WordBank v (ledgerRank n m D X) (LabelRank.rank y) ∧
      storesLedger v (ledgerGatherFlag n m D) (ledgerGatherBank n m D) y := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reconstructing every original d-ary letter from its rank and ledger register -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

def ledgerScatterSize (m D : ℕ) := 2+ledgerExactSize (min m D) m (bits (m+1)) (bits D)
def ledgerScatterRows (n m D : ℕ) (Y X : DataBank) :=
  concatAt 2 firstPair (ledgerExactRows (n+2) (min m D) m (bits (m+1)) (bits D) (slotBank n) Y X)
def ledgerScatterBank (n m D : ℕ) :=
  ledgerExactBank (n+2) (min m D) m (bits (m+1)) (bits D)

theorem ledgerScatter_safe (hY : Available n (min m D) (bits D) Y)
    (hX : Available n m (bits (m+1)) X) :
    Live n (ledgerScatterSize m D) (ledgerScatterRows n m D Y X) := by sorry

theorem ledgerScatter_before (n m D : ℕ) :
    Available (n+ledgerScatterSize m D) m (bits D) (ledgerScatterBank n m D) := by sorry

theorem ledgerScatter_action {F : ℕ → ℕ} (hY : storesLedger v F Y y)
    (hX : WordBank v X (LabelRank.rank y))
    (h : Runs n (ledgerScatterSize m D) (ledgerScatterRows n m D Y X) v) :
    storesLetters v (ledgerScatterBank n m D) y := by sorry

theorem slotBank_fast (hl : Fast l) : BinaryBank (fun q => slotBank (l q)) := by sorry

theorem ledgerScatterSize_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => ledgerScatterSize (f q) (g q)) := by sorry

theorem ledgerScatterRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g)
    (hT : BinaryBank T) (hS : BinaryBank S) :
    TableRows (fun q => ledgerScatterRows (l q) (f q) (g q) (T q) (S q)) := by sorry

theorem ledgerScatterBank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => ledgerScatterBank (l q) (f q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Gather TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One machine for all ledger cells, including zero slots and both length parameters -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

theorem ledgerRank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hS : BinaryBank S) :
    BinaryBank (fun q => ledgerRank (l q) (f q) (g q) (S q)) := by sorry

theorem ledgerPrep_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => ledgerPrep (f q) (g q)) := by sorry

theorem ledgerGatherSize_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => ledgerGatherSize (f q) (g q)) := by sorry

theorem ledgerGatherFlag_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => ledgerGatherFlag (l q) (f q) (g q)) := by sorry

theorem ledgerGatherBank_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => ledgerGatherBank (l q) (f q) (g q)) := by sorry

theorem ledgerGatherRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hS : BinaryBank S) :
    TableRows (fun q => ledgerGatherRows (l q) (f q) (g q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical packed alphabet includes its validity bits and uses little-endian letters -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem packed_at {α : Type} [Encoding α] {P : Packed m α}
    (h : AtBits v z (code P)) (i : Fin m) :
    Reads v (wordAt z (width α) i.val) (code (P.data i)) := by sorry

theorem reads_binary {P : ℕ → ℕ} {x : Word w} :
    Reads v P (code x) ↔ Encodes v w P x.val := by sorry

theorem packed_words_in {L : Fin m → Word w}
    (h : AtBits v z (code (Packed.mk L))) :
    WordBank v (wordAt z w) L := by sorry

theorem packed_words_out {L : Fin m → Word w}
    (h : WordBank v X L) :
    Reads v (interleave w X) (code (Packed.mk L)) := by sorry

def flagPort (F : ℕ → ℕ) (X : DataBank) (i : ℕ) := joinAt 1 (fun _ => F i) (X i)
def ledgerPort (D : ℕ) (F : ℕ → ℕ) (X : DataBank) :=
  interleave (1+bits D) (flagPort F X)

def ledgerPayloadAt (z D : ℕ) := placeBank 1 (wordAt z (1+bits D))
def ledgerFlagAt (z D i : ℕ) := wordAt z (1+bits D) i 0

theorem ledgerPort_safe (hf : Accepts n (min m D) F) (hx : Available n (min m D) (bits D) X) :
    Accepts n (width (Ledger m D)) (ledgerPort D F X) := by sorry

theorem ledgerPayload_before (z m D : ℕ) :
    Available (z+width (Ledger m D)) (min m D) (bits D) (ledgerPayloadAt z D) := by sorry

theorem ledger_read (h : AtBits v z (ledgerBits (LabelRank.alphabet y))) :
    storesLedger v (ledgerFlagAt z D) (ledgerPayloadAt z D) y := by sorry

theorem ledger_write (h : storesLedger v F X y) :
    Reads v (ledgerPort D F X) (ledgerBits (LabelRank.alphabet y)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Codec
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Compiling any pair of binary-addressed Boolean maps into a clean reversible conversion -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join)

structure BinaryMap (n m : ℕ) where
  count : ℕ
  rows : ℕ → Step
  out : ℕ → ℕ
  pos : 0<m
  safe : Live n count rows
  ready : Accepts (n+count) m out

def ComputesBits (F : BinaryMap n m) (x : Bits n) (y : Bits m) :=
  ∀ v, AtBits v 0 x → Runs n F.count F.rows v → Reads v F.out y

def bridgeRoom (F : BinaryMap n m) (G : BinaryMap m n) := n + m + F.count + G.count + 3

theorem bridgeSpan (F : BinaryMap n m) (G : BinaryMap m n) :
    n+m ≤ bridgeRoom F G := by sorry

theorem bridgeSlot (F : BinaryMap n m) (h : n+m+F.count+3 ≤ N) :
    Windows N 0 n n m (n+m) F.count := by sorry

theorem bridgeFirst (F : BinaryMap n m) (G : BinaryMap m n) :
    n+m+F.count+3 ≤ bridgeRoom F G := by sorry

theorem bridgeSecond (F : BinaryMap n m) (G : BinaryMap m n) :
    m+n+G.count+3 ≤ bridgeRoom F G := by sorry

def mapEmit (F : BinaryMap n m) (h : n+m+F.count+3 ≤ N) :=
  windowEmit (bridgeSlot F h) F.safe F.ready

def codec (F : BinaryMap n m) (G : BinaryMap m n) : Circuit (bridgeRoom F G) :=
  frontBridge (bridgeSpan F G) (mapEmit F (bridgeFirst F G)) (mapEmit G (bridgeSecond F G))

theorem codec_fee (F : BinaryMap n m) (G : BinaryMap m n) :
    (codec F G).length ≤ 12*(F.count+G.count) + n + 2*m := by sorry

theorem codec_run {F : BinaryMap n m} {G : BinaryMap m n} {x : Bits n} {y : Bits m}
    (hf : ComputesBits F x y) (hg : ComputesBits G y x) :
    run (codec F G) (ReachPad ((Nat.le_add_right ..).trans (bridgeSpan F G)) (ket x)) =
      ReachPad ((Nat.le_add_left ..).trans (bridgeSpan F G)) (ket y) := by sorry

theorem codec_reverse {F : BinaryMap n m} {G : BinaryMap m n} {x : Bits n} {y : Bits m}
    (hf : ComputesBits F x y) (hg : ComputesBits G y x) :
    run (dagger (codec F G)) (ReachPad ((Nat.le_add_left ..).trans (bridgeSpan F G)) (ket y)) =
      ReachPad ((Nat.le_add_right ..).trans (bridgeSpan F G)) (ket x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Codec TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform binary program needed by both directions of each conversion -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {L M P : ℕ → ℕ} {F : ∀ q, BinaryMap (L q) (M q)} {G : ∀ q, BinaryMap (M q) (L q)}

structure BinaryPrinted (F : ∀ q, BinaryMap (L q) (M q)) : Prop where
  count : Fast (fun q => (F q).count)
  rows : TableRows (fun q : ℕ => (F q.unpair.1).rows)
  ports : TableBits (fun q : ℕ => (F q.unpair.1).out)

theorem bridgeRoom_fast (hl : Fast L) (hm : Fast M) (hf : BinaryPrinted F) (hg : BinaryPrinted G) :
    Fast (fun q => bridgeRoom (F q) (G q)) := by sorry

theorem mapEmit_print (hl : Fast L) (hm : Fast M) (hp : Fast P) (hf : BinaryPrinted F)
    (h : ∀ q, L q+M q+(F q).count+3 ≤ P q) :
    Uniform parameters P (fun q => mapEmit (F q) (h q)) := by sorry

theorem codec_print (hl : Fast L) (hm : Fast M) (hf : BinaryPrinted F) (hg : BinaryPrinted G) :
    Uniform parameters (fun q => bridgeRoom (F q) (G q)) (fun q => codec (F q) (G q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A generated map from the packed d-ary word to the exact ranked-word packet -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

abbrev digitLength (m D : ℕ) := m * bits D
abbrev rankedLength (m D : ℕ) := width (Ledger m D)+digitLength m (min m D)

theorem digitLetters_read (h : AtBits v z (code (digitInput y))) :
    storesLetters v (wordAt z (bits D)) y := by sorry

theorem digitLetters_write (h : storesLetters v X y) :
    Reads v (interleave (bits D) X) (code (digitInput y)) := by sorry

theorem bareWords_ready (m D : ℕ) :
    Available (digitLength m D) m (bits D) (wordAt 0 (bits D)) := by sorry

theorem rank_narrow (m D : ℕ) : bits (min m D) ≤ bits (m+1) := by sorry

theorem rank_crop (h : WordBank v X (LabelRank.rank y)) :
    storesLetters v X (rankedWord y) := by sorry

def ledgerTo (hm : 2≤m) (hd : 2≤D) : BinaryMap (digitLength m D) (rankedLength m D) where
  count := ledgerGatherSize m D
  rows := ledgerGatherRows (digitLength m D) m D (wordAt 0 (bits D))
  out := joinAt (width (Ledger m D))
    (ledgerPort D (ledgerGatherFlag (digitLength m D) m D) (ledgerGatherBank (digitLength m D) m D))
    (interleave (bits (min m D)) (ledgerRank (digitLength m D) m D (wordAt 0 (bits D))))
  pos := Nat.add_pos_right _ (Nat.mul_pos (by omega) (Nat.clog_pos (by decide) (by omega)))
  safe := ledgerGather_safe (bareWords_ready m D)
  ready := by
    have ht := ledgerGather_before (bareWords_ready m D)
    exact join_safe (ledgerPort_safe ht.2.1 ht.2.2)
      (interleave_safe (shrink_bank ht.1 (rank_narrow m D)))

theorem ledgerTo_action (hm : 2≤m) (hd : 2≤D) (y : Tableaux.Word m D) :
    ComputesBits (ledgerTo hm hd) (code (digitInput y)) (code (digitCompressed y)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Original
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unpacking a ranked packet with exact high-bit padding for the inverse lookup -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

def highBank (z w : ℕ) (X : DataBank) (i : ℕ) := zeroHigh z w (X i)
theorem highBank_safe (hz : z<n) (hx : Available n m w X) (b : ℕ) :
    Available n m b (highBank z w X) := by sorry

theorem zeroPad_read {P : ℕ → ℕ} (hz : FixedPair v z) (hx : Encodes v w P i) (hi : i<2^w)
    (b : ℕ) : Encodes v b (zeroHigh z w P) i := by sorry

def rankBus (m D : ℕ) := highBank (rankedLength m D) (bits (min m D))
  (wordAt (0+width (Ledger m D)) (bits (min m D)))

theorem rankBus_ready (m D : ℕ) :
    Available (rankedLength m D+2) m (bits (m+1)) (rankBus m D) := by sorry

theorem rankBus_read (hz : FixedPair v (rankedLength m D))
    (h : AtBits v (0+width (Ledger m D)) (code (digitInput (rankedWord y)))) :
    WordBank v (rankBus m D) (LabelRank.rank y) := by sorry

def ledgerFrom (hm : 2≤m) (hd : 2≤D) : BinaryMap (rankedLength m D) (digitLength m D) where
  count := 2+ledgerScatterSize m D
  rows := concatAt 2 firstPair (ledgerScatterRows (rankedLength m D+2) m D
    (ledgerPayloadAt 0 D) (rankBus m D))
  out := interleave (bits D) (ledgerScatterBank (rankedLength m D+2) m D)
  pos := Nat.mul_pos (by omega) (Nat.clog_pos (by decide) hd)
  safe := concat_safe (firstPair_safe _)
    (ledgerScatter_safe (lift_bank (ledgerPayload_before 0 m D)
      (by unfold rankedLength; omega)) (rankBus_ready m D))
  ready := by
    rw [← Nat.add_assoc]
    exact interleave_safe (ledgerScatter_before _ _ _)

theorem ledgerFrom_action (hm : 2≤m) (hd : 2≤D) (y : Tableaux.Word m D) :
    ComputesBits (ledgerFrom hm hd) (code (digitCompressed y)) (code (digitInput y)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Ports TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary descriptions of every ledger port in physical register order -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem highBank_fast (hl : Fast l) (hd : Fast d) (hS : BinaryBank S) :
    BinaryBank (fun q => highBank (l q) (d q) (S q)) := by sorry

theorem ledgerWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => width (Ledger (f q) (g q))) := by sorry

theorem digitLength_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => digitLength (f q) (g q)) := by sorry

theorem rankedLength_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rankedLength (f q) (g q)) := by sorry

theorem rankBus_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => rankBus (f q) (g q)) := by sorry

theorem ledgerPayloadAt_fast (hl : Fast l) (hg : Fast g) :
    BinaryBank (fun q => ledgerPayloadAt (l q) (g q)) := by sorry

theorem flagPort_fast (hF : TableBits H) (hS : BinaryBank S) :
    BinaryBank (fun q => flagPort (H q) (S q)) := by sorry

theorem ledgerPort_fast (hg : Fast g) (hF : TableBits H) (hS : BinaryBank S) :
    TableBits (fun q => ledgerPort (g q) (H q) (S q)) := by sorry

theorem digitTo_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => joinAt (width (Ledger (f q) (g q)))
      (ledgerPort (g q) (ledgerGatherFlag (digitLength (f q) (g q)) (f q) (g q))
        (ledgerGatherBank (digitLength (f q) (g q)) (f q) (g q)))
      (interleave (bits (min (f q) (g q))) (ledgerRank (digitLength (f q) (g q)) (f q) (g q)
        (wordAt 0 (bits (g q)))))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation and exact coherent action of the rank-and-ledger conversion -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem ledgerTo_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => ledgerTo (hm q) (hd q)) := by sorry

theorem ledgerFrom_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => ledgerFrom (hm q) (hd q)) := by sorry

def ledgerSpace (m D : ℕ) :=
  digitLength m D + rankedLength m D + ledgerGatherSize m D + (2+ledgerScatterSize m D) + 3

def ledgerMachine (hm : 2≤m) (hd : 2≤D) : Circuit (ledgerSpace m D) :=
  codec (ledgerTo hm hd) (ledgerFrom hm hd)

theorem ledgerMachine_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => ledgerSpace (f q) (g q)) (fun q => ledgerMachine (hm q) (hd q)) := by sorry

theorem ledgerSpace_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => ledgerSpace (f q) (g q)) := by sorry

theorem digitFits (m D : ℕ) : digitLength m D ≤ ledgerSpace m D := by sorry

theorem rankedFits (m D : ℕ) : rankedLength m D ≤ ledgerSpace m D := by sorry

theorem ledgerMachine_ket (hm : 2≤m) (hd : 2≤D) (y : Tableaux.Word m D) :
    run (ledgerMachine hm hd) (ReachPad (digitFits m D) (ket (code (digitInput y)))) =
      ReachPad (rankedFits m D) (ket (code (digitCompressed y))) := by sorry

theorem ledgerMachine_exact (hm : 2≤m) (hd : 2≤D) (α : Tableaux.Word m D → ℂ) :
    let x := ReachPad (digitFits m D) (∑ y, α y • ket (code (digitInput y)))
    let z := ReachPad (rankedFits m D) (∑ y, α y • ket (code (digitCompressed y)))
    run (ledgerMachine hm hd) x = z ∧ run (dagger (ledgerMachine hm hd)) z = x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit costs for an arbitrary pair of widths and a common sorting length -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

def joinMass (m a b : ℕ) := m * (a+b+bits (m+1)+1) * bits (m+1)^2

theorem scanPos (hm : 2≤m) : 1≤bits (m+1) := by sorry

theorem joinMass_basic (hm : 2≤m) (a b : ℕ) :
    2 ≤ joinMass m a b ∧ m ≤ joinMass m a b ∧
      m*(a+b+bits (m+1)+1) ≤ joinMass m a b := by sorry

theorem stableCost_bound (hm : 2≤m) (a b : ℕ) :
    stableCost m a b ≤ 25 * joinMass m a b := by sorry

theorem joinMass_charge (hm : 2≤m) (a b : ℕ) :
    joinMass m (a+1) b ≤ 2 * joinMass m a b ∧
    joinMass m (bits (m+1)) (reportWidth a b) ≤ 2 * joinMass m a b := by sorry

theorem answerCost_bound (hm : 2≤m) (a b : ℕ) :
    answerCost m a b ≤ 125 * joinMass m a b := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two full tables of ranks and letter names cost linear times polylogarithmic overhead -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem ledgerJoin_bound (h : 2≤m+k) (a b : ℕ) :
    ledgerJoinSize m k a b ≤ 126 * joinMass (m+k) a b := by sorry

theorem ledgerExact_bound (h : 2≤m+k) (a b : ℕ) :
    ledgerExactSize m k a b ≤ 130 * joinMass (m+k) a b := by sorry

theorem letterRank_bound (hm : 2≤m) (a : ℕ) :
    letterRankSize m a ≤ 112 * joinMass m a 0 := by sorry

theorem count_letters_width (hm : 2≤m) (hk : k≤2*m) :
    bits (k+1) ≤ 2*bits (m+1) := by sorry

theorem ledger_mass (hm : 2≤m) (hd : 2≤D) (hk : k≤2*m)
    (ha : a+b ≤ bits D+bits (m+1)) :
    joinMass k a b ≤ 40*packetVolume m D := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit uniform ledger machine bound on gates and maximum physical wires -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

theorem ledger_dimensions (hm : 2≤m) (hd : 2≤D) :
    2 ≤ packetVolume m D ∧ digitLength m D ≤ packetVolume m D ∧
      rankedLength m D ≤ 3*packetVolume m D := by sorry

theorem ledger_body_bound (hm : 2≤m) (hd : 2≤D) :
    ledgerGatherSize m D + (2+ledgerScatterSize m D) ≤ 15000*packetVolume m D := by sorry

theorem ledgerMachine_bound (hm : 2≤m) (hd : 2≤D) :
    (ledgerMachine hm hd).length ≤ 190000*packetVolume m D ∧
      ledgerSpace m D ≤ 16000*packetVolume m D := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Ledger Conversion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform reversible alphabet compression, exact on all superpositions -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ}

def ledgerRequest (m D : ℕ) := request m (D-2)
def ledgerDimension (q : ℕ) := q.unpair.2+2
def ledgerFamilySize (q : ℕ) := ledgerSpace (degree q) (ledgerDimension q)
theorem ledgerDimension_ge (q : ℕ) : 2 ≤ ledgerDimension q := by sorry

theorem ledgerRequest_eq (hm : 2≤m) (hd : 2≤D) :
    degree (ledgerRequest m D)=m ∧ ledgerDimension (ledgerRequest m D)=D := by sorry

theorem ledgerRequest_fast : Fast (fun a : ℕ × ℕ => ledgerRequest a.1 a.2) := by sorry

theorem ledgerDimension_fast : Fast ledgerDimension := by sorry

def ledgerFamily (q : ℕ) : Circuit (ledgerFamilySize q) :=
  ledgerMachine (degree_ge q) (ledgerDimension_ge q)

theorem ledgerFamily_print : Uniform parameters ledgerFamilySize ledgerFamily := by sorry

def LedgerPair (m D : ℕ) (U : Circuit (ledgerSpace m D)) : Prop :=
  ∀ α : Tableaux.Word m D → ℂ,
    let x := ReachPad (digitFits m D) (∑ y, α y • ket (code (digitInput y)))
    let z := ReachPad (rankedFits m D) (∑ y, α y • ket (code (digitCompressed y)))
    run U x = z ∧ run (dagger U) z = x

theorem ledger_conversion :
    Fast (fun a : ℕ × ℕ => ledgerRequest a.1 a.2) ∧
    Fast ledgerFamilySize ∧ Uniform parameters ledgerFamilySize ledgerFamily ∧
    Uniform parameters ledgerFamilySize (fun q => dagger (ledgerFamily q)) ∧
    (∀ m D : ℕ, 2≤m → 2≤D →
      degree (ledgerRequest m D)=m ∧ ledgerDimension (ledgerRequest m D)=D) ∧
    ∀ q : ℕ, (ledgerFamily q).length ≤ 190000 * packetVolume (degree q) (ledgerDimension q) ∧
      (dagger (ledgerFamily q)).length ≤ 190000 * packetVolume (degree q) (ledgerDimension q) ∧
      ledgerFamilySize q ≤ 16000 * packetVolume (degree q) (ledgerDimension q) ∧
      LedgerPair (degree q) (ledgerDimension q) (ledgerFamily q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Numbers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Addressed binary arithmetic on cells and level numbers -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

theorem read_index {P : ℕ → ℕ} (hi : i ≤ m) (hv : Encodes v (digits m) P i) :
    Encodes v (digits m) P (idx m i).val := by sorry

theorem fetch_index {P : ℕ → ℕ} (hi : i ≤ m)
    (hv : Encodes v (digits m) P (idx m i).val) : Encodes v (digits m) P i := by sorry

theorem combine_keys {P Q : ℕ → ℕ} {x y : Word w}
    (hx : Encodes v w P x.val) (hy : Encodes v w Q y.val) :
    Encodes v (w+w) (joinAt w Q P) (LabelConversion.combine (x,y)).val := by sorry

theorem gridAddress_key (hh : h ≤ m) {P Q : ℕ → ℕ} {r j : Fin h}
    (hr : Encodes v (digits m) P r.val) (hj : Encodes v (digits m) Q j.val) :
    Encodes v (digits m+digits m) (joinAt (digits m) Q P) (rowKey m r j).val := by sorry

theorem grid_coord (z : Fin (h*h)) :
    (coord z).1.val = z.val/h ∧ (coord z).2.val = z.val%h := by sorry

def gridQuestions (z m h i : ℕ) :=
  joinAt (digits m) (fixedWord z (i%h)) (fixedWord z (i/h))

theorem gridQuestions_ready (z m h : ℕ) :
    Available (z+2) (h*h) (digits m+digits m) (gridQuestions z m h) := by sorry

theorem gridQuestions_read (hh : h ≤ m) (hz : FixedPair v z) :
    WordBank v (gridQuestions z m h) (queries m h) := by sorry

theorem gridQuestions_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => gridQuestions (l q) (f q) (c q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Updates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Interleaved initial rows and shifted column endpoints for the occupied-level GT queries -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

def CellBanks (v : ℕ → Bool) (G : LabelConversion.Layout m h) (X Y A : DataBank) :=
  WordBank v X G.rows ∧ WordBank v Y G.columns ∧ WordBank v A G.ranks

def CellBanksReady (n m : ℕ) (X Y A : DataBank) :=
  Available n m (digits m) X ∧ Available n m (digits m) Y ∧ Available n m (digits m) A

def endpointAt (n m i : ℕ) := incrementAddr (n+2+incrementCost (digits m)*i)
def endpointCost (m : ℕ) := 2+incrementCost (digits m)*m
def endpointRows (n m : ℕ) (Y : DataBank) :=
  concatAt 2 firstPair (tile (incrementCost (digits m))
    (fun i => incrementRows (n+2+incrementCost (digits m)*i) (Y i)))

theorem endpoint_safe (hy : Available n m (digits m) Y) :
    Live n (endpointCost m) (endpointRows n m Y) := by sorry

theorem endpoint_before (n m : ℕ) :
    Available (n+endpointCost m) m (digits m) (endpointAt n m) := by sorry

theorem endpoint_read (hy : WordBank v Y G.columns)
    (hs : Runs n (endpointCost m) (endpointRows n m Y) v) (i : Fin m) :
    Encodes v (digits m) (endpointAt n m i.val) (idx m (G.column i+1)).val := by sorry

def levelKeys (z m h : ℕ) (X A : DataBank) :=
  mixBanks h (fun r => joinAt (digits m) (fixedWord z 0) (fixedWord z r))
    (fun i => joinAt (digits m) (A i) (X i))

def levelData (n m h : ℕ) :=
  mixBanks h (fun _ => fixedWord n 0) (endpointAt n m)

theorem levelInputs_ready (hU : CellBanksReady n m X Y A) (h : ℕ) :
    ReadyRows (n+endpointCost m) (digits m+digits m) (digits m) (h+m)
      (levelKeys n m h X A) (levelData n m h) := by sorry

theorem levelInputs_read (hh : h ≤ m) (hU : CellBanks v G X Y A)
    (hs : Runs n (endpointCost m) (endpointRows n m Y) v) :
    RecordInputs v G.updates (levelKeys n m h X A) (levelData n m h) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Producing all row-major GT lengths by one exact predecessor query -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

def loadGTSize (m h : ℕ) :=
  endpointCost m + ledgerJoinSize (h+m) (h*h) (digits m+digits m) (digits m)

def loadGTRows (n m h : ℕ) (X Y A : DataBank) :=
  concatAt (endpointCost m) (endpointRows n m Y)
    (ledgerJoinRows (n+endpointCost m) (h+m) (h*h) (digits m+digits m) (digits m)
      (levelKeys n m h X A) (levelData n m h) (gridQuestions n m h))

def loadGTBank (n m h : ℕ) (X A : DataBank) :=
  ledgerJoinBank (n+endpointCost m) (h+m) (h*h) (digits m+digits m) (digits m)
    (levelKeys n m h X A) (levelData n m h) (gridQuestions n m h)

theorem loadGT_ready (n m h : ℕ) :
    Available (n+endpointCost m) (h*h) (digits m+digits m) (gridQuestions n m h) := by sorry

theorem loadGT_safe (hU : CellBanksReady n m X Y A) (h : ℕ) :
    Live n (loadGTSize m h) (loadGTRows n m h X Y A) := by sorry

theorem loadGT_before (hU : CellBanksReady n m X Y A) (h : ℕ) :
    Available (n+loadGTSize m h) (h*h) (digits m) (loadGTBank n m h X A) := by sorry

theorem loadGT_action (hh : h≤m) (hU : CellBanks v G X Y A)
    (hs : Runs n (loadGTSize m h) (loadGTRows n m h X Y A) v) :
    WordBank v (loadGTBank n m h X A) G.grid := by sorry

theorem endpointCost_fast (hf : Fast f) :
    Fast (fun q => endpointCost (f q)) := by sorry

theorem endpointAt_fast (hl : Fast l) (hf : Fast f) :
    BinaryBank (fun q => endpointAt (l q) (f q)) := by sorry

theorem endpointRows_fast (hl : Fast l) (hf : Fast f) (hT : BinaryBank T) :
    TableRows (fun q => endpointRows (l q) (f q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Load TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary addressing of all updates, queries and packed row endpoints -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

theorem levelKeys_fast (hl : Fast l) (hf : Fast f) (hc : Fast c)
    (hS : BinaryBank S) (hR : BinaryBank R) :
    BinaryBank (fun q => levelKeys (l q) (f q) (c q) (S q) (R q)) := by sorry

theorem levelData_fast (hl : Fast l) (hf : Fast f) (hc : Fast c) :
    BinaryBank (fun q => levelData (l q) (f q) (c q)) := by sorry

theorem loadGTSize_fast (hf : Fast f) (hc : Fast c) :
    Fast (fun q => loadGTSize (f q) (c q)) := by sorry

theorem loadGTRows_fast (hl : Fast l) (hf : Fast f) (hc : Fast c)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableRows (fun q => loadGTRows (l q) (f q) (c q) (S q) (T q) (R q)) := by sorry

theorem loadGTBank_fast (hl : Fast l) (hf : Fast f) (hc : Fast c)
    (hS : BinaryBank S) (hR : BinaryBank R) :
    BinaryBank (fun q => loadGTBank (l q) (f q) (c q) (S q) (R q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary extraction of the compact row, column and letter records -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

theorem read_parts {α β : Type} [Encoding α] [Encoding β] {x : α} {y : β}
    {U : ℕ → ℕ} (h : Reads v U (code (x,y))) :
    Reads v U (code x) ∧ Reads v (beyond (width α) U) (code y) := by sorry

abbrev gridRecordWidth (m D : ℕ) := bits m+bits m+bits D
abbrev compactCellsSize (m D : ℕ) := m*gridRecordWidth m D
def cellPorts (m D : ℕ) := wordAt 0 (gridRecordWidth m D)
def symbolPorts (m D : ℕ) := placeBank (bits m+bits m) (cellPorts m D)
def rowPorts (m D : ℕ) := highBank (compactCellsSize m D) (bits m) (cellPorts m D)
def colPorts (m D : ℕ) := highBank (compactCellsSize m D) (bits m)
  (placeBank (bits m) (cellPorts m D))

theorem cellPorts_available (m D : ℕ) :
    Available (compactCellsSize m D) m (gridRecordWidth m D) (cellPorts m D) := by sorry

theorem symbolPorts_available (m D : ℕ) :
    Available (compactCellsSize m D) m (bits D) (symbolPorts m D) := by sorry

theorem cellPorts_ready (m D : ℕ) :
    Available (compactCellsSize m D+2) m (digits m) (rowPorts m D) ∧
      Available (compactCellsSize m D+2) m (digits m) (colPorts m D) := by sorry

theorem symbolPorts_read (hU : AtBits v 0 (code (cellInput J))) :
    storesLetters v (symbolPorts m D) (symbols J) := by sorry

theorem cellPorts_read (hU : AtBits v 0 (code (cellInput J)))
    (hz : FixedPair v (compactCellsSize m D)) :
    WordBank v (rowPorts m D) (actual J).rows ∧ WordBank v (colPorts m D) (actual J).columns := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Generated forward GT conversion for every semi-standard tableau -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

def rankPorts (m D : ℕ) :=
  ledgerRank (compactCellsSize m D) m D (symbolPorts m D)
def frontSpace (m D : ℕ) := compactCellsSize m D + ledgerGatherSize m D
def gridForwardCount (m D : ℕ) := ledgerGatherSize m D + loadGTSize m (min m D)

theorem gridFront_room (m D : ℕ) : compactCellsSize m D+2 ≤ frontSpace m D := by sorry

theorem gridFront_ready (m D : ℕ) :
    CellBanksReady (frontSpace m D) m (rowPorts m D) (colPorts m D) (rankPorts m D) := by sorry

theorem gridFront_read (hU : AtBits v 0 (code (cellInput J)))
    (hs : Runs (compactCellsSize m D) (ledgerGatherSize m D)
      (ledgerGatherRows (compactCellsSize m D) m D (symbolPorts m D)) v) :
    CellBanks v (actual J) (rowPorts m D) (colPorts m D) (rankPorts m D) ∧
    storesLedger v (ledgerGatherFlag (compactCellsSize m D) m D)
      (ledgerGatherBank (compactCellsSize m D) m D) (symbols J) := by sorry

def gridForwardOut (m D : ℕ) :=
  joinAt (width (Ledger m D))
    (ledgerPort D (ledgerGatherFlag (compactCellsSize m D) m D)
      (ledgerGatherBank (compactCellsSize m D) m D))
    (interleave (digits m) (loadGTBank (frontSpace m D) m (min m D)
      (rowPorts m D) (rankPorts m D)))

theorem gridForward_ready (m D : ℕ) :
    Accepts (compactCellsSize m D+gridForwardCount m D) (width (GT m D)) (gridForwardOut m D) := by sorry

def gridForward (hm : 2≤m) (hd : 2≤D) : BinaryMap (compactCellsSize m D) (width (GT m D)) where
  count := gridForwardCount m D
  rows := concatAt (ledgerGatherSize m D)
    (ledgerGatherRows (compactCellsSize m D) m D (symbolPorts m D))
    (loadGTRows (frontSpace m D) m (min m D) (rowPorts m D) (colPorts m D) (rankPorts m D))
  out := gridForwardOut m D
  pos := by
    rw [LabelConversion.output_width]
    have hr : 0<min m D := by omega
    positivity
  safe := concat_safe (ledgerGather_safe (symbolPorts_available m D))
    (loadGT_safe (gridFront_ready m D) (min m D))
  ready := gridForward_ready _ _

theorem gridForward_action (hm : 2≤m) (hd : 2≤D) (J : Tableau m D) :
    ComputesBits (gridForward hm hd) (code (cellInput J)) (code (output J)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Grid Forward TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One binary description of the complete forward GT converter -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits)
open RoutingRecord (Word)
variable {a b w z i j : ℕ} {X Y A B : DataBank} {v : ℕ → Bool}
variable {x : RoutingRecord.Data a b m} {σ : Equiv.Perm (Fin m)}
variable {l f g e d : ℕ → ℕ} {S T R : ℕ → DataBank}

open LabelConversion (Updates Queries)
variable {p : Updates a b m} {q : Queries a k} {r : ℕ → ℕ}

variable {D : ℕ} {y : Tableaux.Word m D}

open BitCircuit (width code Encoding)
open LabelConversion (Packed AlphabetEntry Index digits)
open NandCompiler (ket join)
variable {F : ℕ → ℕ}

open LabelConversion (idx idx_val slot coord rowKey queries)
variable {h : ℕ} {G : LabelConversion.Layout m h} {C : DataBank}
variable {c : ℕ → ℕ} {V : ℕ → DataBank}

open LabelConversion (raw Tableau actual cellInput output symbols Cells GT Record)
variable {J : Tableau m D}

theorem compactCellsSize_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => compactCellsSize (f q) (g q)) := by sorry

theorem cellPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => cellPorts (f q) (g q)) := by sorry

theorem symbolPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => symbolPorts (f q) (g q)) := by sorry

theorem rowPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => rowPorts (f q) (g q)) := by sorry

theorem colPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => colPorts (f q) (g q)) := by sorry

theorem rankPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => rankPorts (f q) (g q)) := by sorry

theorem frontSpace_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => frontSpace (f q) (g q)) := by sorry

theorem gridForwardCount_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => gridForwardCount (f q) (g q)) := by sorry

theorem gridForwardOut_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => gridForwardOut (f q) (g q)) := by sorry

theorem gridForward_print (hf : Fast f) (hg : Fast g)
    (hm : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => gridForward (hm q) (hd q)) := by sorry

theorem packedGT_width_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => width (GT (f q) (g q))) := by sorry

end FourierSchur.SmallUniform

end
end
