import Reference.Uniformity.RefineSlotCircuit
import Reference.Uniformity.PositiveElementaryUniform
import Reference.Interactions.SharePulse
import Reference.Uniformity.PositiveMatchSortCost
import Reference.Uniformity.ReversibleEvaluation
import Reference.Uniformity.PositiveCleanPrint
import Reference.Uniformity.PositiveFetchMap
import Reference.RowOperations.LastRow
import Reference.Gaussian.CutoffCircuit
import Reference.PulseCircuits.PortFullEncoded
import Reference.Uniformity.PositiveVariableMiddlePrepare

-- Main Dag Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Definition 2.1 for the evaluator with both precision and exponent width supplied in binary. The reversible output wires pay for expanding the precision internally. -/
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

open Model.Generation
open SmallEraseTM (parameters)
open PositiveElementary (gateRoom gridCircuit physical_fee physical_print physical_clean)

theorem polynomial_index {f : ℕ → ℕ} (hf : IsPolynomial f) (hk : Fast K) :
    Fast (fun q => f (K q)) := by sorry

theorem count_binary (hk : Fast K) (hb : Fast B) :
    Fast (fun q => (mgEval (K q) (B q)).count) := by sorry

theorem input_binary (hk : Fast K) (hb : Fast B) :
    Fast (fun q => width (Input (2*K q) (B q) (precision (K q)))) := by sorry

theorem output_binary (hk : Fast K) :
    Fast (fun q => width (C (precision (K q)))) := by sorry

def room (κ b : ℕ) := gateRoom (mgEval κ b)
def gates (κ b : ℕ) : Circuit (room κ b) := gridCircuit (mgEval κ b)

theorem room_fast (hk : Fast K) (hb : Fast B) : Fast (fun q => room (K q) (B q)) := by sorry

theorem gates_fast (hk : Fast K) (hb : Fast B) :
    Uniform parameters (fun q => room (K q) (B q)) (fun q => gates (K q) (B q)) := by sorry

def CleanPair (F : BinaryMap n m) (X : Bits n) (Y : Bits m) :=
  run (gridCircuit F) (basisPad (gateRoom F) X) = basisPad (gateRoom F) (join X Y) ∧
  run (dagger (gridCircuit F)) (basisPad (gateRoom F) (join X Y)) = basisPad (gateRoom F) X

theorem clean_pair {F : BinaryMap n m} {X : Bits n} {Y : Bits m} (h : ComputesBits F X Y) :
    CleanPair F X Y := by sorry

theorem gates_clean (x : Input (2*κ) b (precision κ)) :
    CleanPair (mgEval κ b) (code x) (code (evaluator κ b x)) := by sorry

end MainDag
end FourierSchur.SmallUniform

end
end

-- Main Dag Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same physical circuit has polynomial width, forward and reverse gate count, and exact action on every input code. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

open Model.Generation
open SmallEraseTM (parameters)
open PositiveElementary (physical_fee)

def jointFee (κ : ℕ) :=
  let p := precision κ
  let g := mgEvalFee κ
  let m := span p
  lengthIn (2*κ) (κ+1) p + m + g + 3 + 2*(12*g+m)

theorem jointFee_cost : IsPolynomial jointFee := by sorry

theorem joint_bound (hb : b ≤ κ+1) :
    room κ b + (gates κ b).length + (dagger (gates κ b)).length ≤ jointFee κ := by sorry

theorem generated (hk : Fast K) (hb : Fast B) :
    Fast (fun q => room (K q) (B q)) ∧
      Uniform parameters (fun q => room (K q) (B q)) (fun q => gates (K q) (B q)) ∧
      Uniform parameters (fun q => room (K q) (B q)) (fun q => dagger (gates (K q) (B q))) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Probability and total error on arbitrarily many interleaved inert sites -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
open Model (Bits)
open CBuildLists (Context)
open CBuildBase (Lane)
open CTwoSystem (precision)
open CTwoBase (diag side pos select corr guess)
open CBuildBand (u v)
open COneLaw (Lists)
open COneFlow (Prob val)
open COneTree (branch extend snoc branch_snoc)
open COneRotation (ideal)
open COneError (scale)
open COneLawPad (pad take lift pad_blank pad_at lift_pad lift_outside)
open Finset
variable {m n L r w k : ℕ}

def positivePad (e : Fin m ↪o Fin k) (p : Bits m → Fin m → Prob L) (z : Bits k)
    (i : Fin k) : Prob L :=
  if h : i ∈ Set.range e then p (take e z) h.choose else COneMasked.sure L

variable (e : Fin m ↪o Fin k)

theorem positivePad_at (p : Bits m → Fin m → Prob L) (z : Bits k) (j : Fin m) :
    positivePad e p z (e j) = p (take e z) j := by sorry

theorem positivePad_blank (p : Bits m → Fin m → Prob L) (z : Bits k) (i : Fin k)
    (hi : i ∉ Set.range e) : positivePad e p z i = COneMasked.sure L := by sorry

theorem positivePad_valid (f : Bits m → ℝ) (z : Bits k) (i : Fin k)
    (hpos : 0 < ∑ y : Bits k with ∀ j < i, y j = z j, lift e f y) :
    COneLawPad.Valid e z i := by sorry

theorem positivePad_accurate (s : Lists m n) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (lift e (COneLaw.Q s (2^L)))
      (positivePad e (positiveLoadedProbability L s)) := by sorry

theorem positivePad_total (s : Lists m n) (hN : 32*n ≤ 2^L) (hk : k ≤ n) :
    ∑ z, ‖branch (fun y i => ideal (positivePad e (positiveLoadedProbability L s) y i)) k z -
      (Real.sqrt (lift e (COneLaw.P s) z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Call
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Simultaneous error allocation and the replacement Fourier block -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)} {β : ℝ}

theorem rfCall_log (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) :
    1 ≤ Real.log (n/reciprocal ⌈1/ε⌉₊) ∧
    Real.log (n/reciprocal ⌈1/ε⌉₊) ≤ 8*Real.log (n/ε) := by sorry

theorem rfCall_error (he : 0<ε) (hu : ε≤1/10) :
    1/((6*⌈1/ε⌉₊:ℕ):ℝ)+reciprocal ⌈1/ε⌉₊/6 + 1/((6*⌈1/ε⌉₊:ℕ):ℝ) ≤ ε/2 := by sorry

theorem rfCall_cost {A K x L : ℝ} {s : ℕ}
    (ha : 0<A) (hk : 0<K) (hx : 1≤x) (hl : 1≤L) :
    A*x^2*Real.sqrt x*L^s + K*x^3*L^5 ≤ (A+K)*x^3*L^(s+5) ∧
    (A+K)*x^3*L^(s+5) ≤ (A+K)*x^4*L^(s+5) := by sorry

theorem rfKrovi_clean (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10)
    (hf : Krovi.Fourier n (frameExtra n (rfKeyQFT n ⌈1/ε⌉₊))
      (fullPacket hn (rfKeyQFT n ⌈1/ε⌉₊)) (reciprocal ⌈1/ε⌉₊/6)) :
    CleanImplements (rfKrovi hn d ⌈1/ε⌉₊) (Physical.Source n d) (Bridge.ideal n d) (ε/2) := by sorry

theorem rfKrovi_packet :
    ∃ A : ℝ, 0<A ∧ ∃ s : ℕ, ∀ (n : ℕ) (ε : ℝ) (hn : 2≤n), 0<ε → ε≤1/10 →
      let t := ⌈1/ε⌉₊
      let i := rfKeyQFT n t
      let F := fullPacket hn i
      Krovi.Fourier n (frameExtra n i) F (reciprocal t/6) ∧
      (F.length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement J Two
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma J.2 and the unnumbered cubic estimate with a uniformly printed Fourier call -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)} {β : ℝ}

theorem rfCall_mono (he : 0<ε) (hu : ε≤1/10)
    (hf : Krovi.Fourier n a F (reciprocal ⌈1/ε⌉₊/6)) :
    Krovi.Fourier n a F (ε/6) := by sorry

/-- A single machine and its adjoint on all triples.  The displayed circuit
has one Fourier call, with an explicit cubic overhead for the two surrounding
circuits. The two diamond estimates hold on the full input and output
supports, both with and without the workspace. -/
theorem lemma_J_2_generated (hβ : 0<β) :
    Uniform params rfProgramWidth rfProgram ∧
    Uniform params rfProgramWidth (fun x => dagger (rfProgram x)) ∧
    ∃ A K : ℝ, 0<A ∧ 0<K ∧ ∃ s : ℕ,
    ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n), 2≤d → (d:ℝ)≤(n:ℝ)^β → 0<ε → ε≤1/10 →
      let t := ⌈1/ε⌉₊
      let i := rfKeyQFT n t
      let F := fullPacket hn i
      let C := rfKrovi hn d t
      let L := Real.log (n/ε)
      HEq (rfProgram (n,d,t)) C ∧ C = rfFull d (6*t) F ∧
      Krovi.Fourier n (frameExtra n i) F (ε/6) ∧
      (F.length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*L^s ∧
      C.length = F.length+rfOverhead n d t ∧
      (rfOverhead n d t:ℝ) ≤ K*(n:ℝ)^3*L^5 ∧
      CleanImplements C (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
      Krovi.Accurate n d (rfExtra n d t) C ε ∧
      (C.length:ℝ) ≤ (A+K)*(n:ℝ)^3*L^(s+5) ∧
      (C.length:ℝ) ≤ (A+K)*(n:ℝ)^4*L^(s+5) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Prefix Online
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Explicit bit layout of the online controller and its strict prefix dependency -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}
open COneLaw (Lists)
open COneFlow (Prob val)
open CTwoSystem (precision)
open CBuildLists (encoded)
open ElementarySize (IsPolynomial const index)
variable {i' : ∀ q, Fin (f q)}

abbrev ppWidth (L : ℕ) := pmWidth (positiveLanes L) (precision L)
abbrev ppBase (m L : ℕ) := m*positiveLoadedWidth L
abbrev ppRegister (m L : ℕ) := ppBase m L+ppWidth L
abbrev ppFrame (m L : ℕ) := ppBase m L+(ppWidth L+1)
abbrev ppLeft (s : Lists m n) (L : ℕ) (z : Bits m) (k : ℕ) : Bits (ppWidth L) :=
  pmBits (psLeft (positiveLoadedTable L s) z k)

theorem ppWidth_pos (L : ℕ) : 0<ppWidth L := by sorry

theorem ppLoaded_pos (L : ℕ) : 0<positiveLoadedWidth L := by sorry

theorem ppBase_pos (hm : 0<m) (L : ℕ) : 0<ppBase m L := by sorry

theorem ppLeft_initial (s : Lists m n) (L : ℕ) (z : Bits m) :
    ppLeft s L z 0 = zeros (ppWidth L) := by sorry

theorem ppLeft_prefix (T : psBand m r w) (x y : Bits m) (k : ℕ)
    (he : ∀ i : Fin m, i.val<k → x i=y i) :
    psLeft T x k = psLeft T y k := by sorry

theorem ppProbability_prefix (s : Lists m n) (L : ℕ) (x y : Bits m) (i : Fin m)
    (he : ∀ j : Fin m, j.val < i.val → x j=y j) :
    positiveLoadedProbability L s x i = positiveLoadedProbability L s y i := by sorry

def ppPick (i : Fin m) (L : ℕ) : BinaryMap (ppBase m L) (positiveLoadedWidth L) :=
  BinaryMap.entry (ppLoaded_pos L) i

def ppJoint (i : Fin m) (L : ℕ) :
    BinaryMap (ppRegister m L) (ppWidth L + positiveLoadedWidth L) :=
  (BinaryMap.snd (ppBase m L) (ppWidth_pos L)).pair
    ((ppPick i L).comp (BinaryMap.fst (ppBase_pos (Nat.zero_lt_of_lt i.isLt) L) (ppWidth L)))

def ppJudge (i : Fin m) (L : ℕ) : BinaryMap (ppRegister m L) (12*L+2) :=
  (psJudge L).comp (ppJoint i L)

theorem ppJudge_run (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :
    ComputesBits (ppJudge i L) (join (psLoaded s L) (ppLeft s L z i.val))
      (code (positiveLoadedProbability L s z i)) := by sorry

def ppExtend (i : Fin m) (L : ℕ) :
    BinaryMap (ppFrame m L) ((ppWidth L + positiveLoadedWidth L)+1) :=
  let right := BinaryMap.snd (ppBase m L) (Nat.succ_pos (ppWidth L))
  let state := (BinaryMap.fst (ppWidth_pos L) 1).comp right
  let site := (ppPick i L).comp (BinaryMap.fst (ppBase_pos (Nat.zero_lt_of_lt i.isLt) L) (ppWidth L+1))
  (state.pair site).pair ((BinaryMap.snd (ppWidth L) (Nat.succ_pos 0)).comp right)

def ppNext (i : Fin m) (L : ℕ) : BinaryMap (ppFrame m L) (ppWidth L) :=
  (psStore L).comp (ppExtend i L)

theorem ppNext_run (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :
    ComputesBits (ppNext i L) (join (psLoaded s L) (join (ppLeft s L z i.val) (code (z i))))
      (ppLeft s L z (i.val+1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Prefix Init
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Initializing the sequential controller, including the empty array -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}
open COneLaw (Lists)
open COneFlow (Prob val)
open CTwoSystem (precision)
open CBuildLists (encoded)
open ElementarySize (IsPolynomial const index)
variable {i' : ∀ q, Fin (f q)}

theorem ppWidth_fast (hl : Fast l) : Fast (fun q => ppWidth (l q)) := by sorry

theorem ppBase_fast (hf : Fast f) (hl : Fast l) :
    Fast (fun q => ppBase (f q) (l q)) := by sorry

theorem ppRegister_fast (hf : Fast f) (hl : Fast l) :
    Fast (fun q => ppRegister (f q) (l q)) := by sorry

theorem ppFrame_fast (hf : Fast f) (hl : Fast l) :
    Fast (fun q => ppFrame (f q) (l q)) := by sorry

def ppInit (m L : ℕ) : BinaryMap (ppBase m L) (ppRegister m L) where
  count := 2
  rows := firstPair
  out := joinAt (ppBase m L) id (fun _ => ppBase m L)
  pos := Nat.add_pos_right _ (ppWidth_pos L)
  safe := firstPair_safe _
  ready := join_safe ((seq_safe _).weaken (Nat.le_add_right ..)) (fun _ _ => by omega)

theorem ppInit_run (s : Lists m n) (L : ℕ) (z : Bits m) :
    ComputesBits (ppInit m L) (psLoaded s L) (join (psLoaded s L) (ppLeft s L z 0)) := by sorry

theorem ppConstant_fast (hf : Fast f) : TableBits (fun q _ => f q) := by sorry

theorem ppInit_print (hf : Fast f) (hl : Fast l) :
    BinaryPrinted (fun q => ppInit (f q) (l q)) := by sorry

def ppPrepare (hm : 0<m) (L : ℕ) : BinaryMap (m*positiveRawWidth L) (ppRegister m L) :=
  (ppInit m L).comp (positiveLoad hm L)

theorem ppPrepare_run (hm : 0<m) (s : Lists m n) (L : ℕ) (z : Bits m) :
    ComputesBits (ppPrepare hm L) (positiveInputBits (encoded s L))
      (join (psLoaded s L) (ppLeft s L z 0)) := by sorry

theorem ppPrepare_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => ppPrepare (hm q) (l q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Five
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sharp physical error for the binary partition circuit -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

open COneTree (branch)
open COneRotation (ideal)
open Finset (sum_congr)

/-- The model error uses (2+√2)n units. Reserving one further unit for
the physical rotations still leaves the full five-unit error budget. -/
theorem psLoaded_four (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveLoadedProbability L s y i)) m z -
      (Real.sqrt (COneLaw.P s z) : ℂ)‖^2 ≤ (4*(n:ℝ)*scale L)^2 := by sorry

theorem psModel_error_four (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ‖psVector (psEngineWidth m L) (psLoaded s L) (psBranches s L) -
      psVector (psEngineWidth m L) (psLoaded s L) (psIdeal s)‖ ≤ 4*(n:ℝ)*scale L := by sorry

theorem psEngine_error_five (hm : 0<m) (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ‖run (psEngine hm L) (basisPad _ (psLoaded s L)) -
      psVector (psEngineWidth m L) (psLoaded s L) (psIdeal s)‖ ≤ 5*(n:ℝ)*scale L := by sorry

theorem psEngine_conditional_five {E : α → Bits t} {s₀ : α → Lists m n}
    {D : BinaryMap t (m*positiveLoadedWidth L)}
    (ht : 0<t) (hm : 0<m) (h : psQuerySpace D m (psEngineWidth m L) ≤ N)
    (hE : Function.Injective E) (hd : ∀ j, ComputesBits D (E j) (psLoaded (s₀ j) L))
    (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psQuery ht hm h (psEngine hm L)) (5*(n:ℝ)*scale L) ∧
    ∀ j, R.step (basisPad N (E j)) (psVector N (E j) (psIdeal (s₀ j))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma C.1. Contiguous input records for the unmasked list sampler -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

theorem psRawBits_injective :
    Function.Injective (positiveRawBits (L:=L)) := by sorry

theorem psRawInput_injective :
    Function.Injective (positiveInputBits (m:=m) (L:=L)) := by sorry

/-- Two tick words followed by the two boundary flags, in increasing site order. -/
structure PSRawInput (m L : ℕ) where
  data : RawInput m L

instance : Encoding (PSRawInput m L) where
  width := m*positiveRawWidth L
  code x := positiveInputBits x.data
  inj := by
    rintro ⟨x⟩ ⟨y⟩ e
    exact congrArg PSRawInput.mk (psRawInput_injective e)

def psRawControl (L : ℕ) (s : Lists m n) : PSRawInput m L := ⟨encoded s L⟩

theorem psRawControl_injective (hN : 32*n≤2^L) :
    Function.Injective (psRawControl (m:=m) (n:=n) L) := by sorry

def psRawRate (L : ℕ) :=
  positiveRawWidth L + positiveRawWidth L + positiveLoadedWidth L + 5 +
    positiveLoadFee L + psEngineFee L

def psRawListFee (L : ℕ) := 25*psRawRate L
def psRawListWidth (m L : ℕ) := m*psRawRate L

theorem psRawRate_poly : IsPolynomial psRawRate := by sorry

theorem psRawListFee_poly : IsPolynomial psRawListFee := by sorry

theorem psRawListWidth_fast (hf : Fast f) (hl : Fast l) :
    Fast (fun q => psRawListWidth (f q) (l q)) := by sorry

theorem psRawListWidth_fit (m L : ℕ) : m*positiveRawWidth L + m ≤ psRawListWidth m L := by sorry

theorem psRawSpace (hm : 0<m) (L : ℕ) :
    psQuerySpace (positiveLoad hm L) m (psEngineWidth m L) + (psEngine hm L).length ≤
      psRawListWidth m L := by sorry

theorem psRawFit (hm : 0<m) (L : ℕ) :
    psQuerySpace (positiveLoad hm L) m (psEngineWidth m L) ≤ psRawListWidth m L := by sorry

def psRawList (m L : ℕ) : Circuit (psRawListWidth m L) :=
  if hm : 0<m then psQuery (Nat.mul_pos hm (PS.raw_pos L)) hm (psRawFit hm L) (psEngine hm L)
  else []

theorem psRawList_cost (m L : ℕ) :
    psRawListWidth m L + (psRawList m L).length ≤ m*psRawListFee L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent forward and inverse laws on contiguous encodings, including the empty input -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

def psRawColumns (m n L : ℕ) (R : BlockFlow (psRawListWidth m L)) : Prop :=
  ∀ s : Lists m n, R.step
    (basisPad (psRawListWidth m L) (positiveInputBits (encoded s L)))
    (psVector (psRawListWidth m L) (positiveInputBits (encoded s L)) (psIdeal s))

theorem psRaw_empty (s : Lists 0 n) (x : Bits m) (N : ℕ) :
    psVector N x (psIdeal s) = basisPad N x := by sorry

theorem psRawList_ok (m : ℕ) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow (psRawListWidth m L), R.Implements (psRawList m L) (COne.epsilon n L) ∧
      psRawColumns m n L R := by sorry

namespace PSRaw

def reverse (R : BlockFlow N) : BlockFlow N where
  step x y := R.step y x
  zero := R.zero
  add := fun h k => R.add h k
  scale := fun b _ _ h => R.scale b h
  norm := fun h => (R.norm h).symm

theorem reverse_ok {R : BlockFlow N} {U : Circuit N} {δ : ℝ}
    (h : R.Implements U δ) : (reverse R).Implements (dagger U) δ := by sorry

end PSRaw

theorem psRawList_both (m : ℕ) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow (psRawListWidth m L), R.Implements (psRawList m L) (COne.epsilon n L) ∧
      (PSRaw.reverse R).Implements (dagger (psRawList m L)) (COne.epsilon n L) ∧
      psRawColumns m n L R := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary printers, charging the unary precision work to the emitted gates -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

namespace PSRaw

theorem length_lower (hm : 0<m) (L : ℕ) :
    L ≤ (psRawList m L).length := by sorry

theorem small_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    Uniform parameters (fun q => psRawListWidth (f q) (l q))
      (fun q => psRawList (f q) (l q)) := by sorry

theorem positive_print (hf : Fast f) (hl : Fast l) (hm : ∀ q, 0<f q) :
    Uniform parameters (fun q => psRawListWidth (f q) (l q))
      (fun q => psRawList (f q) (l q)) := by sorry

end PSRaw
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single forward and inverse generator, including width zero -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

open Polynomial (X eval_X eval_add eval_C)

private theorem lengths_eq {a b c d : ℕ} (ha : a=c) (hb : b=d) :
    (psRawList a b).length = (psRawList c d).length := by subst c d; rfl

private theorem desc_eq {a b c d q : ℕ} {s : Tape} (ha : a=c) (hb : b=d) :
    (∃ ts : List Tape, List.Forall₂ (Describes q) (psRawList a b) ts ∧
      s = unsigned (psRawListWidth a b) ++ ts.flatten) →
    (∃ ts : List Tape, List.Forall₂ (Describes q) (psRawList c d) ts ∧
      s = unsigned (psRawListWidth c d) ++ ts.flatten) := by subst c d; exact id

theorem psRawList_print (hf : Fast f) (hl : Fast l) :
    Uniform parameters (fun q => psRawListWidth (f q) (l q)) (fun q => psRawList (f q) (l q)) := by sorry

theorem psRawList_reverse_print (hf : Fast f) (hl : Fast l) :
    Uniform parameters (fun q => psRawListWidth (f q) (l q))
      (fun q => dagger (psRawList (f q) (l q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma C.1 on arbitrary coherent lists with explicitly generated inverse circuit -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

theorem lemma_C_1_generated :
    Uniform parameters (fun q : ℕ => psRawListWidth q.unpair.1 q.unpair.2)
      (fun q => psRawList q.unpair.1 q.unpair.2) ∧
    Uniform parameters (fun q : ℕ => psRawListWidth q.unpair.1 q.unpair.2)
      (fun q => dagger (psRawList q.unpair.1 q.unpair.2)) ∧
    IsPolynomial psRawListFee ∧
    (∀ m L, psRawListWidth m L + (psRawList m L).length ≤ m*psRawListFee L) ∧
    ∀ m n L, 32*n≤2^L → ∃ R : BlockFlow (psRawListWidth m L),
      R.Implements (psRawList m L) (COne.epsilon n L) ∧
      (PSRaw.reverse R).Implements (dagger (psRawList m L)) (COne.epsilon n L) ∧
      psRawColumns m n L R := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Five Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The accumulated error for all routed key digits at either set of contents -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

theorem psDigit_ok_five (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psDigit hn d hh c hW) (5*(n:ℝ)*scale L) ∧
    ∀ (J : Tableau n d) (K : Keys n h), R.step (basisPad N (psSource J K))
      (psVector N (psSource J K) (psIdeal (RefineLists.lists (psOrderSites c J) K))) := by sorry

theorem psLayer_ok_five (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psLayer hn d hh c hW) (5*(n:ℝ)*scale L) ∧
    ∀ (J : Tableau n d) (K : Keys n h), R.step (basisPad N (psSource J K))
      (psAccumBranch N c J K) := by sorry

theorem psKeysProgram_ok_five (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N)
    (hl : 32*n≤2^L) :
    ∃ R : BlockFlow N,
      R.Implements (psKeysProgram hn d L c hW) (↑(4*L:ℕ)*(5*(n:ℝ)*scale L)) ∧
      ∀ J : Tableau n d, R.step (basisPad N (decodeData J)) (psAccumState N (4*L) c J) := by sorry

theorem psKeysProgram_close_five (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N)
    (hl : 32*n≤2^L) :
    psKeysClose n d (4*L) c (psKeysProgram hn d L c hW) (↑(4*L:ℕ)*(5*(n:ℝ)*scale L)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Least
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The least admissible power of two for every real precision -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

/-- The integer request specifies the threshold for Algorithm 4.2 directly. -/
def psThreshold (n : ℕ) (ε : ℝ) := ⌈32*(n:ℝ)/ε⌉₊
def psLeast (q : ℕ) := Nat.clog 2 q

theorem psLeast_small {f : ℕ → ℕ} (h : Fast f) : Small (fun i => psLeast (f i)) := by sorry

theorem psLeast_minimum (n : ℕ) (ε : ℝ) :
    IsLeast {N : ℕ | 32*(n:ℝ)/ε ≤ N ∧ ∃ j : ℕ, N = 2^j} (2^psLeast (psThreshold n ε)) := by sorry

theorem psLeast_size (n : ℕ) (ε : ℝ) :
    32*(n:ℝ)/ε ≤ (2:ℝ)^psLeast (psThreshold n ε) := by sorry

theorem psLeast_capacity (n : ℕ) (he : 0<ε) (hu : ε≤1/10) :
    32*n≤2^psLeast (psThreshold n ε) := by sorry

theorem psLeast_dominated (n : ℕ) (ε : ℝ) :
    psLeast (psThreshold n ε) ≤ psClock n (6*⌈1/ε⌉₊) := by sorry

theorem psThreshold_reciprocal (n q : ℕ) :
    psLeast (psThreshold n (1/(q:ℝ))) = psExactClock n q := by sorry

end FourierSchur.SmallUniform

end
end
