import Reference.Interactions.CollectiveSimulation
import Reference.ExteriorPowers.ExteriorDualWoven
import Reference.Recursion.RecursionNodeBatch
import Reference.AlphabetCircuits.Port
import Reference.PulseCircuits.VacuaPrint
import Reference.SparsePulses.Resources
import Reference.ExteriorPowers.ExteriorDualRow
import Reference.PulseGeneration.Trace
import Reference.AlphabetCircuits.ActiveKeysJoint

-- Exterior Join Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joint words as actual states, from the compact layout to the standard 7.1 call. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}

def compact (q : W p) (v : HaarPair.Joint k l j) : Space (short p k l j) :=
  ∑ i : Word k j × Word l j, v i • ket (raw q i.1 i.2)

def key (K : ℕ) (hb : 0<b) (q : W p) (i : Word k b × Word l b) :=
  nativeCode (ctrl K k l q) (double K hb i.1 i.2)

theorem key_inj (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (q : W p) :
    Function.Injective (key (k:=k) (l:=l) K hb q) := by sorry

def tablet (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (q : W p) :
    HaarPair.Joint k l b →ₗᵢ[ℂ] Space (nativeWidth p K b) where
  toFun v := ∑ i, v i • ket (key K hb q i)
  map_add' v w := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum]
  norm_map' v := ShuffleLift.norm_basis _ (key_inj hk hl hb q) (fun i => v i)

def prepared (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (q : W p) :
    HaarPair.Joint k l b →ₗᵢ[ℂ] Space (wide p K b) :=
  (attach (code q) (mask K k)).comp (tablet hk hl hb q)

theorem prepared_read (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (q : W p)
    (v : HaarPair.Joint k l b) :
    prepared hk hl hb q v = ∑ i, v i • ket (active K hb q i.1 i.2) := by sorry

theorem prepared_pad (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (h : j ≤ b) (q : W p)
    (v : HaarPair.Joint k l j) :
    prepared hk hl hb q (padJoint k l (Fin.castLEEmb h) v) =
      ∑ i, v i • ket (toCall K hb h q i.1 i.2) := by sorry

theorem transfer_joint (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (h : j ≤ b)
    (q : W p) (v : HaarPair.Joint k l j) :
    run (transfer p hk hl h) (ReachPad (by unfold transferWidth;omega) (compact q v)) =
      ReachPad (by unfold transferWidth;omega)
        (prepared hk hl hb q (padJoint k l (Fin.castLEEmb h) v)) := by sorry

theorem compact_long (f : ExteriorDual.Vector k r) (q : W p) :
    compact q (woven k r f) =
      ∑ w : ExteriorDual.Letters k r,
        tagged (join (code q) (code (digitInput w))) (longSlice f w) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Double
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Duplicate the retained left mask. Its factor of two exactly cancels
the normalization of the two-letter primitive. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}

def double (c : Controls p 1) : Controls p 4 :=
  (c.1,c.2.1,(fun i => if i.val < 2 then c.2.2.1 0 else false),
    (fun i => if i.val = 0 then c.2.2.2 0 else false))

theorem double_inj : Function.Injective (double (p:=p)) := by sorry

theorem left_card (c : Controls p 1) :
    (left (double c)).card = 2*(left c).card := by sorry

theorem right_card (c : Controls p 1) :
    (right (double c)).card = (right c).card := by sorry

theorem fits_small {b : ℕ} {s : Finset (Fin n)} (h : s.card ≤ b)
    (v : EuclideanSpace ℂ (Word n j)) : fits b s v := by sorry

theorem double_fits (c : Controls p 1) (v : Words 4 2) :
    fits 2 (left (double c)) v ∧ fits 2 (right (double c)) v := by sorry

theorem factor_double (c : Controls p 1) (t : ℝ) :
    factor 2 (left (double c)).card (right (double c)).card t =
      factor 1 (left c).card (right c).card t := by sorry

end FourierSchur.MainSwap.One

end
end

-- Exterior Mask Supply Paid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Real implementation of the H⁺ calls. Retain the complete invoice and the expanded lengths on the same physical circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified
open Model (Circuit dagger)
open EffectiveLibraryBits (Fast)
open OriginalAlphabet.GridPrinter (fmul)
open ExteriorJoin (SwapAction)
variable {c T s e : ℕ}

open PulseSlot.Variable.Physical.Digit (recorded)

theorem relax {F : Circuit n} {δ ε : ℝ} (h : SwapAction F p K b δ) (he : δ ≤ ε) :
    SwapAction F p K b ε := by sorry

def Paid (G R : Polynomial ℕ) (s b T : ℕ) (U : Σ n, Circuit n) : Prop :=
  let d := scale 4*(s*T)
  let z := request d (b^2) b b
  recorded (pool 1 10 growthRate (b^2) b d) U.2 (bitsAt 1 10 d) (b^2) b b
      (G.eval d) (precisionAt 1 10 d) (callsAt 1 10 growthRate z) ∧
    U.1 + U.2.length + (dagger U.2).length ≤ b^2 * (b^3 * (G+2*(G+G*R)).eval d)

theorem supply_paid :
    ∃ (c s e : ℕ) (V : Family) (G R : Polynomial ℕ), 32 ≤ c ∧ 1 ≤ s ∧
      (∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) ∧
      ∀ b T : ℕ, 0 < b → 0 < T → (b:ℝ) ≤ Real.exp (2*T) →
        (V b T).1 ≤ b^2*(s*T)^e ∧
        SwapAction (V b T).2 (c*T) (b^2) b (Real.exp (-(T:ℝ))) ∧
        Paid G R s b T (V b T) := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Address TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary wire arithmetic on all expanded rows. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open EffectiveLibraryBinary (nat_sub nat_eq)
variable {W O Z M : ℕ → ℕ}

def addr (o R w z : ℕ) :=
  if z%(w+1) = 0 then o + z/(w+1)
  else R + ((z%(w+1)-1) + w*(z/(w+1)))

theorem live_addr (h : o+m ≤ R) (i : Fin (m*(w+1))) :
    (live h w i).val = addr o R w i.val := by sorry

theorem addr_fast (ho : Fast O) (hz : Fast Z) (hw : Fast W) :
    Fast (fun u : ℕ × ℕ => addr (O u.1) (Z u.1) (W u.1) u.2) := by sorry

def sweep (h : o+m ≤ R) (V : Circuit (w+1)) : Circuit (R+m*w) :=
  place (localLayout (live h w)) (bank (fun _ : Fin m => V))

theorem sweep_uniform (ho : Fast O) (hz : Fast Z) (hw : Fast W) (hm : Fast M)
    (hp : ∀ z, 0 < M z) (h : ∀ z, O z + M z ≤ Z z)
    {V : ∀ z, Circuit (W z+1)}
    (hv : Uniform parameters _ V) (hl : ∀ z, 0 < (V z).length) :
    Uniform parameters (fun z => Z z + M z * W z) (fun z => sweep (h z) (V z)) := by sorry

theorem sweep_length (h : o+m ≤ R) (V : Circuit (w+1)) :
    (sweep h V).length = m*V.length := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Directory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reversible sorted directory in the one-mode special case.
The nonzero payload is a single occupied set-0 mode. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open Directory (prefixSize size imageBits exposed)
open GroupFlat (glue words)
open SmallUniform (flatWidth scratchSize)

abbrev headEnd (m K p : ℕ) := prefixSize K p + size m p 1 + 1
def offset (m K p : ℕ) := headEnd m K p + m*(p+1)
abbrev directoryBits (m K p : ℕ) := Directory.room m K p 1

theorem fits_payload (m K p : ℕ) : offset m K p + m ≤ directoryBits m K p := by sorry

def endBits (a : Frame p 1 m K) :=
  GroupFlat.state (prefixSize K p) (size m p 1) (Directory.work m K p 1)
    (words (PulseSparse.codeQ a.q)) (fun _ => false) (exposed a)

def payload (a : Frame p 1 m K) (i : Fin m) : Bool :=
  ((opened a).2.1 i).2.val.testBit 0

theorem end_payload (a : Frame p 1 m K) (i : Fin m) (j : Fin (directoryBits m K p))
    (hj : j.val = offset m K p + i.val) : endBits a j = payload a i := by sorry

def aligned (a b : Frame p 1 m K) : Prop :=
  a.q = b.q ∧ blocked a = blocked b ∧
  (fun j => ((opened a).2.1 j).1) = (fun j => ((opened b).2.1 j).1)

theorem end_stable {a b : Frame p 1 m K} (hab : aligned a b) (j : Fin (directoryBits m K p))
    (hj : ∀ i : Fin m, j.val ≠ offset m K p + i.val) : endBits a j = endBits b j := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A retained call in the presence of an unmodified time and occupancy prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}

def called (p K : ℕ) (U : Circuit N) : Circuit (headBits p K + N) := carry (headBits p K) U

def tailMap (hN : nativeWidth p K b ≤ N) (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b)
    (q : W p) : HaarPair.Joint k l b →ₗᵢ[ℂ] Space N :=
  (ReachPad hN).comp (tablet hk hl hb q)

def board (hN : nativeWidth p K b ≤ N) (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b)
    (q : W p) : HaarPair.Joint k l b →ₗᵢ[ℂ] Space (headBits p K + N) :=
  (attach (code q) (mask K k)).comp (tailMap hN hk hl hb q)

theorem prepared_board (hN : nativeWidth p K b ≤ N) (hk : k ≤ K) (hl : l ≤ K)
    (hb : 0<b) (q : W p) (x : HaarPair.Joint k l b) :
    ReachPad (Nat.add_le_add_left hN (headBits p K)) (prepared hk hl hb q x) =
      board hN hk hl hb q x := by sorry

theorem tail_error (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (ht : |t| ≤ 1) (x : HaarPair.Space k l b b) :
    ‖run U (tailMap hN hk hl hb (quant p t) x.val) -
        tailMap hN hk hl hb (quant p t) (evolution k l b b false t x).val‖ ≤ ε * ‖x‖ := by sorry

theorem called_error (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (ht : |t| ≤ 1) (x : HaarPair.Space k l b b) :
    ‖run (called p K U) (board hN hk hl hb (quant p t) x.val) -
        board hN hk hl hb (quant p t) (evolution k l b b false t x).val‖ ≤ ε * ‖x‖ := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct readout of the physical control and letter bit layout. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields mask_read field_read)
open BitCircuit (code)
open Reach (leading)
open NandCompiler (join_left join_right)
open OriginalAlphabet.Hot (rows)

def fetch (x : Bits n) (i : ℕ) : Bool := if h : i < n then x ⟨i,h⟩ else false

theorem fetch_fin (x : Bits n) (i : Fin n) : fetch x i.val = x i := by sorry

theorem fetch_join (x : Bits n) (y : Bits m) (i : ℕ) :
    fetch (join x y) i = if i < n then fetch x i else fetch y (i-n) := by sorry

theorem mask_fin (z : Controls p K) (i : Fin (K+K)) :
    fetch (masksAt z) i.val = join z.2.2.1 z.2.2.2 i := by sorry

theorem mask_fetch (z : Controls p K) (i : ℕ) :
    fetch (masksAt z) i = if i < K then fetch z.2.2.1 i else fetch z.2.2.2 (i-K) := by sorry

theorem fetch_blank (K : ℕ) (a : Fin j) (ha : a.val = 0) (i : ℕ) :
    fetch (fields (K:=K) (monoWord (K+K) a)) i = false := by sorry

end FourierSchur.MainSwap.One

end
end

-- Main Swap Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Three CNOTs move a right mask to a blank target and duplicate the left mask. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}

def scatter {a b d : Fin N} (hab : a ≠ b) (hbd : b ≠ d) : Circuit N :=
  [controlNot b d hbd] ++ [controlNot d b hbd.symm] ++ [controlNot a b hab]

theorem scatter_run {a b d : Fin N} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (x : Bits N) (hd : x d = false) :
    run (scatter hab hbd) (ket x) =
      ket (Function.update (Function.update x d (x b)) b (x a)) := by sorry

theorem scatter_uniform {W : ℕ → ℕ} {a b d : ∀ z, Fin (W z)}
    (hW : Fast W) (ha : Fast (fun z => (a z).val)) (hb : Fast (fun z => (b z).val))
    (hd : Fast (fun z => (d z).val)) (hab : ∀ z, a z ≠ b z) (hbd : ∀ z, b z ≠ d z) :
    Generation.Uniform parameters W (fun z => scatter (hab z) (hbd z)) := by sorry

end FourierSchur.MainSwap.One

end
end

-- Main Swap Sections
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Embed coherent superpositions of all the retained-length controls;
the scalar pulse commutes with the embedding. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}

def val (v : Sections p 1 1) (c : Controls p 1) := v c (monoWord 2 0)

theorem recover (v : Sections p 1 1) (c : Controls p 1) :
    v c = val v c • mono 2 (0 : Fin 1) := by sorry

def lift (v : Sections p 1 1) : Sections p 4 2 :=
  Function.extend double (fun c => val v c • mono 8 (0:Fin 2)) 0

theorem lift_at (v : Sections p 1 1) (c : Controls p 1) :
    lift v (double c) = val v c • mono 8 (0:Fin 2) := by sorry

theorem lift_off (v : Sections p 1 1) {d : Controls p 4} (hd : d ∉ Set.range double) :
    lift v d = 0 := by sorry

theorem inherited (v : Sections p 1 1) {d : Controls p 4} (hd : lift v d ≠ 0) :
    ∃ c, double c = d ∧ v c ≠ 0 := by sorry

theorem legal {v : Sections p 1 1} (hv : Supported 1 v) : Supported 2 (lift v) := by sorry

theorem amplitude {v : Sections p 1 1} (t : ℝ) (h : ∀ c, v c ≠ 0 → c.2.1 = false)
    (c : Controls p 1) :
    val (pulse 1 (fun _ => t) v) c =
      val v c * factor 1 (left c).card (right c).card t := by sorry

theorem commute {v : Sections p 1 1} (t : ℝ) (h : ∀ c, v c ≠ 0 → c.2.1 = false) :
    pulse 2 (fun _ => t) (lift v) = lift (pulse 1 (fun _ => t) v) := by sorry

end FourierSchur.MainSwap.One

end
end

-- Exterior Mask Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same native H⁺ implementation supplies all binary dimension and precision families. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified
open Model (Circuit dagger)
open EffectiveLibraryBits (Fast)
open OriginalAlphabet.GridPrinter (fmul)
open ExteriorJoin (SwapAction)
variable {c T s e : ℕ}

theorem supply :
    ∃ (c s e : ℕ) (V : ℕ → ℕ → Σ n, Circuit n), 32 ≤ c ∧ 1 ≤ s ∧
      (∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) ∧
      ∀ b T : ℕ, 0 < b → 0 < T → (b:ℝ) ≤ Real.exp (2*T) →
        (V b T).1 ≤ b^2*(s*T)^e ∧
        SwapAction (V b T).2 (c*T) (b^2) b (Real.exp (-(T:ℝ))) := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Payload
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decompose the expanded storage into active rows and untouched bits.
The untouched bits depend only on the address frame and overflow flag. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right)
open Control (pack_left pack_right)

def layer (m K p w : ℕ) := localLayout (live (fits_payload m K p) w)
abbrev span (m K p w : ℕ) := directoryBits m K p + m*w

def active (a : Frame p 1 m K) (X : Fin m → Bits w) (i : Fin m) : Bits (w+1) :=
  Fin.cons (payload a i) (X i)

def linearize (X : Fin m → Bits w) : Bits (m*w) :=
  (GridTensorCore.read (Hot.rows m w)).symm X

theorem linearize_read (X : Fin m → Bits w) (i : Fin m) (j : Fin w) :
    linearize X (finProdFinEquiv (i,j)) = X i j := by sorry

def record (a : Frame p 1 m K) (X : Fin m → Bits w) : Bits (span m K p w) :=
  join (endBits a) (linearize X)

theorem record_active (a : Frame p 1 m K) (X : Fin m → Bits w) (j : Fin (m*(w+1))) :
    record a X (layer m K p w (.inl j)) = linearize (active a X) j := by sorry

abbrev residualBits (m K p w : ℕ) := BinaryQFT.auxCount (live (fits_payload m K p) w)
def spectator (a : Frame p 1 m K) (w : ℕ) : Bits (residualBits m K p w) :=
  fun j => record a (fun _ => zeros w) (layer m K p w (.inr j))

theorem no_overlap (j : Fin (residualBits m K p w)) (i : Fin m) (c : Fin (w+1)) :
    layer m K p w (.inr j) ≠ rowWire (fits_payload m K p) i c := by sorry

theorem record_spectator {a b : Frame p 1 m K} (hab : aligned a b) (X : Fin m → Bits w)
    (j : Fin (residualBits m K p w)) :
    record a X (layer m K p w (.inr j)) = spectator b w j := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete b/r-fold call on the retained clock, including its scalar correction. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open PulseSlot.Variable.Physical.Vacua.Print (marked marked_run marked_cost marked_uniform)
open ExteriorDual (alphabet target forSwap dualInput forSwap_norm dualInput_norm
  same_norm same_precision same_swap)

def repeatGate (p K m : ℕ) (dual : Bool) (U : Circuit N) : Circuit (headBits p K+N) :=
  if dual then stepCircuit p K m N (marked (called p K U))
  else chain m (marked (called p K U))

theorem mask_count (hk : k ≤ K) : occupiedCount (mask K k) = k := by sorry

def adjust (dual : Bool) (f : ExteriorDual.Vector k r) :=
  if dual then unstar f else f

def embed (h : r+r ≤ b) (dual : Bool) (f : ExteriorDual.Vector k r) :=
  padJoint k (r*r) (alphabet h) (woven k r (adjust dual f))

theorem repeated_sum (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : r*r ≤ K) (hb : 0<b) (ht : |t| ≤ 1)
    (m : ℕ) (x : HaarPair.Space k (r*r) b b) :
    let v := fun i => board hN hk hl hb (quant p t) (unscaled k b r i t x).val
    ∑ i ∈ Finset.range m, ‖run (marked (called p K U)) (v i) - v (i+1)‖ ≤
      m * ε * ‖x‖ := by sorry

theorem repeated_swap (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : r*r ≤ K) (hb : 0<b) (ht : |t| ≤ 1)
    (h : r+r ≤ b) (hr : 0<r) (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    {f : ExteriorDual.Vector k r} (hf : supported f) (hd : dataWidth D f) :
    ‖run (repeatGate p K m false U) (board hN hk hl hb (quant p t) (embed h false f)) -
      board hN hk hl hb (quant p t) (embed h false (pulse k r false t f))‖ ≤
      m * ε * ‖f‖ := by sorry

def tariff (p k m : ℕ) (ε : ℝ) := (m:ℝ) * ε + ((2:ℝ)^p)⁻¹ * k

theorem repeated_error (hU : SwapAction U p K b ε) (hN : nativeWidth p K b ≤ N)
    (hk : k ≤ K) (hl : r*r ≤ K) (hb : 0<b) (ht : |t| ≤ 1)
    (h : r+r ≤ b) (hr : 0<r) (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    {f : ExteriorDual.Vector k r} (hf : supported f) (hd : dataWidth D f) (dual : Bool) :
    ‖run (repeatGate p K m dual U) (board hN hk hl hb (quant p t) (embed h dual f)) -
      board hN hk hl hb (quant p t) (embed h dual (pulse k r dual t f))‖ ≤
      tariff p k m ε * ‖f‖ := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Native wire equations, including the polarity and the full signed clock. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields mask_read field_read)
open BitCircuit (code)
open Reach (leading)
open NandCompiler (join_left join_right)
open OriginalAlphabet.Hot (rows)

def heading (z : Controls p K) (i : ℕ) : Bool :=
  if i < 2*p+4 then fetch (code z.1) i else z.2.1

def offset (p : ℕ) := 2*p+5

theorem fetch_mono (z : Controls p K) (a : Fin j) (ha : a.val = 0) (i : ℕ) :
    fetch (nativeCode z (monoWord _ a)) i =
      if i < offset p then heading z i else fetch (masksAt z) (i-offset p) := by sorry

def smallBits (N : ℕ) (c : Controls p 1) :=
  leading N (nativeCode c (monoWord _ (0:Fin 1)))

def bigBits (N : ℕ) (c : Controls p 1) :=
  leading N (nativeCode (double c) (monoWord _ (0:Fin 2)))

theorem smallAt (c : Controls p 1) (i : Fin N) :
    smallBits N c i =
      if i.val < offset p then heading c i.val
      else if i.val = offset p then c.2.2.1 0
      else if i.val = offset p + 1 then c.2.2.2 0 else false := by sorry

theorem bigAt (c : Controls p 1) (i : Fin N) :
    bigBits N c i =
      if i.val < offset p then heading c i.val
      else if i.val = offset p ∨ i.val = offset p + 1 then c.2.2.1 0
      else if i.val = offset p + 4 then c.2.2.2 0 else false := by sorry

end FourierSchur.MainSwap.One

end
end

-- Main Swap Expand
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expansion of both physical states over the original coherent controls. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}

theorem native_one (v : Sections p 1 1) :
    nativeState v =
      ∑ c : Controls p 1, val v c • ket (nativeCode c (monoWord _ (0:Fin 1))) := by sorry

theorem native_two (v : Sections p 1 1) :
    nativeState (lift v) =
      ∑ c : Controls p 1, val v c • ket (nativeCode (double c) (monoWord _ (0:Fin 2))) := by sorry

end FourierSchur.MainSwap.One

end
end

-- Exterior Dual Process
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reversible stage consists of sorted union, one bank of pulses,
and the adjoint directory circuit. Each allowed post-pulse mode pattern
has the same spectator ancillas as its initial frame. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right)
open Control (pack_left pack_right)

def prepare (m K p w : ℕ) : Circuit (span m K p w) :=
  place (flat (directoryBits m K p) (m*w)) (Directory.circuit m K p 1)

def process (m K p : ℕ) (V : Circuit (w+1)) : Circuit (span m K p w) :=
  prepare m K p w ++ sweep (fits_payload m K p) V ++ dagger (prepare m K p w)

def store (a : Frame p 1 m K) (X : Fin m → Bits w) : Space (span m K p w) :=
  slot (flat (directoryBits m K p) (m*w)) (linearize X) (Directory.start a)

def encodeFrame (a : Frame p 1 m K) (w : ℕ) :
    Space (m*(w+1)) →ₗᵢ[ℂ] Space (span m K p w) :=
  (run (prepare m K p w)).symm.toLinearIsometry.comp
    (slot (layer m K p w) (spectator a w))

theorem store_ready (a : Frame p 1 m K) (X : Fin m → Bits w) :
    run (prepare m K p w) (store a X) = ket (record a X) := by sorry

theorem frame_row {a b : Frame p 1 m K} (h : aligned a b) (X : Fin m → Bits w) :
    encodeFrame b w (ket (linearize (active a X))) = store a X := by sorry

theorem frame_base (a : Frame p 1 m K) (X : Fin m → Bits w) :
    encodeFrame a w (ket (linearize (active a X))) = store a X := by sorry

theorem frame_changed (a : Frame p 1 m K) (X : Fin m → Bits w)
    (F : ∀ q : PulseSparse.Requests p K, PulseSparse.Local q 1 → PulseSparse.Local q 1) :
    encodeFrame a w (ket (linearize (active (PulseSparse.change F a) X))) =
      store (PulseSparse.change F a) X := by sorry

theorem encoded_at (a : Frame p 1 m K) (v : Space (m*(w+1))) :
    run (prepare m K p w) (encodeFrame a w v) =
      slot (layer m K p w) (spectator a w) v := by sorry

theorem process_run (a : Frame p 1 m K) (V : Circuit (w+1)) (v : Space (m*(w+1))) :
    run (process m K p V) (encodeFrame a w v) =
      encodeFrame a w (run (bank (fun _ : Fin m => V)) v) := by sorry

theorem process_reverse (a : Frame p 1 m K) (V : Circuit (w+1)) (v : Space (m*(w+1))) :
    run (dagger (process m K p V)) (encodeFrame a w (run (bank (fun _ : Fin m => V)) v)) =
      encodeFrame a w v := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Entrance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reversible input conversion. All working registers start and finish in the zero state. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open ExteriorCompress (total hodge physical_open loaded)
open ExteriorDual (pulse_degree)
open OriginalAlphabet.ClockLift.Stripe (pad)

abbrev front (p k r : ℕ) := timeBits p+k*bits (r+r)
abbrev baseWidth (p k r : ℕ) := front p k r + total r
abbrev inputWidth (p k r : ℕ) := short p k (r*r) (r+r)

theorem fit (p k r : ℕ) : inputWidth p k r ≤ baseWidth p k r := by sorry

def phaseGate (p k : ℕ) (hr : 0<r) (dual : Bool) : Circuit (baseWidth p k r) :=
  if dual then carry (front p k r) (hodge hr) else []

theorem phase_run (q : W p) (hr : 0<r) (dual : Bool) {f : ExteriorDual.Vector k r}
    (hf : supported f) :
    run (phaseGate p k hr dual) (ReachPad (fit p k r) (compact q (woven k r f))) =
      ReachPad (fit p k r) (compact q (woven k r (adjust dual f))) := by sorry

theorem widen_exact {D₁ D₂ : ℕ} (h : n ≤ M) (i : D₁ ≤ n) (j : D₂ ≤ n)
    (h₁ : D₁ ≤ M) (h₂ : D₂ ≤ M)
    {V : Circuit n} {x : Space D₁} {y : Space D₂}
    (he : run V (ReachPad i x) = ReachPad j y) :
    run (widen h V) (ReachPad h₁ x) = ReachPad h₂ y := by sorry

abbrev area (p k K r b N : ℕ) :=
  baseWidth p k r + transferWidth p k (r*r) K (r+r) b + (headBits p K + N)

theorem fit_area (p k K r b N : ℕ) : inputWidth p k r ≤ area p k K r b N := by sorry

theorem fit_wide (p k K r b N : ℕ) : wide p K b ≤ area p k K r b N := by sorry

def entrance (p N : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) : Circuit (area p k K r b N) :=
  widen (by unfold area;omega) (phaseGate p k hr dual) ++
  widen (by unfold area;omega) (transfer p hk hl h)

def issued (K b N : ℕ) (q : W p) (f : ExteriorDual.Vector k r) :=
  ReachPad (fit_area p k K r b N) (compact q (woven k r f))

theorem entrance_run (N : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K)
    (h : r+r ≤ b) (hb : 0<b) (dual : Bool) (q : W p) {f : ExteriorDual.Vector k r}
    (hf : supported f) :
    run (entrance p N hr hk hl h dual) (issued K b N q f) =
      ReachPad (fit_wide p k K r b N) (prepared hk hl hb q (embed h dual f)) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Exterior Join Repeat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Repetition uses the actual supplied list, even when that list is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open PulseSlot.Variable.Physical.Vacua.Print (marked marked_run marked_cost marked_uniform)
open ExteriorDual (alphabet target forSwap dualInput forSwap_norm dualInput_norm
  same_norm same_precision same_swap)
open DigitalPulse.Edge.Guard (Trace primitive inverted both_sides)
open OriginalAlphabet.GridPrinter (fadd fmul)
open TMAdjoint (uniform_append uniform_dagger)

theorem repeat_trace (p K m : ℕ) (dual : Bool) (U : Circuit N) :
    Trace U (repeatGate p K m dual U) m := by sorry

theorem head_pos (p K N : ℕ) : 0 < headBits p K+N := by sorry

theorem repeat_length (p K m : ℕ) (dual : Bool) (U : Circuit N) :
    (repeatGate p K m dual U).length =
      m*(U.length+2) + (if dual then K*(p+3) else 0) := by sorry

theorem repeat_fee (p K m : ℕ) (dual : Bool) (U : Circuit N) :
    (repeatGate p K m dual U).length ≤ m*(U.length+2)+K*(p+3) := by sorry

variable {P H C A : ℕ → ℕ}

theorem repeat_print {V : ∀ z, Circuit (A z)} (hp : Fast P) (hk : Fast H)
    (hm : Fast C) (hn : Fast A) (hkp : ∀ z, 0<H z)
    (hu : Uniform parameters A V) (dual : Bool) :
    Uniform parameters (fun z => headBits (P z) (H z)+A z)
      (fun z => repeatGate (P z) (H z) (C z) dual (V z)) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The three active physical addresses are independent of the signed time,
and all remaining bits coincide in the two frame conventions. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}
open TMAdjoint (uniform_append uniform_dagger)
variable {h : nativeWidth p 4 2 ≤ N} {W P : ℕ → ℕ}

theorem enough (h : nativeWidth p 4 2 ≤ N) : offset p + 4 < N := by sorry

theorem room (h : nativeWidth p 4 2 ≤ N) : nativeWidth p 1 1 ≤ N := by sorry

def a (h : nativeWidth p 4 2 ≤ N) : Fin N := ⟨offset p,by have := enough h; omega⟩
def b (h : nativeWidth p 4 2 ≤ N) : Fin N := ⟨offset p + 1,by have := enough h; omega⟩
def d (h : nativeWidth p 4 2 ≤ N) : Fin N := ⟨offset p + 4,enough h⟩

theorem ab (h : nativeWidth p 4 2 ≤ N) : a h ≠ b h := by sorry

theorem bd (h : nativeWidth p 4 2 ≤ N) : b h ≠ d h := by sorry

theorem ad (h : nativeWidth p 4 2 ≤ N) : a h ≠ d h := by sorry

def frame (h : nativeWidth p 4 2 ≤ N) : Circuit N := scatter (ab h) (bd h)

theorem frame_bits (h : nativeWidth p 4 2 ≤ N) (c : Controls p 1) :
    run (frame h) (ket (smallBits N c)) = ket (bigBits N c) := by sorry

theorem frame_state (h : nativeWidth p 4 2 ≤ N) (v : Sections p 1 1) :
    run (frame h) (ReachPad (room h) (nativeState v)) = ReachPad h (nativeState (lift v)) := by sorry

theorem frame_uniform (hw : Fast W) (hp : Fast P)
    (h : ∀ z, nativeWidth (P z) 4 2 ≤ W z) :
    Generation.Uniform parameters W (fun z => frame (h z)) := by sorry

end FourierSchur.MainSwap.One

end
end

-- Exterior Dual Process TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One two-way Turing printer for a complete sparse stage.  The number of
rows counted is the allocated capacity, independent of the active data. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open Guard (Trace primitive)
variable {W M L P : ℕ → ℕ}

theorem offset_fast (hm : Fast M) (hk : Fast L) (hp : Fast P) :
    Fast (fun z => offset (M z) (L z) (P z)) := by sorry

theorem process_print (hm : Fast M) (hk : Fast L) (hp : Fast P) (hw : Fast W)
    (hm₁ : ∀ z, 0 < M z) {V : ∀ z, Circuit (W z+1)}
    (hv : Uniform parameters _ V) (hl : ∀ z, 0 < (V z).length) :
    let D := fun z => span (M z) (L z) (P z) (W z)
    let F := fun z => process (M z) (L z) (P z) (V z)
    Fast D ∧ Uniform parameters D F ∧ Uniform parameters D (fun z => dagger (F z)) := by sorry

theorem process_length (m K p : ℕ) (V : Circuit (w+1)) :
    (process m K p V).length = 2*(Directory.circuit m K p 1).length+m*V.length := by sorry

theorem process_trace {T : Circuit n} {V : Circuit (w+1)} (m K p : ℕ)
    {q : ℕ} (h : Trace T V q) : Trace T (process m K p V) (m*q) := by sorry

theorem process_price (V : Circuit (w+1)) (h : 0 < m+K)
    (hw : PulseRoute.widthN (m+K) ≤ R) (hp : p+1 ≤ R) :
    (process m K p V).length ≤ 2*(m+K)*Directory.toll R + m*V.length := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete physical word circuit, with both workspaces and uncomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open ExteriorCompress (total hodge physical_open loaded)
open ExteriorDual (pulse_degree)
open OriginalAlphabet.ClockLift.Stripe (pad)
open DigitalPulse.Edge.Guard (Trace primitive inverted both_sides)
open OriginalAlphabet.GridPrinter (fadd fmul)
open TMAdjoint (uniform_append uniform_dagger)

theorem fit_called (p k K r b N : ℕ) : headBits p K+N ≤ area p k K r b N := by sorry

def full (p m : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K)
    (h : r+r ≤ b) (dual : Bool) (U : Circuit N) : Circuit (area p k K r b N) :=
  entrance p N hr hk hl h dual ++
  widen (fit_called p k K r b N) (repeatGate p K m dual U) ++
  dagger (entrance p N hr hk hl h dual)

theorem entrance_board (hN : nativeWidth p K b ≤ N) (hr : 0<r) (hk : k ≤ K)
    (hl : r*r ≤ K) (h : r+r ≤ b) (hb : 0<b) (dual : Bool) (q : W p)
    {f : ExteriorDual.Vector k r} (hf : supported f) :
    run (entrance p N hr hk hl h dual) (issued K b N q f) =
      ReachPad (fit_called p k K r b N) (board hN hk hl hb q (embed h dual f)) := by sorry

theorem full_error (hU : SwapAction U p K b ε)
    (hk : k ≤ K) (hl : r*r ≤ K) (h : r+r ≤ b) (hr : 0<r)
    (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    {f : ExteriorDual.Vector k r} (hf : supported f) (hd : dataWidth D f)
    (ht : |t| ≤ 1) (dual : Bool) :
    ‖run (full p m hr hk hl h dual U) (issued K b N (quant p t) f) -
      issued K b N (quant p t) (pulse k r dual t f)‖ ≤ tariff p k m ε * ‖f‖ := by sorry

theorem full_trace (p m : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K)
    (h : r+r ≤ b) (dual : Bool) (U : Circuit N) :
    Trace U (full p m hr hk hl h dual U) m := by sorry

theorem full_reference {I : Type} (hU : SwapAction U p K b ε) (he : 0 ≤ ε)
    (hk : k ≤ K) (hl : r*r ≤ K) (h : r+r ≤ b) (hr : 0<r)
    (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    (f : I → ExteriorDual.Vector k r) (hf : ∀ i, supported (f i))
    (hd : ∀ i, dataWidth D (f i)) (t : I → ℝ)
    (ht : ∀ i, |t i| ≤ 1) (dual : Bool) (hn : HasSum (fun i => ‖f i‖^2) 1) :
    let V := full p m hr hk hl h dual U
    let x := fun i => issued K b N (quant p (t i)) (f i)
    let y := fun i => issued K b N (quant p (t i)) (pulse k r dual (t i) (f i))
    let E := fun i => ‖run V (x i)-y i‖^2
    let F := fun i => ‖run (dagger V) (y i)-x i‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ tariff p k m ε) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ tariff p k m ε) := by sorry

end FourierSchur.ExteriorJoin

end
end
