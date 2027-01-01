import Reference.CircuitAssembly.CountSortTM
import Reference.Hecke.InitialState
import Reference.RowOperations.LastRow
import Reference.Uniformity.PositiveMatchNorm
import Reference.Uniformity.RefineSlotCircuit
import Reference.Uniformity.RefinementAmplify

-- Small Uniform Chronology Positive Match Sort Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint space and gate bound for the sorter -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open NandCompiler (join ket zeros)
open GridFlagAux Control ShuffleLift
open SmallCycleControl (bits)
open LabelConversion (Tableau)
open Tableaux (SYT)
open RefineCode (Keys sites consecutive)
open RefineKeys (weight)
open scoped Classical InnerProductSpace
variable {n d h m N w a b : ℕ} {δ ε : ℝ}
variable {f g e l t : ℕ → ℕ}

open ElementarySize (IsPolynomial const index)
variable {L : ℕ}

def psSortFee (L : ℕ) := 2656*(5*L+1)*L^2

theorem psSortFee_poly : IsPolynomial psSortFee := by sorry

theorem psSortMass_basic (hn : 2≤n) (d L : ℕ) :
    n ≤ psSortMass n d L ∧ psSortedWidth n d (4*L) ≤ 3*psSortMass n d L := by sorry

theorem psSortMass_limit (hn : 2≤n) (d : ℕ) (hl : 32*n ≤ 2^L) :
    2656*psSortMass n d L ≤ n*(bits d+1)*psSortFee L := by sorry

theorem psSortCodec_cost (hn : 2≤n) (hd : 2≤d) (L : ℕ) (hN : psSortRoom n d L ≤ N)
    (hl : 32*n ≤ 2^L) :
    psSortRoom n d L + (psSortCodec hn hd L hN).length ≤ n*(bits d+1)*psSortFee L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Whole
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual one-call circuit and its uniform generator -/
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
variable {F : Circuit (W n+a)}
abbrev rfFullWidth (n d q a : ℕ) := joinerWidth n d q a (rfDecodeWidth n d q)
def rfFull (d q : ℕ) (F : Circuit (W n+a)) : Circuit (rfFullWidth n d q a) :=
  joiner n d q F (rfDecode n d q)

theorem rfFull_length (d q : ℕ) (F : Circuit (W n+a)) :
    (rfFull d q F).length = (cosetFront n d q).length + F.length + (rfDecode n d q).length := by sorry

theorem rfFull_print (hn : Fast n') (hd : Fast d') (hq : Fast t') (ha : Fast a')
    (hn' : ∀ i,2≤n' i) (hd' : ∀ i,2≤d' i)
    {U : ∀ i, Circuit (W (n' i)+a' i)}
    (hu : Uniform parameters (fun i => W (n' i)+a' i) U) :
    Uniform parameters (fun i => rfFullWidth (n' i) (d' i) (t' i) (a' i))
      (fun i => rfFull (d' i) (t' i) (U i)) := by sorry

theorem rfFull_action (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (hf : Krovi.Fourier n a F δ) :
    CleanImplements (rfFull d q F) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+1/(q:ℝ)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Count Sectors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Transport of all plane amplitudes under the stable sort -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Route
open NandCompiler (zeros)
variable {u : ℕ → Bool} {x : Labels m} {y : Fin m → BitVec n}

open LinearOccupationTransport (sector)
open LinearOccupationParallel (States)
open LinearOccupationArray (blank code_zero reindex)

def payload (m n : ℕ) : (Fin m → BitVec n) ≃ Bits (m*n) where
  toFun := data
  invFun z i := bitvec _ (read (array m n) z i)
  left_inv y := by
    funext i
    dsimp only [data]
    rw [array_read,bitvec_code]
  right_inv z := by
    apply (read (array m n)).injective
    rw [data,array_read]
    funext i
    rw [code_bitvec]

local instance finiteWord (q : ℕ) : Fintype (BitVec q) :=
  Fintype.ofEquiv (Bits q) (bitvec q)

theorem expansion (v : Space (m*n)) (σ : Equiv.Perm (Fin m → BitVec n)) :
    v = ∑ y, v (data (σ y)) • ket (data (σ y)) := by sorry

theorem probability (x : Labels m) (y : States m κ) :
    output κ (sorted x) (data (reindex x κ y)) = output κ x (data y) := by sorry

theorem empty (m κ : ℕ) : data (blank m κ) = zeros (m*planeWidth κ) := by sorry

theorem start (hm : 2≤m) (κ t : ℕ) (x : Labels m) :
    Model.run (circuit hm (planeWidth κ) t)
      (LinearOccupationTransport.src (dst m (planeWidth κ) t) (extra m (planeWidth κ))
        (label x) (ket (zeros (m*planeWidth κ)))) =
        sector (layout m (planeWidth κ) t) (key (planeWidth κ) t x)
          (branch (label (sorted x)) (ket (zeros (m*planeWidth κ+t)))) := by sorry

theorem finish (hm : 2≤m) (κ t : ℕ) (x : Labels m) :
    Model.run (circuit hm (planeWidth κ) t)
      (LinearOccupationTransport.src (dst m (planeWidth κ) t) (extra m (planeWidth κ))
        (label x) (output κ x)) =
        sector (layout m (planeWidth κ) t) (key (planeWidth κ) t x)
          (branch (label (sorted x)) (clean (m*planeWidth κ) t (output κ (sorted x)))) := by sorry

end Route

end FourierSchur.MainCount

end
end

-- Main Grover Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform output at the retained-label interface -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place pack)
open GridFlagAux (scratch bitvec)
open ElementaryFixed (C cv)
open LinearOccupationDAG (Aux)
open LinearOccupationOracle (precision evaluator accuracy)
open LinearOccupationRetained (tableBits)
open OccupationPreparation (family Fits)
open OccupationSigned (signedFamily)
open MainConstant (mgTableWork mgTable)
open MainCount (mgInit)
open LinearOccupationSampling (count)
variable {κ : ℕ}

theorem precision_small (hk : Small f) : Small (fun i => precision (f i)) := by sorry

theorem plane_fast (hk : Small f) : Fast (fun i => planeSize (f i)) := by sorry

theorem result_fast (hk : Small f) : Fast (fun i => resultSize (f i)) := by sorry

theorem table_fast (hk : Small f) : Fast (fun i => tableBits (f i)) := by sorry

theorem work_fast (hk : Small f) (hb : Small g) : Fast (fun i => work (f i) (g i)) := by sorry

theorem cap_fast (hk : Small f) : Fast (fun i => cap (f i)) := by sorry

theorem reserve_fast (hk : Small f) : Fast (fun i => reserve (f i)) := by sorry

theorem core_print (hk : Small f) (hb : Small g) (hκ : ∀ i, 2≤f i) :
    Uniform parameters (fun i => planeSize (f i)+work (f i) (g i)+(g i+tableBits (f i)))
      (fun i => core (f i) (g i)) := by sorry

theorem prep_print (hk : Small f) (hb : Small g) (hκ : ∀ i, 2≤f i) (hu : ∀ i, g i≤f i+1) :
    Uniform parameters (fun i => planeSize (f i)+(reserve (f i)+tableBits (f i))+g i)
      (fun i => prep (f i) (g i) (hu i)) := by sorry

end FourierSchur.SmallUniform.MainGrover

namespace FourierSchur.SmallUniform
open Model Model.Generation A2TM EffectiveLibraryBits SmallEraseTM
open LinearOccupationRetained (tableBits)
open OccupationPreparation (Fits scale_bound)
open OccupationSigned (signedFamily)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open MainGrover (reserve prep)
variable {κ b : ℕ} {K B : ℕ → ℕ}

abbrev mcPrepScratch (κ : ℕ) := reserve κ+tableBits κ

def mcPrep (κ b : ℕ) : Circuit (2*κ+2*κ+mcPrepScratch κ+b) :=
  if h : b≤κ+1 then prep κ b h else []

theorem mcPrep_eq (κ b : ℕ) (h : b≤κ+1) :
    mcPrep κ b = prep κ b h := by sorry

theorem mcPrepScratch_fast (hκ : Small K) : Fast (fun i => mcPrepScratch (K i)) := by sorry

theorem mcPrep_print (hκ : Small K) (hb : Small B) (h : ∀ i, 2≤K i)
    (hu : ∀ i, B i≤K i+1) :
    Uniform parameters (fun i => 2*K i+2*K i+mcPrepScratch (K i)+B i)
      (fun i => mcPrep (K i) (B i)) := by sorry

end FourierSchur.SmallUniform

namespace FourierSchur.SmallUniform.MainGrover

end FourierSchur.SmallUniform.MainGrover

end
end

-- Small Uniform Chronology Positive Oracle Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sharp probability error on every prefix with an explicitly printed site table -/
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
variable {m n L r w k : ℕ}

open COneLaw (Lists)
open CBuildLists (contexts encoded)
open COneFlow (Prob val)

def positiveTable (L : ℕ) (s : Lists m n) := positiveBandData (contexts m L (encoded s L))

def positiveProbability (L : ℕ) (s : Lists m n) (z : Bits m) (i : Fin m) : Prob L :=
  psCurrent (positiveTable L s) i L (positiveA L) (positiveB L) (psLeft (positiveTable L s) z i.val)

theorem positiveProbability_bound (s : Lists m n) (hN : 32*n ≤ 2^L) (z : Bits m) (i : Fin m) :
    |val (positiveProbability L s z i) - COneLaw.cond s (2^L) z i| ≤ ((2:ℝ)^L)⁻¹^12 := by sorry

theorem positiveProbability_accurate (s : Lists m n) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (COneLaw.Q s (2^L)) (positiveProbability L s) := by sorry

def positiveMasked (L : ℕ) (s : Lists m n) (keep : Fin s.count → Bool)
    (z : Bits m) (i : Fin m) : Prob L :=
  if keep (s.block i) then positiveProbability L s z i else COneMasked.sure L

theorem positiveMasked_accurate (s : Lists m n) (keep : Fin s.count → Bool) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (COneMaskLaw.Q s keep (2^L)) (positiveMasked L s keep) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Roll
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear extension and accumulated norm error through the complete sweep -/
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

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

theorem psWave_one (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) (i : Fin m) :
    ∃ R : BlockFlow (psVolume m r w e),
    R.Implements (psDriveAt hf hg i) ((2:ℝ)^p)⁻¹ ∧
    ∀ T : psBand m r w,
    R.step (psWave T L a₀ b₀ e i.val) (psWave T L a₀ b₀ e (i.val+1)) := by sorry

def psRoll (hm : 0<m) (C : Fin m → Circuit N) (k : ℕ) :=
  rowRange (fun j => C (letterSite hm j)) k

theorem psRoll_next (hm : 0<m) (C : Fin m → Circuit N) (hk : k<m) :
    psRoll hm C (k+1) = psRoll hm C k ++ C ⟨k,hk⟩ := by sorry

theorem psRoll_ok (hm : 0<m)
    (hc : ∀ i : Fin m, ∃ R : BlockFlow N, R.Implements (C i) δ ∧
      ∀ x, R.step (X₀ x i.val) (X₀ x (i.val+1))) (hk : k≤m) :
    ∃ R : BlockFlow N, R.Implements (psRoll hm C k) (k*δ) ∧ ∀ x, R.step (X₀ x 0) (X₀ x k) := by sorry

theorem psRoll_exact (hm : 0<m)
    (hc : ∀ i : Fin m, ∀ x, run (C i) (X₀ x i.val) = X₀ x (i.val+1)) (hk : k≤m) (x : α) :
    run (psRoll hm C k) (X₀ x 0) = X₀ x k := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Neighbor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Directional boundary flags from uniformly addressed neighbours -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

def fromEdge (n : ℕ) (b : Bool) (i : ℕ) := if b then i else n-1-i
def enabled (n : ℕ) (b : Bool) (i : ℕ) := decide (0<fromEdge n b i)
def neighbor (n : ℕ) (b : Bool) (i : ℕ) :=
  if enabled n b i then (if b then i-1 else i+1) else i

theorem neighbor_val (b : Bool) (i : Fin n) :
    neighbor n b i.val = (CBuildLists.previous b i).val := by sorry

def fetch (hn : 0<n) (d h i : ℕ) := positiveAt (psOrderWidth_pos n d h) hn i

def flag (hn : 0<n) (d h : ℕ) (b : Bool) (i : ℕ) :=
  (equal n d h (enabled n b i)).comp
    ((fetch hn d h i).pair (fetch hn d h (neighbor n b i)))

theorem fetch_run (hn : 0<n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) (i : Fin n) :
    ComputesBits (fetch hn d h i.val) (psOrderBits c J K Z) (psOrderEntry c J K Z i) := by sorry

theorem flag_run (hn : 0<n) (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n)
    (L : ℕ) (i : Fin n) (b : Bool) :
    ComputesBits (flag hn d h b i.val) (psOrderBits c J K Z)
      (positiveBool ((CBuildLists.encoded (RefineLists.lists (psOrderSites c J) K) L i).2 b)) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cubic overhead of all insertions including the content tape and cleanup -/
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

def rfVolume (n d p : ℕ) := bits d+bits n+rfWork n p+1
def rfUnitBound := 2*rfPortsCost+2*rfChannelConstant

theorem rfChannel_step (hn : 0<n) (d p : ℕ) :
    (rfChannel n (bits n) p).length ≤
      2*rfChannelConstant*(n^2*(rfVolume n d p)^4) := by sorry

theorem rfPorts_step (d p : ℕ) (l : Fin n) :
    (rfRoute d p l).length ≤ rfPortsCost*(n^2*(rfVolume n d p)^4) := by sorry

theorem rfStep_bound (d p : ℕ) (l : Fin n) :
    (rfStep d p l).length ≤ rfUnitBound*(n^2*(rfVolume n d p)^4) := by sorry

theorem rfPrepare_bound (n d p : ℕ) :
    (rfPrepare n d p).length ≤ rfUnitBound*(n^3*(rfVolume n d p)^4) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Count Encode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The reversible preparation and erasure circuit on explicit packed registers -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Driver
open Route (body part dst src extra circuit)
variable (D : Driver)

abbrev sent (m κ : ℕ) := m * D.aux κ
abbrev trays (m κ : ℕ) := dst m (planeWidth κ) (D.sent m κ)
abbrev work (m κ : ℕ) := D.trays m κ + extra m (planeWidth κ)
abbrev scratch (m κ : ℕ) := D.work m κ + m * D.spare κ

def shuffled (hm : 2≤m) (hκ : 2≤κ) :=
  let t := D.sent m κ
  let F := circuit hm (planeWidth κ) t
  F ++ place (Route.layout m (planeWidth κ) t) (D.draw (by omega : 0<m) hκ) ++ dagger F

def prepared (hm : 2≤m) (hκ : 2≤κ) :=
  place (LinearOccupationTransport.layout (m*planeWidth κ) (m*bits m)
    (D.trays m κ) (extra m (planeWidth κ))) (D.shuffled hm hκ)

theorem prepared_run (hm : 2≤m) (hκ : 2≤κ) (fit : Fits κ (2^bits m))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) (α : Labels m → ℂ) :
    ‖run (D.prepared hm hκ)
        (∑ x ∈ S, α x • branch (label x) (ket (zeroBits (m*planeWidth κ + D.work m κ)))) -
      ∑ x ∈ S, α x • branch (label x) (clean (m*planeWidth κ) (D.work m κ) (output κ x))‖ ≤
        LinearOccupationParallel.error m κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

def encode (hm : 2≤m) (hκ : 2≤κ) : Circuit (m*planeWidth κ + D.scratch m κ + m*bits m) :=
  place (CountAssembly.layout (m*planeWidth κ) (m*bits m) (flat (D.work m κ) (m*D.spare κ)))
    (D.prepared hm hκ) ++
  place (CountAssembly.layout (m*planeWidth κ) (m*bits m) (turn (flat (D.work m κ) (m*D.spare κ))))
    (D.dump (by omega : 0<m) hκ)

end Driver

end FourierSchur.MainCount

end
end

-- Small Uniform Chronology Positive Oracle Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.1 branch amplitudes and total error for all lists and disabled blocks -/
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
variable {m n L r w k : ℕ}

open COneLaw (Lists)
open COneFlow (Prob)
open COneTree (branch snoc extend branch_snoc)
open COneRotation (ideal)
open COneError (scale)
open Finset

theorem positiveAmp_eq (y : Prob L) (f : Bool) :
    (pcAmp y (!f) : ℂ) = ideal y f := by sorry

theorem positiveIdeal_norm (y : Prob L) : ∑ f, ‖ideal y f‖^2 = 1 := by sorry

theorem positiveIdeal_rotation (y : Prob L) :
    ∑ f, ‖ideal y f - ideal y f‖^2 ≤ ((2:ℝ)^L)⁻¹^12 := by sorry

theorem positiveIdeal_norm_branch (p : Bits m → Fin m → Prob L) (hk : k ≤ m) :
    ∑ z, ‖branch (fun y i => ideal (p y i)) k z‖^2 = 1 := by sorry

theorem positiveProbability_total (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveProbability L s y i)) m z -
      (Real.sqrt (COneLaw.P s z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by sorry

theorem positiveMasked_total (s : Lists m n) (keep : Fin s.count → Bool) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveMasked L s keep y i)) m z -
      (Real.sqrt (COneMaskLaw.P s keep z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uncompute every updated matrix while retaining the coherent bit string -/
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

open COneTree (extend snoc extend_snoc branch_snoc extend_empty extend_last extend_full)
variable {T : psBand m r w} {a₀ b₀ : Fin r} {i₀ : Fin m}

variable {hr : 0<r}
variable {α : Type} {C : Fin m → Circuit N} {X₀ : α → ℕ → Space N}

def psClean (hm : 0<m) (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) :=
  psRoll hm (psDriveAt hf hg) m ++ dagger (psRoll hm (psLoadAt hg) m)

def psRackOutput (T : psBand m r w) (L : ℕ) (a b : Fin r) (e : ℕ) :=
  ∑ z : Bits m, COneTree.branch (psAmplitude T L a b) m z •
    ket (psRackBits (pmWidth r w) e (psSite T) z)

theorem psRecordWave (hm : 0<m) (hg : (psAdvanceMap hr w).count+3≤e)
    (T : psBand m r w) (L : ℕ) (a b : Fin r) :
    run (psRoll hm (psLoadAt hg) m) (psRackOutput T L a b e) = psWave T L a b e m := by sorry

theorem psClean_ok (hm : 0<m) (hf : psNeeded (psCurrentMap w L a₀ b₀) p≤psStepSize r w e)
    (hg : (psAdvanceMap hr w).count+3≤e) :
    ∃ R : BlockFlow (psVolume m r w e),
    R.Implements (psClean hm hf hg) (m*((2:ℝ)^p)⁻¹) ∧
    ∀ T : psBand m r w,
    R.step (ket (psRackBits (pmWidth r w) e (psSite T) (zeros m)))
      (psRackOutput T L a₀ b₀ e) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Neighbor TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform gate rows for neighbour tests and explicit boundary addresses -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

namespace PSOrder

theorem equal_print {p : ℕ → Bool} (hf : Fast f) (hg : Fast g) (he : Fast e) (hp : Fast p) :
    BinaryPrinted (fun q => equal (f q) (g q) (e q) (p q)) := by sorry

theorem enabled_fast (hf : Fast f) (ha : Fast a) (b : Bool) :
    Fast (fun q => enabled (f q) b (a q)) := by sorry

theorem neighbor_fast (hf : Fast f) (ha : Fast a) (b : Bool) :
    Fast (fun q => neighbor (f q) b (a q)) := by sorry

theorem fetch_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a) (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => fetch (hn q) (g q) (e q) (a q)) := by sorry

theorem flag_print (hf : Fast f) (hg : Fast g) (he : Fast e) (ha : Fast a)
    (hn : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => flag (hn q) (g q) (e q) b (a q)) := by sorry

end PSOrder

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Overhead
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fixed cubic overhead independent of the Fourier subroutine -/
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

def rfLog (n d q : ℕ) := bits d+bits n+bits q+1
def rfGateConstant := 163000000*4^4 + (rfUnitBound*40^4+34000)
def rfOverhead (n d q : ℕ) :=
   (cosetFront n d (6*q)).length + (rfDecode n d (6*q)).length

theorem rfSix_bits (q : ℕ) : bits (6*q) ≤ bits q+3 := by sorry

theorem rfVolume_bound (n d q : ℕ) : rfVolume n d (rfBudget n (6*q)) ≤ 40*rfLog n d q := by sorry

theorem rfMiddle_bound (n d q : ℕ) :
    (rfPrepare n d (rfBudget n (6*q))).length ≤ rfUnitBound*40^4*(n^3*(rfLog n d q)^5) := by sorry

theorem rfOutside_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    (cosetFront n d (6*q)).length ≤ 163000000*4^4*(n^3*(rfLog n d q)^5) := by sorry

theorem rfAddPrice {x y c e g : ℕ} (ha : x≤c*g) (hb : y≤e*g+34000*g) :
    x+y ≤ (c+(e+34000))*g := by sorry

theorem rfOverhead_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    rfOverhead n d q ≤ rfGateConstant*(n^3*(rfLog n d q)^5) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Count Compose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit composition on two disjoint scratch banks -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

open CountLayout
open CountAssembly (ket_clean embed_control)
variable {a : ℕ} {X : Type}

theorem compose (S : Finset X) (f : X → Bits b) (v : X → Space n)
    (G : Circuit (n+t+b)) (D : Circuit (n+r+b)) (δ ε : ℝ)
    (hg : ∀ α : X → ℂ, ‖run G (∑ x ∈ S, α x • branch (f x) (ExactThree.ket (zeroBits (n+t)))) -
      ∑ x ∈ S, α x • branch (f x) (clean n t (v x))‖ ≤ δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2))
    (hd : ∀ α : X → ℂ, ‖run D (∑ x ∈ S, α x • branch (f x) (clean n r (v x))) -
      ∑ x ∈ S, α x • branch (zeroBits b) (clean n r (v x))‖ ≤ ε * Real.sqrt (∑ x ∈ S, ‖α x‖^2))
    (α : X → ℂ) :
    let e := CountAssembly.layout n b (flat t r)
    let j := CountAssembly.layout n b (turn (flat t r))
    ‖run (place e G ++ place j D) (∑ x ∈ S, α x • branch (f x) (ExactThree.ket (zeroBits (n+(t+r))))) -
        branch (zeroBits b) (clean n (t+r) (∑ x ∈ S, α x • v x))‖ ≤
          (δ+ε) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

end FourierSchur.MainCount

end
end

-- Main Shear End Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical count encoding and decoding around a retained matrix control -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd

open Model
open MainCount (Driver)
open MainShear (Family)
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesDecode (lift)
open ShearEndAction
open ShearEndJoint (State operator)
open ShearEndEncoder (threshold threshold_bound)
open LinearOccupationParallel (valid)
open scoped Classical ShearGatesPhysical

variable {R : Type} [Fintype R] {n p l κ : ℕ} {τ A c L : ℝ}

theorem size_pos (hn : 0<n) : 2 ≤ modes n := by sorry

theorem bits_fit (hn : 0<n) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ Real.exp (c*L)) (hκ : threshold A c * L ≤ (κ:ℝ)) :
    LinearOccupationSort.bits (modes n) ≤ κ+1 := by sorry

def scratch (D : Driver) (n κ : ℕ) := D.scratch (modes n) κ

def circuit (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    Circuit (widthAll n p κ (scratch D n κ) + extra F hn hp hk d) :=
  sweep F hn hp hk d (D.encode (size_pos hn) hk)

end FourierSchur.MainShearEnd

end
end

-- Small Uniform Chronology Positive Oracle Loaded Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sharp uniform conditional and total errors for the actual linear scan -/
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
variable {m n L r w k : ℕ}

open COneLaw (Lists)
open CBuildLists (contexts encoded)
open COneFlow (Prob val)

def positiveLoadedTable (L : ℕ) (s : Lists m n) := positiveBandData (positiveContexts (encoded s L))

def positiveLoadedProbability (L : ℕ) (s : Lists m n) (z : Bits m) (i : Fin m) : Prob L :=
  psCurrent (positiveLoadedTable L s) i L (positiveA L) (positiveB L) (psLeft (positiveLoadedTable L s) z i.val)

theorem positiveLoadedProbability_bound (s : Lists m n) (hN : 32*n ≤ 2^L) (z : Bits m) (i : Fin m) :
    |val (positiveLoadedProbability L s z i) - COneLaw.cond s (2^L) z i| ≤ ((2:ℝ)^L)⁻¹^12 := by sorry

theorem positiveLoadedProbability_accurate (s : Lists m n) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (COneLaw.Q s (2^L)) (positiveLoadedProbability L s) := by sorry

def positiveLoadedMasked (L : ℕ) (s : Lists m n) (keep : Fin s.count → Bool)
    (z : Bits m) (i : Fin m) : Prob L :=
  if keep (s.block i) then positiveLoadedProbability L s z i else COneMasked.sure L

theorem positiveLoadedMasked_accurate (s : Lists m n) (keep : Fin s.count → Bool) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (COneMaskLaw.Q s keep (2^L)) (positiveLoadedMasked L s keep) := by sorry

open COneTree (branch)
open COneRotation (ideal)
open COneError (scale)

theorem positiveLoadedProbability_total (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveLoadedProbability L s y i)) m z -
      (Real.sqrt (COneLaw.P s z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by sorry

theorem positiveLoadedMasked_total (s : Lists m n) (keep : Fin s.count → Bool) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveLoadedMasked L s keep y i)) m z -
      (Real.sqrt (COneMaskLaw.P s keep z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by sorry

end FourierSchur.SmallUniform

end
end
