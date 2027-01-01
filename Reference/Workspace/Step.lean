import Reference.CircuitAssembly.Budget
import Reference.Workspace.Ledger
import Reference.Uniformity.RefineSlotPrefix
import Reference.Workspace.Core
import Reference.Uniformity.PositiveMatchSortCost
import Reference.CircuitAssembly.GroverBundle
import Reference.Uniformity.RefineLookup
import Reference.Uniformity.CosetBack
import Reference.MatrixMultiplication.Bill
import Reference.Gaussian.StatePreparation
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.AlphabetCircuits.FanRequest
import Reference.AlphabetCircuits.ScheduleTM
import Reference.PulseCircuits.WireRows
import Reference.PulseCircuits.PortIntro

-- Main Space Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical XOR product with mutually reused work banks -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainSpace
open MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

variable (S : Scheme)

theorem start_fee (hw : 0<w) (k : ℕ) :
    (beginLayer S.hv S.hR S.a S.b hw k).count ≤ prep S.v S.R w (cap S.v k) := by sorry

theorem end_fee (hw : 0<w) (k : ℕ) :
    (endLayer S.hv S.hR S.c hw k).count ≤ room S.R w (cap S.v k) := by sorry

theorem leaf_fee (hw : 0<w) :
    (point (pos S.hv 0) hw).count ≤ room S.R w 1 := by sorry

open MainXor (Map)

def base (hw : 0<w) : Map (size S.v w 0 + size S.v w 0) (size S.v w 0) :=
  Map.lift ((point (pos S.hv 0) hw).pad (room S.R w 1) (leaf_fee S hw))

def pre (hw : 0<w) (k : ℕ) :
    Map (size S.v w (k+1) + size S.v w (k+1)) (S.R*size S.v w k + S.R*size S.v w k) :=
  Map.lift ((beginLayer S.hv S.hR S.a S.b hw k).pad (prep S.v S.R w (cap S.v k))
    (start_fee S hw k))

def post (hw : 0<w) (k : ℕ) : Map (S.R*size S.v w k) (size S.v w (k+1)) :=
  Map.lift (endLayer S.hv S.hR S.c hw k)

def pick (hw : 0<w) (k : ℕ) (r : Fin S.R) :
    Map (S.R*size S.v w k + S.R*size S.v w k) (size S.v w k + size S.v w k) :=
  Map.lift (slice S.hR (Nat.mul_pos (pos S.hv k) hw) r)

def block (hw : 0<w) (k : ℕ) :
    Map (size S.v w k + size S.v w k) (size S.v w k) :=
  MainXor.Stack.step S.hR (size S.v) (base S) (pre S) (post S) (pick S) hw k

theorem block_succ (hw : 0<w) (k : ℕ) :
    block S hw (k+1) =
      ((post S hw k).comp
        (Map.repeatPair S.hR (fun i => (block S hw k).comp (pick S hw k i)))).comp
          (pre S hw k) := by sorry

theorem block_run (hw : 0<w) (X Y : Bank (cap S.v k) w) :
    MainXor.Computes (block S hw k) (join (frame X) (frame Y))
      (frame (product S.hv S.hR S.a S.b S.c w k X Y)) := by sorry

theorem base_nonempty (hw : 0<w) {N a b c : ℕ}
    (h : Windows N a (size S.v w 0 + size S.v w 0) b (size S.v w 0) c (base S hw).scratch) :
    0 < ((base S hw).gates h).length := by sorry

theorem block_room (hw : 0<w) (k : ℕ) :
    (block S hw k).scratch = room S.R w (cap S.v k) := by sorry

theorem block_bound (hw : 0<w) (k : ℕ) :
    MainXor.Bound (block S hw k) (gate S.v S.R w k) := by sorry

end FourierSchur.MainSpace

end
end

-- Main Grover
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The uniform, retained-label occupation preparation circuit -/
set_option autoImplicit false
set_option maxHeartbeats 83000
set_option maxRecDepth 1160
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

open ExactThree (zeroBits)
open GridGroverAssemble (decode code_decode key key_code)
open MainConstant (constants)

def tone (κ b : ℕ) (i : Bits b) (x : Bits (planeSize κ)) : ℂ :=
  cv (evaluator κ b (GridGroverAssemble.decode x,bitvec b i,constants κ b i))/2

attribute [local irreducible] mgEval mgInit mgTable core stitch
theorem output_direct (κ b : ℕ) (i : Bits b) (x : Bits (planeSize κ)) :
    output (n:=planeSize κ+(b+width (Aux (precision κ)))) (m:=width (C (precision κ)))
      (mgEval κ b) (join x (key (constants κ b) i)) =
      code (evaluator κ b (GridGroverAssemble.decode x,bitvec b i,constants κ b i)) := by sorry

theorem core_run (hκ : 2≤κ) (fit : Fits κ (2^b)) :
    ∃ U : Bits (b+tableBits κ) → UnitaryOn (planeSize κ+work κ b),
      run (core κ b) = multiplex (flat (planeSize κ+work κ b) (b+tableBits κ)) U ∧
      ∀ i : Bits b, split (flat (planeSize κ) (work κ b))
        (U (key (constants κ b) i) (ket (zeroBits _))) (zeroBits _) =
          (Real.sin (GridAmplification.angle (LinearOccupationSampling.count κ b)):ℂ) •
            MainConstant.image κ b i := by sorry

theorem prep_run (hκ : 2≤κ) (fit : Fits κ (2^b)) (i : Bits b) (h : b≤κ+1) :
    ‖run (prep κ b h) (branch i (ket (zeros _))) -
      branch i (clean (planeSize κ) (reserve κ+tableBits κ) (signedFamily κ b i))‖ ≤
        accuracy κ b := by sorry

open ElementarySize (IsPolynomial)

theorem compose_size (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun i => f (g i)) := by sorry

theorem core_length (h : b≤κ+1) :
    (core κ b).length ≤ (mgInit κ b).length +
      (2*(κ+1+tableBits κ+(12*mgEvalFee κ+resultSize κ)) + (mgDyad (precision κ)).length) := by sorry

def maxWork (P : ℕ → ℕ) (κ : ℕ) :=
  κ+1+tableBits κ+(resultSize κ+(mgEvalFee κ+3+P (precision κ)))

def maxCore (I P : ℕ → ℕ) (κ : ℕ) :=
  I κ+(2*(κ+1+tableBits κ+(12*mgEvalFee κ+resultSize κ))+P (precision κ))

def limit (I P T : ℕ → ℕ) (κ : ℕ) :=
  maxWork P κ + (planeSize κ + maxWork P κ + 6) + T κ + tableBits κ +
  (T κ + ((128*κ+1)*maxCore I P κ + 64*κ*(112*(planeSize κ+maxWork P κ)+46)) + T κ + 2)

theorem limit_poly {I P T : ℕ → ℕ} (hI : IsPolynomial I) (hP : IsPolynomial P)
    (hT : IsPolynomial T) : IsPolynomial (limit I P T) := by sorry

theorem generic_bill {A L X : ℕ} (κ b : ℕ) (ha : A ≤ 2^b * L) (hpos : 1≤2^b)
    (Y Z : ℕ) :
    A + ((2*(64*κ*2^b)+1)*Y + 64*κ*2^b*Z) + A + 2 ≤
      2^b*(X+(L+((128*κ+1)*Y + 64*κ*Z)+L+2)) := by sorry

theorem prep_bound :
    ∃ P, IsPolynomial P ∧ ∀ κ b, 2≤κ → ∀ h : b≤κ+1,
      reserve κ+tableBits κ ≤ P κ ∧ (prep κ b h).length ≤ 2^b*P κ := by sorry

end FourierSchur.SmallUniform.MainGrover

namespace FourierSchur.SmallUniform
open Model Model.Generation A2TM EffectiveLibraryBits
open LinearOccupationRetained (tableBits)
open OccupationPreparation (Fits scale_bound)
open OccupationSigned (signedFamily)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open MainGrover (reserve prep)
variable {κ b : ℕ} {K B : ℕ → ℕ}

theorem mcPrep_run (hκ : 2≤κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖run (mcPrep κ b) (branch i (ket (zeroBits (2*κ+2*κ+mcPrepScratch κ)))) -
      branch i (clean (2*κ+2*κ) (mcPrepScratch κ) (signedFamily κ b i))‖ ≤
        LinearOccupationOracle.accuracy κ b := by sorry

theorem mcPrep_bound :
    ∃ P, ElementarySize.IsPolynomial P ∧ ∀ κ b, 2≤κ → b≤κ+1 →
      mcPrepScratch κ ≤ P κ ∧ (mcPrep κ b).length ≤ 2^b*P κ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A common polynomial for preparation and erasure -/
set_option autoImplicit false
set_option maxHeartbeats 85000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open TMAdjoint (uniform_append uniform_dagger)
open Control GridFlagAux CountErase CountPhase
open ExactThree (zeroBits ket_norm)
open BinaryQFT (number label transform)
variable {a b κ : ℕ} {f g r s : Circuit n} {δ : ℝ}
variable {B W K : ℕ → ℕ} {F G : ∀ q, Circuit (W q)} {J : ∀ q, Fin (B q)}

open CountReadout (width)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily signedState)
open LinearOccupationOracle (accuracy)
open MainCount (eraseErr phaseErr)

open ElementarySize (IsPolynomial)
variable {P Q : ℕ → ℕ}

def mdFee (P Q : ℕ → ℕ) (κ : ℕ) :=
  width κ + Q (2*κ) + P κ + 3 +
    ((κ+1) * (2*P κ + 29*Q (2*κ) + 4) + 2*((κ+1)^2+(κ+1)))

theorem mdPolynomial (hp : IsPolynomial P) (hq : IsPolynomial Q) :
    IsPolynomial (mdFee P Q) := by sorry

theorem mdSupply_length (κ : ℕ) : (mdSupply κ).length = (mcPrep κ 0).length := by sorry

theorem mdBeam_length (κ : ℕ) (j : Fin b) :
    (mdBeam κ j).length = (MainReadout.execute (2*κ) j).length := by sorry

theorem mdReadout_fee (κ b : ℕ) (hb : b≤κ+1)
    (hp : (mcPrep κ 0).length ≤ P κ)
    (hq : ∀ j : Fin b, (MainReadout.execute (2*κ) j).length ≤ Q (2*κ)) :
    (mdReadout κ b).length ≤ mdFee P Q κ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Shear End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical count encoding and decoding around a retained matrix control -/
set_option autoImplicit false
set_option maxHeartbeats 94000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd

open Model
open MainCount (Driver)
open MainShear (Family)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat)
open ShearGatesDecode (lift)
open ShearEndAction
open ShearEndJoint (State operator)
open ShearEndEncoder (threshold threshold_bound)
open LinearOccupationParallel (valid)
open scoped Classical ShearGatesPhysical

variable {R : Type} [Fintype R] {n p l κ : ℕ} {τ A c L : ℝ}

attribute [local irreducible] MainCount.Driver.encode MainCount.Driver.shuffled MainCount.Driver.prepared MainCount.Driver.dump
theorem tested (D : Driver) (hn : 0<n) (hk : 2≤κ) (hl : l ≤ n^2)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ)) :
    Tested (κ:=κ) (t:=scratch D n κ) (cutoff n l) (Real.exp (-A*L)/5)
      (D.encode (size_pos hn) hk) := by sorry

theorem lemma_E_3 (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    ‖lift (circuit F D hn hp hk d) (encode κ (scratch D n κ) (extra F hn hp hk d) v) -
      encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v)‖ ≤ Real.exp (-A*L) := by sorry

theorem inverse_E_3 (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    ‖lift (dagger (circuit F D hn hp hk d)) (encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v)) -
      encode κ (scratch D n κ) (extra F hn hp hk d) v‖ ≤ Real.exp (-A*L) := by sorry

theorem coherent (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    let C := circuit F D hn hp hk d
    let x := encode κ (scratch D n κ) (extra F hn hp hk d) v
    let y := encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v)
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖lift C x - y‖ ≤ Real.exp (-A*L) ∧
      ‖lift (dagger C) y - x‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.MainShearEnd
end

/-! # Uniform generation and full wire-plus-gate charge for the packed shear -/
set_option autoImplicit false
set_option maxHeartbeats 96000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainShearEnd
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open MainShear (Family)
open MainCount (Driver)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)
open ElementarySize (IsPolynomial)

variable {τ : ℝ} {f u e l : ℕ → ℕ}

attribute [local irreducible] MainCount.Driver.encode MainCount.Driver.shuffled MainCount.Driver.prepared MainCount.Driver.dump
theorem scratch_fast (D : Driver) (hf : Fast f) (he : Small e) :
    Fast (fun z => scratch D (f z) (e z)) := by sorry

theorem circuit_print (F : Family τ) (D : Driver) (hf : Fast f) (hp : Small u)
    (hκ : Small e) (hd : Small l) (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z)
    (hk : ∀ z, 2≤e z) (hv : ∀ z, bits (modes (f z)) ≤ e z+1) :
    Uniform parameters
      (fun z => widthAll (f z) (u z) (e z) (scratch D (f z) (e z)) + extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => circuit F D (hn z) (h₁ z) (hk z) (l z)) := by sorry

theorem circuit_cost (F : Family τ) (D : Driver) (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ n p κ d (hn : 0<n) (hp : 0<p) (hk : 2≤κ),
      d ≤ p → bits (modes n) ≤ κ+1 →
      ((widthAll n p κ (scratch D n κ)+extra F hn hp hk d+
        (circuit F D hn hp hk d).length : ℕ):ℝ) ≤ (n:ℝ)^τ * (P (parameter n p κ):ℝ) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Install Meter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary depth d need not be small compared with the length of its encoding.
The reversible prefix costs exactly 2(d+1) gates. This pays for computing the
expanded key inside the printer, even when the input circuit is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainInstall.Meter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet OriginalAlphabet.ClockLift
open SmallUniform (bitNot widen widen_run widen_uniform widen_length uniform_not max_fast)
open SmallAmplifyTM (copies copies_length uniform_copies)
open GridPrinter (fadd)
open A2TM (Ix Small)
open SmallEraseTM (parameters)
variable {m n k a l p j : ℕ} {ε : ℝ} {T : Circuit n}

def span (n r : ℕ) := max n r + 1
theorem room (n r : ℕ) : n ≤ span n r := by sorry

def counter (n d : ℕ) : Circuit (n+1) :=
  copies [bitNot (⟨0, Nat.succ_pos n⟩ : Fin (n+1))] (d+1)

def pad (r d : ℕ) (T : Circuit n) : Circuit (span n r) :=
  counter (max n r) d ++ dagger (counter (max n r) d) ++ (show Circuit (max n r + 1) from widen (room n r) T)

theorem pad_length (r d : ℕ) (T : Circuit n) :
    (pad r d T).length = 2*(d+1) + T.length := by sorry

theorem pad_run (r d : ℕ) (T : Circuit n) (x : Space n) :
    run (pad r d T) (ReachPad (room n r) x) = ReachPad (room n r) (run T x) := by sorry

theorem pad_error (r d : ℕ) (T : Circuit n) (h : m ≤ n) (x y : Space m) :
    ‖run (pad r d T) (ReachPad (h.trans (room n r)) x) -
      ReachPad (h.trans (room n r)) y‖ = ‖run T (ReachPad h x) - ReachPad h y‖ := by sorry

theorem pad_acts (r d : ℕ) {ha : 2 ≤ a} (h : MainTensor.acts l p j ha T ε) :
    MainTensor.acts l p j ha (pad r d T) ε := by sorry

variable {N R D : ℕ → ℕ} {C : ∀ z, Circuit (N z)}

theorem counter_uniform (hn : Fast N) (hd : Fast D) :
    Uniform parameters (fun z => N z+1) (fun z => counter (N z) (D z)) := by sorry

theorem pad_uniform (hn : Fast N) (hr : Fast R) (hd : Fast D) (hc : Uniform parameters N C) :
    Uniform parameters (fun z => span (N z) (R z)) (fun z => pad (R z) (D z) (C z)) := by sorry

def pack (z d : ℕ) := Nat.pair z (2^d)
def base (y : ℕ) := y.unpair.1
def count (y : ℕ) := Nat.clog 2 y.unpair.2

theorem base_fast : Fast base := by sorry

theorem count_small : Small count := by sorry

theorem base_pack (z d : ℕ) : base (pack z d) = z := by sorry

theorem count_pack (z d : ℕ) : count (pack z d) = d := by sorry

theorem read_key (hd : Fast D) (hl : ∀ z, D z ≤ (C z).length) :
    Writes (charge parameters C) (query parameters) (fun t => code (pack t.1 (D t.1))) := by sorry

variable {w : ℕ → ℕ → ℕ} {u : ∀ z d, Circuit (w z d)}

theorem pull (hd : Fast D) (hu : Uniform parameters _ (fun y => u (base y) (count y)))
    (hl : ∀ z, D z ≤ (u z (D z)).length) :
    Uniform parameters (fun z => w z (D z)) (fun z => u z (D z)) := by sorry

theorem print (hr : Fast R) (hd : Fast D)
    (hw : Fast (fun y => w (base y) (count y)))
    (hu : Uniform parameters _ (fun y => u (base y) (count y))) :
    Uniform parameters (fun z => span (w z (D z)) (R z))
      (fun z => pad (R z) (D z) (u z (D z))) := by sorry

end FourierSchur.MainInstall.Meter

end
end

-- Main Install Source
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A replaceable two-way tablet for dense groups. The reserve polynomial is evaluated
at the physical register budget, once per row. The printer is on binary requests. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.MainInstall
open Model Model.Generation EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open Dispatch.Coordinate.Inline (Valid)
open Binary.Order (ordered physical_room logical)
open Device (cap)
open Fan.Request (depth level)
open ClockLift.Request (capacity allowance accurate)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open SmallEraseTM (parameters)
variable {A a ε : ℝ} {z N : ℕ} {T : Circuit N}

open PulseSlot.Variable.Physical.Vacua.Print (deviceFee device_cost)
open PulseSlot.Variable.Physical.Digit.Unified (select select_fast select_uniform)

class Source where
  reserve : Polynomial ℕ
  cols : ℝ → ℝ → ℕ → ℕ
  word : ∀ A a z, Circuit (cols A a z)
  print : ∀ A a, Uniform parameters _ (word A a)
  ok : ∀ {A a : ℝ}, (power countPower:ℝ) ≤ a → 0 < A →
    ∀ z, ∀ hL : 240 ≤ level z, accurate A a z hL (word A a z)

class FastWidth (s : Source) : Prop where
  size : ∀ A a, Fast (s.cols A a)

class Fits (s : Source) : Prop where
  fit : ∀ A a z R, 0 < OriginalAlphabet.Fan.Request.depth A a z → capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z → OriginalAlphabet.Fan.Request.depth A a z ≤ R →
    s.cols A a z + s.cols A a z ≤ (capacity z)^2 * (deviceFee R + s.reserve.eval R)

theorem direct_fit (A a : ℝ) (z R p : ℕ)
    (hd : 0 < OriginalAlphabet.Fan.Request.depth A a z) (hb : OriginalAlphabet.ClockLift.Request.capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z) (hr : OriginalAlphabet.Fan.Request.depth A a z ≤ R) :
    Device.tapeWidth A a z + Device.tapeWidth A a z ≤ (capacity z)^2 * (deviceFee R + p) := by sorry

def direct : Source where
  reserve := 0
  cols := Device.tapeWidth
  word := Device.gates
  print := Device.printed
  ok := Device.solved

instance direct_size : FastWidth direct where
  size := Device.size_fast

instance direct_fits : Fits direct where
  fit := fun A a z R => direct_fit A a z R ((0 : Polynomial ℕ).eval R)

variable {W : ℝ → ℝ → ℕ → ℕ} {U : ∀ A a z, Circuit (W A a z)}
variable {test : ℝ → ℝ → ℕ → Bool} {p : ℕ}

def choose (test : ℝ → ℝ → ℕ → Bool) (U : ∀ A a z, Circuit (W A a z)) (A a : ℝ) (z : ℕ) :=
  select (test A a z) (U A a z) (Device.gates A a z)

attribute [local irreducible] OriginalAlphabet.ClockLift.Request.accurate Device.tapeWidth Device.gates
theorem choose_ok (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (hL : 240 ≤ level z)
    (h : test A a z = true → accurate A a z hL (U A a z)) :
    accurate A a z hL (choose test U A a z).2 := by sorry

theorem choose_fit (A a : ℝ) (z R : ℕ)
    (hd : 0 < OriginalAlphabet.Fan.Request.depth A a z) (hb : OriginalAlphabet.ClockLift.Request.capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z) (hr : OriginalAlphabet.Fan.Request.depth A a z ≤ R)
    (h : test A a z = true → W A a z + W A a z ≤ (capacity z)^2 * (deviceFee R + p)) :
    (choose test U A a z).1 + (choose test U A a z).1 ≤ (capacity z)^2 * (deviceFee R + p) := by sorry

def install (p : Polynomial ℕ) (test : ℝ → ℝ → ℕ → Bool) (U : ∀ A a z, Circuit (W A a z))
    (ht : ∀ A a, Fast (test A a)) (hw : ∀ A a, Fast (W A a)) (hu : ∀ A a, Uniform parameters _ (U A a))
    (hok : ∀ {A a : ℝ}, (power countPower:ℝ) ≤ a → 0 < A →
      ∀ z, ∀ hL : 240 ≤ level z, test A a z = true → accurate A a z hL (U A a z)) : Source where
  reserve := p
  cols A a z := (choose test U A a z).1
  word A a z := (choose test U A a z).2
  print A a := select_uniform (ht A a) (hw A a) (Device.size_fast A a) (hu A a) (Device.printed A a)
  ok ha hA z hL := choose_ok ha hA hL (hok ha hA z hL)

theorem install_size (p : Polynomial ℕ) (test : ℝ → ℝ → ℕ → Bool) (U : ∀ A a z, Circuit (W A a z))
    (ht : ∀ A a, Fast (test A a)) (hw : ∀ A a, Fast (W A a)) (hu : ∀ A a, Uniform parameters _ (U A a))
    (hok : ∀ {A a : ℝ}, (power countPower:ℝ) ≤ a → 0 < A →
      ∀ z, ∀ hL : 240 ≤ level z, test A a z = true → accurate A a z hL (U A a z)) :
    FastWidth (install p test U ht hw hu hok) where
  size A a := by sorry

theorem install_fits (p : Polynomial ℕ) (test : ℝ → ℝ → ℕ → Bool) (U : ∀ A a z, Circuit (W A a z))
    (ht : ∀ A a, Fast (test A a)) (hw : ∀ A a, Fast (W A a)) (hu : ∀ A a, Uniform parameters _ (U A a))
    (hok : ∀ {A a : ℝ}, (power countPower:ℝ) ≤ a → 0 < A →
      ∀ z, ∀ hL : 240 ≤ level z, test A a z = true → accurate A a z hL (U A a z))
    (hfit : ∀ A a z R, 0 < OriginalAlphabet.Fan.Request.depth A a z → capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z → OriginalAlphabet.Fan.Request.depth A a z ≤ R →
      test A a z = true → W A a z + W A a z ≤ (capacity z)^2 * (deviceFee R + p.eval R)) :
    Fits (install p test U ht hw hu hok) where
  fit A a z R hd hb hr := by sorry

end FourierSchur.MainInstall

namespace FourierSchur.OriginalAlphabet.ClockLift.Device
open MainInstall Model Model.Generation EffectiveLibraryBits
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Fan.Request (level)
variable [src : Source] {A a : ℝ}

def tapeWidthWith (A a : ℝ) := src.cols A a
def gatesWith (A a : ℝ) (z : ℕ) : Circuit (tapeWidthWith A a z) := src.word A a z

theorem size_fastWith [h : FastWidth src] (A a : ℝ) : Fast (tapeWidthWith A a) := by sorry

theorem printedWith (A a : ℝ) : Uniform parameters _ (gatesWith A a) := by sorry

theorem solvedWith (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (z : ℕ) (hL : 240 ≤ level z) : Request.accurate A a z hL (gatesWith A a z) := by sorry

end FourierSchur.OriginalAlphabet.ClockLift.Device

namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open OriginalAlphabet
open OriginalAlphabet.ClockLift.Device (tapeWidthWith)
open OriginalAlphabet.ClockLift.Request (capacity)
variable [engine : MainInstall.Source]

def deviceFeeWith {X : Type} [CommSemiring X] (R : X) :=
  deviceFee R + engine.reserve.eval₂ (Nat.castRingHom X) R

theorem deviceFeeWith_nat (R : ℕ) :
    deviceFeeWith R = deviceFee R + engine.reserve.eval R := by sorry

theorem deviceFeeWith_poly (R : Polynomial ℕ) :
    deviceFeeWith R = deviceFee R + engine.reserve.comp R := by sorry

theorem device_costWith [h : MainInstall.Fits engine] (A a : ℝ) (z : ℕ) {R : ℕ}
    (hd : 0 < OriginalAlphabet.Fan.Request.depth A a z) (hb : OriginalAlphabet.ClockLift.Request.capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z) (hr : OriginalAlphabet.Fan.Request.depth A a z ≤ R) :
    tapeWidthWith A a z + tapeWidthWith A a z ≤ (OriginalAlphabet.ClockLift.Request.capacity z)^2*deviceFeeWith R := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
