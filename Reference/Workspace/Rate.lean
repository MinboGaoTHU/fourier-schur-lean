import Reference.MatrixMultiplication.CompactProgram
import Reference.Workspace.Ledger
import Reference.Workspace.StackSweep
import Reference.Uniformity.PositiveMatchSortCost
import Reference.Workspace.Step
import Reference.Uniformity.PositiveVariableMiddleSplit
import Reference.HarmonicAnalysis.FockExpansion
import Reference.Uniformity.PositiveMatrixSign
import Reference.Uniformity.StageIOBounds
import Reference.Uniformity.GridOffset
import Reference.Uniformity.RefinementMap
import Reference.PulseGeneration.PathLabel

-- Main Space Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Quadratic workspace and subexponent gate bound for all matrix sizes -/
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

def rate := 65536*(S.R+1)^2*(S.d+1)^2

theorem precision (n p : ℕ) :
    S.width n p+1 ≤ (S.d+1)*(p+Nat.clog 2 n+1) := by sorry

theorem rate_bound (n p : ℕ) :
    65536*(S.R+1)^2*(S.width n p+1)^2 ≤ rate S * (p+Nat.clog 2 n+1)^6 := by sorry

theorem low_room (hn : 0<n) (hp : 0<p) :
    (low S hn hp).scratch ≤
      (rate S * S.v^2)*n^2*(p+Nat.clog 2 n+1)^6 := by sorry

theorem total_rate (hτ : Rank.omega < τ) (hr : ((2*S.R : ℕ):ℝ) < (S.v:ℝ)^τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n p : ℕ} (hn : 0<n) (hp : 0<p),
      (total S hn hp:ℝ) ≤ K*(n:ℝ)^τ*((p:ℝ)+↑(Nat.clog 2 n)+1)^6 := by sorry

end FourierSchur.MainSpace

end
end

-- Main Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform reversible matrix products with quadratic working space -/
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

theorem block_print (S : Scheme) (hg : Small g) (hl : Small l)
    (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => block S (hw q) (l q)) := by sorry

theorem low_print (S : Scheme) (hf : Fast f) (hg : Small g)
    (hn : ∀ q, 0<f q) (hp : ∀ q, 0<g q) :
    MainXor.Printed (fun q => low S (hn q) (hp q)) := by sorry

theorem of_scheme (S : Scheme) (hτ : Rank.omega < τ)
    (hr : ((2*S.R : ℕ):ℝ) < (S.v:ℝ)^τ) : Nonempty (Family τ) := by sorry

theorem uniform_product (hτ : Rank.omega < τ) : Nonempty (Family τ) := by sorry

end FourierSchur.MainSpace

end
end

-- Main Horner Compact Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model
open MainCount (Driver)
open MainSpace (Family)
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesDecode (lift)
open ShearEndAction
open ShearEndJoint (State operator)
open ShearEndEncoder (threshold threshold_bound)
open LinearOccupationParallel (valid)
open scoped Classical ShearGatesPhysical

variable {R : Type} [Fintype R] {n p l κ : ℕ} {τ A c L : ℝ}

def circuit (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    Circuit (widthAll n p κ (scratch D n κ) + extra F hn hp hk d) :=
  sweep F hn hp hk d (D.encode (size_pos hn) hk)

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Bundle Count Driver
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical preparation and quantum erasure for the generated count encoder -/
set_option autoImplicit false
set_option maxHeartbeats 117000
set_option maxRecDepth 1310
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

theorem mdFit_zero (fit : Fits κ (2^b)) : Fits κ (2^0) := by sorry

attribute [local irreducible] mcPrep MainGrover.reserve LinearOccupationRetained.tableBits MainReadout.execute
theorem mdVacuum_state (hκ : 2≤κ) (fit : Fits κ (2^b)) :
    ‖run (mdTrim (u:=2*κ+2*κ+mcPrepScratch κ) (mcPrep κ 0)) (ket (zeroBits (2*κ+2*κ+mcPrepScratch κ))) -
      clean (2*κ+2*κ) (mcPrepScratch κ) (signedState (2*κ) 0)‖ ≤ accuracy κ 0 := by sorry

def mdSignal (κ : ℕ) (i : Bits b) :=
  clean (width κ) (width κ+(MainReadout.aux (2*κ) + mcPrepScratch κ)) (signedFamily κ b i)

def mdPhaseCheck {n : ℕ} (A B : Circuit n) (x : Space n) (z : ℂ) (δ : ℝ) : Prop :=
  ‖run (A ++ B ++ dagger A) x - z • x‖ ≤ δ

theorem mdSignal_bound (hκ : 2≤κ) (fit : Fits κ (2^b)) (j : Fin b) (i : Bits b) :
    ‖run (mdSupply κ ++ mdBeam κ j ++ dagger (mdSupply κ)) (mdSignal κ i) -
      root j ^ number i • mdSignal κ i‖ ≤ phaseErr κ (2^b) := by sorry

def mdClears {p a : ℕ} (G : Circuit (p+a+b)) (i : Bits b) (v : Space p) (e : ℝ) : Prop :=
  ‖run G (branch i (clean p a v)) - branch (zeroBits b) (clean p a v)‖ ≤ e

theorem mdJoined {p a : ℕ} (A : Circuit (p+a)) (C : Fin b → Circuit (p+a))
    (v : Bits b → Space p) {e : ℝ} (he : 0≤e) (hq : ∀ j, quiet (C j))
    (h : ∀ j i, mdPhaseCheck A (C j) (clean p a (v i)) (root j ^ number i) e)
    (i : Bits b) :
    mdClears (p:=p) (a:=a+3) (mdWrap (n:=p) (a:=a) (mdErase A C)) i (v i) ((b:ℝ)*e) := by sorry

theorem mdReadout_run (hκ : 2≤κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖run (mdReadout κ b) (branch i (clean (width κ) (mdSpare κ) (signedFamily κ b i))) -
      branch (zeroBits b) (clean (width κ) (mdSpare κ) (signedFamily κ b i))‖ ≤ eraseErr κ b := by sorry

open ElementarySize (IsPolynomial)

theorem mdReadout_bound : ∃ P, IsPolynomial P ∧ ∀ κ b, 2≤κ → b≤κ+1 →
    mcPrepScratch κ ≤ P κ ∧ mdSpare κ ≤ P κ ∧
    (mcPrep κ b).length ≤ 2^b * P κ ∧ (mdReadout κ b).length ≤ P κ := by sorry

def mdDeliver (P A : ℕ → ℕ)
    (G : ∀ κ b, Circuit (2*κ+2*κ+P κ+b))
    (H : ∀ κ b, Circuit (width κ+A κ+b))
    (hp : ∀ {κ b : ℕ}, 2≤κ → Fits κ (2^b) → ∀ i : Bits b,
      ‖run (G κ b) (branch i (ExactThree.ket (zeroBits (2*κ+2*κ+P κ)))) -
        branch i (clean (2*κ+2*κ) (P κ) (signedFamily κ b i))‖ ≤ accuracy κ b)
    (ha : ∀ {κ b : ℕ}, 2≤κ → Fits κ (2^b) → ∀ i : Bits b,
      ‖run (H κ b) (branch i (clean (width κ) (A κ) (signedFamily κ b i))) -
        branch (zeroBits b) (clean (width κ) (A κ) (signedFamily κ b i))‖ ≤ eraseErr κ b)
    (pf : ∀ {K : ℕ → ℕ}, Small K → Fast (fun i => P (K i)))
    (af : ∀ {K : ℕ → ℕ}, Small K → Fast (fun i => A (K i)))
    (pg : ∀ {K B : ℕ → ℕ}, Small K → Small B → (∀ i, 2≤K i) → (∀ i, B i≤K i+1) →
      Uniform parameters (fun i => 2*K i+2*K i+P (K i)+B i) (fun i => G (K i) (B i)))
    (ah : ∀ {K B : ℕ → ℕ}, Small K → Small B → (∀ i, 2≤K i) → (∀ i, 0<B i) →
      Uniform parameters (fun i => width (K i)+A (K i)+B i) (fun i => H (K i) (B i)))
    (fee : ∃ Q, IsPolynomial Q ∧ ∀ κ b, 2≤κ → b≤κ+1 →
      P κ ≤ Q κ ∧ A κ ≤ Q κ ∧ (G κ b).length ≤ 2^b * Q κ ∧ (H κ b).length ≤ Q κ) :
    MainCount.Driver where
  aux := P
  prepare := G
  prep_run := hp
  aux_fast := pf
  prep_print := pg
  spare := A
  erase := H
  erase_run := ha
  spare_fast := af
  erase_print hk hb hu _ ht := ah hk hb hu ht
  fee := fee.choose
  poly := fee.choose_spec.1
  bound := fee.choose_spec.2

def mdDriver : MainCount.Driver :=
  mdDeliver mcPrepScratch mdSpare mcPrep mdReadout mcPrep_run mdReadout_run
    mcPrepScratch_fast mdSpare_fast mcPrep_print mdReadout_print mdReadout_bound

end FourierSchur.SmallUniform

end
end

-- Main Horner Compact Middle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model
open MainCount (Driver)
open MainSpace (Family)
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

end FourierSchur.MainShearEnd.Compact
end

/-! # Uniform generation and full wire-plus-gate charge for the packed shear -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainShearEnd.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open MainSpace (Family)
open MainCount (Driver)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)
open ElementarySize (IsPolynomial)

variable {τ : ℝ} {f u e l : ℕ → ℕ}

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

open MainHorner.Compact (room roomFee roomFee_poly program_width)

def widthFee (F : Family τ) (P : ℕ → ℕ) (z : ℕ) :=
  2*(z+2*P z)+roomFee F z

theorem widthFee_poly (F : Family τ) {P : ℕ → ℕ} (hP : IsPolynomial P) :
    IsPolynomial (widthFee F P) := by sorry

theorem circuit_width (F : Family τ) (D : Driver) :
    ∃ P, IsPolynomial P ∧ ∀ n p κ d (hn : 0<n) (hp : 0<p) (hk : 2≤κ),
      d ≤ p → bits (modes n) ≤ κ+1 →
      widthAll n p κ (scratch D n κ)+extra F hn hp hk d ≤ n^2 * P (parameter n p κ) := by sorry

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Numerical Generated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Numerical exponents of §1.1 with uniform forward and inverse circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainNumerical
open GateBounds Recursion Model
open FourierSchur.Uniform (generated Instance params problem)
variable {C c η τ ε : ℝ} {n v d : ℕ}

/-- The single outstanding width assertion, at all exponents above the rank infimum. -/
def Width : Prop :=
  ∀ p : ℝ, Rank.omega < p → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n) (weight (p-2)) C c

theorem width_iff : Main.Theorem_1_1 ↔ Width := by sorry

def raw (η : ℝ) (n _v : ℕ) := (n:ℝ)^(9/8+η)
def restricted (η : ℝ) := weight (1/4+η)
def compact (η : ℝ) (n d : ℕ) := (n:ℝ)*bits d + restricted η n d

def Families (η : ℝ) : Prop :=
  ∃ C c : ℝ, 0<C ∧ 0<c ∧
    generated (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0) (raw η) C c ∧
    generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (restricted η) C c ∧
    generated (short Main.data) (fun n v => 2≤n ∧ 1≤v) (restricted η) C c ∧
    generated (schur Main.data) (fun n d => 2≤n ∧ 2≤d) (compact η) C c

theorem relax_full (hη : 0 < η) (hC : 0 < C)
    (h : generated (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0)
      (fun n _ => (n:ℝ)^((2+(1/4+η))/2)) C c) :
    generated (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0) (raw η) C c := by sorry

/-- At any given margin it suffices to generate the single width family
at that same margin. The four numerical conclusions imply it as well. -/
theorem families_iff (hη : 0 < η) :
    Families η ↔ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n)
        (weight (1/4+η)) C c := by sorry

theorem numerical_generated (h : Width) (hη : 0 < η) : Families η := by sorry

end FourierSchur.MainNumerical

end
end

-- Main Numerical Paper
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! §1.1 numerical corollaries with exact reciprocal input, clean errors and
the optional occupied-level Gelfand–Tsetlin array. The entry-ordered tableau
is retained, so the conversion needs no table of prefix shapes.

* Lines 72–78 use `NineQuarters.effective_witness` at the rank level and
  `numerical_bounds` for the four uniform estimates. The latter consumes
  `Width`, identified by `width_iff` with the full gate theorem.
* For the fixed alphabet conclusion on line 78, `fixed_programs` uses the
  explicit BCH gate printer for both encodings independently of `Width`.
* Lines 79–81 use `convert_exact`, `convert_cost`, and `convertAt_print`.
  `array_standard_entry` identifies the surviving tableau bit by bit and
  `array_valid`, `array_symbol` and `array_grid_shape` identify the flag,
  letter and cumulative row lengths of the GT block. `occupied_bounds`
  attaches the conversion to the general compact bound. -/
set_option autoImplicit false
set_option maxHeartbeats 255000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainNumerical
open scoped Classical
open GateBounds Recursion Model
open FourierSchur.Uniform (generated Instance params problem)
variable {C c η τ ε : ℝ} {n v d : ℕ}

variable {T : ℕ → ℕ → Task} {OK : ℕ → ℕ → Prop} {cost : ℕ → ℕ → ℝ}

/-- The same two programs handle every real tolerance by a binary reciprocal request. -/
def Printed (T : ℕ → ℕ → Task) (OK : ℕ → ℕ → Prop) (cost : ℕ → ℕ → ℝ)
    (C c : ℝ) : Prop :=
  ∃ (a : Instance → ℕ) (U : ∀ x, Circuit ((problem T x).wires+a x)),
    Generation.Uniform params (fun x => (problem T x).wires+a x) U ∧
    Generation.Uniform params (fun x => (problem T x).wires+a x) (fun x => dagger (U x)) ∧
    ∀ (n v : ℕ) (ε : ℝ), OK n v → 0<ε → ε≤1/10 →
      let x : Instance := (n,v,⌈1/ε⌉₊)
      let G := cost n v * (C * Real.log (n/ε)^c)
      ((U x).length:ℝ) ≤ G ∧ ((dagger (U x)).length:ℝ) ≤ G ∧
      ∀ u y, (T n v).valid u y → ‖u‖ = 1 →
        ‖run (U x) (clean (problem T x).wires (a x) u) - clean (problem T x).wires (a x) y‖ ≤ ε ∧
        ‖run (dagger (U x)) (clean (problem T x).wires (a x) y) - clean (problem T x).wires (a x) u‖ ≤ ε

theorem scale_log (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) (hC : 0<C) (hc : 0<c) :
    C * Real.log (2*(n:ℝ)*(⌈1/ε⌉₊:ℝ))^c ≤ (C*8^c) * Real.log (n/ε)^c := by sorry

theorem real_accuracy (hC : 0<C) (hc : 0<c)
    (hOK : ∀ n v, OK n v → 2≤n) (hg : ∀ n v, 0≤cost n v)
    (h : generated T OK cost C c) : Printed T OK cost (C*8^c) c := by sorry

theorem restricted_nonneg (η : ℝ) (n v : ℕ) : 0 ≤ restricted η n v := by sorry

theorem compact_nonneg (η : ℝ) (n d : ℕ) : 0 ≤ compact η n d := by sorry

theorem printed_four (h : Families η) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      Printed (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0)
        (fun n _ => (n:ℝ)^(9/8+η)) C c ∧
      Printed (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
        (fun n d => (n:ℝ)*bits d + weight (1/4+η) n d) C c := by sorry

open SmallUniform SmallEraseTM
open EffectiveLibraryBits (Fast)
open BitCircuit (code width)
open Tableaux (SchurLabel)
open LabelConversion (GT tableau fullOutput)
open NandCompiler (ket join)
open Control

/-- Replace the semistandard records only. The standard index keeps its entry order. -/
def outputWidth (n d : ℕ) := width (GT n d)+pathSpan n
def convertWidth (n d : ℕ) :=
  adjacentSize (compactCellsSize n d) (width (GT n d)) (pathSpan n) (gridSpace n d) (pathSpan n)

def convert (hn : 2≤n) (hd : 2≤d) : Circuit (convertWidth n d) :=
  adjacent (compactCellsPos hn hd) (occupiedGT_pos hn hd) (standardPath hn)
    (gridMachine hn hd) ([] : Circuit (pathSpan n))

theorem input_fits (n d : ℕ) : SchurCode.wires n d ≤ convertWidth n d := by sorry

theorem output_fits (n d : ℕ) : outputWidth n d ≤ convertWidth n d := by sorry

theorem convert_ket (hn : 2≤n) (hd : 2≤d) (l : SchurLabel n d) :
    run (convert hn hd) (ReachPad (input_fits n d) (ket (SchurCode.output l))) =
      ReachPad (output_fits n d) (ket (code (fullOutput l))) := by sorry

def compactState (α : SchurLabel n d → ℂ) : Space (SchurCode.wires n d) :=
  ∑ l, α l • ket (SchurCode.output l)

def arrayState (α : SchurLabel n d → ℂ) : Space (outputWidth n d) :=
  ∑ l, α l • ket (code (fullOutput l))

theorem convert_exact (hn : 2≤n) (hd : 2≤d) (α : SchurLabel n d → ℂ) :
    let x := ReachPad (input_fits n d) (compactState α)
    let y := ReachPad (output_fits n d) (arrayState α)
    run (convert hn hd) x = y ∧ run (dagger (convert hn hd)) y = x := by sorry

def addition (n d : ℕ) := 6400000*((min n d)^2+n*GateBounds.bits d)*(Nat.clog 2 n)^4

theorem convert_cost (hn : 2≤n) (hd : 2≤d) :
    (convert hn hd).length ≤ addition n d ∧ (dagger (convert hn hd)).length ≤ addition n d := by sorry

theorem convert_print {f g : ℕ → ℕ} (hf : Fast f) (hg : Fast g)
    (hn : ∀ z, 2≤f z) (hd : ∀ z, 2≤g z) :
    Generation.Uniform parameters (fun z => convertWidth (f z) (g z))
      (fun z => convert (hn z) (hd z)) := by sorry

def convertAtWidth (x : Instance) :=
  convertWidth (degree (schurLabelsKey x)) (ledgerDimension (schurLabelsKey x))

def convertAt (x : Instance) : Circuit (convertAtWidth x) :=
  convert (degree_ge (schurLabelsKey x)) (ledgerDimension_ge (schurLabelsKey x))

theorem convertAt_print : Generation.Uniform params convertAtWidth convertAt := by sorry

/-- Correct input and output on every superposition, including all workspace. -/
def implementsArray {N : ℕ} (n d : ℕ) (U : Circuit N) (G ε : ℝ) : Prop :=
  ∃ hi : SchurCode.wires n d ≤ N, ∃ ho : outputWidth n d ≤ N,
    (U.length:ℝ) ≤ G ∧ ((dagger U).length:ℝ) ≤ G ∧
    ∀ x : Tableaux.Word n d → ℂ,
      let s := load (SchurCode.code n d).input x
      let t := arrayState (Canonical.transform x)
      ‖s‖=1 →
        ‖run U (ReachPad hi s) - ReachPad ho t‖ ≤ ε ∧
        ‖run (dagger U) (ReachPad ho t) - ReachPad hi s‖ ≤ ε

attribute [local irreducible] convert plainSerial
theorem reverse_error {w : ℕ} (U : Circuit w) (v t : Space w)
    (h : ‖run U v - t‖ ≤ ε) : ‖run (dagger U) t - v‖ ≤ ε := by sorry

theorem reverse_price {w : ℕ} (U : Circuit w) {G : ℝ}
    (h : (U.length:ℝ) ≤ G) : ((dagger U).length:ℝ) ≤ G := by sorry

theorem compact_valid (x : Tableaux.Word n d → ℂ) :
    (schur Main.data n d).valid (load (SchurCode.code n d).input x)
      (compactState (Canonical.transform x)) := by sorry

theorem serial_clean_bound {u v a w : ℕ} (hb : u ≤ w) (hc : v ≤ w)
    (A : Circuit (u+a)) (B : Circuit w) {x y : Space u} {z : Space v}
    (ha : ‖run A (clean u a x) - clean u a y‖ ≤ ε)
    (hh : run B (ReachPad hb y) = ReachPad hc z) :
    ‖run (plainSerial A B) (ReachPad ((Nat.le_add_right u a).trans (Nat.le_add_right ..)) x)
      - ReachPad (hc.trans (Nat.le_add_left ..)) z‖ ≤ ε := by sorry

theorem attach_array {a : ℕ} {G : ℝ} (hn : 2≤n) (hd : 2≤d)
    (U : Circuit (SchurCode.wires n d+a)) (hg : (U.length:ℝ) ≤ G)
    (he : ∀ s t, (schur Main.data n d).valid s t → ‖s‖=1 →
      ‖run U (clean (SchurCode.wires n d) a s)-clean (SchurCode.wires n d) a t‖ ≤ ε) :
    implementsArray n d (plainSerial U (convert hn hd)) (G+addition n d) ε := by sorry

theorem attach_indexed {a m b : ℕ} {G : ℝ} (hn : 2≤n) (hd : 2≤d)
    (U : Circuit (SchurCode.wires n d+a)) (hg : (U.length:ℝ) ≤ G)
    (he : ∀ s t, (schur Main.data n d).valid s t → ‖s‖=1 →
      ‖run U (clean (SchurCode.wires n d) a s)-clean (SchurCode.wires n d) a t‖ ≤ ε)
    (hm : 2≤m) (hb : 2≤b) (hm' : m=n) (hb' : b=d) :
    implementsArray n d (plainSerial U (convert hm hb)) (G+addition n d) ε := by sorry

def ArrayPrinted (F : ℕ → ℕ → ℝ) (C c : ℝ) : Prop :=
  ∃ (w : Instance → ℕ) (V : ∀ x, Circuit (w x)),
    Generation.Uniform params w V ∧ Generation.Uniform params w (fun x => dagger (V x)) ∧
    ∀ (n d : ℕ) (ε : ℝ), 2≤n → 2≤d → 0<ε → ε≤1/10 →
      implementsArray n d (V (n,d,⌈1/ε⌉₊))
        (F n d * (C*Real.log (n/ε)^c) + addition n d) ε

theorem occupied {F : ℕ → ℕ → ℝ}
    (h : Printed (schur Main.data) (fun n d => 2≤n ∧ 2≤d) F C c) :
    ArrayPrinted F C c := by sorry

theorem numerical_bounds (h : Width) (hη : 0<η) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      Printed (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0)
        (fun n _ => (n:ℝ)^(9/8+η)) C c ∧
      Printed (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
        (fun n d => (n:ℝ)*GateBounds.bits d + weight (1/4+η) n d) C c ∧
      ArrayPrinted (fun n d => (n:ℝ)*GateBounds.bits d+weight (1/4+η) n d) C c := by sorry

/-- The conversion applies to the full range of Theorem 1.1. -/
theorem occupied_bounds (h : Width) (hτ : Rank.omega < τ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      ArrayPrinted (fun n d => (n:ℝ)*GateBounds.bits d+weight (τ-2) n d) C c := by sorry

/-- The array printer uses exactly the compact program followed by the cell conversion.
The standard tableau continues to use its entry order. -/
def arrayWidth (x : Instance) := bchWidth x + convertAtWidth x

def arrayProgram (x : Instance) : Circuit (arrayWidth x) :=
  plainSerial (bchProgram x) (convertAt x)

theorem array_uniform :
    Generation.Uniform params arrayWidth arrayProgram ∧
    Generation.Uniform params arrayWidth (fun x => dagger (arrayProgram x)) := by sorry

def implementsCompact {a : ℕ} (n d : ℕ) (U : Circuit (SchurCode.wires n d+a)) (G ε : ℝ) : Prop :=
  (U.length:ℝ) ≤ G ∧ ((dagger U).length:ℝ) ≤ G ∧
  ∀ s t, (schur Main.data n d).valid s t → ‖s‖=1 →
    ‖run U (clean (SchurCode.wires n d) a s)-clean (SchurCode.wires n d) a t‖ ≤ ε ∧ ‖run (dagger U) (clean (SchurCode.wires n d) a t)-clean (SchurCode.wires n d) a s‖ ≤ ε

attribute [local irreducible] bchProgram arrayProgram
theorem concrete_pair (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10) :
    let x := bchRequest n d ε
    let G := bchCost n d * (bchConstant*8^5*Real.log (n/ε)^5)
    implementsCompact (a:=bchWork x) n d (bchProgram x) G ε ∧
    implementsArray n d (arrayProgram x) (G+addition n d) ε := by sorry

theorem addition_comparison (n d : ℕ) : addition n d ≤ comparisonOrder n d := by sorry

/-- The fixed alphabet corollary, using the same four machines also when d varies.
The occupied array costs only the conversion of the cell register. -/
theorem fixed_programs :
    Generation.Uniform params bchWidth bchProgram ∧
    Generation.Uniform params bchWidth (fun x => dagger (bchProgram x)) ∧
    Generation.Uniform params arrayWidth arrayProgram ∧
    Generation.Uniform params arrayWidth (fun x => dagger (arrayProgram x)) ∧
    ∀ d : ℕ, 2≤d → ∃ K : ℝ, 0<K ∧ ∀ (n : ℕ) (ε : ℝ), 2≤n → 0<ε → ε≤1/10 →
      let x := bchRequest n d ε
      let G := K*n*Real.log (n/ε)^5
      implementsCompact (a:=bchWork x) n d (bchProgram x) G ε ∧
      implementsArray n d (arrayProgram x) G ε := by sorry

theorem array_standard_entry (l : SchurLabel n d) (i : Fin n)
    (j : Fin (GateBounds.bits n + GateBounds.bits n)) :
    code (fullOutput l) (Fin.natAdd (width (GT n d)) (finProdFinEquiv (i,j))) =
      SchurCode.address (l.2.2.val.symm i).val j := by sorry

theorem array_occupied (l : SchurLabel n d) (i : Fin (width (GT n d))) :
    code (fullOutput l) (Fin.castAdd (pathSpan n) i) = code (LabelConversion.output (tableau l)) i := by sorry

open LabelConversion (Index AlphabetEntry Packed actual symbols)

/-- The first block is the occupied alphabet, in rank order. -/
def letterBit (k : Fin (min n d)) (j : Fin (width (AlphabetEntry d))) :
    Fin (outputWidth n d) :=
  Fin.castAdd (pathSpan n)
    (Fin.castAdd (width (Packed (min n d*min n d) (Index n))) (finProdFinEquiv (k,j)))

theorem array_letter (l : SchurLabel n d) (k : Fin (min n d))
    (j : Fin (width (AlphabetEntry d))) :
    code (fullOutput l) (letterBit k j) =
      code (LabelRank.alphabet (symbols (tableau l)) k) j := by sorry

theorem array_valid (l : SchurLabel n d) (k : Fin (min n d)) :
    code (fullOutput l) (letterBit k
      (Fin.castAdd (width (RoutingRecord.Word (Nat.clog 2 d))) (0 : Fin 1))) = true ↔
      k.val < (LabelRank.letters (symbols (tableau l))).card := by sorry

theorem array_symbol (l : SchurLabel n d) (i : Fin n)
    (j : Fin (width (RoutingRecord.Word (Nat.clog 2 d)))) :
    code (fullOutput l) (letterBit ((actual (tableau l)).level i) (Fin.natAdd 1 j)) =
      ((symbols (tableau l) i).val).testBit j.val := by sorry

/-- Grid positions are row-major, with a binary integer at each position. -/
def gridBit (r k : Fin (min n d)) (j : Fin (width (Index n))) : Fin (outputWidth n d) :=
  Fin.castAdd (pathSpan n)
    (Fin.natAdd (width (Packed (min n d) (AlphabetEntry d)))
      (finProdFinEquiv (LabelConversion.slot r k,j)))

theorem array_grid (l : SchurLabel n d) (r k : Fin (min n d)) (j : Fin (width (Index n))) :
    code (fullOutput l) (gridBit r k j) =
      ((actual (tableau l)).length r k).testBit j.val := by sorry

theorem array_grid_shape (l : SchurLabel n d) (r k : Fin (min n d))
    (j : Fin (width (Index n))) (hk : k.val < (LabelRank.letters (symbols (tableau l))).card) :
    code (fullOutput l) (gridBit r k j) =
      (((Tableaux.gt (tableau l).2
        ((LabelRank.alphabet (symbols (tableau l)) k).2.val+1)).filter
          fun c => (Tableaux.row c).val = r.val).card).testBit j.val := by sorry

theorem array_injective (hn : 2≤n) (hd : 2≤d) :
    Function.Injective (fun l : SchurLabel n d => code (fullOutput l)) := by sorry

theorem array_norm_sq (hn : 2≤n) (hd : 2≤d) (α : SchurLabel n d → ℂ) :
    ‖arrayState α‖^2 = ∑ l, ‖α l‖^2 := by sorry

end FourierSchur.MainNumerical

end
end

-- Main Install Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The program of a selected device is charged separately from per-row physical space. -/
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

class Fee (s : Source) where
  overhead : Polynomial ℕ
  pay : ∀ A a z, 0 < OriginalAlphabet.Fan.Request.depth A a z → capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z →
    (s.word A a z).length ≤ 64000000000000*(capacity z)^5*(OriginalAlphabet.Fan.Request.depth A a z + overhead.eval (OriginalAlphabet.Fan.Request.depth A a z))^3

theorem default_fee (A a : ℝ) (z t : ℕ)
    (hd : 0 < OriginalAlphabet.Fan.Request.depth A a z) (hb : capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z) :
    (Device.gates A a z).length ≤ 64000000000000*(capacity z)^5*(OriginalAlphabet.Fan.Request.depth A a z + t)^3 := by sorry

def basic : Fee direct where
  overhead := 0
  pay A a z := default_fee A a z ((0 : Polynomial ℕ).eval (OriginalAlphabet.Fan.Request.depth A a z))

open PulseSlot.Variable.Physical.Digit.Unified (select)
variable {W : ℝ → ℝ → ℕ → ℕ} {U : ∀ A a z, Circuit (W A a z)}
variable {test : ℝ → ℝ → ℕ → Bool}

theorem chosen_fee (A a : ℝ) (z t : ℕ)
    (hd : 0 < OriginalAlphabet.Fan.Request.depth A a z) (hb : capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z)
    (h : test A a z = true → (U A a z).length ≤
      64000000000000*(capacity z)^5*(OriginalAlphabet.Fan.Request.depth A a z + t)^3) :
    (choose test U A a z).2.length ≤ 64000000000000*(capacity z)^5*(OriginalAlphabet.Fan.Request.depth A a z + t)^3 := by sorry

end FourierSchur.MainInstall

end
end
