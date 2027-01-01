import FourierSchur.MatrixMultiplication.CompactProgram
import FourierSchur.Workspace.Ledger
import FourierSchur.Workspace.StackSweep
import FourierSchur.Uniformity.PositiveMatchSortCost
import FourierSchur.Workspace.Step
import FourierSchur.Uniformity.PositiveVariableMiddleSplit
import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.Uniformity.PositiveMatrixSign
import FourierSchur.Uniformity.StageIOBounds
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Uniformity.RefinementMap
import FourierSchur.PulseGeneration.PathLabel

-- Main Space Rate
section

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
    S.width n p+1 ≤ (S.d+1)*(p+Nat.clog 2 n+1) :=
  Scale.precision S.rad n p S.d

theorem rate_bound (n p : ℕ) :
    65536*(S.R+1)^2*(S.width n p+1)^2 ≤ rate S * (p+Nat.clog 2 n+1)^6 :=
  Scale.rate S.rad n p S.d S.R

theorem low_room (hn : 0<n) (hp : 0<p) :
    (low S hn hp).scratch ≤
      (rate S * S.v^2)*n^2*(p+Nat.clog 2 n+1)^6 :=
  Scale.storage (p:=p) (d:=S.d) (R:=S.R) S.rad hn (low_room_raw S hn hp)

theorem total_rate (hτ : Rank.omega < τ) (hr : ((2*S.R : ℕ):ℝ) < (S.v:ℝ)^τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n p : ℕ} (hn : 0<n) (hp : 0<p),
      (total S hn hp:ℝ) ≤ K*(n:ℝ)^τ*((p:ℝ)+↑(Nat.clog 2 n)+1)^6 := by
  obtain ⟨K,hK,h⟩ := Scale.time S.rad S.capacity S.d hτ hr
  exact ⟨K,hK,fun {n p} hn hp => h (p:=p) hn (total_bound S hn hp)⟩

end FourierSchur.MainSpace

end
end

-- Main Space
section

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
    MainXor.Printed (fun q => block S (hw q) (l q)) :=
  MainXor.Stack.printed S.hR (size S.v) (base S) (pre S) (post S) (pick S)
    (size_fast S.v) (offset_fast S) (block_scratch S)
    (base_print S) (pre_print S) (post_print S) (pick_print S) (base_nonempty S)
    hg hl hw

theorem low_print (S : Scheme) (hf : Fast f) (hg : Small g)
    (hn : ∀ q, 0<f q) (hp : ∀ q, 0<g q) :
    MainXor.Printed (fun q => low S (hn q) (hp q)) := by
  have hl := (log_small S.rad).comp hf
  have hw := work_small S.d hl hg
  have ho := fun q => work_pos S.d (S.depth (f q)) (hp q)
  exact ((outlet_machine S hf hg hn hp).comp (block_print S hw hl ho)).comp
    (init_print S hl hf hg.binary hw.binary hn hp ho)

theorem of_scheme (S : Scheme) (hτ : Rank.omega < τ)
    (hr : ((2*S.R : ℕ):ℝ) < (S.v:ℝ)^τ) : Nonempty (Family τ) := by
  obtain ⟨K,hK,hB⟩ := total_rate S hτ hr
  refine ⟨⟨low S,low_run S,low_print S,K,hK,?_,rate S * S.v^2,low_room S⟩⟩
  intro n p hn hp
  exact ⟨_,low_bound S hn hp,hB hn hp⟩

theorem uniform_product (hτ : Rank.omega < τ) : Nonempty (Family τ) := by
  obtain ⟨v,R,hv,alg,hr⟩ := blocked hτ 2
  obtain ⟨d,hd,a,b,c,hi⟩ := Rank.integer_identity alg
  obtain ⟨D⟩ := divisor_exists hd
  let S : Scheme := ⟨v,R,d,hv,Rank.square_le_rank alg,D,a,b,c,hi⟩
  exact of_scheme S hτ hr

end FourierSchur.MainSpace

end
end

-- Main Horner Compact Circuit
section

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

theorem mdFit_zero (fit : Fits κ (2^b)) : Fits κ (2^0) := by
  unfold Fits at *
  have h : (2:ℕ)^0 ≤ 2^b := Nat.pow_le_pow_right (by decide) (Nat.zero_le _)
  have he : ((2^0:ℕ):ℝ) ≤ ((2^b:ℕ):ℝ) := Nat.cast_le.mpr h
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg κ)) le_rfl) fit

attribute [local irreducible] mcPrep MainGrover.reserve LinearOccupationRetained.tableBits MainReadout.execute
theorem mdVacuum_state (hκ : 2≤κ) (fit : Fits κ (2^b)) :
    ‖run (mdTrim (u:=2*κ+2*κ+mcPrepScratch κ) (mcPrep κ 0)) (ket (zeroBits (2*κ+2*κ+mcPrepScratch κ))) -
      clean (2*κ+2*κ) (mcPrepScratch κ) (signedState (2*κ) 0)‖ ≤ accuracy κ 0 := by
  have drop {p u : ℕ} (F : Circuit (p+u+0)) (v w : Space p) (e : ℝ)
      (hf : ‖run F (branch (zeroBits 0) (ExactThree.ket (zeroBits (p+u)))) -
        branch (zeroBits 0) (clean p u v)‖ ≤ e) (he : v=w) :
      ‖run (mdTrim (u:=p+u) F) (ket (zeroBits (p+u))) - clean p u w‖ ≤ e := by
    subst w
    rw [mdBranch_zero,mdBranch_zero] at hf
    exact hf
  exact drop (p:=2*κ+2*κ) (u:=mcPrepScratch κ) (mcPrep κ 0)
    (signedFamily κ 0 (zeroBits 0)) (signedState (2*κ) 0) _
    (mcPrep_run (b:=0) hκ (mdFit_zero fit) (zeroBits 0))
    (congrArg (signedState (2*κ)) (FlagFourier.number_zero 0))

def mdSignal (κ : ℕ) (i : Bits b) :=
  clean (width κ) (width κ+(MainReadout.aux (2*κ) + mcPrepScratch κ)) (signedFamily κ b i)

def mdPhaseCheck {n : ℕ} (A B : Circuit n) (x : Space n) (z : ℂ) (δ : ℝ) : Prop :=
  ‖run (A ++ B ++ dagger A) x - z • x‖ ≤ δ

theorem mdSignal_bound (hκ : 2≤κ) (fit : Fits κ (2^b)) (j : Fin b) (i : Bits b) :
    ‖run (mdSupply κ ++ mdBeam κ j ++ dagger (mdSupply κ)) (mdSignal κ i) -
      root j ^ number i • mdSignal κ i‖ ≤ phaseErr κ (2^b) := by
  have hz : ‖root j‖ = 1 := by simp [root]
  have hphase := CountCoordinates.phase (q:=2*κ) (by omega) hz (MainReadout.error (2*κ) j)
    (number i) (2^b) (BinaryQFT.number_lt i).le
  have he := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ CountQuant.bound κ (2^b)
    by unfold CountQuant.bound; positivity)).mp (hphase.trans (CountQuant.decay κ (2^b)))
  have aux (u : ℕ) (F : Circuit (2*κ+2*κ+u+0))
      (hF : ‖run (mdTrim (u:=2*κ+2*κ+u) F) (ket (zeroBits (2*κ+2*κ+u))) -
        clean (2*κ+2*κ) u (signedState (2*κ) 0)‖ ≤ accuracy κ 0) :
      let a := mdVacuum (p:=width κ) (y:=u) (MainReadout.aux (2*κ))
        (mdTrim (u:=width κ+u) F)
      let r := mdExecute (p:=width κ) (x:=MainReadout.aux (2*κ)) u (MainReadout.execute (2*κ) j)
      let y := clean (width κ) (width κ+(MainReadout.aux (2*κ)+u)) (signedFamily κ b i)
      mdPhaseCheck a r y (root j ^ number i) (phaseErr κ (2^b)) := by
    intro a r y
    exact mdRotation (ε:=accuracy κ 0) (δ:=CountQuant.bound κ (2^b)) (p:=width κ) (x:=MainReadout.aux (2*κ)) (y:=u)
      (mdTrim (u:=width κ+u) F) (MainReadout.execute (2*κ) j)
      (NandCompiler.quantum (CountGate.perm (MainReadout.rounded (2*κ) j) (2*κ)))
      (MainReadout.execute_run (2*κ) (by omega) j) (signedFamily κ b i)
      (signedState (2*κ) 0) hF
      (CountVacuum.signed_norm (2*κ) (number i) (by omega)) (z:=root j ^ number i) (by simp [hz]) he
  have hh : mdPhaseCheck (mdSupply κ) (mdBeam κ j) (mdSignal κ i) (root j ^ number i) (phaseErr κ (2^b)) :=
    aux (mcPrepScratch κ) (mcPrep κ 0) (mdVacuum_state hκ fit)
  exact hh

def mdClears {p a : ℕ} (G : Circuit (p+a+b)) (i : Bits b) (v : Space p) (e : ℝ) : Prop :=
  ‖run G (branch i (clean p a v)) - branch (zeroBits b) (clean p a v)‖ ≤ e

theorem mdJoined {p a : ℕ} (A : Circuit (p+a)) (C : Fin b → Circuit (p+a))
    (v : Bits b → Space p) {e : ℝ} (he : 0≤e) (hq : ∀ j, quiet (C j))
    (h : ∀ j i, mdPhaseCheck A (C j) (clean p a (v i)) (root j ^ number i) e)
    (i : Bits b) :
    mdClears (p:=p) (a:=a+3) (mdWrap (n:=p) (a:=a) (mdErase A C)) i (v i) ((b:ℝ)*e) :=
  mdWrap_run _ i (v i) (mdErase_run (δ:=e) (f:=A) (C:=C) (fun k => clean p a (v k)) he hq h i)

theorem mdReadout_run (hκ : 2≤κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖run (mdReadout κ b) (branch i (clean (width κ) (mdSpare κ) (signedFamily κ b i))) -
      branch (zeroBits b) (clean (width κ) (mdSpare κ) (signedFamily κ b i))‖ ≤ eraseErr κ b := by
  have hδ : 0 ≤ phaseErr κ (2^b) := by
    have := LinearOccupationOracle.accuracy_nonneg κ 0
    unfold phaseErr CountQuant.bound
    positivity
  have phase (j : Fin b) (x : Bits b) :
      mdPhaseCheck (mdSupply κ) (mdBeam κ j) (mdSignal κ x) (root j ^ number x) (phaseErr κ (2^b)) :=
    mdSignal_bound hκ fit j x
  have clear : mdClears (p:=width κ) (a:=mdSpare κ) (mdReadout κ b) i
      (signedFamily κ b i) (eraseErr κ b) :=
    mdJoined (p:=width κ) (a:=width κ + (MainReadout.aux (2*κ) + mcPrepScratch κ))
      (mdSupply κ) (fun j : Fin b => mdBeam κ j) (signedFamily κ b)
      hδ (fun j => mdBeam_quiet κ j) phase i
  exact clear

open ElementarySize (IsPolynomial)

theorem mdReadout_bound : ∃ P, IsPolynomial P ∧ ∀ κ b, 2≤κ → b≤κ+1 →
    mcPrepScratch κ ≤ P κ ∧ mdSpare κ ≤ P κ ∧
    (mcPrep κ b).length ≤ 2^b * P κ ∧ (mdReadout κ b).length ≤ P κ := by
  obtain ⟨P,hP,hp⟩ := mcPrep_bound
  obtain ⟨Q,hQ,hq⟩ := MainReadout.execute_bound
  refine ⟨mdFee P Q,mdPolynomial hP hQ,?_⟩
  intro κ b hk hb
  obtain ⟨ha,hc⟩ := hp κ b hk hb
  have hv := (hp κ 0 hk (Nat.zero_le _)).2
  rw [pow_zero,one_mul] at hv
  have hu : 1≤2*κ := by omega
  have hd := (hq (2*κ) 1 0 hu).1
  have hf : P κ ≤ mdFee P Q κ := by unfold mdFee;omega
  refine ⟨ha.trans hf,?_,hc.trans (Nat.mul_le_mul_left _ hf),
    mdReadout_fee (P:=P) (Q:=Q) κ b hb hv (fun j => (hq (2*κ) b j hu).2)⟩
  unfold mdSpare mdFee
  omega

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
      encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v)‖ ≤ Real.exp (-A*L) :=
  sweep_run (t:=scratch D n κ) F hn hp hk d hl hL ha hκ (D.encode (size_pos hn) hk) (tested D hn hk hl hA hL ha hκ) U v hv hU

theorem inverse_E_3 (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    ‖lift (dagger (circuit F D hn hp hk d)) (encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v)) -
      encode κ (scratch D n κ) (extra F hn hp hk d) v‖ ≤ Real.exp (-A*L) :=
  (ShearEnd.reverse (circuit F D hn hp hk d)
    (encode κ (scratch D n κ) (extra F hn hp hk d) v)
    (encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v))).trans_le
      (lemma_E_3 F D hn hp hk d hl hA hL ha hκ U v hv hU)

theorem coherent (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    let C := circuit F D hn hp hk d
    let x := encode κ (scratch D n κ) (extra F hn hp hk d) v
    let y := encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v)
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖lift C x - y‖ ≤ Real.exp (-A*L) ∧
      ‖lift (dagger C) y - x‖ ≤ Real.exp (-A*L) := by
  exact ⟨(encode_norm (κ:=κ) (t:=scratch D n κ) (a:=extra F hn hp hk d) hn hl v).trans hv,
    (encode_norm (κ:=κ) (t:=scratch D n κ) (a:=extra F hn hp hk d) hn hl (operator U v)).trans
      (((operator (R:=R) (l:=l) U).norm_map v).trans hv),
    lemma_E_3 F D hn hp hk d hl hA hL ha hκ U v hv hU,
    inverse_E_3 F D hn hp hk d hl hA hL ha hκ U v hv hU⟩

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
      (fun z => circuit F D (hn z) (h₁ z) (hk z) (l z)) :=
  sweep_print F hf hp hκ hd hn h₁ hk (scratch_fast D hf hκ)
    (J:=fun z => D.encode (size_pos (hn z)) (hk z))
    (D.encode_print (modes_fast hf) hκ (fun z => size_pos (hn z)) hk hv)

theorem circuit_cost (F : Family τ) (D : Driver) (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ n p κ d (hn : 0<n) (hp : 0<p) (hk : 2≤κ),
      d ≤ p → bits (modes n) ≤ κ+1 →
      ((widthAll n p κ (scratch D n κ)+extra F hn hp hk d+
        (circuit F D hn hp hk d).length : ℕ):ℝ) ≤ (n:ℝ)^τ * (P (parameter n p κ):ℝ) := by
  obtain ⟨P,hP,hc⟩ := D.encode_bound
  refine ⟨toll F P,toll_poly F hP,?_⟩
  intro n p κ d hn hp hk hd hv
  exact sweep_cost (t:=scratch D n κ) F hτ hP hn hp hk hd hv (D.encode (size_pos hn) hk)
    (hc (modes n) κ (size_pos hn) hk hv)

open MainHorner.Compact (room roomFee roomFee_poly program_width)

def widthFee (F : Family τ) (P : ℕ → ℕ) (z : ℕ) :=
  2*(z+2*P z)+roomFee F z

theorem widthFee_poly (F : Family τ) {P : ℕ → ℕ} (hP : IsPolynomial P) :
    IsPolynomial (widthFee F P) :=
  ((ElementarySize.const 2).mul (ElementarySize.index.add
    ((ElementarySize.const 2).mul hP))).add (roomFee_poly F)

theorem circuit_width (F : Family τ) (D : Driver) :
    ∃ P, IsPolynomial P ∧ ∀ n p κ d (hn : 0<n) (hp : 0<p) (hk : 2≤κ),
      d ≤ p → bits (modes n) ≤ κ+1 →
      widthAll n p κ (scratch D n κ)+extra F hn hp hk d ≤ n^2 * P (parameter n p κ) := by
  obtain ⟨P,hP,hc⟩ := D.encode_bound
  refine ⟨widthFee F P,widthFee_poly F hP,?_⟩
  intro n p κ d hn hp hk hd hv
  have hg := charge (p:=p) (t:=scratch D n κ) hP hv (hc (modes n) κ (size_pos hn) hk hv)
  have ha : B (modes n) + scratch D n κ ≤
      modes n*(parameter n p κ+2*P (parameter n p κ)) := by omega
  have he := total F hn hp hk d
  rw [← width_eq] at he
  have hw : widthAll n p κ (scratch D n κ) + extra F hn hp hk d =
      B (modes n) + scratch D n κ + room F hn hp hk d := by
    unfold widthAll SumWidth
    omega
  rw [hw,widthFee,mul_add,mul_left_comm (n^2) 2,← mul_assoc 2]
  exact Nat.add_le_add ha (program_width F hn hp hk hd)

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Numerical Generated
section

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

theorem width_iff : Main.Theorem_1_1 ↔ Width := MainSwap.main_iff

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
    generated (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0) (raw η) C c := by
  obtain ⟨a,U,hf,hr,h⟩ := h
  refine ⟨a,U,hf,hr,?_⟩
  intro x hx hq
  obtain ⟨hg,hv⟩ := h x hx hq
  refine ⟨hg.trans ?_,hv⟩
  have hn : (2:ℝ) ≤ x.1 := by exact_mod_cast hx.1
  have hq' : (10:ℝ) ≤ x.2.2 := by exact_mod_cast hq
  have hl : 0 ≤ Real.log (2*(x.1:ℝ)*x.2.2) := Real.log_nonneg (by nlinarith)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    (by linarith) (by linarith)) (by positivity)

/-- At any given margin it suffices to generate the single width family
at that same margin. The four numerical conclusions imply it as well. -/
theorem families_iff (hη : 0 < η) :
    Families η ↔ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n)
        (weight (1/4+η)) C c := by
  constructor
  · rintro ⟨C,c,hC,hc,_,⟨a,U,hf,hr,h⟩,_⟩
    exact ⟨C,c,hC,hc,a,U,hf,hr,fun x hx => h x ⟨hx.1,hx.2.1⟩⟩
  · intro h
    have ht : FourierSchur.Uniform.statement Main.data (9/4+η) := by
      apply (MainSwap.width_iff (by linarith)).mpr
      rwa [show (9:ℝ)/4+η-2 = 1/4+η by ring]
    unfold FourierSchur.Uniform.statement at ht
    rw [show (9:ℝ)/4+η-2 = 1/4+η by ring] at ht
    obtain ⟨C,c,hC,hc,hu,hn,hs,hd⟩ := ht
    exact ⟨C,c,hC,hc,relax_full hη hC hu,hn,hs,hd⟩

theorem numerical_generated (h : Width) (hη : 0 < η) : Families η := by
  apply (families_iff hη).mpr
  have hs := h (9/4+η) (by linarith [NineQuarters.omega_bound])
  rwa [show (9:ℝ)/4+η-2 = 1/4+η by ring] at hs

end FourierSchur.MainNumerical

end
end

-- Main Numerical Paper
section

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
    C * Real.log (2*(n:ℝ)*(⌈1/ε⌉₊:ℝ))^c ≤ (C*8^c) * Real.log (n/ε)^c := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (10:ℝ) ≤ ⌈1/ε⌉₊ := by exact_mod_cast (SmallUniform.bchRequest_control he hu).1
  have hv : (0:ℝ) ≤ Real.log (2*(n:ℝ)*(⌈1/ε⌉₊:ℝ)) := Real.log_nonneg (by nlinarith)
  have hw : 2*(n:ℝ)*(⌈1/ε⌉₊:ℝ) ≤ 2*n*(2*(⌈1/ε⌉₊:ℝ)) := by nlinarith
  have hl := (Real.log_le_log (by nlinarith) hw).trans (SmallUniform.bchRequest_log hn he hu).2
  have hL : 0 ≤ Real.log (n/ε) := zero_le_one.trans (Krovi.logarithm hn he hu).1
  rw [mul_assoc C,← Real.mul_rpow (by norm_num : (0:ℝ)≤8) hL]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hl hc.le) hC.le

theorem real_accuracy (hC : 0<C) (hc : 0<c)
    (hOK : ∀ n v, OK n v → 2≤n) (hg : ∀ n v, 0≤cost n v)
    (h : generated T OK cost C c) : Printed T OK cost (C*8^c) c := by
  obtain ⟨a,U,hf,hr,h⟩ := h
  refine ⟨a,U,hf,hr,?_⟩
  intro n v ε hv he hu x G
  obtain ⟨hq,heq,_⟩ := SmallUniform.bchRequest_control he hu
  obtain ⟨hb,ht⟩ := h x hv hq
  have hb' : ((U x).length:ℝ) ≤ G :=
    hb.trans (mul_le_mul_of_nonneg_left (scale_log (hOK n v hv) he hu hC hc) (hg n v))
  refine ⟨hb',by rw [dagger_cost]; exact hb',?_⟩
  intro u y hvalid hnorm
  have hs := (ht u y hvalid hnorm).trans heq
  refine ⟨hs,?_⟩
  rw [run_dagger, ← LinearIsometryEquiv.norm_map (run (U x)), map_sub,
    LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
  exact hs

theorem restricted_nonneg (η : ℝ) (n v : ℕ) : 0 ≤ restricted η n v :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (radius_nonneg n v) _)

theorem compact_nonneg (η : ℝ) (n d : ℕ) : 0 ≤ compact η n d :=
  add_nonneg (by positivity) (restricted_nonneg η n d)

theorem printed_four (h : Families η) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      Printed (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0)
        (fun n _ => (n:ℝ)^(9/8+η)) C c ∧
      Printed (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
        (fun n d => (n:ℝ)*bits d + weight (1/4+η) n d) C c := by
  obtain ⟨C,c,hC,hc,h1,h2,h3,h4⟩ := h
  exact ⟨C*8^c,c,by positivity,hc,
    real_accuracy hC hc (fun _ _ a => a.1) (fun _ _ => by positivity) h1,
    real_accuracy hC hc (fun _ _ a => a.1) (restricted_nonneg η) h2,
    real_accuracy hC hc (fun _ _ a => a.1) (restricted_nonneg η) h3,
    real_accuracy hC hc (fun _ _ a => a.1) (compact_nonneg η) h4⟩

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

theorem input_fits (n d : ℕ) : SchurCode.wires n d ≤ convertWidth n d :=
  adjacent_in (compactCellsSize n d) (width (GT n d)) (pathSpan n) (gridSpace n d)
    (le_refl (pathSpan n))

theorem output_fits (n d : ℕ) : outputWidth n d ≤ convertWidth n d :=
  adjacent_out (compactCellsSize n d) (pathSpan n) (pathSpan n) (gridFits n d)

theorem convert_ket (hn : 2≤n) (hd : 2≤d) (l : SchurLabel n d) :
    run (convert hn hd) (ReachPad (input_fits n d) (ket (SchurCode.output l))) =
      ReachPad (output_fits n d) (ket (code (fullOutput l))) := by
  rw [compact_parts l,fullOutput,pair_join]
  exact adjacent_transport (x:=code (LabelConversion.cellInput (tableau l)))
    (y:=gtBits l) (z:=standardIn l) (w:=standardIn l)
    (compactCellsPos hn hd) (occupiedGT_pos hn hd) (standardPath hn)
    (gridMachine hn hd) ([] : Circuit (pathSpan n))
    (cellFits n d) (gridFits n d) le_rfl le_rfl (gridMachine_ket hn hd (tableau l)) rfl

def compactState (α : SchurLabel n d → ℂ) : Space (SchurCode.wires n d) :=
  ∑ l, α l • ket (SchurCode.output l)

def arrayState (α : SchurLabel n d → ℂ) : Space (outputWidth n d) :=
  ∑ l, α l • ket (code (fullOutput l))

theorem convert_exact (hn : 2≤n) (hd : 2≤d) (α : SchurLabel n d → ℂ) :
    let x := ReachPad (input_fits n d) (compactState α)
    let y := ReachPad (output_fits n d) (arrayState α)
    run (convert hn hd) x = y ∧ run (dagger (convert hn hd)) y = x := by
  intro x y
  suffices h : run (convert hn hd) x = y from ⟨h,undo_action h⟩
  simp only [x,y,compactState,arrayState,map_sum,map_smul,convert_ket]
  erw [map_sum]
  exact Finset.sum_congr rfl (fun l _ => (map_smul _ _ _).symm)

def addition (n d : ℕ) := 6400000*((min n d)^2+n*GateBounds.bits d)*(Nat.clog 2 n)^4

theorem convert_cost (hn : 2≤n) (hd : 2≤d) :
    (convert hn hd).length ≤ addition n d ∧ (dagger (convert hn hd)).length ≤ addition n d := by
  rw [dagger_cost,and_self]
  obtain ⟨hv,h₁,h₂,_⟩ := grid_dimensions hn hd
  have hp : pathSpan n ≤ compactCellsSize n d :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hg := (gridMachine_bound hn hd).1
  apply (adjacent_fee (compactCellsPos hn hd) (occupiedGT_pos hn hd) (standardPath hn)
    (gridMachine hn hd) ([] : Circuit (pathSpan n))).trans
  have hu : 400000*gridVolume n d ≤ addition n d :=
    (Nat.mul_le_mul_left _ (grid_volume_polylog hn d)).trans_eq (by
      unfold addition GateBounds.bits
      ring)
  rw [List.length_nil]
  omega

theorem convert_print {f g : ℕ → ℕ} (hf : Fast f) (hg : Fast g)
    (hn : ∀ z, 2≤f z) (hd : ∀ z, 2≤g z) :
    Generation.Uniform parameters (fun z => convertWidth (f z) (g z))
      (fun z => convert (hn z) (hd z)) :=
  adjacent_print (compactCellsSize_fast hf hg) (packedGT_width_fast hf hg)
    (pathSpan_fast.comp hf) (gridSpace_fast hf hg) (pathSpan_fast.comp hf)
    (fun z => compactCellsPos (hn z) (hd z)) (fun z => occupiedGT_pos (hn z) (hd z))
    (fun z => standardPath (hn z)) (gridMachine_print hf hg hn hd)
    (PositiveConnect.empty_print (pathSpan_fast.comp hf))

def convertAtWidth (x : Instance) :=
  convertWidth (degree (schurLabelsKey x)) (ledgerDimension (schurLabelsKey x))

def convertAt (x : Instance) : Circuit (convertAtWidth x) :=
  convert (degree_ge (schurLabelsKey x)) (ledgerDimension_ge (schurLabelsKey x))

theorem convertAt_print : Generation.Uniform params convertAtWidth convertAt :=
  uniform_instance (convert_print degree_fast ledgerDimension_fast degree_ge ledgerDimension_ge)
    (f:=schurLabelsKey) schurLabelsKey_fast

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
    (h : ‖run U v - t‖ ≤ ε) : ‖run (dagger U) t - v‖ ≤ ε := by
  rw [run_dagger, ← LinearIsometryEquiv.norm_map (run U),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

theorem reverse_price {w : ℕ} (U : Circuit w) {G : ℝ}
    (h : (U.length:ℝ) ≤ G) : ((dagger U).length:ℝ) ≤ G := by
  rw [dagger_cost]
  exact h

theorem compact_valid (x : Tableaux.Word n d → ℂ) :
    (schur Main.data n d).valid (load (SchurCode.code n d).input x)
      (compactState (Canonical.transform x)) := by
  have hp := Main.schur_valid x
  have hh := SignPost.load_eq (SchurCode.code n d).output (Canonical.transform x)
  exact (congrArg ((schur Main.data n d).valid (load (SchurCode.code n d).input x)) hh).mp hp

theorem serial_clean_bound {u v a w : ℕ} (hb : u ≤ w) (hc : v ≤ w)
    (A : Circuit (u+a)) (B : Circuit w) {x y : Space u} {z : Space v}
    (ha : ‖run A (clean u a x) - clean u a y‖ ≤ ε)
    (hh : run B (ReachPad hb y) = ReachPad hc z) :
    ‖run (plainSerial A B) (ReachPad ((Nat.le_add_right u a).trans (Nat.le_add_right ..)) x)
      - ReachPad (hc.trans (Nat.le_add_left ..)) z‖ ≤ ε := by
  have H := serial_norm (x:=x) (Nat.le_add_right u a) hb hc A B hh
  rw [ReachPad_add] at H
  exact H.trans_le ha

theorem attach_array {a : ℕ} {G : ℝ} (hn : 2≤n) (hd : 2≤d)
    (U : Circuit (SchurCode.wires n d+a)) (hg : (U.length:ℝ) ≤ G)
    (he : ∀ s t, (schur Main.data n d).valid s t → ‖s‖=1 →
      ‖run U (clean (SchurCode.wires n d) a s)-clean (SchurCode.wires n d) a t‖ ≤ ε) :
    implementsArray n d (plainSerial U (convert hn hd)) (G+addition n d) ε := by
  have h : ((plainSerial U (convert hn hd)).length:ℝ) ≤ G+addition n d := by
    rw [plainSerial_length,Nat.cast_add]
    exact add_le_add hg (Nat.cast_le.mpr (convert_cost hn hd).1)
  let hi := Nat.le_add_right (SchurCode.wires n d) a
  refine ⟨hi.trans (Nat.le_add_right ..),(output_fits n d).trans (Nat.le_add_left ..),
    h,reverse_price _ h,?_⟩
  intro x s t hs
  have hf := serial_clean_bound (input_fits n d) (output_fits n d)
    U (convert hn hd) (he _ _ (compact_valid x) hs) (convert_exact hn hd (Canonical.transform x)).1
  refine ⟨hf,?_⟩
  exact reverse_error (plainSerial U (convert hn hd)) _ _ hf

theorem attach_indexed {a m b : ℕ} {G : ℝ} (hn : 2≤n) (hd : 2≤d)
    (U : Circuit (SchurCode.wires n d+a)) (hg : (U.length:ℝ) ≤ G)
    (he : ∀ s t, (schur Main.data n d).valid s t → ‖s‖=1 →
      ‖run U (clean (SchurCode.wires n d) a s)-clean (SchurCode.wires n d) a t‖ ≤ ε)
    (hm : 2≤m) (hb : 2≤b) (hm' : m=n) (hb' : b=d) :
    implementsArray n d (plainSerial U (convert hm hb)) (G+addition n d) ε := by
  subst m b
  exact attach_array hn hd U hg he

def ArrayPrinted (F : ℕ → ℕ → ℝ) (C c : ℝ) : Prop :=
  ∃ (w : Instance → ℕ) (V : ∀ x, Circuit (w x)),
    Generation.Uniform params w V ∧ Generation.Uniform params w (fun x => dagger (V x)) ∧
    ∀ (n d : ℕ) (ε : ℝ), 2≤n → 2≤d → 0<ε → ε≤1/10 →
      implementsArray n d (V (n,d,⌈1/ε⌉₊))
        (F n d * (C*Real.log (n/ε)^c) + addition n d) ε

theorem occupied {F : ℕ → ℕ → ℝ}
    (h : Printed (schur Main.data) (fun n d => 2≤n ∧ 2≤d) F C c) :
    ArrayPrinted F C c := by
  obtain ⟨a,U,hf,_,h⟩ := h
  have hu := uniform_plainSerial hf convertAt_print
  refine ⟨_,_,hu,TMAdjoint.uniform_dagger hu,?_⟩
  intro n d ε hn hd he ht
  obtain ⟨hg,_,hw⟩ := h n d ε ⟨hn,hd⟩ he ht
  obtain ⟨hl,hr⟩ := ledgerRequest_eq hn hd
  exact attach_indexed (a:=a (n,d,⌈1/ε⌉₊)) hn hd (U (n,d,⌈1/ε⌉₊))
    hg (fun _ _ hv hx => (hw _ _ hv hx).1) (degree_ge _) (ledgerDimension_ge _) hl hr

theorem numerical_bounds (h : Width) (hη : 0<η) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      Printed (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0)
        (fun n _ => (n:ℝ)^(9/8+η)) C c ∧
      Printed (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
        (fun n d => (n:ℝ)*GateBounds.bits d + weight (1/4+η) n d) C c ∧
      ArrayPrinted (fun n d => (n:ℝ)*GateBounds.bits d+weight (1/4+η) n d) C c := by
  obtain ⟨C,c,hC,hc,h1,h2,h3,h4⟩ := printed_four (numerical_generated h hη)
  exact ⟨C,c,hC,hc,h1,h2,h3,h4,occupied h4⟩

/-- The conversion applies to the full range of Theorem 1.1. -/
theorem occupied_bounds (h : Width) (hτ : Rank.omega < τ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      ArrayPrinted (fun n d => (n:ℝ)*GateBounds.bits d+weight (τ-2) n d) C c := by
  obtain ⟨C,c,hC,hc,_,_,_,hs⟩ := width_iff.mpr h τ hτ
  refine ⟨C*8^c,c,by positivity,hc,occupied (real_accuracy hC hc
    (fun _ _ hx => hx.1) ?_ hs)⟩
  intro n d
  exact add_nonneg (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (radius_nonneg n d) _))

/-- The array printer uses exactly the compact program followed by the cell conversion.
The standard tableau continues to use its entry order. -/
def arrayWidth (x : Instance) := bchWidth x + convertAtWidth x

def arrayProgram (x : Instance) : Circuit (arrayWidth x) :=
  plainSerial (bchProgram x) (convertAt x)

theorem array_uniform :
    Generation.Uniform params arrayWidth arrayProgram ∧
    Generation.Uniform params arrayWidth (fun x => dagger (arrayProgram x)) := by
  have h := uniform_plainSerial bchProgram_uniform convertAt_print
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

def implementsCompact {a : ℕ} (n d : ℕ) (U : Circuit (SchurCode.wires n d+a)) (G ε : ℝ) : Prop :=
  (U.length:ℝ) ≤ G ∧ ((dagger U).length:ℝ) ≤ G ∧
  ∀ s t, (schur Main.data n d).valid s t → ‖s‖=1 →
    ‖run U (clean (SchurCode.wires n d) a s)-clean (SchurCode.wires n d) a t‖ ≤ ε ∧ ‖run (dagger U) (clean (SchurCode.wires n d) a t)-clean (SchurCode.wires n d) a s‖ ≤ ε

attribute [local irreducible] bchProgram arrayProgram
theorem concrete_pair (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10) :
    let x := bchRequest n d ε
    let G := bchCost n d * (bchConstant*8^5*Real.log (n/ε)^5)
    implementsCompact (a:=bchWork x) n d (bchProgram x) G ε ∧
    implementsArray n d (arrayProgram x) (G+addition n d) ε := by
  intro x G
  obtain ⟨hq,hq',_⟩ := bchRequest_control he hu
  have hg : ((bchProgram x).length:ℝ) ≤ G := by
    have ha := (bchProgram_rate x hn hd hq).trans (mul_le_mul_of_nonneg_left
      (scale_log hn he hu bchConstant_pos (show (0:ℝ)<5 by norm_num)) (bchCost_nonneg n d))
    rw [show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_natCast] at ha
    exact ha
  have hf : ∀ s t, (schur Main.data n d).valid s t → ‖s‖=1 →
      ‖run (bchProgram x) (clean (SchurCode.wires x.1 x.2.1) (bchWork x) s)-clean (SchurCode.wires x.1 x.2.1) (bchWork x) t‖ ≤ ε := by
    obtain ⟨R,hr,hc⟩ := bchProgram_action x hn hd (show 0<⌈1/ε⌉₊ by omega)
    intro s t ht hs
    exact (hc.clean hr ht hs).trans hq'
  refine ⟨⟨hg,reverse_price _ hg,?_⟩,?_⟩
  · intro s t ht hs
    refine ⟨hf s t ht hs,?_⟩
    exact reverse_error (bchProgram x) _ _ (hf s t ht hs)
  · obtain ⟨hl,hr⟩ := ledgerRequest_eq hn hd
    unfold arrayProgram
    exact attach_indexed (a:=bchWork x) hn hd (bchProgram x) hg hf
      (degree_ge _) (ledgerDimension_ge _) hl hr

theorem addition_comparison (n d : ℕ) : addition n d ≤ comparisonOrder n d := by
  unfold addition GateBounds.bits comparisonOrder
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.add_le_add_right
    (Nat.le_add_right _ _) _))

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
      implementsArray n d (arrayProgram x) G ε := by
  refine ⟨bchProgram_uniform,bchProgram_inverse,array_uniform.1,array_uniform.2,?_⟩
  intro d hd
  have hpos := fixedCharge_pos hd
  have hb := bchConstant_pos
  refine ⟨fixedCharge d*(bchConstant*8^5+96000000006600*3^4),by positivity,?_⟩
  intro n ε hn he hu x G
  have hL := zero_lt_one.trans_le (Krovi.logarithm hn he hu).1
  have h₀ : bchCost n d * (bchConstant*8^5*Real.log (n/ε)^5) + addition n d ≤ G := by
    apply (add_le_add le_rfl ((Nat.cast_le.mpr (addition_comparison n d)).trans
      (bch_conversion_rate hn hd he hu))).trans
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_right (bch_fixed_cost n d) (by positivity)).trans_eq
      (by unfold G; ring)
  have h₁ := (le_add_of_nonneg_right (Nat.cast_nonneg (addition n d))).trans h₀
  obtain ⟨⟨hg,hg',ha⟩,hi,ho,hf,hr,hc⟩ := concrete_pair hn hd he hu
  exact ⟨⟨hg.trans h₁,hg'.trans h₁,ha⟩,hi,ho,hf.trans h₀,hr.trans h₀,hc⟩

theorem array_standard_entry (l : SchurLabel n d) (i : Fin n)
    (j : Fin (GateBounds.bits n + GateBounds.bits n)) :
    code (fullOutput l) (Fin.natAdd (width (GT n d)) (finProdFinEquiv (i,j))) =
      SchurCode.address (l.2.2.val.symm i).val j := by
  rw [fullOutput,LabelConversion.code_pair,SchurCode.join_right]
  change SchurCode.pack (fun t => code (SchurCode.position l t)) (finProdFinEquiv (i,j)) = _
  erw [SchurCode.pack_bit,LabelConversion.code_position]
  rfl

theorem array_occupied (l : SchurLabel n d) (i : Fin (width (GT n d))) :
    code (fullOutput l) (Fin.castAdd (pathSpan n) i) = code (LabelConversion.output (tableau l)) i := by
  rw [fullOutput,LabelConversion.code_pair]
  exact SchurCode.join_left _ _ i

open LabelConversion (Index AlphabetEntry Packed actual symbols)

/-- The first block is the occupied alphabet, in rank order. -/
def letterBit (k : Fin (min n d)) (j : Fin (width (AlphabetEntry d))) :
    Fin (outputWidth n d) :=
  Fin.castAdd (pathSpan n)
    (Fin.castAdd (width (Packed (min n d*min n d) (Index n))) (finProdFinEquiv (k,j)))

theorem array_letter (l : SchurLabel n d) (k : Fin (min n d))
    (j : Fin (width (AlphabetEntry d))) :
    code (fullOutput l) (letterBit k j) =
      code (LabelRank.alphabet (symbols (tableau l)) k) j := by
  rw [letterBit,array_occupied,LabelConversion.output,LabelConversion.code_pair,
    SchurCode.join_left]
  exact SchurCode.pack_bit (fun t => code (LabelRank.alphabet (symbols (tableau l)) t)) k j

theorem array_valid (l : SchurLabel n d) (k : Fin (min n d)) :
    code (fullOutput l) (letterBit k
      (Fin.castAdd (width (RoutingRecord.Word (Nat.clog 2 d))) (0 : Fin 1))) = true ↔
      k.val < (LabelRank.letters (symbols (tableau l))).card := by
  rw [array_letter]
  change code ((LabelRank.alphabet (symbols (tableau l)) k).1,
    (LabelRank.alphabet (symbols (tableau l)) k).2) _ = true ↔ _
  rw [LabelConversion.code_pair,SchurCode.join_left]
  exact LabelRank.occupied (symbols (tableau l)) k

theorem array_symbol (l : SchurLabel n d) (i : Fin n)
    (j : Fin (width (RoutingRecord.Word (Nat.clog 2 d)))) :
    code (fullOutput l) (letterBit ((actual (tableau l)).level i) (Fin.natAdd 1 j)) =
      ((symbols (tableau l) i).val).testBit j.val := by
  let k := (actual (tableau l)).level i
  let e := LabelRank.alphabet (symbols (tableau l)) k
  rw [array_letter]
  change code (e.1,e.2) (Fin.natAdd 1 j) = _
  erw [LabelConversion.code_pair,SchurCode.join_right,LabelConversion.code_fin]
  exact congrArg (fun x : ℕ => x.testBit j.val)
    (LabelRank.alphabet_spec (symbols (tableau l)) i).2

/-- Grid positions are row-major, with a binary integer at each position. -/
def gridBit (r k : Fin (min n d)) (j : Fin (width (Index n))) : Fin (outputWidth n d) :=
  Fin.castAdd (pathSpan n)
    (Fin.natAdd (width (Packed (min n d) (AlphabetEntry d)))
      (finProdFinEquiv (LabelConversion.slot r k,j)))

theorem array_grid (l : SchurLabel n d) (r k : Fin (min n d)) (j : Fin (width (Index n))) :
    code (fullOutput l) (gridBit r k j) =
      ((actual (tableau l)).length r k).testBit j.val := by
  rw [gridBit,array_occupied,LabelConversion.output,LabelConversion.code_pair,
    SchurCode.join_right]
  change SchurCode.pack (fun t => code ((actual (tableau l)).grid t))
    (finProdFinEquiv (LabelConversion.slot r k,j)) = _
  rw [SchurCode.pack_bit,LabelConversion.Layout.grid_slot,LabelConversion.code_fin]
  exact congrArg (fun x : ℕ => x.testBit j.val)
    (LabelConversion.idx_val ((actual (tableau l)).length_le r k))

theorem array_grid_shape (l : SchurLabel n d) (r k : Fin (min n d))
    (j : Fin (width (Index n))) (hk : k.val < (LabelRank.letters (symbols (tableau l))).card) :
    code (fullOutput l) (gridBit r k j) =
      (((Tableaux.gt (tableau l).2
        ((LabelRank.alphabet (symbols (tableau l)) k).2.val+1)).filter
          fun c => (Tableaux.row c).val = r.val).card).testBit j.val := by
  rw [array_grid,LabelConversion.occupied_length _ _ _ hk]

theorem array_injective (hn : 2≤n) (hd : 2≤d) :
    Function.Injective (fun l : SchurLabel n d => code (fullOutput l)) := by
  intro l r e
  apply SchurCode.output_injective
  apply SmallUniform.ket_inj
  apply (ReachPad (input_fits n d)).injective
  apply (run (convert hn hd)).injective
  change code (fullOutput l) = code (fullOutput r) at e
  rw [convert_ket,convert_ket,e]

theorem array_norm_sq (hn : 2≤n) (hd : 2≤d) (α : SchurLabel n d → ℂ) :
    ‖arrayState α‖^2 = ∑ l, ‖α l‖^2 := by
  let enc : SchurLabel n d ↪ Bits (outputWidth n d) := ⟨_,array_injective hn hd⟩
  have h : load enc α = arrayState α := SignPost.load_eq enc α
  rw [← h]
  exact SchurCode.load_norm_sq enc α

end FourierSchur.MainNumerical

end
end

-- Main Install Fee
section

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
    (Device.gates A a z).length ≤ 64000000000000*(capacity z)^5*(OriginalAlphabet.Fan.Request.depth A a z + t)^3 := by
  have hh := Deploy.Bill.bill (cap z) hd hb
  exact ((Nat.le_add_right _ _).trans hh).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) 3))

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
    (choose test U A a z).2.length ≤ 64000000000000*(capacity z)^5*(OriginalAlphabet.Fan.Request.depth A a z + t)^3 := by
  have aux (s : Bool) {n m : ℕ} (u : Circuit n) (v : Circuit m) (r : ℕ)
      (hu : s = true → u.length ≤ r) (hv : v.length ≤ r) : (select s u v).2.length ≤ r := by
    cases s
    · exact hv
    · exact hu rfl
  exact aux (test A a z) (U A a z) (Device.gates A a z) _ h (default_fee A a z t hd hb)

end FourierSchur.MainInstall

end
end
