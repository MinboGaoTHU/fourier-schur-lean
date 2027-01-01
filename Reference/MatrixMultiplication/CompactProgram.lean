import Reference.Workspace.StackSweep
import Reference.Workspace.Core
import Reference.Uniformity.RefinementMap
import Reference.Uniformity.RefineSlotCircuit
import Reference.AlphabetCircuits.DensePair
import Reference.Interactions.LedgerChosen
import Reference.Uniformity.RefineSlotPrefix
import Reference.Workspace.Ledger
import Reference.Workspace.Step
import Reference.MatrixMultiplication.Bill

-- Main Horner Compact Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible controlled rotation on a common clean workspace -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

def forward (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    MainXor.Map (regWidth n p (2*κ)) (regWidth n p (2*κ)) :=
  let H := process F hn hp (work_pos p κ d) κ d
  let C := (MainXor.Map.lift (BinaryMap.fst (sz hn hp) (planeWidth n (2*κ))))
  let Z := (MainXor.Map.lift (BinaryMap.snd (size n p) (pl hn (two_pos hk))))
  let A := pushTriple F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
  let B := (MainXor.Map.lift (BinaryMap.snd (size n (ShearGatesBudget.work p κ d)) (pl hn (two_pos hk))))
  C.pair (B.comp (A.comp ((H.comp C).pair Z)))

def backward (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    MainXor.Map (regWidth n p (2*κ)) (regWidth n p (2*κ)) :=
  let H := process F hn hp (work_pos p κ d) κ d
  let C := (MainXor.Map.lift (BinaryMap.fst (sz hn hp) (planeWidth n (2*κ))))
  let Z := (MainXor.Map.lift (BinaryMap.snd (size n p) (pl hn (two_pos hk))))
  let A := pullTriple F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
  let B := (MainXor.Map.lift (BinaryMap.snd (size n (ShearGatesBudget.work p κ d)) (pl hn (two_pos hk))))
  C.pair (B.comp (A.comp ((H.comp C).pair Z)))

theorem forward_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    MainXor.Evaluates (forward F hn hp hk d) (reg x)
      (reg ((relative (control κ d (ShearGatesBudget.work p κ d)) (2*κ)) x)) := by sorry

theorem forward_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    MainXor.Printed (fun a => forward F (hn a) (h₁ a) (hk a) (l a)) := by sorry

theorem backward_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    MainXor.Evaluates (backward F hn hp hk d) (reg x)
      (reg ((relative (control κ d (ShearGatesBudget.work p κ d)) (2*κ)).symm x)) := by sorry

theorem backward_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    MainXor.Printed (fun a => backward F (hn a) (h₁ a) (hk a) (l a)) := by sorry

def room (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :=
  MainXor.room (forward F hn hp hk d) (backward F hn hp hk d)

def program (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    Circuit (room F hn hp hk d) :=
  MainXor.bridge (forward F hn hp hk d) (backward F hn hp hk d)

theorem reg_fit (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    regWidth n p (2*κ) ≤ room F hn hp hk d := by sorry

attribute [local irreducible] forward backward MainXor.bridge MainXor.room
theorem program_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    run (program F hn hp hk d) (basisPad (room F hn hp hk d) (reg x)) =
      basisPad (room F hn hp hk d)
        (reg (relative (control κ d (ShearGatesBudget.work p κ d)) (2*κ) x)) := by sorry

theorem room_fast (F : MainSpace.Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    Fast (fun a => room F (hn a) (h₁ a) (hk a) (l a)) := by sorry

theorem program_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    Uniform parameters (fun a => room F (hn a) (h₁ a) (hk a) (l a))
      (fun a => program F (hn a) (h₁ a) (hk a) (l a)) := by sorry

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model Control GridFlagAux CountLayout ShearEndLayout
open NandCompiler (ket join zeros quantum quantum_ket clean_ket expand)
open SmallUniform (basisPad basisPad_trailing)
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesHorner (control)
open ShearGatesBudget (work)
open MainSpace (Family)
open MainHorner.Compact (room program reg_fit program_run)
open scoped Classical ShearGatesPhysical

variable {n p κ t a r w s m : ℕ} {τ : ℝ}

def extra (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :=
  room F hn hp hk d - regSize n p (2*κ)

theorem total (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    regSize n p (2*κ) + extra F hn hp hk d = room F hn hp hk d := by sorry

def gate (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    Circuit (widthAll n p κ t+extra F hn hp hk d) :=
  place (programLayout n p κ t _ (total F hn hp hk d)) (program F hn hp hk d)

theorem gate_length (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    (gate F hn hp hk d t).length = (program F hn hp hk d).length := by sorry

theorem gate_applied (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d t : ℕ) :
    Applied (κ:=κ) (a:=extra F hn hp hk d) (t:=t) (control κ d (work p κ d)) (gate F hn hp hk d t) := by sorry

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Horner Compact Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Simultaneous workspace and gate bounds for reusable XOR maps -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

/-- The workspace estimate always holds. Setting `full` additionally
includes an upper bound for every placement of the emitted gate list. -/
structure Pay (full : Bool) (F : MainXor.Map n m) (u : ℕ) : Prop where
  space : F.scratch ≤ u
  gates : full=true → MainXor.Bound F u

variable {full : Bool} {s j : ℕ}

theorem Pay.mono {A : MainXor.Map n m} (ha : Pay full A s) (h : s≤j) : Pay full A j := by sorry

theorem Pay.lift (full : Bool) (A : BinaryMap n m) :
    Pay full (MainXor.Map.lift A) (12*A.count+m) := by sorry

theorem Pay.comp {A : MainXor.Map n m} {B : MainXor.Map m k}
    (hb : Pay full B j) (ha : Pay full A s) : Pay full (B.comp A) (m+2*s+j) := by sorry

theorem Pay.pair {A : MainXor.Map n m} {B : MainXor.Map n k}
    (ha : Pay full A s) (hb : Pay full B j) : Pay full (A.pair B) (s+j) := by sorry

theorem Pay.chain {T : ℕ → MainXor.Map n n} {Z : MainXor.Map n m}
    (ht : ∀ i, Pay full (T i) s) (hz : Pay full Z j) (d : ℕ)
    (h : ∀ i, (T i).scratch ≤ (T 0).scratch) (h₀ : Z.scratch ≤ (T 0).scratch) :
    Pay full (MainXor.Map.chain T Z d (T 0).scratch h h₀) ((d+1)*(n+2*s)+j) := by sorry

def cap (n w t : ℕ) := 30*(w+1)^2*n*n + t

variable {F : MainSpace.Family τ} {hn : 0<n} {hp : 0<p} {hw : 0<w} {hq : 0<q} {hb : b+1+q≤w}

theorem cap_base (hc : k ≤ 30*(w+1)^2) : k*n*n ≤ cap n w t := by sorry

theorem cap_three (hn : 0<n) : 3 ≤ cap n w t := by sorry

theorem cap_span (hq : q≤w) : span n q ≤ cap n w t := by sorry

theorem cap_atom (op : WordOp) (hq : 0<q) (h : q≤w) :
    (arith op hn hq).count ≤ cap n w t := by sorry

theorem cap_fill (m : ℕ) (a : Fin n → Fin n → ℕ) :
    (fill hn hw m a).count ≤ cap n w t := by sorry

theorem cap_trim (hq : 0<q) (hb : b+1+q≤w) :
    (trim hn hw hq hb).count ≤ cap n w t := by sorry

theorem cap_vec (op : WordOp) (hq : 0<q) (h : q≤w) :
    (vector op hn hq).count ≤ 2*cap n w t := by sorry

theorem cap_minus : (minus hn hw).count ≤ 2*cap n w t := by sorry

theorem cap_turn (flag : Bool) : (turnMap hn hw flag).count ≤ 2*cap n w t := by sorry

theorem cap_center (hq : 0<q) : (center hn hq hw).count ≤ 6*cap n w t := by sorry

theorem cap_diag (m : ℕ) (a : ℤ) : (diagonal hn hw m a).count ≤ 2*cap n w t := by sorry

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model Finset Matrix Control
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesDecode (lift sandwich)
open ShearEndAction ShearEndUnitary
open ShearEndCircuit (output transfer)
open ShearEndJoint (State operator weights normalized restore conditional_norm weight_norm weight_ne)
open ShearEndEncoder (threshold)
open ShearGatesBudget (work)
open ShearGatesHorner (control)
open ShearGatesAccuracy (control_error)
open MainSpace (Family)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

variable {R : Type} [Fintype R] {n p l κ t a : ℕ} {A c L τ : ℝ}

def sweep (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t+extra F hn hp hk d) :=
  sandwich (prepareGate n p κ t _ J) (gate F hn hp hk d t)

theorem sweep_length (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) :
    (sweep F hn hp hk d J).length =
      2*J.length+(MainHorner.Compact.program F hn hp hk d).length := by sorry

theorem sweep_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (J : Circuit (SumWidth n κ t))
    (hJ : Tested (κ:=κ) (t:=t) (cutoff n l) (Real.exp (-A*L)/5) J)
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    ‖lift (sweep F hn hp hk d J) (encode κ t (extra F hn hp hk d) v) -
      encode κ t (extra F hn hp hk d) (operator U v)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Horner Compact Length
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Integer upper bounds through the two clean relative passes -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

variable {F : MainSpace.Family τ} {hn : 0<n} {hp : 0<p} {hw : 0<w} {hq : 0<q} {hb : b+1+q≤w}
variable {full : Bool}

theorem cap_mul (h : Pay full (F.low hn hw) t) :
    Pay full (mult F hn hw) (86*cap n w t) := by sorry

theorem cap_shift (h : Pay full (F.low hn hw) t) (hq : 0<q) (hb : b+1+q≤w) (flag : Bool) :
    Pay full (shift F hn hw hq hb flag) (608*cap n w t) := by sorry

theorem cap_pass (h : Pay full (F.low hn hw) t) (hp : 0<p) (he : p≤w) (κ d i : ℕ) :
    Pay full (pass F hn hp hw κ d i) (400*cap n w t) := by sorry

theorem cap_process (h : Pay full (F.low hn hw) t) (hp : 0<p) (he : p≤w) (κ d : ℕ) :
    Pay full (process F hn hp hw κ d) ((1000+1000*depth κ)*cap n w t) := by sorry

theorem cap_push (h : Pay full (F.low hn hw) t) (hq : 0<q) (hb : b+1+q≤w) (flag : Bool) :
    Pay full (pushMap F hn hw hq hb flag) (1400*cap n w t) := by sorry

theorem cap_pull (h : Pay full (F.low hn hw) t) (hq : 0<q) (hb : b+1+q≤w) (flag : Bool) :
    Pay full (pullMap F hn hw hq hb flag) (1400*cap n w t) := by sorry

theorem cap_forward (hk : 2≤κ) (d : ℕ) (h : Pay full (F.low hn (work_pos p κ d)) t) :
    Pay full (forward F hn hp hk d) ((30000+5000*depth κ)*cap n (ShearGatesBudget.work p κ d) t) := by sorry

theorem cap_backward (hk : 2≤κ) (d : ℕ) (h : Pay full (F.low hn (work_pos p κ d)) t) :
    Pay full (backward F hn hp hk d) ((30000+5000*depth κ)*cap n (ShearGatesBudget.work p κ d) t) := by sorry

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Quadratic workspace and exponent-sensitive gate bound -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

def factor (κ : ℕ) := 100000+20000*depth κ

theorem factor_bound (n p κ : ℕ) : factor κ ≤ 500000*parameter n p κ := by sorry

theorem cap_program (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    {full : Bool} (h : Pay full (F.low hn (work_pos p κ d)) t) :
    room F hn hp hk d ≤ factor κ * cap n (ShearGatesBudget.work p κ d) t ∧
    (full=true → room F hn hp hk d + (program F hn hp hk d).length ≤
      factor κ * cap n (ShearGatesBudget.work p κ d) t) := by sorry

def roomFee (F : MainSpace.Family τ) (z : ℕ) := 500000000000*(30+F.W)*z^13

theorem roomFee_poly (F : MainSpace.Family τ) : ElementarySize.IsPolynomial (roomFee F) := by sorry

theorem cap_workspace (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) :
    cap n w (F.low hn hw).scratch ≤ (30+F.W)*n^2*(w+Nat.clog 2 n+1)^6 := by sorry

theorem program_width (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (hd : d≤p) :
    room F hn hp hk d ≤ n^2 * roomFee F (parameter n p κ) := by sorry

def programFee (F : MainSpace.Family τ) := 500000000000 * (30 + (F.W:ℝ) + F.K)

theorem programFee_pos (F : MainSpace.Family τ) : 0 < programFee F := by sorry

theorem cap_estimate (F : MainSpace.Family τ) (hτ : Rank.omega < τ) (hn : 0<n) (hw : 0<w)
    (ht : (t:ℝ) ≤ F.K*(n:ℝ)^τ*((w:ℝ)+(Nat.clog 2 n:ℝ)+1)^6) :
    (cap n w ((F.low hn hw).scratch+t):ℝ) ≤
      (30+(F.W:ℝ)+F.K)*(n:ℝ)^τ*((w:ℝ)+(Nat.clog 2 n:ℝ)+1)^6 := by sorry

theorem program_cost (F : MainSpace.Family τ) (hτ : Rank.omega < τ) (hn : 0<n) (hp : 0<p)
    (hk : 2≤κ) (hd : d≤p) :
    ((room F hn hp hk d + (program F hn hp hk d).length:ℕ):ℝ) ≤
      ShearEndBudget.bound (programFee F) τ n p κ := by sorry

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Gate TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_sub nat_lt)
open SmallEraseTM SmallUniform
open MainShear (span)
open MainSpace (Family)

open Control (place)
open MainHorner.Compact (room program)
open ShearGatesDecode (sandwich)
variable {τ : ℝ} {f u e l b : ℕ → ℕ}

theorem extra_fast (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) :
    Fast (fun z => extra F (hn z) (h₁ z) (hk z) (l z)) := by sorry

theorem gate_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) (hb : Fast b) :
    Uniform parameters (fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => gate F (hn z) (h₁ z) (hk z) (l z) (b z)) := by sorry

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Space Low
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complete input and output handling for the compact product -/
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

def init (k : ℕ) (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    BinaryMap (span n p + span n p) (size S.v w k + size S.v w k) :=
  let A := inlet n (S.v^k) (pos S.hv k) hp hw
  let h := Nat.mul_pos hn (Nat.mul_pos hn hp)
  (A.comp (BinaryMap.fst h (span n p))).pair (A.comp (BinaryMap.snd (span n p) h))

def initial (k w : ℕ) (X : Words n p) := start (cap S.v k) (S.v^k) w X

theorem init_run (k : ℕ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (x : Inputs n p) :
    ComputesBits (init S k hn hp hw) (join (table x.1) (table x.2))
      (join (frame (initial S k w x.1)) (frame (initial S k w x.2))) := by sorry

def output (x : Inputs n p) :=
  product S.hv S.hR S.a S.b S.c (S.width n p) (S.depth n)
    (initial S (S.depth n) (S.width n p) x.1) (initial S (S.depth n) (S.width n p) x.2)

theorem exact_scaled (x : Inputs n p) (i j : Fin n) :
    output S x (clip (pos S.hv (S.depth n)) (addr (S.size n) 0 i.val j.val)) =
      BitVec.ofInt (S.width n p) ((S.d:ℤ)^(S.depth n) *
        (ModularProduct.signed x.1 * ModularProduct.signed x.2) i j) := by sorry

def low (hn : 0<n) (hp : 0<p) : MainXor.Map (span n p + span n p) (span n p) :=
  let k := S.depth n
  let hw := work_pos S.d k hp
  let finish := MainXor.Map.lift (outlet S.D k (S.size n) hn hp (pos S.hv k))
  (finish.comp (block S hw k)).comp (MainXor.Map.lift (init S k hn hp hw))

theorem low_run (hn : 0<n) (hp : 0<p) (x : Inputs n p) :
    MainXor.Computes (low S hn hp) (join (table x.1) (table x.2))
      (table (ShearGatesWords.lowProduct x)) := by sorry

theorem smaller (S : Scheme) (n : ℕ) : n^2 ≤ cap S.v (S.depth n) := by sorry

theorem init_fee (k : ℕ) (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    (init S k hn hp hw).count = 4*cap S.v k := by sorry

theorem low_room_raw (hn : 0<n) (hp : 0<p) :
    (low S hn hp).scratch ≤ 1024*(S.R+1)^2*(S.width n p+1)^2 * cap S.v (S.depth n) := by sorry

def total (hn : 0<n) (hp : 0<p) :=
  let k := S.depth n
  let hw := work_pos S.d k hp
  2*(12*(init S k hn hp hw).count + (size S.v (S.width n p) k + size S.v (S.width n p) k)) +
    (2*gate S.v S.R (S.width n p) k + (12*((restore S.D k hp).count*n*n) + span n p))

theorem low_bound (hn : 0<n) (hp : 0<p) : MainXor.Bound (low S hn hp) (total S hn hp) := by sorry

theorem total_bound (hn : 0<n) (hp : 0<p) :
    total S hn hp ≤ 65536*(S.R+1)^2*(S.width n p+1)^2 *
        Rank.arithmetic S.v (2*S.R) (S.v^2+2) (S.depth n) := by sorry

end FourierSchur.MainSpace

end
end

-- Main Horner Compact Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model ElementarySize
open MainSpace (Family)
open MainHorner.Compact (room program program_cost programFee)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)

variable {n p d κ t : ℕ} {τ : ℝ} {P : ℕ → ℕ}

def toll (F : Family τ) (P : ℕ → ℕ) (z : ℕ) :=
  2*(z+2*P z)+⌈programFee F⌉₊*z^22

theorem toll_poly (F : Family τ) (hP : IsPolynomial P) : IsPolynomial (toll F P) := by sorry

theorem sweep_eq (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ)
    (d : ℕ) (J : Circuit (SumWidth n κ t)) :
    widthAll n p κ t + extra F hn hp hk d + (sweep F hn hp hk d J).length =
      B (modes n) + (t+2*J.length) + (room F hn hp hk d + (program F hn hp hk d).length) := by sorry

theorem sweep_cost (F : Family τ) (hτ : Rank.omega<τ) (hP : IsPolynomial P)
    (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (hd : d≤p) (hv : bits (modes n) ≤ κ+1)
    (J : Circuit (SumWidth n κ t)) (hc : t+J.length ≤ modes n*P κ) :
    ((widthAll n p κ t + extra F hn hp hk d + (sweep F hn hp hk d J).length:ℕ):ℝ) ≤
      (n:ℝ)^τ * (toll F P (parameter n p κ):ℝ) := by sorry

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Horner Compact Printed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainShearEnd.Compact

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform
open MainSpace (Family)
open MainHorner.Compact (room program)
open ShearGatesDecode (sandwich)
variable {τ : ℝ} {f u e l b : ℕ → ℕ}

theorem sweep_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) (hb : Fast b)
    {J : ∀ z, Circuit (SumWidth (f z) (e z) (b z))}
    (hj : Uniform parameters (fun z => SumWidth (f z) (e z) (b z)) J) :
    Uniform parameters (fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => sweep F (hn z) (h₁ z) (hk z) (l z) (J z)) := by sorry

end FourierSchur.MainShearEnd.Compact

end
end

-- Main Space Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Parameters and literal printers for the reusable blocks -/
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

theorem cap_fast (v : ℕ) (hl : Small l) : Fast (fun q => cap v (l q)) := by sorry

theorem size_fast (v : ℕ) (hg : Fast g) (hl : Small l) :
    Fast (fun q => size v (g q) (l q)) := by sorry

theorem room_fast (R : ℕ) (hg : Fast g) (hf : Fast f) :
    Fast (fun q => room R (g q) (f q)) := by sorry

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem prep_fast (v R : ℕ) (hg : Fast g) (hl : Small l) :
    Fast (fun q => prep v R (g q) (cap v (l q))) := by sorry

theorem offset_fast (hg : Fast g) (hl : Small l) :
    Fast (fun q => MainXor.Stack.off (size S.v) S.R (g q) (l q)) := by sorry

theorem block_scratch (hg : Fast g) (hl : Small l) (hw : ∀ q, 0<g q) :
    Fast (fun q => (block S (hw q) (l q)).scratch) := by sorry

theorem pick_print (hg : Fast g) (hl : Small l) (hw : ∀ q, 0<g q)
    {r : ℕ → Fin S.R} (hr : Fast (fun q => (r q).val)) :
    MainXor.Printed (fun q => pick S (hw q) (l q) (r q)) := by sorry

theorem base_print (hg : Fast g) (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => base S (hw q)) := by sorry

theorem enter_print (a : Fin S.R → ZMat S.v) (hg : Small g) (hl : Small l)
    (hw : ∀ q, 0<g q) :
    WordPrinted (fun q => enter S.hv S.hR a (hw q) (l q)) := by sorry

theorem pre_print (hg : Small g) (hl : Small l) (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => pre S (hw q) (l q)) := by sorry

theorem post_print (hg : Small g) (hl : Small l) (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => post S (hw q) (l q)) := by sorry

theorem init_print (hl : Small l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hn : ∀ q, 0<f q) (hp : ∀ q, 0<e q) (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => MainXor.Map.lift (init S (l q) (hn q) (hp q) (hw q))) := by sorry

theorem outlet_machine (hf : Fast f) (he : Small e) (hn : ∀ q, 0<f q) (hp : ∀ q, 0<e q) :
    MainXor.Printed (fun q => MainXor.Map.lift (outlet S.D (S.depth (f q)) (S.size (f q))
      (hn q) (hp q) (pos S.hv (S.depth (f q))))) := by sorry

end FourierSchur.MainSpace

end
end
