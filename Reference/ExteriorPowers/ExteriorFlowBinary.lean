import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.Arithmetic.ModularOperations
import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.ExteriorPowers.ExteriorFieldGroupsStandard
import Reference.CollectiveSwaps.RatioLarge
import Reference.ExteriorPowers.ExteriorFlowFlags
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.SchurTransform.RefinementCircuit
import Reference.AlphabetCircuits.GridSurround
import Reference.Hecke.SuccessiveMeasurements
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.ExteriorPowers.MomentEstimates
import Reference.AlphabetCircuits.GridRequestTM
import Reference.AlphabetCircuits.ScheduleCutoff

-- Exterior Flow Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact conversion from the selected clock word to the retained
H⁺ clock at half the time, including sign extension and extra precision.
There is no further rounding at this conversion. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

theorem half_quant (hp : τ+1 ≤ p) (ht : clock τ t = t) :
    quant p (t/2) = (clockWord τ t).signExtend (2*p+4) <<< (p-(τ+1)) := by sorry

def source (τ : ℕ) (i : ℕ) : Fin (τ+2) := ⟨min i (τ+1),by omega⟩

theorem source_spec (w : BitVec (τ+2)) (i : ℕ) :
    code w (source τ i) = if i < τ+2 then w.getLsbD i else w.msb := by sorry

def slice (τ p : ℕ) (w : BitVec (τ+2)) : Bits (2*p+4) :=
  fun i => if i.val < p-(τ+1) then false else code w (source τ (i.val-(p-(τ+1))))

theorem slice_exact (hp : τ+1 ≤ p) (ht : clock τ t = t) :
    slice τ p (clockWord τ t) = code (quant p (t/2)) := by sorry

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A reversible copy from an arbitrary addressed tape row to the
leading signed digits of the retained local clock. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

def count (τ p : ℕ) := 2*p+3-(p-(τ+1))
def destination (τ p : ℕ) (i : Fin (count τ p+1)) : Fin (2*p+4) :=
  ⟨i.val + (p-(τ+1)),by have := i.isLt; unfold count at this; omega⟩

theorem destination_injective (τ p : ℕ) : Function.Injective (destination τ p) := by sorry

def wiring (p : ℕ) (f : Fin (τ+2) → Fin a) : Transfers (count τ p) (a+(2*p+4)) where
  src i := left a (2*p+4) (f (source τ i.val))
  dst i := right a (2*p+4) (destination τ p i)
  apart _ _ := separate _ _ _ _
  distinct := (right_inj a _).comp (destination_injective τ p)

def load (p : ℕ) (f : Fin (τ+2) → Fin a) : Circuit (a+(2*p+4)) :=
  sendBits (wiring p f)

theorem cost (p : ℕ) (f : Fin (τ+2) → Fin a) :
    (load p f).length ≤ 2*p+4 := by sorry

theorem read_active (p : ℕ) (w : BitVec (τ+2)) (i : Fin (count τ p+1)) :
    slice τ p w (destination τ p i) = code w (source τ i.val) := by sorry

theorem read_passive (p : ℕ) (w : BitVec (τ+2)) (j : Fin (2*p+4))
    (h : ∀ i : Fin (count τ p+1), destination τ p i ≠ j) :
    slice τ p w j = false := by sorry

theorem load_run (hp : τ+1 ≤ p) (f : Fin (τ+2) → Fin a) (x : Bits a)
    (ht : clock τ t = t) (hx : x ∘ f = code (clockWord τ t)) :
    Model.run (load p f) (ket (join x (zeros (2*p+4)))) =
      ket (join x (code (quant p (t/2)))) := by sorry

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Slice Counts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Stability of the spectral cuts under every auxiliary operation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)
variable [FiniteDimensional ℂ E] [CompleteSpace E]

theorem bad_independent (ha : AdjointUnits p.A) (L b : ℕ) (M : ℝ) (P : Module.End ℂ E)
    (h : ∀ i j, Commute (p.A i j) P) : Commute (p.bad ha L b M) P := by sorry

end FourierSchur.ExteriorFlow.Physical

/-! The good subspace is invariant at every intermediate group in the physical sequence, including prefixes in arbitrary order. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open ExteriorHaar (W Register localData standardData route routing route_data lettersByGroup group_letter)
open ExteriorFlow (Choice install install_data)
open TransportWords (filtration)
open WordCasimir (vec E V)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l g r m L b : ℕ} {M : ℝ} {d : Bool} {v : Choice} {hg : ∃ n : ℕ, g = 2^n}

open ExteriorFlow (phase mix)
open ExteriorHaar (groupHamilton groupInteraction_eq groupTerm continuousEnd localField rawGroups)

theorem bad_group (k l r : ℕ) (hg : ∃ n : ℕ, g = 2^n) (d : Bool) (v : Choice)
    (L b : ℕ) (M : ℝ) (a : Fin g) :
    let op := install k l r hg d v
    Commute (op.bad (install_data v d) L b M) (groupTerm op.A v.2.1 a) := by sorry

theorem bad_exp {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {A P : Op X} (h : Commute P A) (t : ℝ) :
    Commute P (phase A t) := by sorry

theorem bad_local (k l r : ℕ) (hg : ∃ n : ℕ, g = 2^n) (d : Bool) (v : Choice)
    (L b : ℕ) (M : ℝ) (a : Fin g) (t : ℝ) :
    let op := install k l r hg d v
    Commute (continuousEnd (W k l g r) (op.bad (install_data v d) L b M))
      (phase (groupHamilton k l d v.1 v.2.1 (mix r hg v) a) t) := by sorry

theorem good_prefix {x : W k l g r}
    (hx : (install k l r hg d v).bad (install_data v d) L b M x = 0)
    (G : List (Fin g)) (t : ℝ) :
    ∃ y, (install k l r hg d v).bad (install_data v d) L b M y = 0 ∧
      rawGroups k l r d v G t (route k l (routing r hg d v) x) =
        route k l (routing r hg d v) y := by sorry

end FourierSchur.ExteriorTint.Local

end
end
end

-- Exterior Flow Continuous Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The end point and pulse count. The subdivision count is
independent of the real time, including the zero branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open PaddedPhysical (orbit orbit_norm SetZero schedule iterate_bound blockHamiltonian)
open HaarDynamics (chosen_count chosen_regime)

variable [NeZero g] [NeZero r]

theorem continuous_loop
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : SetZero ψ)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖ψ‖ = 1)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4+1))^2 ≤ L) :
    let n := repetitions L A a
    let σ := PaddedTime.scale y n / 2
    let T := Duhamel.evolve (E:=Total k l g r D.n) (grid k l r D.n (chosen_count hg) dual)
      (PaddedPhysical.schedule L dual y) σ
    ‖(T^(4*n)) (ready dual D ψ) -
      ready dual D
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤
      Real.exp (-A*L) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Timing Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Accounting for the resolved time, spectral cutoff, and fourfold
repetition. Constants use the same binary tape budget as 7.1. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarFinalParam
open PaddedPhysical (countPower smallPower repetitions)
variable {L c : ℕ} {a A : ℝ}
open PulseGrid (quality clockDepth clock_bounds)

theorem power_limit (L d : ℕ) : (L:ℝ)^d ≤ Real.exp (d*(L:ℝ)) := by sorry

theorem timing_budget (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    {s t : ℝ} (hs : |s-t| ≤ ((2:ℝ)^clockDepth a A L c)⁻¹) :
    |s/2-t/2| * (Real.exp ((4*(a+1))*L) * (L:ℝ)^(degree c)) ≤
      Real.exp (-(A+1)*L) := by sorry

theorem charge_segment (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    {m : ℕ} (hm : m ≤ L^c) :
    (m:ℝ)*(4*Real.exp (-(quality A a c+1)*L)) ≤ Real.exp (-A*L) := by sorry

theorem charge_all (hL : 240 ≤ L)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    ((4*repetitions L A a:ℕ):ℝ) * (2*Real.exp (-(A+1)*L)) ≤ Real.exp (-(A-1)*L) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Dense Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physically exposed row equals the stable sorter's bit order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorDual.Dense
open Model NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_sub nat_lt)
open OriginalAlphabet.GridPrinter (fadd)
open PulseRoutePlace (transport transport_ket)
variable {s d u e n : ℕ} {S E : ℕ → ℕ}

def move (s e d u i : ℕ) :=
  if i < d then s+e+i else
  if i < d+s then i-d else
  if i < d+s+u then e+i else
  if i < d+s+u+e then s+(i-(d+s+u)) else i

def order (h : d+s+u+e ≤ n) : Equiv.Perm (Fin n) := by
  let f : Fin n → Fin n := fun i => ⟨move s e d u i.val,by unfold move;split_ifs <;> omega⟩
  have hi : Function.Injective f := by
    intro i j h
    have he := congrArg Fin.val h
    change move s e d u i.val = move s e d u j.val at he
    apply Fin.ext
    unfold move at he
    split_ifs at he <;> omega
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

theorem order_val (h : d+s+u+e ≤ n) (i : Fin n) : (order h i).val = move s e d u i.val := by sorry

theorem order_clock (h : d+s+u+e ≤ n) (i : Fin s) :
    (order h ⟨d+i.val,by omega⟩).val = i.val := by sorry

theorem order_aux (h : d+s+u+e ≤ n) (i : Fin e) :
    (order h ⟨d+s+u+i.val,by omega⟩).val = s+i.val := by sorry

theorem order_count (h : d+s+u+e ≤ n) (i : Fin d) :
    (order h ⟨i.val,by omega⟩).val = s+e+i.val := by sorry

theorem order_word (h : d+s+u+e ≤ n) (i : Fin u) :
    (order h ⟨d+s+i.val,by omega⟩).val = s+e+d+i.val := by sorry

theorem order_tail (h : d+s+u+e ≤ n) (i : Fin n) (hi : d+s+u+e ≤ i.val) :
    order h i = i := by sorry

variable {D A : ℕ → ℕ}

theorem move_fast (hs : Fast S) (he : Fast E) (hd : Fast D) (hu : Fast A) :
    Fast (fun z : ℕ × ℕ => move (S z.1) (E z.1) (D z.1) (A z.1) z.2) := by sorry

theorem move_payload (h : d+u ≤ n)
    (hp : d+s+u+e ≤ s+(e+n)) (hw : d+(s+u+e) ≤ s+(e+n))
    (x : Bits s) (y : Bits e) (a : Bits d) (v : Bits u) :
    transport (order hp) (ReachPad hw (ket (join a (join (join x v) y)))) =
      ket (join x (join y (Select.padded h (join a v)))) := by sorry

end FourierSchur.ExteriorDual.Dense

end
end

-- Exterior Flow Transfer Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary-parameter machine prints the local clock copy
and its inverse for every pulse address. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

open EffectiveLibraryBinary (nat_sub nat_le)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallUniform (item uniform_sendBits)

def row (τ : ℕ) (j : Fin m) (i : Fin (τ+2)) : Fin (m*(τ+2)) :=
  finProdFinEquiv (j,i)

variable {T P N : ℕ → ℕ}

theorem fast_min {f h : ℕ → ℕ} (hf : Fast f) (hh : Fast h) :
    Fast (fun z => min (f z) (h z)) := by sorry

theorem print (j : ∀ z, Fin (N z)) (hj : Fast (fun z => (j z).val))
    (hn : Fast N) (ht : Fast T) (hp : Fast P) :
    Uniform parameters (fun z => N z*(T z+2)+(2*P z+4))
      (fun z => load (P z) (row (T z) (j z))) := by sorry

theorem unprint (j : ∀ z, Fin (N z)) (hj : Fast (fun z => (j z).val))
    (hn : Fast N) (ht : Fast T) (hp : Fast P) :
    Uniform parameters (fun z => N z*(T z+2)+(2*P z+4))
      (fun z => dagger (load (P z) (row (T z) (j z)))) := by sorry

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Select Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary-time printing of the physical wire injection. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.ExteriorDual.Select
open Model NandCompiler
open Control (place place_length)
open BinaryQFT (localLayout layout_active)
variable {s d a e n u : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_sub nat_lt)
variable {S D A E N U : ℕ → ℕ}

theorem addr_fast (hs : Fast S) (hd : Fast D) (ha : Fast A) (he : Fast E)
    (bankSide wordSide : Bool) :
    Fast (fun z : ℕ × ℕ => addr (S z.1) (D z.1) (A z.1) (E z.1) bankSide wordSide z.2) := by sorry

theorem route_print (hs : Fast S) (hd : Fast D) (ha : Fast A) (he : Fast E) (hn : Fast N)
    (bankSide wordSide : Bool) (hu : ∀ z, D z ≤ U z) (hv : ∀ z, U z-D z ≤ N z)
    {F : ∀ z, Circuit (S z+E z+U z)} (hF : Uniform parameters _ F) :
    Uniform parameters _ (fun z => route (S z) (D z) (A z) (E z) (N z)
      bankSide wordSide (hu z) (hv z) (F z)) := by sorry

end FourierSchur.ExteriorDual.Select

end
end

-- Exterior Flow Fire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Load the selected time address, run the local gates, and restore
that clock. The external tape is a genuine spectator of the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

open Control (pack flat nest place place_length pack_nest)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_run slot_ket)
variable {b n d : ℕ}

def rack (n : ℕ) (z : Bits d) : Space b →ₗᵢ[ℂ] Space (d+b+n) :=
  (Model.clean (d+b) n).comp (slot (turn (flat d b)) z)

theorem rack_ket (n : ℕ) (z : Bits d) (v : Bits b) :
    rack n z (ket v) = ket (join (join z v) (zeros n)) := by sorry

def wires (a d b n : ℕ) : Layout (a+d+b+n) (d+b+n) a :=
  turn (nest (flat (a+d+b) n) (nest (flat (a+d) b) (flat a d)))

def prepare (b n p : ℕ) (f : Fin (τ+2) → Fin a) :=
  place (flat (a+(2*p+4)+b) n)
    (place (flat (a+(2*p+4)) b) (load p f))

theorem wire_bits (x : Bits a) (u : Bits d) (v : Bits b) (n : ℕ) :
    pack (wires a d b n) x (join (join u v) (zeros n)) =
      join (join (join x u) v) (zeros n) := by sorry

theorem wire_slot (x : Bits a) (u : Bits d) (n : ℕ) (v : Space b) :
    slot (wires a d b n) x (rack n u v) = rack n (join x u) v := by sorry

theorem open_clock (hp : τ+1 ≤ p) (f : Fin (τ+2) → Fin a) (x : Bits a)
    (ht : clock τ t = t) (hx : x ∘ f = code (clockWord τ t)) (v : Space b) :
    Model.run (prepare b n p f) (rack n (join x (zeros (2*p+4))) v) =
      slot (wires a (2*p+4) b n) x (rack n (code (quant p (t/2))) v) := by sorry

def fire (b n p : ℕ) (f : Fin (τ+2) → Fin a) (U : Circuit (2*p+4+b+n)) :=
  prepare b n p f ++ place (wires a (2*p+4) b n) U ++ dagger (prepare b n p f)

theorem fired (hp : τ+1 ≤ p) (f : Fin (τ+2) → Fin a) (x : Bits a)
    (ht : clock τ t = t) (hx : x ∘ f = code (clockWord τ t)) (v w : Space b)
    (U : Circuit (2*p+4+b+n)) :
    ‖Model.run (fire b n p f U) (rack n (join x (zeros (2*p+4))) v) -
      rack n (join x (zeros (2*p+4))) w‖ =
    ‖Model.run U (rack n (code (quant p (t/2))) v) -
      rack n (code (quant p (t/2))) w‖ := by sorry

theorem fire_cost (f : Fin (τ+2) → Fin a) (U : Circuit (2*p+4+b+n)) :
    (fire b n p f U).length ≤ U.length + 2*(2*p+4) := by sorry

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Tensor-to-bit identification for the prepared pulse bank.
The same bit positions consumed by the clock loader occur in the tensor
product of physically prepared word states. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model GridTensorCore
open OriginalAlphabet.Hot (rows)
open NandCompiler (ket)
open BitCircuit (code)
open PulseCompact (clockWord)
open scoped Classical
variable {n τ : ℕ}

def tape (τ : ℕ) (s : Fin n → ℝ) : Bits (n*(τ+2)) :=
  (GridTensorCore.read (rows n (τ+2))).symm (fun i => code (clockWord τ (s i)))

theorem tape_read (τ : ℕ) (s : Fin n → ℝ) (j : Fin n) :
    tape τ s ∘ row τ j = code (clockWord τ (s j)) := by sorry

theorem tape_tensor (τ : ℕ) (s : Fin n → ℝ) :
    state (rows n (τ+2)) (fun i => ket (code (clockWord τ (s i)))) = ket (tape τ s) := by sorry

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Widen Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A wider exchange primitive can be called from a shorter clock.
The low-order new bits stay zero, and sign bits are copied only to
the exposed high-order part. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Bits Circuit run)
open Model.Generation (Uniform)
open EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open ElementaryFixed (W)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate
  left_inj right_inj)
open SmallUniform (Transfers sendBits sendBits_run uniform_sendBits)
open EffectiveLibraryBinary (nat_sub)
open OriginalAlphabet.GridPrinter (fadd fmul)
open Timer (fast_min source source_spec)
open scoped Classical
variable {p q d m n : ℕ}

def count (p q : ℕ) := 2*q+3-(q-p)
def dst (p q : ℕ) (i : Fin (count p q+1)) : Fin (2*q+4) :=
  ⟨i.val + (q-p),by have := i.isLt; unfold count at this; omega⟩

theorem dst_injective (p q : ℕ) : Function.Injective (dst p q) := by sorry

def wiring (p q d m n : ℕ) : Transfers (count p q) (2*p+4+d+m+(2*q+4+n)) where
  src i := left _ _ (left _ _ (left _ d (source (2*p+2) i.val)))
  dst i := right _ _ (left _ n (dst p q i))
  apart _ _ := separate _ _ _ _
  distinct := (right_inj _ _).comp ((left_inj _ _).comp (dst_injective p q))

def load (p q d m n : ℕ) := sendBits (wiring p q d m n)

theorem slice (w : W p) (j : Fin (2*q+4)) :
    code (CTwoPackFixed.promote q w) j =
      if j.val < q-p then false else code w (source (2*p+2) (j.val-(q-p))) := by sorry

theorem load_run (w : W p) (u : Bits d) (v : Bits m) (q n : ℕ) :
    Model.run (load p q d m n) (ket (join (join (join (code w) u) v) (zeros (2*q+4+n)))) =
      ket (join (join (join (code w) u) v)
        (join (code (CTwoPackFixed.promote q w)) (zeros n))) := by sorry

variable {P Q D M N : ℕ → ℕ}

theorem print_load (hp : Fast P) (hq : Fast Q) (hd : Fast D) (hm : Fast M) (hn : Fast N) :
    Uniform parameters (fun z => 2*P z+4+D z+M z+(2*Q z+4+N z))
      (fun z => load (P z) (Q z) (D z) (M z) (N z)) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Main Swap Raw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The slot key stores N−1 with N=L². Recover L by a binary square
root to invoke the same precision-indexed swap circuit at L³. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SmallUniform (npow)
open OriginalAlphabet

def rawKey (L u j B : ℕ) :=
  Nat.pair (OriginalAlphabet.GridPrinter.Request.key (0,0,u,B,L^2-1)) j

abbrev Raw := ℕ × ℕ × ℕ × ℕ

def parse (q : ℕ) : Raw :=
  let i := GridPrinter.Request.parse q.unpair.1
  (Nat.sqrt (GridPrinter.Request.precision i), i.2.2.1, q.unpair.2, i.2.2.2.1)

theorem parse_key {L u j B : ℕ} (hL : 1 ≤ L) :
    parse (rawKey L u j B) = (L,u,j,B) := by sorry

theorem parse_fast : Fast parse := by sorry

theorem key_fast {α : Type} [Data α] {l u j b : α → ℕ}
    (hl : Fast l) (hu : Fast u) (hj : Fast j) (hb : Fast b) :
    Fast (fun x => rawKey (l x) (u x) (j x) (b x)) := by sorry

def send (b : Raw → ℕ) (q : ℕ) := cubeKey (parse q).1 (b (parse q))

theorem send_key (b : Raw → ℕ) {L u j B : ℕ} (hL : 1 ≤ L) :
    send b (rawKey L u j B) = Nat.pair (b (L,u,j,B)) (L^3) := by sorry

theorem send_uniform {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
    {b : Raw → ℕ} (hb : Fast b) (hw : Fast w) (hf : Generation.Uniform parameters w D) :
    Fast (fun q => w (send b q)) ∧
    Generation.Uniform parameters (fun q => w (send b q)) (fun q => D (send b q)) ∧
    Generation.Uniform parameters (fun q => w (send b q))
      (fun q => dagger (D (send b q))) := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Flow Fire Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary machine replaces the active addresses by a contiguous
offset. The loader and inverse use identical row addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open PulseCompact (clock clockWord)
open ElementaryFixed (quant)
open BitCircuit (code)
open NandCompiler (join ket zeros left right join_left join_right bits_ext separate right_inj)
open SmallUniform (Transfers sendBits sendBits_run transferPrefix_length)
open scoped Classical
variable {a p τ q m : ℕ} {t : ℝ}

open Control (flat nest place)
open GridFlagAux (turn)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (uniform_flat)
open TMAdjoint (uniform_append uniform_dagger)
variable {b n d : ℕ}

theorem addresses (i : Fin (d+b+n)) :
    a+i.val = (wires a d b n (.inl i)).val := by sorry

variable {T P N B F : ℕ → ℕ}
theorem fire_print (j : ∀ z, Fin (N z)) (hj : Fast (fun z => (j z).val))
    (hn : Fast N) (ht : Fast T) (hp : Fast P) (hb : Fast B) (hf : Fast F)
    {U : ∀ z, Circuit (2*P z+4+B z+F z)} (hu : Uniform parameters _ U) :
    Uniform parameters _ (fun z => fire (B z) (F z) (P z) (row (T z) (j z)) (U z)) := by sorry

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Loader
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prepare all signed times once, use the domain of the loaded bank for
each pulse and reset the bank after the last pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model Model.Generation Control EffectiveLibraryBits
open NandCompiler (join ket zeros)
open ShuffleLift (slot slot_run slot_ket)
open SmallEraseTM (parameters uniform_flat)
open OriginalAlphabet.GridPrinter (fadd)
variable {e d b m h : ℕ}

def loadAt (d b m h : ℕ) (Q : Circuit e) :=
  place (flat (e+d+b+m) h) (place (flat (e+d+b) m)
    (place (flat (e+d) b) (place (flat e d) Q)))

theorem loadAt_run (Q : Circuit e) (z : Bits h) (v : Space b) (y : Bits d) (t s : Bits e)
    (ht : Model.run Q (ket t) = ket s) :
    Model.run (loadAt d b m h Q) (slot (flat (e+d+b+m) h) z (rack m (join t y) v)) =
      slot (flat (e+d+b+m) h) z (rack m (join s y) v) := by sorry

def withBank (Q : Circuit e) (d b m h : ℕ) (S : Circuit (e+d+b+m+h)) :=
  loadAt d b m h Q ++ S ++ dagger (loadAt d b m h Q)

theorem withBank_cost (Q : Circuit e) (d b m h : ℕ) (S : Circuit (e+d+b+m+h)) :
    (withBank Q d b m h S).length = S.length + (Q.length+(dagger Q).length) := by sorry

theorem withBank_error (Q : Circuit e) (d b m h : ℕ) (S : Circuit (e+d+b+m+h))
    {v v' w w' : Space (e+d+b+m+h)}
    (hv : Model.run (loadAt d b m h Q) v = v') (hw : Model.run (loadAt d b m h Q) w = w') :
    ‖Model.run (withBank Q d b m h S) v-w‖ = ‖Model.run S v'-w'‖ ∧
    ‖Model.run (dagger (withBank Q d b m h S)) w-v‖ = ‖Model.run S v'-w'‖ := by sorry

variable {E D B M H : ℕ → ℕ}

theorem withBank_print (he : Fast E) (hd : Fast D) (hb : Fast B) (hm : Fast M) (hh : Fast H)
    {Q : ∀ z, Circuit (E z)} (hq : Uniform parameters _ Q)
    {S : ∀ z, Circuit (E z + D z + B z + M z + H z)} (hs : Uniform parameters _ S) :
    let V := fun z => withBank (Q z) (D z) (B z) (M z) (H z) (S z)
    Uniform parameters _ V ∧ Uniform parameters _ (fun z => dagger (V z)) := by sorry

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Sequence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The address sequence used by the evolution and both its resource and error proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Model Control
open PaddedPhysical (repetitions)
open Timer (fire)
variable {b m e h M τ p : ℕ}

theorem Timer.fire_positive (f : Fin (τ+2) → Fin e) (U : Circuit (2*p+4+b+m)) :
    0 < (fire b m p f U).length := by sorry

namespace Program

def instanceList (layout : Layout M (e+(2*p+4)+b+m) h)
    (address : ℕ → Fin (τ+2) → Fin e) (U : ℕ → Circuit (2*p+4+b+m)) (i : ℕ) :=
  place layout (fire b m p (address i) (U i))

def period (A a : ℝ) (L : ℕ) :=
  4*repetitions L (A+1) a

def segment (A a : ℝ) (L : ℕ)
    (layout : Layout M (e+(2*p+4)+b+m) h)
    (address : ℕ → Fin (τ+2) → Fin e) (U : ℕ → Circuit (2*p+4+b+m)) :=
  batch (instanceList layout address U) (OriginalAlphabet.PulseAddress.total L) (period A a L)

end Program
end FourierSchur.ExteriorFlow

end
end
