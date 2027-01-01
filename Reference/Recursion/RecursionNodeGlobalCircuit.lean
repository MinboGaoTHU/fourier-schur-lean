import Reference.AlphabetCircuits.Generators
import Reference.CircuitPrimitives.SmallUniformBoost
import Reference.PulseGeneration.Flag
import Reference.Hecke.InitialState
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Recursion.RecursionNodeTreeCost

-- Recursion Node Global Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The constants in the physical circuit estimate can be selected once
for the whole recursion. The schedules and their accuracy are then
determined by the parameters at the current node. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder)
open RowRecursionPrice (Supply tolerance boundary rows width Input)
open RecursionNodeRows (localCost)
open GateBounds (narrow)

theorem realize_uniform : ∃ k : Prices, ∀ A : ℝ, 1 ≤ A →
    ∀ {L m W : ℕ}, 100 ≤ L → 855+(A+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ q ∈ program L m W, ∀ g, physical L m W A k q g →
      action L m W (Real.exp (-A*L)) q g := by sorry

end FourierSchur.RecursionNode

namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder)
open GateBounds (narrow)

theorem compile_program_uniform : ∃ k : Prices, ∀ A : ℝ, 0 < A →
    ∀ {L m W : ℕ}, 100 ≤ L → 855+(A+4+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ g : Site → ℝ, (∀ q ∈ program L m W, physical L m W (A+4) k q (g q)) →
      (narrow Main.data m W).both ((program L m W).map g).sum (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode

namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance calls base rect Valid scale)
open RowRecursionPrice (changes deformation boundary)
open GateBounds (narrow)
open RowRecursionChild (cap)
open InitSchedule (size fits precision)

theorem instantiate_uniform (p : Prices) :
    ∃ k : Rates, k.node = p ∧ ∀ A : ℝ, 0 ≤ A →
    ∀ {L m W : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) → 855+(A+1) ≤ (L:ℝ) →
    ∀ q ∈ program L m W, ∃ J b : ℕ, timed L m A J b q ∧
    ∀ (G : Call → ℝ) (F : ℕ → ℕ → ℝ),
    feed L m J q G (tolerance A L) →
    (∀ i ∈ fourierChildren L m W,
      (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance A L / 80)) →
    physical L m W A k.node q (bill L m W A k J b G F q) := by sorry

end FourierSchur.RecursionNode

namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
open GateBounds (narrow)

theorem recursive_circuit_uniform :
    ∃ k : Rates, ∀ A : ℝ, 0 < A → ∀ {L m W : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor (A+4) 2 + 1) ≤ (L:ℝ) →
    855+(A+4+1) ≤ (L:ℝ) →
    ∃ J b : Site → ℕ,
    (∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q) ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧
      1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ),
      (∀ q ∈ program L m W, feed L m (J q) q (G q) (tolerance (A+4) L)) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance (A+4) L / 80)) →
      (narrow Main.data m W).both
        ((program L m W).map (fun q => bill L m W (A+4) k (J q) (b q) (G q) F q)).sum
        (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode

/-! Explicit uniform bounds for the per-site overhead. Every coefficient
is independent of the precision exponent A.  The range 0 ≤ A ≤ L
covers every level of the physical recursion. -/
namespace FourierSchur.RecursionNode

def PowerBound (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ c : ℕ, ∀ {L : ℕ} {A : ℝ}, 2 ≤ L → 0 ≤ A → A ≤ (L:ℝ) → |f L A| ≤ (L:ℝ)^c

namespace PowerBound
variable {f g : ℕ → ℝ → ℝ}

theorem fixed (x : ℝ) : PowerBound (fun _ _ => x) := by sorry

theorem size : PowerBound (fun L _ => (L:ℝ)) := by sorry

theorem precision : PowerBound (fun _ A => A) := by sorry

theorem add (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun L A => f L A + g L A) := by sorry

theorem mul (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun L A => f L A * g L A) := by sorry

theorem pow (hf : PowerBound f) (k : ℕ) : PowerBound (fun L A => f L A ^ k) := by sorry

end PowerBound

open PowerBound (fixed size)

theorem raw_power (k : Rates) : PowerBound (fun L A => rawPrice L A k) := by sorry

theorem rawPrice_le (k : Rates) :
    ∃ c : ℕ, ∀ {L : ℕ} {A : ℝ}, 2 ≤ L → 0 ≤ A → A ≤ (L:ℝ) → rawPrice L A k ≤ (L:ℝ)^c := by sorry

end FourierSchur.RecursionNode
/-! Sum the ordinary-site upper bounds over the actual lists.
No multiplicity assumptions are needed about coincident requests. -/
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call)
variable {L m W : ℕ} {A : ℝ}

def basisInvoice (L m : ℕ) (J : Site → ℕ) (G : Site → Call → ℝ) (xs : List Site) :=
  (xs.map (fun q => ((batch L m (J q) q).map (fun a => |G q a|)).sum)).sum

theorem ordinary_sum (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : W ≤ m) (k : Rates) (J b : Site → ℕ) (G : Site → Call → ℝ)
    (xs : List Site) (hv : ∀ q ∈ xs, q.Valid L m W)
    (ht : ∀ q ∈ xs, timed L m A (J q) (b q) q) :
    (xs.map (fun q => bill L m W A k (J q) (b q) (G q) 0 q)).sum ≤
      load m xs * rawPrice L A k + 22 * basisInvoice L m J G xs := by sorry

theorem global_sum (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (k : Rates) (J b : Site → ℕ)
    (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ)
    (ht : ∀ q ∈ program L m W, timed L m A (J q) (b q) q)
    (hf : ∀ i ∈ fourierChildren L m W, 0 ≤ F i.1 i.2) :
    ((program L m W).map (fun q => bill L m W A k (J q) (b q) (G q) F q)).sum ≤
      m * ((factor L:ℝ)*rawPrice L A k) +
        22 * basisInvoice L m J G (program L m W) +
        22 * ((fourierChildren L m W).map (fun i => F i.1 i.2)).sum := by sorry

end FourierSchur.RecursionNode
/-! All ordinary gates are bounded independently of the basis-change
prices. For a fully expanded tree the remaining rate is computed from
the actual list of requested basis changes. -/
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
variable {L m W c : ℕ} {A P : ℝ}

def peakRate (G : Request → ℝ) : List Request → ℝ
  | [] => 0
  | r :: rs => max (|G r| / (r.1.change.cap:ℝ)) (peakRate G rs)

theorem peakRate_nonneg (G : Request → ℝ) (rs : List Request) : 0 ≤ peakRate G rs := by sorry

theorem peakRate_le (G : Request → ℝ) {rs : List Request} {r : Request} (hr : r ∈ rs) :
    |G r| / (r.1.change.cap:ℝ) ≤ peakRate G rs := by sorry

def treeRate (L c : ℕ) (P : ℝ) := (factor L:ℝ) * ((L:ℝ)^c + 22*((L:ℝ)^2*P))

theorem treeRate_nonneg (L c : ℕ) (hp : 0 ≤ P) : 0 ≤ treeRate L c P := by sorry

theorem sum_batch_le {xs : List Call} (g : Call → ℝ) (H : ℝ) (hg : ∀ a ∈ xs, |g a| ≤ H) :
    (xs.map (fun a => |g a|)).sum ≤ (xs.length:ℝ)*H := by sorry

theorem sum_basis_le (J : Site → ℕ) (G : Site → Call → ℝ)
    (xs : List Site)
    (hh : ∀ q ∈ xs, ((batch L m (J q) q).map fun a => |G q a|).sum ≤
      (q.cap m:ℝ)*((L:ℝ)^2*P)) :
    basisInvoice L m J G xs ≤ (load m xs:ℝ) * ((L:ℝ)^2*P) := by sorry

theorem local_ledger (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hfactor : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (k : Rates) (hk : rawPrice L A k ≤ (L:ℝ)^c)
    (J b : Site → ℕ) (ht : ∀ q ∈ program L m W, timed L m A (J q) (b q) q)
    (G : Request → ℝ) (hp : 0 ≤ P)
    (hg : ∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q,
      |G (a,tolerance A L)| / (a.change.cap:ℝ) ≤ P) :
    ((program L m W).map (fun q => bill L m W A k (J q) (b q)
      (fun a => G (a,tolerance A L)) 0 q)).sum ≤ treeRate L c P * m := by sorry

end FourierSchur.RecursionNode

end
end

-- Small Uniform Exchange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A binary wire relabeling exchanging two leading registers and fixing the scratch bank -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open Control (pack)
open NandCompiler (clean_ket)

def shuffleIndex (p : ℕ × ℕ) (j : ℕ) :=
  if j < p.2 then p.1 + j else if j < p.2+p.1 then j-p.2 else j

theorem shuffle_fast : Fast (fun z : (ℕ × ℕ) × ℕ => shuffleIndex z.1 z.2) := by sorry

theorem exchange_exists (h : n+m ≤ N) :
    ∃ L : Layout N N 0, ∀ j, (L (.inl j)).val = shuffleIndex (n,m) j.val := by sorry

def exchange (h : n+m ≤ N) := (exchange_exists h).choose

theorem exchange_val (h : n+m ≤ N) (j : Fin N) :
    (exchange h (.inl j)).val = shuffleIndex (n,m) j.val := by sorry

theorem exchange_word (h : n+m ≤ N) (x : Bits n) (y : Bits m) :
    slot (exchange h) (zeros 0)
      (ReachPad (show m+n ≤ N by omega) (ket (join y x))) =
      ReachPad h (ket (join x y)) := by sorry

theorem uniform_exchange {w u v : ℕ → ℕ} {C : ∀ q, Circuit (w q)}
    (hw : Fast w) (hu : Fast u) (hv : Fast v) (h : ∀ q, u q+v q ≤ w q)
    (hc : Uniform parameters w C) :
    Uniform parameters w (fun q => place (exchange (h q)) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual subword on the physical data, control and flag wires -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl ShearGatesWords TensorCall
open scoped Classical Matrix
variable {K n m N b d u : ℕ}

abbrev wires (K b d : ℕ) :=
  registers (K+b^2) + (width (Block b (d+3)) + InputWidth (b^2) b)

def port (K : ℕ) (e : Fin u ↪ Fin b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (H : Block b (d+3)) : V n u →ₗ[ℂ] Space (wires K b d) where
  toFun v := tagged (off (k:=K+b^2) ⟨n,by omega⟩)
    (packet hb (l:=b^2) ⟨n,by omega⟩ H (wordInclusion n e *ᵥ v.ofLp))
  map_add' v w := by
    simp only [tagged,packet,fixedSrc,WithLp.ofLp_add,Matrix.mulVec_add,
      Pi.add_apply,add_smul,Finset.sum_add_distrib,map_add]
  map_smul' z v := by
    simp only [tagged,packet,WithLp.ofLp_smul,Matrix.mulVec_smul,
      RingHom.id_apply]
    rw [← map_smul,← map_smul,← fixed_src_smul]

theorem port_norm [NeZero u] (K : ℕ) (e : Fin u ↪ Fin b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (H : Block b (d+3)) (v : V n u) : ‖port K e hb h H v‖ = ‖v‖ := by sorry

theorem extend_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P Q : E →ₗ[ℂ] Space n) (h : n ≤ N) (c : Circuit N) (δ : ℝ)
    (he : ∀ x, ‖x‖ = 1 → ‖run c (ReachPad h (P x)) - ReachPad h (Q x)‖ ≤ δ)
    (v : E) : ‖run c (ReachPad h (P v)) - ReachPad h (Q v)‖ ≤ ‖v‖ * δ := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Route Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Clean reversible all-group routing for Algorithm 7.2

The input stores the actual word. For a dense bank the address vector
is synthesized as a constant and erased on return. The sparse interface
also allows the address list in coherent superposition.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseSparse (Requests codeQ constant)
namespace FourierSchur.PulseRoute

abbrev Packet (p w k m : ℕ) := (Fin m → Word (p+1)) × Source p w k

def inputWidth (p w k m : ℕ) := m*(p+1)+k*(p+w+1)

def outputWidth (p w k m B : ℕ) := (m*(p+1)+k*(p+(widthN (k+m)+(w+1))))+
  m*(widthN (k+m)+B*(w+1))

def price (p w k m B : ℕ) := 192*(2+forwardCost p w k m B+reverseCost p w k m B) +
  3*(inputWidth p w k m+outputWidth p w k m B)

theorem source_width (p w k : ℕ) : width (Source p w k) = k*(p+w+1) := by sorry

theorem packet_width (p w k m : ℕ) : width (Packet p w k m) = inputWidth p w k m := by sorry

theorem output_width (p w k m B : ℕ) : width (Layout p w k m B) = outputWidth p w k m B := by sorry

theorem dense_forward (p w k B : ℕ) :
    From (fun x : Source p w k => x) (dense B) (2+forwardCost p w k (2^p) B) := by sorry

theorem dense_backward (p w k B : ℕ) :
    From (dense (p:=p) (w:=w) (k:=k) B) (fun x => x) (reverseCost p w k (2^p) B) := by sorry

theorem circuit (p w k m B : ℕ) :
    Reach (fun z : Case p w k m => NandCompiler.ket (code (raw z)))
      (fun z => NandCompiler.ket (code (routed B z))) (price p w k m B) := by sorry

theorem dense_circuit (p w k B : ℕ) :
    Reach (fun x : Source p w k => NandCompiler.ket (code x))
      (fun x => NandCompiler.ket (code (dense B x))) (price p w k (2^p) B) := by sorry

theorem physical (p w k m B : ℕ) :
    PhysicalRouting.Reversible (raw (p:=p) (w:=w) (k:=k) (m:=m)) (routed B)
      (price p w k m B) := by sorry

theorem dense_physical (p w k B : ℕ) :
    PhysicalRouting.Reversible (fun x : Source p w k => x) (dense B) (price p w k (2^p) B) := by sorry

end FourierSchur.PulseRoute

end
end

-- Original Alphabet Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual padded-loop calls and their concatenation

All errors are compared in the joint data, seed and oscillator norm.
No moment or support assumption is made on the propagated error vector.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarDynamics HaarFinalParam FockUnitary PaddedPhysical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {g r n k l j L K d : ℕ} {C A a : ℝ}

section Linear
variable {E W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem isometry_of_unit (T : E →ₗ[ℂ] W) (hT : ∀ x, ‖x‖ = 1 → ‖T x‖ = 1) (x : E) :
    ‖T x‖ = ‖x‖ := by sorry

def execute (R : Fin 2 → ℝ → Module.End ℂ W) : Pulse.Word (Fin 2) → Module.End ℂ W
  | [] => 1
  | (i,t) :: p => execute R p * R i t

theorem execute_norm (R : Fin 2 → ℝ → Module.End ℂ W)
    (hR : ∀ i t x, ‖R i t x‖ = ‖x‖) (p : Pulse.Word (Fin 2)) (x : W) :
    ‖execute R p x‖ = ‖x‖ := by sorry

theorem compare_calls {X : Fin 2 → Module.End ℂ E} (F : Duhamel.Flow X)
    (R : Fin 2 → ℝ → Module.End ℂ W) (e : E →ₗ[ℂ] W) (P : E → Prop) (ε : ℝ)
    (hR : ∀ i t x, ‖R i t x‖ = ‖x‖) (hP : ∀ i t x, P x → P (F.P i t x))
    (hε : ∀ i t, |t| ≤ 1 → ∀ x, P x → ‖R i t (e x) - e (F.P i t x)‖ ≤ ε)
    (p : Pulse.Word (Fin 2)) (ht : ∀ b ∈ p, |b.2| ≤ 1) (x : E) (hx : P x) :
    ‖execute R p (e x) - e (Duhamel.evolve F p 1 x)‖ ≤ p.length * ε := by sorry

end Linear

def blockRun (k l g r n L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (y : ℝ) : Module.End ℂ (Space k l g r n) :=
  let N := repetitions L A a
  (Duhamel.evolve (E:=Space k l g r n) (flow k l n (chosen r hg dual))
    (schedule L dual y) (PaddedTime.scale y N)) ^ N

theorem pow_norm {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (F : Module.End ℂ W) (hF : ∀ x, ‖F x‖ = ‖x‖) (n : ℕ) (x : W) :
    ‖(F^n) x‖ = ‖x‖ := by sorry

theorem blockRun_norm (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (v : Space k l g r n) : ‖blockRun k l g r n L A a hg dual y v‖ = ‖v‖ := by sorry

theorem preparation_apply (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) :
    preparation k l g r dual D v = prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D v := by sorry

theorem preparation_unit (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) (hv : ‖v‖ = 1) :
    ‖preparation k l g r dual D v‖ = 1 := by sorry

theorem preparation_isometry (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) :
    ‖preparation k l g r dual D v‖ = ‖v‖ := by sorry

def call (k l L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b) (h : j ≤ g*r)
    (D : Haar.Design (g*r)) (i : Fin 2) (t : ℝ) : Module.End ℂ (Space k l g r D.n) :=
  let R := blockRun k l g r D.n L A a hg true t
  let U := seedParity (g:=g) (r:=r) k l h D
  if i = 0 then R else U * R * U

theorem call_norm (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b) (h : j ≤ g*r)
    (D : Haar.Design (g*r)) (i : Fin 2) (t : ℝ) (v : Space k l g r D.n) :
    ‖call k l L A a hg h D i t v‖ = ‖v‖ := by sorry

theorem call_error [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (h : j ≤ g*r) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L)
    (i : Fin 2) (t : ℝ) (ht : |t| ≤ 1) (v : States k l g r) (hv : SetZero v ∧ ‖v‖ = 1) :
    let e := preparation k l g r true D
    ‖call k l L A a (chosen_count hg) h D i t (e v) -
      e ((pulseFlow k l h).P i t v)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Readout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Applying and reversing the actual controlled basis change

The common work state is the coherent design register tensored with the
oscillator vacuum. It is independent of both words and of the input time.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarPulse FockUnitary HaarDynamics HaarTail
open scoped TensorProduct
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r k l : ℕ}

def writeBasis (k l g r : ℕ) (dual : Bool) (D : Haar.Design (g*r)) :
    Module.End ℂ (PaddedPhysical.Space k l g r D.n) :=
  seedData g r (fun z => HaarPair.basisChange k l dual (D.U z))

def readBasis (k l g r : ℕ) (dual : Bool) (D : Haar.Design (g*r)) :
    Module.End ℂ (PaddedPhysical.Space k l g r D.n) :=
  seedData g r (fun z => star (HaarPair.basisChange k l dual (D.U z)))

theorem change_unitary (k l g r : ℕ) (dual : Bool) (D : Haar.Design (g*r)) (z : Fin D.n) :
    HaarPair.basisChange k l dual (D.U z) ∈ unitary (HaarTrace.Op (States k l g r)) := by sorry

theorem read_norm (dual : Bool) (D : Haar.Design (g*r)) (v : PaddedPhysical.Space k l g r D.n) :
    ‖readBasis k l g r dual D v‖ = ‖v‖ := by sorry

theorem seed_undo {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n : ℕ} (g r : ℕ)
    (U : Fin n → HaarTrace.Op E) (hU : ∀ z, U z ∈ unitary (HaarTrace.Op E))
    (v : Multi (Fin n) (filtration E g r).V) :
    seedData g r (fun z => star (U z)) (seedData g r U v) = v := by sorry

theorem read_write (dual : Bool) (D : Haar.Design (g*r)) (v : PaddedPhysical.Space k l g r D.n) :
    readBasis k l g r dual D (writeBasis k l g r dual D v) = v := by sorry

def ready (k l g r : ℕ) (D : Haar.Design (g*r)) :
    States k l g r →ₗ[ℂ] PaddedPhysical.Space k l g r D.n where
  toFun v := WithLp.toLp 2 fun z => (Pulse.family k l g r).incl (initial g r (retained D v z))
  map_add' v w := by
    apply PiLp.ext
    intro z
    simp only [PiLp.add_apply,initial,retained,smul_add,
      TensorProduct.add_tmul,map_add]
  map_smul' c v := by
    apply PiLp.ext
    intro z
    have he : retained D (c • v) z = c • retained D v z := smul_comm _ _ _
    simp only [PiLp.smul_apply,initial,he,RingHom.id_apply,
      ← TensorProduct.smul_tmul',map_smul]

theorem write_ready (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) :
    writeBasis k l g r dual D (ready k l g r D v) = PaddedPhysical.preparation k l g r dual D v := by sorry

theorem read_preparation (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) :
    readBasis k l g r dual D (PaddedPhysical.preparation k l g r dual D v) = ready k l g r D v := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Recursion Node Batch Deploy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finite device banks for the physical slot interface of Section 7.
The uniform square-price witness exists for every finite alphabet range.
It is never used in place of the actual recursive invoice. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode
open QueryPhysical (Library Priced Proposition71)
open QuerySegmentsBank (Bank)
variable {s k M r D G : ℕ} {B p δ bits ε : ℝ} {g : ℕ → ℕ → ℝ}

def capped (N : ℕ) (lib : Library) : Library :=
  fun n a c => a ≤ N ∧ lib n a c

theorem Weighted.cap {lib : Library} {w : ℕ → ℝ} (h : Weighted lib w) (N : ℕ) :
    Weighted (capped N lib) w := by sorry

theorem devices_priced (N s : ℕ) (B p δ bits : ℝ) (g : ℕ → ℕ → ℝ) :
    ∃ R : ℕ, Priced (capped N (DevicesAt s B p δ bits g)) R := by sorry

theorem devices_bank (N s : ℕ) (B p δ bits : ℝ) (g : ℕ → ℕ → ℝ) :
    ∃ R : ℕ, ∀ {k M r D G : ℕ} {ε : ℝ}, 0 ≤ ε → 0 < M → 0 < r → r ≤ D →
      Proposition71 (capped N (DevicesAt s B p δ bits g)) k M r D G ε →
      Bank (capped N (DevicesAt s B p δ bits g)) k M r D G R ε := by sorry

end FourierSchur.RecursionNode
end

/-! Close the controlled basis changes and direct requests against a single
node. Only the admissible local changes are needed, at their true scale D.
The node may record the transcript chosen by the physical implementation.
This is sufficient for the weight induction as its bounds are uniform. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
open GateBounds (narrow)
open RowHalvingScale (Call tolerance)
open InteractionLayerLedger (Guard)
variable {L m W P : ℕ} {A B p X : ℝ}

def gateTarget (p B X : ℝ) (m W : ℕ) := weight p m W * (4 * overhead p B X)

theorem weighted_implementation {δ : ℝ} (D : Node m W B) (hp : 0 < p)
    (hx : 1 < X) (hb : 1 ≤ B) (hm : 2 ≤ m) (hw : 1 ≤ W)
    (hd : 16 * B ≤ X ^ (p/2))
    (h : (narrow Main.data m W).both
      (D.work p X + D.children X (gateTarget p B X)) δ) :
    (narrow Main.data m W).both (gateTarget p B X m W) δ := by sorry

theorem deploy :
    ∃ k : Rates, ∀ A : ℝ, 0 < A → ∀ {L m W : ℕ}, 1000 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor (A+4) 2 + 1) ≤ (L:ℝ) →
    855+(A+4+1) ≤ (L:ℝ) →
    ∃ J b : Site → ℕ,
    (∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q) ∧
    ∀ (P : ℕ) (X B p : ℝ) (g : ℕ → ℕ → ℝ) (lib : QueryPhysical.Library),
      Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
      (factor L:ℝ)*rawPrice L (A+4) k + controlledBudget L (L^2*P) ≤ B →
      (∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q,
        Devices (Guard lib)
          P (RowHalvingScale.tolerance (A+4) L) a) →
      (∀ i ∈ fourierChildren L m W, (narrow Main.data i.1 i.2).has
        (g i.1 i.2) (RowHalvingScale.tolerance (A+4) L / 80)) →
      ∃ D : Node m W B, List.ofFn D.d = copies 22 (capacities L m W) ∧
        (narrow Main.data m W).both (D.work p X + D.children X g) (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode
end

/-! Arbitrary coherent superpositions of product columns on the segment
registers. The input includes one copy of the Hamiltonian control and
the local length on each segment. The tail may contain extra spectators.
No promise of orthogonality or linear independence is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model Control
open GridFlagAux (turn)
open ShearGatesAccuracy (target)
open TensorCall (transform)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator
variable {X I : Type} {k n t l a b d : ℕ} {ha : 2 ≤ a} {ls : List ℕ}

def combine (e : Layout n k t) (v : X × Bits t → Space k) (i : X) : Space n :=
  (split e).symm (WithLp.toLp 2 (fun s => v (i,s)))

theorem combine_split (e : Layout n k t) (v : X × Bits t → Space k) (i : X) (s : Bits t) :
    split e (combine e v i) s = v (i,s) := by sorry

theorem Wiring.combine {x y : X × Bits t → Space k} (h : Wiring b d ha ls x y)
    (e : Layout n k t) :
    Wiring b d ha ls (RecursionNode.combine e x) (RecursionNode.combine e y) := by sorry

def together (x : Space n) (y : Space t) : Space (n+t) :=
  (split (flat n t)).symm (WithLp.toLp 2 (fun s => y s • x))

theorem split_together (x : Space n) (y : Space t) (s : Bits t) :
    split (flat n t) (together x y) s = y s • x := by sorry

theorem split_together_tail (x : Space n) (y : Space t) (s : Bits n) :
    split (turn (flat n t)) (together x y) s = x s • y := by sorry

inductive Columns (I : Type) (b d : ℕ) (ha : 2 ≤ a) :
    ∀ {n : ℕ}, List ℕ → (I → Space n) → (I → Space n) → Prop
  | done {n : ℕ} (x : I → Space n) : Columns I b d ha [] x x
  | idle {n : ℕ} {ls : List ℕ} {x y : I → Space n} (h : Columns I b d ha ls x y) :
      Columns I b d ha (0::ls) x y
  | next {n l : ℕ} {ls : List ℕ} {x y : I → Space n} (hl : 0 < l)
      (v : I → Entries l a b) (hv : ∀ i, Supports d (v i)) (h : Columns I b d ha ls x y) :
      Columns I b d ha (l::ls)
        (fun i => together (TensorCall.physical ha BitCircuit.code (v i)) (x i))
        (fun i => together (TensorCall.physical ha BitCircuit.code (transform (target d) (v i))) (y i))

variable [Fintype I]

theorem support_mixed (v : I → Entries l a b) (hv : ∀ i, Supports d (v i)) (r : I → ℂ) :
    Supports d (∑ i, r i • v i) := by sorry

theorem transform_mixed (d : ℕ) (v : I → Entries l a b) (r : I → ℂ) :
    transform (target d) (∑ i, r i • v i) = ∑ i, r i • transform (target d) (v i) := by sorry

theorem physical_mixed (ha : 2 ≤ a) (v : I → Entries l a b) (r : I → ℂ) :
    TensorCall.physical ha BitCircuit.code (∑ i, r i • v i) =
      ∑ i, r i • TensorCall.physical ha BitCircuit.code (v i) := by sorry

theorem split_mixed (u : I → Space n) (v : I → Space t) (r : I → ℂ) (s : Bits t) :
    split (flat n t) (∑ i, r i • together (u i) (v i)) s =
      ∑ i, (r i * v i s) • u i := by sorry

theorem split_mixed_tail (u : I → Space n) (v : I → Space t) (r : I → ℂ) (s : Bits n) :
    split (turn (flat n t)) (∑ i, r i • together (u i) (v i)) s =
      ∑ i, (r i * u i s) • v i := by sorry

theorem combine_mixed (u : I → Space n) (v : I → Space t) (r : X → I → ℂ) :
    combine (turn (flat n t)) (fun z : X × Bits n => ∑ i, (r z.1 i * u i z.2) • v i) =
      fun j => ∑ i, r j i • together (u i) (v i) := by sorry

theorem Columns.wiring {x y : I → Space n} (h : Columns I b d ha ls x y)
    (r : X → I → ℂ) :
    Wiring b d ha ls (fun j => ∑ i, r j i • x i) (fun j => ∑ i, r j i • y i) := by sorry

end FourierSchur.RecursionNode
end

/-! Shared circuits that already handle all length sectors can also be
passed through the guarded interface. This preserves the gate list and
the ordered device requests verbatim. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode
open QueryPhysical (Library Extended Billed)
open InteractionLayerLedger (Guard)
open Model (Circuit)
open RowHalvingScale (Call)
variable {lib : Library} {n k P : ℕ} {δ : ℝ} {c : Circuit n} {t : List ℕ} {a : Call}

theorem include_guard (h : Billed (Extended lib) c k t) :
    Billed (Extended (Guard lib)) c k t := by sorry

theorem Devices.guard (h : Devices lib P δ a) : Devices (Guard lib) P δ a := by sorry

end FourierSchur.RecursionNode
end

/-! Produce actual charged tensor calls from the same recursive Fourier
circuits. This instantiates the exact library used by the local pulse
interface and gives the dagger on the same auxiliary registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model GateBounds
open QueryPhysical (Billed Priced)
variable {p c : ℝ}

theorem columns_billed (hp : Rank.omega < 2+p) (hc : 0 < c) (X I : Type) [Fintype I] :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {a b d n s N : ℕ} {L B A : ℝ} {ha : 2 ≤ a} {x y : I → Space n},
      0 < s → F*L^E ≤ B → 1 ≤ L → 0 < A → A+10 ≤ L → (a:ℝ) ≤ Real.exp (c*L) →
      a ≤ N → 1 ≤ b → (b:ℝ) ≤ L^c → d ≤ b →
      Columns I b d ha (segmentList s (a^2)) x y → ∀ r : X → I → ℂ,
      (∀ j, ‖∑ i, r j i • x i‖ ≤ 1) →
      ∀ g : ℕ → ℕ → ℝ,
      (∀ l, 2 ≤ l → l ≤ s → (narrow Main.data l l).has (g l l) (Real.exp (-(A+12)*L))) →
      let δ := Real.exp (-A*L)
      let lib := capped N (DevicesAt s B p δ (L^c) g)
      (∃ R, Priced lib R) ∧ Weighted lib (devicePrice s B p g) ∧
      ∃ w, ∃ hn : n ≤ w, ∃ C : Circuit w, Billed lib C 0 [a] ∧
        (C.length:ℝ) ≤ devicePrice s B p g a ∧
        ∀ j, let u := ReachPad hn (∑ i, r j i • x i)
             let v := ReachPad hn (∑ i, r j i • y i)
             ‖run C u - v‖ ≤ (liveRows s [a]).length * δ ∧
             ‖run (dagger C) v - u‖ ≤ (liveRows s [a]).length * δ := by sorry

end FourierSchur.RecursionNode
end

/-! Polynomial control costs uniformly across the recursion.
For a physical per-call allowance at most L^r the same exponent works
for every A in the precision range. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion

theorem budget_power (k : Rates) (r : ℕ) :
    ∃ e : ℕ, r ≤ e ∧ ∀ {L P : ℕ} {A : ℝ}, 1000 ≤ L → P ≤ L^r → 0 ≤ A → A ≤ (L:ℝ) →
      2 ≤ (L:ℝ)^e ∧
      (factor L:ℝ)*rawPrice L A k + controlledBudget L (L^2*P) ≤ (L:ℝ)^e := by sorry

end FourierSchur.RecursionNode
end

/-! Simultaneous induction for direct and segmented Fourier children.
The supply at each node sees only smaller, full-width Fourier circuits
in addition to the fixed digital parameters. There is no prescribed
transcript. Every controlled request in it is billed after compilation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
open GateBounds (narrow)
open RowHalvingScale (Call)
open QueryPhysical (Library)
variable {L m W d l n : ℕ} {A B p X : ℝ}

theorem half_segment (hx : 2 ≤ X) (hl : 2 ≤ l) (hs : l ≤ segmentSize (radius m W) X) :
    2*l ≤ m := by sorry

def atNode (L m W : ℕ) (A p B X : ℝ) (P : ℕ) (J : Site → ℕ) : Prop :=
  let g := gateTarget p B X
  let s := segmentSize (radius m W) X
  ∃ lib : Library, Weighted lib (devicePrice s B p g) ∧
    ∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q,
      Devices lib P (RowHalvingScale.tolerance (A+4) L) a

theorem adaptive_tree (r : ℕ) :
    ∃ e : ℕ, r ≤ e ∧ ∀ {L n d P : ℕ} {p X A R : ℝ}, 0 < p → 2 ≤ X →
      16 * (L:ℝ)^e ≤ X^(p/2) → 0 < A → 12 ≤ R → P ≤ L^r →
      1000+64*(A+R*d) ≤ (L:ℝ) → n ≤ 4^L → (n:ℝ) ≤ Real.exp L →
      let B := (L:ℝ)^e
      let g := gateTarget p B X
      (∀ {m W : ℕ} {a : ℝ}, 2 ≤ m → m ≤ n → 1 ≤ W → W ≤ m →
        0 < a → 1000+64*(a+R) ≤ (L:ℝ) →
        ∀ J b : Site → ℕ, (∀ q ∈ program L m W, timed L m (a+4) (J q) (b q) q) →
        (∀ l, 2 ≤ l → l ≤ segmentSize (radius m W) X →
          (narrow Main.data l l).has (g l l) (Real.exp (-(a+R)*L))) →
        atNode L m W a p B X P J) →
      ∀ {m W : ℕ}, 2 ≤ m → m ≤ n → m < 2^d → 1 ≤ W → W ≤ m →
        (narrow Main.data m W).both (g m W) (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode
end

/-! Join the uniform-length digital compiler to the physical recursion.
The local interface receives a finite library of coherent segmented
products with the primitive price witness required by Proposition 7.1.
All Fourier circuits for that library are built in the induction below. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model Recursion
open QueryPhysical (Library Priced Billed)
open QueryPulseThreshold (threshold)
open RowHalvingPaid (Slots polynomial)
variable {p c : ℝ}

def Products (X I : Type) [Fintype I] (lib : Library)
    (s : ℕ) (cap bits δ : ℝ) : Prop :=
  ∀ {a b d n : ℕ} {ha : 2 ≤ a} {x y : I → Space n},
    (a:ℝ) ≤ cap → 1 ≤ b → (b:ℝ) ≤ bits → d ≤ b →
    Columns I b d ha (segmentList s (a^2)) x y → ∀ r : X → I → ℂ,
    (∀ j, ‖∑ i, r j i • x i‖ ≤ 1) →
    ∃ w, ∃ hn : n ≤ w, ∃ C : Circuit w, Billed lib C 0 [a] ∧
      ∀ j, let u := ReachPad hn (∑ i, r j i • x i)
           let v := ReachPad hn (∑ i, r j i • y i)
           ‖run C u - v‖ ≤ δ ∧ ‖run (dagger C) v - u‖ ≤ δ

theorem row_accuracy {s a : ℕ} {A L : ℝ} (ha : (a:ℝ) ≤ Real.exp (c*L)) :
    (liveRows s [a]).length * Real.exp (-((A+2*c)*L)) ≤ Real.exp (-(A*L)) := by sorry

theorem supply_products (hp : Rank.omega < 2+p) (hc : 0 < c)
    (X I : Type) [Fintype I] :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {L B A : ℝ} {s : ℕ}, 0 < s → F*L^E ≤ B → 1 ≤ L → 0 < A →
      A+2*c+10 ≤ L → ∀ g : ℕ → ℕ → ℝ,
      (∀ l, 2 ≤ l → l ≤ s → (GateBounds.narrow Main.data l l).has (g l l)
        (Real.exp (-(A+(2*c+12))*L))) →
      ∃ lib : Library, Weighted lib (devicePrice s B p g) ∧ (∃ R, Priced lib R) ∧
        Products X I lib s (Real.exp (c*L)) (L^c) (Real.exp (-A*L)) := by sorry

/-- The remaining pulse interface receives entangled tensor products
at the exact exponent paid for by the induction. The exponent of the
ordinary rate can be fixed before choosing the depth or precision. -/
theorem device_tree (hp : Rank.omega < 2+p) (hp' : 0 < p) (hc : 0 < c)
    (X I : Type) [Fintype I] (t : ℕ) (ht : 2 ≤ t) :
    ∃ F : ℝ, ∃ e : ℕ, 0 < F ∧
    ∀ {L n d m W : ℕ} {A Y : ℝ}, 1000 ≤ L → F ≤ (L:ℝ) →
      threshold (1+4+6) 1 10 ≤ L^2 →
      2 ≤ Y → 16 * (L:ℝ)^e ≤ Y^(p/2) → 0 < A →
      1000+64*(A+(2*c+12)*d) ≤ (L:ℝ) → n ≤ 4^L → (n:ℝ) ≤ Real.exp L →
      2 ≤ m → m ≤ n → m < 2^d → 1 ≤ W → W ≤ m →
      (∀ {u v : ℕ} {a : ℝ}, 2 ≤ u → u ≤ n → 1 ≤ v → v ≤ u →
        0 < a → 1000+64*(a+(2*c+12)) ≤ (L:ℝ) →
        ∀ J b : Site → ℕ, (∀ q ∈ program L u v, timed L u (a+4) (J q) (b q) q) →
        ∀ {lib : Library} {R : ℕ}, Priced lib R →
          Products X I lib (segmentSize (radius u v) Y) (Real.exp (c*L)) ((L:ℝ)^c)
            (Real.exp (-a*L)) →
          ∀ q ∈ program L u v, ∀ z ∈ batch L u (J q) q, Slots lib L t z) →
      (GateBounds.narrow Main.data m W).both (gateTarget p ((L:ℝ)^e) Y m W)
        (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode
end

end

-- Recursion Node Global Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform ordinary costs over the full recursively expanded Fourier
tree. The only prices left in the bound are read from the list of
change-of-basis requests, with no hypothesis on the local ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
open GateBounds (narrow)

/-- A single reduction with explicit prices and contracted Fourier mass.
The choice of exponent precedes all sizes and the target error. -/
theorem global_step :
    ∃ e : ℕ, ∀ A : ℝ, 0 < A → ∀ {L m W : ℕ}, 1000 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor (A+4) 2 + 1) ≤ (L:ℝ) →
    855+(A+4+1) ≤ (L:ℝ) →
    ∃ J b : Site → ℕ,
    (∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q) ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧
      1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    44 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ),
      (∀ q ∈ program L m W, feed L m (J q) q (G q) (tolerance (A+4) L)) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance (A+4) L / 80)) →
      (narrow Main.data m W).both
        (m * (L:ℝ)^e + 22 * basisInvoice L m J G (program L m W) +
          22 * ((fourierChildren L m W).map (fun i => F i.1 i.2)).sum)
        (Real.exp (-A*L)) := by sorry

def RateLimit (L c : ℕ) (p : Deck) : Prop :=
  ∀ (G : Request → ℝ) (P : ℝ), 0 ≤ P →
    (∀ r ∈ p.requests, |G r| / (r.1.change.cap:ℝ) ≤ P) →
    ∀ e ∈ p.ledger G, e.2 ≤ treeRate L c P * e.1

theorem expand_priced :
    ∃ c : ℕ, ∀ {L d m W : ℕ} {A : ℝ}, 0 < A → 1000 + 64*(A + 7*d) ≤ (L:ℝ) →
    1 ≤ W → W ≤ m → m < 2^d → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    ∃ p : Deck, Tree L d m W A p ∧ p.correct L m W A ∧ RateLimit L c p := by sorry

theorem treeRate_le {L : ℕ} (hL : 1000 ≤ L) (c : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    2*treeRate L c P ≤ (L:ℝ)^(c+6)*(1+P) := by sorry

theorem priced_at_precision :
    ∃ e : ℕ, ∀ {t n W : ℕ} {ε : ℝ}, 2 ≤ t → 1 ≤ W → W ≤ n →
    0 < ε → ε ≤ 1/10 → Real.log (2*n/ε) ≤ t →
    ∃ p : Deck, Tree (2000*t) (2*t+1) n W 1 p ∧
      ∀ G, p.supplied G →
        (narrow Main.data n W).both (p.fee G) ε ∧
        p.fee G ≤ (n:ℝ)*(2000*(t:ℝ))^e*(1+peakRate G p.requests) := by sorry

def scaleBits (n : ℕ) (ε : ℝ) := ⌈Real.log (2*n/ε)⌉₊ + 2

theorem scaleBits_bounds {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    2 ≤ scaleBits n ε ∧ Real.log (2*n/ε) ≤ scaleBits n ε ∧
    (scaleBits n ε:ℝ) ≤ 4 * Real.log (2*n/ε) := by sorry

/-- The recursive Fourier tree is fully expanded. Its gates outside
the basis-change library are quasilinear, and its complete price uses
the actual peak price per unit capacity of the requested library. -/
theorem global_fourier :
    ∃ e : ℕ, ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let t := scaleBits n ε
    ∃ p : Deck, Tree (2000*t) (2*t+1) n W 1 p ∧
      ∀ G, p.supplied G →
        (narrow Main.data n W).both (p.fee G) ε ∧
        p.fee G ≤ (n:ℝ)*(8000*Real.log (2*n/ε))^e*(1+peakRate G p.requests) := by sorry

open Recursion (radius weight radius_one radius_nonneg)

def volume (xs : List Request) := (xs.map (fun r => r.1.change.cap)).sum

theorem volume_append (xs ys : List Request) : volume (xs ++ ys) = volume xs + volume ys := by sorry

theorem volume_flat {α : Type} (xs : List α) (f : α → List Request) (C : ℕ)
    (T : α → ℕ) (h : ∀ i ∈ xs, volume (f i) ≤ C*T i) :
    volume (xs.flatMap f) ≤ C*(xs.map T).sum := by sorry

theorem basis_geometry {L d m W : ℕ} {A : ℝ} {p : Deck} (tree : Tree L d m W A p)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (ha : 0 < A) (hL : 1000 + 64*(A+7*d) ≤ (L:ℝ)) :
    volume p.requests ≤ 2*L^6*m ∧
    ∀ r ∈ p.requests, max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ radius m W := by sorry

def basisArithmetic (p : ℝ) (r : Request) :=
  (r.1.change.cap:ℝ) * max 1 ((r.1.change.cap:ℝ) / r.1.D) ^ p

theorem basis_arithmetic {m W : ℕ} {p : ℝ} (hp : 0 ≤ p) (xs : List Request)
    (hx : ∀ r ∈ xs, max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ radius m W) :
    (xs.map (basisArithmetic p)).sum ≤ volume xs * radius m W ^ p := by sorry

theorem weighted_requests {L d m W : ℕ} {A p : ℝ} {z : Deck} (tree : Tree L d m W A z)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (ha : 0 < A) (hL : 1000 + 64*(A+7*d) ≤ (L:ℝ)) (hp : 0 ≤ p) :
    (z.requests.map (basisArithmetic p)).sum ≤ 2*(L:ℝ)^6 * weight p m W := by sorry

end FourierSchur.RecursionNode

end
end

-- Small Uniform Front Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Erase the old register by the adjoint of recovery, then pull the new register to the front -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open GridFlagAux (pack_turn)
open NandCompiler (clean_ket)

def frontBridge (h : n+m ≤ N) (F G : Circuit N) :=
  F ++ dagger (place (exchange h) G) ++ widen h (shift n m)

theorem bridge_length (h : n+m ≤ N) (hn : 0 < n) (F G : Circuit N) :
    (frontBridge h F G).length = F.length + G.length + m := by sorry

theorem bridge_run (h : n+m ≤ N) (hn : 0 < n)
    {F G : Circuit N} {x : Bits n} {y : Bits m}
    (hf : run F (ReachPad (show n ≤ N by omega) (ket x)) = ReachPad h (ket (join x y)))
    (hg : run G (ReachPad (show m ≤ N by omega) (ket y)) =
      ReachPad (show m+n ≤ N by omega) (ket (join y x))) :
    run (frontBridge h F G) (ReachPad (show n ≤ N by omega) (ket x)) =
      ReachPad (show m ≤ N by omega) (ket y) := by sorry

theorem uniform_frontBridge {w u v : ℕ → ℕ} {F G : ∀ q, Circuit (w q)}
    (hw : Fast w) (hu : Fast u) (hv : Fast v) (h : ∀ q, u q+v q ≤ w q)
    (hn : ∀ q, 0 < u q) (hf : Uniform parameters w F) (hg : Uniform parameters w G) :
    Uniform parameters w (fun q => frontBridge (h q) (F q) (G q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A linear encoding of the compacted group with signed time and cell controls
Only the selected coordinate planes are copied. The matrix workspace
is absent at both ends of the controlled implementation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open TensorCall (InputWidth fixedSrc fixed_src_smul)
open HaarDynamics HaarPulse PulseCoordinate
open scoped Classical Matrix
variable {K n N b g r q κ τ : ℕ}

abbrev payloadWidth (r b κ τ : ℕ) := width (Input r κ τ) + InputWidth (b^2) b
abbrev totalWidth (K r b κ τ : ℕ) := registers (K+b^2) + payloadWidth r b κ τ

def inlet (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (R : Input r κ τ) : V n (2*r) →ₗ[ℂ] Space (totalWidth K r b κ τ) where
  toFun v := tagged (off (k:=K+b^2) ⟨n,by omega⟩) (tagged (code R)
    (fixedSrc hb (l:=b^2) ⟨n,by omega⟩ (wordInclusion n (Fin.castLEEmb hr) *ᵥ v.ofLp)))
  map_add' v w := by
    simp only [tagged,fixedSrc,WithLp.ofLp_add,Matrix.mulVec_add,Pi.add_apply,add_smul,
      Finset.sum_add_distrib,map_add]
  map_smul' z v := by
    simp only [tagged,WithLp.ofLp_smul,Matrix.mulVec_smul,RingHom.id_apply]
    rw [← map_smul,← map_smul,← fixed_src_smul]

theorem inlet_norm [NeZero r] (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (R : Input r κ τ) (v : V n (2*r)) : ‖inlet K hr hb h R v‖ = ‖v‖ := by sorry

def applyTensor (n : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) (u : Point g r) :
    V n (2*r) →ₗ[ℂ] V n (2*r) :=
  (tensor n p a t u).toEuclideanLin

def loaded (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (out : Bool)
    (x : FlagInput (Frame g r b q κ τ) K b (payloadWidth r b κ τ)) :=
  DigitalPulse.guarded K (fun D : Frame g r b q κ τ => D.k)
    (fun D => if out then D.dst hr hb else D.src hr hb) x

theorem before (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (D : Frame g r b q κ τ) :
    loaded K hr hb false (.inl D) =
      inlet K hr hb (Nat.le_of_lt_succ D.k.isLt) D.reg D.x := by sorry

theorem after_call (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (D : Frame g r b q κ τ) :
    loaded K hr hb true (.inl D) =
      inlet K hr hb (Nat.le_of_lt_succ D.k.isLt) D.reg
        (applyTensor D.k.val D.op D.a (time D.reg) D.u D.x) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Route Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Exact spectator invariance on a compacted fiber

Changes in one short subword affect only its own payload. The compressed
mask, all ordinal numbers, the overflow register, the lengths and every
other row are independent of that subword.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.SiteWidth
open FourierSchur.PulseCompact (letters OutsideOnly)
open FourierSchur.PulseSparse (Requests)
namespace FourierSchur.PulseRoute

variable {k m p w B : ℕ}

theorem routed_inj (p w k m B : ℕ) :
    Function.Injective (routed (p:=p) (w:=w) (k:=k) (m:=m) B) := by sorry

theorem bank_inj (B : ℕ) (q : Requests p m) :
    Function.Injective (bank (k:=k) (w:=w) B q) := by sorry

theorem dense_inj (p w k B : ℕ) :
    Function.Injective (dense (k:=k) (w:=w) (p:=p) B) := by sorry

theorem flag_iff (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin k) :
    (back B q x i).1 = true ↔ ∃ t, cells B q x t = index q x i := by sorry

theorem mask_congr (B : ℕ) (q : Requests p m) {x y : Source p w k} (h : mask x = mask y) :
    position q x = position q y ∧ length q x = length q y ∧
    index q x = index q y ∧ cells B q x = cells B q y := by sorry

theorem meta_congr (q : Requests p m) (hu : Unique q) (t : Fin m) (a : Word p)
    (ht : q t = some a) {x y : Source p w k} (hm : mask x = mask y)
    (hs : (packed a x).1.card ≤ B) (hx : ∀ i, mask x i ≠ a → x i = y i) :
    (bank B q x).1 = (bank B q y).1 := by sorry

theorem other_congr (B : ℕ) (q : Requests p m) (hu : Unique q) (t : Fin m)
    (a : Word p) (ht : q t = some a) {x y : Source p w k} (hm : mask x = mask y)
    (hx : ∀ i, mask x i ≠ a → x i = y i) (s : Fin m) (hne : s ≠ t) :
    (bank B q x).2 s = (bank B q y).2 s := by sorry

section Fiber

variable (a : Word p) (S : Finset (Fin k)) (x : Outside S (2*(2^p*2^w)))
  (hx : OutsideOnly (letters (2^w) a) S x)

def family (z : Tableaux.Word S.card (2*2^w)) : Source p w k :=
  PulseCompact.insert (letters (2^w) a) S x z

include hx

theorem family_mask (z : Tableaux.Word S.card (2*2^w)) (i : Fin k) :
    mask (family a S x z) i = a ↔ i ∈ S := by sorry

theorem family_size (z : Tableaux.Word S.card (2*2^w)) :
    (packed a (family a S x z)).1 = S := by sorry

theorem family_invariant (z v : Tableaux.Word S.card (2*2^w)) :
    mask (family a S x z) = mask (family a S x v) ∧
      ∀ i, mask (family a S x z) i ≠ a → family a S x z i = family a S x v i := by sorry

theorem bank_spectators (q : Requests p m) (hu : Unique q) (t : Fin m) (ht : q t = some a)
    (hs : S.card ≤ B) (z v : Tableaux.Word S.card (2*2^w)) :
    (bank B q (family a S x z)).1 = (bank B q (family a S x v)).1 ∧
    (∀ s, s ≠ t → (bank B q (family a S x z)).2 s = (bank B q (family a S x v)).2 s) ∧
    ((bank B q (family a S x z)).2 t).1 = ((bank B q (family a S x v)).2 t).1 := by sorry

theorem dense_spectators (hs : S.card ≤ B) (z v : Tableaux.Word S.card (2*2^w)) :
    (dense B (family a S x z)).1 = (dense B (family a S x v)).1 ∧
    (∀ s, s ≠ a → (dense B (family a S x z)).2 s = (dense B (family a S x v)).2 s) ∧
    ((dense B (family a S x z)).2 a).1 = ((dense B (family a S x v)).2 a).1 := by sorry

theorem packed_family (z : Tableaux.Word S.card (2*2^w)) :
    packed a (family a S x z) = ⟨S,⟨x,hx⟩,z⟩ := by sorry

theorem dense_family (z : Tableaux.Word S.card (2*2^w)) (j : Fin B) :
    (((dense B (family a S x z)).2 a).2 j).val =
      if h : S.card ≤ B ∧ j.val < S.card then (z ⟨j.val,h.2⟩).val else 0 := by sorry

theorem dense_bypass (hs : B < S.card) (z : Tableaux.Word S.card (2*2^w)) :
    (∀ j, ((dense B (family a S x z)).2 a).2 j = 0) ∧
    (∀ i ∈ S, ((dense B (family a S x z)).1.2 i).2.2 = body (family a S x z i)) := by sorry

end Fiber

end FourierSchur.PulseRoute

end
end

-- Original Alphabet Sequence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Continuous implementation of the restricted interaction

Lifting the short-word error through the *same* preparation isometry and
summing the pulse errors gives the original target, with all work registers
accounted for. Both branches use a fixed schedule of polynomial length.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarDynamics HaarFinalParam FockUnitary PaddedPhysical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {g r k l j L K d : ℕ} {C A a x y : ℝ}

def bill (A a : ℝ) := exponent (A+1) (a+1) + QueryPulse.expn 1

theorem bill_exponent (he : (2*bill A a)^2 ≤ L) : (2*exponent (A+1) (a+1))^2 ≤ L := by sorry

theorem error_sum {m : ℕ} (hL : 240 ≤ L) (he : (2*bill A a)^2 ≤ L)
    (hm : m ≤ L^bill A a) :
    (m:ℝ) * Real.exp (-(A+1+1)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

def runRestricted (k l L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) :
    Module.End ℂ (Space k l g r D.n) :=
  if dual then execute (W:=Space k l g r D.n) (call k l L (A+1+1) a hg h D)
    (sequence L (A+1) (a+1) y)
  else blockRun k l g r D.n L (A+1+1) a hg false y

theorem actual_calls_norm (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (D : Haar.Design (g*r)) (p : Pulse.Word (Fin 2))
    (v : Space k l g r D.n) :
    ‖execute (W:=Space k l g r D.n) (call k l L A a hg h D) p v‖ = ‖v‖ := by sorry

theorem runRestricted_norm (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ)
    (v : Space k l g r D.n) : ‖runRestricted k l L A a hg h dual D y v‖ = ‖v‖ := by sorry

theorem actual_calls_compare (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (D : Haar.Design (g*r))
    (hε : ∀ i t, |t| ≤ 1 → ∀ v : States k l g r, SetZero v ∧ ‖v‖ = 1 →
      let e := preparation k l g r true D
      ‖call k l L A a hg h D i t (e v) - e ((pulseFlow k l h).P i t v)‖ ≤ Real.exp (-A*L))
    (p : Pulse.Word (Fin 2)) (ht : ∀ b ∈ p, |b.2| ≤ 1)
    (v : States k l g r) (hv : SetZero v) (hn : ‖v‖ = 1) :
    let e := preparation k l g r true D
    ‖execute (W:=Space k l g r D.n) (call k l L A a hg h D) p (e v) -
      e (Duhamel.evolve (pulseFlow k l h) p 1 v)‖ ≤ p.length * Real.exp (-A*L) := by sorry

theorem contraction_loop [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (h : j ≤ g*r) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*(countPower+4+smallPower (A+1+1+1) (a+1)*4))^2 ≤ L)
    (he' : (2*bill A a)^2 ≤ L)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d) (v : States k l g r) (hv : SetZero v) (hn : ‖v‖ = 1) :
    let e := preparation k l g r true D
    ‖runRestricted k l L A a (chosen_count hg) h true D y (e v) -
      e (QueryPrecision.evolution (averaged k l h) (g*r:ℕ) y v)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Recursion Node Batch Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A digital schedule at the fixed enlarged clock L² with a separate
linear error term for physical slots. This is needed because recursive
Fourier circuits need not attain the rounding accuracy of the clock.
Only the true capacity m ≤ exp L enters the coefficient of that term. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode.Linear
open InteractionLayerLedger
open InteractionLayerShare
open QueryPhysical (Library Priced)
open QuerySegmentsBank (Bank)
open QueryPulseThreshold (threshold pulseDegree callBits)
open InteractionLayerPrice (Paid peak)
open InteractionLayerLength (UnitInput tagFee basis result common_script)
open RowHalvingPaid (rank polynomial tag_price)
open RowHalvingScale (Call Valid)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
variable {M d D L N G R t g w : ℕ} {h δ A : ℝ} {lib : Library}

abbrev τ : ℝ := 1+4
abbrev degree := 2 * rank 1 10 2
def extra : ℝ := (degree:ℝ) + 8

abbrev Route := ℕ → ∀ d : ℕ, ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → 1 ≤ d → Type → Prop

def slotsBy (route : Route) (lib : Library) (L t : ℕ) (A : ℝ) (z : Call) :=
  let M := z.change.cap
  let d := z.change.alphabet
  let w := z.change.limit
  let N := L^2
  ∃ G R g : ℕ, ∃ δ : ℝ,
    Bank lib (callBits N (τ+6) 1 10) M d z.D G R δ ∧
    δ ≤ Real.exp (-(A+extra)*L) ∧ G ≤ N^t ∧
    gateCost M g ≤ M*N^t ∧
    ∀ hd : 1 ≤ d, route M d w z.D N 10 g τ hd (UnitInput M d w)

abbrev Slots := slotsBy ColumnRoute

def loss (M N : ℕ) (δ : ℝ) := Real.exp (-τ*N) + priceBound M N 10 2 τ * δ

theorem paid_frame [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hL : threshold (τ+6) 1 10 ≤ N)
    (hM : (M:ℝ) ≤ Real.exp N) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hb : Bank lib (callBits N (τ+6) 1 10) M d D G R δ)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hg : gateCost M g ≤ M*N^t)
    (hr : ColumnRoute M d w D N 10 g τ (by omega) (UnitInput M d w)) :
    Forward lib M d w N 10 D (priceBound M N 10 t τ) (priceBound M N 10 t τ)
      (peak M D G) (loss M N δ) (by omega) (UnitInput M d w) := by sorry

theorem frame_error {z : ℕ}
    (hL : 100 ≤ L) (hw : A+7 ≤ (L:ℝ)) (hM : (M:ℝ) ≤ Real.exp L)
    (hz : z ≤ (L^2)^3) (hδ : 0 ≤ δ) (hδ' : δ ≤ Real.exp (-(A+extra)*L)) :
    z*loss M (L^2) δ + Real.exp (-((1:ℝ)+1)*(L^2:ℕ)) ≤
      RowHalvingScale.tolerance (A+4) L := by sorry

theorem compileBy (route : Route) (pay : ∀ {M d D N G R t g w : ℕ} {δ : ℝ} {lib : Library}
      [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hL : threshold (τ+6) 1 10 ≤ N)
    (hM : (M:ℝ) ≤ Real.exp N) (_hMD : M ≤ D^2) (_hw : w ≤ D) (_hD : (D:ℝ) ≤ Real.exp N)
    (_hb : Bank lib (callBits N (τ+6) 1 10) M d D G R δ)
    (_ht : 2 ≤ t) (_hG : G ≤ N^t) (_hg : gateCost M g ≤ M*N^t)
    (_hr : route M d w D N 10 g τ (by omega) (UnitInput M d w)),
    Forward lib M d w N 10 D (priceBound M N 10 t τ) (priceBound M N 10 t τ)
      (peak M D G) (loss M N δ) (by omega) (UnitInput M d w)) : ∃ C : ℝ, 0 < C ∧
    ∀ {L t : ℕ}, 100 ≤ L → threshold (τ+6) 1 10 ≤ L^2 →
    C ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    ∀ {M r : ℕ} {A : ℝ} {z : Call} {lib : Library}, (M:ℝ) ≤ Real.exp L →
    A+7 ≤ (L:ℝ) → Valid M r (L^2) z → 2 ≤ z.change.alphabet →
    slotsBy route lib L t A z → Devices lib (polynomial L t) (RowHalvingScale.tolerance (A+4) L) z := by sorry

end FourierSchur.RecursionNode.Linear
end

/-! Combining the physical products with the fixed digital schedule.
Here H is the extra precision used in the implementation of one
pulse, including its repetitions of tensor products. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model Recursion
open QueryPhysical (Library Priced)
open QueryPulseThreshold (threshold)
open RowHalvingPaid (polynomial)
variable {p c H : ℝ}

theorem full_schedule (hp : Rank.omega < 2+p) (hp' : 0 < p) (hc : 0 < c)
    (X I : Type) [Fintype I] (t : ℕ) (ht : 2 ≤ t) (hH : 0 ≤ H) :
    ∃ F : ℝ, ∃ e : ℕ, 0 < F ∧ 1 ≤ e ∧
    ∀ {L n d m W : ℕ} {A Y : ℝ}, 1000 ≤ L → F ≤ (L:ℝ) →
      threshold (1+4+6) 1 10 ≤ L^2 →
      2 ≤ Y → 16 * (L:ℝ)^e ≤ Y^(p/2) → 0 < A →
      1000+64*(A+(H+(2*c+12))*d) ≤ (L:ℝ) → n ≤ 4^L → (n:ℝ) ≤ Real.exp L →
      2 ≤ m → m ≤ n → m < 2^d → 1 ≤ W → W ≤ m →
      (∀ {u v : ℕ} {a : ℝ}, 2 ≤ u → u ≤ n → 1 ≤ v → v ≤ u →
        0 < a → 1000+64*(a+(H+(2*c+12))) ≤ (L:ℝ) →
        ∀ J b : Site → ℕ, (∀ q ∈ program L u v, timed L u (a+4) (J q) (b q) q) →
        ∀ {lib : Library} {R : ℕ}, Priced lib R →
          Products X I lib (segmentSize (radius u v) Y) (Real.exp (c*L)) ((L:ℝ)^c)
            (Real.exp (-(a+H)*L)) →
          ∀ q ∈ program L u v, ∀ z ∈ batch L u (J q) q, Linear.Slots lib L t a z) →
      (GateBounds.narrow Main.data m W).both (gateTarget p ((L:ℝ)^e) Y m W)
        (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode
end

end

-- Recursion Node Batch Segmented
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Canonical coherent segmentation of a word with a variable cut-off.
Each basis component carries one Hamiltonian and one length, and the same
Hamiltonian label is used on all segments, including the inactive ones.
The layout stores a copy of the label on each live register. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode.Segmented
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator
open Model
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (Raw single transform)
open Tableaux (Word)
variable {X I : Type} {a b d n l i k : ℕ}

def used (i k l : ℕ) : Fin (l+1) := ⟨min l (k-i),by omega⟩

def piece (i l : ℕ) (x : Word k a) : Word (used i k l).val a :=
  fun j => x ⟨i+j.val,by have h : j.val < min l (k-i) := j.isLt; omega⟩

def slice (i l : ℕ) (h : Block a b) (x : Word k a) : Entries l a b :=
  Pi.single h (single (used i k l) (fun y => if y = piece i l x then 1 else 0))

theorem slice_support (i l : ℕ) {h : Block a b} (x : Word k a)
    (hh : IsSelfAdjoint (decode d h) ∧ ‖decode d h‖ ≤ 1) : Supports d (slice i l h x) := by sorry

def wires (a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | 0 :: ls => wires a b ls
  | (l+1) :: ls => segmentWires (l+1) a b + wires a b ls

def state (ha : 2 ≤ a) (d : ℕ) (out : Bool) (h : Block a b) (x : Word k a)
    : (ls : List ℕ) → ℕ → Space (wires a b ls)
  | [], _ => NandCompiler.ket (NandCompiler.zeros 0)
  | 0 :: ls, i => state ha d out h x ls i
  | (l+1) :: ls, i =>
    let v := slice i (l+1) h x
    let u := if out then transform (target d) v else v
    together (TensorCall.physical ha BitCircuit.code u) (state ha d out h x ls (i+(l+1)))

def sizes (k : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | l::ls, i => (used i k l).val :: sizes k ls (i+l)

theorem sizes_sum (k : ℕ) (ls : List ℕ) (i : ℕ) :
    (sizes k ls i).sum = min ls.sum (k-i) := by sorry

theorem covers {s : ℕ} (hk : k ≤ a^2) : (sizes k (segmentList s (a^2)) 0).sum = k := by sorry

theorem state_columns (ha : 2 ≤ a) (h : I → Block a b) {ks : I → ℕ}
    (x : ∀ j, Word (ks j) a) (hh : ∀ j, IsSelfAdjoint (decode d (h j)) ∧ ‖decode d (h j)‖ ≤ 1)
    (ls : List ℕ) (i : ℕ) :
    Columns I b d ha ls (fun j => state ha d false (h j) (x j) ls i)
      (fun j => state ha d true (h j) (x j) ls i) := by sorry

variable [Fintype I] {lib : QueryPhysical.Library} {cap bits δ : ℝ} {s : ℕ}

theorem run_columns (dev : Products X I lib s cap bits δ)
    (ha : 2 ≤ a) (hsize : (a:ℝ) ≤ cap) (hb : 1 ≤ b) (hb' : (b:ℝ) ≤ bits)
    (hd : d ≤ b) (h : I → Block a b) {ks : I → ℕ} (x : ∀ j, Word (ks j) a)
    (hh : ∀ j, IsSelfAdjoint (decode d (h j)) ∧ ‖decode d (h j)‖ ≤ 1)
    (hk : ∀ j, ks j ≤ a^2) (r : X → I → ℂ) :
    let ls := segmentList s (a^2)
    let u := fun i => ∑ j, r i j • state ha d false (h j) (x j) ls 0
    let v := fun i => ∑ j, r i j • state ha d true (h j) (x j) ls 0
    (∀ i, ‖u i‖ ≤ 1) →
    (∀ j, (sizes (ks j) ls 0).sum = ks j) ∧
    ∃ w, ∃ hn : wires a b ls ≤ w, ∃ C : Circuit w, QueryPhysical.Billed lib C 0 [a] ∧
      ∀ i, ‖run C (ReachPad hn (u i)) - ReachPad hn (v i)‖ ≤ δ ∧
        ‖run (dagger C) (ReachPad hn (v i)) - ReachPad hn (u i)‖ ≤ δ := by sorry

end FourierSchur.RecursionNode.Segmented
end

/-! The same matrix acts on each occupied word position. Splitting the
register into any list of capacities and leaving the unused sites empty
gives exactly the requested tensor-power coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode.Segmented
open scoped Classical ShearGatesPhysical
open TensorCall (single transform)
open ShearGatesWords (Block)
open ShearGatesAccuracy (target)
open Tableaux (Word)
open Branching (tensorPower)
variable {a b d k l i s : ℕ}

def entry (U : Matrix (Fin a) (Fin a) ℂ) (x y : Word k a) (i : ℕ) :=
  if hi : i < k then U (x ⟨i,hi⟩) (y ⟨i,hi⟩) else (1:ℂ)

theorem piece_coeff (U : Matrix (Fin a) (Fin a) ℂ) (x y : Word k a) (i l : ℕ) :
    tensorPower U (piece i l x) (piece i l y) =
      ∏ j ∈ Finset.range l, entry U x y (i+j) := by sorry

theorem slice_coeff (h : Block a b) (x y : Word k a) (i l : ℕ) (d : ℕ) :
    transform (target d) (slice i l h y) h (used i k l) (piece i l x) =
      ∏ j ∈ Finset.range l, entry (target d h) x y (i+j) := by sorry

def product (d : ℕ) (h : Block a b) (x y : Word k a) : List ℕ → ℕ → ℂ
  | [], _ => 1
  | l::ls, i => transform (target d) (slice i l h y) h (used i k l) (piece i l x) *
      product d h x y ls (i+l)

theorem product_range (d : ℕ) (h : Block a b) (x y : Word k a) (ls : List ℕ) (i : ℕ) :
    product d h x y ls i = ∏ j ∈ Finset.range ls.sum, entry (target d h) x y (i+j) := by sorry

theorem product_eq (d : ℕ) (h : Block a b) (x y : Word k a) {ls : List ℕ}
    (hk : k ≤ ls.sum) : product d h x y ls 0 = tensorPower (target d h) x y := by sorry

theorem complete (d : ℕ) (h : Block a b) (x y : Word k a) (hk : k ≤ a^2) :
    product d h x y (segmentList s (a^2)) 0 = tensorPower (target d h) x y := by sorry

end FourierSchur.RecursionNode.Segmented
end

/-! A single physical device on an entire coherent subspace. Normalize
each input combination before invoking the simultaneous guarantee, then
rescale both inequalities. The circuit and its adjoint work for all
vectors, including dependent column families and zero combinations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open Model
open QueryPhysical (Library Billed)
variable {X I : Type} {n a b d s : ℕ} {ha : 2 ≤ a} {x y : X → Space n}
  {ls : List ℕ} {lib : Library} {cap bits δ : ℝ}

theorem Wiring.norm (h : Wiring b d ha ls x y) (j : X) :
    ‖y j‖ = ‖x j‖ := by sorry

variable [Fintype I]

def columnSum (x : I → Space n) (r : I → ℂ) := ∑ j, r j • x j

theorem scale_columns (x : I → Space n) (r : I → ℂ) (t : ℂ) :
    (∑ j, (t*r j) • x j) = t • columnSum x r := by sorry

theorem Products.relative (dev : Products (I → ℂ) I lib s cap bits δ)
    (hs : (a:ℝ) ≤ cap) (hb : 1 ≤ b) (hb' : (b:ℝ) ≤ bits) (hd : d ≤ b)
    {x y : I → Space n} (hc : Columns I b d ha (segmentList s (a^2)) x y) :
    ∃ w, ∃ hn : n ≤ w, ∃ C : Circuit w, Billed lib C 0 [a] ∧
      ∀ r : I → ℂ, let u := columnSum x r
                   let v := columnSum y r
                   ‖run C (ReachPad hn u) - ReachPad hn v‖ ≤ δ*‖u‖ ∧
                   ‖run (dagger C) (ReachPad hn v) - ReachPad hn u‖ ≤ δ*‖v‖ := by sorry

end FourierSchur.RecursionNode
end

end

-- Recursion Node Batch Universal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One supply of product devices works for arbitrary index sets.
Reindex the input-output graph into a single universal family, putting
zero on unused values. Intermediate states are reindexed by the very
same function so every wire placement is preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open Model
open QueryPhysical (Library Billed Priced)
open GateBounds (narrow)
variable {X Y : Type} {n a b d : ℕ} {ha : 2 ≤ a} {x y : X → Space n}
  {ls : List ℕ} {p c : ℝ}

abbrev Universal := Σ d : ℕ, Space d × Space d

def inflate (f : Y → Option X) (x : X → Space n) (j : Y) : Space n :=
  match f j with
  | none => 0
  | some i => x i

theorem Wiring.inflate (h : Wiring b d ha ls x y) (f : Y → Option X) :
    Wiring b d ha ls (RecursionNode.inflate f x) (RecursionNode.inflate f y) := by sorry

def graph (x y : X → Space n) (i : X) : Universal := ⟨n,x i,y i⟩

def recover (x y : X → Space n) (u : Universal) : Option X :=
  if h : ∃ i, graph x y i = u then some h.choose else none

theorem recover_graph (x y : X → Space n) (i : X) :
    inflate (recover x y) x (graph x y i) = x i ∧
    inflate (recover x y) y (graph x y i) = y i := by sorry

theorem inflate_norm (f : Y → Option X) (h : ∀ i, ‖x i‖ ≤ 1) :
    ∀ j, ‖inflate f x j‖ ≤ 1 := by sorry

theorem products_universal (hp : Rank.omega < 2+p) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {L B A : ℝ} {s : ℕ}, 0 < s → F*L^E ≤ B → 1 ≤ L → 0 < A →
      A+2*c+10 ≤ L → ∀ g : ℕ → ℕ → ℝ,
      (∀ l, 2 ≤ l → l ≤ s → (narrow Main.data l l).has (g l l)
        (Real.exp (-(A+(2*c+12))*L))) →
      ∃ lib : Library, Weighted lib (devicePrice s B p g) ∧ (∃ R, Priced lib R) ∧
        ∀ (X I : Type) [Fintype I],
          Products X I lib s (Real.exp (c*L)) (L^c) (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode
end

end

-- Recursion Node Global Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform choices for the segmentation parameter and depth. An
enlarged multiple of the logarithmic precision pays every additive
increase in the recursive accuracy exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.RecursionNode
open PowerBound (fixed size)
open Recursion (overhead)

def splitDegree (p : ℝ) (e : ℕ) := 1 + ⌈((e:ℝ)+1)/(p/2)⌉₊

theorem split_degree {L : ℕ} (hL : 1000 ≤ L) {p : ℝ} (hp : 0 < p) (e : ℕ) :
    2 ≤ (L:ℝ)^splitDegree p e ∧ 16*(L:ℝ)^e ≤ ((L:ℝ)^splitDegree p e)^(p/2) := by sorry

theorem overhead_power (p : ℝ) (e r : ℕ) :
    ∃ c : ℕ, ∀ {L : ℕ}, 2 ≤ L →
    4*overhead p ((L:ℝ)^e) ((L:ℝ)^r) ≤ (L:ℝ)^c := by sorry

def expandedClock (k n : ℕ) (ε : ℝ) := k * (2000 * scaleBits n ε)

theorem enlarged_precision (F R : ℝ) (T : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {n : ℕ} {ε : ℝ}, 1 ≤ n → 0 < ε → ε ≤ 1/10 →
    let L := expandedClock k n ε
    let d := 2 * scaleBits n ε + 1
    1000 ≤ L ∧ F ≤ (L:ℝ) ∧ T ≤ L^2 ∧ 1000+64*(1+R*d) ≤ (L:ℝ) ∧
    n ≤ 4^L ∧ (n:ℝ) ≤ Real.exp L ∧ n < 2^d ∧ Real.exp (-(1:ℝ)*L) ≤ ε ∧
    (L:ℝ) ≤ (8000*(k:ℝ))*Real.log (2*n/ε) := by sorry

open GateBounds (narrow)
open QueryPulseThreshold (threshold)
open Recursion (weight weight_lower)

theorem schedule_budget {p : ℝ} (hp' : 0 < p) {R F : ℝ} {e : ℕ} (T : ℕ) (work : ℕ → Prop)
    (hrun : ∀ {L n W d : ℕ} {Y : ℝ}, 1000 ≤ L → F ≤ (L:ℝ) →
      threshold (1+4+6) 1 10 ≤ L^2 → 2 ≤ Y → 16*(L:ℝ)^e ≤ Y^(p/2) →
      1000+64*(1+R*d) ≤ (L:ℝ) → n ≤ 4^L → (n:ℝ) ≤ Real.exp L →
      2 ≤ n → n < 2^d → 1 ≤ W → W ≤ n → work L →
      (narrow Main.data n W).both (gateTarget p ((L:ℝ)^e) Y n W)
        (Real.exp (-(1:ℝ)*L))) :
    ∃ k e : ℕ, 1 ≤ k ∧
    ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let L := expandedClock k n ε
    (n ≤ (L^5)^4 ∨ (T ≤ L → work L)) →
      (narrow Main.data n W).both
        (weight p n W * ((8000*(k:ℝ))*Real.log (2*n/ε))^e) ε := by sorry

/-! Convert the solved power budget to the four physical gate bounds. -/
open GateBounds Recursion

theorem forward_task {T : Task} {g δ : ℝ} (h : T.both g δ) : T.has g δ := by sorry

theorem third_error {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    Real.log (2*n/(ε/3)) ≤ 2*Real.log (2*n/ε) := by sorry

theorem from_adaptive {τ : ℝ} (hτ : Rank.omega < τ)
    {k e : ℕ} (h : ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
      (narrow Main.data n W).both
        (weight (τ-2) n W * ((8000*(k:ℝ))*Real.log (2*n/ε))^e) ε) :
    GateTheorem Main.data τ := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Global Devices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The entire direct Fourier recursion fed by a priced tensor library.
Each invocation preserves its own capacity, alphabet and accuracy.
The dimension bound is needed only on devices that actually occur. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call)
open GateBounds (narrow)
open QueryPhysical (Library squares)
open Recursion (radius radius_one radius_nonneg weight)
variable {lib : Library} {P : ℕ} {w : ℕ → ℝ} {R H : ℝ}

theorem request_letters {L d m W : ℕ} {A : ℝ} {p : Deck}
    (tree : Tree L d m W A p) (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) :
    ∀ r ∈ p.requests, 2 ≤ r.1.change.alphabet := by sorry

theorem bound_dimension (l : List ℕ)
    (hl : ∀ a ∈ l, (a:ℝ) ≤ H) (hw : ∀ a : ℕ, (a:ℝ) ≤ H → w a ≤ (a:ℝ)^2 * R) :
    (l.map w).sum ≤ (squares l:ℝ) * R := by sorry

def uniformFee (P : ℕ) (R : ℝ) (r : Request) := (r.1.change.cap:ℝ) * (P*(1+R))

theorem paid_device {r : Request} (hd : 2 ≤ r.1.change.alphabet)
    (hp : Devices lib P r.2 r.1) (hg : Weighted lib w)
    (hR : 0 ≤ R) (hr : max 1 ((r.1.change.cap:ℝ)/r.1.D) ≤ H)
    (hx : ∀ a : ℕ, (a:ℝ) ≤ H * P → w a ≤ (a:ℝ)^2 * R) :
    available (uniformFee P R) r := by sorry

theorem peakRate_uniform (P : ℕ) (hR : 0 ≤ R) (rs : List Request) :
    peakRate (uniformFee P R) rs ≤ (P:ℝ)*(1+R) := by sorry

/-- The basis-change ledger is discharged by the timed device circuits.
Only the schedule of each call and prices for the actual library matter. -/
theorem devices_at_precision :
    ∃ e : ℕ, ∀ {t n W : ℕ} {ε : ℝ}, 2 ≤ t → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ t →
    let L := 2000*t
    ∃ p : Deck, Tree L (2*t+1) n W 1 p ∧
      volume p.requests ≤ 2*L^6*n ∧
      (∀ v : ℝ, 0 ≤ v → (p.requests.map (basisArithmetic v)).sum ≤
        2*(L:ℝ)^6 * weight v n W) ∧
      ∀ {lib : Library} {P : ℕ} {w : ℕ → ℝ} {R : ℝ}, 0 ≤ R → Weighted lib w →
      (∀ a : ℕ, (a:ℝ) ≤ radius n W * P → w a ≤ (a:ℝ)^2 * R) →
      (∀ r ∈ p.requests, Devices lib P r.2 r.1) →
        (narrow Main.data n W).both
          ((n:ℝ)*(L:ℝ)^e*(1+P*(1+R))) ε := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Global
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single request table suffices for every implementation of the changes.
The supply hypothesis and the price both refer to its actual entries. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open GateBounds (narrow)
open RowHalvingScale (tolerance Valid scale)

def demand (n W r : ℕ) : List RecursionNode.Request :=
  (request (index r n W)).vals.flatMap (read (2000*bits n r))

theorem price_bound (n t e : ℕ) {P K : ℝ}
    (hP : 0 ≤ P) (h : 2000*(t:ℝ) ≤ K) :
    (n:ℝ)*(2000*(t:ℝ))^e*(1+P) ≤ (n:ℝ)*K^e*(1+P) := by sorry

theorem generated_requests :
    ∃ e : ℕ, ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let r := ⌈1/ε⌉₊
    let t := bits n r
    let L := 2000*t
    let req := demand n W r
    (∀ z ∈ req, z.1.change.cap ≤ n ∧
      ∃ i : ℕ, i < 2*t+1 ∧ z.2 = tolerance (1+7*i+4) L ∧
        Valid z.1.change.cap 1 (4*L + scale (1+7*i+4) 2 L) z.1) ∧
    ∀ G, (∀ z ∈ req, available G z) →
      (narrow Main.data n W).both
        ((n:ℝ)*(16000*Real.log (2*n/ε))^e*(1+peakRate G req)) ε := by sorry

end FourierSchur.RecursionNodePrint

end
end
