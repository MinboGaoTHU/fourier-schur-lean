import FourierSchur.PulseGeneration.BookSeriesQuadrature

-- Pulse Slot Port Sparse Shape
section

/-! Transport the exact repeated circuit to the capacity and repetition counters delivered
by the binary request. The subtractions and clock rounding in their implementations need not
be definitionally the same. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}

open DigitalPulse.Edge.Series.Tests.Factors
variable {p L' D' c n m l₁ b q w : ℕ} {a' A' C' : ℝ}
set_option maxHeartbeats 1500000 in
theorem counters
    (hk : 0 < k) (hk' : k < 2^p)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' countPower D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' countPower D'))
    (hL : 240 ≤ L') (ha : (power countPower:ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A')
    (hA' : Real.exp (quality ((A'+1)+1) a' countPower + 1 + 4*(a'+1)) ≤ L')
    (hc : c = clockDepth a' (quality ((A'+1)+1) a' countPower) L' countPower)
    (hm : k ≤ m) (hn : m = n*k)
    (dual : Bool) (y : ℝ) (hn' : n = PulseAddress.total L')
    (hD₁ : 1 ≤ D') (hy : |y| ≤ (((2^p)*1:ℕ):ℝ)/D')
    (hsub : (2*(countPower+4+smallPower ((A'+1)+1) (a'+1)*4))^2 ≤ L')
    (z : Bits (n*span c)) (s : ℕ → ℝ)
    (hs : ∀ i < n, Represents c (s i) (traceTimes L' dual y (PaddedTime.scale y (repetitions L' (A'+1) a')) i))
    (hz : ∀ i : Fin n, GridTensorCore.read (Hot.rows n (span c)) z i =
      BitCircuit.code (header dual (PulseAddress.choice L' i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (G : Circuit (2*c+w)) (hprep : calibrated c w G)
    (dist : Haar.Design (2^p*1)) (x : I → States l l₁ (2^p) 1)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' countPower) (Real.exp (-(C'*cut L' countPower*L'))))
    (hx : ∀ i, SetZero (x i)) (hv : HasSum (fun i => ‖x i‖^2) 1)
    (hb : b = HaarTail.capacity 1 L' countPower)
    (hq : q = DigitalPulse.repeats L' (HaarFinalParam.degree countPower))
    (h₂ : 2 ≤ b) :
    let N := Deploy.wires h₂ c
    let U := Basis.segment k p b q c w L' A' a' G (hk.trans_le hm) n (Deploy.room h₂ c) (Deploy.table h₂ c)
    let W := Basis.SparseBoundary.wrapped n m k p b q c w N U
    let E := fun (v : States l l₁ (2^p) 1) u =>
      Basis.SparseBoundary.signal m b q N w z f g (PulseGrid.rotated dual dist v u)
    let Y := fun i => QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual)
      (2^p*1:ℕ) y (x i)
    let ε := Real.exp (-A'*L')
    PulseGrid.CircuitBound W (fun i => E (x i)) (fun i => E (Y i)) ε ∧
      PulseGrid.CircuitBound (dagger W) (fun i => E (Y i)) (fun i => E (x i)) ε := by
  subst q
  subst b
  exact Basis.complete_builtin hk hk' hg hr hL ha hl hD hC hA hA' hc hm hn dual y hn'
    hD₁ hy hsub z s hs hz f g G hprep dist x hd hx hv

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end
