import Reference.ExteriorPowers.ExteriorTintSocket
import Reference.AlphabetCircuits.ScheduleTM
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.ExteriorPowers.ExteriorTintOperationPrint
import Reference.CollectiveSwaps.WideOutput
import Reference.ExteriorPowers.ExteriorFlowBinary
import Reference.ExteriorPowers.ExteriorFlowClockedError
import Reference.AlphabetCircuits.HotControl
import Reference.AlphabetCircuits.GridSurround
import Reference.PulseCircuits.TapePrinted
import Reference.ExteriorPowers.ExteriorTintPlace

-- Exterior Flow Dense Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Derive every dimension and selector of the dense program from the
binary request. The exchange key uses the actual capacity and one fixed
multiple of the request level. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Machine
open Model Model.Generation EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex)
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.GridPrinter.Request (parse_fast)
open OriginalAlphabet.Hot.Actual (pair_nat)
open OriginalAlphabet.WalkPrinter (power_fast)
open OriginalAlphabet.PulseAddress (small_width small_group slope)
open OriginalAlphabet.PulseAddress.Bank.All
open ExteriorTint.Masked (room workSize)
open ExteriorTint.Local (capacity_min repeats)
open PaddedPhysical (countPower)
open HaarFinalParam (bits degree)
open HaarTail (capacity)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ} {N : ℕ → ℕ}

def rank (x k : ℕ) := Moments.groupBits k (bits (L x) countPower (d x))
def groups (x k : ℕ) := bits (L x) countPower (d x)-rank x k
def alphabet (x k : ℕ) := capacity (2^rank x k) (L x) countPower
def precisionFactor (B a : ℝ) := OriginalAlphabet.PulseAddress.slope B a + (⌈a⌉₊ + degree countPower + 1)
def precision (B a : ℝ) (x : ℕ) := precisionFactor B a * L x
def key (B a : ℝ) (x k : ℕ) := Nat.pair (alphabet x k) (precision B a x)
def device (N : ℕ → ℕ) (B a : ℝ) (x k : ℕ) :=
  workSize k (groups x k) (rank x k) (alphabet x k) (32*precision B a x) (N (key B a x k))

def wires (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (x k h : ℕ) :=
  width A C R B a dual x + (2*(32*precision B a x)+4) + room k (groups x k) (rank x k) +
    device N B a x k + h

def compile (D : ∀ z, Circuit (N z)) (k h : ℕ) (i : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (Q : Circuit (width A C R B a dual x)) :
    Circuit (wires N A C R B a dual x k h) :=
  dense (B:=B) k (groups x k) (rank x k) (alphabet x k) (32*precision B a x) (repeats (L x)) h
    (capacity_min _ (Nat.succ_pos _)) i u Q (D (key B a x k))

variable {K H X : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

theorem print {Q : ∀ z, Circuit (width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D)
    (hx : Fast X) (hk : Fast K) (hk₁ : ∀ z, 0 < K z) (hh : Fast H)
    {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hi : Fast (fun z => (I z).val)) (hu : Fast (fun z => (U z).val)) :
    let M := fun z => wires N A C R B a dual (X z) (K z) (H z)
    let V := fun z => compile (B:=B) D (K z) (H z) (I z) (U z) (Q (X z))
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun z => dagger (V z)) := by sorry

end FourierSchur.ExteriorFlow.Program.Machine

end
end

-- Exterior Tint Tariff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same bit depth that generates the pulse clock suffices to
absorb every copy of the positive-exchange precision and the rounding
of the active data across the full dense register. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarFinalParam (degree power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress (accuracy accuracy_large slope clock_eq)
open PulseGrid (quality quality_pos clockDepth clock_bounds)
open scoped Classical
variable {L p j K : ℕ} {a B ε : ℝ}

def target (B a : ℝ) := quality ((accuracy B a+1)+1) a countPower

def roomExponent (a : ℝ) := a + (degree countPower:ℝ) + 2

def demand (B a : ℝ) := target B a + 1 + 2 + 4*roomExponent a + 2

theorem demand_clock (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hp : slope B a * L ≤ p) :
    ((2:ℝ)^p)⁻¹ ≤ Real.exp (-(demand B a)*L) := by sorry

theorem repeats_bound (hL : 0 < L) (ha : (power countPower:ℝ) ≤ a) :
    (repeats L:ℝ) ≤ Real.exp (roomExponent a * L) := by sorry

theorem demand_eq (B a : ℝ) : demand B a = (slope B a:ℝ)*Real.log 2 := by sorry

theorem rate_bound (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hp : slope B a * L ≤ p) (hj : ((2^j:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (hK : (K:ℝ) ≤ Real.exp ((a+1)*L)^2)
    (hε : 0 ≤ ε) (he : ε ≤ Real.exp (-(demand B a)*L)) :
    rate j K p L ε ≤ Real.exp (-(target B a + 1)*L) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense Book
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual dense circuit calls exchange at fixed linear precision. The
dimension of each call, not just their total number, obeys (7.1). -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model QueryPhysical
open PaddedPhysical (countPower)
open HaarFinalParam (degree bits)
open HaarTail (capacity)
open OriginalAlphabet.PulseAddress (accuracy)
open Machine (precisionFactor precision)
open OriginalAlphabet.PulseAddress.Bank.All
open DenseCost (repeatCount dense_limits direct_bounds)
variable {A C R B a : ℝ} {dual : Bool} {x K j w : ℕ}
variable {W : ℕ → ℕ} {D : ∀ z, Circuit (W z)}

theorem size_device (B : ℝ) (hL : 240 ≤ L x)
    (hK : (K:ℝ) ≤ Real.exp (a*L x))
    (hr : 2^w = Moments.groupSize K (bits (L x) countPower (d x)))
    (hs : 2^bits (L x) countPower (d x) ≤ K) :
    let b := capacity (2^w) (L x) countPower
    1 ≤ b ∧ (b:ℝ) ≤ Real.exp (precision B a x : ℝ) ∧
      d x*b ≤ 4*max (d x) K*(L x)^degree countPower := by sorry

theorem dense_tables (A C R B a : ℝ) (dual : Bool) :
    ∃ e : ℕ, ∀ {W : ℕ → ℕ} (D : ∀ z, Circuit (W z)) {x K j w : ℕ}, 240 ≤ L x → (K:ℝ) ≤ Real.exp (a*L x) →
      1 ≤ precision B a x → precision B a x ≤ L x^3 →
      Nat.clog 2 K ≤ L x ^ 2 →
      2^j = Moments.groupCount K (bits (L x) countPower (d x)) →
      2^w = Moments.groupSize K (bits (L x) countPower (d x)) →
      2^bits (L x) countPower (d x) ≤ K →
      ∀ (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
        (Q : Circuit (width A C R B a dual x)),
      Q.length + (dagger Q).length ≤ 4*price A C R B a dual x →
      ∀ (h r : ℕ) (hb : 2^w+2^w ≤ capacity (2^w) (L x) countPower),
      let b := capacity (2^w) (L x) countPower
      let F := D (Nat.pair b (precision B a x))
      let body := dense (B:=B) K j w b (32*precision B a x) (repeatCount (L x) countPower) h hb i u Q F
      let q := pulses (accuracy B a) a (L x) * (2^j * repeatCount (L x) countPower)
      let cs := List.replicate q b
      q*b^2 ≤ K*L x^e ∧ d x*b ≤ 4*max (d x) K*(L x)^degree countPower ∧
        ∃ fee ≤ K*L x^e,
          Billed (MainSwap.library D (precision B a x) r) body fee cs ∧
          Billed (MainSwap.library D (precision B a x) r) (dagger body) fee cs ∧
          body.length = fee+q*F.length := by sorry

theorem dense_book (A C R B a : ℝ) (dual : Bool) :
    ∃ e : ℕ, ∀ {x K j w : ℕ}, 240 ≤ L x → (K:ℝ) ≤ Real.exp (a*L x) →
      1 ≤ precision B a x → precision B a x ≤ L x^3 →
      Nat.clog 2 K ≤ L x ^ 2 →
      2^j = Moments.groupCount K (bits (L x) countPower (d x)) →
      2^w = Moments.groupSize K (bits (L x) countPower (d x)) →
      2^bits (L x) countPower (d x) ≤ K →
      ∀ (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
        (Q : Circuit (width A C R B a dual x)),
      Q.length + (dagger Q).length ≤ 4*price A C R B a dual x →
      ∀ (h r : ℕ) (hb : 2^w+2^w ≤ capacity (2^w) (L x) countPower),
      let b := capacity (2^w) (L x) countPower
      let F := D (Nat.pair b (precision B a x))
      let body := dense (B:=B) K j w b (32*precision B a x) (repeatCount (L x) countPower) h hb i u Q F
      let q := pulses (accuracy B a) a (L x) * (2^j * repeatCount (L x) countPower)
      let cs := List.replicate q b
      q*b^2 ≤ K*L x^e ∧ d x*b ≤ 4*max (d x) K*(L x)^degree countPower ∧
        ∃ fee ≤ K*L x^e,
          Billed (MainSwap.library D (precision B a x) r) body fee cs ∧
          Billed (MainSwap.library D (precision B a x) r) (dagger body) fee cs ∧
          body.length = fee+q*F.length := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Tint Clocked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full clocked pulse in the masked exterior representation. Only
the positive-exchange approximation, the clock tape, and the initial
ensemble are inputs. Both signs use the same physical gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Circuit Bits Space)
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open PaddedPhysical (countPower blockHamiltonian SetZero)
open HaarDynamics (chosen_count chosen_regime)
open OriginalAlphabet.PulseAddress (total accuracy accuracy_large slope)
open OriginalAlphabet.PulseAddress.Bank.All
open PulseGrid (quality evolutionReady)
open NandCompiler (ket zeros)
open ExteriorTint.Masked (room workSize shell shell_norm shell_sub)
open PulseSlot.Variable (Frame)
open ExteriorFlow.Program (encoded clocked_error dense)
open ExteriorFlow
open HaarTail (capacity)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {A C R B a G ε : ℝ} {dual : Bool} {x p n h k l K j w : ℕ}

theorem dense_error
    (hg : 2^j = Moments.groupCount K (bits (L x) countPower (d x)))
    (hr : 2^w = Moments.groupSize K (bits (L x) countPower (d x)))
    (hL : evolutionReady a (accuracy B a) (L x)) (ha : (HaarFinalParam.power countPower:ℝ) ≤ a)
    (hB : 0 < B) (hd : 1 ≤ d x) (hd' : (d x:ℝ) ≤ Real.exp (a*L x))
    (hG : 128*(a+1) ≤ G)
    (D : Haar.Design (2^j*2^w))
    (hD : D.Good (4*cut (L x) countPower) (Real.exp (-(G*cut (L x) countPower*L x))))
    (hk : k ≤ 2^j*2^w*2^w) (hl : l ≤ 2^j*2^w*2^w)
    (tags : Fin D.n → Bits h) (htags : Function.Injective tags)
    (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
    {Q : Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual x)} {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Reads A C R B a dual x s)
    (hq : Model.run Q (ket (zeros _)) = ket (Timer.tape (ticks B a x) s))
    (hp : ticks B a x+1 ≤ p)
    (c : Frame j w K k) (f : Frame j w K l)
    {F : Circuit n}
    (hF : ExteriorJoin.SwapAction F p ((capacity (2^w) (L x) countPower)^2)
      (capacity (2^w) (L x) countPower) ε)
    (hε : 0 ≤ ε) (he : ε ≤ Real.exp (-(demand B a)*L x))
    (ψ : States k l (2^j) (2^w)) (hψ : SetZero ψ) (hn : ‖ψ‖ = 1) :
    let b := capacity (2^w) (L x) countPower
    let m := workSize K j w b p n
    let E := Control.flat (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual x+(2*p+4)+room K j w+m) h
    let J := encoded (p:=p) (m:=m) dual D E tags (zeros _) (shell c f)
    let S := dense (B:=B) K j w b p (repeats (L x)) h
      (capacity_min w (show 0 < L x by have := hL.1; omega)) i u Q F
    let y := QueryPrecision.evolution (blockHamiltonian k l (2^j*2^w) dual)
      (2^j*2^w:ℕ) (angle i u) ψ
    ‖Model.run S (J ψ) - J y‖ ≤ Real.exp (-B*L x) ∧
    ‖Model.run (Model.dagger S) (J y) - J ψ‖ ≤ Real.exp (-B*L x) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary request has one circuit for all input vectors and seed
branches. The precision at every recursive exchange is the same fixed
multiple of L, including the inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8100
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Machine
open Model Model.Generation EffectiveLibraryBits
open QueryPhysical (Billed squares)
open SmallEraseTM (parameters)
open HaarFinalParam (bits cut degree)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.PulseAddress (accuracy accuracy_large clock_eq slope)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open ExteriorTint.Local (demand demand_eq dense_error capacity_min)
open ExteriorTint.Masked (shell room)
open PulseSlot.Variable (Frame)
open HaarLoops (States)
open NandCompiler (zeros)
open PulseGrid (evolutionReady size_parameters)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a p c : ℝ} {dual : Bool} {x K h e f : ℕ}
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

theorem precision_bounds (hL : evolutionReady a (accuracy B a) (L x))
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hd : (d x:ℝ) ≤ Real.exp (a*L x)) (hk : (K:ℝ) ≤ Real.exp (a*L x)) :
    1 ≤ precision B a x ∧ precision B a x ≤ L x^3 ∧ ticks B a x+1 ≤ 32*precision B a x ∧
    Real.exp (-(precision B a x : ℝ)) ≤ Real.exp (-(demand B a)*L x) ∧
    Nat.clog 2 K ≤ L x^2 := by sorry

def Paid (D : ∀ z, Circuit (N z)) (e K : ℕ) (B a : ℝ) (x : ℕ)
    {n : ℕ} (S : Circuit n) : Prop :=
  ∃ (fee : ℕ) (cs : List ℕ), fee ≤ K*L x^e ∧ squares cs ≤ K*L x^e ∧
    (∀ z ∈ cs, d x*z ≤ 4*max (d x) K*(L x)^degree countPower) ∧
    Billed (MainSwap.library D (precision B a x) 0) S fee cs ∧
    Billed (MainSwap.library D (precision B a x) 0) (dagger S) fee cs ∧
    S.length = fee+cs.length*(D (key B a x K)).length

def visits (B a : ℝ) (x K : ℕ) :=
  pulses (accuracy B a) a (L x) * (2^groups x K * ExteriorTint.Local.repeats (L x))

def Ledger (D : ∀ z, Circuit (N z)) (e K : ℕ) (B a : ℝ) (x : ℕ)
    {n : ℕ} (S : Circuit n) : Prop :=
  let q := visits B a x K
  let b := alphabet x K
  q*b^2 ≤ K*L x^e ∧ d x*b ≤ 4*max (d x) K*(L x)^degree countPower ∧
    ∃ f ≤ K*L x^e,
      Billed (MainSwap.library D (precision B a x) 0) S f (List.replicate q b) ∧
      Billed (MainSwap.library D (precision B a x) 0) (dagger S) f (List.replicate q b) ∧
      S.length = f+q*(D (key B a x K)).length

theorem Ledger.paid {n : ℕ} {S : Circuit n} (h : Ledger D e K B a x S) :
    Paid D e K B a x S := by sorry

def Accurate (N : ℕ → ℕ) (K h : ℕ) (B : ℝ) (i : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (S : Circuit (wires N A C R B a dual x K h)) : Prop :=
  let j := groups x K
  let w := rank x K
  let p := 32*precision B a x
  let m := device N B a x K
  let E := Control.flat (width A C R B a dual x + (2*p+4) + room K j w + m) h
  ∀ {k l : ℕ} {G : ℝ}, 128*(a+1) ≤ G →
    ∀ (T : Haar.Design (2^j*2^w)),
      T.Good (4*cut (L x) countPower) (Real.exp (-(G*cut (L x) countPower*L x))) →
    k ≤ 2^j*2^w*2^w → l ≤ 2^j*2^w*2^w →
    ∀ tags : Fin T.n → Bits h, Function.Injective tags →
    ∀ (v : PulseSlot.Variable.Frame j w K k) (z : PulseSlot.Variable.Frame j w K l)
      (ψ : States k l (2^j) (2^w)), SetZero ψ → ‖ψ‖ = 1 →
      let J : States k l (2^j) (2^w) → Space (wires N A C R B a dual x K h) := encoded (p:=p) (m:=m) dual T E tags (zeros _) (shell v z)
      let y := QueryPrecision.evolution (blockHamiltonian k l (2^j*2^w) dual)
        (2^j*2^w:ℕ) (angle i u) ψ
      ‖Model.run S (J ψ) - J y‖ ≤ Real.exp (-B*L x) ∧
      ‖Model.run (dagger S) (J y) - J ψ‖ ≤ Real.exp (-B*L x)

/-- The exchange operation alone.  No running time or cost assumption
about an implementation of this oracle is needed in the reduction. -/
def Oracle (D : ∀ z, Circuit (N z)) :=
  ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → (b:ℝ) ≤ Real.exp t →
    ExteriorJoin.SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ)))

theorem oracle_of_whole (h : MainSwap.Whole p c f D) : Oracle D := by sorry

theorem alphabet_min (x K : ℕ) : 2 ≤ alphabet x K := by sorry

theorem generated_table (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {N : ℕ → ℕ} (D : ∀ z, Circuit (N z)) {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Ledger D e K B a x S ∧
            (ExteriorJoin.SwapAction (D (key B a x K)) (32*precision B a x)
              ((alphabet x K)^2) (alphabet x K) (Real.exp (-(precision B a x:ℝ))) →
            Accurate N K h B i u S) := by sorry

theorem generated_key (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Ledger D e K B a x S ∧
            (ExteriorJoin.SwapAction (D (key B a x K)) (32*precision B a x)
              ((alphabet x K)^2) (alphabet x K) (Real.exp (-(precision B a x:ℝ))) →
            Accurate N K h B i u S) := by sorry

theorem generated_oracle (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hw : Oracle D) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Ledger D e K B a x S ∧ Accurate N K h B i u S := by sorry

theorem generated_visits (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hw : MainSwap.Whole p c f D) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Ledger D e K B a x S ∧ Accurate N K h B i u S := by sorry

theorem generated (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hw : MainSwap.Whole p c f D) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Paid D e K B a x S ∧ Accurate N K h B i u S := by sorry

end FourierSchur.ExteriorFlow.Program.Machine

end
end

-- Exterior Flow Dense Design
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The seed register is exactly the one-hot word of the installed
rational walk. The encoding and the circuit share one concrete layout. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 8600
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Machine
open Model Model.Generation EffectiveLibraryBits
open HaarFinalParam (bits)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.GridPrinter.Request (parse_fast)
open OriginalAlphabet.Hot.Actual (fast_length fast_choices fast_bits)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.Hot (key_injective)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open ExteriorTint.Masked (shell room shell_norm)
open PulseSlot.Variable (Frame)
open HaarLoops (States)
open NandCompiler (zeros)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a : ℝ} {dual : Bool} {x K k l : ℕ}

def seeds (a : ℝ) (x : ℕ) :=
  library.length (L x) (d x) a * library.choices (bits (L x) countPower (d x))

theorem seeds_fast (a : ℝ) : Fast (seeds a) := by sorry

theorem domain (x K : ℕ) : 2^groups x K * 2^rank x K = 2^bits (L x) countPower (d x) := by sorry

theorem fits (v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (hk : k ≤ d x*d x) :
    k ≤ 2^groups x K * 2^rank x K * 2^rank x K := by sorry

def embed (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (hL : 240 ≤ L x)
    (v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (z : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
    (ψ : States k l (2^groups x K) (2^rank x K)) :
    Space (wires N A C R B a dual x K (seeds a x)) :=
  let p := 32*precision B a x
  let m := device N B a x K
  let E := Control.flat (width A C R B a dual x + (2*p+4) + room K (groups x K) (rank x K) + m)
    (seeds a x)
  encoded (p:=p) (m:=m) dual (library.sampler (domain x K) hL a) E
    (OriginalAlphabet.Hot.key (domain x K) hL a) (zeros _) (shell v z) ψ

theorem embed_unit (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (hL : 240 ≤ L x)
    (v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (z : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
    (ψ : States k l (2^groups x K) (2^rank x K)) (hψ : ‖ψ‖ = 1) :
    ‖embed N A C R B a dual hL v z ψ‖ = 1 := by sorry

def Works (N : ℕ → ℕ) (K : ℕ) (B : ℝ) (hL : 240 ≤ L x) (i : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (S : Circuit (wires N A C R B a dual x K (seeds a x))) : Prop :=
  ∀ {k l : ℕ}, k ≤ d x*d x → l ≤ d x*d x →
    ∀ (v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (z : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
      (ψ : States k l (2^groups x K) (2^rank x K)), SetZero ψ → ‖ψ‖ = 1 →
      let J := embed N A C R B a dual hL v z
      let y := QueryPrecision.evolution
        (blockHamiltonian k l (2^groups x K*2^rank x K) dual)
        (2^groups x K*2^rank x K:ℕ) (angle i u) ψ
      ‖J ψ‖ = 1 ∧ ‖Model.run S (J ψ) - J y‖ ≤ Real.exp (-B*L x) ∧
        ‖Model.run (dagger S) (J y) - J ψ‖ ≤ Real.exp (-B*L x)

theorem concrete {N : ℕ → ℕ} (hL : 240 ≤ L x)
    {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {S : Circuit (wires N A C R B a dual x K (seeds a x))}
    (hS : Accurate N K (seeds a x) B i u S) : Works N K B hL i u S := by sorry

end FourierSchur.ExteriorFlow.Program.Machine

end
end

-- Exterior Tint Place Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Adding an idle reference preserves the printed query list,
precision, ordinary gate count and charged square sum exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Circuit Layout dagger)
open Control (place place_length)
open MainSwap (library)
open ExteriorFlow.Program.Machine (Paid)
open QueryPhysical (Billed)
open PulseSlot.Visit (dagger_embed)
open scoped Classical
variable {n m h g T r e K x : ℕ} {a B : ℝ} {N : ℕ → ℕ}
  {D : ∀ z, Circuit (N z)} {S : Circuit n} {cs : List ℕ}

theorem reference_bill (E : Layout m n h) (hs : Billed (library D T r) S g cs) :
    Billed (library D T r) (place E S) g cs := by sorry

theorem reference_paid (E : Layout m n h) (hs : Paid D e K B a x S) :
    Paid D e K B a x (place E S) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary request printer for the dense segment and its inverse.
The key contains the problem, positive mask width, signed digit and
outer contraction index. There is no schedule or seed input. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8800
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Machine
open Model Model.Generation EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd)
open OriginalAlphabet.PulseAddress (total fast_total accuracy)
open OriginalAlphabet.PulseAddress.Bank (total_pos)
open OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (countPower)
open HaarFinalParam (bits degree)
open PulseGrid (evolutionReady)
variable {A C R B a p c : ℝ} {dual : Bool} {x K e f : ℕ}
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

theorem outer_positive (R a : ℝ) (dual : Bool) (x : ℕ) : 0 < outer R a dual x := by sorry

theorem outer_fast (R a : ℝ) (dual : Bool) : Fast (outer R a dual) := by sorry

def request (x K i u : ℕ) := Nat.pair (Nat.pair x (K-1)) (Nat.pair i u)

def decode (D : ∀ z, Circuit (N z)) (Q : ∀ z, Circuit (width A C R B a dual z))
    (x K i u : ℕ) : Σ n, Circuit n :=
  let j : Fin (digits A C x) := ⟨min i (digits A C x-1),by
    have h : 0 < digits A C x := Nat.succ_pos _
    omega⟩
  let t : Fin (outer R a dual x) := ⟨min u (outer R a dual x-1),by
    have := outer_positive R a dual x
    omega⟩
  ⟨_,compile (B:=B) D K (seeds a x) j t (Q x)⟩

def printed (D : ∀ z, Circuit (N z)) (Q : ∀ z, Circuit (width A C R B a dual z))
    (z : ℕ) : Σ n, Circuit n :=
  decode D Q z.unpair.1.unpair.1 (z.unpair.1.unpair.2+1) z.unpair.2.unpair.1 z.unpair.2.unpair.2

theorem printed_at (D : ∀ z, Circuit (N z)) (Q : ∀ z, Circuit (width A C R B a dual z))
    (hk : 1 ≤ K) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)) :
    printed D Q (request x K i.val u.val) =
      ⟨_,compile (B:=B) D K (seeds a x) i u (Q x)⟩ := by sorry

def Generated (V : ℕ → Σ n, Circuit n) : Prop :=
  Fast (fun z => (V z).1) ∧ Uniform parameters _ (fun z => (V z).2) ∧
    Uniform parameters _ (fun z => dagger (V z).2)

theorem printer {Q : ∀ z, Circuit (width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D) :
    Generated (printed D Q) := by sorry

def bound (p c : ℝ) (f e : ℕ) (B a : ℝ) (x K : ℕ) : ℝ :=
  let r := (4*max (d x) K*(L x)^degree countPower) / d x
  (K*(L x)^e:ℕ) + (K*(L x)^e:ℕ)*((r:ℝ)^(p-2) * MainSwap.surcharge c f (precision B a x) 0)

theorem paid_length {n : ℕ} {S : Circuit n} (hp : 2 ≤ p) (hc : 0 < c)
    (hw : MainSwap.Whole p c f D) (hd : 1 ≤ d x) (h : Paid D e K B a x S) :
    (S.length:ℝ) ≤ bound p c f e B a x K := by sorry

theorem family (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hp : 2 ≤ p) (hyp : MainSwap.Hypothesis p) :
    ∃ (c : ℝ) (f e : ℕ) (N : ℕ → ℕ) (D : ∀ z, Circuit (N z)) (V : ℕ → Σ n, Circuit n),
      0 < c ∧ Fast N ∧ Uniform parameters _ D ∧ Uniform parameters _ (fun z => dagger (D z)) ∧
      MainSwap.Whole p c f D ∧ Generated V ∧
      ∀ {x K : ℕ} (hL : evolutionReady a (accuracy B a) (L x)), 1 ≤ d x →
        (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          ∃ S : Circuit (wires N A C R B a dual x K (seeds a x)),
            V (request x K i.val u.val) = ⟨_,S⟩ ∧
            Paid D e K B a x S ∧ (S.length:ℝ) ≤ bound p c f e B a x K ∧
              Works N K B hL.1 i u S := by sorry

end FourierSchur.ExteriorFlow.Program.Machine

end
end

-- Exterior Tint Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent execution of the generated dense program. The two input
lengths, their physical frame masks, seed distributions, and auxiliary
labels can depend on the external reference. The circuit, clock, error
and call list are common to all occupied sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1630
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Bits Circuit Layout Space run dagger)
open Model.Generation (Uniform)
open Control (place)
open HaarLoops (States)
open OriginalAlphabet.PulseAddress (accuracy)
open OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (SetZero countPower blockHamiltonian)
open ExteriorFlow.Program.Machine (wires rank groups precision device compile Accurate Paid generated)
open ExteriorTint.Masked (room)
open PulseSlot.Variable (Frame)
open HaarFinalParam (cut bits)
open SmallEraseTM (parameters)
open NandCompiler (zeros)
open PulseGrid (evolutionReady)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a c p : ℝ} {dual : Bool} {x K h n m e f : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

attribute [local irreducible] groups rank L d
structure Sector (a : ℝ) (x K h : ℕ) where
  k : ℕ
  l : ℕ
  G : ℝ
  large : 128*(a+1) ≤ G
  T : Haar.Design (2^groups x K*2^rank x K)
  good : T.Good (4*cut (L x) countPower) (Real.exp (-(G*cut (L x) countPower*L x)))
  left : k ≤ 2^groups x K*2^rank x K*2^rank x K
  right : l ≤ 2^groups x K*2^rank x K*2^rank x K
  tags : Fin T.n → Bits h
  distinct : Function.Injective tags
  v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k
  z : PulseSlot.Variable.Frame (groups x K) (rank x K) K l

namespace Sector
variable (s : Sector a x K h)

abbrev State := States s.k s.l (2^groups x K) (2^rank x K)

def embed (N : ℕ → ℕ) (A C R B : ℝ) (dual : Bool) :
    State s →ₗᵢ[ℂ] Space (wires N A C R B a dual x K h) :=
  let p := 32*precision B a x
  let m := device N B a x K
  let E := Control.flat (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual x + (2*p+4) +
    room K (groups x K) (rank x K) + m) h
  coordinate (p:=p) (m:=m) dual s.T E s.tags (zeros (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual x))
    s.v s.z s.distinct

def move (i : Fin (digits A C x)) (u : Fin (outer R a dual x)) : HaarTrace.Op (State s) :=
  QueryPrecision.evolution (blockHamiltonian s.k s.l (2^groups x K*2^rank x K) dual)
    (2^groups x K*2^rank x K:ℕ) (angle i u)

theorem run_error {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {S : Circuit (wires N A C R B a dual x K h)} (ha : Accurate N K h B i u S)
    (ψ : State s) (hψ : SetZero ψ) :
    let J := s.embed N A C R B dual
    ‖run S (J ψ) - J (s.move i u ψ)‖ ≤ Real.exp (-B*L x) * ‖J ψ‖ := by sorry

end Sector

variable {I : Type} [Fintype I]

def joint (N : ℕ → ℕ) (B : ℝ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (E : Layout n (wires N A C R B a dual x K h) m)
    (tag : I → Bits m) (sectors : I → Sector a x K h)
    (ψ : ∀ t, (sectors t).State) (last : Bool) : Space n :=
  stack E tag fun t =>
    let s := sectors t
    s.embed N A C R B dual (if last then s.move i u (ψ t) else ψ t)

theorem joint_error {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {S : Circuit (wires N A C R B a dual x K h)} (ha : Accurate N K h B i u S)
    (E : Layout n (wires N A C R B a dual x K h) m)
    {tag : I → Bits m} (ht : Function.Injective tag) (sectors : I → Sector a x K h)
    (ψ : ∀ t, (sectors t).State) (hψ : ∀ t, SetZero (ψ t)) :
    let X := joint N B i u E tag sectors ψ false
    let Y := joint N B i u E tag sectors ψ true
    ‖X‖^2 = (∑ t, ‖ψ t‖^2) ∧
    ‖run (place E S) X - Y‖ ≤ Real.exp (-B*L x)*‖X‖ ∧
    ‖run (dagger (place E S)) Y - X‖ ≤ Real.exp (-B*L x)*‖X‖ := by sorry

end FourierSchur.ExteriorTint.Local

end
end
