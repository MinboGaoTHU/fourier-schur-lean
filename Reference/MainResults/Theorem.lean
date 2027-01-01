import Reference.MainResults.RecursiveConstruction
import Reference.Uniformity.LetterEncoding
import Reference.Workspace.StackSweep
import Reference.Recursion.MarketByCapInduct
import Reference.MainResults.TensorTree
import Reference.Recursion.MarketSize
import Reference.Uniformity.PositiveVariableMiddleSplit
import Reference.Workspace.Rate

-- Main Install Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The concrete root Fourier circuit is a generated narrow family.
This establishes the substitution invariant at the seed, including
its width bound at every legal binary key. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.MainInstall.Recursive
open Model SmallUniform MainTensor
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open LabelConversion (digits)
open Ticket (Tariff)
variable {i q R : ℕ}

theorem narrow_of_short {b : ℕ} {C : Circuit (SchurSlice.W i+b)} {δ : ℝ}
    (h : psRestricted i C δ) : narrowAt i C δ := by sorry

theorem root_valid (hi : 2 ≤ i) (hq : 10 ≤ q) :
    narrowAt i (psRoot (i,i,q)) (1/(q:ℝ)) := by sorry

theorem root_tape (hi : 2 ≤ i) (hq : 10 ≤ q) (hR : Nat.clog 2 (2*i*q) ≤ R) :
    psRootExtra (i,i,q) ≤ i * rootSpaceFee R := by sorry

attribute [local irreducible] psRoot psRootExtra rootSpaceFee EffectiveLibraryBits.Fast growthRate
theorem root_narrow : ∃ P, Narrow psRoot P := by sorry

theorem start_and_replace {p : ℝ} (hp : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (Q : Polynomial ℕ),
      F.Compact D ∧ Tariff F D 1 10 growthRate Q ∧
      (∃ P, Narrow psRoot P) ∧
      ∀ {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (SchurSlice.W x.1+B x)}
        {P : Polynomial ℕ}, Narrow U P →
        ∀ {m w : ℕ} {X : ℝ}, 2 ≤ m → 1 ≤ w → 1 < X → Family.Stage F D U Q m w X := by sorry

end FourierSchur.MainInstall.Recursive

end
end

-- Main Tensor Live Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reuse an actual public machine in the next tensor stage. The new
binary-computable linear workspace depends on a polynomial of just the
binary instance length. The same gate list witnesses cost and accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerNext (Layer61)
open MainSwap.Direct (Source)
open MainInstall.Recursive (Output Narrow Rate)
open FourierSchur.Uniform (Instance)
open SchurSlice (W)

variable {T V : Machine} {lib : ℕ → Library} {K e t r : ℕ} {p v : ℝ}

theorem output (w : MainSpacePrint.Whole T K e p) (load : Load T K e) : Output p := by sorry

theorem from_program (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (src : Source V lib t K v r) (w : MainSpacePrint.Whole T K e p) : Output p := by sorry

theorem propagate (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (src : Source V lib t K v r) (w : MainSpacePrint.Whole T K e p) (hp : 0 < p) :
    ∃ (B : Instance → ℕ) (U : ∀ x, Circuit (W x.1+B x)) (P Q : Polynomial ℕ),
      Narrow U P ∧ Rate p U Q := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Recursive Compiler Tensor Radix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary algorithm for a dyadic fractional power with downward rounding. The iteration depth is a constant of the chosen exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open OriginalAlphabet EffectiveLibraryBits
open ClockLift.Request (capacity capacity_fast)
variable {a k s : ℕ} {p q x : ℝ}

def radical (k a : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) a (fun _ b => Nat.sqrt b) k

def slope (k : ℕ) : ℝ := 1 / ((2^k : ℕ) : ℝ)

def step (k a : ℕ) := a*a / radical k a

def splitAt (k z : ℕ) := step k (capacity z)

theorem compute (k : ℕ) : Fast (splitAt k) := by sorry

theorem powers (k a : ℕ) :
    radical k a ^ (2^k) ≤ a ∧ a < (radical k a + 1) ^ (2^k) := by sorry

theorem range_root (k : ℕ) (ha : 1≤a) : 1 ≤ radical k a ∧ radical k a ≤ a := by sorry

theorem slope_interval (k : ℕ) : 0<slope k ∧ slope k≤1 := by sorry

theorem radical_bound (k : ℕ) (ha : 1≤a) :
    (radical k a:ℝ) ≤ (a:ℝ)^slope k ∧ (a:ℝ)^slope k ≤ 2*(radical k a:ℝ) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The segment count and maximum size include the short segment, even in the divisible case. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open OriginalAlphabet EffectiveLibraryBits
open ClockLift.Request (capacity capacity_fast)
variable {a k s : ℕ} {p q x : ℝ}

theorem rounding {r b : ℕ} (hr : 1≤r) (hb : r≤b) :
    1≤b/r ∧ b/(b/r)+1 ≤ 3*r := by sorry

theorem step_bound (k : ℕ) (ha : 1≤a) :
    1 ≤ step k a ∧ ((a^2 / step k a + 1 : ℕ):ℝ) ≤ 3*(a:ℝ)^slope k ∧
    (step k a:ℝ) ≤ 2*(a:ℝ)^(2-slope k) := by sorry

theorem child_power (k : ℕ) (ha : 1≤a) (hp : 0<p)
    (hx : (2-slope k)*(p/2) ≤ x) :
    (step k a:ℝ)^(p/2) ≤ 2^(p/2)*(a:ℝ)^x := by sorry

theorem residue_power (k : ℕ) (ha : 1≤a) (hx : q+slope k ≤ x) :
    RecursionNode.residueCost q (step k a) a ≤ 3*((a:ℝ)^2 * (a:ℝ)^x) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The length of the four Fourier calls on a short final segment is charged using its actual size. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

theorem line (a s : ℕ) {J : ℝ} (h : 0 ≤ J) :
    invoice (fun i _ => (i:ℝ)*J) (tensorCalls s a) ≤ 4*((a:ℝ)^2*J) := by sorry

def room := registerRule (fanAccuracy 1 10) growthRate
def inflated (Q : Polynomial ℕ) := (rescale Q).comp room

theorem per_key (hp : 0<p) (h : Rate p U Q)
    (hz : Digit.active 1 10 growthRate M d L z)
    {y : pvParameter} (hy : y ∈ hops S 1 10 growthRate z) :
    ((U y).length:ℝ) ≤ (y.1:ℝ) *
      (((max 1 (S (fan z)):ℕ):ℝ)^(p/2) * ((inflated Q).eval L:ℕ)) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Children
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both directions of all calls, including the remainder. The bound on the child family is used at the binary precision actually printed. -/
set_option autoImplicit false
set_option maxHeartbeats 192000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

def Allow (S : ℕ → ℕ) (U : ∀ y : pvParameter, Circuit (W y.1+B y)) (q x : ℝ)
    (P : Polynomial ℕ) :=
  ∀ {M d L z : ℕ}, Digit.active 1 10 growthRate M d L z →
    RecursionNode.residueCost q (max 1 (S (fan z))) (sizeCall z) ≤
      3*((sizeCall z:ℝ)^2*(sizeCall z:ℝ)^x) ∧
    (childFee U (hops S 1 10 growthRate z):ℝ) ≤ charges x (P.eval L:ℕ) (sizeCall z)

theorem one_le (z : ℕ) : 1≤sizeCall z := by sorry

def multiple (p : ℝ) (Q : Polynomial ℕ) :=
  Polynomial.C ⌈4*(2:ℝ)^(p/2)⌉₊ * inflated Q

attribute [local irreducible] growthRate Query.Wire.fan
theorem multiple_bound (L : ℕ) (Q : Polynomial ℕ) (hs : max 1 s = s)
    (hchild : (s:ℝ)^(p/2) ≤ 2^(p/2)*(a:ℝ)^x) :
    let J := ((max 1 s:ℕ):ℝ)^(p/2) * ((inflated Q).eval L:ℕ)
    4*((a:ℝ)^2*J) ≤ charges x ((multiple p Q).eval L:ℕ) a := by sorry

theorem family_sum (xs : List pvParameter) (a s : ℕ) (J : ℝ) (hj : 0 ≤ J)
    (hh : ∀ y ∈ xs, ((U y).length:ℝ) ≤ (y.1:ℝ)*J)
    (hm : xs.map MainInstall.Ticket.pair = tensorCalls (max 1 s) a) :
    (childFee U xs:ℝ) ≤ 4*((a:ℝ)^2*J) := by sorry

theorem improve (hp : 0<p) (h : Rate p U Q)
    (hr : q+slope k ≤ x) (hc : (2-slope k)*(p/2) ≤ x) :
    Allow (splitAt k) U q x (multiple p Q) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The initial rate requires no previous length theorem. Segments of size one make all subsidiary calls empty. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

theorem empty (a : ℕ) : tensorCalls 1 a = [] := by sorry

theorem base_allow (U : ∀ y : pvParameter, Circuit (W y.1+B y)) (q x : ℝ) (hx : q+2 ≤ x) :
    Allow (fun _ => 1) U q x 0 := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Individual slot bounds for tokens recovered from the common library. The coarse finite installation price never enters these estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

variable {E : Source} {R : Polynomial ℕ}
open Polynomial (eval_mul eval_add eval_ofNat)
def account (Q P : Polynomial ℕ) :=
  90*Q + 30*P + SparseFees.fanPrice 1 10 growthRate

theorem account_eval (Q P R : Polynomial ℕ) (L : ℕ) :
    90*Q.eval L + 30*P.eval L ≤ (90*Q+30*P+R).eval L := by sorry

theorem sparse_le (Q P R : Polynomial ℕ) (L : ℕ) :
    R.eval L ≤ (90*Q+30*P+R).eval L := by sorry

theorem account_arith (z L : ℕ) (Q P : Polynomial ℕ) (x : ℝ) :
    30*(3*((z:ℝ)^2*(z:ℝ)^x)) * (Q.eval L:ℕ) + 30*charges x (P.eval L:ℕ) z ≤
      charges x ((90*Q+30*P+SparseFees.fanPrice 1 10 growthRate : Polynomial ℕ).eval L:ℕ) z := by sorry

theorem growth_bound : (HaarFinalParam.power PaddedPhysical.countPower:ℝ) ≤ growthRate := by sorry

attribute [local irreducible] growthRate ordinary wordLength charges
theorem dense_price (ht : Tariff F D 1 10 growthRate Q)
    (hi : Ticket.Installed E F D U S R) (h : Allow S U q x P)
    (hz : Digit.active 1 10 growthRate M d L z) :
    (wordLength (e:=E) 1 10 growthRate z:ℝ) ≤ charges x ((90*Q+30*P+SparseFees.fanPrice 1 10 growthRate : Polynomial ℕ).eval L:ℕ) (sizeCall z) := by sorry

theorem price_bank (hx : 0<x) (ht : Tariff F D 1 10 growthRate Q)
    (hi : Ticket.Installed E F D U S R) (h : Allow S U q x P) (L : ℕ) :
    RecursionNode.Weighted (MainPhysical.joinBank (stock (engine:=E)) L)
      (charges x ((90*Q+30*P+SparseFees.fanPrice 1 10 growthRate : Polynomial ℕ).eval L:ℕ)) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Live
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A linear bound on the number of wire indices used by the released gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open FourierSchur.Uniform (Instance params)
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (joinBank)
open RowCircuitGenerator (valid eps clock natural)
open Tree (degree multiplier)
open RecursionNode (charges Weighted)
open Substitution (budget adjusted selected release paid_selected costPower release_cost release_action)
open MainTensor.Live (Active canonical canonical_valid canonical_wires)
open ElementarySize (IsPolynomial const index)
variable {x : Instance} {K U P g e t r C c : ℕ} {V T : Machine}
variable {table : ℕ → ℕ → ℕ → Library} {z : ℝ}

def volumeRule (U P g i : ℕ) := 5+4*P*(2000*(i+2+U))^g

theorem volumeRule_poly (U P g : ℕ) : IsPolynomial (volumeRule U P g) := by sorry

theorem released (hx : valid x)
    (hf : Cost T (Substitution.selected T U x).2 (2*(P*clock U x^g)*x.1)) :
    ∃ b, Active (release (Substitution.selected T U) x) b ∧
      b+1 ≤ x.1*volumeRule U P g (Nat.clog 2 (2*x.1*x.2.2)) := by sorry

theorem selected_width (hi : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → Substitution.Selective.InstalledAt V table t L m)
    (hr : MainPhysical.Digital.row_program V T t K e) (hc : Splice.cheap C c) (h : 10≤c)
    (hx : valid x) :
    let P := 5185*multiplier C
    let U := budget K P
    ∃ b, Active (release (Substitution.selected T U) x) b ∧
      b+1 ≤ x.1*volumeRule U P (degree e c+2) (Nat.clog 2 (2*x.1*x.2.2)) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Repack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compact the very same printed list after bounding its support. This makes the family reusable at a later tensor stage. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open FourierSchur.Uniform (Instance params)
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (joinBank)
open RowCircuitGenerator (valid eps clock natural)
open Tree (degree multiplier)
open RecursionNode (charges Weighted)
open Substitution (budget adjusted selected release paid_selected costPower release_cost release_action)
open MainTensor.Live (Active canonical canonical_valid canonical_wires)
open ElementarySize (IsPolynomial const index)
variable {x : Instance} {K U P g e t r C c : ℕ} {V T : Machine}
variable {table : ℕ → ℕ → ℕ → Library} {z : ℝ}

open MainInstall.Recursive (Output Narrow Rate)

theorem compact (hi : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → Substitution.Selective.InstalledAt V table t L m)
    (hr : MainPhysical.Digital.row_program V T t K e) (hc : Splice.cheap C c) (h : 10≤c)
    (hz : 0≤z)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges z ((L:ℝ)^r))) :
    MainTensor.Live.Issued z := by sorry

theorem reuse (hi : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → Substitution.Selective.InstalledAt V table t L m)
    (hr : MainPhysical.Digital.row_program V T t K e) (hc : Splice.cheap C c) (h : 10≤c)
    (hz : 0<z)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges z ((L:ℝ)^r))) :
    ∃ (B : Instance → ℕ) (U : ∀ x, Circuit (SchurSlice.W x.1+B x)) (P Q : Polynomial ℕ),
      Narrow U P ∧ Rate z U Q := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Replace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One substitution yields both the four generated families and a reusable compact family. The auxiliary exponent is arbitrary and positive. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

def Outcome (x : ℝ) :=
  (∃ (B : pvParameter → ℕ) (U : ∀ y, Circuit (W y.1+B y)) (P Q : Polynomial ℕ),
    Narrow U P ∧ Rate x U Q) ∧ FourierSchur.Uniform.statement Main.data (2+x)

theorem amortize {E : Source} (G : Polynomial ℕ)
    (hp : ∀ L : ℕ, RecursionNode.Weighted (MainPhysical.joinBank (stock (engine:=E)) L)
        (charges x (G.eval L:ℕ))) :
    ∃ l r : ℕ, ∀ L : ℕ, 100≤L → l≤L^2 →
      RecursionNode.Weighted (MainPhysical.joinBank (stock (engine:=E)) (L^2))
        (charges x ((L:ℝ)^r)) := by sorry

theorem use_bank {E : Source} {R : Polynomial ℕ}
    (hx : 0<x) (ht : Tariff F D 1 10 growthRate Q)
    (hi : Ticket.Installed E F D U S R) (h : Allow S U q x P) :
    ∃ l r : ℕ, ∀ L : ℕ, 100≤L → l≤L^2 →
      RecursionNode.Weighted (MainPhysical.joinBank (stock (engine:=E)) (L^2))
        (charges x ((L:ℝ)^r)) := by sorry

theorem replace {R : Polynomial ℕ} (hx : 0<x) (hn : Narrow U R) (hs : Fast S)
    (hf : F.Compact D) (ht : Tariff F D 1 10 growthRate Q) (h : Allow S U q x P) :
    Outcome x := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Induction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finitely many substitutions suffice. Each step reduces the exponent by a constant chosen from the original gap, independently of the input and its requested accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

theorem dyadic_gap (h : q<x) : ∃ k : ℕ, q+slope k ≤ x := by sorry

theorem ascend (h : Rank.omega < 2+q) (hx : 0<x) (hs : q+slope k ≤ x) :
    Outcome x := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Theorem
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four families with a single pair of constants for each real exponent above omega. -/
set_option autoImplicit false
set_option maxHeartbeats 390000
noncomputable section
namespace FourierSchur.Main
open RecursiveCompiler.TensorLive (dyadic_gap ascend)

theorem theorem_1_1 : Theorem_1_1 := by sorry

end FourierSchur.Main

end
end

-- Recursive Compiler Tensor Consequences
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 1.1 including arbitrary real accuracies and the occupied-level array. -/
set_option autoImplicit false
noncomputable section
open FourierSchur.GateBounds FourierSchur.Tableaux FourierSchur.Recursion
namespace FourierSchur.Main

theorem paper_instances {τ : ℝ} (hτ : Rank.omega < τ) :
    GateTheorem data τ := by sorry

theorem paper_numerical_bounds
    {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d w : ℕ, ∀ ε : ℝ,
      2 ≤ n → 2 ≤ d → 1 ≤ w → 0 < ε → ε ≤ 1/10 →
        (full data n).both ((n:ℝ)^(9/8 + η) * (C * Real.log (2*n/ε)^c)) ε ∧
        (narrow data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (short data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (schur data n d).both (((n:ℝ)*bits d + weight (1/4+η) n d) *
          (C * Real.log (2*n/ε)^c)) ε := by sorry

theorem paper_fixed_dimension (d : ℕ) (hd : 2 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ,
      2 ≤ n → 0 < ε → ε ≤ 1/10 →
        (schur data n d).both ((n:ℝ) * (C * Real.log (2*n/ε)^c)) ε := by sorry

end FourierSchur.Main

namespace FourierSchur.MainNumerical
variable {η τ : ℝ}

theorem generated_width : Width := by sorry

theorem paper_generated (hη : 0<η) : Families η := by sorry

theorem paper_numerical_bounds (hη : 0<η) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      Printed (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0)
        (fun n _ => (n:ℝ)^(9/8+η)) C c ∧
      Printed (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
        (fun n d => (n:ℝ)*GateBounds.bits d + weight (1/4+η) n d) C c ∧
      ArrayPrinted (fun n d => (n:ℝ)*GateBounds.bits d+weight (1/4+η) n d) C c := by sorry

theorem paper_occupied_bounds (hτ : Rank.omega < τ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      ArrayPrinted (fun n d => (n:ℝ)*GateBounds.bits d+weight (τ-2) n d) C c := by sorry

end FourierSchur.MainNumerical

end
end
