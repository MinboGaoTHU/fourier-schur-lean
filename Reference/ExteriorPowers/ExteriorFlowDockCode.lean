import Reference.ExteriorPowers.ExteriorFlowDockActive
import Reference.ExteriorPowers.ExteriorFlowDenseMachine
import Reference.ExteriorPowers.ExteriorJoinVacAll
import Reference.PulseGeneration.EdgePhysical
import Reference.PulseCircuits.PrepareRoutes
import Reference.CollectiveSwaps.Outer
import Reference.ExteriorPowers.ExteriorFlowFixed
import Reference.AlphabetCircuits.ActiveKeysAmplitude
import Reference.PulseCircuits.WireRows
import Reference.ExteriorPowers.ExteriorTintOperationPrint
import Reference.Recursion.MarketDescent

-- Exterior Flow Dock Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exterior circuit with both the physical initialization and its
adjoint included. The wire count is independent of both time indices. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit Space Bits Layout clean dagger)
open Control (flat place)
open NandCompiler (join zeros)
open ShuffleLift (slot slot_run)
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Prepare (branched effort sampledKey)
open ExteriorJoin (issuedWidth lines data start_fit docked docked_error)
open ExteriorTint.Local (relative coordinate)
open ExteriorTint.Masked (shell room)
open HaarLoops (States)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.PulseAddress.Bank.All
open Program.Machine (groups rank device precision wires compile Accurate)
open HaarFinalParam (bits)
open PaddedPhysical (countPower SetZero blockHamiltonian block_self)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a : ℝ} {dual : Bool} {x K h q k l : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

def copies (B a : ℝ) (x : ℕ) := 2^((2*⌈B⌉₊+2*⌈a⌉₊+20)*L x)

def head (A C R B a : ℝ) (dual : Bool) (x : ℕ) :=
  width A C R B a dual x + (2*(32*precision B a x)+4)

def labels (a : ℝ) (x K : ℕ) :=
  effort (groups x K+rank x K) (library.length (L x) (d x) a)

def spare (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (x K q : ℕ) :=
  issuedWidth (2^groups x K) (rank x K) q +
    (head A C R B a dual x + device N B a x K)

def W (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (x K h q : ℕ) :=
  ExteriorJoin.data K (groups x K) (rank x K) + (h + spare N A C R B a dual x K q)

def coat (K j w h q s m : ℕ) (S : Circuit (s+room K j w+m+h)) :
    Circuit (span K j w h q s m) :=
  let P := stage K j w h q s m
  P ++ place (inside K j w h q s m) S ++ dagger P

def code (D : ∀ z, Circuit (N z)) (K h q : ℕ) (i : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (Q : Circuit (width A C R B a dual x)) :
    Circuit (W N A C R B a dual x K h q) :=
  coat K (groups x K) (rank x K) h q (head A C R B a dual x) (device N B a x K)
    (compile (B:=B) D K h i u Q)

theorem split_bits (x K : ℕ) : bits (L x) countPower (d x) = groups x K+rank x K := by sorry

theorem coat_error {j w p t m : ℕ} {δ : ℝ}
    (hq : 0 < q) (dual : Bool) (T : Haar.Design (2^j*2^w))
    {tags : Fin T.n → Bits h} (htags : Function.Injective tags)
    (c : PulseSlot.Variable.Frame j w K k) (f : PulseSlot.Variable.Frame j w K l) (ψ y : States k l (2^j) (2^w))
    (hn : ‖y‖ = ‖ψ‖) (S : Circuit (t+(2*p+4)+room K j w+m+h))
    (hs : ‖Model.run S (signal p t m dual T tags c f ψ) - signal p t m dual T tags c f y‖ ≤ δ*‖ψ‖) :
    let s := t+(2*p+4)
    let X := entry q s m dual T tags c f ψ
    let Y := entry q s m dual T tags c f y
    let U := coat K j w h q s m S
    ‖Model.run U X-Y‖ ≤ (δ+2*loss j w q)*‖ψ‖ ∧
    ‖Model.run (dagger U) Y-X‖ ≤ (δ+2*loss j w q)*‖ψ‖ := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Flow Dock Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both directions of the dense simulation, starting and ending on
the prepared frame and the retained design basis, all other bits zero. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 395000
set_option synthInstance.maxSize 1900
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit dagger)
open NandCompiler (zeros)
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Prepare (branched sampledKey)
open ExteriorTint.Local (Sector)
open HaarLoops (States)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.PulseAddress.Bank.All
open Program.Machine (groups rank device precision wires compile Accurate domain fits)
open HaarFinalParam (bits)
open PaddedPhysical (countPower SetZero blockHamiltonian)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a : ℝ} {dual : Bool} {x K k l : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

attribute [local irreducible] groups rank L d
theorem action_active (hL : 240 ≤ L x) (hd : 2^bits (L x) countPower (d x) ≤ K)
    (hk : (K:ℝ) ≤ Real.exp (a*L x))
    {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {Q : Circuit (width A C R B a dual x)}
    (hS : Accurate N K (labels a x K) B i u
      (compile (B:=B) D K (labels a x K) i u Q))
    (hc : k ≤ 2^groups x K * 2^rank x K * 2^rank x K)
    (hf : l ≤ 2^groups x K * 2^rank x K * 2^rank x K)
    (c : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (f : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
    (ψ : States k l (2^groups x K) (2^rank x K)) (hψ : SetZero ψ) :
    let q := copies B a x
    let X : States k l (2^groups x K) (2^rank x K) → Model.Space (W N A C R B a dual x K (labels a x K) q) := fun ξ => branched (split_bits x K) (domain x K) hL dual c f ξ a
      (zeros (spare N A C R B a dual x K q))
    let y := QueryPrecision.evolution (blockHamiltonian k l (2^groups x K*2^rank x K) dual)
      (2^groups x K*2^rank x K:ℕ) (angle i u) ψ
    let V := code (B:=B) D K (labels a x K) q i u Q
    ‖Model.run V (X ψ)-X y‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ ∧
    ‖Model.run (dagger V) (X y)-X ψ‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ := by sorry

theorem action (hL : 240 ≤ L x) (hd : 2^bits (L x) countPower (d x) ≤ K)
    (hk : (K:ℝ) ≤ Real.exp (a*L x))
    {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {Q : Circuit (width A C R B a dual x)}
    (hS : Accurate N K (labels a x K) B i u
      (compile (B:=B) D K (labels a x K) i u Q))
    (hc : k ≤ d x*d x) (hf : l ≤ d x*d x)
    (c : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (f : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
    (ψ : States k l (2^groups x K) (2^rank x K)) (hψ : SetZero ψ) :
    let q := copies B a x
    let X : States k l (2^groups x K) (2^rank x K) → Model.Space (W N A C R B a dual x K (labels a x K) q) := fun ξ => branched (split_bits x K) (domain x K) hL dual c f ξ a
      (zeros (spare N A C R B a dual x K q))
    let y := QueryPrecision.evolution (blockHamiltonian k l (2^groups x K*2^rank x K) dual)
      (2^groups x K*2^rank x K:ℕ) (angle i u) ψ
    let V := code (B:=B) D K (labels a x K) q i u Q
    ‖Model.run V (X ψ)-X y‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ ∧
    ‖Model.run (dagger V) (X y)-X ψ‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Flow Dock Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Vacuum preparation and its inverse cost only ordinary gates.
Both directions of the complete circuit retain the exact same swap
itinerary, including the clock precision at every invocation. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit Layout dagger dagger_cost)
open Control (place place_length)
open PulseSlot.Visit (dagger_embed)
open ExteriorTint.Local (reference_bill)
open ExteriorJoin (factor issuedWidth docked)
open OriginalAlphabet.PulseAddress.Bank.All
open Program.Machine (groups rank device precision wires compile Ledger domain fits)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
open QueryPhysical (Billed)
variable {A C R B a : ℝ} {dual : Bool} {x K h n m l e r : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

theorem sandwich_bill {lib : QueryPhysical.Library} {f : ℕ} {cs : List ℕ}
    (P : Circuit n) {S : Circuit n} (hs : Billed lib S f cs) :
    Billed lib (P ++ S ++ dagger P) (P.length+f+P.length) cs := by sorry

theorem sandwich (hL : 240 ≤ L x) {P S : Circuit n} (hp : P.length ≤ K*L x^r)
    (hs : Ledger D e K B a x S) :
    Ledger D (max e r+1) K B a x (P ++ S ++ dagger P) := by sorry

theorem embed {S : Circuit n} (E : Layout m n l) (hs : Ledger D e K B a x S) :
    Ledger D e K B a x (place E S) := by sorry

theorem vacuum_fee (hL : 240 ≤ L x) (hd : 2^bits (L x) countPower (d x) ≤ K)
    (hk : Nat.clog 2 K ≤ L x^2) (hq : factor B a ≤ L x) :
    issuedWidth (2^groups x K) (rank x K) (copies B a x) +
      (docked K (groups x K) (rank x K) (copies B a x)).length ≤ K*L x^16 := by sorry

theorem ledger (hL : 240 ≤ L x) (hd : 2^bits (L x) countPower (d x) ≤ K)
    (hk : Nat.clog 2 K ≤ L x^2) (hq : factor B a ≤ L x)
    {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {Q : Circuit (width A C R B a dual x)}
    (hs : Ledger D e K B a x (compile (B:=B) D K h i u Q)) :
    Ledger D (max e 16+1) K B a x (code (B:=B) D K h (copies B a x) i u Q) := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Tint Dock Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary tape generation for the physical vacuum and timed operation.
The dyadic precision is supplied by its exponent, avoiding any need
to expand the reciprocal accuracy on the binary input tape. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 2000
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit dagger)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open A2TM EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub)
open OriginalAlphabet.PulseAddress (small_width small_group slope)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.GridPrinter.Request (parse_fast)
open OriginalAlphabet.Hot.Actual (fast_length pair_nat)
open OriginalAlphabet.WalkPrinter (power_fast)
open ExteriorJoin (data issuedWidth docked)
open Program.Machine (groups rank precision precisionFactor alphabet device key)
open PulseSlot.Variable.Physical.Masked (total_fast)
open PulseSlot.Variable.Physical.Prepare (effort_fast)
open PaddedPhysical (countPower)
open HaarFinalParam (degree)
open TMAdjoint (uniform_append uniform_dagger)
variable {A C R B a : ℝ} {dual : Bool} {N X G K H : ℕ → ℕ}

theorem round_fast (B a : ℝ) {Y : ℕ → ℕ} (hy : Small Y) :
    Fast (fun z => 2^((2*⌈B⌉₊+2*⌈a⌉₊+20)*Y z)) := by sorry

theorem copies_fast (B a : ℝ) (hl : Small (fun z => L (X z))) :
    Fast (fun z => copies B a (X z)) := by sorry

theorem digit_sizes (hx : Fast X) (hk : Fast K) :
    Small (fun z => groups (X z) (K z)) ∧ Small (fun z => rank (X z) (K z)) := by sorry

theorem labels_fast (a : ℝ) (hx : Fast X) (hk : Fast K) :
    Fast (fun z => labels a (X z) (K z)) := by sorry

theorem head_fast (A C R B a : ℝ) (dual : Bool) (hx : Fast X) :
    Fast (fun z => head A C R B a dual (X z)) := by sorry

theorem device_fast (B a : ℝ) (hn : Fast N) (hx : Fast X) (hk : Fast K) :
    Fast (fun z => device N B a (X z) (K z)) := by sorry

def PrintedVacuum (X K G : ℕ → ℕ) :=
  let j := fun z => groups (X z) (K z)
  let w := fun z => rank (X z) (K z)
  let V := fun z => issuedWidth (2^j z) (w z) (G z)
  let D := fun z => ExteriorJoin.data (K z) (j z) (w z)
  Fast (fun z => D z + V z) ∧
    Uniform parameters (fun z => D z + V z) (fun z => docked (K z) (j z) (w z) (G z))

theorem PrintedVacuum.regular (hx : Fast X) (hk : Fast K) (hg : Fast G) :
    PrintedVacuum X K G := by sorry

theorem PrintedVacuum.binary (B a : ℝ) (hx : Fast X) (hk : Fast K) :
    PrintedVacuum X K (fun z => copies B a (X z)) := by sorry

theorem PrintedVacuum.issued (hv : PrintedVacuum X K G) (hx : Fast X) (hk : Fast K) :
    Fast (fun z => issuedWidth (2^groups (X z) (K z)) (rank (X z) (K z)) (G z)) := by sorry

theorem PrintedVacuum.spare (hv : PrintedVacuum X K G) (A C R B a : ℝ)
    (dual : Bool) (hn : Fast N) (hx : Fast X) (hk : Fast K) :
    Fast (fun z => spare N A C R B a dual (X z) (K z) (G z)) := by sorry

theorem spare_fast (A C R B a : ℝ) (dual : Bool) (hn : Fast N) (hx : Fast X)
    (hk : Fast K) (hg : Fast G) :
    Fast (fun z => spare N A C R B a dual (X z) (K z) (G z)) := by sorry

theorem spare_binary (A C R B a : ℝ) (dual : Bool) (hn : Fast N) (hx : Fast X)
    (hk : Fast K) :
    Fast (fun z => spare N A C R B a dual (X z) (K z) (copies B a (X z))) := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Main Swap Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual dense segment, with all finite indices recovered from
the binary request. Unused addresses are reduced modulo the real table sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model PulseGrid
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient cutoff budget supplyBits fanAccuracy)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Retained (printedIndex printed_weight weight)
open OriginalAlphabet.ActiveKeys (Stamp)
open OriginalAlphabet.RationalPair (library)
open ExteriorFlow
open ExteriorFlow.Program.Machine (groups rank domain outer_positive compile Accurate)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
open PulseCompact (defect)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete

variable {A a : ℝ} {r z : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

abbrev X (z : ℕ) := z.unpair.1
abbrev target (A : ℝ) (r : ℕ) := fanAccuracy A r + 4
abbrev bank (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) :=
  All.width (budget A r) 1 (fanAccuracy A r) (target A r) a b
abbrev Table (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) := ∀ x, Circuit (bank A r a b x)
abbrev steps (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) :=
  All.outer (fanAccuracy A r) a b

abbrev passes (a : ℝ) (z : ℕ) := OriginalAlphabet.RationalPair.library.length (height z) (ambient z) a
abbrev room (N : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (z : ℕ) :=
  Dock.spare N (budget A r) 1 (fanAccuracy A r) (target A r) a b (X z) (sites z)
    (Dock.copies (target A r) a (X z))

abbrev work (N : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (z : ℕ) :=
  Packet.space (sites z) (high z) (Query.Wire.low z) (passes a z) (room N A r a b z) +
    Packet.extent (sites z) (high z) (Query.Wire.low z)

theorem fit (N : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (z : ℕ) :
    dataWidth (sites z) (high z) (Query.Wire.low z) ≤ work N A r a b z := by sorry

theorem active (ha : 0 ≤ a) (z : ℕ) :
    0 < Prepare.seed (high z+Query.Wire.low z) (passes a z) := by sorry

def digit (A : ℝ) (r z t : ℕ) : Fin (supplyBits A r z+2) :=
  ⟨t % (supplyBits A r z+2),Nat.mod_lt _ (Nat.succ_pos _)⟩

def index (A : ℝ) (r z t : ℕ) : Fin (All.digits (budget A r) 1 (X z)) :=
  printedIndex (digit A r z t)

def order (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (z t : ℕ) :
    Fin (steps A r a b (X z)) :=
  ⟨t % steps A r a b (X z),Nat.mod_lt _ (outer_positive ..)⟩

def code (D : ∀ z, Circuit (N z)) (Q : Table A r a b) (z t u : ℕ) :
    Circuit (Packet.frameSize (height z) (ambient z) (sites z) (high z) (Query.Wire.low z) a
      (room N A r a b z)) :=
  Dock.code (B:=target A r) D (sites z) (Dock.labels a (X z) (sites z))
    (Dock.copies (target A r) a (X z))
    (index A r z t) (order A r a b z u) (Q (X z))

def body (D : ∀ z, Circuit (N z)) (ha : 0 ≤ a) (Q : Table A r a b) (z t u : ℕ) :
    Circuit (work N A r a b z) :=
  Packet.prepared (Query.Wire.sites_pos z) (active ha z) b (code D Q z t u)

def channel (D : ∀ z, Circuit (N z)) (ha : 0 ≤ a) (Q : Table A r a b) (z t : ℕ) :
    Circuit (dataWidth (sites z) (high z) (Query.Wire.low z) + work N A r a b z) :=
  extendCircuit (Nat.le_add_left ..)
    (Rows.rowList (cutoff z) (fit N A r a b z) (height z) (fanAccuracy A r) a b (body D ha Q z t))

theorem angle_eq (j : Fin (supplyBits A r z+2)) {u : ℕ}
    (hu : u < Rows.outer (height z) (fanAccuracy A r) a b) :
    All.angle (index A r z j.val) (order A r a b z u) =
      Rows.turn (height z) (fanAccuracy A r) a b
        (OriginalAlphabet.Retained.weight _ j * ((2^high z*2^Query.Wire.low z:ℕ):ℝ) / ambient z) u := by sorry

theorem shrink (R : ℝ) {L : ℕ} (hL : 240 ≤ L) :
    3*Real.exp (-(R+4)*L) ≤ Real.exp (-(R+1+1)*L) := by sorry

end FourierSchur.MainSwap.Dense

end
end

-- Exterior Flow Dock Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The precision and control ceilings may be raised without repricing
any gate.  Convert the integer bound on the alphabet to the actual
ratio in Proposition I.1. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit)
open QueryPhysical (Billed)
open MainSwap (library)
open MainSwap.Native (Account)
open Program.Machine (Ledger precision)
open OriginalAlphabet.PulseAddress.Bank.All (L d)
open HaarFinalParam (degree)
open PaddedPhysical (countPower)
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}
    {A B a : ℝ} {x K e n T r t u b : ℕ} {S : Circuit n}

theorem larger {f : ℕ} {cs : List ℕ} (ht : u ≤ T)
    (h : Billed (library D u 0) S f cs) : Billed (library D T r) S f cs := by sorry

theorem ratio (hL : 240 ≤ L x) (hd : 1 ≤ d x) (he : degree countPower + 1 ≤ t)
    (hb : d x*b ≤ 4*max (d x) K*(L x)^degree countPower) :
    (b:ℝ) ≤ max 1 ((K:ℝ)/d x)*((L x)^t:ℕ) := by sorry

theorem price_exact (hL : 240 ≤ L x) (hd : 1 ≤ d x) (ht : precision B a x ≤ T)
    (he : degree countPower + 1 ≤ t) (h : Ledger D e K B a x S) :
    Account D T r (fun b : ℕ => b = Program.Machine.alphabet x K ∧ (b:ℝ) ≤ max 1 ((K:ℝ)/d x)*((L x)^t:ℕ))
      (K*(L x)^e) S := by sorry

theorem price (hL : 240 ≤ L x) (hd : 1 ≤ d x) (ht : precision B a x ≤ T)
    (he : degree countPower + 1 ≤ t) (h : Ledger D e K B a x S) :
    Account D T r (fun b : ℕ => (b:ℝ) ≤ max 1 ((K:ℝ)/d x)*((L x)^t:ℕ))
      (K*(L x)^e) S := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Tint Dock Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary tape generation for the physical vacuum and timed operation.
The dyadic precision is supplied by its exponent, avoiding any need
to expand the reciprocal accuracy on the binary input tape. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 2000
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit dagger)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open A2TM EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub)
open OriginalAlphabet.PulseAddress (small_width small_group slope)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.GridPrinter.Request (parse_fast)
open OriginalAlphabet.Hot.Actual (fast_length pair_nat)
open OriginalAlphabet.WalkPrinter (power_fast)
open ExteriorJoin (data issuedWidth docked)
open Program.Machine (groups rank precision precisionFactor alphabet device key)
open PulseSlot.Variable.Physical.Masked (total_fast)
open PulseSlot.Variable.Physical.Prepare (effort_fast)
open PaddedPhysical (countPower)
open HaarFinalParam (degree)
open TMAdjoint (uniform_append uniform_dagger)
variable {A C R B a : ℝ} {dual : Bool} {N X G K H : ℕ → ℕ}

variable {D : ∀ z, Circuit (N z)}

theorem PrintedVacuum.print (hv : PrintedVacuum X K G)
    {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D)
    (hx : Fast X) (hk : Fast K) (hk₁ : ∀ z, 0 < K z) (hh : Fast H)
    {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hi : Fast (fun z => (I z).val)) (hu : Fast (fun z => (U z).val)) :
    let M := fun z => W N A C R B a dual (X z) (K z) (H z) (G z)
    let V := fun z => code (B:=B) D (K z) (H z) (G z) (I z) (U z) (Q (X z))
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun z => dagger (V z)) := by sorry

theorem print
    {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D)
    (hx : Fast X) (hk : Fast K) (hk₁ : ∀ z, 0 < K z) (hh : Fast H) (hb : Fast G)
    {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hi : Fast (fun z => (I z).val)) (hu : Fast (fun z => (U z).val)) :
    let M := fun z => W N A C R B a dual (X z) (K z) (H z) (G z)
    let V := fun z => code (B:=B) D (K z) (H z) (G z) (I z) (U z) (Q (X z))
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun z => dagger (V z)) := by sorry

theorem print_binary
    {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D)
    (hx : Fast X) (hk : Fast K) (hk₁ : ∀ z, 0 < K z) (hh : Fast H)
    {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hi : Fast (fun z => (I z).val)) (hu : Fast (fun z => (U z).val)) :
    let M := fun z => W N A C R B a dual (X z) (K z) (H z) (copies B a (X z))
    let V := fun z => code (B:=B) D (K z) (H z) (copies B a (X z)) (I z) (U z) (Q (X z))
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun z => dagger (V z)) := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Main Swap Dense Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common bank for all addresses, occupations and physical inputs.
Neither the bank nor its generator gets the active masks as parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model Model.Generation PulseGrid
open SmallEraseTM (parameters)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient cutoff budget supplyBits fanAccuracy)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet (bill designCoefficient)
open ExteriorFlow
open ExteriorFlow.Program.Machine (groups rank domain compile Accurate Ledger Oracle generated_oracle)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open scoped Classical

variable {A a : ℝ} {r z e : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

structure Zone (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) : Prop where
  power : (HaarFinalParam.power countPower:ℝ) ≤ a
  ready : evolutionReady a (OriginalAlphabet.PulseAddress.accuracy (target A r) a) (height z)
  positive : 1 ≤ ambient z
  dim : (ambient z:ℝ) ≤ Real.exp (a*height z)
  bound : (sites z:ℝ) ≤ Real.exp (a*height z)
  dense : 2^bits (height z) countPower (ambient z) ≤ sites z
  small : Nat.clog 2 (sites z) ≤ height z^2
  vacuum : ExteriorJoin.factor (target A r) a ≤ height z
  digits : designCoefficient a+1 ≤ height z
  turns : (2*bill (fanAccuracy A r) a)^2 ≤ height z
  full : PulseSlot.allSizes (budget A r) 1 ≤ height z
  size : 80*(a+1)+1 ≤ (height z:ℝ)
  seed : (Packet.seedFee a).eval 1 ≤ height z

theorem Zone.large (h : Zone A r a z) : 240 ≤ height z := by sorry

theorem Zone.nonneg (h : Zone A r a z) : 0 ≤ a := by sorry

def Window (D : ∀ z, Circuit (N z)) (e : ℕ) (Q : Table A r a b) (z : ℕ) :=
  ∀ t u : ℕ,
    let x := X z
    let h := Dock.labels a x (sites z)
    let i := index A r z t
    let v := order A r a b z u
    let S := compile (B:=target A r) D (sites z) h i v (Q x)
    Ledger D e (sites z) (target A r) a x S ∧
      Accurate N (sites z) h (target A r) i v S

theorem bank_exists (A : ℝ) (r : ℕ) (b : Bool)
    (ha : (power countPower:ℝ) ≤ a) (ht : 0 < target A r) (h : Oracle D) :
    ∃ (e : ℕ) (Q : Table A r a b), Uniform parameters (bank A r a b) Q ∧
      ∀ z, Zone A r a z → Window D e Q z := by sorry

theorem Window.ledger {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (t u : ℕ) : Ledger D (max e 16 + 1) (sites z) (target A r) a (X z) (code D Q z t u) := by sorry

end FourierSchur.MainSwap.Dense

end
end

-- Recursive Compiler Market Exact Trim
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Delete empty library occurrences, preserving the exact gate list and both resource bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CompactSwap.Trim
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (access joinBank)
open MainPhysical.Digital (row_printer row_program)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open PermutationNetwork (job)
open RecursionNodePrint (usable usable_iff)
variable {V T : Machine} {K s t e N L m d n M D : ℕ} {a : ℝ}

open RowExtension (Paid)
open RowHalvingScale (Bounded)
variable {u g P J F b c : ℕ} {δ : ℝ} {lib lib' : Library} {l : List ℕ} {z : Circuit n}

open Control

theorem preserve (h : ∀ n b U, lib n b U → U.length = 0 ∨ lib' n b U)
    (hb : Extended lib n b z) : z.length = 0 ∨ Extended lib' n b z := by sorry

theorem trim (h : ∀ n b U, lib n b U → U.length = 0 ∨ lib' n b U)
    (hb : Billed (Extended lib) z g l) :
    ∃ k, squares k ≤ squares l ∧ (∀ b ∈ k, b ∈ l) ∧ Billed (Extended lib') z g k := by sorry

theorem price (h : ∀ n b U, lib n b U → U.length = 0 ∨ lib' n b U)
    (hb : Paid lib z J F a) : Paid lib' z J F a := by sorry

end FourierSchur.RecursiveCompiler.CompactSwap.Trim

end
end

-- Recursive Compiler Market By Cap Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Only the active capacities up to the root need a bank. Every bank obeys the square constraint on the shape of its request. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

def InstalledAt (V : Machine) (table : ℕ → ℕ → ℕ → Library) (t L M : ℕ) :=
  ∀ D : ℕ, 0<M → 1≤D → M≤D^2 → (D:ℝ)≤Real.exp (L^2:ℕ) →
    ∃ G R δ, G≤(L^2)^t ∧ InteractionLayerNext.Installed V (joinBank table (L^2)) (L^2) M D G R δ

structure Context (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e L m d : ℕ) (α : ℝ) : Prop where
  printed : Printed T
  ordered : Ordered V T t K e
  loaded : ∀ {M}, M≤m → InstalledAt V table t L M
  large : 100≤L
  positive : 1≤d
  narrow : d≤m
  finite : m≤4^L
  bounded : (m:ℝ)≤Real.exp L
  accuracy : 0<α
  clock : Permutation.start K ⌈α⌉₊ 2 ≤ L

variable (env : Context V T table t K e L m d α)
include env

theorem area (hu : u≤m) (hw : w≤m) : ((u*w:ℕ):ℝ) ≤ Real.exp (2*L) := by sorry

theorem clocks : K≤L^2 ∧ (α+1)*L ≤ ((L^2:ℕ):ℝ) ∧
    840+5*2+(α+1)≤(L:ℝ) ∧ (m:ℝ)≤Real.exp (L^2:ℕ) := by sorry

theorem dimension (x : Input L M u s w) (h : M≤m) :
    ((s+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ) := by sorry

open Branch (raise_four height)

theorem bank (x : Input L M u s w) (h : M≤m) :
    ∃ G R θ, G ≤ (L^2)^t ∧ InteractionLayerNext.Installed V (joinBank table (L^2))
      (L^2) M (s+w) G R θ := by sorry

theorem ledger (x : Input L M u s w) (h : M≤m) (hw : w≤d) :
    Ledger.four T (joinBank table (L^2)) (M*(L^2)^e) (peak L m d e)
      (pack (L^2) L M u s w) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Listing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Chronological instruction sequences with offsets and direction, parameterized by a decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds)
abbrev Token := Bool × ℕ × ℕ × ℕ
abbrev Word := ℕ → Bool → List Token

def atom (i q : ℕ) : Word := fun o b => [(b,o,i,q)]
def concatenate (u v : Word) : Word :=
  fun o b => if b then v o b ++ u o b else u o b ++ v o b
def shift (p : ℕ) (u : Word) : Word := fun o b => u (o+p) b
def invert (u : Word) : Word := fun o b => u o (!b)

def Represents (T : Machine) (read : Token → List ℕ) (u : Word) (E : Cell) :=
  ∀ o b, Feeds T ((u o b).flatMap read) o (directed E b)

variable {read : Token → List ℕ} {u v : Word}

theorem Represents.chain (f : Represents T read u E) (g : Represents T read v F) :
    Represents T read (concatenate u v) (InteractionLayerNext.chain E F) := by sorry

theorem Represents.leave (f : Represents T read u E) (p : ℕ) :
    Represents T read (shift p u) (RecursiveCompiler.leave p E) := by sorry

theorem Represents.adjoint (f : Represents T read u E) :
    Represents T read (invert u) (undo E) := by sorry

theorem Represents.direction (f : Represents T read u E) (rev : Bool) :
    Represents T read (if rev then invert u else u) (directed E rev) := by sorry

theorem singleton {q : ℕ}
    (h : ∀ b o, Feeds T (read (b,o,i,q)) o (directed E b)) :
    Represents T read (atom i q) E := by sorry

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The total charge on direct children, with each repeated call counted. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open RecursionNode (fourierChildren requestList charges Weighted range_billed range_charge)
open RowExtension (Paid)
open QueryPhysical
variable {P g : ℕ} {p : ℝ}

theorem total_bound {s M : ℕ} {qs : List (ℕ × ℕ)}
    (h : ∀ x ∈ qs, (X x.1 x.2).2.length ≤ s*x.1)
    (hw : 2*(qs.map Prod.fst).sum ≤ M) :
    (qs.map (lengths X)).sum*2 ≤ s*M := by sorry

theorem made {U : Circuit n} {b v : ℕ} {H S Z : ℝ}
    (hc : Paid lib U (b+v) b H) (hp : 0≤p) (hz : 0≤Z)
    (hw : Weighted lib (charges p Z)) (hh : H ≤ S) :
    U.length ≤ b*(1+⌈S^p*Z⌉₊)+v := by sorry

theorem width_step {a w : ℕ} (hm : a≤m) (hw : w≤d) :
    peak L a w e ≤ peak L m d e := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end
