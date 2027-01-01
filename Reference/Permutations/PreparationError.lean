import Reference.Permutations.RegisterInitialization
import Reference.AlphabetCircuits.GridRequestTM
import Reference.CollectiveSwaps.Paths
import Reference.Interactions.WindowMarks
import Reference.Uniformity.AlphabetSupport
import Reference.Recursion.PermutationCallsBill
import Reference.PulseCircuits.RegisterLoadingFrontTM
import Reference.CircuitPrimitives.PermutationNetworkPair

-- Permutation Preparation Init Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Norm control at the physical output of the concrete routing circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model NandCompiler
open InitLayout (Input Index)
open InitLaunch (Domain)
open InitPacking (Out addr)
open Tableaux (Word)
open FourierSchur.PermutationPreparation.Order (convert convert_in convert_out)
open RowHalvingPrint (pairBits enc state)
open scoped Classical Matrix
variable {M d r v N : ℕ}

def routeColumn (hm : 2≤M) (hd : 2≤d) :=
  column hd (convert hm hd).2 (convert_in hm hd) (convert_out hm hd)

theorem route_at (hm : 2≤M) (hd : 2≤d) (z : Index M) (x : Word z.1.val d) :
    routeColumn hm hd (addr ⟨z,x⟩) =
      run (convert hm hd).2 (ReachPad (convert_in hm hd) (ket (entry hd z x))) := by sorry

theorem route_input (hm : 2≤M) (hd : 2≤d) (a : Input M) :
    ∑ z, (InitCoherent.start M d *ᵥ a.val) z • routeColumn hm hd z =
      run (convert hm hd).2 (ReachPad (convert_in hm hd) (sample hd a)) := by sorry

theorem route_target (hm : 2≤M) (hd : 2≤d) (hr : r≤d) (a : Domain M r v) :
    ∑ z, (InitCoherent.target M d *ᵥ a.val.val) z • routeColumn hm hd z =
      ReachPad (convert_out hm hd) (state hd hr 1 a) := by sorry

theorem route_error (hm : 2≤M) (hd : M≤d) (hr : r≤d) (a : Domain M r v) :
    ‖run (convert hm (hm.trans hd)).2
          (ReachPad (convert_in hm (hm.trans hd)) (sample (hm.trans hd) a.val)) -
        ReachPad (convert_out hm (hm.trans hd)) (state (hm.trans hd) hr 1 a)‖ ≤
      4*(M:ℝ)/Real.sqrt d := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Pair TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Printing both halves of the reversible routing circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits
open RowHalvingPrint (pairBits pairBits_fast)
open InteractionLayerNext (Printed)
variable {f g : ℕ → ℕ}

theorem finish_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => finish (hn j) (hd j)) := by sorry

theorem recover_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => recover (hn j) (hd j)) := by sorry

theorem convert_printed (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Printed (fun j => convert (hn j) (hd j)) := by sorry

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The first physical circuit of Algorithm 5.3, driven by the same job key
as all subsequent rounds. All gates, including their dagger, have the TM
printer of Definition 2.1. The output error includes every collision. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model SmallUniform SmallEraseTM EffectiveLibraryBits
open InteractionLayerNext (Printed chain chain_printed)
open RowHalvingPrint (explicitJ state small_clog)
open RowHalvingScale (base)
open PermutationNetwork (job)
open RowRecursionPrice (tolerance)
open RecursiveCompiler (Maps)
open InitLaunch (Domain)
open InitSchedule (size precision fits)
variable {M d L r v A : ℕ} {f g : ℕ → ℕ}

def initializer (hm : 2≤M) (hd : 2≤d) : Σ n, Circuit n :=
  chain ⟨room M d d, prepare hm hd d⟩ (Order.convert hm hd)

theorem initializer_printed (hf : Fast f) (hg : Fast g)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Printed (fun j => initializer (hn j) (hd j)) := by sorry

theorem initializer_run (hm : 2≤M) (hd : M≤d) (hr : r≤d) (x : Domain M r v) :
    Maps (initializer hm (hm.trans hd)) (InitWires.src x.val)
      (state (hm.trans hd) hr 1 x) (5*(M:ℝ)/Real.sqrt d) := by sorry

theorem accuracy (hl : 2≤L) (hf : fits M (precision A L) d) :
    5*(M:ℝ)/Real.sqrt d ≤ tolerance A L := by sorry

def alphabet (L M r A : ℕ) := size (base L r) (explicitJ L M r A)

def circuit (M d : ℕ) := initializer (le_max_left 2 M) (le_max_left 2 d)

theorem circuit_eq (hm : 2≤M) (hd : 2≤d) : circuit M d = initializer hm hd := by sorry

def capacity (z : ℕ) := z.unpair.2.unpair.1
def dimension (z : ℕ) :=
  alphabet (Nat.clog 2 z.unpair.1.unpair.1) (capacity z)
    z.unpair.2.unpair.2.unpair.1 (Nat.clog 2 z.unpair.1.unpair.2)

theorem dimension_fast : Fast dimension := by sorry

def machine (z : ℕ) := circuit (capacity z) (dimension z)

theorem machine_printed : Printed machine := by sorry

theorem machine_job (L M r v A i : ℕ) :
    machine (job L M r v A i) = circuit M (alphabet L M r A) := by sorry

theorem big (L M A : ℕ) (hr : 0<r) : M≤alphabet L M r A := by sorry

theorem start (hm : 2≤M) (hr : 0<r) (hs : r≤M) (i : ℕ) (hl : 2≤L)
    (A : ℕ) (x : Domain M r v) :
    Maps (machine (job L M r v A i)) (InitWires.src x.val)
      (state (hm.trans (big L M A hr)) (hs.trans (big L M A hr)) 1 x) (tolerance A L) := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concrete charges for the permutation initializer. The common bound
uses the initial digit width, including the largest padded alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model SmallUniform
open SmallValid (bits)
open Order (head)
variable {M d b a c : ℕ}

def volume (M b : ℕ) := M*(b+1)^3

theorem volume_large (M b : ℕ) : M ≤ volume M b := by sorry

theorem repeat_bound (M : ℕ) (h : a ≤ c*(b+1)) : a*M ≤ c*volume M b := by sorry

theorem frame_bound (hm : 2≤M) (ht : head M ≤ b) : frameSize M ≤ 5*volume M b := by sorry

theorem data_bound (M : ℕ) (hw : bits d ≤ b) : dataSize M d ≤ volume M b := by sorry

theorem cut_bound (ht : head M ≤ b) (hw : bits d ≤ b) :
    pvCutFee M d * M ≤ 11*volume M b := by sorry

theorem crop_bound (hm : 2≤M) (ht : head M ≤ b) :
    pvCutFee M (M+1) * (M*4+1) ≤ 55*volume M b := by sorry

theorem sort_bound (hm : 2≤M) (ht : head M ≤ b) (ha : a≤b) (hc : c≤b) :
    stableCost M a c ≤ 75*volume M b := by sorry

theorem sizes (hm : 2≤M) (hd : 2≤d) (hb : d+M ≤ 2^b) :
    head M ≤ b ∧ bits d ≤ b ∧ bits (d+M) ≤ b ∧ SmallCycleControl.bits d ≤ b := by sorry

theorem insert_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    fillRoom M d ≤ 30*volume M b ∧ (insert hm hd).length ≤ 160*volume M b := by sorry

theorem digit_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    digitRoom M d d + (digits (by omega : 0<M) d d).length ≤ 50000000*volume M b := by sorry

theorem prepare_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    (prepare hm hd d).length + 6*room M d d ≤ 400000000*volume M b := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two classical maps used by the clean reversible conversion are
charged in full, including repeated subexpressions after pairing. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open Model SmallUniform SmallValid
open RowHalvingPrint (pairBits)
variable {n d b : ℕ}

abbrev cuts (n d : ℕ) := pvCutFee n d * n
abbrev frameFee (n : ℕ) := pvCutFee n (n+1)*(n*4+1)

theorem raise_count (hn : 2≤n) (hd : 2≤d) :
    (raise hn hd).count = cuts n (d+n) + frameFee n := by sorry

theorem lower_count (hn : 2≤n) (hd : 2≤d) :
    (lower hn hd).count = frameFee n + cuts n d := by sorry

theorem scatter_count (hn : 2≤n) (hd : 2≤d) :
    (forward hn hd).count = 2 + payloadFee n d := by sorry

theorem reconstruct_count (hn : 2≤n) (hd : 2≤d) :
    (backward hn hd).count = 2*keyFee n d + payloadFee n (n+1) + 2 := by sorry

theorem finish_count (hn : 2≤n) (hd : 2≤d) :
    (finish hn hd).count = 2*(2 + payloadFee n (d+n) + cuts n d) := by sorry

theorem recover_count (hn : 2≤n) (hd : 2≤d) :
    (recover hn hd).count =
      2*cuts n (d+n) + (2*keyFee n (d+n) + payloadFee n (n+1) + 2) := by sorry

theorem map_budget (hn : 2≤n) (hd : 2≤d) (hb : d+n≤2^b) :
    (send hn hd).count + (undo hn hd).count ≤ 600*volume n b := by sorry

theorem convert_budget (hn : 2≤n) (hd : 2≤d) (hb : d+n≤2^b) :
    (convert hn hd).2.length + 6*(convert hn hd).1 ≤ 12000*volume n b := by sorry

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Resource bound on the same circuit printed and run in the initializer. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model InteractionLayerNext PermutationNetwork
open RowHalvingPrint (initialWidth)
variable {M d L r v A b : ℕ}

theorem initializer_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    (initializer hm hd).2.length + 6*(initializer hm hd).1 ≤ 10^10*volume M b := by sorry

theorem machine_budget (hm : 2≤M) (hr : 0<r) (L v A i : ℕ) :
    let u := machine (job L M r v A i)
    u.2.length + 6*u.1 ≤ 10^10*M*(initialWidth L M r A+1)^3 := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Prepared
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Discharging the initializer premise of the ordered Algorithm 5.3
circuit, for direct calls as well as the two transposed calls. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PermutationPreparation
open RowHalvingScale (Input)
open RowHalvingPrint (initialWidth)
open RowRecursionPrice (tolerance)
open PermutationNetwork (job)
open PermutationCalls (Prepared)
open RecursiveCompiler (amount)
variable {L M r v : ℕ}

theorem tolerance_half (hl : 2≤L) (A : ℕ) :
    tolerance A L ≤ Real.exp (-(A:ℝ)*L)/2 := by sorry

theorem prepared (h : Input L M r v) (A i : ℕ) :
    Prepared (machine (job L M r v A i)) h A (Real.exp (-(A:ℝ)*L)/2) := by sorry

theorem amount_bound (h : Input L M r v) (A i : ℕ) :
    amount (machine (job L M r v A i)) ≤ 10^10*M*(initialWidth L M r A+1)^3 := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single natural-number exponent for all initializer calls. This also
covers the square leaf, where only r ≤ M is available. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.PermutationPreparation
open RowHalvingPrint (initialWidth initBits_eq)
open InitCapacity (factor)
open PermutationNetwork (job)
variable {M r L A : ℕ} {C : ℝ}

theorem initial_bits (hr : r≤M) (hM : (M:ℝ) ≤ Real.exp (C*L)) (hC : 0≤C)
    (hl : 16*(factor A C+1) ≤ (L:ℝ)) :
    10≤L ∧ initialWidth L M r A+1 ≤ L^2 := by sorry

theorem machine_rate (hm : 2≤M) (hr : 0<r) (hs : r≤M)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hC : 0≤C) (hl : 16*(factor A C+1) ≤ (L:ℝ))
    (v i : ℕ) :
    let u := machine (job L M r v A i)
    u.2.length + 6*u.1 ≤ M*(L^2)^8 := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Main Physical Network
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common physical library for arbitrary capacities. The union retains
both capacity arguments and a witness of actual membership. Its coarse
price serves to establish applicability of the bank interface. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open InteractionLayerNext (Installed)
open TransformReduction (Machine ready)
open scoped Classical
variable {V : Machine} {t K N M D G R S n g : ℕ} {δ : ℝ} {lib lib' : Library}

def access (V : Machine) (table : ℕ → ℕ → ℕ → Library) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N →
    (D:ℝ) ≤ Real.exp N →
    ∃ (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      Installed V (table M D N) N M D G ((M/D+1)^3 * R) δ

def joinBank (table : ℕ → ℕ → ℕ → Library) (N : ℕ) : Library :=
  fun n b F => ∃ M D : ℕ, 0 < M ∧ 1 ≤ D ∧ (M:ℝ) ≤ Real.exp N ∧
    (D:ℝ) ≤ Real.exp N ∧ table M D N n b F

def overhead (t N : ℕ) := (⌈Real.exp N⌉₊ + 1)^3 * N^t

theorem forward {c : Circuit n} {l : List ℕ} (h : Billed lib c g l)
    (hi : ∀ k b (f : Circuit k), lib k b f → lib' k b f) :
    Billed lib' c g l := by sorry

theorem joined (h : Installed V lib N M D G R δ)
    (hi : ∀ k b (f : Circuit k), lib k b f → lib' k b f) (hp : Priced lib' S) :
    Installed V lib' N M D G S δ := by sorry

variable {table : ℕ → ℕ → ℕ → Library}

theorem union_price (h : access V table t K) (hN : K ≤ N) :
    Priced (joinBank table N) (overhead t N) := by sorry

theorem ready_all (h : access V table t K) (hN : K ≤ N)
    {x : RowHalvingScale.Call} (hx : RowHalvingScale.Valid x.change.cap 1 N x) :
    ready V (joinBank table N) t N x := by sorry

end FourierSchur.MainPhysical

end
end
