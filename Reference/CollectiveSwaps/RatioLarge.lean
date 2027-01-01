import Reference.HarmonicAnalysis.FockUnitaryFlow
import Reference.Fourier.BinaryTransform
import Reference.Synthesis.DenseLibrary
import Reference.QueryCircuits.QueryKeyBase
import Reference.Interactions.PhaseLogCalls
import Reference.TensorPowers.ControlledTransform
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.HarmonicAnalysis.HaarFinalTraceGroup
import Reference.HarmonicAnalysis.Oscillator
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.HarmonicAnalysis.PieriSpectrum
import Reference.Interactions.LedgerChosen
import Reference.Recursion.RecursionNodeBatch
import Reference.ExteriorPowers.ExteriorHaarOpen
import Reference.PulseGeneration.Flag
import Reference.Recursion.RecursionNodeTreeCost
import Reference.ExteriorPowers.ExteriorFlowFlags

-- Main Swap Ratio Large
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At a large ratio the cutoff contributes no extra letters.
The remaining dense request uses its true dyadic alphabet, with a
lower as well as upper estimate for the chosen group size. -/
set_option autoImplicit false
set_option maxHeartbeats 410000
noncomputable section
namespace FourierSchur.MainSwap.Ratio
open HaarFinalParam Moments
variable {K N D c e : ℕ}

theorem large (hn : 240 ≤ N) (hd : 1 ≤ D) (hk : K ≤ D^2)
    (h : D*N^(c+4+e) < K) :
    N^(c+4+e) < D ∧ bits N c D = Nat.clog 2 D ∧
    D ≤ 2^bits N c D ∧ 2^bits N c D ≤ 2*D ∧ 2^bits N c D < K ∧
    K ≤ 2^bits N c D * groupSize K (bits N c D) ∧
    2^bits N c D * groupSize K (bits N c D) ≤ 2*K ∧
    N^e < groupSize K (bits N c D) := by sorry

end FourierSchur.MainSwap.Ratio

end
end

-- Exterior Select Pins
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact wire injection for one word and one auxiliary bank. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.ExteriorDual.Select
open Model NandCompiler
open Control (place place_length)
open BinaryQFT (localLayout layout_active)
variable {s d a e n u : ℕ}

abbrev size (s d a e n : ℕ) := s+(d+d+a+(e+e))+n

def addr (s d a e : ℕ) (bankSide wordSide : Bool) (i : ℕ) :=
  if i < s then i else
  if i < s+e then s+(d+d+a)+(if bankSide then e else 0)+(i-s) else
  if i < s+e+d then s+(if wordSide then d else 0)+(i-(s+e)) else
  s+(d+d+a+(e+e))+(i-(s+e+d))

theorem addr_lt (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u)
    (hn : u-d ≤ n) (i : Fin (s+e+u)) : addr s d a e bankSide wordSide i.val < size s d a e n := by sorry

def pins (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u) (hn : u-d ≤ n) :
    Fin (s+e+u) ↪ Fin (size s d a e n) where
  toFun i := ⟨_,addr_lt s d a e n bankSide wordSide hu hn i⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    change addr s d a e bankSide wordSide i.val = addr s d a e bankSide wordSide j.val at he
    apply Fin.ext
    unfold addr at he
    split_ifs at he <;> omega

def route (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (F : Circuit (s+e+u)) :=
  place (localLayout (pins s d a e n bankSide wordSide hu hn)) F

theorem route_length (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (F : Circuit (s+e+u)) : (route s d a e n bankSide wordSide hu hn F).length = F.length := by sorry

def side (q : Bool) (x y : Bits d) := if q then y else x
def sideAddr (q : Bool) (j : Fin d) : Fin (d+d) :=
  if q then right _ _ j else left _ _ j

theorem side_read (q : Bool) (x y : Bits d) (j : Fin d) :
    join x y (sideAddr q j) = side q x y j := by sorry

theorem side_val (q : Bool) (j : Fin d) :
    (sideAddr q j).val = (if q then d else 0)+j.val := by sorry

def full (n : ℕ) (z : Bits s) (x y : Bits d) (scratch : Bits a) (f g : Bits e) :=
  join (join z (join (join (join x y) scratch) (join f g))) (zeros n)

theorem pin_clock (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n) (j : Fin s) :
    pins s d a e n B H hu hn (left _ _ (left _ _ j)) =
      left _ _ (left _ _ j) := by sorry

theorem pin_bank (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n) (j : Fin e) :
    pins s d a e n B H hu hn (left _ _ (right _ _ j)) =
      left _ _ (right _ _ (right _ _ (sideAddr B j))) := by sorry

theorem pin_word (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n) (j : Fin d) :
    pins s d a e n B H hu hn (right _ _ (Fin.castLE hu j)) =
      left _ _ (right _ _ (left _ _ (left _ _ (sideAddr H j)))) := by sorry

theorem pin_work (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n) (j : Fin u) (hj : d ≤ j.val) :
    pins s d a e n B H hu hn (right _ _ j) =
      right _ _ ⟨j.val-d,by omega⟩ := by sorry

def padded (_h : d ≤ u) (x : Bits d) : Bits u :=
  fun i => if hi : i.val < d then x ⟨i,hi⟩ else false

theorem pins_read (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (z : Bits s) (x y : Bits d) (scratch : Bits a) (f g : Bits e) :
    full n z x y scratch f g ∘ pins s d a e n B H hu hn =
      join (join z (side B f g)) (padded hu (side H x y)) := by sorry

end FourierSchur.ExteriorDual.Select

end
end

-- Exterior Join Vac Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The dyadic denominator for an alternating bank. Only its binary
length, and never the full denominator, is needed by the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section
namespace FourierSchur.ExteriorJoin

def factor (B a : ℝ) := 2*⌈B⌉₊ + 2*⌈a⌉₊ + 20

def accuracy (B a : ℝ) (L : ℕ) := 2^(factor B a * L)

theorem accuracy_pos (B a : ℝ) (L : ℕ) : 0 < accuracy B a L := by sorry

theorem bits_dyadic (u : ℕ) : SmallCycleControl.bits (2^u) = u+1 := by sorry

theorem dyadic_error (B a : ℝ) {L K n : ℕ} (hL : 1 ≤ L) (hc : n ≤ 2*K)
    (hk : (K:ℝ) ≤ Real.exp (a*L)) :
    (n:ℝ)*(1/(accuracy B a L:ℝ)) ≤ Real.exp (-B*L) := by sorry

theorem dyadic_bound {B a : ℝ} {g w L K : ℕ}
    (hL : 240 ≤ L) (hq : factor B a ≤ L) (hw : w ≤ L^2) (hc : g*(2^w)^2 ≤ 2*K) :
    81000200*g*(2^w)^2*((w+1)^5+(w+SmallCycleControl.bits (accuracy B a L)+1)^2)
      ≤ K*L^16 := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Wide Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An independent factor multiplies ancillary width alone. A primitive
of size a^p may need a^ceil(p) wires, even though the logical slot
has size O(a² polylog). The ordinary count and dimension bill stay
independent of this factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
variable {P : ℕ} {X Y : Type} {n m k B C F G R : ℕ} {H J δ ε : ℝ} {lib : QueryPhysical.Library}
    {x : X → Space n} {y : X → Space m} {z : X → Space k}

def Paid (P : ℕ) (lib : QueryPhysical.Library) (x : X → Space n) (y : X → Space m)
    (B F : ℕ) (H δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, N ≤ n+B*(P+1) ∧ N ≤ m+B*(P+1) ∧
    ∃ c : Circuit N, ∃ g ≤ B, ∃ l : List ℕ, squares l ≤ F ∧
    (∀ b ∈ l, (b:ℝ) ≤ H) ∧ Billed (Extended lib) c g l ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

theorem Paid.ordinary (h : Close x y B δ) : Paid P lib x y B 0 H δ := by sorry

theorem Paid.reindex (h : Paid P lib x y B F H δ) (f : Y → X) :
    Paid P lib (fun i => x (f i)) (fun i => y (f i)) B F H δ := by sorry

theorem Paid.mono (h : Paid P lib x y B F H δ) (hb : B ≤ C) (hf : F ≤ G)
    (hm : H ≤ J) (hδ : δ ≤ ε) : Paid P lib x y C G J ε := by sorry

theorem Paid.symm (h : Paid P lib x y B F H δ) : Paid P lib y x B F H δ := by sorry

theorem Paid.trans (h : Paid P lib x y B F H δ) (h' : Paid P lib y z C G H ε) :
    Paid P lib x z (B+C) (F+G) H (δ+ε) := by sorry

open QuerySegmentsConjugate (bar clean_bar run_bar bar_sub bar_norm bar_twice)
open InteractionLayerPrice (pad_bar)

theorem Paid.conjugated {u : X → Space n} {v : X → Space m} (h : Paid P lib u v B F H δ) :
    Paid P lib (fun x => bar (u x)) (fun x => bar (v x)) B F H δ := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conjugation and adjoint take place in the same enlarged bank. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ComplexConjugate
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerShare QuerySegmentsConjugate
open QueryCapacityPack (bar_ket bar_sum)
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerLedger
open ShuffleLift (slot slot_block)
open PhaseLogCalls (Query)
open TwoGroupsCoherent (family)

variable {P : ℕ} {X : Type} {M d n m t B F : ℕ} {H δ : ℝ} {lib : Library}

theorem reflect_wide (hd : 1 ≤ d) (b : Bool) (a : X → ℂ) (x y : FullFamily M d X)
    (h : Paid P lib (wave hd (reflect b a) (fun k i => mirror b (x k i)))
      (wave hd (reflect b a) (fun k i => mirror b (y k i))) B F H δ) :
    Paid P lib (wave hd a x) (wave hd a y) B F H δ := by sorry

variable [Nonempty (Fin d)]

theorem orient (hd : 1 ≤ d) (q : Query) (a : X → ℂ) (x : FullFamily M d X)
    (h : Paid P lib (wave hd (reflect q.conjugate a) (before q x))
      (wave hd (reflect q.conjugate a) (fun k i =>
        op k.val.val d (family k.val.val d q.parameter) (before q x k i))) B F H δ) :
    Paid P lib (wave hd a x) (wave hd a (action q x)) B F H δ := by sorry

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open InteractionLayerShare
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerLedger
open PhaseLogCalls (Query Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open TwoGroupsCoherent (family)
open InteractionLayerLength (UnitInput part part_width)

variable {P : ℕ} {X : Type} {M d w B F L r D : ℕ} {H δ h : ℝ} {lib : Library}
  [Nonempty (Fin d)]

def Forward (P : ℕ) (lib : Library) (M d w L r D B F : ℕ) (H δ : ℝ) (hd : 1 ≤ d) (X : Type)
    [Nonempty (Fin d)] :=
  ∀ t : ℝ, (-1 ≤ t ∧ t ≤ 0 ∧ D * |t| ≤ (L:ℝ)^r) →
    ∀ (x : FullFamily M d X) (a : X → ℂ),
    (∀ k i, QueryNarrow.Supported w (x k i)) → (∀ i, ‖wave hd a x i‖ ≤ 1) →
    Paid P lib (wave hd a x)
      (wave hd a (fun k i => op k.val.val d (family k.val.val d t) (x k i))) B F H δ

theorem program_paid (hd : 2 ≤ d)
    (hc : Forward P lib M d w L r D B F H δ (by omega) X)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) (l : List Query)
    (hl : Inside (-1) l) (x : FullFamily M d X) (a : X → ℂ)
    (hr : Admissible h w l x) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1) :
    Paid P lib (wave (by omega : 1 ≤ d) a x)
      (wave (by omega : 1 ≤ d) a (output (l.map (scale (-h))) x))
      (l.length*B) (l.length*F) H (l.length*δ) := by sorry

theorem script {n p : ℕ} (hd : 2 ≤ d)
    (hc : Forward P lib M d w L r D B F H δ (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid P lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*B) ((program n p (-1)).length*F) H
      ((program n p (-1)).length*δ) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Bundle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical error at one time address, with the exact joint
cutoff. Norms are taken after summing all coherent seed branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open FockUnitary HaarDynamics
open scoped Classical InnerProductSpace
variable {n h : ℕ}

open Model (Circuit Bits Space Layout)
open Control (place)
open ShuffleLift (slot slot_block slot_run)
open HaarTail (Flag)

section Payload
variable {E : Type} [NormedAddCommGroup E]
    {m b : ℕ}

def bundle (e : Layout m b h) (tags : Fin n → Bits h)
    (f : E → Space b) (x : Multi (Fin n) E) : Space m :=
  ∑ i, slot e (tags i) (f (x i))

theorem tagged_energy (e : Layout m b h) (tags : Fin n → Bits h)
    (ht : Function.Injective tags) (v : Fin n → Space b) :
    ‖∑ i, slot e (tags i) (v i)‖^2 = ∑ i, ‖v i‖^2 := by sorry

theorem bundle_distance (e : Layout m b h) (tags : Fin n → Bits h)
    (ht : Function.Injective tags) (f : E → Space b)
    (hf : ∀ v w, ‖f v - f w‖ ≤ ‖v-w‖) (x y : Multi (Fin n) E) :
    ‖bundle e tags f x - bundle e tags f y‖ ≤ ‖x-y‖ := by sorry

theorem bundle_operation (e : Layout m b h) (tags : Fin n → Bits h)
    (ht : Function.Injective tags) (f : E → Space b)
    (U : Circuit b) (x y : Multi (Fin n) E) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i, ‖Model.run U (f (x i)) - f (y i)‖ ≤ ε*‖x i‖) :
    ‖Model.run (place e U) (bundle e tags f x) - bundle e tags f y‖ ≤ ε*‖x‖ := by sorry

variable [InnerProductSpace ℂ E]

theorem smooth_step (e : Layout m b h) (tags : Fin n → Bits h)
    (ht : Function.Injective tags) (f : E → Space b)
    (hf : ∀ v w, ‖f v - f w‖ ≤ ‖v-w‖)
    (U : Circuit b) (x : Multi (Fin n) E)
    (Q : Module.End ℂ E) (hQ : Flag Q)
    (T : Module.End ℂ (Multi (Fin n) E)) (hT : ∀ v, ‖T v‖ = ‖v‖)
    {ε : ℝ} (hε : 0 ≤ ε) (hX : ‖x‖ ≤ 1)
    (hs : ∀ i, ‖Model.run U (f (x i - Q (x i))) -
      f (T (x - diag (Fin n) Q x) i)‖ ≤ ε*‖x i-Q (x i)‖) :
    ‖Model.run (place e U) (bundle e tags f x) - bundle e tags f (T x)‖ ≤
      ε + 2*‖diag (Fin n) Q x‖ := by sorry

end Payload
end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Slice Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Project a row functional onto words with a fixed number of letters different from i. Changing one such letter to i gives an exact recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1400
noncomputable section

namespace FourierSchur.ExteriorSlice
open Tableaux WordCasimir SiteWidth SiteRestriction Collective Finset
open scoped Classical Matrix
variable {k d n b : ℕ}

def misses (x : Word k d) (i : Fin d) := (univ.filter fun a => x a ≠ i).card

theorem misses_bound (x : Word k d) (i : Fin d) : misses x i ≤ k := by sorry

theorem misses_edit (x : Word k d) (i : Fin d) (a : Fin k) (h : x a ≠ i) :
    misses (Function.update x a i) i + 1 = misses x i := by sorry

def part (k : ℕ) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) : V k d →ₗ[ℂ] ℂ where
  toFun v := ∑ x, if misses x i = n then (∏ a, z (x a)) * vec k d v x else 0
  map_add' u v := by simp only [← Finset.sum_filter,map_add,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c u := by
    simp only [← Finset.sum_filter,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem part_ket (x : Word k d) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) :
    part k i z n (ket x) = if misses x i = n then ∏ a, z (x a) else 0 := by sorry

theorem edit_product (x : Word k d) (a : Fin k) (i : Fin d) (z : Fin d → ℂ) :
    z (x a) * (∏ b, z (Function.update x a i b)) = z i * ∏ b, z (x b) := by sorry

theorem part_site (x : Word k d) (a : Fin k) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) :
    (∑ j, if j ≠ i then z j * part k i z n (site a i j (ket x)) else 0) =
      if x a ≠ i then z i * part k i z (n+1) (ket x) else 0 := by sorry

theorem part_eq (x : Word k d) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) :
    (∑ j, if j ≠ i then z j * part k i z n (E k i j (ket x)) else 0) =
      (↑(n+1:ℕ):ℂ) * (z i * part k i z (n+1) (ket x)) := by sorry

theorem part_step (v : V k d) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) :
    (∑ j, if j ≠ i then z j * part k i z n (E k i j v) else 0) =
      (↑(n+1:ℕ):ℂ) * (z i * part k i z (n+1) v) := by sorry

theorem decompose (v : V k d) (i : Fin d) (z : Fin d → ℂ) :
    (∑ n ∈ range (k+1), part k i z n v) = probe (fun _ => z) v := by sorry

variable {U : Submodule ℂ (V k d)} (s : Finset (Fin k))
theorem local_vanish (F : V s.card d →ₗ[ℂ] ℂ)
    (hU : ∀ i j, ∀ u ∈ U, E k i j u ∈ U)
    (h : ∀ u ∈ U, ∀ z, F (subword s u z) = 0)
    (v : V k d) (hv : v ∈ U) (x : Outside s d) (i j : Fin d) :
    F (E s.card i j (subword s v x)) = 0 := by sorry

theorem part_top (hw : b < s.card)
    (hs : ∀ v ∈ U, ∀ (y : Word k d) (i : Fin d), b < count y i → vec k d v y = 0)
    (i : Fin d) (z : Fin d → ℂ)
    (v : V k d) (hv : v ∈ U) (x : Outside s d) :
    part s.card i z 0 (subword s v x) = 0 := by sorry

theorem all_parts (hw : b < s.card)
    (hU : ∀ i j, ∀ u ∈ U, E k i j u ∈ U)
    (hs : ∀ v ∈ U, ∀ (y : Word k d) (i : Fin d), b < count y i → vec k d v y = 0)
    (i : Fin d) (z : Fin d → ℂ) (hi : z i ≠ 0) (n : ℕ) :
    ∀ v ∈ U, ∀ x, part s.card i z n (subword s v x) = 0 := by sorry

theorem one_row (s : Finset (Fin k)) (A : HighestWeight.Mat d)
    (y : Word k d) (i : Fin d) (hy : ∀ a ∈ s, y a = i) (u : V s.card d) :
    SlotBlocks.tensor s.card A (vec s.card d u) (wordEquiv s y).2 =
      probe (fun _ => A i) u := by sorry

theorem stable_width {U : Submodule ℂ (V k d)}
    (hU : ∀ i j, ∀ u ∈ U, E k i j u ∈ U)
    (hs : ∀ v ∈ U, ∀ (y : Word k d) (i : Fin d), b < count y i → vec k d v y = 0)
    (v : V k d) (hv : v ∈ U) : Width b v := by sorry

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

theorem null_eigen {P A : Module.End ℂ X} (hc : Commute P A)
    (hA : ∀ y : X, P y = 0 → ‖A y‖ ≤ (b:ℝ)*‖y‖)
    (F : X →ₗ[ℂ] ℂ) (hf : ∀ y, F (A y) = (n:ℂ)*F y)
    (hn : b < n) (x : X) (hx : P x = 0) : F x = 0 := by sorry

theorem observe_width {P : Module.End ℂ X} {A : Fin d → Fin d → Module.End ℂ X}
    (hc : ∀ i j, Commute P (A i j))
    (hA : ∀ i y, P y = 0 → ‖A i i y‖ ≤ (b:ℝ)*‖y‖)
    (T : X →ₗ[ℂ] V k d) (hT : ∀ i j y, T (A i j y) = E k i j (T y))
    (x : X) (hx : P x = 0) : T x ∈ TransportWords.filtration k d b 0 := by sorry

end FourierSchur.ExteriorSlice
end

end

-- Main Swap Printing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reindexing arbitrary binary gate printers with a positive-width fallback. -/
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits SmallUniform A2TM
open SmallEraseTM (parameters)

variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

def ensure (w : ℕ → ℕ) (z : ℕ) :=
  if w z = 0 then Nat.pair 1 1 else z

theorem ensure_fast (h : Fast w) : Fast (ensure w) := by sorry

theorem ensure_print (h : Fast w) (hw : 1 ≤ w (Nat.pair 1 1))
    (hf : Generation.Uniform parameters w D) :
    let W := fun i => w (ensure w i)
    let F := fun i => D (ensure w i)
    Fast W ∧ (∀ i, 1 ≤ W i) ∧ Generation.Uniform parameters W F ∧
      Generation.Uniform parameters W (fun z => dagger (F z)) := by sorry

def cubeKey (L a : ℕ) := Nat.pair a (L^3)

theorem cubeKey_fast {α : Type} [Data α] {l a : α → ℕ} (hl : Fast l) (ha : Fast a) :
    Fast (fun i => cubeKey (l i) (a i)) := by sorry

theorem cube_uniform {l b : ℕ → ℕ} (hl : Fast l) (hb : Fast b)
    (hw : Fast w) (hf : Generation.Uniform parameters w D) :
    Fast (fun i => w (cubeKey (l i) (b i))) ∧
    Generation.Uniform parameters (fun i => w (cubeKey (l i) (b i)))
      (fun i => D (cubeKey (l i) (b i))) ∧
    Generation.Uniform parameters (fun i => w (cubeKey (l i) (b i)))
      (fun i => dagger (D (cubeKey (l i) (b i)))) := by sorry

end FourierSchur.MainSwap

end
end

-- Exterior Tint Parity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Alternation across all r copies in every group. The sign of a
simultaneous permutation is the product of the copy signs. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register)
open Finset (sum_congr)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

def siteMap (σ : Order Γ r) : Equiv.Perm (Slot Γ r) where
  toFun z := (z.1,(σ z.1).symm z.2)
  invFun z := (z.1,σ z.1 z.2)
  left_inv z := by simp
  right_inv z := by simp

def reindex (σ : Order Γ r) (z : ExteriorPulse.Register Unit Γ r) :
    ExteriorPulse.Register Unit Γ r := (z.1,z.2 ∘ siteMap σ)

def parity (σ : Order Γ r) := ∏ i, sgn (σ i)

theorem filled_map (σ τ : Order Γ r) :
    reindex σ ((),fill τ) = ((),fill (τ*σ⁻¹)) := by sorry

theorem reindex_inj (σ : Order Γ r) : Function.Injective (reindex σ) := by sorry

theorem weight_parity (σ τ : Order Γ r) :
    weight (τ*σ⁻¹) = parity σ * weight τ := by sorry

theorem vacuum_parity (σ : Order Γ r) (z : ExteriorPulse.Register Unit Γ r) :
    ExteriorPulse.vacuum Γ r () (reindex σ z) = parity σ * ExteriorPulse.vacuum Γ r () z := by sorry

def Alternating (v : W k l g r) :=
  ∀ (σ : Order (Bool × Fin g) r) (z : Register g r), v (reindex σ z) = parity σ • v z

theorem initial_alternating (ψ : States k l g r) : Alternating (initial ψ) := by sorry

theorem seed_alternating (d : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (z : Fin D.n) : Alternating (ExteriorHaar.seed d D ψ z) := by sorry

theorem reindex_change (σ : Order Γ r) (z : ExteriorPulse.Register Unit Γ r)
    (s : Slot Γ r) (i : Row r) :
    reindex σ (z.1,Function.update z.2 (siteMap σ s) i) =
      ((reindex σ z).1,Function.update (reindex σ z).2 s i) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Loop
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
open PaddedPhysical (countPower smallPower repetitions)
variable {L : ℕ} {a A : ℝ}

theorem half_bound {x z : ℝ} (hx : |x| ≤ z) : |x/2| ≤ z := by sorry

theorem loop_error (hL : 240 ≤ L)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4+1))^2 ≤ L) :
    ((4*repetitions L A a:ℕ):ℝ) * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

theorem loop_count (hL : 240 ≤ L) (A a : ℝ) (dual : Bool) (y : ℝ) :
    (4*repetitions L A a) * (PaddedPhysical.schedule L dual y).length ≤
      L^(countPower+4+smallPower (A+1) (a+1)*4+countPower+1) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Literal one-word and repeated gate lists. Hybrids compare with
the ideal vector at each prefix, so no promise is imposed on errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model (Circuit Space append_cost)
open PaddedPhysical (iterate_bound)
variable {m s : ℕ} {ε : ℝ}

def gates (V : ℕ → Circuit m) (t : ℕ) : Circuit m := (List.range t).flatMap V
def batch (V : ℕ → Circuit m) (t h : ℕ) := (List.replicate h (gates V t)).flatten

theorem gates_succ (V : ℕ → Circuit m) (t : ℕ) :
    gates V (t+1) = gates V t ++ V t := by sorry

theorem batch_succ (V : ℕ → Circuit m) (t h : ℕ) :
    batch V t (h+1) = batch V t h ++ gates V t := by sorry

theorem single_error {E : Type} (V : ℕ → Circuit m) (S : E → Space m)
    (x : ℕ → E) (t : ℕ)
    (he : ∀ i < t, ‖Model.run (V i) (S (x i))-S (x (i+1))‖ ≤ ε) :
    ‖Model.run (gates V t) (S (x 0))-S (x t)‖ ≤ (t:ℝ)*ε := by sorry

theorem batch_power (V : ℕ → Circuit m) (t h : ℕ) (x : Space m) :
    Model.run (batch V t h) x =
      ((Model.run (gates V t)).toLinearEquiv.toLinearMap^h) x := by sorry

theorem batch_bound {E : Type} (V : ℕ → Circuit m) (S : E → Space m)
    (P : E → Prop) (f : E → E) (t h : ℕ)
    (hf : ∀ y, P y → P (f y)) (x : E) (hx : P x)
    (he : ∀ y, P y → ‖Model.run (gates V t) (S y)-S (f y)‖ ≤ ε) :
    ‖Model.run (batch V t h) (S x)-S (f^[h] x)‖ ≤ (h:ℝ)*ε := by sorry

theorem gates_length (V : ℕ → Circuit m) (t : ℕ)
    (hV : ∀ i < t, (V i).length ≤ s) : (gates V t).length ≤ t*s := by sorry

theorem batch_length (V : ℕ → Circuit m) (t h : ℕ)
    (hV : ∀ i < t, (V i).length ≤ s) : (batch V t h).length ≤ h*t*s := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Timing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Digital timing errors are charged on the actual trajectory of the
seed register. The derivative bound is the length-one observable of
the moment theorem. -/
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

open FourierSchur.Pulse (reverseWord)
open PaddedPhysical (prefix_budget)

section Rotation
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : I → Module.End ℂ E} (F : Duhamel.Flow X)

theorem motion_error (j : I) (s t : ℝ) (v : E) :
    ‖F.P j s v - F.P j t v‖ ≤ |s-t| * ‖X j v‖ := by sorry

theorem reverse_inverse (w : FourierSchur.Pulse.Word I) :
    reverseWord (reverseWord w) = w := by sorry

end Rotation

theorem prefix_timing (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (x : Total k l g r n)
    (hL : 240 ≤ L) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹)
    (hm : DuhamelRemainder.Moment (E:=Total k l g r n) (grid k l r n hg dual) L
      (L^countPower) (((L:ℝ)^(degree countPower))⁻¹)
      (Real.exp ((4*a)*L)) ((L:ℝ)^(degree countPower)) σ x)
    (i : ℕ) (q : PulseChoice) (s t : ℝ) :
    let F := grid k l r n hg dual
    let z := Duhamel.evolve (E:=Total k l g r n) F ((PaddedPhysical.schedule L dual y).take i) σ x
    ‖F.P q s z - F.P q t z‖ ≤ |s-t| * (Real.exp ((4*a)*L) * (L:ℝ)^(degree countPower)) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end
