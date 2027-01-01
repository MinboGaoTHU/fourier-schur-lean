import FourierSchur.Recursion.MarketFrontier
import FourierSchur.Recursion.MarketByCapRotor
import FourierSchur.Recursion.MarketByCapInduct

-- Recursive Compiler Market Size
section

/-! Output-sensitive polynomial size for every prefix of the expansion sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

theorem prefix_mass (T : Machine) (h : Range R L m d j A) (p : Limit R B)
    (ho : Allows B C j o) (b : Bool) (k : ℕ) :
    mass (sweep (step L) k [task m d j A o b]) ≤
      capSize B C + price B C j * workLeft T L (j+1) [task m d j A o b] := by
  induction j generalizing m d A o b k with
  | zero =>
    apply le_trans _ (Nat.le_add_right ..)
    cases k with
    | zero => exact input_mass h p (show size o≤C by unfold Allows at ho;omega) b
    | succ k => exact cheap h p ho (.inl rfl) b k
  | succ j ih =>
    cases k with
    | zero =>
      exact (input_mass h p (show size o≤C by unfold Allows at ho;omega) b).trans (Nat.le_add_right ..)
    | succ k =>
      by_cases e : m≤(L^5)^4
      · exact (cheap h p ho (.inr e) b k).trans (Nat.le_add_right ..)
      have hb := lt_of_not_ge e
      have a := allocation h p ho b
      have nonzero : 1≤workLeft T L (j+1+1) [task m d (j+1) A o b] := by
        rw [exact_cost T _ _ _ _ h.1]
        exact (show 1≤m by omega).trans (large_floor T j A h.1 hb)
      rw [RecursionNodePrint.first]
      refine le_trans (sum_mass T L (j+1) k (capSize B C) (price B C j) _ ?_) ?_
      · intro x hx
        obtain ⟨hc,hh⟩ := a.2 x hx
        rcases next_cases h hb hx with hz|⟨n,v,hr,he⟩
        · rw [stationary hz]
          exact hc.trans (Nat.le_add_right ..)
        · rw [he]
          exact ih hr hh _ _
      · rw [work_first]
        exact spend nonzero a.1

theorem initial_mass (T : Machine) (h : Range R L m d j A) (p : Limit R B) (k : ℕ) :
    let C := (j+1)*(B+1)
    mass (sweep (step L) k [task m d j A 0 false]) ≤
      capSize B C + price B C j * (forward T L j A m d).2.length := by
  intro C
  have ho : Allows B C j 0 := by
    unfold Allows C
    have h0 : size (0:ℕ) = 0 := Nat.eq_zero_of_le_zero (TMRequest.size_bound _ _ (by decide))
    rw [h0,zero_add]
  rw [← exact_cost T j A 0 false h.1]
  exact prefix_mass T h p ho false k

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Ticket
section

/-! Check the binary header against the two unary capacities. All malformed inputs have a terminal output. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open RowCircuitGenerator (valid clock depth natural cost clock_small depth_small valid_fast width_fast natural_fast)
open FourierSchur.Uniform (Instance params)
open RecursionNode (Weighted charges)
open Recursion (radius weight)
variable {x₀ : Instance} {P g₀ : ℕ} {a₀ : ℝ}

abbrev InputKey := ℕ × Ix × Ix
def external (x : Instance) : InputKey := (callKey x,⟨natural x⟩,⟨RowCircuitGenerator.width x⟩)
def admissible (z : InputKey) :=
  let x := callParse z.1
  valid x && decide (natural x=z.2.1.val) && decide (RowCircuitGenerator.width x=z.2.2.val)
def scaleAt (K : ℕ) (z : InputKey) := clock K (callParse z.1)
def depthAtKey (K : ℕ) (z : InputKey) := depth K (callParse z.1)
def root (K : ℕ) (z : InputKey) :=
  if admissible z then [task z.2.1.val z.2.2.val (depthAtKey K z) 1 0 false]
  else [stop (scaleAt K z) 0 0 false]
def planAt (K : ℕ) (z : InputKey) :=
  finish (scaleAt K z) (depthAtKey K z+1) (root K z)
def plan (K : ℕ) (x : Instance) := planAt K (external x)

theorem forward_dir (E : Cell) : directed E false = E := by cases E; rfl

theorem root_exact (T : Machine) (K : ℕ) (x : Instance) :
    Feeds (machine (menu T)) (plan K x) 0 (selected T K x) := by
  simp only [plan,planAt,root,admissible,external,scaleAt,depthAtKey,parse_call,decide_true,
    Bool.and_true,selected]
  by_cases hx : valid x
  · rw [if_pos hx,(RowCircuitGenerator.cap hx).2.2.1]
    have h := (RowCircuitGenerator.capacity K hx).1
    have y := running T (clock K x) (depth K x) h 1 0 false
    rw [Nat.cast_one,forward_dir] at y
    exact y
  · rw [if_neg hx]
    have h : natural x = 0 := if_neg hx
    rw [h,← Nat.cast_one (R:=ℝ),tiny T _ _ 1 _ _ (Nat.zero_le _)]
    exact stop_run T _ _ _ _ false

theorem admissible_fast : Fast admissible := by
  have h := fast_id (α:=InputKey)
  exact ((valid_fast.comp h.fst).and (EffectiveLibraryBinary.nat_eq.comp
    ((natural_fast.comp h.fst).pair (Small.of_fast h.snd.fst).binary))).and
    (EffectiveLibraryBinary.nat_eq.comp
      ((width_fast.comp h.fst).pair (Small.of_fast h.snd.snd).binary))

theorem time_small (K : ℕ) : Small (scaleAt K) := (clock_small K).comp (fast_id (α:=InputKey)).fst
theorem levels_small (K : ℕ) : Small (depthAtKey K) := (depth_small K).comp (fast_id (α:=InputKey)).fst

theorem root_fast (K : ℕ) : Fast (fun z => Rows.mk (root K z)) := by
  have h := fast_id (α:=InputKey)
  have t := task_fast (Small.of_fast h.snd.fst) (Small.of_fast h.snd.snd)
    (levels_small K) (Small.const 1) (fast_const 0) (fast_const false)
  have s := stop_fast (time_small K) (fast_const 0) (fast_const 0) (fast_const false)
  simp only [root,apply_ite Rows.mk]
  exact admissible_fast.branch (RecursionNodePrint.single_fast t) (RecursionNodePrint.single_fast s)

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Catalog Size
section

/-! The paid output length is polynomial in the unary input budget, also for a real exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open RowCircuitGenerator (valid clock depth natural cost clock_small depth_small valid_fast width_fast natural_fast)
open FourierSchur.Uniform (Instance params)
open RecursionNode (Weighted charges)
open Recursion (radius weight)
variable {x₀ : Instance} {P g₀ : ℕ} {a₀ : ℝ}

def Affordable (T : Machine) (K q : ℕ) :=
  ∀ x, valid x → ∀ R : ℕ, x.1≤R → clock K x≤R → (selected T K x).2.length ≤ R^q

theorem affordable (hp : 0≤a₀) (h : Device T table K e P g₀)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges a₀ ((L:ℝ)^r))) :
    Affordable T (budget K P) (1+⌈a₀⌉₊+costPower e g₀ r a₀) := by
  intro x hx R hm hl
  obtain ⟨hn,hd,_⟩ := (RowCircuitGenerator.valid_iff x).mp hx
  have hu := Recursion.radius_one (by omega : 1≤x.1) hd
  have ha : Recursion.radius x.1 x.2.1 ≤ (R:ℝ) := by
    have he := Recursion.radius_le x.1 x.2.1
    have hh : (x.1:ℝ)≤R := Nat.cast_le.mpr hm
    nlinarith
  have hw : Recursion.radius x.1 x.2.1 ^ a₀ ≤ (R:ℝ)^⌈a₀⌉₊ := by
    apply (Real.rpow_le_rpow_of_exponent_le hu (Nat.le_ceil a₀)).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) ha _
  have hb' := (paid_selected hp h hb hx).2
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,pow_add,pow_add,pow_one]
  apply hb'.trans
  unfold weight
  exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr hm) hw
      (Real.rpow_nonneg (by linarith) _) (by positivity))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) _)
    (by positivity) (by positivity)

def radiusAt (K : ℕ) (z : InputKey) :=
  scaleAt K z + z.2.1.val + 1 + 9*depthAtKey K z

theorem small_radius (K : ℕ) : Small (radiusAt K) :=
  (((time_small K).add (Small.of_fast (fast_id (α:=InputKey)).snd.fst)).add (Small.const 1)).add
    ((Small.const 9).mul (levels_small K))

theorem real_key {z : InputKey} (h : admissible z) (K : ℕ) :
    valid (callParse z.1) ∧ z.2.1.val=(callParse z.1).1 ∧
      z.2.2.val=RowCircuitGenerator.width (callParse z.1) ∧
      Range (radiusAt K z) (scaleAt K z) z.2.1.val z.2.2.val (depthAtKey K z) 1 := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hx,hm⟩,hd⟩ := h
  rw [(RowCircuitGenerator.cap hx).2.2.1] at hm
  refine ⟨hx,hm.symm,hd.symm,?_,?_,?_,?_⟩
  · rw [← hm,← hd];exact (RowCircuitGenerator.capacity K hx).1
  all_goals unfold radiusAt;omega

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Envelope
section

/-! One polynomial controls all frontiers at every step, even on malformed inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open RowCircuitGenerator (valid clock depth natural cost clock_small depth_small valid_fast width_fast natural_fast)
open FourierSchur.Uniform (Instance params)
open RecursionNode (Weighted charges)
open Recursion (radius weight)
variable {x₀ : Instance} {P g₀ : ℕ} {a₀ : ℝ}
open Polynomial (eval_add eval_mul eval_X eval_one eval_pow eval_ofNat eval_comp)

theorem usable_mass {y : InputKey} (hv : admissible y) (ha : Affordable T K q)
    (p : Limit R B) (hR : radiusAt K y≤R) (k : ℕ) :
    let C := (R+1)*(B+1)
    mass (sweep (step (scaleAt K y)) k (root K y)) ≤
      capSize B C + price B C R * R^q := by
  intro C
  obtain ⟨h,hm,hd,hu⟩ := real_key hv K
  have r : Range R (scaleAt K y) y.2.1.val y.2.2.val (depthAtKey K y) 1 :=
    ⟨hu.1,hu.2.1.trans hR,hu.2.2.1.trans hR,hu.2.2.2.trans hR⟩
  have lj : depthAtKey K y≤R := by have := r.2.2.2;omega
  have b := ha _ h R (hm.symm.trans_le r.2.2.1) r.2.1
  unfold selected at b
  rw [(RowCircuitGenerator.cap h).2.2.1,← hm,← hd] at b
  rw [root,if_pos hv]
  apply (initial_mass T r p k).trans
  rw [Nat.cast_one]
  unfold C price capSize
  gcongr
  exact b

theorem envelope (ha : Affordable T K q) :
    ∃ F : Polynomial ℕ, ∀ y k,
      mass (sweep (step (scaleAt K y)) k (root K y)) ≤ F.eval (size y) := by
  obtain ⟨P,hP⟩ := limited
  obtain ⟨D,hD⟩ := (small_radius K).bound
  obtain ⟨F,hF⟩ := Writes.output_bound (root_fast K)
  let B := P.comp D
  let C := (D+1)*(B+1)
  let Z := 16*(B+C+1)
  refine ⟨F+(Z+D*(B*Z)*D^q),fun y k => ?_⟩
  by_cases hv : admissible y
  · rw [eval_add]
    apply le_trans _ (Nat.le_add_left ..)
    have he := usable_mass hv ha (hP _) (hD y) k
    simpa only [Z,C,B,price,capSize,eval_add,eval_comp,eval_mul,eval_one,eval_ofNat,eval_pow] using he
  · rw [eval_add]
    apply le_trans _ (Nat.le_add_right ..)
    have e : sweep (step (scaleAt K y)) k (root K y) = root K y := by
      rw [root,if_neg hv]
      exact stationary rfl _ _
    rw [e]
    exact hF y

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Uniform
section

/-! The binary printer for the recursive circuit, including the output padding and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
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
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open RowCircuitGenerator (valid clock depth natural cost clock_small depth_small valid_fast width_fast natural_fast)
open FourierSchur.Uniform (Instance params)
open RecursionNode (Weighted charges)
open Recursion (radius weight)
variable {x₀ : Instance} {P g₀ : ℕ} {a₀ : ℝ}

theorem plan_fast (ha : Affordable T K q) :
    Fast (fun z => Rows.mk (planAt K z)) := by
  obtain ⟨F,hF⟩ := envelope ha
  have h := fast_id (α:=InputKey × Item)
  have u := RecursionNodePrint.sweep_fast (d:=fun z => depthAtKey K z+1)
    (start:=root K) (g:=fun z => step (scaleAt K z))
    ((levels_small K).add (Small.const 1)) (root_fast K)
    (step_fast ((time_small K).comp h.fst) h.snd) F (fun y k _ => hF y k)
  have v := ticket_fast.comp (fast_id (α:=InputKey × Item)).snd
  exact (TMList.fast_map v).comp ((fast_id (α:=InputKey)).pair u)

theorem write_key :
    Writes RowCircuitGenerator.cost (query params) (fun q => code (external q.1)) := by
  have hn := RowCircuitGenerator.bounded (f:=natural) natural_fast (fun _ => le_rfl)
  have hw := RowCircuitGenerator.bounded (f:=RowCircuitGenerator.width) width_fast (fun x => by
    unfold natural RowCircuitGenerator.width
    split
    · exact min_le_right ..
    · exact le_rfl)
  exact EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => callKey q.1)
    (g:=fun q => (Ix.mk (natural q.1),Ix.mk (RowCircuitGenerator.width q.1))) RowCircuitGenerator.public_input
    (EffectiveLibraryInteger.tuple hn hw)

theorem output (ht : Printed T) (ha : Affordable T K q) :
    Uniform params (Substitution.span (selected T K)) (release (selected T K)) :=
  release_print (plan:=plan K) (menu_print ht)
    ((plan_fast ha).apply (u:=fun q : Instance × ℕ => external q.1) write_key) (root_exact T K)

theorem uniform_width (hp : 0≤a₀) (ht : Printed T) (h : Device T table K e P g₀)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges a₀ ((L:ℝ)^r))) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ FourierSchur.Uniform.generated (GateBounds.narrow Main.data)
      (fun n v => 2≤n ∧ 1≤v) (weight a₀) C c :=
  width_result hp (output ht (affordable hp h hb)) (costPower e g₀ r a₀) (budget K P)
    (by unfold costPower;omega) (fun _ hx => paid_selected hp h hb hx)

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end
