import FourierSchur.Recursion.RecursionNodeGlobalCircuit
import FourierSchur.RowOperations.RowExtensionPrinterChain
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.Interactions.WindowMarks
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.CircuitPrimitives.PermutationNetworkPair
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.QueryCircuits.QueryNarrowBoth

-- Row Circuit Generator Input
section

/-! Binary public parameters of the narrow transform. The first bit-count is
for the schedule. The independent gate description precision goes through
the public encoding unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open RecursionNodePrint (bits index least_fast)
open EffectiveLibraryBits A2TM
open SmallUniform (callParse callKey)
open EffectiveLibraryBinary (nat_le)
open SmallEraseTM (parameters)
open Model (Circuit)

def valid (x : Instance) : Bool :=
  (decide (2 ≤ x.1) && decide (1 ≤ x.2.1)) && decide (10 ≤ x.2.2)

theorem valid_iff (x : Instance) :
    valid x = true ↔ 2 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 10 ≤ x.2.2 := by
  simp [valid,and_assoc]

def natural (x : Instance) := if valid x then x.1 else 0
def width (x : Instance) := if valid x then min x.2.1 x.1 else 0
def reciprocal (x : Instance) := if valid x then x.2.2 else 0
def key (x : Instance) := index (reciprocal x) (natural x) (width x)
def ticks (K : ℕ) (x : Instance) := bits (natural x) (reciprocal x) + K
def clock (K : ℕ) (x : Instance) := 2000*ticks K x
def depth (K : ℕ) (x : Instance) := 2*ticks K x+1

theorem valid_fast : Fast (fun z => valid (callParse z)) := by
  have hn := nat_le.comp ((fast_const 2).pair TMPair.unpair.fst)
  have hw := nat_le.comp ((fast_const 1).pair (TMPair.unpair.fst.comp TMPair.unpair.snd))
  have hq := nat_le.comp ((fast_const 10).pair (TMPair.unpair.snd.comp TMPair.unpair.snd))
  have comb {a b : ℕ → Bool} (ha : Fast a) (hb : Fast b) :
      Fast (fun z => a z && b z) := by
    have e : (fun z => a z && b z) = (fun z => if a z then b z else false) := by
      funext z
      cases a z <;> rfl
    rw [e]
    exact ha.branch hb (fast_const false)
  exact comb (comb hn hw) hq

theorem natural_fast : Fast (fun z => natural (callParse z)) :=
  valid_fast.branch TMPair.unpair.fst (fast_const 0)

theorem width_fast : Fast (fun z => width (callParse z)) :=
  valid_fast.branch (least_fast (TMPair.unpair.fst.comp TMPair.unpair.snd) TMPair.unpair.fst)
    (fast_const 0)

theorem reciprocal_fast : Fast (fun z => reciprocal (callParse z)) :=
  valid_fast.branch (TMPair.unpair.snd.comp TMPair.unpair.snd) (fast_const 0)

theorem key_fast : Fast (fun z => key (callParse z)) :=
  by
    unfold key RecursionNodePrint.index
    exact SmallUniform.fast_two (f:=Nat.pair) TMPair.pair reciprocal_fast
      (SmallUniform.fast_two (f:=Nat.pair) TMPair.pair natural_fast width_fast)

theorem ticks_small (K : ℕ) : Small (fun z => ticks K (callParse z)) :=
  ((RowHalvingPrint.small_clog.comp (SmallUniform.nprod
    (SmallUniform.nprod (fast_const 2) natural_fast) reciprocal_fast)).add
      (Small.const 2)).add (Small.const K)

theorem clock_small (K : ℕ) : Small (fun z => clock K (callParse z)) :=
  (Small.const 2000).mul (ticks_small K)

theorem depth_small (K : ℕ) : Small (fun z => depth K (callParse z)) :=
  ((Small.const 2).mul (ticks_small K)).add (Small.const 1)

theorem pull {w : ℕ → ℕ} {C : ∀ z, Circuit (w z)}
    (h : Model.Generation.Uniform parameters w C) :
    Model.Generation.Uniform params (fun x => w (key x)) (fun x => C (key x)) ∧
    Model.Generation.Uniform params (fun x => w (key x)) (fun x => Model.dagger (C (key x))) := by
  have hp := SmallUniform.uniform_instance h (f:=key) key_fast
  exact ⟨hp,TMAdjoint.uniform_dagger hp⟩

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Reciprocal Scale
section

/-! # Exact reciprocal realization of an exponential accuracy schedule -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

def inputLog (x : Instance) := Real.log (2*x.1/reciprocal x.2.2)

theorem denominator_pos (hn : 2≤x.1) (ht : 10≤x.2.2) : 0 < denominator x := by
  unfold denominator
  positivity

theorem inputLog_eq (x : Instance) : inputLog x = Real.log (denominator x) := by
  simp [inputLog,denominator,reciprocal]

theorem inputLog_le (hn : 2≤x.1) (ht : 10≤x.2.2) :
    2 ≤ inputLog x ∧ Real.log (x.2.1:ℝ) ≤ inputLog x ∨ x.1<x.2.1 := by
  by_cases hm : x.2.1≤x.1
  · have hd : 0<reciprocal x.2.2 ∧ reciprocal x.2.2 ≤ 1/10 := by
      have h : (10:ℝ)≤x.2.2 := by exact_mod_cast ht
      exact ⟨by unfold reciprocal; positivity,one_div_le_one_div_of_le (by norm_num) h⟩
    refine Or.inl ⟨(HeightBudget.scale hn hd.1 hd.2).1,?_⟩
    by_cases hz : x.2.1=0
    · rw [hz,Nat.cast_zero,Real.log_zero]
      exact le_trans (by norm_num : (0:ℝ)≤2) (HeightBudget.scale hn hd.1 hd.2).1
    · rw [inputLog_eq]
      apply Real.log_le_log (by positivity)
      exact_mod_cast (hm.trans (show x.1≤denominator x by unfold denominator; nlinarith))
  · exact Or.inr (by omega)

theorem inputLog_bound (hn : 2≤x.1) (hm : x.2.1≤x.1) (ht : 10≤x.2.2) :
    2 ≤ inputLog x ∧ Real.log (x.2.1:ℝ) ≤ inputLog x :=
  (inputLog_le hn ht).resolve_right (not_lt.mpr hm)

theorem node_precision (hn : 2≤x.1) (ht : 10≤x.2.2) (b : ℕ) :
    reciprocal (denominator x ^ b) = error ((b:ℝ)-5) (inputLog x) := by
  have hp : 0 < (denominator x:ℝ) := by exact_mod_cast denominator_pos hn ht
  rw [inputLog_eq,error,sub_add_cancel,← Real.log_pow,Real.exp_neg,
    Real.exp_log (by positivity),reciprocal,Nat.cast_pow,one_div]

theorem fromBaseAt (hn : 2≤x.1) (ht : 10≤x.2.2)
    (h : BaseAt x.2.1 (error ((b:ℝ)-5) (inputLog x)) G δ) :
    PacketBoth (nodeFit b x) (nodeQFT b x) G δ := by
  have he : baseKey b x = baseCall x.2.1 (error ((b:ℝ)-5) (inputLog x)) := by
    unfold baseKey
    rw [coherentRequest_eq _ (pow_pos (denominator_pos hn ht) b),node_precision hn ht]
  have hm := nodeFit b x
  change W x.2.1 ≤ rawWidth (baseKey b x) at hm
  change PacketBoth hm (rawCapacity (baseKey b x)) G δ
  revert hm
  rw [he]
  exact fun _ => h

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Bounds
section

/-! The integer schedule scale, including a fixed padding for device
thresholds. Capping the Young width changes neither task nor weight. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance)
open GateBounds (narrow)
open Recursion (weight)
open RecursionNodePrint (usable usable_iff)
variable {x : Instance}

def eps (x : Instance) := 1 / (x.2.2 : ℝ)
def logSize (x : Instance) := Real.log (2 * (x.1:ℝ) * x.2.2)

theorem precision (hx : valid x) : 0 < eps x ∧ eps x ≤ 1/10 := by
  have hq : (10:ℝ) ≤ x.2.2 := by exact_mod_cast ((valid_iff x).mp hx).2.2
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) hq⟩

theorem cap (hx : valid x) :
    1 ≤ width x ∧ width x ≤ x.1 ∧ natural x = x.1 ∧ reciprocal x = x.2.2 := by
  obtain ⟨hn,hw,hq⟩ := (valid_iff x).mp hx
  simp only [natural,width,reciprocal,if_pos hx]
  exact ⟨le_min hw (by omega),min_le_right ..,trivial,trivial⟩

theorem task_cap (hx : valid x) :
    narrow Main.data x.1 (width x) = narrow Main.data x.1 x.2.1 := by
  unfold narrow
  apply congrArg (GateBounds.fourierTask Main.data.R (Main.data.F x.1))
  funext l
  apply propext
  simp only [width,if_pos hx,le_min_iff]
  exact ⟨And.left,fun h => ⟨h,GateBounds.all_width l⟩⟩

theorem weight_cap (hx : valid x) (p : ℝ) :
    weight p x.1 (width x) = weight p x.1 x.2.1 := by
  rw [width,if_pos hx]
  exact GateBounds.min_weight p _ _

theorem logSize_eq (x : Instance) : Real.log (2 * x.1 / eps x) = logSize x := by
  simp [eps,div_eq_mul_inv,logSize]

theorem logSize_ge (hx : valid x) : 1 ≤ logSize x := by
  obtain ⟨h,_,q⟩ := (valid_iff x).mp hx
  have hn : (2:ℝ) ≤ x.1 := by exact_mod_cast h
  have hq : (10:ℝ) ≤ x.2.2 := by exact_mod_cast q
  have hz := mul_le_mul (show (4:ℝ) ≤ 2*x.1 by linarith) hq (by norm_num) (by positivity)
  exact (Real.le_log_iff_exp_le (by linarith : 0 < 2*(x.1:ℝ)*x.2.2)).mpr
    (by linarith [Real.exp_one_lt_d9])

theorem ticks_bounds (K : ℕ) (hx : valid x) :
    2 ≤ ticks K x ∧ Real.log (2*x.1/eps x) ≤ ticks K x ∧
      (ticks K x:ℝ) ≤ (8+K) * logSize x := by
  obtain ⟨h,h'⟩ := precision hx
  obtain ⟨_,_,hn,hq⟩ := cap hx
  have ht := RecursionNodePrint.bits_bounds (n:=x.1)
    (by have := ((valid_iff x).mp hx).1; omega) h h'
  have eq : ⌈1 / eps x⌉₊ = x.2.2 := by simp [eps]
  rw [eq] at ht
  obtain ⟨h₁,h₂,h₃⟩ := ht
  rw [logSize_eq] at h₃
  rw [ticks,hn,hq,Nat.cast_add]
  refine ⟨by omega,h₂.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),?_⟩
  linarith only [h₃,mul_le_mul_of_nonneg_left (logSize_ge hx) (Nat.cast_nonneg (α:=ℝ) K)]

theorem capacity (K : ℕ) (hx : valid x) :
    usable (clock K x) x.1 (width x) ∧ (x.1:ℝ) ≤ Real.exp (clock K x) ∧
      1000+64*(1+7*((depth K x:ℕ):ℝ)) ≤ (clock K x:ℝ) ∧
      Real.exp (-(1:ℝ)*clock K x) ≤ eps x ∧ K ≤ (clock K x)^2 := by
  obtain ⟨h,h'⟩ := precision hx
  obtain ⟨hw,hw',_⟩ := cap hx
  obtain ⟨ht,hl,_⟩ := ticks_bounds K hx
  obtain ⟨hL,hd,_,hm,he,ha⟩ := RecursionNode.internal_precision ht (hw.trans hw') h h' hl
  refine ⟨(usable_iff ..).mpr ⟨by unfold clock; omega,hw,hw',hm⟩,he,hd,ha,?_⟩
  have hk : K ≤ clock K x := by unfold clock ticks; omega
  exact hk.trans (Nat.le_self_pow (by decide) _)

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Print
section

/-! One binary-input printer for the whole ordered basis-call table.
Invalid public instances use no unary capacity and have an empty table. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open RecursionNodePrint (table Record usable_iff)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open SmallUniform (callParse callKey parse_call)
open Polynomial (X eval_X)
open Model (Circuit)

def cost (q : Instance × ℕ) := natural q.1 + q.2 + (params.encode q.1).length
def traversal (K : ℕ) (x : Instance) : Rows Record :=
  ⟨RecursionNodePrint.table (clock K x) (depth K x) (natural x) (width x) 1⟩
def entries (K : ℕ) (x : Instance) : Rows Ticket :=
  ⟨tape (clock K x) (depth K x) (natural x) (width x) 1⟩

theorem invalid (K : ℕ) {x : Instance} (h : valid x = false) :
    (traversal K x).vals = [] ∧ (entries K x).vals = [] := by
  have hu : ¬RecursionNodePrint.usable (clock K x) (natural x) (width x) := by
    intro h'
    have := ((usable_iff ..).mp h').2.1
    simp [width,h] at this
  have he : RecursionNodePrint.initial (natural x) (width x) 1 (clock K x) = [] := if_neg hu
  simp only [traversal,entries,tape,RecursionNodePrint.table,RecursionNodePrint.line,he,RecursionNodePrint.empty,
    List.map_nil,List.flatMap_nil,and_self]

theorem public_input : Writes cost (query params) (fun q => code (callKey q.1)) := by
  let C := fun _ : ℕ => ([] : Circuit 0)
  exact (SmallUniform.binary_k C).reindex (fun q : Instance × ℕ => (callKey q.1,q.2)) X (fun q => by
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.zero_le _) _) _)

theorem binary {α : Type} [Data α] {f : Instance → α}
    (hf : Fast (fun z => f (callParse z))) :
    Writes cost (query params) (fun q => code (f q.1)) := by
  simpa only [parse_call] using hf.apply (u:=fun q : Instance × ℕ => callKey q.1) public_input

theorem bounded {f : Instance → ℕ} (hf : Fast (fun z => f (callParse z)))
    (h : ∀ x, f x ≤ natural x) :
    Writes cost (query params) (fun q => code (Ix.mk (f q.1))) := by
  have hh := binary (f:=f) hf
  have ha := TMPlaceCore.fast_unsigned.apply (u:=fun q : Instance × ℕ => f q.1) hh
  exact EffectiveLibraryArithmetic.decode (n:=fun q : Instance × ℕ => f q.1) ha X
    (fun q => by rw [eval_X,cost]; have := h q.1; omega)

theorem print_tree (K : ℕ) :
    Writes cost (query params) (fun q => code (traversal K q.1)) := by
  have hn := bounded (f:=natural) natural_fast (fun _ => le_rfl)
  have hw := bounded (f:=width) width_fast (fun x => by
    unfold natural width
    split
    · exact min_le_right ..
    · exact le_rfl)
  have hx := EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => callKey q.1)
    (g:=fun q => (Ix.mk (natural q.1),Ix.mk (width q.1))) public_input
    (EffectiveLibraryInteger.tuple hn hw)
  have hi := fast_id (α:=ℕ × Ix × Ix)
  have hm := RecursionNodePrint.table_fast ((clock_small K).comp hi.fst)
    ((depth_small K).comp hi.fst) (Small.of_fast hi.snd.fst) (Small.of_fast hi.snd.snd)
    (Small.const 1)
  simpa only [parse_call,traversal] using hm.apply
    (u:=fun q : Instance × ℕ => (callKey q.1,Ix.mk (natural q.1),Ix.mk (width q.1))) hx

theorem print_entries (K : ℕ) :
    Writes cost (query params) (fun q => code (entries K q.1)) :=
  flatten_fast.apply (u:=fun q : Instance × ℕ => traversal K q.1) (print_tree K)

theorem print_charged (K : ℕ) {w : Instance → ℕ}
    (C : ∀ x, Circuit (w x)) (h : ∀ x, natural x ≤ (C x).length) :
    Writes (charge params C) (query params) (fun q => code (entries K q.1)) :=
  (print_entries K).reindex id X (fun q => by
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (h q.1) _) _)

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Reciprocal Node
section

/-! # Uniform Algorithm 5.1 base node for every external binary tolerance -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

def NodePrinted (b : ℕ) : Prop :=
  Fast (fun z => nodeWidth b (callParse z)) ∧
  Uniform params (nodeWidth b) (nodeQFT b) ∧
  Uniform params (nodeWidth b) (fun x => dagger (nodeQFT b x))

theorem nodePrinted (b : ℕ) : NodePrinted b :=
  ⟨rawWidth_fast.comp (baseKey_fast b),nodeQFT_print b,TMAdjoint.uniform_dagger (nodeQFT_print b)⟩

theorem uniform_small (r : ℕ) (ha : 0<A) :
    ∃ b : ℕ, NodePrinted b ∧ ∃ c₀ : ℝ, 1≤c₀ ∧ ∀ c : ℝ, c₀≤c → ∀ x : Instance,
      2≤x.1 → x.2.1≤x.1 → 10≤x.2.2 → (x.2.1:ℝ) ≤ (inputLog x)^r →
      PacketBoth (nodeFit b x) (nodeQFT b x)
        (x.2.1*inputLog x^c) (Real.exp (-(A*inputLog x))) := by
  obtain ⟨b,hb⟩ := exists_nat_ge (A+5)
  obtain ⟨c₀,hc,h⟩ := coherent_base r (show 0 < (b:ℝ)-5 by linarith)
  refine ⟨b,nodePrinted b,c₀,hc,?_⟩
  intro c he x hn hm ht hs
  obtain ⟨hl,h₁⟩ := inputLog_bound hn hm ht
  have hp := h c he x.2.1 (inputLog x) hl h₁ hs
  exact (fromBaseAt hn ht hp).mono le_rfl (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (by linarith))))

theorem uniform_small_node (hp : 0 < p) :
    ∃ b : ℕ, NodePrinted b ∧ ∃ c₀ : ℝ, 1≤c₀ ∧ ∀ c : ℝ, c₀≤c → ∀ (x : Instance) (w : ℕ),
      2≤x.1 → 2≤x.2.1 → x.2.1≤x.1 → 10≤x.2.2 → (x.2.1:ℝ) ≤ (inputLog x^5)^4 →
      ∃ D : Node x.2.1 w (inputLog x^c), D.k=0 ∧ D.j=0 ∧
      ∀ (X : ℝ) (g e : ℕ → ℕ → ℝ),
      PacketBoth (nodeFit b x) (nodeQFT b x)
        (D.work p X+D.children X g)
        (localError x.1 (reciprocal x.2.2) p + D.children X e) := by
  obtain ⟨b,hb,c₀,hc,h⟩ := uniform_small 20 (show 0<(2+p)/2+2 by linarith)
  refine ⟨b,hb,c₀,hc,?_⟩
  intro c he x w hn hm hmn ht hs
  have hl := (inputLog_bound hn hmn ht).1
  have hv : 0 ≤ inputLog x^c := Real.rpow_nonneg (by linarith) _
  have hs' : (x.2.1:ℝ) ≤ (inputLog x)^20 := by rw [← pow_mul] at hs; exact hs
  refine ⟨SmallCapacity.leaf x.2.1 w (by omega) hv,rfl,rfl,?_⟩
  intro X g e
  rw [SmallCapacity.work,SmallCapacity.no_calls,SmallCapacity.no_calls,add_zero,add_zero]
  exact h c he x hn hmn ht hs'

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Public
section

/-! Public binary dispatch. An integer address, direction and error exponent
are emitted per occurrence of a change of basis, in chronological order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open RecursionNodePrint (table Record usable_iff)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open RecursionNode (Deck Tree)
open RowHalvingScale (Valid scale tolerance)
open GateBounds (narrow)

def dispatch (K : ℕ) (x : Instance) : Rows Address :=
  ⟨(entries K x).vals.map (address (clock K x))⟩

theorem print_addresses (K : ℕ) :
    Writes cost (query params) (fun q => code (dispatch K q.1)) := by
  have h := fast_id (α:=ℕ × Ticket)
  have hm := fast_map (address_fast h.fst h.snd)
  exact hm.apply (u:=fun q : Instance × ℕ => (clock K q.1,entries K q.1))
    (EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => clock K q.1)
      (g:=fun q => entries K q.1) (binary (f:=clock K) (clock_small K).binary)
      (print_entries K))

theorem empty_dispatch (K : ℕ) {x : Instance} (h : valid x = false) :
    (dispatch K x).vals = [] := by
  simp only [dispatch,(invalid K h).2,List.map_nil]

theorem dispatch_eq (K : ℕ) {x : Instance} (h : valid x) {p : Deck}
    (ht : Tree (clock K x) (depth K x) x.1 (width x) 1 p) :
    (dispatch K x).vals.map (restore (clock K x) ∘ recover) = p.requests ∧
      (∀ G, (traversal K x).vals.map Prod.fst = (p.ledger G).map Prod.fst) := by
  have hu := (capacity K h).1
  simp only [dispatch,entries,traversal,(cap h).2.2.1]
  exact ⟨address_table (A:=1) (by simpa using ht) hu,
    RecursionNodePrint.ledger_order ht hu 1 (by norm_num)⟩

theorem public_precision (K : ℕ) {x : Instance} (h : valid x) :
    let L := clock K x
    let d := depth K x
    ∃ p : Deck, Tree L d x.1 (width x) 1 p ∧
      (dispatch K x).vals.map (restore L ∘ recover) = p.requests ∧
      (∀ G, (traversal K x).vals.map Prod.fst = (p.ledger G).map Prod.fst) ∧
      (∀ z ∈ p.requests, z.1.change.cap ≤ x.1 ∧
        ∃ i : ℕ, i < d ∧ z.2 = tolerance (1+7*i+4) L ∧
          Valid z.1.change.cap 1 (4*L + scale (1+7*i+4) 2 L) z.1) ∧
      (∀ G, p.supplied G → (narrow Main.data x.1 x.2.1).both (p.fee G) (eps x)) := by
  obtain ⟨ht,hl,_⟩ := ticks_bounds K h
  obtain ⟨hw,hw',_⟩ := cap h
  obtain ⟨he,he'⟩ := precision h
  obtain ⟨p,hp,hg,_⟩ := RecursionNode.at_precision ht hw hw' he he' hl
  obtain ⟨hu,hexp,_⟩ := capacity K h
  obtain ⟨hL,_,_,hm⟩ := (usable_iff ..).mp hu
  obtain ⟨h₁,h₂⟩ := dispatch_eq K h hp
  exact ⟨p,hp,h₁,h₂,RecursionNode.all_valid hL hp hw hw' hm hexp,by rw [← task_cap h]; exact hg⟩

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Reciprocal Leaf
section

/-! # All Fourier oracles of terminal rectangles use one binary uniform family -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

theorem inputLog_lower (hn : 2≤x.1) (ht : 10≤x.2.2) : 2 ≤ inputLog x := by
  have h : (10:ℝ)≤x.2.2 := by exact_mod_cast ht
  exact (HeightBudget.scale hn (show 0<reciprocal x.2.2 by unfold reciprocal; positivity)
    (one_div_le_one_div_of_le (by norm_num) h)).1

theorem uniform_leaf (ha : 0<A) :
    ∃ b : ℕ, NodePrinted b ∧ ∃ d : ℕ, ∀ x : Instance,
      2≤x.1 → 1≤x.2.1 → 10≤x.2.2 → (x.2.1:ℝ) ≤ (inputLog x)^20 →
      PacketBoth (nodeFit b x) (nodeQFT b x)
        (x.2.1*(20*inputLog x)^d) (Real.exp (-(A*inputLog x))/80) := by
  obtain ⟨b,hb⟩ := exists_nat_ge (20*(A+85))
  let B := (b:ℝ)/20-85
  have hB : A ≤ B := by unfold B; linarith
  obtain ⟨d,h⟩ := coherent_leaf (ha.trans_le hB)
  refine ⟨b,nodePrinted b,d,?_⟩
  intro x hn hm ht hs
  have hl := inputLog_lower hn ht
  have hp := h x.2.1 (inputLog x) hm hl hs
  have he : error (B+80) (20*inputLog x) = error ((b:ℝ)-5) (inputLog x) := by
    unfold error B
    congr 1
    ring
  rw [he] at hp
  exact (fromBaseAt hn ht hp).mono le_rfl
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hB (by linarith)))) (by norm_num))

theorem uniform_terminal_fourier (ha : 0<A) :
    ∃ b : ℕ, NodePrinted b ∧ ∃ d : ℕ, ∀ (x : Instance) (r v : ℕ),
      2≤x.1 → 10≤x.2.2 → x.2.1=r*v → 1≤r → 1≤v → v≤r → (r:ℝ) ≤ (inputLog x^5)^2 →
      PacketBoth (nodeFit b x) (nodeQFT b x)
        (x.2.1*(20*inputLog x)^d) (Real.exp (-(A*inputLog x))/80) := by
  obtain ⟨b,hb,d,h⟩ := uniform_leaf ha
  refine ⟨b,hb,d,?_⟩
  intro x r v hn ht he hr hv hv' hs
  exact h x hn (he.symm ▸ Nat.mul_pos hr hv) ht (SmallCapacity.terminal_area he hv' hs)

end FourierSchur.SmallUniform

end
end

-- Row Encoding Public
section

/-! Public, binary input. One table returns the exact stack program
for both directions of every occurrence of Algorithm 5.1, together
with the ordinary reduction table and its precise layer tickets. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding.Driver
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock depth natural width valid cost bounded natural_fast width_fast
  public_input clock_small depth_small traversal entries invalid sequence Ticket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open SmallUniform (callKey parse_call)
open Polynomial (X eval_X)
open Model (Circuit)

def output (K : ℕ) (x : Instance) : Rows Block :=
  ⟨inventory (clock K x) (depth K x) (natural x) (width x) 1⟩

theorem output_tree (K : ℕ) (x : Instance) :
    (output K x).vals.map Prod.fst = (traversal K x).vals :=
  project ..

theorem output_keys (K : ℕ) (x : Instance) :
    (output K x).vals.flatMap (fun v => RowCircuitGenerator.sequence v.1) = (entries K x).vals := by
  have h := congrArg (List.flatMap RowCircuitGenerator.sequence) (output_tree K x)
  rw [List.flatMap_map] at h
  exact h

theorem invalid_empty (K : ℕ) {x : Instance} (h : valid x = false) :
    (output K x).vals = [] := by
  have e := output_tree K x
  rw [(invalid K h).1] at e
  exact List.map_eq_nil_iff.mp e

theorem binary (K : ℕ) :
    Writes cost (query params) (fun q => code (output K q.1)) := by
  have hn := bounded (f:=natural) natural_fast (fun _ => le_rfl)
  have hw := bounded (f:=width) width_fast (fun x => by
    unfold natural width
    split
    · exact min_le_right ..
    · exact le_rfl)
  have hx := EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => callKey q.1)
    (g:=fun q => (Ix.mk (natural q.1),Ix.mk (width q.1))) public_input
    (EffectiveLibraryInteger.tuple hn hw)
  have hi := fast_id (α:=ℕ × Ix × Ix)
  have hm := inventory_fast ((clock_small K).comp hi.fst)
    ((depth_small K).comp hi.fst) (Small.of_fast hi.snd.fst) (Small.of_fast hi.snd.snd)
    (Small.const 1)
  simpa only [parse_call,output] using hm.apply
    (u:=fun q : Instance × ℕ => (callKey q.1,Ix.mk (natural q.1),Ix.mk (width q.1))) hx

theorem charged (K : ℕ) {w : Instance → ℕ}
    (C : ∀ x, Circuit (w x)) (h : ∀ x, natural x ≤ (C x).length) :
    Writes (charge params C) (query params) (fun q => code (output K q.1)) :=
  (binary K).reindex id X (fun q => by
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (h q.1) _) _)

end FourierSchur.RowEncoding.Driver

namespace FourierSchur.RowEncoding
open FourierSchur.Uniform (Instance)
open Model QueryPhysical
open RowCircuitGenerator (Ticket clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity)
open RecursionNode (Weighted bound_dimension scaling)
open InteractionLayerNext (Layer61)
open RowHalvingScale (Bounded)
open TransformReduction (Machine ready)
open Recursion (radius)
open RowHalvingPrint (decode)
variable {K t e : ℕ} {V₀ T : Machine} {lib : Library} {x : Instance}

def script (K : ℕ) (x : Instance) (ts : Ticket → List ℕ) (b : Bool) :=
  Driver.readTree (clock K x) ts (Driver.output K x).vals (depth K x)
    (natural x) (width x) 1 b

def Issued (stop : Bool) (V₀ T : Machine) (lib : Library) (K e c : ℕ) (x : Instance) : Prop :=
  let D := GateBounds.narrow Main.data x.1 x.2.1
  let L := clock K x
  let d := depth K x
  let P := (L^2)^e
  ∃ (ts : Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k : ℕ),
    (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
    (script K x ts true).Perm ((entries K x).vals.flatMap ts) ∧
    (script K x ts true).reverse = script K x ts false ∧
    Bounded (2*L^6*x.1*P) (radius x.1 (width x)*P) (script K x ts true) ∧
    (k:ℝ) ≤ count L x.1 e c ∧
    Billed (Extended (level stop lib d)) u k (script K x ts true) ∧
    Billed (Extended (level stop lib d)) (dagger u) k (script K x ts false) ∧
    (∀ w : ℕ → ℝ, ∀ H : ℝ, 0 ≤ H → Weighted (level stop lib d) w →
      (∀ b : ℕ, (b:ℝ) ≤ radius x.1 (width x)*P → w b ≤ (b:ℝ)^2*H) →
      (u.length:ℝ) ≤ count L x.1 e c + (2*L^6*x.1*P:ℕ)*H ∧
      ((dagger u).length:ℝ) ≤ count L x.1 e c + (2*L^6*x.1*P:ℕ)*H) ∧
    ∀ y z, D.valid y z → ‖y‖ = 1 →
      ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
      ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x

theorem issue (stop : Bool) (layer : Layer61 V₀ T t K e) :
    ∃ c : ℕ, ∀ {lib : Library} {x : Instance}, valid x →
    (∀ z ∈ (entries K x).vals, ready V₀ lib t ((clock K x)^2) (decode z.1)) →
    Issued stop V₀ T lib K e c x := by
  obtain ⟨c,compile⟩ := at_precision stop layer
  refine ⟨c,?_⟩
  intro lib x hx hs
  obtain ⟨ht,hl,_⟩ := ticks_bounds K hx
  obtain ⟨hw,hw',heq,_⟩ := cap hx
  obtain ⟨he,he'⟩ := precision hx
  have hN := (capacity K hx).2.2.2.2
  simp only [entries,heq] at hs
  have r := compile ht hN hw hw' he he' hl hs
  obtain ⟨ts,l,a,u,k,ff,rr,ha,hp,hb,hk,hu,hv,_,act⟩ := r.both
  unfold Issued
  rw [← task_cap hx]
  refine ⟨ts,a,u,k,?_⟩
  simp only [script,Driver.output,entries,heq,clock,depth]
  rw [← ff,← rr]
  refine ⟨ha,hp,rfl,hb,hk,hu,hv,?_,act⟩
  intro w H hH hr hprice
  have len := (hr.extend.billed hu).trans (add_le_add hk
    ((bound_dimension l hb.2 hprice).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb.1) hH)))
  exact ⟨len,by rw [dagger_cost]; exact len⟩

/-- The infimum exponent enters only through the installed devices.
No rate is assumed polynomial in the bit precision alone. -/
theorem routed (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (rates : ∀ L : ℕ, 1000 ≤ L → K ≤ L^2 →
      TransformReduction.LocalRates V₀ t L v r) :
    ∃ c : ℕ, ∀ {x : Instance}, valid x →
    let L := clock K x
    let P := (L^2)^e
    let H := scaling x.1 (width x) P v * (L:ℝ)^r
    let D := GateBounds.narrow Main.data x.1 x.2.1
    let g := count L x.1 e c + (2*L^6*x.1*P:ℕ)*H
    ∃ (lib : Library) (ts : Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k : ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
      (script K x ts true).Perm ((entries K x).vals.flatMap ts) ∧
      (script K x ts true).reverse = script K x ts false ∧
      Bounded (2*L^6*x.1*P) (radius x.1 (width x)*P) (script K x ts true) ∧
      (k:ℝ) ≤ count L x.1 e c ∧
      Billed (Extended lib) u k (script K x ts true) ∧
      Billed (Extended lib) (dagger u) k (script K x ts false) ∧
      (u.length:ℝ) ≤ g ∧ ((dagger u).length:ℝ) ≤ g ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by
  obtain ⟨c,build⟩ := issue false layer
  refine ⟨c,?_⟩
  intro x hx L P H D g
  obtain ⟨ht,hl,_⟩ := ticks_bounds K hx
  obtain ⟨hw,hw',heq,_⟩ := cap hx
  obtain ⟨he,he'⟩ := precision hx
  obtain ⟨hu,hx',hh,_,hN⟩ := capacity K hx
  have h₀ : 1000 ≤ clock K x := by unfold clock; omega
  obtain ⟨p,hp,_⟩ := RecursionNode.at_precision ht hw hw' he he' hl
  have hp' : RecursionNode.Tree L (depth K x) x.1 (width x) ((1:ℕ):ℝ) p := by
    simpa only [L,clock,depth,Nat.cast_one] using hp
  obtain ⟨lib,w,hw₁,hw₂,hs⟩ := TransformReduction.host_price (e:=e) hv
    (rates _ h₀ hN) hp' hu hx' Nat.one_pos (by simpa only [Nat.cast_one] using hh)
  have body := build (lib:=lib) hx (by simp only [entries,heq]; exact hs)
  simp only [Issued,plain_level] at body
  obtain ⟨ts,a,u,k,ha,hp,hf,hb,hk,hu,hv,hw,act⟩ := body
  have hH : 0 ≤ H := by
    have := Recursion.radius_nonneg x.1 (width x)
    unfold H scaling
    positivity
  obtain ⟨h₁,h₂⟩ := hw w H hH hw₁ hw₂
  exact ⟨lib,ts,a,u,k,ha,hp,hf,hb,hk,hu,hv,h₁,h₂,act⟩

end FourierSchur.RowEncoding

end
end

-- Row Circuit Generator Emit
section

/-! One public-input machine emits actual gate descriptions for every
forward and inverse basis call at the caller's gate precision. The wire
count may vary per call. Duplicate invocations contribute separately. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {w : ℕ → ℕ} {C : ∀ j, Circuit (w j)}

def gates (C : ∀ j, Circuit (w j)) (a : Address) : Circuit (w a.1) :=
  if a.2.1 then dagger (C a.1) else C a.1

def volume (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) :=
  ((dispatch K x).vals.map fun a => (C a.1).length).sum

def chargeAll (K : ℕ) (C : ∀ j, Circuit (w j)) (q : Instance × ℕ) :=
  cost q + volume K C q.1

theorem volume_gates (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) :
    ((dispatch K x).vals.map fun a => (gates C a).length).sum = volume K C x := by
  unfold volume
  apply congrArg List.sum
  refine List.map_congr_left fun a _ => ?_
  unfold gates
  split
  · exact dagger_cost _
  · rfl

theorem invalid_cost (K : ℕ) (C : ∀ j, Circuit (w j)) {x : Instance}
    (h : valid x = false) (p : ℕ) :
    chargeAll K C (x,p) = p + (params.encode x).length := by
  simp [chargeAll,volume,cost,natural,h,empty_dispatch K h]

theorem public_bits : Writes cost (query params) (fun q => code (Ix.mk q.2)) := by
  let D := fun _ : ℕ => ([] : Circuit 0)
  have hp := (fast_id (α:=Ix × Ix)).snd.apply (u:=SmallEraseTM.input) (SmallEraseTM.parse D)
  exact hp.reindex (fun q : Instance × ℕ => (SmallUniform.callKey q.1,q.2)) X (fun q => by
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.zero_le _) _) _)

theorem single_length (C : ∀ j, Circuit (w j)) {a : Address} {as : List Address}
    (h : a ∈ as) : (C a.1).length ≤ (as.map fun b => (C b.1).length).sum := by
  induction as with
  | nil => cases h
  | cons b as ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with he|hm
    · subst b
      exact Nat.le_add_right _ _
    · exact (ih hm).trans (Nat.le_add_left _ _)

theorem emit (K : ℕ) (hu : Model.Generation.Uniform parameters w C) :
    ∃ S : ∀ a : Address, List (Slot (w a.1)),
      (∀ a, (S a).map Slot.g = gates C a) ∧
      Writes (chargeAll K C) (query params) (fun q =>
        code (Rows.mk ((dispatch K q.1).vals.map fun a => description (S a) q.2))) := by
  have hi := fast_id (α:=Address)
  have hm (q : Instance × ℕ) : cost q ≤ X.eval (chargeAll K C q) := by
    rw [eval_X]
    exact Nat.le_add_right _ _
  exact describe_list (p:=Prod.snd) (jobs:=fun q : Instance × ℕ => (dispatch K q.1).vals)
    hu hi.fst hi.snd.fst (public_bits.reindex id X hm)
    ((print_addresses K).reindex id X hm)
    (fun q a h => (single_length C h).trans (Nat.le_add_left _ _))

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Generated Packet
section

/-! # Converting a single simultaneous packet generator to Uniform.generated -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

variable {ok : ℕ → ℕ → Prop} {cost : ℕ → ℕ → ℝ}
variable {width : Instance → ℕ} {circ : ∀ x, Circuit (width x)}
variable {cut : ∀ n : ℕ, ℕ → Pairs n → Prop}

def cutTask (cut : ∀ n : ℕ, ℕ → Pairs n → Prop) (n v : ℕ) :=
  GateBounds.fourierTask YoungForm.young (FourierCode.code n) (cut n v)

def targetCost (cost : ℕ → ℕ → ℝ) (K c : ℝ) (x : Instance) :=
  cost x.1 x.2.1 * (K * Real.log (2 * (x.1 : ℝ) * x.2.2) ^ c)

theorem generated_cut_aux {J : ℝ}
    (a : Instance → ℕ) (e : width = fun x => W x.1 + a x)
    (hw : ∀ x : Instance, W x.1 ≤ width x) (h : Uniform params width circ)
    (hc : ∀ x : Instance, ok x.1 x.2.1 → 10≤x.2.2 →
      PacketBoth (hw x) (circ x) (targetCost cost J p x) (reciprocal x.2.2)) :
    FourierSchur.Uniform.generated (cutTask cut) ok cost J p := by
  subst width
  refine ⟨a,circ,h,TMAdjoint.uniform_dagger h,?_⟩
  intro x ho ht
  have hp := hc x ho ht
  refine ⟨hp.1,?_⟩
  intro u v huv hu
  have he := (hp.2 (cut x.1 x.2.1) u v huv hu).1
  rw [ReachPad_add] at he
  exact he

theorem generated_cut {J : ℝ}
    (hw : ∀ x : Instance, W x.1 ≤ width x) (h : Uniform params width circ)
    (hc : ∀ x : Instance, ok x.1 x.2.1 → 10≤x.2.2 →
      PacketBoth (hw x) (circ x) (targetCost cost J p x) (reciprocal x.2.2)) :
    FourierSchur.Uniform.generated (cutTask cut) ok cost J p :=
  generated_cut_aux (fun x => width x - W x.1)
    (funext fun x => (Nat.add_sub_of_le (hw x)).symm) hw h hc

end FourierSchur.SmallUniform

end
end

-- Row Encoding Named
section

/-! An address on the binary TM is a *gate-list* label. A locked
instruction can be placed, conjugated or reversed, but its seed is
literally the list printed by T at that address. Unpacking the lock
recovers a second, tensor-dimension bill on the very same circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open Model QueryPhysical
open RowCircuitGenerator (Ticket Address address address_read recover)
open TransformReduction (Machine)
open A2TM EffectiveLibraryBits TMList
variable {L n b g : ℕ} {T V₀ : Machine} {lib : Library}
  {u : Circuit n} {l : List ℕ}

def pack (a : Address) : ℕ :=
  Nat.pair a.1 (Nat.pair (if a.2.1 then 1 else 0) a.2.2)

def unpack (b : ℕ) : Address :=
  (b.unpair.1,b.unpair.2.unpair.1 == 1,b.unpair.2.unpair.2)

def label (L : ℕ) (z : Ticket) := pack (address L z)

def unlabel (b : ℕ) := recover (unpack b)

theorem unpack_pack (a : Address) : unpack (pack a) = a := by
  rcases a with ⟨r,b,k⟩
  cases b <;> simp [pack,unpack]

theorem tag_read (L : ℕ) (z : Ticket) : unlabel (label L z) = z ∧
    (label L z).unpair.1 = PermutationNetwork.key (L^2) z.1 := by
  unfold unlabel label
  rw [unpack_pack,(address_read L z).2]
  simp [pack,address]

theorem pack_fast : Fast pack := by
  have h := fast_id (α:=Address)
  exact TMPair.pair.comp (h.fst.pair (TMPair.pair.comp
    ((h.snd.fst.branch (fast_const 1) (fast_const 0)).pair h.snd.snd)))

inductive Lock (T : Machine) : Library
  | print (b : ℕ) : Lock T (T b.unpair.1).1 b (T b.unpair.1).2

theorem literal (h : Extended (Lock T) n b u) :
    u.length = (T b.unpair.1).2.length := by
  induction h with
  | seed hh => cases hh; rfl
  | inverse _ ih => rw [dagger_cost,ih]
  | conjugate _ ih => rw [List.length_map,ih]
  | layout e _ ih => rw [Control.place_length,ih]

theorem locked_length (h : Billed (Extended (Lock T)) u g l) :
    u.length = g + (l.map (fun z => (T z.unpair.1).2.length)).sum := by
  induction h with
  | gates => simp
  | call hh => simpa using literal hh
  | seq _ _ ih hk =>
    rw [List.length_append,List.map_append,List.sum_append,ih,hk]
    omega

theorem release_one (h : Extended (Lock T) n b u)
    (hc : Billed (Extended lib) (T b.unpair.1).2 g l) :
    ∃ s, s.Perm l ∧ Billed (Extended lib) u g s := by
  induction h with
  | seed hh => cases hh; exact ⟨_,List.Perm.refl _,hc⟩
  | inverse _ ih =>
    obtain ⟨s,hp,hb⟩ := ih hc
    exact ⟨_,(List.reverse_perm s).trans hp,hb.dagger⟩
  | conjugate _ ih =>
    obtain ⟨s,hp,hb⟩ := ih hc
    exact ⟨_,hp,hb.conjugate⟩
  | layout e _ ih =>
    obtain ⟨s,hp,hb⟩ := ih hc
    exact ⟨_,hp,hb.place e⟩

theorem release (h : Billed (Extended (Lock T)) u g l)
    {f : ℕ → ℕ} {r : ℕ → List ℕ}
    (hc : ∀ b ∈ l, Billed (Extended lib) (T b.unpair.1).2 (f b) (r b)) :
    ∃ s, s.Perm (l.flatMap r) ∧ Billed (Extended lib) u (g+(l.map f).sum) s := by
  induction h with
  | gates c => exact ⟨[],List.Perm.refl _,.gates c⟩
  | call hh =>
    simpa using release_one hh (hc _ List.mem_cons_self)
  | seq _ _ ih hk =>
    obtain ⟨s,hs,h₁⟩ := ih (fun j hj => hc j (List.mem_append.mpr (.inl hj)))
    obtain ⟨t,ht,h₂⟩ := hk (fun j hj => hc j (List.mem_append.mpr (.inr hj)))
    rw [List.flatMap_append,List.map_append,List.sum_append,add_add_add_comm]
    exact ⟨_,hs.append ht,h₁.seq h₂⟩

end FourierSchur.RowEncoding

namespace FourierSchur.RowEncoding
open Model QueryPhysical
open RowCircuitGenerator (Ticket Address address restore)
open TransformReduction (Machine actual unit)
open RowHalvingPrint (decode)
open RecursionNode (volume)
variable {L n b g e : ℕ} {T V₀ : Machine} {lib : Library}
  {u : Circuit n} {l : List ℕ} {ts : Ticket → List ℕ}

def stamp (L : ℕ) (z : Ticket) : List ℕ := [label L z]

theorem all_stamps (L : ℕ) (xs : List Ticket) :
    xs.flatMap (stamp L) = xs.map (label L) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,ih]; rfl

theorem lock_shift {z : Ticket} (h : TransformReduction.actual V₀ T lib L e z l) :
    Segment (Lock T) L e z (stamp L z) := by
  intro hd
  obtain ⟨hn,act⟩ := h.2 hd
  have bear : Lock T (TransformReduction.unit T L z.1).1 (label L z)
      (TransformReduction.unit T L z.1).2 := by
    unfold TransformReduction.unit
    rw [← (tag_read L z).2]
    exact .print _
  refine ⟨?_,_,hn,hn,_,0,Nat.cast_le.mpr (Nat.zero_le _),.call (.seed bear),?_⟩
  · intro I _ f x
    exact (act I f x).1
  intro I _ f x
  exact (act I f x).2.1

theorem total_fee (xs : List Ticket) {f : Ticket → ℕ}
    (hf : ∀ z ∈ xs, f z ≤ (decode z.1).change.cap * ((L^2)^e)) :
    (xs.map f).sum ≤ volume (xs.map (restore L)) * ((L^2)^e) := by
  induction xs with
  | nil => simp [volume]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,volume,List.map_cons,List.sum_cons,
      Nat.add_mul]
    exact Nat.add_le_add (hf x List.mem_cons_self)
      (ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)))

theorem release_tape {xs : List Ticket}
    (h : Billed (Extended (Lock T)) u g l) (hp : l.Perm (xs.map (label L)))
    (hs : ∀ z ∈ xs, TransformReduction.actual V₀ T lib L e z (ts z)) :
    ∃ j s, j ≤ g + volume (xs.map (restore L)) * ((L^2)^e) ∧
      s.Perm (xs.flatMap ts) ∧ Billed (Extended lib) u j s := by
  have part (z : Ticket) (hz : z ∈ xs) :
      ∃ k : ℕ, k ≤ (decode z.1).change.cap * ((L^2)^e) ∧
        Billed (Extended lib) (TransformReduction.unit T L z.1).2 k (ts z) := by
    obtain ⟨k,hk,hb,_⟩ := (hs z hz).1.2.2.1
    exact ⟨k,hk,hb⟩
  choose! f hf using part
  let F := f ∘ unlabel
  let U := ts ∘ unlabel
  have hv : ∀ j ∈ l, Billed (Extended lib) (T j.unpair.1).2 (F j) (U j) := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hj)
    rw [(tag_read L z).2]
    simp only [F,U,Function.comp_apply,(tag_read L z).1]
    exact (hf z hz).2
  obtain ⟨s,hperm,bill⟩ := release h hv
  have hh : (l.map F).sum = (xs.map f).sum := by
    rw [(hp.map F).sum_eq,List.map_map]
    apply congrArg List.sum
    exact List.map_congr_left (fun z _ => congrArg f (tag_read L z).1)
  have perm := hperm.trans (hp.flatMap_right U)
  rw [List.flatMap_map] at perm
  refine ⟨_,s,Nat.add_le_add_left ?_ g,?_,bill⟩
  · rw [hh]
    exact total_fee _ (fun z hz => (hf z hz).1)
  · rw [show (fun z => U (label L z)) = ts by
      funext z
      exact congrArg ts (tag_read L z).1] at perm
    exact perm

end FourierSchur.RowEncoding

/-! Public request stream. Interpreting its lock list over the printer
library yields the exact invocation lengths. Reinterpreting the same
circuit over the installed library gives the full volume estimate. -/
namespace FourierSchur.RowEncoding
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Ticket Address clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity cost dispatch print_addresses)
open RecursionNode (Weighted bound_dimension scaling basis_geometry treeRate_le)
open InteractionLayerNext (Layer61)
open RowHalvingScale (Bounded)
open TransformReduction (Machine ready tape_clock serve)
open Recursion (radius)
open RowHalvingPrint (decode)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
variable {K t e : ℕ} {V₀ T : Machine}

def markers (K : ℕ) (x : Instance) := (entries K x).vals.map (label (clock K x))

theorem markers_print (K : ℕ) :
    Writes cost (query params) (fun q => code (Rows.mk (markers K q.1))) := by
  have h := fast_id (α:=ℕ × Address)
  have v := (fast_map (pack_fast.comp h.snd)).apply
    (u:=fun q : Instance × ℕ => (clock K q.1,dispatch K q.1))
    (EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => clock K q.1)
      (g:=fun q => dispatch K q.1) (RowCircuitGenerator.binary (f:=clock K)
        (RowCircuitGenerator.clock_small K).binary) (print_addresses K))
  simp only [dispatch,List.map_map,Function.comp_def] at v
  exact v

def names (K : ℕ) (x : Instance) (b : Bool) := script K x (stamp (clock K x)) b

theorem identified (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (rates : ∀ L : ℕ, 1000 ≤ L → K ≤ L^2 →
      TransformReduction.LocalRates V₀ t L v r) :
    ∃ c : ℕ, ∀ {x : Instance}, valid x →
    let L := clock K x
    let P := (L^2)^e
    let H := scaling x.1 (width x) P v * (L:ℝ)^r
    let V := 2*L^6*x.1*P
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (lib : Library) (ts : Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
      (names K x true).Perm (markers K x) ∧ (names K x true).reverse = names K x false ∧
      Billed (Extended (Lock T)) u k (names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) k (names K x false) ∧
      u.length = k + ((markers K x).map (fun z => (T z.unpair.1).2.length)).sum ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧ Bounded V (Recursion.radius x.1 (width x)*P) s ∧
      Billed (Extended lib) u j s ∧ Billed (Extended lib) (dagger u) j s.reverse ∧
      (k:ℝ) ≤ count L x.1 e c ∧ j ≤ k+V ∧
      (u.length:ℝ) ≤ count L x.1 e c + (V:ℝ)*(1+H) ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by
  obtain ⟨c,build⟩ := tree false
  refine ⟨c,?_⟩
  intro x hx L P H V D
  obtain ⟨ht,hl,_⟩ := ticks_bounds K hx
  obtain ⟨hw,hw',heq,_⟩ := cap hx
  obtain ⟨he,he'⟩ := precision hx
  obtain ⟨hu,hx',hh,hδ,hN⟩ := capacity K hx
  have h₀ : 1000 ≤ clock K x := by unfold clock; omega
  obtain ⟨_,_,hd,hm,_,_⟩ := RecursionNode.internal_precision ht (hw.trans hw') he he' hl
  obtain ⟨p,hp,_⟩ := RecursionNode.at_precision ht hw hw' he he' hl
  have hp' : RecursionNode.Tree L (depth K x) x.1 (width x) ((1:ℕ):ℝ) p := by
    simpa only [L,clock,depth,Nat.cast_one] using hp
  have hh' : 1000+64*(((1:ℕ):ℝ)+7*(depth K x:ℝ)) ≤ (L:ℝ) := by simpa only [Nat.cast_one] using hh
  obtain ⟨lib,w,hw₁,hw₂,hs⟩ := TransformReduction.host_price (e:=e) hv
    (rates _ h₀ hN) hp' hu hx' Nat.one_pos hh'
  have htape := tape_clock hp' (A:=1) rfl hu hx' hh'
  choose! ts hts using (fun z hz => serve layer hN (htape z hz) (hs z hz))
  obtain ⟨hf,hg,hr⟩ := build (ts:=stamp L) (e:=e) (lib:=Lock T) hu hx' hd hh'
    (fun z hz => lock_shift (hts z hz)) (Driver.inventory_sound L (depth K x) x.1 (width x) 1)
    (fun _ h => h)
  rw [plain_level] at hf
  have hi := hg.perm
  rw [allLogs,all_stamps] at hi
  have hbudget : 2*RecursionNode.treeRate L c (P:ℝ)*x.1 ≤ count L x.1 e c :=
    mul_le_mul_of_nonneg_right (treeRate_le h₀ c (by positivity)) (by positivity)
  have herr : Real.exp (-((1:ℕ):ℝ)*L) ≤ eps x := by simpa only [Nat.cast_one] using hδ
  obtain ⟨a,u,k,hk,hb,hbi,_,act⟩ := both (upgrade hf hbudget herr)
  obtain ⟨j,s,hj,hperm,bill⟩ := release_tape hb hi hts
  have ln := locked_length hb
  rw [(hi.map (fun z => (T z.unpair.1).2.length)).sum_eq] at ln
  obtain ⟨vol,rad⟩ := basis_geometry hp' hw hw' hm hx' (by norm_num) hh'
  rw [← RowCircuitGenerator.tape_eq hp' hu] at vol rad
  have jmax : j ≤ k+V := hj.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ vol) k)
  have hvol : Bounded V (Recursion.radius x.1 (width x)*P) s :=
    bound_logs (fun f => (hperm.map f).sum_eq) hts vol rad
  have hH : 0 ≤ H := by
    have := Recursion.radius_nonneg x.1 (width x)
    unfold H scaling
    positivity
  have fee := (hw₁.extend.billed bill).trans
    (add_le_add (show (j:ℝ) ≤ (k:ℝ)+V by exact_mod_cast jmax)
      ((bound_dimension s hvol.2 hw₂).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hvol.1) hH)))
  unfold D
  rw [← task_cap hx]
  simp only [names,script,Driver.output,entries,markers,heq]
  refine ⟨lib,ts,a,u,k,j,s,hts,hi,hr,hb,?_,ln,hperm,hvol,bill,bill.dagger,hk,jmax,?_,act⟩
  · rw [hr] at hbi
    exact hbi
  · linarith only [fee,hk]

end FourierSchur.RowEncoding

end
end

-- Row Circuit Generator Bank
section

/-! A common-width gate stream for the chronological list of basis
invocations. Embedding keeps every active address and every gate record.
No routing between consecutive invocations is implicit. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Computability Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters Stream)
open SmallUniform (widen widenLayout widen_length widen_run)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {w : ℕ → ℕ} {C : ∀ j, Circuit (w j)} {m N : ℕ}

def register (w : ℕ → ℕ) (as : List Address) : ℕ :=
  max (SmallCycleControl.registers 0) (largest (as.map (fun a => w a.1)))

theorem fits (w : ℕ → ℕ) {as : List Address} {a : Address} (ha : a ∈ as) :
    w a.1 ≤ register w as := by
  have h : w a.1 ∈ as.map (fun z => w z.1) := List.mem_map.mpr ⟨a,ha,rfl⟩
  exact ((largest_spec h).2 _ h).trans (le_max_right _ _)

def lineGate (C : ∀ j, Circuit (w j)) (N : ℕ) (a : Address) : Circuit N :=
  if h : w a.1 ≤ N then widen h (gates C a) else []

def block (C : ∀ j, Circuit (w j)) (N : ℕ) (as : List Address) : Circuit N :=
  as.flatMap (lineGate C N)

theorem line_run (C : ∀ j, Circuit (w j)) (a : Address) (ha : w a.1 ≤ N)
    (v : Space (w a.1)) :
    run (lineGate C N a) (ReachPad ha v) = ReachPad ha (run (gates C a) v) := by
  rw [lineGate,dif_pos ha,widen_run]

theorem block_length (C : ∀ j, Circuit (w j)) (as : List Address)
    (h : ∀ a ∈ as, w a.1 ≤ N) :
    (block C N as).length = (as.map (fun a => (C a.1).length)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change (lineGate C N a ++ block C N as).length = _
    rw [List.length_append,lineGate,dif_pos (h a List.mem_cons_self),widen_length,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),List.map_cons,List.sum_cons]
    unfold gates
    split <;> simp only [dagger_cost]

theorem stream_widen (h : m ≤ N) (S : List (Slot m)) (p : ℕ) :
    Stream p (widen h (S.map Slot.g)) (S.flatMap fun s => s.tape p) := by
  induction S with
  | nil => exact Stream.empty p N
  | cons s t ih =>
    refine Stream.cons (g:=Control.placeGate (widenLayout h) s.g) ?_ ih
    have he : SmallUniform.reroute id (TMAdjoint.packet s p) = s.tape p := by
      unfold Slot.tape
      rw [TMMatrix.record_eq]
      change (if decide (s.g.active = 2) then [Γ'.bra] ++ unsigned 2 ++
          (unsigned (TMParse.wire s.g 0) ++ unsigned (TMParse.wire s.g 1))
        else [Γ'.bra] ++ unsigned 1 ++ unsigned (TMParse.wire s.g 0)) ++
          code (s.read p) ++ [Γ'.ket] = _
      rcases s.g.arity with h₁|h₂
      · rw [if_neg (by simp [h₁]),(TMParse.one_heading s.g h₁).1]
      · rw [if_pos (by simp [h₂]),TMParse.two_heading s.g h₂]
    change Describes p (Control.placeGate (widenLayout h) s.g) (s.tape p)
    rw [←he]
    exact SmallUniform.placed_record _ id (fun _ => rfl) _ _

def body (ds : Rows Tape) := ds.vals.flatMap TMParse.rest

theorem body_fast : Fast body :=
  (fast_emit (TMParse.rest_fast.comp (fast_id (α:=Rows Tape × Tape)).snd)).comp
    ((fast_id (α:=Rows Tape)).pair (fast_id (α:=Rows Tape)))

def header (ds : Rows Tape) :=
  max (SmallCycleControl.registers 0) (largest (ds.vals.map TMParse.number))

theorem header_fast : Fast header :=
  SmallUniform.max_fast (fast_const (SmallCycleControl.registers 0)) (largest_fast.comp
    (TMWord.fast_map_each TMParse.number_fast))

theorem block_stream (C : ∀ j, Circuit (w j)) (S : ∀ a : Address, List (Slot (w a.1)))
    (hS : ∀ a, (S a).map Slot.g = gates C a) (as : List Address)
    (h : ∀ a ∈ as, w a.1 ≤ N) (p : ℕ) :
    Stream p (block C N as) (body (Rows.mk (as.map fun a => description (S a) p))) := by
  induction as with
  | nil => exact Stream.empty p N
  | cons a as ih =>
    change Stream p (lineGate C N a ++ block C N as)
      (TMParse.rest (description (S a) p) ++ body (Rows.mk (as.map fun b => description (S b) p)))
    rw [lineGate,dif_pos (h a List.mem_cons_self),← hS,description,TMParse.rest_unsigned]
    exact (stream_widen _ _ _).append (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Generated Call
section

/-! # One physical circuit family indexed by capacity, width promise, and reciprocal error -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

variable {ok : ℕ → ℕ → Prop} {cost : ℕ → ℕ → ℝ}
variable {width : Instance → ℕ} {circ : ∀ x, Circuit (width x)}
variable {cut : ∀ n : ℕ, ℕ → Pairs n → Prop}

def rootKey (x : Instance) := coherentRequest (Nat.pair x.1 x.2.2)
theorem rootKey_fast : Fast (fun z => rootKey (callParse z)) :=
  coherentRequest_fast.comp (fast_two (f:=Nat.pair) TMPair.pair
    TMPair.unpair.fst (TMPair.unpair.snd.comp TMPair.unpair.snd))

def rootWidth (x : Instance) := rawWidth (rootKey x)
def rootQFT (x : Instance) : Circuit (rootWidth x) := rawCapacity (rootKey x)

theorem rootQFT_print : Uniform params rootWidth rootQFT :=
  uniform_instance rawCapacity_print (f:=rootKey) rootKey_fast
theorem rootFit (x : Instance) : W x.1 ≤ rootWidth x := by
  have h := rawFit (rootKey x)
  have he : (rootKey x).unpair.1=x.1 := by simp [rootKey,coherentRequest]
  exact (congrArg W he).symm.trans_le h

theorem rootFromBase (ht : 10≤x.2.2) (h : BaseAt x.1 (reciprocal x.2.2) G δ) :
    PacketBoth (rootFit x) (rootQFT x) G δ := by
  have he : rootKey x = baseCall x.1 (reciprocal x.2.2) :=
    coherentRequest_eq x.1 (by omega)
  have hm := rootFit x
  change W x.1 ≤ rawWidth (rootKey x) at hm
  change PacketBoth hm (rawCapacity (rootKey x)) G δ
  revert hm
  rw [he]
  exact fun _ => h

theorem rootCost (hn : 2≤x.1) (ht : 10≤x.2.2) (hA : 0<A) (s : ℕ) :
    A*(x.1:ℝ)^4*Real.log (x.1/reciprocal x.2.2)^s ≤
      targetCost (fun n _ => (n:ℝ)^4) A ((s+1:ℕ):ℝ) x := by
  have hl : 2 ≤ Real.log (2 * (x.1:ℝ) * x.2.2) := by
    simpa only [inputLog_eq,denominator,Nat.cast_mul,Nat.cast_ofNat] using inputLog_lower hn ht
  have ht' : 1≤(x.1:ℝ)*x.2.2 := by exact_mod_cast (by nlinarith : 1≤x.1*x.2.2)
  have hh := Real.log_le_log (show 0<(x.1:ℝ)*x.2.2 by linarith)
    (show (x.1:ℝ)*x.2.2 ≤ 2*(x.1:ℝ)*x.2.2 by linarith)
  rw [recip_log x.1 (by omega : 0<x.2.2),targetCost,Real.rpow_natCast,mul_comm A,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (Real.log_nonneg ht') hh s).trans
      (pow_le_pow_right₀ (by linarith) (by omega))) hA.le) (by positivity)

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Fill
section

/-! Pay for unary traversal with exactly two cancelling gates per unit
of valid root capacity. On invalid instances this list is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters Stream)
open SmallUniform (widen widen_length)
open SmallCycleControl (bits registers)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {N : ℕ}

def probe (i : ℕ) : Circuit (registers i) := [SmallErase.tilt (bits i)]

def cancel (i : ℕ) := probe i ++ dagger (probe i)
def padding (h : registers 0 ≤ N) (n : ℕ) :=
  (List.replicate n (widen h (cancel 0))).flatten

theorem cancel_size (i : ℕ) : (cancel i).length = 2 := by
  rw [cancel,List.length_append,dagger_cost]
  rfl

theorem padding_size (h : registers 0 ≤ N) (n : ℕ) : (padding h n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [padding,List.replicate_succ,List.flatten_cons,List.length_append,widen_length,
      cancel_size,← padding,ih]
    omega

theorem padding_run (h : registers 0 ≤ N) (n : ℕ) (v : Space N) :
    run (padding h n) v = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [padding,List.replicate_succ,List.flatten_cons,← padding,run_append]
    change run (padding h n) (run (widen h (probe 0) ++ dagger (widen h (probe 0))) v) = v
    rw [run_append,run_dagger,LinearIsometryEquiv.symm_apply_apply,ih]

theorem padding_stream (h : registers 0 ≤ N) (n p : ℕ) (S : List (Slot (registers 0)))
    (hS : S.map Slot.g = cancel 0) :
    Stream p (padding h n) (List.replicate n (TMParse.rest (description S p))).flatten := by
  induction n with
  | zero => exact Stream.empty p N
  | succ n ih =>
    rw [padding,List.replicate_succ,List.flatten_cons,← padding,
      List.replicate_succ,List.flatten_cons,← hS]
    exact (show Stream p (widen h (S.map Slot.g)) (TMParse.rest (description S p)) from by
      rw [description,TMParse.rest_unsigned]
      exact stream_widen _ _ _).append ih

theorem output_cancel :
    ∃ S : List (Slot (registers 0)), S.map Slot.g = cancel 0 ∧
      Writes cost (query params) (fun q => TMParse.rest (description S q.2)) := by
  have hu : Model.Generation.Uniform parameters registers cancel :=
    TMAdjoint.uniform_append SmallEraseTM.uniform_tilt SmallEraseTM.uniform_tilt_inverse
  obtain ⟨S,hS,hw⟩ := SKInput.input cancel hu
  let fee := fun q : Instance × ℕ => cost q + 2
  have hp := public_bits.reindex id X (v:=fee)
    (fun q => by rw [eval_X]; exact Nat.le_add_right _ _)
  have h := TMRequestTable.row (params:=parameters) (C:=cancel)
    (i:=fun _ : Instance × ℕ => 0) (p:=Prod.snd) S hw
    (hp.then_apply (Poly.const _)) hp (fun q => by rw [cancel_size]; exact Nat.le_add_left _ _)
  refine ⟨S 0,hS 0,TMParse.rest_fast.apply
    (u:=fun q : Instance × ℕ => description (S 0) q.2) ?_⟩
  exact h.reindex id (X+2) (fun q => by
    rw [Polynomial.eval_add,eval_X,Polynomial.eval_ofNat]; exact le_rfl)

theorem output_padding :
    ∃ y, Writes cost (query params) y ∧
      ∀ (q : Instance × ℕ) (N : ℕ) (h : registers 0 ≤ N),
        Stream q.2 (padding h (natural q.1)) (y q) := by
  obtain ⟨S,hS,hs⟩ := output_cancel
  let t := fun q : Instance × ℕ => List.replicate (natural q.1) false
  let f := fun q : Instance × ℕ => TMParse.rest (description S q.2)
  have ht : Writes cost (query params) (fun q => code (t q)) := by
    simp only [t,unary_code]
    exact bounded (f:=natural) natural_fast (fun _ => le_rfl)
  have hi := fast_id (α:=List Bool × Tape)
  have hr := (TMPlaceCore.replicate hi.fst hi.snd).apply
    (u:=fun q : Instance × ℕ => (t q,f q))
    (EffectiveLibraryInteger.tuple (f:=t) (g:=f) ht hs)
  simp only [t,List.length_replicate] at hr
  exact ⟨_,hr,fun q _ h => padding_stream h _ _ S hS⟩

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Chronology Generated Scope
section

/-! # Uniform coherent direct transforms in the precise full, narrow, and short encodings -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

variable {x : Instance}

variable {ok : ℕ → ℕ → Prop} {cost : ℕ → ℕ → ℝ}
variable {width : Instance → ℕ} {circ : ∀ x, Circuit (width x)}
variable {cut : ∀ n : ℕ, ℕ → Pairs n → Prop}

theorem uniform_root_bounds :
    Fast (fun z => rootWidth (callParse z)) ∧ Uniform params rootWidth rootQFT ∧
    Uniform params rootWidth (fun x => dagger (rootQFT x)) ∧
    ∃ J c : ℝ, 0<J ∧ 0<c ∧ ∀ x : Instance, 2≤x.1 → 10≤x.2.2 →
      PacketBoth (rootFit x) (rootQFT x)
        (targetCost (fun n _ => (n:ℝ)^4) J c x) (reciprocal x.2.2) := by
  obtain ⟨_,_,K,hK,s,h⟩ := coherent_direct
  refine ⟨rawWidth_fast.comp rootKey_fast,rootQFT_print,TMAdjoint.uniform_dagger rootQFT_print,
    K,((s+1:ℕ):ℝ),hK,by positivity,?_⟩
  intro x hn ht
  have ht' : (10:ℝ)≤x.2.2 := by exact_mod_cast ht
  have hd : 0<reciprocal x.2.2 := by unfold reciprocal; positivity
  have hu : reciprocal x.2.2 ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) ht'
  exact (rootFromBase ht (h x.1 _ hn hd hu)).mono (rootCost hn ht hK s) le_rfl

theorem uniform_generated_capacity :
    ∃ J c : ℝ, 0<J ∧ 0<c ∧ ∀ cut : ∀ n : ℕ, ℕ → Pairs n → Prop,
      FourierSchur.Uniform.generated (cutTask cut) (fun n _ => 2≤n)
        (fun n _ => (n:ℝ)^4) J c := by
  obtain ⟨_,h,_,J,c,hJ,hc,hu⟩ := uniform_root_bounds
  exact ⟨J,c,hJ,hc,fun _ => generated_cut rootFit h hu⟩

theorem coherent_direct_generated :
    ∃ J c : ℝ, 0<J ∧ 0<c ∧
      FourierSchur.Uniform.generated (fun n _ => full Main.data n) (fun n _ => 2≤n)
        (fun n _ => (n:ℝ)^4) J c ∧
      FourierSchur.Uniform.generated (narrow Main.data) (fun n _ => 2≤n)
        (fun n _ => (n:ℝ)^4) J c ∧
      FourierSchur.Uniform.generated (short Main.data) (fun n _ => 2≤n)
        (fun n _ => (n:ℝ)^4) J c := by
  obtain ⟨J,c,hJ,hc,h⟩ := uniform_generated_capacity
  exact ⟨J,c,hJ,hc,h (fun _ _ _ => True),
    h (fun _ w l => Tableaux.width l.2.1 ≤ w),h (fun _ w l => Tableaux.height l.2.1 ≤ w)⟩

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Machine
section

/-! Uniform description of the entire sequence of physical basis
invocations, in either direction. No arbitrary orientation or rounding
witness is read from the input. The adjoint is the same list reversed
with adjointed gates. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters Stream)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {w : ℕ → ℕ} {C : ∀ j, Circuit (w j)}

def common (K : ℕ) (w : ℕ → ℕ) (x : Instance) :=
  register w (dispatch K x).vals

theorem common_fit (K : ℕ) (w : ℕ → ℕ) (x : Instance) :
    SmallCycleControl.registers 0 ≤ common K w x := le_max_left ..

def machine (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) : Circuit (common K w x) :=
  padding (common_fit K w x) (natural x) ++
    block C (common K w x) (dispatch K x).vals

theorem machine_length (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) :
    (machine K C x).length = 2*natural x + volume K C x := by
  rw [machine,List.length_append]
  exact congrArg₂ Nat.add (padding_size (common_fit K w x) _)
    (block_length C _ (N:=common K w x) (fun _ h => fits w h))

theorem machine_run (K : ℕ) (C : ∀ j, Circuit (w j)) (x : Instance) :
    run (machine K C x) = run (block C (common K w x) (dispatch K x).vals) := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [machine,run_append,padding_run]

theorem machine_empty (K : ℕ) (C : ∀ j, Circuit (w j)) {x : Instance}
    (h : valid x = false) : machine K C x = [] := by
  rw [←List.length_eq_zero_iff,machine_length]
  simp [natural,h,volume,empty_dispatch K h]

theorem header_eq (K : ℕ) (S : ∀ a : Address, List (Slot (w a.1))) (q : Instance × ℕ) :
    header (Rows.mk ((dispatch K q.1).vals.map fun a => description (S a) q.2)) =
      common K w q.1 := by
  simp only [header,common,register,List.map_map,Function.comp_def,description,
    TMParse.number_unsigned]

theorem uniform_machine (K : ℕ) (hu : Model.Generation.Uniform parameters w C) :
    Model.Generation.Uniform params (common K w) (machine K C) ∧
    Model.Generation.Uniform params (common K w) (fun x => dagger (machine K C x)) := by
  suffices h : Model.Generation.Uniform params (common K w) (machine K C) from
    ⟨h,TMAdjoint.uniform_dagger h⟩
  obtain ⟨S,hS,hw⟩ := emit K hu
  obtain ⟨y,hy,hs⟩ := output_padding
  let d (q : Instance × ℕ) := Rows.mk ((dispatch K q.1).vals.map fun a => description (S a) q.2)
  have hh := (TMPlaceCore.fast_unsigned.comp header_fast).apply (u:=d) hw
  have hb := body_fast.apply (u:=d) hw
  have hp : Writes (chargeAll K C) (query params) y :=
    hy.reindex id X (fun q => by rw [eval_X]; exact Nat.le_add_right _ _)
  have he : Writes (charge params (machine K C)) (query params)
      (fun q => unsigned (header (d q)) ++ (y q ++ body (d q))) := by
    refine (hh.append (hp.append hb)).reindex id X ?_
    intro q
    simp only [id,eval_X,chargeAll,cost,charge,machine_length]
    omega
  apply (uniform_iff _ _).mpr
  refine ⟨_,he,?_⟩
  intro q
  have ht : Stream q.2 (machine K C q.1) (y q ++ body (d q)) :=
    (hs q (common K w q.1) (common_fit K w q.1)).append
      (block_stream C S hS _ (fun _ h => fits w h) q.2)
  obtain ⟨ts,hd,ht⟩ := ht
  exact ⟨ts,hd,congrArg₂ List.append (congrArg unsigned (header_eq K S q)) ht⟩

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Leaf
section

/-! Actual directly generated gates in the whole small-capacity regime.
The logarithmic exponent absorbs the extra three powers of capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open SmallUniform (PacketBoth rootWidth rootQFT rootFit targetCost callParse)
open Recursion (weight weight_lower)
open Model (dagger)
open EffectiveLibraryBits A2TM
variable {x : Instance} {p : ℝ}

def factor (K : ℕ) : ℝ := 2000*(8+K)

theorem factor_pos (K : ℕ) : 0 < factor K := by unfold factor; positivity

theorem clock_budget (K : ℕ) (h : valid x) : (clock K x:ℝ) ≤ factor K * logSize x := by
  have ht := (ticks_bounds K h).2.2
  unfold clock factor
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

theorem leaf_price (hp : 0 < p) (K : ℕ) (h : valid x)
    (hl : x.1 ≤ ((clock K x)^5)^4) {J : ℝ} (hJ : 0 < J) (c : ℝ) :
    targetCost (fun n _ => (n:ℝ)^4) J c x ≤
      targetCost (weight p) (factor K ^ 60 * J) (60 + c) x := by
  have hw := (valid_iff x).mp h
  have hm : (x.1:ℝ) ≤ weight p x.1 x.2.1 := weight_lower hp (by omega) hw.2.1
  have hx : 0 ≤ logSize x := zero_le_one.trans (logSize_ge h)
  have h₁ : (x.1:ℝ)^3 ≤ (factor K * logSize x)^60 := by
    have h₂ : (x.1:ℝ) ≤ (((clock K x:ℝ)^5)^4) := by exact_mod_cast hl
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 3).trans ?_
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (clock_budget K h) 60
  change (x.1:ℝ)^4 * (J * logSize x ^ c) ≤
    weight p x.1 x.2.1 * ((factor K ^ 60 * J) * logSize x ^ ((60:ℝ)+c))
  have ht : (x.1:ℝ)^4 ≤ weight p x.1 x.2.1 * (factor K * logSize x)^60 := by
    rw [show (x.1:ℝ)^4 = x.1*(x.1:ℝ)^3 by ring]
    exact mul_le_mul hm h₁ (by positivity) ((Nat.cast_nonneg _).trans hm)
  apply (mul_le_mul_of_nonneg_right ht (show 0 ≤ J * logSize x ^ c by positivity)).trans_eq
  rw [mul_pow,Real.rpow_add (zero_lt_one.trans_le (logSize_ge h)),
      show logSize x ^ (60:ℝ) = logSize x ^ (60:ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (logSize x) 60]
  ring

theorem direct (K : ℕ) (hp : 0 < p) :
    Fast (fun z => rootWidth (callParse z)) ∧
    Model.Generation.Uniform params rootWidth rootQFT ∧
    Model.Generation.Uniform params rootWidth (fun x => dagger (rootQFT x)) ∧
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧ ∀ x : Instance, valid x →
      x.1 ≤ ((clock K x)^5)^4 →
      PacketBoth (rootFit x) (rootQFT x) (targetCost (weight p) J c x) (eps x) := by
  obtain ⟨hw,hf,hr,J,c,hJ,hc,ht⟩ := SmallUniform.uniform_root_bounds
  have hf' := factor_pos K
  refine ⟨hw,hf,hr,factor K ^ 60 * J,60+c,by positivity,by positivity,?_⟩
  intro x hx hm
  obtain ⟨hn,_,hq⟩ := (valid_iff x).mp hx
  exact (ht x hn hq).mono (leaf_price hp K hx hm hJ c) le_rfl

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Scope
section

/-! Uniform.generated with the narrow weight in the direct root regime.
The domain is independent of the requested accuracy, by monotonicity. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance generated)
open GateBounds (narrow)
open Recursion (weight)
open SmallUniform (rootFit generated_cut)
variable {x : Instance} {τ : ℝ}

def leafScope (K n W : ℕ) :=
  2 ≤ n ∧ 1 ≤ W ∧ n ≤ ((clock K (n,W,10))^5)^4

theorem clock_mono (K : ℕ) (h : valid x) :
    clock K (x.1,x.2.1,10) ≤ clock K x := by
  obtain ⟨hn,hw,hq⟩ := (valid_iff x).mp h
  have h' : valid (x.1,x.2.1,10) := (valid_iff _).mpr ⟨hn,hw,le_rfl⟩
  simp only [clock,ticks,natural,reciprocal,if_pos h,if_pos h',RecursionNodePrint.bits]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ hq)) _) _)

theorem narrow_leaf (K : ℕ) (hτ : Rank.omega < τ) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
      generated (narrow Main.data) (leafScope K) (weight (τ-2)) J c := by
  obtain ⟨_,hf,_,J,c,hJ,hc,h⟩ := direct K (sub_pos.mpr (Rank.two_le_omega.trans_lt hτ))
  refine ⟨J,c,hJ,hc,generated_cut (cut:=fun _ w l => Tableaux.width l.2.1 ≤ w)
    rootFit hf ?_⟩
  intro x hx hq
  obtain ⟨hn,hw,hl⟩ := hx
  have hv := (valid_iff x).mpr ⟨hn,hw,hq⟩
  exact h x hv (hl.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (clock_mono K hv) 5) 4))

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Terminal
section

/-! Accuracy of every direct transform inside the recursive tree. The
same binary denominator works at all depths. Its bit count is quadratic
in the root scale. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallUniform (PacketBoth rootQFT rootFit targetCost)
open RecursionNodePrint (Record table usable usable_iff child_usable)
variable {L n W d A : ℕ} {r : Record} {x : Instance}

def den (L : ℕ) : ℕ := 2^(2*L^2)
def terminal (L : ℕ) (r : Record) : Instance := (r.1,r.2.1,den L)

theorem den_fast {α : Type} [Data α] {l : α → ℕ} (h : Small l) :
    Fast (fun a => den (l a)) := by
  simp only [den,sq]
  exact A2TMSqrt.power ((Small.const 2).mul (h.mul h))

theorem den_bounds (hL : 100 ≤ L) :
    10 ≤ den L ∧ (L:ℝ)^2 ≤ Real.log (den L) := by
  have hl : 100 ≤ L^2 := hL.trans (Nat.le_self_pow (by decide) _)
  refine ⟨(by decide : 10 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  rw [den,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sq_nonneg (L:ℝ)),sq_nonneg (L:ℝ)]

theorem terminal_size (h : usable L r.1 r.2.1) (hn : 2 ≤ r.1) (ha : r.2.2.1 ≤ L) :
    valid (terminal L r) ∧ logSize (terminal L r) ≤ 5*(L:ℝ)^2 ∧
      eps (terminal L r) ≤ Real.exp (-(r.2.2.1:ℝ)*L) := by
  obtain ⟨hL,hw,_,hm⟩ := (usable_iff ..).mp h
  obtain ⟨hd,hl⟩ := den_bounds hL
  refine ⟨(valid_iff _).mpr ⟨hn,hw,hd⟩,?_,?_⟩
  · have ha : 2*r.1*den L ≤ 2^(5*L^2) := by
      have hh := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L
      refine (Nat.mul_le_mul_right (den L) (Nat.mul_le_mul_left 2 hm)).trans ?_
      rw [den,show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_succ',← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hu : 2*(r.1:ℝ)*den L ≤ 2^(5*L^2) := by exact_mod_cast ha
    change Real.log (2*(r.1:ℝ)*den L) ≤ _
    have hh := Real.log_le_log (by positivity) hu
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  · have hu : (r.2.2.1:ℝ)*L ≤ Real.log (den L) := by
      rw [sq] at hl
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (Nat.cast_nonneg _)).trans hl
    change 1/(den L:ℝ) ≤ _
    rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.le_log_iff_exp_le (by positivity)).mp hu)

theorem record_scale (h : usable L n W) (hn : 2 ≤ n) (ha : A+7*d ≤ L)
    (hr : r ∈ RecursionNodePrint.table L d n W A) : 2 ≤ r.1 ∧ r.2.2.1 ≤ L := by
  induction d generalizing n W A with
  | zero =>
    rw [RecursionNodePrint.table,RecursionNodePrint.line_valid h] at hr
    change r ∈ [RecursionNodePrint.record L n W A] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨hn,by change A ≤ L; omega⟩
  | succ d ih =>
    rw [RecursionNodePrint.table_next h] at hr
    rcases List.mem_append.mp hr with hh|hh
    · obtain rfl := List.mem_singleton.mp hh
      exact ⟨hn,by change A ≤ L; omega⟩
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp hh
    obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp h
    exact ih (child_usable h hi).1 (((RecursionNode.valid_children hl hw hw' hm).2.1 i hi).1)
      (A:=A+7) (by omega) hr

end FourierSchur.RowCircuitGenerator

end
end

-- Transform Reduction Public
section

/-! Binary public inputs select the same exact T-gates as the gate
analysis, at length including the two padding runs. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open RowCircuitGenerator (valid natural width address eps ticks clock depth dispatch entries tape
  precision cap ticks_bounds capacity task_cap weight_cap logSize clock_budget factor factor_pos)
open InteractionLayerNext (Printed Layer61)
open Recursion (weight radius_nonneg)
open RecursionNode (scaling lift_dimension)
open FourierSchur.Uniform (Instance params)
open SmallUniform (targetCost)
open GateBounds (narrow)
open Model (Circuit)
variable {V T : Machine} {t N₀ e : ℕ} {x : Instance}

abbrev widths (T : Machine) (j : ℕ) := (T j).1
abbrev data (T : Machine) (j : ℕ) : Circuit (widths T j) := (T j).2

def streamCost (T : Machine) (K : ℕ) (x : Instance) :=
  2*natural x + RowCircuitGenerator.volume K (data T) x

theorem stream_eq (K : ℕ) (T : Machine) (h : valid x) :
    let L := clock K x
    let zs := tape L (depth K x) x.1 (width x) 1
    streamCost T K x = 2*x.1 + (zs.map (lengthAt T L)).sum := by
  intro L zs
  simp only [streamCost,← RowCircuitGenerator.volume_gates,dispatch,entries,
    (cap h).2.2.1,List.map_map]
  rfl

theorem streams_empty (K : ℕ) (T : Machine) (h : valid x = false) :
    streamCost T K x = 0 := by
  simp [streamCost,natural,h,RowCircuitGenerator.volume,RowCircuitGenerator.empty_dispatch K h]

theorem padded_cost {m n V L : ℕ} {P : ℝ} (hL : 3 ≤ L) (b : ℕ)
    (hV : V ≤ 2*L^6*n) (hP : 0 ≤ P) (hm : (m:ℝ) ≤ V*P) :
    ((2*n+m:ℕ):ℝ) ≤ n*(L:ℝ)^(b+7)*(1+P) := by
  have hl : (3:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (1:ℝ) ≤ L := by linarith
  have ha : (2:ℝ) ≤ (L:ℝ)^(b+7) :=
    (by linarith : (2:ℝ) ≤ L).trans (le_self_pow₀ h₁ (by omega))
  have hb : (2:ℝ) ≤ (L:ℝ)^(b+1) :=
    (by linarith : (2:ℝ) ≤ L).trans (le_self_pow₀ h₁ (by omega))
  have hu : (V:ℝ) ≤ n*(L:ℝ)^(b+7) := by
    calc
      _ ≤ 2*(L:ℝ)^6*n := by exact_mod_cast hV
      _ ≤ (L:ℝ)^(b+1)*(L:ℝ)^6*n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
      _ = _ := by rw [← pow_add,mul_comm]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add,mul_one,mul_comm (2:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
    (hm.trans (mul_le_mul_of_nonneg_right hu hP))

theorem public_bounds (layer : Layer61 V T t N₀ e) {v : ℝ} (hv : 0 ≤ v) (r : ℕ) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
    ∀ x : Instance, valid x →
    let L := clock N₀ x
    LocalRates V t L v r →
      (streamCost T N₀ x:ℝ) ≤ targetCost (weight v) J c x ∧
      (narrow Main.data x.1 x.2.1).both (targetCost (weight v) J c x) (eps x) := by
  obtain ⟨b,build⟩ := direct layer
  let d := b+7+2*e*(1+⌈v⌉₊)+r+1
  have hd : 0 < d := by unfold d; omega
  refine ⟨factor N₀ ^ d,d,pow_pos (factor_pos N₀) _,Nat.cast_pos.mpr hd,?_⟩
  intro x hx L hs
  obtain ⟨hu,hlog,_⟩ := ticks_bounds N₀ hx
  obtain ⟨hw,hw',_⟩ := cap hx
  obtain ⟨he,he'⟩ := precision hx
  obtain ⟨hok,hsize,hwide,_,hN⟩ := capacity N₀ hx
  have hl : 3 ≤ L := by unfold L clock; omega
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  let P := (L^2)^e
  let K := scaling x.1 (width x) P v*(L:ℝ)^r
  have hn := radius_nonneg x.1 (width x)
  have hK : 0 ≤ K := by unfold K scaling; positivity
  obtain ⟨p,tree,_,hvol,_,run⟩ := build hu hw hw' he he' hlog hN
  have ht : RecursionNode.Tree L (depth N₀ x) x.1 (width x) ((1:ℕ):ℝ) p := by
    rw [Nat.cast_one]
    exact tree
  obtain ⟨lib,w,hwgt,hprice,hs'⟩ := host_price (e:=e) hv hs ht hok hsize Nat.one_pos
    (by simpa only [Nat.cast_one] using hwide)
  obtain ⟨_,_,_,hlength,⟨a,C,hC,hgood⟩,hc⟩ := run hK hwgt
    hprice hs'
  have hgoal : x.1*(L:ℝ)^(b+7)*(1+P*(1+K)) ≤ targetCost (weight v) (factor N₀ ^ d) d x := by
    refine (absorb hl hw hw' hv (b+7) e r).trans ?_
    change weight v x.1 (width x) * (L:ℝ)^d ≤
      weight v x.1 x.2.1 * (factor N₀ ^ d * logSize x ^ (d:ℝ))
    rw [← weight_cap hx v,Real.rpow_natCast,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (clock_budget N₀ hx) d)
      (by unfold weight; positivity)
  constructor
  · rw [stream_eq N₀ T hx]
    exact (padded_cost hl b hvol (by positivity : 0 ≤ (P:ℝ)*(1+K)) hlength).trans hgoal
  · rw [← task_cap hx]
    refine ⟨a,C,(hC.trans hc).trans (le_trans ?_ hgoal),hgood⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h₁ (by omega : b ≤ b+7)) (Nat.cast_nonneg _)) (by positivity)

end FourierSchur.TransformReduction

end
end

-- Row Circuit Generator Terminal Cost
section

/-! The direct-transform budget holds with a single polynomial for
all terminal records, including those whose exponent changes by depth. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open SmallUniform (PacketBoth rootQFT rootFit targetCost)
open RecursionNodePrint (Record table usable usable_iff all_records)
variable {L n W d A : ℕ} {r : Record} {x : Instance}

theorem direct_price {J c : ℝ} (hJ : 0 < J) (hx : valid x)
    (hm : x.1 ≤ ((L^5)^4)) (hl : logSize x ≤ 5*(L:ℝ)^2) :
    targetCost (fun n _ => (n:ℝ)^4) J c x ≤
      (x.1:ℝ)*(J*5^⌈c⌉₊)*(L:ℝ)^(60+2*⌈c⌉₊) := by
  have hn : (x.1:ℝ)^3 ≤ (L:ℝ)^60 := by
    have hh : (x.1:ℝ) ≤ ((L:ℝ)^5)^4 := by exact_mod_cast hm
    have he := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 3
    rw [←pow_mul,←pow_mul] at he
    exact he
  have hl' : logSize x ^ c ≤ (5*(L:ℝ)^2)^⌈c⌉₊ := by
    refine (Real.rpow_le_rpow_of_exponent_le (logSize_ge hx) (Nat.le_ceil c)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans (logSize_ge hx)) hl _
  change (x.1:ℝ)^4 * (J * logSize x ^ c) ≤ _
  have h₄ : (x.1:ℝ)^4 ≤ x.1*(L:ℝ)^60 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have hh : 0 ≤ logSize x := zero_le_one.trans (logSize_ge hx)
  refine (mul_le_mul h₄ (mul_le_mul_of_nonneg_left hl' hJ.le) (by positivity)
    (by positivity)).trans_eq ?_
  rw [pow_add,pow_mul,mul_pow]
  ring

theorem terminal_bounds :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ {n W L d A : ℕ}, usable L n W →
      2 ≤ n → A+7*d ≤ L →
      ∀ r ∈ table L d n W A, r.1 ≤ ((L^5)^4) →
        PacketBoth (rootFit (terminal L r)) (rootQFT (terminal L r))
          ((r.1:ℝ)*J*(L:ℝ)^e) (Real.exp (-(r.2.2.1:ℝ)*L)) := by
  obtain ⟨_,_,_,J,c,hJ,_,h⟩ := SmallUniform.uniform_root_bounds
  refine ⟨J*5^⌈c⌉₊,60+2*⌈c⌉₊,by positivity,?_⟩
  intro n W L d A hu hn ha r hr hm
  obtain ⟨h₂,hA⟩ := record_scale hu hn ha hr
  obtain ⟨hv,hl,he⟩ := terminal_size (all_records hu d A r hr).1 h₂ hA
  exact (h (terminal L r) h₂ ((valid_iff _).mp hv).2.2).mono
    (direct_price hJ hv hm hl) he

theorem terminal_public :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ∀ r ∈ (traversal K x).vals, r.1 ≤ ((clock K x)^5)^4 →
        PacketBoth (rootFit (terminal (clock K x) r)) (rootQFT (terminal (clock K x) r))
          ((r.1:ℝ)*J*(clock K x:ℝ)^e) (Real.exp (-(r.2.2.1:ℝ)*clock K x)) := by
  obtain ⟨J,e,hJ,ht⟩ := terminal_bounds
  refine ⟨J,e,hJ,?_⟩
  intro K x h
  simp only [traversal,(cap h).2.2.1]
  have ha : 1+7*depth K x ≤ clock K x := by
    obtain ⟨hx,_⟩ := ticks_bounds K h
    unfold clock depth
    omega
  exact ht (capacity K h).1 ((valid_iff _).mp h).1 ha

end FourierSchur.RowCircuitGenerator

end
end

-- Transform Reduction Machine
section

/-! Certification of the actual, common-width binary basis program.
The two inverse gates per capacity unit pay the traversal cost and
contribute no tensor calls. Every other gate is certified by placement
of the transcript at the same T key, with the same direction. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open Model QueryPhysical
open InteractionLayerNext (Printed Layer61)
open RowHalvingScale (Bounded)
open RecursionNode (Tree Deck volume)
open RowCircuitGenerator (Ticket valid tape clock depth width natural entries restore dispatch
  address register common largest largest_spec block lineGate machine padding padding_size)
open FourierSchur.Uniform (Instance params)
open Recursion (radius)
variable {V T : Machine} {lib : Library} {L e N K : ℕ} {ts : Ticket → List ℕ}
  {x : Instance} {zs : List Ticket}

theorem block_bill (book : Record V T lib L e zs ts)
    (fits : ∀ z ∈ zs, (unit T L z.1).1 ≤ N) :
    ∃ g ≤ volume (zs.map (restore L))*((L^2)^e),
      Billed (Extended lib) (block (data T) N (zs.map (address L))) g
        (zs.flatMap (worklist ts)) := by
  induction zs with
  | nil => exact ⟨0,Nat.zero_le _,.gates []⟩
  | cons z zs ih =>
    obtain ⟨k,hk,hb⟩ := ih (fun i hi => book i (List.mem_cons_of_mem _ hi))
      (fun i hi => fits i (List.mem_cons_of_mem _ hi))
    obtain ⟨j,hj,hc,_⟩ := Entry.bill (book z List.mem_cons_self).1
    have ha : widths T (address L z).1 ≤ N := fits z List.mem_cons_self
    refine ⟨j+k,?_,?_⟩
    · rw [List.map_cons,volume,List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add hj hk
    · rw [List.map_cons,block,List.flatMap_cons,List.flatMap_cons,lineGate,dif_pos ha]
      exact .seq (hc.place (SmallUniform.widenLayout ha)) hb

theorem common_bound (h : valid x) {p : Deck}
    (tree : Tree (clock K x) (depth K x) x.1 (width x) 1 p)
    (receipts : Record V T lib (clock K x) e
      (tape (clock K x) (depth K x) x.1 (width x) 1) ts) :
    common K (widths T) x ≤ max (SmallCycleControl.registers 0) (x.1*((clock K x)^2)^e) := by
  obtain ⟨hu,he,_⟩ := RowCircuitGenerator.capacity K h
  obtain ⟨hl,hw,hw',hm⟩ := (RecursionNodePrint.usable_iff ..).mp hu
  have ht := RowCircuitGenerator.tape_eq (d:=depth K x) (A:=1) (p:=p) (by simpa using tree) hu
  have hc := RecursionNode.all_valid hl tree hw hw' hm he
  apply max_le_max le_rfl
  let xs := (dispatch K x).vals.map (fun a => widths T a.1)
  change largest xs ≤ _
  by_cases hx : xs = []
  · rw [hx]
    exact Nat.zero_le _
  obtain ⟨i,hi⟩ : ∃ i, i ∈ xs := by
    cases hxs : xs with
    | nil => contradiction
    | cons a l => exact ⟨a,List.mem_cons_self⟩
  have hm' := (largest_spec hi).1
  unfold xs at hm'
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp hm'
  simp only [dispatch,entries,(RowCircuitGenerator.cap h).2.2.1] at ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  have hr := (hc (restore (clock K x) z)
    (by rw [← ht]; exact List.mem_map.mpr ⟨z,hz,rfl⟩)).1
  unfold xs
  rw [← heq]
  exact (receipts z hz).1.1.1.trans (Nat.mul_le_mul_right _ hr)

theorem machine_billed (h : valid x)
    (book : Record V T lib (clock K x) e
      (tape (clock K x) (depth K x) x.1 (width x) 1) ts) :
    let zs := tape (clock K x) (depth K x) x.1 (width x) 1
    let F := machine K (data T) x
    let l := zs.flatMap (worklist ts)
    ∃ g ≤ 2*x.1 + volume (zs.map (restore (clock K x)))*((clock K x)^2)^e,
      Billed (Extended lib) F g l ∧ Billed (Extended lib) (dagger F) g l.reverse := by
  intro zs F l
  let N := common K (widths T) x
  have hd : (dispatch K x).vals = zs.map (address (clock K x)) := by
    simp only [dispatch,entries,(RowCircuitGenerator.cap h).2.2.1]
    rfl
  have hw : ∀ z ∈ zs, (unit T (clock K x) z.1).1 ≤ N := by
    intro z hz
    exact RowCircuitGenerator.fits (widths T) (as:=(dispatch K x).vals) (a:=address (clock K x) z)
      (by rw [hd]; exact List.mem_map.mpr ⟨z,hz,rfl⟩)
  obtain ⟨k,hk,hb⟩ := block_bill (zs:=zs) book hw
  rw [← hd] at hb
  have hpad : SmallCycleControl.registers 0 ≤ N := le_max_left ..
  let p := padding hpad (natural x)
  have hp : p.length = 2*x.1 :=
    (padding_size hpad (natural x)).trans (congrArg (2 * ·) (RowCircuitGenerator.cap h).2.2.1)
  have billed : Billed (Extended lib) F (p.length+k) l := .seq (.gates p) hb
  exact ⟨_,by rw [hp]; exact Nat.add_le_add_left hk _,billed,billed.dagger⟩

theorem machine_uniform (hT : Printed T) (K : ℕ) :
    Model.Generation.Uniform params (common K (widths T)) (machine K (data T)) ∧
    Model.Generation.Uniform params (common K (widths T)) (fun x => dagger (machine K (data T) x)) :=
  RowCircuitGenerator.uniform_machine K hT.2.1

end FourierSchur.TransformReduction

end
end

-- Row Circuit Generator Terminal Output
section

/-! One Turing machine for the direct Fourier calls in the printed tree.
Only the external gate precision goes to the numerical record reader. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallUniform (PacketBoth rootQFT rootFit rootKey rootWidth)
open RecursionNodePrint (Record)
open Polynomial (X eval_X)
open SKInput (Slot description)
variable {K : ℕ} {x z : Instance}

def tip (a : ℕ × ℕ) (r : Record) : Rows Instance :=
  if decide (r.1 ≤ a.1) then ⟨[(r.1,r.2.1,a.2)]⟩ else ⟨[]⟩

def settings (K : ℕ) (x : Instance) := (((clock K x)^5)^4,den (clock K x))

def terminals (K : ℕ) (x : Instance) : List Instance :=
  (traversal K x).vals.flatMap (fun r => (tip (settings K x) r).vals)

theorem terminals_iff :
    z ∈ terminals K x ↔ ∃ r ∈ (traversal K x).vals, r.1 ≤ ((clock K x)^5)^4 ∧
      z = terminal (clock K x) r := by
  rw [terminals,List.mem_flatMap]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  by_cases h : r.1 ≤ ((clock K x)^5)^4 <;> simp [tip,settings,h,terminal]

theorem tip_fast : Fast (fun z : (ℕ × ℕ) × Record => tip z.1 z.2) := by
  have h := fast_id (α:=(ℕ × ℕ) × Record)
  exact (EffectiveLibraryBinary.nat_le.comp (h.snd.fst.pair h.fst.fst)).branch
    (fast_singleton.comp (h.snd.fst.pair (h.snd.snd.fst.pair h.fst.snd)))
    (fast_const (Rows.mk []))

theorem print_terminals (K : ℕ) :
    Writes cost (query params) (fun q => code (Rows.mk (terminals K q.1))) := by
  have hc := clock_small K
  have hs := (SmallUniform.npow (SmallUniform.npow hc.binary 5) 4).pair (den_fast hc)
  exact (fast_flatMap tip_fast).apply
    (u:=fun q : Instance × ℕ => (settings K q.1,traversal K q.1))
    (EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => settings K q.1)
      (g:=fun q => traversal K q.1) (binary (f:=settings K) hs) (print_tree K))

def directVolume (K : ℕ) (x : Instance) :=
  ((terminals K x).map fun z => (rootQFT z).length).sum

def directCharge (K : ℕ) (q : Instance × ℕ) := cost q + directVolume K q.1

theorem terminal_length {zs : List Instance} (h : z ∈ zs) :
    (rootQFT z).length ≤ (zs.map fun y => (rootQFT y).length).sum := by
  induction zs with
  | nil => cases h
  | cons y zs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with he|hm
    · subst y
      exact Nat.le_add_right _ _
    · exact (ih hm).trans (Nat.le_add_left _ _)

theorem terminal_streams (K : ℕ) (b : Bool) :
    ∃ S : ∀ z : Instance, List (Slot (rootWidth z)),
      (∀ z, (S z).map Slot.g = if b then dagger (rootQFT z) else rootQFT z) ∧
      Writes (directCharge K) (query params) (fun q => code
        (Rows.mk ((terminals K q.1).map fun z => description (S z) q.2))) := by
  have hi := fast_id (α:=Instance)
  have hk : Fast rootKey := SmallUniform.coherentRequest_fast.comp
    (RowHalvingPrint.binaryPair_fast hi.fst hi.snd.snd)
  have hm (q : Instance × ℕ) : cost q ≤ X.eval (directCharge K q) := by
    rw [eval_X]
    exact Nat.le_add_right _ _
  exact describe_list (p:=Prod.snd) (jobs:=fun q : Instance × ℕ => terminals K q.1)
    SmallUniform.rawCapacity_print hk (fast_const b) (public_bits.reindex id X hm)
    ((print_terminals K).reindex id X hm)
    (fun q _ h => (terminal_length h).trans (Nat.le_add_left _ _))

end FourierSchur.RowCircuitGenerator

end
end

-- Row Encoding Cost
section

/-! The ordinary gate overhead, uniform basis program and recursive
circuit satisfy one *equality* of lengths. The padding pairs are
included, so the length of this very transform pays the public-input
program writer. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Ticket clock depth natural width valid eps entries ticks_bounds
  cap task_cap precision capacity cost dispatch print_addresses machine machine_length
  padding padding_run padding_size factor factor_pos weight_cap logSize clock_budget)
open RecursionNode (scaling)
open InteractionLayerNext (Layer61)
open RowHalvingScale (Bounded)
open TransformReduction (Machine streamCost data lengthAt directed_cost absorb)
open Recursion (radius weight)
open SmallUniform (targetCost)
variable {K t e : ℕ} {V₀ T : Machine} {x : Instance}

theorem marker_length (K : ℕ) (T : Machine) (h : valid x) :
    (machine K (data T) x).length = 2*x.1 +
      ((markers K x).map (fun b => (T b.unpair.1).2.length)).sum := by
  rw [machine_length]
  change streamCost T K x = _
  rw [TransformReduction.stream_eq K T h]
  simp only [markers,entries,(cap h).2.2.1,List.map_map]
  refine congrArg (fun n => 2*x.1+n) (congrArg List.sum (List.map_congr_left ?_))
  intro z _
  dsimp only [Function.comp_apply,lengthAt,TransformReduction.gates]
  rw [(tag_read _ _).2,directed_cost]
  rfl

theorem fits (h : valid x) (a : ℕ) :
    SmallCycleControl.registers 0 ≤ (GateBounds.narrow Main.data x.1 x.2.1).wires + a := by
  have hx := ((RowCircuitGenerator.valid_iff x).mp h).1
  change 1 ≤ (x.1*4+1)*Nat.clog 2 (x.1+1)+a
  have hb : 0 < Nat.clog 2 (x.1+1) := Nat.clog_pos (by decide) (by omega)
  have : 0 < (x.1*4+1)*Nat.clog 2 (x.1+1) := Nat.mul_pos (by omega) hb
  omega

theorem no_effect {n : ℕ} (h : SmallCycleControl.registers 0 ≤ n)
    (k : ℕ) (u : Circuit n) : run (padding h k ++ u) = run u := by
  apply LinearIsometryEquiv.ext
  intro y
  rw [run_append,padding_run]

theorem target (K c e r : ℕ) {v : ℝ} (hv : 0 ≤ v) (hx : valid x) :
    let L := clock K x
    let P := (L^2)^e
    let H := scaling x.1 (width x) P v * (L:ℝ)^r
    let V : ℕ := 2*L^6*x.1*P
    let d := c+7+2*e*(1+⌈v⌉₊)+r+1
    2*(x.1:ℝ) + (count L x.1 e c + (V:ℝ)*(1+H)) ≤
      targetCost (weight v) (factor K ^ d) d x := by
  intro L P H V d
  obtain ⟨ht,_⟩ := ticks_bounds K hx
  obtain ⟨hw,hw',_⟩ := cap hx
  have hL : 5 ≤ L := by unfold L clock; omega
  have hl : (5:ℝ) ≤ L := by exact_mod_cast hL
  have ht : (1:ℝ) ≤ L := by linarith
  have hrad := Recursion.radius_nonneg x.1 (width x)
  have hH : 0 ≤ H := by unfold H scaling; positivity
  let B := x.1*(L:ℝ)^(c+6)*(1+P*(1+H))
  have hb : (x.1:ℝ) ≤ B :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (n:=c+6) ht)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hc : count L x.1 e c ≤ B := by
    unfold count B
    rw [mul_comm _ (x.1:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right hH))) (by positivity)
  have hp : (V:ℝ)*(1+H) ≤ 2*B := by
    calc
      (V:ℝ)*(1+H) = (2:ℝ)*x.1*(L:ℝ)^6*((P:ℝ)*(1+H)) := by
        unfold V
        push_cast
        ring
      _ ≤ (2:ℝ)*x.1*(L:ℝ)^(c+6)*(1+P*(1+H)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega))
          (by positivity)) (le_add_of_nonneg_left (by norm_num)) (by positivity) (by positivity)
      _ = 2*B := by unfold B; ring
  refine le_trans (b:=x.1*(L:ℝ)^(c+7)*(1+P*(1+H))) ?_ ((absorb (by omega : 3 ≤ L)
    hw hw' hv (c+7) e r).trans ?_)
  · refine (show 2*(x.1:ℝ) + (count L x.1 e c + (V:ℝ)*(1+H)) ≤ 5*B by
      linarith only [hb,hc,hp]).trans ?_
    have hn : 0 ≤ B := (Nat.cast_nonneg _).trans hb
    refine (mul_le_mul_of_nonneg_right hl hn).trans_eq ?_
    unfold B
    rw [show c+7 = c+6+1 by omega,pow_succ]
    ring
  · change weight v x.1 (width x) * (L:ℝ)^d ≤
      weight v x.1 x.2.1 * (factor K ^ d * logSize x ^ (d:ℝ))
    rw [← weight_cap hx v,Real.rpow_natCast,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (clock_budget K hx) d)
      (by unfold weight; positivity)

/-- The padding has empty address and tensor logs. With that convention
the lengths of the recursive circuit and of the physical uniform layer
program differ by exactly the ordinary gates of Algorithm 5.1. -/
theorem transform (layer : Layer61 V₀ T t K e) {v : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (rates : ∀ L : ℕ, 1000 ≤ L → K ≤ L^2 →
      TransformReduction.LocalRates V₀ t L v r) :
    ∃ J c : ℝ, 0 < J ∧ 0 < c ∧ ∀ x : Instance, valid x →
    let L := clock K x
    let D := GateBounds.narrow Main.data x.1 x.2.1
    ∃ (lib : Library) (ts : Ticket → List ℕ) (a : ℕ) (u : Circuit (D.wires+a)) (k j : ℕ)
      (s : List ℕ),
      (∀ z ∈ (entries K x).vals, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
      (names K x true).Perm (markers K x) ∧ (names K x true).reverse = names K x false ∧
      Billed (Extended (Lock T)) u (2*x.1+k) (names K x true) ∧
      Billed (Extended (Lock T)) (dagger u) (2*x.1+k) (names K x false) ∧
      u.length = k + (machine K (data T) x).length ∧
      s.Perm ((entries K x).vals.flatMap ts) ∧
      Bounded (2*L^6*x.1*((L^2)^e)) (radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
      Billed (Extended lib) u (2*x.1+j) s ∧ Billed (Extended lib) (dagger u) (2*x.1+j) s.reverse ∧
      natural x ≤ u.length ∧ (u.length:ℝ) ≤ targetCost (weight v) J c x ∧
      ∀ y z, D.valid y z → ‖y‖ = 1 →
        ‖run u (clean D.wires a y) - clean D.wires a z‖ ≤ eps x ∧
        ‖run (dagger u) (clean D.wires a z) - clean D.wires a y‖ ≤ eps x := by
  obtain ⟨c,run'⟩ := identified layer hv rates
  let d := c+7+2*e*(1+⌈v⌉₊)+r+1
  have hd : 0 < d := by unfold d; omega
  refine ⟨factor K ^ d,d,pow_pos (factor_pos K) _,Nat.cast_pos.mpr hd,?_⟩
  intro x hx L D
  obtain ⟨lib,ts,a,u,k,j,s,ha,hp,hr,hb,_,he,hs,hv',hc,_,_,_,hcost,act⟩ := run' hx
  let p := padding (fits hx a) x.1
  have len : p.length = 2*x.1 := padding_size _ _
  have pay {lib : Library} {t : ℕ} {l : List ℕ} (h : Billed lib u t l) :
      Billed lib (p++u) (2*x.1+t) l := by
    rw [← len]
    exact (Billed.gates p).seq h
  refine ⟨lib,ts,a,p++u,k,j,s,ha,hp,hr,pay hb,?_,?_,hs,hv',pay hc,(pay hc).dagger,?_,?_,?_⟩
  · rw [← hr]
    exact (pay hb).dagger
  · rw [List.length_append,len,he,marker_length K T hx]
    omega
  · rw [(cap hx).2.2.1,List.length_append,len]
    omega
  · rw [List.length_append,len,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact (add_le_add le_rfl hcost).trans (target K c e r hv hx)
  · have h : run (p++u) = run u := no_effect (fits hx a) x.1 u
    rw [run_dagger,h,← run_dagger]
    exact act

open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open Polynomial (X eval_X)

/-- Three printers at one clock. The complete stack program, all TM keys,
and both gate descriptions of the placed basis-call bank fit the clock
already charged as a summand of the transform length. -/
theorem charged_delivery (K : ℕ) (hT : InteractionLayerNext.Printed T) :
    let C := machine K (data T)
    let w := charge params C
    Writes w (query params) (fun q => code (Driver.output K q.1)) ∧
    Writes w (query params) (fun q => code (Rows.mk (markers K q.1))) ∧
    (∃ y, Writes w (query params) y ∧ ∀ q, describes C q (y q)) ∧
    (∃ y, Writes w (query params) y ∧ ∀ q, describes (fun x => dagger (C x)) q (y q)) := by
  intro C w
  have hx (x : Instance) : natural x ≤ (C x).length := by
    unfold C
    rw [machine_length]
    omega
  obtain ⟨main,inv⟩ := RowCircuitGenerator.uniform_machine K (C:=data T) hT.2.1
  refine ⟨Driver.charged K C hx,?_,(uniform_iff params C).mp main,?_⟩
  · refine (markers_print K).reindex id X ?_
    intro q
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (hx q.1) _) _
  · obtain ⟨y,hy,h⟩ := (uniform_iff params (fun x => dagger (C x))).mp inv
    refine ⟨y,hy.reindex id X ?_,h⟩
    intro q
    simp only [w,eval_X,id,charge,dagger_cost,le_refl]

end FourierSchur.RowEncoding

end
end

-- Transform Reduction Joint
section

/-! One fixed T before the public key. The uniform circuit here is
the block of basis invocations only. Routed Fourier assembly and
the transformation implemented by the full circuit are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open InteractionLayerNext (Goal Printed Layer61 Rows52)
open RowCircuitGenerator (Ticket clock depth width tape dispatch restore recover valid
  eps cap precision ticks_bounds capacity common machine machine_length machine_empty)
open RecursionNode (Tree Deck Site program volume scaling)
open RowHalvingScale (Bounded)
open RecursionNodePrint (table)
open Recursion (radius radius_nonneg weight)
open FourierSchur.Uniform (Instance params)
open GateBounds (narrow)
open SmallUniform (targetCost)
open Model QueryPhysical
variable {V T : Machine} {t N₀ e r : ℕ} {v : ℝ} {x : Instance}

def Audit (V T : Machine) (K e : ℕ) (x : Instance) : Prop :=
  let L := clock K x
  let d := depth K x
  let W := width x
  let P := (L^2)^e
  let zs := tape L d x.1 W 1
  let C := machine K (data T) x
  common K (widths T) x ≤ max (SmallCycleControl.registers 0) (x.1*P) ∧
  ∃ (p : Deck) (lib : Library) (ts : Ticket → List ℕ),
    Tree L d x.1 W 1 p ∧
    (dispatch K x).vals.map (restore L ∘ recover) = p.requests ∧
    Record V T lib L e zs ts ∧
    volume p.requests ≤ 2*L^6*x.1 ∧
    (∀ i ∈ table L d x.1 W 1, ∀ u s w : ℕ,
      Site.extend u s w ∈ program L i.1 i.2.1 →
      FourRows V T lib L (min i.1 (s*w)) u s w (i.2.2.1+4) e) ∧
    let l := zs.flatMap (worklist ts)
    Bounded (volume p.requests * P) (radius x.1 W * P) l ∧
    ∃ g ≤ 2*x.1 + volume p.requests * P,
      Billed (Extended lib) C g l ∧ Billed (Extended lib) (dagger C) g l.reverse

theorem audit (layer : Layer61 V T t N₀ e) (rows : Rows52 V T t N₀ e)
    (hv : 0 ≤ v) (hx : valid x) (hs : LocalRates V t (clock N₀ x) v r) :
    Audit V T N₀ e x := by
  obtain ⟨_,build⟩ := direct layer
  obtain ⟨hu,hlog,_⟩ := ticks_bounds N₀ hx
  obtain ⟨hw,hw',_⟩ := cap hx
  obtain ⟨he,he'⟩ := precision hx
  obtain ⟨hok,hsize,hwide,_,hN⟩ := capacity N₀ hx
  obtain ⟨p,tree,hmap,hvol,_,run⟩ := build hu hw hw' he he' hlog hN
  let L := clock N₀ x
  have ht : Tree L (depth N₀ x) x.1 (width x) ((1:ℕ):ℝ) p := by
    rw [Nat.cast_one]
    exact tree
  obtain ⟨lib,w,hwgt,hprice,feed⟩ := host_price (e:=e) hv hs ht hok hsize Nat.one_pos
    (by simpa only [Nat.cast_one] using hwide)
  have hn := radius_nonneg x.1 (width x)
  have hK : 0 ≤ scaling x.1 (width x) ((L^2)^e) v*(L:ℝ)^r := by unfold scaling; positivity
  obtain ⟨ts,book,bounded,_⟩ := run hK hwgt hprice feed
  refine ⟨common_bound (K:=N₀) hx tree book,p,lib,ts,tree,
    (RowCircuitGenerator.dispatch_eq N₀ hx tree).1,book,hvol,?_,bounded,?_⟩
  · exact all_rows rows hN ht hok hsize (by simpa only [Nat.cast_one] using hwide) feed
  · rw [← hmap]
    exact machine_billed (K:=N₀) hx book

theorem fixed_printer (goal : Goal) (hV : Printed V) (ht : 2 ≤ t) :
    ∃ (K e : ℕ) (T : Machine), Printed T ∧ Layer61 V T t K e ∧ Rows52 V T t K e ∧
      Model.Generation.Uniform params (common K (widths T)) (machine K (data T)) ∧
      Model.Generation.Uniform params (common K (widths T))
        (fun x => dagger (machine K (data T) x)) ∧
      (∀ x, valid x = false → machine K (data T) x = []) ∧
      ∀ v : ℝ, 0 ≤ v → ∀ r : ℕ,
      ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
      ∀ x : Instance, valid x → LocalRates V t (clock K x) v r →
        Audit V T K e x ∧
        ((machine K (data T) x).length:ℝ) ≤ targetCost (weight v) J c x ∧
        (narrow Main.data x.1 x.2.1).both (targetCost (weight v) J c x) (eps x) := by
  obtain ⟨K,e,T,hT,layer,rows⟩ := goal V hV t ht
  obtain ⟨hf,hr⟩ := machine_uniform hT K
  refine ⟨K,e,T,hT,layer,rows,hf,hr,fun _ h => machine_empty K (data T) h,?_⟩
  intro v hv r
  obtain ⟨J,c,hJ,hc,run⟩ := public_bounds layer hv r
  refine ⟨J,c,hJ,hc,?_⟩
  intro x hx hs
  refine ⟨audit layer rows hv hx hs,?_⟩
  rw [machine_length]
  exact run x hx hs

end FourierSchur.TransformReduction

end
end

-- Row Circuit Generator Terminal Volume
section

/-! The cost of all terminal Fourier calls, with multiplicities in the
actual traversal, including the subtrees of every internal record. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open SmallUniform (PacketBoth rootQFT rootFit)
open RecursionNodePrint (Record table usable usable_iff child_usable)
variable {K L n W d A : ℕ} {x : Instance}

def total (rs : List Record) := (rs.map Prod.fst).sum

theorem total_children {xs : List (ℕ × ℕ)} (g : ℕ × ℕ → List Record)
    (h : ∀ i ∈ xs, total (g i) ≤ 2*i.1) :
    total (xs.flatMap g) ≤ 2*(xs.map Prod.fst).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    have he : total ((a::xs).flatMap g) = total (g a) + total (xs.flatMap g) := by
      rw [List.flatMap_cons,total,List.map_append,List.sum_append]
      rfl
    rw [he,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem forest_capacity (hu : usable L n W) (d A : ℕ) :
    total (table L d n W A) ≤ 2*n := by
  induction d generalizing n W A with
  | zero =>
    rw [table,RecursionNodePrint.line_valid hu]
    change n+0 ≤ 2*n
    omega
  | succ d ih =>
    rw [RecursionNodePrint.table_next hu]
    obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hu
    have hv := (RecursionNode.valid_children hl hw hw' hm).2.2.2
    have hb := (total_children (xs:=RecursionNode.fourierChildren L n W)
      (fun i => table L d i.1 i.2 (A+7))
      (fun i hi => ih (child_usable hu hi).1 (A+7))).trans hv
    change n + total ((RecursionNode.fourierChildren L n W).flatMap
      (fun i => table L d i.1 i.2 (A+7))) ≤ 2*n
    omega

theorem sum_terminal {B : ℝ} (hB : 0 ≤ B) (rs : List Record)
    (h : ∀ r ∈ rs, r.1 ≤ ((clock K x)^5)^4 →
      ((rootQFT (terminal (clock K x) r)).length:ℝ) ≤ r.1*B) :
    (((rs.flatMap fun r => (tip (settings K x) r).vals).map
      (fun z => (rootQFT z).length)).sum:ℝ) ≤ total rs * B := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have hr := h _ List.mem_cons_self
    have hs := ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))
    rw [List.flatMap_cons,List.map_append,List.sum_append,Nat.cast_add,
      show total (r::rs) = r.1 + total rs by rfl,Nat.cast_add,add_mul]
    refine add_le_add ?_ hs
    by_cases hh : r.1 ≤ ((clock K x)^5)^4
    · have he : (tip (settings K x) r).vals = [terminal (clock K x) r] := by
        simp [tip,settings,hh,terminal]
      rw [he,List.map_singleton,List.sum_singleton]
      exact hr hh
    · have he : (tip (settings K x) r).vals = [] := by simp [tip,settings,hh]
      rw [he,List.map_nil,List.sum_nil,Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB

theorem volume_terminal :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      (directVolume K x:ℝ) ≤ 2*x.1*(J*(clock K x:ℝ)^e) := by
  obtain ⟨J,e,hJ,h⟩ := terminal_public
  refine ⟨J,e,hJ,?_⟩
  intro K x hx
  have hp : 0 ≤ J*(clock K x:ℝ)^e := by positivity
  have hv : total (traversal K x).vals ≤ 2*x.1 := by
    simp only [traversal,(cap hx).2.2.1]
    exact forest_capacity (capacity K hx).1 _ _
  refine (sum_terminal (K:=K) (x:=x) hp (traversal K x).vals ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp)
  intro r hr hm
  rw [←mul_assoc]
  exact (h K x hx r hr hm).1

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Terminal Bank
section

/-! The binary direct calls in the depth-first traversal are already
concrete circuits. Each one, with its own precision, works on the same
clean common register and retains the same length after placement. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallUniform (PacketBoth rootQFT rootFit rootKey rootWidth rawWidth rawCapacity
  widen widen_run widen_length)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {K : ℕ} {x : Instance} {N m n : ℕ} {G δ : ℝ}

def directKey (x : Instance) : Address := (rootKey x,false,0)
def bank (K : ℕ) (x : Instance) := (terminals K x).map directKey
def wires (K : ℕ) (x : Instance) := register rawWidth (bank K x)

theorem bank_volume : ((bank K x).map fun a => (rawCapacity a.1).length).sum = directVolume K x := by
  rw [bank,List.map_map]
  rfl

theorem directKey_fast : Fast directKey := by
  have h := fast_id (α:=Instance)
  have hk : Fast rootKey := SmallUniform.coherentRequest_fast.comp
    (RowHalvingPrint.binaryPair_fast h.fst h.snd.snd)
  unfold directKey
  exact hk.pair (fast_const (false,0))

theorem bank_print (K : ℕ) :
    Writes cost (query params) (fun q => code (Rows.mk (bank K q.1))) :=
  (TMWord.fast_map_each directKey_fast).apply
    (u:=fun q : Instance × ℕ => Rows.mk (terminals K q.1)) (print_terminals K)

theorem bank_streams (K : ℕ) :
    ∃ S : ∀ a : Address, List (Slot (rawWidth a.1)),
      (∀ a, (S a).map Slot.g = gates rawCapacity a) ∧
      Writes (directCharge K) (query params) (fun q =>
        code (Rows.mk ((bank K q.1).map fun a => description (S a) q.2))) := by
  have hi := fast_id (α:=Address)
  have hm (q : Instance × ℕ) : cost q ≤ X.eval (directCharge K q) := by
    rw [eval_X]
    exact Nat.le_add_right _ _
  refine describe_list (p:=Prod.snd) (jobs:=fun q : Instance × ℕ => bank K q.1)
    SmallUniform.rawCapacity_print hi.fst hi.snd.fst (public_bits.reindex id X hm)
    ((bank_print K).reindex id X hm) ?_
  intro q a h
  exact ((single_length rawCapacity h).trans_eq bank_volume).trans (Nat.le_add_left _ _)

theorem widen_packet {hn : SchurSlice.W n ≤ m} {C : Circuit m}
    (h : PacketBoth hn C G δ) (hw : m ≤ N) :
    PacketBoth (hn.trans hw) (widen hw C) G δ := by
  refine ⟨by rw [widen_length]; exact h.1,?_⟩
  intro cut u v hv hu
  have hf : ‖run (widen hw C) (ReachPad (hn.trans hw) u) - ReachPad (hn.trans hw) v‖ ≤ δ := by
    rw [← ReachPad_comp hn hw,← ReachPad_comp hn hw,widen_run,← map_sub,LinearIsometry.norm_map]
    exact (h.2 cut u v hv hu).1
  refine ⟨hf,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run (widen hw C)),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hf

theorem fitted {z : Instance} (h : z ∈ terminals K x) : rootWidth z ≤ wires K x :=
  fits rawWidth (a:=directKey z) (List.mem_map.mpr ⟨z,h,rfl⟩)

theorem key_exact (z : Instance) :
    gates rawCapacity (directKey z) = rootQFT z := by
  unfold gates directKey rootQFT
  simp only [Bool.false_eq_true,if_false]

theorem line_packet {z : Instance} (hw : rootWidth z ≤ N)
    (ht : PacketBoth (rootFit z) (rootQFT z) G δ) :
    PacketBoth ((rootFit z).trans hw) (lineGate rawCapacity N (directKey z)) G δ := by
  have he : rawWidth (directKey z).1 ≤ N := hw
  rw [lineGate,dif_pos he,key_exact]
  exact widen_packet ht hw

theorem placed_terminals :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ∀ z ∈ terminals K x, ∃ h : rootWidth z ≤ wires K x, ∃ A : ℕ,
        PacketBoth ((rootFit z).trans h)
          (lineGate rawCapacity (wires K x) (directKey z))
          ((z.1:ℝ)*J*(clock K x:ℝ)^e) (Real.exp (-(A:ℝ)*clock K x)) ∧
        ∃ r ∈ (traversal K x).vals, z = terminal (clock K x) r ∧ A = r.2.2.1 := by
  obtain ⟨J,e,hJ,ht⟩ := terminal_public
  refine ⟨J,e,hJ,?_⟩
  intro K x hx z hz
  have hw := fitted hz
  obtain ⟨r,hr,hm,rfl⟩ := terminals_iff.mp hz
  refine ⟨hw,r.2.2.1,?_,r,hr,rfl,rfl⟩
  exact line_packet hw (ht K x hx r hr hm)

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Terminal Machine
section

/-! A single public machine for the actual small Fourier subcircuits,
including the common width, adjoint output and total length. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open FourierSchur.Uniform (Instance params)
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (Stream)
open SmallUniform (rawCapacity rawWidth)
open SKInput (Slot description)
open Polynomial (X eval_X)

theorem wires_fit (K : ℕ) (x : Instance) :
    SmallCycleControl.registers 0 ≤ wires K x := le_max_left ..

def directMachine (K : ℕ) (x : Instance) : Circuit (wires K x) :=
  padding (wires_fit K x) (natural x) ++
    block rawCapacity (wires K x) (bank K x)

theorem direct_length (K : ℕ) (x : Instance) :
    (directMachine K x).length = 2*natural x + directVolume K x := by
  rw [directMachine,List.length_append,padding_size,
    block_length (N:=wires K x) rawCapacity (bank K x) (fun _ h => fits rawWidth h),
    bank_volume]

theorem direct_empty (K : ℕ) {x : Instance} (h : valid x = false) :
    directMachine K x = [] := by
  rw [←List.length_eq_zero_iff,direct_length]
  simp [natural,h,directVolume,terminals,(invalid K h).1]

theorem direct_run (K : ℕ) (x : Instance) :
    run (directMachine K x) = run (block rawCapacity (wires K x) (bank K x)) := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [directMachine,run_append,padding_run]

theorem uniform_direct (K : ℕ) :
    Model.Generation.Uniform params (wires K) (directMachine K) ∧
    Model.Generation.Uniform params (wires K) (fun x => dagger (directMachine K x)) := by
  suffices h : Model.Generation.Uniform params (wires K) (directMachine K) from
    ⟨h,TMAdjoint.uniform_dagger h⟩
  obtain ⟨S,hS,hw⟩ := bank_streams K
  obtain ⟨y,hy,hs⟩ := output_padding
  let d (q : Instance × ℕ) := Rows.mk ((bank K q.1).map fun a => description (S a) q.2)
  have hh := (TMPlaceCore.fast_unsigned.comp header_fast).apply (u:=d) hw
  have hb := body_fast.apply (u:=d) hw
  have hp : Writes (directCharge K) (query params) y :=
    hy.reindex id X (fun q => by rw [eval_X]; exact Nat.le_add_right _ _)
  have he : Writes (charge params (directMachine K)) (query params)
      (fun q => unsigned (header (d q)) ++ (y q ++ body (d q))) := by
    refine (hh.append (hp.append hb)).reindex id X ?_
    intro q
    simp only [id,eval_X,directCharge,cost,charge,direct_length]
    omega
  apply (uniform_iff _ _).mpr
  refine ⟨_,he,?_⟩
  intro q
  have ht : Stream q.2 (directMachine K q.1) (y q ++ body (d q)) :=
    (hs q (wires K q.1) (wires_fit K q.1)).append
      (block_stream rawCapacity S hS _ (fun _ h => fits rawWidth h) q.2)
  obtain ⟨ts,hd,ht⟩ := ht
  have hn : header (d q) = wires K q.1 := by
    simp only [d,header,wires,register,List.map_map,Function.comp_def,description,
      TMParse.number_unsigned]
  exact ⟨ts,hd,congrArg₂ List.append (congrArg unsigned hn) ht⟩

theorem direct_size :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ((directMachine K x).length:ℝ) ≤ 2*x.1*(1+J*(clock K x:ℝ)^e) := by
  obtain ⟨J,e,hJ,ht⟩ := volume_terminal
  refine ⟨J,e,hJ,?_⟩
  intro K x h
  rw [direct_length,(cap h).2.2.1,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    mul_add,mul_one]
  exact add_le_add le_rfl (ht K x h)

end FourierSchur.RowCircuitGenerator

end
end
