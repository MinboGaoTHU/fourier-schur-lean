import FourierSchur.MatrixMultiplication.TreeBound
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Workspace.PrintMass
import FourierSchur.MatrixMultiplication.Supplied
import FourierSchur.Uniformity.PositiveOracleStable
import FourierSchur.MatrixMultiplication.Tables
import FourierSchur.MatrixMultiplication.Bill
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.Workspace.Rate
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.CircuitAssembly.GroverBundle
import FourierSchur.Workspace.Step

-- Exterior Flow Orbit Charge
section

/-! The nonrecursive charge on one tensor subroutine and the sum of
the lengths of its Fourier children. No asymptotic identities are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Boost
open RecursionNode (segment_cover segment_fit segmentList residueCost invoice invoice_four
  invoice_flat tensorCalls)
open QueryPhysical (squares)
open Recursion (radius weight radius_full)
variable {b k a G : ℕ} {p u r : ℝ}

theorem body_bound (hb : 1 ≤ b) (hg : 1 ≤ G) (ha : (a:ℝ) ≤ b*G) (hu : 0 < u)
    (hstep : u+loss k ≤ r) :
    residueCost u (size k b) a ≤
      (a:ℝ)^2 * ((b:ℝ)^r * ((2*(G:ℝ)^2+1)*(G:ℝ)^⌈u⌉₊)) := by
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hg₁ : (1:ℝ) ≤ G := by exact_mod_cast hg
  have hx : (0:ℝ) < size k b := by exact_mod_cast size_pos k hb
  have hm : (((a^2 / size k b:ℕ)):ℝ) ≤ (2*(G:ℝ)^2)*(b:ℝ)^loss k := by
    apply le_of_mul_le_mul_right _ hx
    calc
      _ ≤ (a:ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self (a^2) (size k b)
      _ ≤ ((b:ℝ)*G)^2 := pow_le_pow_left₀ (by positivity) ha _
      _ = (b:ℝ)^2 * (G:ℝ)^2 := mul_pow ..
      _ ≤ (size k b:ℝ)*(2*(b:ℝ)^loss k)*(G:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (size_lower k hb) (by positivity)
      _ = _ := by ring
  have hl : ((segmentList (size k b) (a^2)).length:ℝ) ≤
      (2*(G:ℝ)^2+1)*(b:ℝ)^loss k := by
    rw [(segment_cover _ _).1,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add hm (Real.one_le_rpow hb₁ (loss_pos k).le)
  have he : (a:ℝ)^u ≤ (b:ℝ)^u * (G:ℝ)^⌈u⌉₊ := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ha hu.le).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hg₁ (Nat.le_ceil _)) (by positivity)
  by_cases hz : a = 0
  · simp [residueCost,hz,Real.zero_rpow (show 2+u ≠ 0 by linarith)]
  rw [residueCost,Real.rpow_add (by positivity : (0:ℝ) < a),Real.rpow_two]
  refine (mul_le_mul hl (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    (by positivity)).trans ?_
  calc
    _ = (a:ℝ)^2 * ((b:ℝ)^(u+loss k) * ((2*(G:ℝ)^2+1)*(G:ℝ)^⌈u⌉₊)) := by
      rw [Real.rpow_add (by positivity : (0:ℝ)<b)]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hb₁ hstep) (by positivity)) (by positivity)

theorem child_factor (hb : 1 ≤ b) (hp : 0 ≤ p) (hstep : (1-loss k/2)*p ≤ r)
    (ha : a ≤ size k b) :
    weight p a a ≤ (a:ℝ)*((b:ℝ)^r * (2:ℝ)^⌈p/2⌉₊) := by
  rw [weight,radius_full,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have he : (a:ℝ) ≤ 2*(b:ℝ)^(2-loss k) := (Nat.cast_le.mpr ha).trans (size_upper k hb)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) he (by positivity : 0 ≤ 1/2*p)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul (Nat.cast_nonneg _),
    show (2-loss k)*(1/2*p) = (1-loss k/2)*p by ring,
    show (1:ℝ)/2*p = p/2 by ring,mul_comm ((2:ℝ)^(p/2)),← Real.rpow_natCast]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb) hstep)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
    (by positivity) (by positivity)

theorem linear_sum (S : List ℕ) (f : ℕ → ℝ) (z : ℝ)
    (h : ∀ i ∈ S, f i ≤ (i:ℝ)*z) :
    (S.map f).sum ≤ (S.sum:ℝ)*z := by
  induction S with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (h a (.head _)) (ih (fun i hi => h i (.tail _ hi)))

theorem quadratic_sum (S : List ℕ) (f : ℕ → ℝ) (z : ℝ)
    (h : ∀ i ∈ S, f i ≤ (i:ℝ)^2*z) :
    (S.map f).sum ≤ (squares S:ℝ)*z := by
  induction S with
  | nil => simp [squares]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,show squares (a::l) = a^2+squares l by simp [squares],
      Nat.cast_add,Nat.cast_pow,add_mul]
    exact add_le_add (h a (.head _)) (ih (fun i hi => h i (.tail _ hi)))

def childRate (p : ℝ) (E i j : ℕ) := weight p i j * (E:ℝ)

theorem child_bound (hb : 1 ≤ b) (hp : 0 ≤ p) (hstep : (1-loss k/2)*p ≤ r)
    (E a : ℕ) :
    invoice (childRate p E) (tensorCalls (size k b) a) ≤
      (a:ℝ)^2 * ((b:ℝ)^r * (4*(2:ℝ)^⌈p/2⌉₊ * E)) := by
  rw [tensorCalls,invoice_flat]
  refine (linear_sum _ _ ((b:ℝ)^r * (4*(2:ℝ)^⌈p/2⌉₊ * E)) ?_).trans_eq ?_
  · intro i hi
    rw [invoice_four]
    split
    · rw [mul_zero]
      positivity
    · have hc := child_factor hb hp hstep (segment_fit (size_pos k hb) hi).1
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
        (Nat.cast_nonneg E)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  · rw [(segment_cover _ _).2,Nat.cast_pow]

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end

-- Main Space Print Driver
section

/-! Relate the concrete, offset-annotated scan to the tree budget. The
three-entry Fourier blocks retain all multiplicities through reversals. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open RecursionNodePrint (Mark usable)
open RowEncoding.Driver (stream stream_fast readMark root_read)
open RecursionNode (Site program fourierChildren requestList capacities)
open EffectiveLibraryBits TMList A2TM

theorem refs_append (l r : List Entry) : refs (l++r) = refs l ++ refs r :=
  List.flatMap_append

theorem refs_turn (l : List Entry) : refs (turn l) = (refs l).reverse := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show x::l = [x]++l from rfl,turn_append,refs_append,refs_append,ih,List.reverse_append]
    cases h : x.1.1 <;> simp [turn,refs,flip,key,h]

theorem refs_insert (p : ℕ) (b : Bool) (l : List Entry) :
    refs (insert p b l) = if b then (refs l).reverse else refs l := by
  have h (t : List Entry) : refs (t.map (offset p)) = refs t := by
    simp only [refs,List.flatMap_map,offset,key]
    rfl
  rw [insert,h]
  cases b
  · rfl
  · exact refs_turn _

def flatten (l : List Located) := l.flatMap (fun i => insert i.1 false i.2.vals)

theorem fold_refs (l : List Marker) (r : Result) :
    refs (flatten (l.foldl move r).2.vals) =
      refs (flatten r.2.vals) ++ l.flatMap (fun x => refs x.2.2.vals) := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons,ih]
    simp only [move,flatten,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      refs_append,refs_insert,Bool.false_eq_true,if_false,List.append_assoc]

theorem refs_placed (l : List Marker) : refs (placed l) = l.flatMap (fun x => refs x.2.2.vals) :=
  fold_refs l (0,Rows.mk [])

abbrev Guide := ℕ → ℕ → ℕ → ℕ → Mark → Marker

def recipe (g : Guide) (L m w a : ℕ) :=
  turn (placed ((stream L m w).map (g L m w a)))

def Simple (g : Guide) := ∀ {α : Type} [Data α] {L m w a : α → ℕ} {q : α → Mark},
  Small L → Small m → Small w → Small a → Fast q →
  Fast (fun i => g (L i) (m i) (w i) (a i) (q i))

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem local_recipe {g : Guide} (h : Simple g) : Local (recipe g) := by
  intro α inst L m w a hl hm hw ha
  have j := fast_id (α:=α × Mark)
  have u := h (hl.comp j.fst) (hm.comp j.fst) (hw.comp j.fst) (ha.comp j.fst) j.snd
  have ht := placed_fast ((fast_map u).comp (fast_id.pair (stream_fast hl hm hw)))
  exact order_fast (fast_const true) ht

def encode (k : ℕ × ℕ × ℕ) := Nat.pair k.1 (Nat.pair k.2.1 k.2.2)
def decode (n : ℕ) := (n.unpair.1,n.unpair.2.unpair.1,n.unpair.2.unpair.2)
theorem decode_encode (k : ℕ × ℕ × ℕ) : decode (encode k) = k := by simp [decode,encode]

def namesAt (L m w a : ℕ) (q : Site) :=
  (q.requests L m).map (fun k => encode (k.1,min w k.1,a+7))

def tickets (L m w a : ℕ) : RowEncoding.Ports := fun q =>
  let n := namesAt L m w a q
  match q with
  | .perm _ _ true => (n.reverse,[])
  | _ => (n,[])

theorem labels (L m w a : ℕ) (q : Site) :
    RowEncoding.traffic (tickets L m w a) q = namesAt L m w a q := by
  cases q with
  | perm r v b => cases b <;> simp [tickets,RowEncoding.traffic]
  | _ => simp [tickets,RowEncoding.traffic,namesAt,Site.requests]

def Indexed (g : Guide) : Prop := ∀ {L m w : ℕ}, usable L m w → ∀ a : ℕ,
  ∀ z ∈ stream L m w, ((refs (g L m w a z).2.2.vals).map encode).Perm
    (readMark (tickets L m w a) z)

theorem flat_perm {α β : Type} (f g : α → List β) {l : List α}
    (h : ∀ z ∈ l, (f z).Perm (g z)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem proper_recipe {g : Guide} (h : Indexed g) : Proper (recipe g) := by
  intro L m w hu a
  have h₁ := flat_perm _ _ (h hu a)
  have h₂ := (h₁.trans (List.Perm.of_eq (root_read (tickets L m w a) hu))).trans
    (RowEncoding.account_root (tickets L m w a) L m w)
  have h₃ := h₂.map decode
  rw [recipe,refs_turn,refs_placed]
  refine (List.reverse_perm _).trans ?_
  simpa only [fourierChildren,capacities,requestList,List.map_flatMap,List.flatMap_map,
    List.map_map,Function.comp_def,labels,namesAt,decode_encode,show ∀ xs : List (ℕ × ℕ × ℕ), xs.map (fun x => x) = xs from fun xs => List.map_id xs] using h₃

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Horner Finite Action
section

/-! Both concrete programs implement their permutations on arbitrary
arrays with identical clean workspace. The estimate below also holds
for unnormalized cell averages and for any finite reference. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6150
noncomputable section
namespace FourierSchur.MainHorner.FiniteGrid

open Model NandCompiler SmallUniform
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat decode)
open ShearGatesReference (Levels)
open ShearGatesCost (Reg)
open ShearGatesPhysical (relative)
open ShearGatesHorner (control)
open ShearGatesBudget (work)
open MainShearEnd (regs regs_apply regSize bitPerm bitPerm_code prepared transformed reference)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

variable {n p κ N : ℕ}
variable {C : Circuit N} {F : Block n p → Mat n}
variable {valid : Block n p → Mat n → Prop}

def Exact (κ : ℕ) (F : Block n p → Mat n) (C : Circuit N) : Prop :=
  ∃ h : regSize n p (2*κ) ≤ N, ∀ v : Space (regSize n p (2*κ)),
    run C (ReachPad h v) = ReachPad h (quantum (bitPerm F (2*κ)) v) ∧
    run (dagger C) (ReachPad h (quantum (bitPerm F (2*κ)) v)) = ReachPad h v

theorem exact_on_all (h : regSize n p (2*κ) ≤ N)
    (hv : ∀ x : Reg n p (2*κ), run C (basisPad N (reg x)) =
      basisPad N (reg (relative F (2*κ) x))) :
    Exact κ F C := by
  refine ⟨h,fun v => ?_⟩
  have hr : run C (ReachPad h v) = ReachPad h (quantum (bitPerm F (2*κ)) v) := by
    rw [← expand v,map_sum,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,map_smul,map_smul]
    apply congrArg (v i • ·)
    obtain ⟨x,rfl⟩ := (regs n p (2*κ)).surjective i
    rw [regs_apply,quantum_ket,bitPerm_code]
    simp only [basisPad_eq h] at hv
    exact hv x
  exact ⟨hr,by rw [run_dagger,← hr,LinearIsometryEquiv.symm_apply_apply]⟩

def Estimate (κ : ℕ) (valid : Block n p → Mat n → Prop) (C : Circuit N) : Prop :=
  ∃ h : regSize n p (2*κ) ≤ N,
    ∀ (R : Type) [Fintype R] (U : Block n p → Mat n) (s : Finset (Levels n))
      (l : ℕ), (∀ u ∈ s, ∑ i, u i ≤ l) →
    ∀ (α : R → Block n p → ℂ), (∑ r, ∑ j, ‖α r j‖^2 = 1) →
    ∀ (x : R → Block n p → Levels n → ℂ),
      (∀ r j, α r j ≠ 0 → ∑ u ∈ s, ‖x r j u‖^2 = 1) →
      (∀ r j, α r j ≠ 0 → valid j (U j)) →
      let src := fun r => ReachPad h (prepared (2*κ) s α x r)
      let dst := fun r => ReachPad h (transformed (2*κ) s α x U r)
      let B := FiniteShears.squaredBound n l (Grid.spacing (2^(2*κ)))
      (∑ r, ‖run C (src r) - dst r‖^2) ≤ B ∧
      (∑ r, ‖run (dagger C) (dst r) - src r‖^2) ≤ B

theorem estimate (hk : 2 ≤ κ) (hc : Exact κ F C)
    (ha : ∀ j V, valid j V → V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      ‖F j - V‖ ≤ Grid.spacing (2^(2*κ))^2) :
    Estimate κ valid C := by
  obtain ⟨h,H⟩ := hc
  refine ⟨h,?_⟩
  intro R inst U s l hl α hα x hx hU src dst B
  have hr := reference (by omega : 2 ≤ 2*κ) F U s hl α hα x hx
    (fun r j hz => (ha j (U j) (hU r j hz)).1)
    (fun r j hz => (ha j (U j) (hU r j hz)).2)
  have hb : (∑ r, ‖run C (src r) - dst r‖^2) ≤ B := by
    refine le_trans (le_of_eq ?_) hr
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold src dst
    rw [(H _).1,← map_sub,LinearIsometry.norm_map]
  refine ⟨hb,le_trans (le_of_eq ?_) hb⟩
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [run_dagger,← (run C).norm_map ((run C).symm (dst r) - src r),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

end FourierSchur.MainHorner.FiniteGrid

end
end

-- Main Horner Search
section

/-! The selected integer identity supplies all three coefficient tables and
the exact odd division used in the recursive binary multiplier. Its fixed
rank gap bounds all matrix sizes, including padding to a radix power. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 5700
namespace FourierSchur.MainHorner.Tables
open MainShear (Divisor Scheme Family clock)
variable {d p q n w : ℕ} {τ : ℝ}

def divisor (hd : 0 < d) : Divisor d :=
  ⟨shift hd,d / 2^(shift hd),(shift_spec hd).1,(shift_spec hd).2.1,(shift_spec hd).2.2⟩

def compile (x : Candidate) (h : Valid p q x) : Scheme where
  v := x.1
  R := x.2.1
  d := x.2.2.1
  rad := h.1
  capacity := h.2.1
  D := divisor h.2.2.1
  a := table x.2.2.2.1
  b := table x.2.2.2.2.1
  c := table x.2.2.2.2.2
  exact_mul := (certified_iff _ _ _ _).mp h.2.2.2.2

def select (p q : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) : Scheme :=
  compile (search p q hq hp) (search_spec hq hp)

theorem select_rate (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) :
    ((select p q hq hp).R:ℝ) < ((select p q hq hp).v:ℝ)^τ :=
  by
    have aux (x : Candidate) (hx : Valid p q x) :
        ((compile x hx).R:ℝ) < ((compile x hx).v:ℝ)^τ :=
      rate hq ht hx
    unfold select
    exact aux _ (search_spec hq hp)

noncomputable section

theorem volume_bound (S : Scheme) (hτ : 0 ≤ τ) (hr : (S.R:ℝ) < (S.v:ℝ)^τ)
    (hn : 0 < n) : (S.volume n:ℝ) ≤ (S.v:ℝ)^τ * (n:ℝ)^τ :=
  padded_bound S.rad hτ hr hn

def fee (S : Scheme) := 1000*(S.R+1)*(S.d+1)^2

theorem fee_pos (S : Scheme) : 0 < fee S := by unfold fee; positivity

theorem low_bound (S : Scheme) (hτ : 0 ≤ τ) (hr : (S.R:ℝ) < (S.v:ℝ)^τ)
    (hn : 0 < n) (hw : 0 < w) :
    ((S.low hn hw).count:ℝ) ≤ ((S.v:ℝ)^τ * (fee S:ℝ)) * (n:ℝ)^τ *
      ((w:ℝ) + ↑(Nat.clog 2 n) + 1)^6 := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (S.rate hn hw)
  change ((S.low hn hw).count:ℝ) ≤ (↑(S.volume n * (fee S * clock n w^6):ℕ):ℝ) at hh
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow (clock n w)] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right (volume_bound S hτ hr hn)
    (show 0 ≤ (fee S:ℝ)*(clock n w:ℝ)^6 by positivity)).trans ?_)
  simp only [clock,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

def family (S : Scheme) (hτ : 0 ≤ τ) (hr : (S.R:ℝ) < (S.v:ℝ)^τ) : Family τ where
  low := S.low
  run := S.run
  print := S.print
  K := (S.v:ℝ)^τ * (fee S:ℝ)
  pos := by
    have hv := S.hv
    have hf := fee_pos S
    positivity
  bound := low_bound S hτ hr

def rational (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) : Family τ :=
  family (select p q hq hp) (by linarith [Rank.two_le_omega]) (select_rate hq hp ht)

theorem product_exists (hτ : Rank.omega < τ) :
    ∃ F : Family τ, ∃ p q : ℕ, ∃ (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q),
      (p:ℝ)/q < τ ∧ ∀ n w (hn : 0 < n) (hw : 0 < w),
        F.low hn hw = (select p q hq hp).low hn hw := by
  obtain ⟨p,q,hq,hp,ht⟩ := margin hτ
  exact ⟨rational hq hp ht.le,p,q,hq,hp,ht,fun _ _ _ _ => rfl⟩

end
end FourierSchur.MainHorner.Tables

end

-- Main Horner Blocked
section

/-! The enlarged rank budget is paid for by the same selected tables at
every recursive call and every word length. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace FourierSchur.MainHorner.Tables
open MainShear (Scheme)
variable {p q n : ℕ} {τ : ℝ}

def blocked (m p q : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) : Scheme :=
  compile (forPasses m p q hq hp) (passes_spec m hq hp).1

theorem blocked_rate (m : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q)
    (ht : (p:ℝ)/q ≤ τ) :
    let S := blocked m p q hq hp
    ((m*S.R:ℕ):ℝ) < (S.v:ℝ)^τ :=
  by
    have aux (x : Candidate) (hx : FitsPasses m p q x) :
        ((m*(compile x hx.1).R:ℕ):ℝ) < ((compile x hx.1).v:ℝ)^τ :=
      passes_rate m hq ht hx
    unfold blocked
    exact aux _ (passes_spec m hq hp)

theorem blocked_volume (m : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q)
    (ht : (p:ℝ)/q ≤ τ) (hn : 0 < n) :
    let S := blocked m p q hq hp
    (((m*S.R)^S.depth n:ℕ):ℝ) ≤ (S.v:ℝ)^τ * (n:ℝ)^τ :=
  padded_bound (blocked m p q hq hp).rad
    (by linarith [Rank.two_le_omega]) (blocked_rate m hq hp ht) hn

theorem with_passes (hτ : Rank.omega < τ) (m : ℕ) :
    ∃ S : Scheme, ((m*S.R:ℕ):ℝ) < (S.v:ℝ)^τ := by
  obtain ⟨p,q,hq,hp,ht⟩ := margin hτ
  exact ⟨blocked m p q hq hp,blocked_rate m hq hp ht.le⟩

theorem effective_with_passes (m k : ℕ) (hk : 0 < k) :
    let S := blocked m (9*k+1) (4*k) (by positivity) (exponent_gt hk)
    ((m*S.R:ℕ):ℝ) < (S.v:ℝ)^exponent k ∧
      ∀ n : ℕ, 0 < n → (((m*S.R)^S.depth n:ℕ):ℝ) ≤
        (S.v:ℝ)^exponent k * (n:ℝ)^exponent k :=
  ⟨blocked_rate m (p:=9*k+1) (q:=4*k) (by positivity) (exponent_gt hk) le_rfl,
    fun n hn => blocked_volume m (p:=9*k+1) (q:=4*k) (by positivity) (exponent_gt hk) le_rfl hn⟩

end FourierSchur.MainHorner.Tables

end

-- Main Horner Finite
section

/-! Binary input to the two versions of the finite-grid circuit in E.3.
The word width, matrix order, grid level and binary point are independent.
In each case a single program works for every reference and every degree. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.FiniteGrid

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat decode)
open ShearGatesHorner (control precision)
open ShearGatesBudget (work parameter)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator
variable {n p κ d N : ℕ} {τ : ℝ}

def key (n p κ d : ℕ) := Nat.pair n (Nat.pair p (Nat.pair κ d))
def order (i : ℕ) := max 1 i.unpair.1
def word (i : ℕ) := max 1 i.unpair.2.unpair.1
def level (i : ℕ) := max 2 i.unpair.2.unpair.2.unpair.1
def point (i : ℕ) := min i.unpair.2.unpair.2.unpair.2 (word i)

theorem order_pos (i : ℕ) : 0 < order i := le_max_left 1 _
theorem word_pos (i : ℕ) : 0 < word i := le_max_left 1 _
theorem level_two (i : ℕ) : 2 ≤ level i := le_max_left _ _
theorem point_le (i : ℕ) : point i ≤ word i := min_le_right _ _

theorem binary : Fast order ∧ Fast word ∧ Fast level ∧ Fast point := by
  have ht := TMPair.unpair.comp TMPair.unpair.snd
  have hu := TMPair.unpair.comp ht.snd
  have h : Fast word := max_fast (fast_const 1) ht.fst
  exact ⟨max_fast (fast_const 1) TMPair.unpair.fst,h,max_fast (fast_const 2) hu.fst,
    PositiveFixed.min_fast hu.snd h⟩

theorem unpack (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (hd : d ≤ p) :
    let i := key n p κ d
    order i = n ∧ word i = p ∧ level i = κ ∧ point i = d := by
  simp [order,word,level,point,key,max_eq_right (show 1 ≤ n from hn),
    max_eq_right (show 1 ≤ p from hp),max_eq_right hk,min_eq_left hd]

def Outcome (n p κ d : ℕ) (C D : Σ N, Circuit N) (K J τ : ℝ) : Prop :=
    let B := ShearEndBudget.bound K τ n p κ
    let G := J * (n:ℝ)^τ * (parameter n p κ:ℝ)^6
    ((C.1 + C.2.length:ℕ):ℝ) ≤ B ∧ ((C.1 + (dagger C.2).length:ℕ):ℝ) ≤ B ∧
    ((D.1 + D.2.length:ℕ):ℝ) ≤ G ∧ ((D.1 + (dagger D.2).length:ℕ):ℝ) ≤ G ∧
    Exact (n:=n) (p:=p) κ (control κ d (work p κ d)) C.2 ∧
    Estimate (n:=n) (p:=p) κ (ShearGates.Hamiltonian d) C.2 ∧
    Exact (n:=n) (p:=p) κ (decode d) D.2 ∧
    Estimate (n:=n) (p:=p) κ (ShearGates.Supplied κ d) D.2

def Physical (τ : ℝ) (C D : ℕ → Σ N, Circuit N) : Prop :=
    Uniform parameters (fun i => (C i).1) (fun i => (C i).2) ∧
    Uniform parameters (fun i => (C i).1) (fun i => dagger (C i).2) ∧
    Uniform parameters (fun i => (D i).1) (fun i => (D i).2) ∧
    Uniform parameters (fun i => (D i).1) (fun i => dagger (D i).2) ∧
    ∃ K J : ℝ, 0 < K ∧ 0 < J ∧ ∀ n p κ d : ℕ, 0 < n → 0 < p → 2 ≤ κ → d ≤ p →
      Outcome n p κ d (C (key n p κ d)) (D (key n p κ d)) K J τ

variable (F : Family τ)

def exponential (i : ℕ) : Σ N, Circuit N :=
  ⟨_,program F (order_pos i) (word_pos i) (level_two i) (point i)⟩

def supplied (i : ℕ) : Σ N, Circuit N :=
  ⟨_,Supplied.gates F (order_pos i) (word_pos i) (level_two i) (point i)⟩

theorem outcome (hτ : Rank.omega < τ) (i : ℕ) :
    Outcome (order i) (word i) (level i) (point i) (exponential F i) (supplied F i)
      (programFee F) (Supplied.fee F) τ := by
  have hn := order_pos i
  have hp := word_pos i
  have hk := level_two i
  have hd := point_le i
  have hc := program_cost F hτ hn hp hk hd
  have hg := Supplied.charged F hτ hn hp hk hd
  have ht := exact_on_all (κ:=level i) (n:=order i) (p:=word i)
    (F:=control (level i) (point i) (work (word i) (level i) (point i)))
    (C:=(exponential F i).2) (reg_fit F hn hp hk (point i)) (program_run F hn hp hk (point i))
  have hu := exact_on_all (κ:=level i) (n:=order i) (p:=word i)
    (F:=decode (point i)) (C:=(supplied F i).2)
    (Supplied.space F hn hp hk (point i)) (Supplied.gates_run F hn hp hk (point i))
  refine ⟨hc,by rw [dagger_cost];exact hc,hg,by rw [dagger_cost];exact hg,ht,?_,hu,?_⟩
  · apply estimate hk ht
    intro x U h
    obtain ⟨hh,hm,rfl⟩ := h
    have : NeZero (order i) := ⟨hn.ne'⟩
    have hw : precision (level i) (point i) + 3 ≤ work (word i) (level i) (point i) := by
      unfold ShearGatesBudget.work; omega
    obtain ⟨hun,ha⟩ := ShearGatesAccuracy.control_error hw x hh hm
    exact ⟨hun,ha.trans (ShearGatesTaylor.halfwidth _)⟩
  · exact estimate hk hu (fun _ _ h => h)

theorem physical (hτ : Rank.omega < τ) : Physical τ (exponential F) (supplied F) := by
  obtain ⟨hf,hp,hk,hd⟩ := binary
  have h := program_binary F hf hp hk hd order_pos word_pos level_two point_le
  have g := Supplied.gates_binary F hf hp hk hd order_pos word_pos level_two point_le
  refine ⟨h,TMAdjoint.uniform_dagger h,g,TMAdjoint.uniform_dagger g,_,_,
    programFee_pos F,Supplied.fee_pos F,?_⟩
  intro n p κ d hn h₁ h₂ h₃
  obtain ⟨e₁,e₂,e₃,e₄⟩ := unpack hn h₁ h₂ h₃
  have H := outcome F hτ (key n p κ d)
  rw [e₁,e₂,e₃,e₄] at H
  exact H

theorem uniform_E_3 (hτ : Rank.omega < τ) :
    ∃ C D : ℕ → Σ N, Circuit N, Physical τ C D := by
  obtain ⟨p,q,hq,hp,ht⟩ := Tables.margin hτ
  let M := Tables.rational hq hp ht.le
  exact ⟨exponential M,supplied M,physical M hτ⟩

theorem numerical_E_3 (k : ℕ) (hk : 0 < k) :
    let F := Tables.rational (p:=9*k+1) (q:=4*k) (by positivity) (Tables.exponent_gt hk) le_rfl
    Physical (Tables.exponent k) (exponential F) (supplied F) :=
  physical _ (Tables.exponent_gt hk)

end FourierSchur.MainHorner.FiniteGrid

end
end

-- Main Horner Compact Tables
section

/-! A finite search with one spare pass pays for all internal additions
as well as the two recursive traversals. Both multiplier constants are
integer functions of the enumerated table and the rational exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6050
namespace FourierSchur.MainHorner.Device.Compact

open MainShear (Scheme)
open MainSpace (Family)
open Tables (blocked blocked_rate treeFactor tree_bound)
variable {τ : ℝ} {p q n w : ℕ}

def bank (S : Scheme) := 65536*(S.R+1)^2*(S.d+1)^2
def timeFactor (S : Scheme) (p : ℕ) := bank S * treeFactor S.v p (S.v^2+2)
def spaceFactor (S : Scheme) := bank S * S.v^2

theorem timeFactor_pos (S : Scheme) (p : ℕ) : 0 < timeFactor S p := by
  have hv := S.hv
  unfold timeFactor bank treeFactor
  positivity

theorem total_rate (S : Scheme) (hq : 0 < q) (ht : (p:ℝ)/q ≤ τ)
    (hr : ((3*S.R:ℕ):ℝ) < (S.v:ℝ)^((p:ℝ)/q)) (hn : 0 < n) (hw : 0 < w) :
    (MainSpace.total S hn hw:ℝ) ≤
      (timeFactor S p:ℝ)*(n:ℝ)^τ*((w:ℝ)+↑(Nat.clog 2 n)+1)^6 := by
  let c := S.v^2+2
  let A := Rank.arithmetic S.v (2*S.R) c (S.depth n)
  have hu : (A:ℝ) ≤ (treeFactor S.v p c:ℝ) * (n:ℝ)^τ :=
    tree_bound S.rad S.capacity (by decide : 0 < 2) hq hr ht c hn
  have hb : MainSpace.total S hn hw ≤ bank S * (w+Nat.clog 2 n+1)^6 * A :=
    (MainSpace.total_bound S hn hw).trans (Nat.mul_le_mul_right _ (MainSpace.rate_bound S n w))
  have hh := (Nat.cast_le (α:=ℝ)).mpr hb
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (bank S:ℝ)*((w:ℝ)+↑(Nat.clog 2 n)+1)^6 by
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (add_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one) _))).trans ?_)
  rw [timeFactor,Nat.cast_mul]
  exact le_of_eq (by unfold c; ring)

noncomputable def fromTables (S : Scheme) (hq : 0 < q) (ht : (p:ℝ)/q ≤ τ)
    (hr : ((3*S.R:ℕ):ℝ) < (S.v:ℝ)^((p:ℝ)/q)) : Family τ where
  low := MainSpace.low S
  run := MainSpace.low_run S
  print := MainSpace.low_print S
  K := (timeFactor S p:ℝ)
  pos := by exact_mod_cast timeFactor_pos S p
  bound hn hw := ⟨_,MainSpace.low_bound S hn hw,total_rate S hq ht hr hn hw⟩
  W := spaceFactor S
  room := MainSpace.low_room S

noncomputable def machine (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) :
    Family τ :=
  fromTables (blocked 3 p q hq hp) hq ht (blocked_rate 3 hq hp le_rfl)

theorem selected (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ)
    (hn : 0 < n) (hw : 0 < w) :
    (machine hq hp ht).low hn hw = MainSpace.low (blocked 3 p q hq hp) hn hw := rfl

theorem constants (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) :
    let S := blocked 3 p q hq hp
    (machine hq hp ht).K = (timeFactor S p:ℝ) ∧ (machine hq hp ht).W = spaceFactor S :=
  ⟨rfl,rfl⟩

end FourierSchur.MainHorner.Device.Compact

end

-- Main Bundle Count Binary
section

/-! # A binary request for coherent occupation conversion, with no external driver

The low component of the input specifies the number of planes, offset by two.
The high component specifies the reciprocal accuracy, offset by one. Both
directions use the registers and gates of the same generated circuit.
-/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place)
open ShearCells (Code boxC)
open BitCircuit (code)
open SmallEraseTM SmallUniform
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels valid)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open ElementarySize (IsPolynomial)
open scoped Classical LinearOccupationSort

theorem clock_small : Small clock :=
  ((bits_compute modes_fast).add (bits_compute denominator_fast)).add (Small.const 1)

theorem precision_small : Small precision :=
  ((Small.const 256).mul clock_small).add (Small.const 2)

abbrev scratch (z : ℕ) := mdDriver.scratch (modes z) (precision z)
abbrev total (z : ℕ) :=
  modes z * planeWidth (precision z) + scratch z + modes z * bits (modes z)

def circuit (z : ℕ) : Circuit (total z) :=
  mdDriver.encode (two_modes z) (two_precision z)

theorem width_fast : Fast total :=
  nplus (nplus (nprod modes_fast (planeWidth_fast precision_small.binary))
    (mdDriver.scratch_fast modes_fast precision_small))
    (nprod modes_fast (bits_compute modes_fast).binary)

theorem generated :
    Uniform parameters total circuit ∧ Uniform parameters total (fun z => dagger (circuit z)) :=
  ⟨mdDriver.encode_print modes_fast precision_small two_modes two_precision fit,
    mdDriver.decode_print modes_fast precision_small two_modes two_precision fit⟩

def input (z : ℕ) (S : Finset (Labels (modes z))) (α : Labels (modes z) → ℂ) : Space (total z) :=
  ∑ x ∈ S, α x • branch (MainCount.label x)
    (ket (zeroBits (modes z * planeWidth (precision z) + scratch z)))

theorem input_norm (z : ℕ) (S : Finset (Labels (modes z))) (α : Labels (modes z) → ℂ) :
    ‖input z S α‖ = Real.sqrt (∑ x ∈ S, ‖α x‖^2) :=
  Packed.input_norm (n:=modes z * planeWidth (precision z) + scratch z) S MainCount.label
    MainCount.label_inj α

def sampled {m : ℕ} (κ : ℕ) (S : Finset (Labels m)) (α : Labels m → ℂ) :
    Space (m * planeWidth κ) := ∑ x ∈ S, α x • MainCount.output κ x

def address (m κ : ℕ) : Code (2^(2*κ)) (Fin m) ≃ Bits (m * planeWidth κ) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) (CountEncoding.cellWord (2*κ))).trans
    (Route.payload m (planeWidth κ))

theorem image_at {m κ : ℕ} (S : Finset (Labels m)) (α : Labels m → ℂ)
    (k : Code (2^(2*κ)) (Fin m)) :
    sampled κ S α (address m κ k) =
      CellPermutation.sample (Grid.spacing (2^(2*κ)) ^ m) (boxC k) (Packed.wave S α) := by
  rw [sampled,WithLp.ofLp_sum,Finset.sum_apply,← Packed.average (κ:=κ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [PiLp.smul_apply,smul_eq_mul]
  change α x * MainCount.output κ x (SchurCode.pack
    (fun i => code (CountEncoding.cellWord (2*κ) (k i)))) = _
  rw [MainCount.output_at,Packed.point]

def image (z : ℕ) (S : Finset (Labels (modes z))) (α : Labels (modes z) → ℂ) : Space (total z) :=
  branch (zeroBits (modes z * bits (modes z)))
    (clean (modes z * planeWidth (precision z)) (scratch z) (sampled (precision z) S α))

def tolerance (z : ℕ) (S : Finset (Labels (modes z))) (α : Labels (modes z) → ℂ) :=
  (denominator z:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2)

attribute [local irreducible] modes precision mdDriver denominator
theorem coherent (z : ℕ) (S : Finset (Labels (modes z))) (hv : ∀ x ∈ S, valid x)
    (α : Labels (modes z) → ℂ) :
    ‖run (circuit z) (input z S α) - image z S α‖ ≤ tolerance z S α ∧
    ‖run (dagger (circuit z)) (image z S α) - input z S α‖ ≤ tolerance z S α := by
  obtain ⟨hL,hm,hp,he⟩ := precision_ok z
  have hh := mdDriver.physical (A:=1) (c:=1) (L:=(clock z:ℝ)) (two_modes z)
    (two_precision z) (by norm_num) hL hm hp S hv α
  have h : ‖run (circuit z) (input z S α) - image z S α‖ ≤ tolerance z S α := by
    unfold circuit input image sampled tolerance
    have hlast := hh.trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (∑ x ∈ S, ‖α x‖^2)))
    with_reducible exact hlast
  have both {w : ℕ} {C : Circuit w} {u v : Space w} {ε : ℝ} (hh : ‖run C u - v‖ ≤ ε) :
      ‖run (dagger C) v - u‖ ≤ ε := by
    rw [run_dagger,← (run C).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
    exact hh
  exact ⟨h,both (w:=total z) (C:=circuit z) (u:=input z S α) (v:=image z S α) h⟩

theorem normalized (z : ℕ) (S : Finset (Labels (modes z))) (hv : ∀ x ∈ S, valid x)
    (α : Labels (modes z) → ℂ) (hα : ‖input z S α‖ = 1) :
    ‖run (circuit z) (input z S α) - image z S α‖ ≤ (denominator z:ℝ)⁻¹ ∧
    ‖run (dagger (circuit z)) (image z S α) - input z S α‖ ≤ (denominator z:ℝ)⁻¹ := by
  have h := coherent z S hv α
  rw [tolerance,← input_norm z S α,hα,mul_one] at h
  exact h

theorem reference (z : ℕ) (S : Finset (Labels (modes z))) (hv : ∀ x ∈ S, valid x)
    {n r : ℕ} (e : Model.Layout n (total z) r) (v : Bits r → Labels (modes z) → ℂ) :
    let c := place e (circuit z)
    let x := (split e).symm (WithLp.toLp 2 (fun j => input z S (v j)))
    let y := (split e).symm (WithLp.toLp 2 (fun j => image z S (v j)))
    let ε := (denominator z:ℝ)⁻¹ * Real.sqrt (∑ j, ∑ i ∈ S, ‖v j i‖^2)
    ‖run c x - y‖ ≤ ε ∧ ‖run (dagger c) y - x‖ ≤ ε := by
  have h := LinearOccupationArray.reference (δ:=(denominator z:ℝ)⁻¹) S (input z S)
    (image z S) (circuit z) (by positivity) (fun α => (coherent z S hv α).1) e v
  exact ⟨h,(LinearOccupationArray.reverse _ _ _).trans_le h⟩

private theorem add_wires {m κ s g p : ℕ} (h : s+g ≤ m*p) (hb : bits m ≤ κ+1) :
    m * planeWidth κ + s + m * bits m + g + g ≤ m * (5*κ+1+2*p) := by
  have hw : planeWidth κ + bits m ≤ 5*κ+1 := by unfold planeWidth; omega
  have hi := Nat.mul_le_mul_left m hw
  rw [Nat.mul_add m (planeWidth κ) (bits m)] at hi
  rw [Nat.mul_add m (5*κ+1) (2*p),show m*(2*p) = 2*(m*p) by ring]
  omega

theorem resources :
    ∃ P, IsPolynomial P ∧ ∀ z, total z + (circuit z).length + (dagger (circuit z)).length ≤
      modes z * P (clock z) := by
  obtain ⟨P,hP,h⟩ := mdDriver.encode_bound
  have hc := ElementarySize.const
  have hk := ((hc 256).mul ElementarySize.index).add (hc 2)
  refine ⟨fun t => 5*(256*t+2)+1+2*P (256*t+2),
    (((hc 5).mul hk).add (hc 1)).add ((hc 2).mul (MainGrover.compose_size hP hk)),?_⟩
  intro z
  rw [dagger_cost]
  have hb := add_wires (h _ _ (two_modes z) (two_precision z) (fit z)) (fit z)
  dsimp only
  rw [show 256*clock z+2 = precision z by unfold precision; rfl]
  simpa only [circuit,total,scratch] using! hb

theorem tape_resources :
    ∃ P, IsPolynomial P ∧ ∀ z, total z + (circuit z).length + (dagger (circuit z)).length ≤
      modes z * P (parameters.encode z).length := by
  obtain ⟨P,⟨Q,hQ⟩,h⟩ := resources
  have hk := ((ElementarySize.const 2).mul ElementarySize.index).add (ElementarySize.const 4)
  refine ⟨_,SmallCost.compose_poly Q hk,?_⟩
  intro z
  apply (h z).trans
  rw [← hQ]
  exact Nat.mul_le_mul_left _ (SmallCost.eval_mono _ (clock_tape z))

end FourierSchur.MainCount.Binary

end
end

-- Main Horner Supplied End
section

/-! A supplied matrix also works with real occupation preparation,
vacuum preparation and the exact inverse of that preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 6550
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model Control
open MainShear (Family)
open MainCount (Driver)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat decode)
open ShearGatesDecode (sandwich lift)
open ShearEndJoint (State operator weights normalized restore conditional_norm weight_norm weight_ne)
open ShearEndEncoder (threshold)
open MainShearEnd (regSize widthAll SumWidth Applied programLayout placed prepareGate prepare_cost
  size_pos scratch simulate tested assemble assembled_output encode encode_norm)
open scoped Classical ShearGatesPhysical

variable {n p l t κ : ℕ} {τ c A L : ℝ} {R : Type} [Fintype R]
variable (F : Family τ)

def pad (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :=
  wires F hn hp hk d - regSize n p (2*κ)

theorem total (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    regSize n p (2*κ) + pad F hn hp hk d = wires F hn hp hk d :=
  Nat.add_sub_of_le (space F hn hp hk d)

def localGate (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d t : ℕ) :
    Circuit (widthAll n p κ t + pad F hn hp hk d) :=
  place (programLayout n p κ t _ (total F hn hp hk d)) (gates F hn hp hk d)

theorem localGate_run (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d t : ℕ) :
    Applied (κ:=κ) (a:=pad F hn hp hk d) (t:=t) (n:=n) (p:=p) (decode d)
      (localGate F hn hp hk d t) :=
  placed t (total F hn hp hk d) _ (gates_run F hn hp hk d)

def cycle (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t + pad F hn hp hk d) :=
  sandwich (prepareGate n p κ t _ J) (localGate F hn hp hk d t)

theorem cycle_length (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) :
    (cycle F hn hp hk d J).length = 2*J.length + (gates F hn hp hk d).length := by
  rw [cycle,ShearGatesDecode.length,prepare_cost,localGate,place_length]

def packed (D : Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    Circuit (widthAll n p κ (scratch D n κ) + pad F hn hp hk d) :=
  cycle F hn hp hk d (D.encode (size_pos hn) hk)

attribute [local irreducible] MainShearEnd.encode localGate pad ShearGatesDecode.sandwich MainShearEnd.prepareGate
theorem coherent (D : Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ)) (U : Block n p → Mat n)
    (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r j, v r j ≠ 0 → ShearGates.Supplied κ d j (U j)) :
    let C := packed F D hn hp hk d
    let E := encode (R:=R) (n:=n) (p:=p) (l:=l) κ (scratch D n κ) (pad F hn hp hk d)
    ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
      ‖lift C (E v) - E (operator U v)‖ ≤ Real.exp (-A*L) ∧
      ‖lift (dagger C) (E (operator U v)) - E v‖ ≤ Real.exp (-A*L) := by
  intro C E
  have hu := fun r j hz => hU r j ((weight_ne v r j).mp hz)
  have he := simulate (U:=U) (κ:=κ) (t:=scratch D n κ) (a:=pad F hn hp hk d)
    hn hl hL ha hκ (D.encode (size_pos hn) hk) (tested D hn hk hl hA hL ha hκ)
    (localGate F hn hp hk d (scratch D n κ)) (localGate_run F hn hp hk d (scratch D n κ))
    (weights v) (weight_norm v hv) (normalized v) (conditional_norm v)
    (fun r j hz => (hu r j hz).1) (fun r j hz => (hu r j hz).2)
  rw [assemble (restore v),assembled_output] at he
  have hnrm (w : State R n p l) : ‖E w‖ = ‖w‖ :=
    encode_norm (κ:=κ) (t:=scratch D n κ) (a:=pad F hn hp hk d) hn hl w
  change ‖lift C (E v) - E (operator U v)‖ ≤ Real.exp (-A*L) at he
  exact ⟨(hnrm v).trans hv,(hnrm (operator U v)).trans
    (((operator (R:=R) (l:=l) U).norm_map v).trans hv),he,
    (ShearEnd.reverse C (E v) (E (operator U v))).trans_le he⟩

end FourierSchur.MainHorner.Supplied

end
end

-- Main Horner Supplied Budget
section

/-! The two actual occupation calls and all their scratch bits fit the
same polynomial envelope as the supplied-matrix permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6150
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model ElementarySize
open MainShear (Family)
open MainCount (Driver)
open MainShearEnd (N B modes widthAll regSize SumWidth width_eq charge size_pos scratch)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)

variable {n p κ d t : ℕ} {τ : ℝ} {P : ℕ → ℕ} (F : Family τ)

def tariff (P : ℕ → ℕ) (z : ℕ) := 2*(z+2*P z)+⌈fee F⌉₊*z^6

theorem polynomial (hP : IsPolynomial P) : IsPolynomial (tariff F P) :=
  ((const 2).mul (ElementarySize.index.add ((const 2).mul hP))).add
    ((const ⌈fee F⌉₊).mul (ElementarySize.index.pow 6))

theorem amount (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) :
    widthAll n p κ t + pad F hn hp hk d + (cycle F hn hp hk d J).length =
      B (modes n) + (t+2*J.length) + (wires F hn hp hk d + (gates F hn hp hk d).length) := by
  rw [cycle_length]
  conv_rhs =>
    arg 2
    arg 1
    rw [← total F hn hp hk d,← width_eq]
  unfold widthAll SumWidth
  ring

theorem cycle_cost (hτ : Rank.omega < τ) (hP : IsPolynomial P)
    (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (hd : d ≤ p) (hv : bits (modes n) ≤ κ+1)
    (J : Circuit (SumWidth n κ t)) (hc : t+J.length ≤ modes n * P κ) :
    ((widthAll n p κ t + pad F hn hp hk d + (cycle F hn hp hk d J).length:ℕ):ℝ) ≤
      (n:ℝ)^τ * (tariff F P (parameter n p κ):ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : (n:ℝ)^2 ≤ (n:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith [Rank.two_le_omega])
  rw [amount,Nat.cast_add]
  apply (add_le_add (Nat.cast_le.mpr (charge (p:=p) hP hv hc)) (charged F hτ hn hp hk hd)).trans
  unfold tariff modes
  push_cast
  calc
    _ ≤ 2*(n:ℝ)^τ * ((parameter n p κ:ℝ)+2*P (parameter n p κ)) +
        (⌈fee F⌉₊:ℝ)*(n:ℝ)^τ*(parameter n p κ:ℝ)^6 := by
      have he := Nat.le_ceil (fee F)
      gcongr
    _ = _ := by ring

theorem packed_cost (D : Driver) (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ n p κ d (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ),
      d ≤ p → bits (modes n) ≤ κ+1 →
      ((widthAll n p κ (scratch D n κ) + pad F hn hp hk d +
        (packed F D hn hp hk d).length:ℕ):ℝ) ≤ (n:ℝ)^τ * (P (parameter n p κ):ℝ) := by
  obtain ⟨P,hP,hc⟩ := D.encode_bound
  exact ⟨tariff F P,polynomial F hP,fun n p κ d hn hp hk hd hv =>
    cycle_cost F (t:=scratch D n κ) hτ hP hn hp hk hd hv (D.encode (size_pos hn) hk)
      (hc (modes n) κ (size_pos hn) hk hv)⟩

end FourierSchur.MainHorner.Supplied

end
end

-- Main Horner Supplied Print
section

/-! Gate printer for the supplied-matrix program with count preparation.
Positions are computed from the same row-major register layout as in
the exponential program. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6450
noncomputable section
namespace FourierSchur.MainHorner.Supplied

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform
open MainShear (Family)
open MainCount (Driver)
open MainShearEnd (modes controlWidth SumWidth widthAll B size_pos scratch scratch_fast
  width_fast sum_fast modes_fast difference_fast regSize_fast programLayout wire position
  position_fast)

variable {τ : ℝ} {f u e l b : ℕ → ℕ} (F : Family τ)

theorem pad_fast (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0 < f z) (h₁ : ∀ z, 0 < u z) (hk : ∀ z, 2 ≤ e z) :
    Fast (fun z => pad F (hn z) (h₁ z) (hk z) (l z)) := by
  obtain ⟨A,D⟩ := maps_print F hf hp hκ hd hn h₁ hk
  exact difference_fast (bridgeRoom_fast A.input A.output A.printed D.printed)
    (regSize_fast hf hp.binary hκ.binary)

theorem localGate_print (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0 < f z) (h₁ : ∀ z, 0 < u z) (hk : ∀ z, 2 ≤ e z) (hb : Fast b) :
    Uniform parameters
      (fun z => widthAll (f z) (u z) (e z) (b z) + pad F (hn z) (h₁ z) (hk z) (l z))
      (fun z => localGate F (hn z) (h₁ z) (hk z) (l z) (b z)) := by
  have hc := gates_print F hf hp hκ hd hn h₁ hk
  have hj := binary_k (fun z => gates F (hn z) (h₁ z) (hk z) (l z))
  have hw := nplus (width_fast hf hp.binary hκ.binary hb) (pad_fast F hf hp hκ hd hn h₁ hk)
  have hu := (TMPlaceCore.fast_unsigned.comp hw).apply (u:=Prod.fst) hj
  have hq := nprod (fast_const 2) hκ.binary
  have hs := (hf.pair (hp.binary.pair (hq.pair (sum_fast hf hκ.binary hb)))).apply (u:=Prod.fst) hj
  exact uniform_place
    (u:=fun z => widthAll (f z) (u z) (e z) (b z) + pad F (hn z) (h₁ z) (hk z) (l z))
    (a:=fun z => b z+B (modes (f z))) hc
    (fun z => programLayout (f z) (u z) (e z) (b z) _ (total F (hn z) (h₁ z) (hk z) (l z)))
    (fun z => (f z,u z,2*e z,SumWidth (f z) (e z) (b z))) position position_fast
    (fun z i => wire _ _) hu hs

theorem cycle_print (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0 < f z) (h₁ : ∀ z, 0 < u z) (hk : ∀ z, 2 ≤ e z) (hb : Fast b)
    {J : ∀ z, Circuit (SumWidth (f z) (e z) (b z))}
    (hj : Uniform parameters (fun z => SumWidth (f z) (e z) (b z)) J) :
    Uniform parameters
      (fun z => widthAll (f z) (u z) (e z) (b z) + pad F (hn z) (h₁ z) (hk z) (l z))
      (fun z => cycle F (hn z) (h₁ z) (hk z) (l z) (J z)) := by
  have hw := width_fast hf hp.binary hκ.binary hb
  have hx := pad_fast F hf hp hκ hd hn h₁ hk
  have hc := uniform_flat hj (fun z => MainShearEnd.controlWidth (f z) (u z)) hw
  have ht := uniform_flat hc (fun z => pad F (hn z) (h₁ z) (hk z) (l z)) (nplus hw hx)
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append ht (localGate_print F hf hp hκ hd hn h₁ hk hb))
    (TMAdjoint.uniform_dagger ht)

theorem packed_print (D : Driver) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0 < f z) (h₁ : ∀ z, 0 < u z) (hk : ∀ z, 2 ≤ e z)
    (hv : ∀ z, LinearOccupationSort.bits (modes (f z)) ≤ e z+1) :
    Uniform parameters
      (fun z => widthAll (f z) (u z) (e z) (scratch D (f z) (e z)) +
        pad F (hn z) (h₁ z) (hk z) (l z))
      (fun z => packed F D (hn z) (h₁ z) (hk z) (l z)) :=
  cycle_print F hf hp hκ hd hn h₁ hk (scratch_fast D hf hκ)
    (J:=fun z => D.encode (size_pos (hn z)) (hk z))
    (D.encode_print (modes_fast hf) hκ (fun z => size_pos (hn z)) hk hv)

end FourierSchur.MainHorner.Supplied

end
end
