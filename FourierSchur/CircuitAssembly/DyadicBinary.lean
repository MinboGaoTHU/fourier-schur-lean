import FourierSchur.CircuitAssembly.Dyadic
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.RowOperations.RowRecursionPrintJoin
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.Permutations.PreparationError
import FourierSchur.RowOperations.RowExtensionPrinterChain
import FourierSchur.CircuitPrimitives.PermutationNetworkPair
import FourierSchur.Recursion.Direct

-- Main Dyadic Binary
section

/-! # Uniform exact dyadic amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits A2TM
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open ElementaryFixed (C W cv val)
open BitCircuit (code width)
open DyadicFlag (ndata ndigit total encode digit marks marked)
open FlagFourier (state)
open DiscreteGaussianPrint (cutRows cutCount cutFlag cut_before cut_safe cut_run cutRows_fast cutFlag_fast cutCount_fast cutWidth_fast)

theorem mgDyad_block (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1)
    (y : Bits (width (C d))) (t : Bits (mgDyadWork d)) :
    (y ≠ encode z → run (mgDyad d) (ket (join (encode z) (zeros (mgDyadWork d)))) (join y t) = 0) ∧
    (y = encode z → t = zeros (mgDyadWork d) →
      run (mgDyad d) (ket (join (encode z) (zeros (mgDyadWork d)))) (join y t) = cv z / 2) := by
  have h := FlagFourier.project (encode z) (DyadicFlag.scalePhase z) (Dyad.oracle d)
    (Dyad.oracle_run d z hz) y t
  exact ⟨h.1,fun hy ht => (h.2 hy ht).trans (DyadicFlag.digit_sum z hz)⟩

theorem mgDyad_size (d : ℕ) :
    d ≤ (mgDyad d).length ∧ mgDyadWork d + (mgDyad d).length ≤ 1000000*(d+1)^3 := by
  rw [mgDyad,FlagFourier.cast_length]
  constructor
  · have ht : ndigit d ≤ (BinaryQFT.transform (ndigit d)).length := SmallEraseTM.count_hadamards _ _
    rw [Dyad.machine,FlagFourier.sandwich,List.length_append,List.length_append,FlagFourier.lift_length]
    unfold ndigit at *
    omega
  · have hu := (FlagFourier.cost (n:=ndata d) (k:=ndigit d) (u:=Dyad.mem d) (Dyad.oracle d)).trans
      (Nat.add_le_add_left (Dyad.oracle_bound d) _)
    refine (Nat.add_le_add_left hu (mgDyadWork d)).trans ?_
    unfold mgDyadWork Dyad.mem Dyad.count Dyad.bits cutCount sumFee sltFee ndigit
    nlinarith [Nat.zero_le (d^3)]

theorem mgDyad_uniform :
    Uniform parameters (fun d => width (C d)+mgDyadWork d) mgDyad :=
  uniform_unary (w:=fun _ d => width (C d)+mgDyadWork d) (B:=fun _ => mgDyad)
    (fast_id (α:=ℕ)) (fun d => (mgDyad_size d).1) (mgDyad_print unaryValue_small)

theorem mgDyad_inverse :
    Uniform parameters (fun d => width (C d)+mgDyadWork d) (fun d => dagger (mgDyad d)) :=
  TMAdjoint.uniform_dagger mgDyad_uniform

theorem mgDyad_binary {f : ℕ → ℕ} (hf : Fast f) :
    Uniform parameters (fun q => width (C (f q))+mgDyadWork (f q)) (fun q => mgDyad (f q)) :=
  uniform_reindex mgDyad_uniform hf

theorem mgDyad_memory : Fast mgDyadWork := by
  have h := fast_id (α:=ℕ)
  have hd := nplus (nplus h (fast_const 1)) (fast_const 1)
  have hw := nplus (nprod (fast_const 2) h) (fast_const 4)
  have hc := nplus (sumFee_fast hw) (sltFee_fast hw)
  exact nplus (nplus hd (fast_const 1))
    (nplus (nplus (fast_const 2) (nplus (nprod (fast_const 4) hw) hc)) (fast_const 1))

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Heads Order
section

/-! The printed two-clock circuit acts on row-major payloads. Neither
the overflow flag nor the change of clock width inspects the payload.
In particular there is no permutation of the letter bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads
open Model SmallUniform Control ShuffleLift RowRecursion
open InteractionLayerNext
open NandCompiler (ket join)
open Tableaux (Word)
variable {M d N v s : ℕ}

theorem flag_pair (b : ℕ) (t : Bits (tag M)) (k l : Fin (M+1))
    (x y : Bits (letter M d)) (f : Bool) :
    run (RowRecursionPrint.circuit M d b)
        (ket (latched (pair (bits M) t k.val l.val x y) f (memory M))) =
      ket (latched (pair (bits M) t k.val l.val x y) (f ^^ overflow b k l) (memory M)) := by
  apply xor_run
  intro u hu hr
  have h : AtBits u 0 (pair (bits M) t k.val l.val x y) := by
    intro i
    rw [Nat.zero_add]
    exact hu i
  have hp := (at_join.mp h).2
  rw [Nat.zero_add] at hp
  obtain ⟨hx,hy⟩ := at_join.mp hp
  have hk : Encodes u (bits M) (fun i => tag M+i) k.val :=
    fun i hi => (at_join.mp hx).1 ⟨i,hi⟩
  have hl : Encodes u (bits M) (fun i => tag M+RectRegisters.A M d+i) l.val :=
    fun i hi => (at_join.mp hy).1 ⟨i,hi⟩
  have ht : M < 2^bits M := Nat.le_pow_clog (by decide) (M+1)
  have hm : ∀ j : Fin (M+1), min b M < j.val ↔ b < j.val := fun j => by omega
  exact (rows_result hr hk hl (by omega) (by omega) (by omega)).trans
    (by simp only [overflow,hm])

theorem prepare_bit (b : ℕ) (h : room M d ≤ N) (p : Bits (region M d)) (g : Bool)
    (hf : run (RowRecursionPrint.circuit M d b) (ket (latched p false (memory M))) =
      ket (latched p (false ^^ g) (memory M))) :
    run (prepare b h) (ReachPad ((strict h).le.trans (Nat.le_add_right _ 3)) (ket p)) =
      skipSlot N g (ReachPad (strict h).le (ket p)) := by
  have h₀ := h.trans (Nat.le_add_right _ 3)
  rw [prepare,run_append,← ReachPad_comp (raw_le M d) h₀,widen_run,latched_zero p (memory M),
    hf,Bool.false_xor,← latched_pad p g (memory M),ReachPad_comp]
  exact route_run (strict h) g p

theorem prepare_pair (b : ℕ) (h : room M d ≤ N) (t : Bits (tag M))
    (k l : Fin (M+1)) (x y : Bits (letter M d)) :
    run (prepare b h) (ReachPad ((strict h).le.trans (Nat.le_add_right _ 3))
        (ket (pair (bits M) t k.val l.val x y))) =
      skipSlot N (overflow b k l)
        (ReachPad (strict h).le (ket (pair (bits M) t k.val l.val x y))) := by
  exact prepare_bit b h (pair (bits M) t k.val l.val x y) (overflow b k l)
    (flag_pair b t k l x y false)

theorem guard_pair (b : ℕ) (h : room M d ≤ N) {c : Circuit N} (hc : quiet c)
    (t : Bits (tag M)) (k l : Fin (M+1)) (x y : Bits (letter M d)) :
    let f := overflow b k l
    let a := ReachPad (strict h).le (ket (pair (bits M) t k.val l.val x y))
    run (guardedTest b h c) (ReachPad ((strict h).le.trans (Nat.le_add_right _ 3))
        (ket (pair (bits M) t k.val l.val x y))) =
      slot (flat (N+2) 1) (fun _ => f)
        (ReachPad (Nat.le_add_right N 2) (if f then a else run c a)) := by
  dsimp only
  rw [guardedTest,guard,← List.append_assoc,← List.append_assoc]
  change run (prepare b h ++ parkCircuit c ++ finish N) _ = _
  rw [run_append,run_append,prepare_pair b h t k l,parkCircuit_run hc,finish_run]

theorem child_pair (hm : 1 ≤ M) (t : Bits (tag M)) (k l : Fin (M+1))
    (x y : Bits (letter M d)) (hk : k.val ≤ d*v) (hl : l.val ≤ d*v) :
    run (child hm d v) (ReachPad (old M d v) (ket (pair (bits M) t k.val l.val x y))) =
      ReachPad (new M d v) (ket (pair (bits (d*v)) t k.val l.val x y)) := by
  let hb := le_max_right (room M d) (extra M d v)
  have h₀ := left (tag M) (letter M d) (bits M) (bits (d*v))
  have h₁ := right (tag M) (letter M d) (bits M) (bits (d*v))
  have hM : M+1 ≤ 2^bits M := Nat.le_pow_clog (by decide) _
  have hv : d*v+1 ≤ 2^bits (d*v) := Nat.le_pow_clog (by decide) _
  erw [child,← ReachPad_comp h₀ hb,widen_run,
    action (tag_pos hm) t x y (k.isLt.trans_le hM) (l.isLt.trans_le hM)
      ((Nat.lt_succ_of_le hk).trans_le hv) ((Nat.lt_succ_of_le hl).trans_le hv),
    ReachPad_comp h₁ hb]

theorem physical_pair (hm : 1 ≤ M) (d v : ℕ) (t : Bits (tag M)) (k l : Fin (M+1))
    (x y : Bits s) (hs : s = letter M d)
    (h₀ : span (tag M) s (bits M) ≤ total M d v)
    (h₁ : span (tag M) s (bits (d*v)) ≤ total M d v) :
    let f := overflow (d*v) k l
    let a := ReachPad h₀ (ket (pair (bits M) t k.val l.val x y))
    let b := ReachPad h₁ (ket (pair (bits (d*v)) t k.val l.val x y))
    let u := ReachPad (h₀.trans (Nat.le_add_right _ 3)) (ket (pair (bits M) t k.val l.val x y))
    let z := slot (flat (total M d v+2) 1) (fun _ => f)
      (ReachPad (Nat.le_add_right _ 2) (if f then a else b))
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u := by
  subst s
  intro f a b u z
  have he : run (physical hm d v) u = z := by
    unfold physical u z a b f
    erw [guard_pair (d*v) (le_max_left (room M d) (extra M d v)) (child_quiet hm d v) t k l x y]
    split
    · rfl
    · rename_i hf
      have hp := (pass_spec _ _ _).mp (Bool.eq_false_iff.mpr hf)
      erw [child_pair hm t k l x y hp.1 hp.2]
  exact ⟨he,by rw [run_dagger,← he,LinearIsometryEquiv.symm_apply_apply]⟩

theorem order_old (M d v : ℕ) : tag M + Order.pairSize M d ≤ total M d v := by
  rw [Order.pairSize_eq]
  exact old M d v

theorem order_new (M d v : ℕ) :
    span (tag M) (M*Nat.clog 2 d) (bits (d*v)) ≤ total M d v := by
  have h : M*Nat.clog 2 d = letter M d := (ShuffleCost.word_width M d).symm
  rw [h]
  exact new M d v

theorem order_header (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    Order.word hd k x = header (bits M) k.val (Order.payload hd k x) :=
  congrArg (fun u => join u (Order.payload hd k x)) (funext (fin_numbered k))

theorem physical_order_lengths (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (t : Bits (tag M))
    (k l : Fin (M+1)) (x : Word k.val d) (y : Word l.val d) :
    let p := join t (join (Order.word hd k x) (Order.word hd l y))
    let q := pair (bits (d*v)) t k.val l.val (Order.payload hd k x) (Order.payload hd l y)
    let f := overflow (d*v) k l
    let a := ReachPad (order_old M d v) (ket p)
    let b := ReachPad (order_new M d v) (ket q)
    let u := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (ket p)
    let z := slot (flat (total M d v+2) 1) (fun _ => f)
      (ReachPad (Nat.le_add_right _ 2) (if f then a else b))
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u := by
  rw [order_header,order_header]
  exact physical_pair hm d v t k l (Order.payload hd k x) (Order.payload hd l y)
    (ShuffleCost.word_width M d).symm (order_old M d v) (order_new M d v)

theorem physical_order (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (t : Bits (tag M))
    (k : Fin (M+1)) (x y : Word k.val d) :
    let p := join t (Order.pair hd k x y)
    let q := pair (bits (d*v)) t k.val k.val (Order.payload hd k x) (Order.payload hd k y)
    let f := overflow (d*v) k k
    let a := ReachPad (order_old M d v) (ket p)
    let b := ReachPad (order_new M d v) (ket q)
    let u := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (ket p)
    let z := slot (flat (total M d v+2) 1) (fun _ => f)
      (ReachPad (Nat.le_add_right _ 2) (if f then a else b))
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u :=
  physical_order_lengths hm hd v t k k x y

theorem physical_order_pass (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (t : Bits (tag M))
    (k : Fin (M+1)) (x y : Word k.val d) (hk : k.val ≤ d*v) :
    let p := join t (Order.pair hd k x y)
    let q := pair (bits (d*v)) t k.val k.val (Order.payload hd k x) (Order.payload hd k y)
    let u := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (ket p)
    let z := ReachPad ((order_new M d v).trans (Nat.le_add_right _ 3)) (ket q)
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u := by
  have hf := (pass_spec (d*v) k k).mpr ⟨hk,hk⟩
  have he (a : Space (total M d v+2)) :
      slot (flat (total M d v+2) 1) (fun _ => false) a =
        ReachPad (Nat.le_add_right _ 1) a := by
    rw [← empty_last,RowRecursionBoundary.branches,map_zero,add_zero]
  simpa only [hf,Bool.false_eq_true,if_false,he,ReachPad_comp]
    using physical_order hm hd v t k x y

theorem physical_order_stop (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (t : Bits (tag M))
    (k : Fin (M+1)) (x y : Word k.val d) (hk : d*v < k.val) :
    let p := join t (Order.pair hd k x y)
    let u := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (ket p)
    let z := slot (flat (total M d v+2) 1) (fun _ => true)
      (ReachPad ((order_old M d v).trans (Nat.le_add_right _ 2)) (ket p))
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u := by
  have hf := (overflow_spec (d*v) k k).mpr (by rwa [max_self])
  simpa only [hf,if_true,ReachPad_comp] using physical_order hm hd v t k x y

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Row Recursion Print Heads Tight
section

/-! A single two-way address map resizes both clock registers and
both word buffers. Padding high addresses with zero works in either
direction, including the one-letter alphabet with no payload wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads.Tight
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open InteractionLayerNext OriginalAlphabet
open Tableaux (Word)
open NandCompiler (ket join)
variable {M K d k n a p s w e u : ℕ}

abbrev capacity (M : ℕ) (h : k ≤ M) : Fin (M+1) := ⟨k,Nat.lt_succ_of_le h⟩

theorem payload_digit (hd : 1 ≤ d) (h : k ≤ M) (x : Word k d)
    (i : Fin M) (b : Fin (Nat.clog 2 d)) :
    Order.payload hd (capacity M h) x (Hot.rows M (Nat.clog 2 d) ⟨i,b⟩) =
    if h' : i.val < k then (x ⟨i,h'⟩).val.testBit b.val else false := by
  have ht := Order.word_letter hd (capacity M h) x i b
  rw [Order.word,NandCompiler.join_right] at ht
  exact ht

theorem payload_read {v : ℕ → Bool} (hd : 1 ≤ d) (h : k ≤ M) (h' : k ≤ K)
    (x : Word k d) (hz : FixedPair v n)
    (hx : AtBits v a (Order.payload hd (capacity M h) x)) :
    Reads v (zeroHigh n (M*Nat.clog 2 d) (fun j => a+j))
      (Order.payload hd (capacity K h') x) := by
  intro j
  obtain ⟨⟨i,b⟩,rfl⟩ := (Hot.rows K (Nat.clog 2 d)).surjective j
  rw [payload_digit,zeroHigh]
  by_cases hi : i.val < M
  · let l := Hot.rows M (Nat.clog 2 d) ⟨⟨i.val,hi⟩,b⟩
    rw [if_pos (show (Hot.rows K (Nat.clog 2 d) ⟨i,b⟩).val < M*Nat.clog 2 d from l.isLt)]
    exact (hx l).trans (payload_digit hd h x ⟨i.val,hi⟩ b)
  · have hj : M*Nat.clog 2 d ≤ (Hot.rows K (Nat.clog 2 d) ⟨i,b⟩).val := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (not_lt.mp hi)).trans (Nat.le_add_left _ b.val)
    rw [if_neg (not_lt.mpr hj),dif_neg (by omega)]
    exact hz.1

def taps (n a w s e : ℕ) :=
  joinAt e (zeroHigh n w (fun i => a+i)) (zeroHigh n s (fun i => a+w+i))

theorem taps_before (h : a+w+s ≤ n) (e u : ℕ) :
    Accepts (n+2) (e+u) (taps n a w s e) :=
  join_safe (zeroHigh_safe (by omega) ((seq_at a w).weaken (by omega)) e)
    (zeroHigh_safe (by omega) ((seq_at (a+w) s).weaken (by omega)) u)

theorem taps_read {v : ℕ → Bool} (hd : 1 ≤ d) (h : k ≤ M) (h' : k ≤ K)
    (x : Word k d) (hz : FixedPair v n)
    (hx : AtBits v a (Order.word hd (capacity M h) x)) :
    Reads v (taps n a (bits M) (M*Nat.clog 2 d) (bits K))
      (Order.word hd (capacity K h') x) := by
  obtain ⟨hu,hx⟩ := at_join.mp hx
  have hu' : Encodes v (bits M) (fun j => a+j) k := fun j hj =>
    (hu ⟨j,hj⟩).trans (fin_numbered (capacity M h) ⟨j,hj⟩)
  have he := zeroHigh_nat ((Nat.lt_succ_of_le h).trans_le (Nat.le_pow_clog (by decide) _))
    hz hu' (bits K)
  refine Reads.joined ?_ (payload_read hd h h' x hz hx)
  exact fun j => (he j.val j.isLt).trans (fin_numbered (capacity K h') j).symm

def forward (p s w u e : ℕ) : WireRule (span p s w) (span p u e) 2 where
  rows := firstPair
  taps := joinAt p id (joinAt (e+u)
    (taps (span p s w) p w s e) (taps (span p s w) (p+(w+s)) w s e))
  live := firstPair_safe _
  before := join_safe ((seq_safe p).weaken (by unfold span; omega))
    (join_safe (taps_before (by unfold span; omega) _ _)
      (taps_before (by unfold span; omega) _ _))

theorem forward_run (hd : 1 ≤ d) (h : k ≤ M) (h' : k ≤ K)
    (t : Bits p) (x y : Word k d) :
    (forward p (M*Nat.clog 2 d) (bits M) (K*Nat.clog 2 d) (bits K)).Maps
      (join t (Order.pair hd (capacity M h) x y))
      (join t (Order.pair hd (capacity K h') x y)) := by
  intro v hv hr
  obtain ⟨ht,hw⟩ := at_join.mp hv
  rw [Nat.zero_add] at hw
  obtain ⟨hx,hy⟩ := at_join.mp hw
  have hz := firstPair_run hr
  exact (reads_seq ht).joined
    ((taps_read hd h h' x hz hx).joined (taps_read hd h h' y hz hy))

section
variable {n a w s e p u : ℕ → ℕ}

theorem taps_fast (hn : Fast n) (ha : Fast a) (hw : Fast w) (hs : Fast s) (he : Fast e) :
    TableBits (fun q => taps (n q) (a q) (w q) (s q) (e q)) := by
  intro i hi
  exact joinAt_fast he
    (zeroHigh_fast hn hw (S:=fun q j => a q+j) (fun {_} hj => nplus ha hj))
    (zeroHigh_fast hn hs (S:=fun q j => a q+w q+j) (fun {_} hj => nplus (nplus ha hw) hj)) hi

theorem forward_print (hp : Fast p) (hs : Fast s) (hw : Fast w) (hu : Fast u) (he : Fast e) :
    WireRule.Printed (fun q => forward (p q) (s q) (w q) (u q) (e q)) := by
  have h₁ := hp.comp TMPair.unpair.fst
  have h₂ := hs.comp TMPair.unpair.fst
  have h₃ := hw.comp TMPair.unpair.fst
  have h₄ := hu.comp TMPair.unpair.fst
  have h₅ := he.comp TMPair.unpair.fst
  have hn := span_fast h₁ h₂ h₃
  exact ⟨firstPair_fast,joinAt_fast h₁ (A:=fun _ => id) (fun {_} hi => hi)
    (joinAt_fast (nplus h₅ h₄) (taps_fast hn h₁ h₃ h₂ h₅)
      (taps_fast hn (nplus h₁ (nplus h₃ h₂)) h₃ h₂ h₅))⟩
end

end FourierSchur.RowRecursionPrint.Heads.Tight

end
end

-- Row Recursion Print Heads Error
section

/-! The two clocks, both lower-path registers, both masks and both
upper words have explicit digit-major encodings. The same physical
circuit handles all coherent inputs, including stopped lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads
open Model Control ShuffleLift RowRecursion AppendInsert
open InteractionLayerNext
open NandCompiler (ket join)
open RowCut (Words)
open CutLaw (act)
open CutWidth (cutoff)
open BitCircuit (code width)
open LabelConversion (Packed)
open AppendRoute (Reg Digit)
open scoped Classical
variable {M r d h w v Δ : ℕ} {L C A : ℝ}

abbrev TagHalf (M : ℕ) := Fin (M+1) × Packed M (Digit M) × Packed M (Digit M)
abbrev OrderedTag (M : ℕ) := TagHalf M × TagHalf M

def packHalf (u : Fin (M+1) × Bus M) : TagHalf M := (u.1,⟨u.2.1⟩,⟨u.2.2⟩)
def packTag (u : TagReg M) : OrderedTag M := (packHalf u.1,packHalf u.2)

theorem tag_width (M : ℕ) : tag M = width (OrderedTag M) := by
  simp only [tag,TagReg,OrderedTag,TagHalf,Bus,Reg,BitCircuit.width_product,
    BitCircuit.width_function,Fintype.card_fin]
  rfl

def orderTag (u : TagReg M) : Bits (tag M) :=
  code (packTag u) ∘ finCongr (tag_width M)

theorem orderTag_inj : Function.Injective (orderTag (M:=M)) := by
  intro u v h
  have h' : code (packTag u) = code (packTag v) := by
    funext j
    obtain ⟨i,rfl⟩ := (finCongr (tag_width M)).surjective j
    exact congrFun h i
  let unpack := fun v : TagHalf M => (v.1,v.2.1.data,v.2.2.data)
  exact congrArg (fun v : OrderedTag M => (unpack v.1,unpack v.2)) (BitCircuit.Encoding.inj h')

def orderRaw (hd : 1 ≤ d) (i : Upper M r d) : Bits (tag M + Order.pairSize M d) :=
  join (orderTag (clocks i)) (Order.pair hd (lengthField i) i.2.2.2.1 i.2.2.2.2)

def orderNarrow (hd : 1 ≤ d) (v : ℕ) (i : Upper M r d) :
    Bits (span (tag M) (M*Nat.clog 2 d) (bits (d*v))) :=
  pair (bits (d*v)) (orderTag (clocks i)) (lengthField i).val (lengthField i).val
    (Order.payload hd (lengthField i) i.2.2.2.1) (Order.payload hd (lengthField i) i.2.2.2.2)

theorem orderRaw_inj (hd : 2 ≤ d) (hc : r+d ≤ 2*M) :
    Function.Injective (orderRaw (M:=M) (r:=r) (d:=d) (by omega)) := by
  intro i j he
  obtain ⟨ht,hp⟩ := Fisher.join_eq.mp he
  refine unpack_inj hc (Prod.ext (orderTag_inj ht) (wire_inj hd ?_))
  have ha (z : Upper M r d) : wires (by omega : 1 ≤ d) (contents z) ∘ Order.order M d =
      Order.pair (by omega) (lengthField z) z.2.2.2.1 z.2.2.2.2 :=
    Order.pair_eq _ _ _ _
  funext a
  obtain ⟨b,rfl⟩ := (Order.order M d).surjective a
  exact congrFun ((ha i).trans (hp.trans (ha j).symm)) b

def orderedInput (hd : 1 ≤ d) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  liftWords (orderRaw hd) (act (upperWords M w r d h t) ψ)

def orderedOutput (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (orderNarrow hd v) (act (upperEncoder M r d t) (preGood M w r d h v t ψ))

def branchOutput (hd : 1 ≤ d) (v : ℕ) (i : Upper M r d) : Space (total M d v+3) :=
  let f := overflow (d*v) (lengthField i) (lengthField i)
  let x := ReachPad (order_old M d v) (ket (orderRaw hd i))
  let y := ReachPad (order_new M d v) (ket (orderNarrow hd v i))
  slot (flat (total M d v+2) 1) (fun _ => f)
    (ReachPad (Nat.le_add_right _ 2) (if f then x else y))

theorem physical_order_all (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (u : Words (Upper M r d)) :
    let a := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (liftWords (orderRaw hd) u)
    let b := ∑ i, u i • branchOutput hd v i
    run (physical hm d v) a = b ∧ run (dagger (physical hm d v)) b = a := by
  intro a b
  have he : run (physical hm d v) a = b := by
    simp only [a,b,liftWords,map_sum,map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun z => u i • z) (physical_order hm hd v (orderTag (clocks i))
      (lengthField i) i.2.2.2.1 i.2.2.2.2).1
  exact ⟨he,by rw [run_dagger,← he,LinearIsometryEquiv.symm_apply_apply]⟩

theorem physical_order_good (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    let good := act (upperEncoder M r d t) (preGood M w r d h v t ψ)
    run (physical hm d v) (ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3))
      (liftWords (orderRaw hd) good)) =
      ReachPad ((order_new M d v).trans (Nat.le_add_right _ 3)) (orderedOutput hd t v ψ) := by
  simp only [orderedOutput,liftWords,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : act (upperEncoder M r d t) (preGood M w r d h v t ψ) i = 0
  · rw [he,zero_smul,zero_smul]
  exact congrArg (fun z => act (upperEncoder M r d t) (preGood M w r d h v t ψ) i • z)
    (physical_order_pass hm hd v (orderTag (clocks i)) (lengthField i)
      i.2.2.2.1 i.2.2.2.2 (good_pass ψ i he)).1

theorem physical_order_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let hm : 1 ≤ M := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((order_old M (2*Δ) v).trans (Nat.le_add_right _ 3)) (orderedInput hd t ψ)
    let y := ReachPad ((order_new M (2*Δ) v).trans (Nat.le_add_right _ 3)) (orderedOutput hd t v ψ)
    let c := physical hm (2*Δ) v
    ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  intro hd hm t v x y c
  have he := tested_error hL hC hA hΔ hu hs ψ
  dsimp only [tested,ideal] at he
  rw [← pass_on_good,lift_distance _ (flag_inj (by omega) (by omega) _)] at he
  have hf : ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
    unfold x y c orderedInput
    rw [← physical_order_good hm hd t v ψ,← map_sub,LinearIsometryEquiv.norm_map,
      ← map_sub,LinearIsometry.norm_map,lift_distance _ (orderRaw_inj (by omega) (by omega))]
    exact he
  refine ⟨hf,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hf

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Row Recursion Print Heads Machine
section

/-! A guarded change of capacity. On the passing subspace this emits
two contiguous words of the target capacity with all other wires clean.
A stopped input keeps every original bit and sets the final flag. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads.Tight
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open InteractionLayerNext RowRecursion Control ShuffleLift
open NandCompiler (ket join)
open Tableaux (Word)
variable {M K d k s N : ℕ}

abbrev area (M K d : ℕ) := tag M + Order.pairSize K d

def budget (M K d : ℕ) := max (room M d) (area M M d + area M K d + 2 + 1)

theorem space (M K d : ℕ) : area M M d + area M K d + 2 < budget M K d :=
  (Nat.lt_succ_self _).trans_le (le_max_right (room M d) _)

theorem source (M K d : ℕ) : area M M d ≤ budget M K d :=
  le_trans (by omega) (show area M M d + area M K d + 2 ≤ budget M K d from (space M K d).le)

theorem target (M K d : ℕ) : area M K d ≤ budget M K d :=
  le_trans (by omega) (show area M M d + area M K d + 2 ≤ budget M K d from (space M K d).le)

theorem pos (hm : 1 ≤ M) (K d : ℕ) : 0 < area M K d :=
  (tag_pos hm).trans_le (Nat.le_add_right _ _)

def resize (hm : 1 ≤ M) (K d : ℕ) : Circuit (budget M K d) :=
  wireBridge
    (forward (tag M) (M*Nat.clog 2 d) (bits M) (K*Nat.clog 2 d) (bits K))
    (forward (tag M) (K*Nat.clog 2 d) (bits K) (M*Nat.clog 2 d) (bits M))
    (pos hm M d) (pos hm K d) (space M K d)

theorem resize_run (hm : 1 ≤ M) (hd : 1 ≤ d) (h : k ≤ M) (h' : k ≤ K)
    (t : Bits (tag M)) (x y : Word k d) :
    run (resize hm K d) (ReachPad (source M K d)
      (ket (join t (Order.pair hd (capacity M h) x y)))) =
      ReachPad (target M K d) (ket (join t (Order.pair hd (capacity K h') x y))) :=
  wireBridge_run (pos hm M d) (pos hm K d) (space M K d) (source M K d) (target M K d)
    (forward_run hd h h' t x y) (forward_run hd h' h t x y)

theorem resize_quiet (hm : 1 ≤ M) (K d : ℕ) : quiet (resize hm K d) :=
  quiet_wireBridge _ _ _ _ _

def machine (hm : 1 ≤ M) (K d : ℕ) : Circuit (budget M K d+3) :=
  guardedTest K (M:=M) (d:=d) (le_max_left _ _) (resize hm K d)

theorem fee (hm : 1 ≤ M) (K d : ℕ) :
    (machine hm K d).length ≤ price M (letter M d) +
      (2+29*(48+area M M d+2*area M K d)) := by
  apply (guardedTest_cost _ _ _).trans
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (wireBridge_fee _ _ _ _ _).2) _) _

theorem guard_raw (b : ℕ) (h : room M d ≤ N) {c : Circuit N} (hc : quiet c)
    (t : Bits (tag M)) (k : Fin (M+1)) (x y : Bits s) (hs : s = letter M d)
    (ha : span (tag M) s (bits M) ≤ N) :
    let f := overflow b k k
    let a := ReachPad ha (ket (pair (bits M) t k.val k.val x y))
    run (guardedTest b h c) (ReachPad (ha.trans (Nat.le_add_right _ 3))
        (ket (pair (bits M) t k.val k.val x y))) =
      slot (flat (N+2) 1) (fun _ => f)
        (ReachPad (Nat.le_add_right N 2) (if f then a else run c a)) := by
  subst s
  exact guard_pair b h hc t k k x y

def start (K : ℕ) (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (M+1))
    (x y : Word k.val d) :=
  ReachPad ((source M K d).trans (Nat.le_add_right _ 3)) (ket (join t (Order.pair hd k x y)))

def done (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (K+1)) (x y : Word k.val d) :=
  ReachPad ((target M K d).trans (Nat.le_add_right _ 3)) (ket (join t (Order.pair hd k x y)))

def halted (K : ℕ) (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (M+1))
    (x y : Word k.val d) :=
  slot (flat (budget M K d+2) 1) (fun _ => true)
    (ReachPad ((source M K d).trans (Nat.le_add_right _ 2)) (ket (join t (Order.pair hd k x y))))

theorem guarded (hm : 1 ≤ M) (K : ℕ) (hd : 1 ≤ d) (t : Bits (tag M))
    (k : Fin (M+1)) (x y : Word k.val d) :
    let f := overflow K k k
    let a := ReachPad (source M K d) (ket (join t (Order.pair hd k x y)))
    run (machine hm K d) (start K hd t k x y) =
      slot (flat (budget M K d+2) 1) (fun _ => f)
        (ReachPad (Nat.le_add_right _ 2) (if f then a else run (resize hm K d) a)) := by
  unfold start Order.pair
  rw [order_header,order_header]
  exact guard_raw K (le_max_left _ _) (resize_quiet hm K d) t k
    (Order.payload hd k x) (Order.payload hd k y) (ShuffleCost.word_width M d).symm (source M K d)

theorem passed (hm : 1 ≤ M) (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (M+1))
    (x y : Word k.val d) (hk : k.val ≤ K) :
    let a := start K hd t k x y
    let b := done hd t (capacity K hk) x y
    run (machine hm K d) a = b ∧ run (dagger (machine hm K d)) b = a := by
  intro a b
  have hf := (pass_spec K k k).mpr ⟨hk,hk⟩
  have he (z : Space (budget M K d+2)) :
      slot (flat (budget M K d+2) 1) (fun _ => false) z =
        ReachPad (Nat.le_add_right _ 1) z := by
    rw [← empty_last,RowRecursionBoundary.branches,map_zero,add_zero]
  have hr : run (resize hm K d) (ReachPad (source M K d)
        (ket (join t (Order.pair hd k x y)))) =
      ReachPad (target M K d) (ket (join t (Order.pair hd (capacity K hk) x y))) :=
    resize_run hm hd (Nat.le_of_lt_succ k.isLt) hk t x y
  have hx : run (machine hm K d) a = b := by
    simpa only [a,b,done,hf,Bool.false_eq_true,if_false,he,hr,ReachPad_comp]
      using guarded hm K hd t k x y
  exact ⟨hx,by rw [run_dagger,← hx,LinearIsometryEquiv.symm_apply_apply]⟩

theorem stopped (hm : 1 ≤ M) (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (M+1))
    (x y : Word k.val d) (hk : K < k.val) :
    let a := start K hd t k x y
    let b := halted K hd t k x y
    run (machine hm K d) a = b ∧ run (dagger (machine hm K d)) b = a := by
  intro a b
  have hf := (overflow_spec K k k).mpr (by rwa [max_self])
  have hx : run (machine hm K d) a = b := by
    simpa only [a,b,halted,hf,if_true,ReachPad_comp] using guarded hm K hd t k x y
  exact ⟨hx,by rw [run_dagger,← hx,LinearIsometryEquiv.symm_apply_apply]⟩

section
variable {m l u : ℕ → ℕ}
theorem area_fast (hm : Fast m) (hl : Fast l) (hu : Fast u) :
    Fast (fun q => area (m q) (l q) (u q)) :=
  span_fast (tag_fast hm) (nprod hl (digit_fast hu)) (bits_fast hl)

theorem budget_fast (hm : Fast m) (hl : Fast l) (hu : Fast u) :
    Fast (fun q => budget (m q) (l q) (u q)) :=
  max_fast (room_fast hm hu)
    (nplus (nplus (nplus (area_fast hm hm hu) (area_fast hm hl hu)) (fast_const 2)) (fast_const 1))

theorem resize_print (hm : Fast m) (hl : Fast l) (hu : Fast u) (hp : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => budget (m q) (l q) (u q))
      (fun q => resize (hp q) (l q) (u q)) :=
  wireBridge_print (area_fast hm hm hu) (area_fast hm hl hu) (fast_const 2)
    (budget_fast hm hl hu)
    (forward_print (tag_fast hm) (nprod hm (digit_fast hu)) (bits_fast hm)
      (nprod hl (digit_fast hu)) (bits_fast hl))
    (forward_print (tag_fast hm) (nprod hl (digit_fast hu)) (bits_fast hl)
      (nprod hm (digit_fast hu)) (bits_fast hm))
    (fun q => pos (hp q) _ _) (fun q => pos (hp q) _ _) (fun q => space (m q) (l q) (u q))

theorem machine_print (hm : Fast m) (hl : Fast l) (hu : Fast u) (hp : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => budget (m q) (l q) (u q)+3)
      (fun q => machine (hp q) (l q) (u q)) :=
  guardedTest_print hm hu hl (budget_fast hm hl hu) (fun _ => le_max_left _ _)
    (resize_print hm hl hu hp)

theorem machine_inverse (hm : Fast m) (hl : Fast l) (hu : Fast u) (hp : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => budget (m q) (l q) (u q)+3)
      (fun q => dagger (machine (hp q) (l q) (u q))) :=
  TMAdjoint.uniform_dagger (machine_print hm hl hu hp)
end

end FourierSchur.RowRecursionPrint.Heads.Tight

end
end

-- Row Recursion Print Heads Compact
section

/-! One printed circuit handles the complete coherent family. The exact
sum keeps all rejected words. In the projected output those words have
zero amplitude. Both clocks and both buffers have the new capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionPrint.Heads.Tight
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open InteractionLayerNext RowRecursion Control ShuffleLift
open NandCompiler (ket join)
open AppendInsert (Source parameter upperEncoder preGood)
open RowCut (Words)
open CutWidth (cutoff)
open CutLaw (act)
variable {M r d h w v Δ K : ℕ} {L C A : ℝ}

def kept (hd : 1 ≤ d) (i : Upper M r d) (hk : len i ≤ K) : Bits (area M K d) :=
  join (orderTag (clocks i)) (Order.pair hd (capacity K hk) i.2.2.2.1 i.2.2.2.2)

def image (K : ℕ) (hd : 1 ≤ d) (i : Upper M r d) : Space (budget M K d+3) :=
  if hk : len i ≤ K then
    ReachPad ((target M K d).trans (Nat.le_add_right _ 3)) (ket (kept hd i hk))
  else halted K hd (orderTag (clocks i)) (lengthField i) i.2.2.2.1 i.2.2.2.2

theorem machine_all (hm : 1 ≤ M) (K : ℕ) (hd : 1 ≤ d) (u : Words (Upper M r d)) :
    let a := ReachPad ((source M K d).trans (Nat.le_add_right _ 3)) (liftWords (orderRaw hd) u)
    let b := ∑ i, u i • image K hd i
    run (machine hm K d) a = b ∧ run (dagger (machine hm K d)) b = a := by
  intro a b
  have he : run (machine hm K d) a = b := by
    simp only [a,b,liftWords,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun z => u i • z)
    rw [image]
    split
    · rename_i hk
      exact (passed hm hd (orderTag (clocks i)) (lengthField i) i.2.2.2.1 i.2.2.2.2 hk).1
    · rename_i hk
      exact (stopped hm hd (orderTag (clocks i)) (lengthField i) i.2.2.2.1 i.2.2.2.2
        (lt_of_not_ge hk)).1
  exact ⟨he,by rw [run_dagger,← he,LinearIsometryEquiv.symm_apply_apply]⟩

def compactOutput (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    Space (area M (d*v) d) :=
  ∑ i : Upper M r d, act (upperEncoder M r d t) (preGood M w r d h v t ψ) i •
    (if hk : len i ≤ d*v then ket (kept hd i hk) else 0)

theorem machine_good (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    let good := act (upperEncoder M r d t) (preGood M w r d h v t ψ)
    run (machine hm (d*v) d) (ReachPad ((source M (d*v) d).trans (Nat.le_add_right _ 3))
      (liftWords (orderRaw hd) good)) =
      ReachPad ((target M (d*v) d).trans (Nat.le_add_right _ 3)) (compactOutput hd t v ψ) := by
  intro good
  rw [(machine_all hm (d*v) hd good).1]
  simp only [compactOutput,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : good i = 0
  · unfold good at *
    rw [he,zero_smul,zero_smul]
  · have hk := good_pass ψ i he
    rw [image,dif_pos hk,dif_pos hk]

theorem machine_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let hm : 1 ≤ M := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((source M (2*Δ*v) (2*Δ)).trans (Nat.le_add_right _ 3)) (orderedInput hd t ψ)
    let y := ReachPad ((target M (2*Δ*v) (2*Δ)).trans (Nat.le_add_right _ 3)) (compactOutput hd t v ψ)
    let c := machine hm (2*Δ*v) (2*Δ)
    ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  intro hd hm t v x y c
  have he := tested_error hL hC hA hΔ hu hs ψ
  dsimp only [tested,ideal] at he
  rw [← pass_on_good,lift_distance _ (flag_inj (by omega) (by omega) _)] at he
  have hf : ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
    unfold x y c orderedInput
    rw [← machine_good hm hd t v ψ,← map_sub,LinearIsometryEquiv.norm_map,
      ← map_sub,LinearIsometry.norm_map,lift_distance _ (orderRaw_inj (by omega) (by omega))]
    exact he
  refine ⟨hf,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hf

theorem machine_bound (hm : 1 ≤ M) (hd : d ≤ 2*M) (hn : K ≤ M) :
    let T := 8000*(M*(bits M+1))
    budget M K d + 3 ≤ T ∧ (machine hm K d).length ≤ T ∧
      (dagger (machine hm K d)).length ≤ T := by
  let B := M*(bits M+1)
  have h₁ : 1 ≤ B := Nat.mul_pos hm (Nat.succ_pos _)
  have h₂ : bits M+1 ≤ B := Nat.le_mul_of_pos_left _ hm
  have h₄ : M*bits (2*M) ≤ B := Nat.mul_le_mul_left M (AppendRoute.size_le M)
  have h₅ : letter M d ≤ B := by
    rw [letter,ShuffleCost.word_width]
    exact (Nat.mul_le_mul_left M (Nat.clog_mono_right 2 (by omega : d ≤ 2*M+1))).trans h₄
  have h₆ : tag M ≤ 6*B := by
    simp only [tag,TagReg,AppendInsert.Bus,AppendRoute.Reg,BitCircuit.width_product,
      BitCircuit.width_function,Fintype.card_fin]
    change (bits M+(M*bits (2*M)+M*bits (2*M)))+
      (bits M+(M*bits (2*M)+M*bits (2*M))) ≤ 6*B
    omega
  have hx : region M d ≤ 10*B := by
    change tag M+(bits M+letter M d+(bits M+letter M d)) ≤ _
    omega
  have ha : area M M d ≤ 10*B := by
    rw [area,Order.pairSize_eq]
    exact hx
  have hb : area M K d ≤ area M M d := by
    have hl : Order.wordSize K d ≤ Order.wordSize M d :=
      Nat.add_le_add (Nat.clog_mono_right 2 (Nat.succ_le_succ hn))
        (Nat.mul_le_mul_right _ hn)
    exact Nat.add_le_add_left (Nat.add_le_add hl hl) _
  have hp : price M (letter M d) ≤ 5000*B := by
    change _ ≤ 5000*(M*(bits M+1))
    rw [← Nat.mul_assoc]
    exact price_bound hm hd
  have hu : budget M K d ≤ 5010*B := by
    apply max_le
    · have hw := (full_price M d K).1
      exact hw.trans (by change region M d + price M (letter M d) ≤ _; omega)
    · omega
  have hc := fee hm K d
  intro T
  rw [dagger_cost]
  change _ ≤ 8000*B ∧ _ ≤ 8000*B ∧ _ ≤ 8000*B
  omega

theorem cutoff_le (hs : r+d ≤ 2*M) (hu : 4*d ≤ r+d) (w : ℕ) :
    d * cutoff M (r+d) w ≤ M := by
  let v := cutoff M (r+d) w
  have h₀ : v ≤ (2*M+(r+d)-1)/(r+d) := min_le_right _ _
  have h₁ := Nat.mul_le_mul_right (r+d) h₀
  have h₂ := h₁.trans (Nat.div_mul_le_self (2*M+(r+d)-1) (r+d))
  rw [Nat.mul_comm v] at h₂
  have h₃ := Nat.mul_le_mul_right v hu
  rw [Nat.mul_assoc] at h₃
  change d*v ≤ M
  omega

theorem selected_bound (hm : 1 ≤ M) (hs : r+d ≤ 2*M) (hu : 4*d ≤ r+d) (w : ℕ) :
    let K := d * cutoff M (r+d) w
    let T := 8000*(M*(bits M+1))
    budget M K d + 3 ≤ T ∧ (machine hm K d).length ≤ T ∧
      (dagger (machine hm K d)).length ≤ T :=
  machine_bound hm (by omega) (cutoff_le hs hu w)

def entry (M r d w : ℕ) : Σ n, Circuit n :=
  ⟨budget (M+1) (d*cutoff (M+1) (r+d) w) d+3,
    machine (Nat.succ_pos M) (d*cutoff (M+1) (r+d) w) d⟩

def selected (q : ℕ) : Σ n, Circuit n :=
  entry q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem select_correct (hm : 1 ≤ M) (r d w : ℕ) :
    selected (request (M-1) r d w) =
      ⟨budget M (d*cutoff M (r+d) w) d+3,machine hm (d*cutoff M (r+d) w) d⟩ := by
  rw [selected,request,Nat.unpair_pair,Nat.unpair_pair,Nat.unpair_pair]
  cases M with
  | zero => omega
  | succ _ => rfl

theorem print_selected :
    Uniform parameters (fun q => (selected q).1) (fun q => (selected q).2) := by
  have x := TMPair.unpair.comp TMPair.unpair.fst
  have y := TMPair.unpair.comp TMPair.unpair.snd
  have m := nplus x.fst (fast_const 1)
  exact machine_print m (cutoff_fast m x.snd y.fst y.snd) y.fst (fun _ => Nat.succ_pos _)

theorem print_selected_inverse :
    Uniform parameters (fun q => (selected q).1) (fun q => dagger (selected q).2) :=
  TMAdjoint.uniform_dagger print_selected

end FourierSchur.RowRecursionPrint.Heads.Tight

end
end

-- Row Recursion Print Heads Layout
section

/-! The physical order at the split exit and the input to the length test
give the same padded state. Parenthesization changes no wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionPrint.Heads
open Model RowRecursion InteractionLayerNext RowExtensionPrinter
open SmallUniform (basisPad basisPad_eq basisPad_read at_join read_all)
open LabelConversion (Packed)
open NandCompiler (ket join)
open BitCircuit (code width)
open RowCut (Words)
variable {M d r a n m N : ℕ}

theorem orderPad_cast (h : m = n) (x : Bits n) (p : Bits a) (N : ℕ) :
    basisPad N (join (x ∘ finCongr h) p) = basisPad N (join x p) := by
  subst n
  rfl

theorem orderPad_reassociate (x y : Bits n) (b c d e : Bits m) (p : Bits a) (N : ℕ) :
    basisPad N (join (join (join x (join b c)) (join y (join d e))) p) =
      basisPad N (join (join (join (join (join x b) c) y) (join d e)) p) := by
  apply basisPad_read (by omega)
  have ht := read_all (join (join (join x (join b c)) (join y (join d e))) p)
  simp only [at_join,Nat.zero_add,Nat.add_assoc] at ht ⊢
  exact ⟨⟨⟨⟨⟨ht.1.1.1,ht.1.1.2.1⟩,ht.1.1.2.2⟩,ht.1.2.1⟩,ht.1.2.2⟩,ht.2⟩

def stageLabel (u : TagReg M) :=
  code (((((u.1.1,Packed.mk u.1.2.1),Packed.mk u.1.2.2),u.2.1),
    (Packed.mk u.2.2.1,Packed.mk u.2.2.2)))

theorem orderPad_label (u : TagReg M) (p : Bits a) (N : ℕ) :
    basisPad N (join (orderTag u) p) = basisPad N (join (stageLabel u) p) := by
  rw [orderTag,orderPad_cast]
  simp only [packTag,packHalf,stageLabel,HodgeLift.code_prod]
  exact orderPad_reassociate _ _ _ _ _ _ _ _

theorem orderPad_exit (hd : 2 ≤ d) (i : Upper M r d) (N : ℕ) :
    basisPad N (orderRaw (by omega) i) = basisPad N (code (Ports.back hd i)) := by
  rw [orderRaw,orderPad_label]
  refine (congrArg (fun p => basisPad N (join (stageLabel (clocks i)) p))
    (Order.pair_code (by omega : 1 ≤ d) (lengthField i) i.2.2.2.1 i.2.2.2.2)).trans ?_
  exact congrArg (basisPad N) (HodgeLift.code_prod (Ports.back hd i).1 (Ports.back hd i).2).symm

theorem orderPad_coherent (hd : 2 ≤ d) (u : Words (Upper M r d))
    (ha : tag M + Order.pairSize M d ≤ N)
    (hb : width (((((Fin (M+1) × Packed M (AppendRoute.Digit M)) ×
      Packed M (AppendRoute.Digit M)) × Fin (M+1)) ×
      (Packed M (AppendRoute.Digit M) × Packed M (AppendRoute.Digit M))) ×
      RowHalvingPrint.Block M d × RowHalvingPrint.Block M d) ≤ N) :
    ReachPad ha (liftWords (orderRaw (by omega)) u) =
      ReachPad hb (liftWords (fun i => code (Ports.back hd i)) u) := by
  simp only [liftWords,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun x => u i • x) ((basisPad_eq ha _).symm.trans
    ((orderPad_exit hd i N).trans (basisPad_eq hb _)))

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Row Recursion Print Heads Columns
section

/-! Identify the compact output with the columns consumed by the child. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionPrint.Heads.Tight
open Model AppendInsert
open RectShift (front front_ket)
open RowRecursionBoundary (block_column Live res fit)
open InteractionLayerNext RowRecursion Control ShuffleLift
open NandCompiler (ket join)
open AppendInsert (Source parameter upperEncoder preGood)
open RowCut (Words)
open CutWidth (cutoff)
open CutLaw (act act_apply)
variable {M r d h w v Δ K : ℕ} {L C A t : ℝ}

def tagLive (i : Live M r d v) : Bits (tag M) :=
  orderTag ((lowerClock i.val.1,i.val.2.1,RowRecursionSplit.marks M d i.val.2.2.1.2.1,
    RowRecursionSplit.marks M d i.val.2.2.1.2.2) : TagReg M)

theorem compact_column (hd : 1 ≤ d) (i : Live M r d v) :
    ∑ j : Upper M r d, upperEncoder M r d t j i.val •
      (if hk : len j ≤ d*v then ket (kept hd j hk) else 0) =
      front (tagLive i) (Order.column hd t (fit (res i))) := by
  have hn : i.val.2.2.1.1.val ≤ d*v := Nat.le_of_lt_succ (fit (res i)).1.isLt
  rcases i with ⟨⟨a,k,z,p⟩,hp⟩
  unfold upperEncoder encoder HeckeFactor.residual
  rw [block_column,block_column,block_column,Fintype.sum_prod_type]
  simp only [Order.column,front,map_sum,map_smul]
  have hk := @front_ket
  unfold front at hk
  simp only [hk]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  dsimp only [len] at hn ⊢
  erw [dif_pos hn] <;> rfl

def columns (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r d v, preGood M w r d h v t ψ i.val •
    front (tagLive i) (Order.column hd t (fit (res i)))

theorem compact_columns (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    compactOutput hd t v ψ = columns hd t v ψ := by
  simp only [compactOutput,columns,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm,← Fintype.sum_subtype_add_sum_subtype (fun i => preWidth i ≤ v)]
  have hz (i : Stage M r d) (hi : ¬preWidth i ≤ v) : preGood M w r d h v t ψ i = 0 := by
    by_contra he
    exact hi (length_test ψ i he).1
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={i : Stage M r d // ¬preWidth i ≤ v})),add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← compact_column]
    erw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by erw [mul_comm (upperEncoder M r d t j i.val),mul_smul]
  · intro i _
    simp only [hz _ i.property,mul_zero,zero_smul,Finset.sum_const_zero]

theorem ordered_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    ‖orderedInput (by omega) t ψ‖ = ‖ψ‖ := by
  rw [orderedInput,lift_norm _ (orderRaw_inj hd hc),← pre_words ht,
    iso_norm _ (upperEncoder_iso ht ..),before_norm ht]

theorem columns_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖columns (by omega) t v ψ‖ = ‖preGood M w r d h v t ψ‖ ∧
    ‖columns (by omega) t v ψ‖ ≤ ‖ψ‖ := by
  have hm : 1 ≤ M := by omega
  have he : ‖columns (by omega) t v ψ‖ = ‖preGood M w r d h v t ψ‖ := by
    rw [← compact_columns,← (ReachPad ((target M (d*v) d).trans (Nat.le_add_right _ 3))).norm_map,
      ← machine_good hm _ t v ψ,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,
      lift_norm _ (orderRaw_inj hd hc),iso_norm _ (upperEncoder_iso ht ..)]
  exact ⟨he,he.trans_le ((packed_norm_eq hd hc ht v ψ).symm.trans_le (packed_norm hd hc ht v ψ))⟩

theorem columns_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let hm : 1 ≤ M := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((source M (2*Δ*v) (2*Δ)).trans (Nat.le_add_right _ 3)) (orderedInput hd t ψ)
    let y := ReachPad ((target M (2*Δ*v) (2*Δ)).trans (Nat.le_add_right _ 3)) (columns hd t v ψ)
    let c := machine hm (2*Δ*v) (2*Δ)
    ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  simpa only [compact_columns] using machine_error hL hC hA hΔ hu hs ψ

end FourierSchur.RowRecursionPrint.Heads.Tight

end
end

-- Main Physical Finite
section

/-! Installations whose literal rate may be arbitrarily large. Combine a
finite collection of admissible sizes for the sole purpose of licensing
bank calls. Preserve the exact local rate for each use. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open TransformReduction (Machine ready OnClock)
open InteractionLayerNext (Installed Layer61)
open RowCircuitGenerator (Ticket)
open RowHalvingPrint (decode)
open scoped Classical

def admits (V : Machine) (lib : ℕ → ℕ → ℕ → Library)
    (rate : ℕ → ℕ → ℕ → ℕ) (G : Polynomial ℕ) (δ : ℕ → ℝ) (t K : ℕ) :=
  ∀ N ≥ K, G.eval N ≤ N^t ∧
  ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
    Installed V (lib M D N) N M D (G.eval N) (rate M D N) (δ N)

variable {V T : Machine} {t K N M D L e : ℕ} {lib : ℕ → ℕ → ℕ → Library}
  {rate : ℕ → ℕ → ℕ → ℕ} {G : Polynomial ℕ} {δ : ℕ → ℝ} {z : Ticket}

def dimLimit (N : ℕ) : ℕ := ⌈Real.exp N⌉₊ + 1

def totalRate (rate : ℕ → ℕ → ℕ → ℕ) (N : ℕ) :=
  ∑ i : Fin (dimLimit N), ∑ j : Fin (dimLimit N), rate i.val j.val N

theorem cap_lt {m : ℕ} (hm : (m:ℝ) ≤ Real.exp N) : m < dimLimit N :=
  Nat.lt_succ_of_le (Nat.cast_le.mp (hm.trans (Nat.le_ceil _)))

theorem totalRate_bound (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N) :
    rate M D N ≤ totalRate rate N := by
  let i : Fin (dimLimit N) := ⟨M,cap_lt hM⟩
  let j : Fin (dimLimit N) := ⟨D,cap_lt hD⟩
  refine le_trans ?_ (Finset.single_le_sum
    (f:=fun k : Fin (dimLimit N) => ∑ l : Fin (dimLimit N), rate k.val l.val N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f:=fun l : Fin (dimLimit N) => rate i.val l.val N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem admits.priced (h : admits V lib rate G δ t K) (hn : K ≤ N) :
    Priced (joinBank lib N) (totalRate rate N) := by
  rintro n b U ⟨m,d,hm,hd,hM,hD,hU⟩
  have hi := (h N hn).2 m d hm hd hM hD
  have hp := (hi.2.2.1 1 Nat.zero_lt_one hd).prices n b U hU
  exact hp.trans (Nat.mul_le_mul_left _ (totalRate_bound hM hD))

theorem admits.ready (h : admits V lib rate G δ t K) (hn : K ≤ N)
    {x : RowHalvingScale.Call} (hx : RowHalvingScale.Valid x.change.cap 1 N x) :
    TransformReduction.ready V (joinBank lib N) t N x := by
  obtain ⟨_,hm,hM,hd,_,_,_,_,_,hD,_⟩ := hx
  exact ⟨G.eval N,totalRate rate N,δ N,(h N hn).1,
    joined ((h N hn).2 _ _ hm hd hM hD)
      (fun _ _ _ hu => ⟨x.change.cap,x.D,hm,hd,hM,hD,hu⟩) (h.priced hn)⟩

def atAddress (lib : ℕ → ℕ → ℕ → Library) (L : ℕ) (z : Ticket) :=
  lib (decode z.1).change.cap (decode z.1).D (L^2)

theorem admits.local_run (h : admits V lib rate G δ t K)
    (hl : Layer61 V T t K e) (hn : K ≤ L^2) (hz : OnClock L z) :
    ∃ l, TransformReduction.actual V T (atAddress lib L z) L e z l := by
  obtain ⟨_,hm,hM,hd,_,_,_,_,_,hD,_⟩ := hz.2.2.2.2.1
  exact TransformReduction.serve hl hn hz ⟨G.eval (L^2),
    rate (decode z.1).change.cap (decode z.1).D (L^2),δ (L^2),(h _ hn).1,
    (h _ hn).2 _ _ hm hd hM hD⟩

end FourierSchur.MainPhysical

end
end

-- Main Physical Local
section

/-! Obtain the node's actual tokens and dimension record using the union
of installed libraries. Every Fourier child is supplied at its prescribed
width by the direct gate bound. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical RecursionNode
open RowHalvingPrint (Token decode)
open InteractionLayerNext (Layer61)
open TransformReduction (Machine Resources ChildSupply degree)
open TransformReduction.Local (tokens ledger box)
open Recursion (Node radius weight)
open GateBounds (narrow)
variable {V T : Machine} {t K A L m W e : ℕ}
  {table : ℕ → ℕ → ℕ → Library}

def childAccuracy (L A : ℕ) :=
  min (1/10:ℝ) (Real.exp (-((A:ℝ)+7)*L))

def childPrice (J b : ℝ) (L A n w : ℕ) :=
  weight ((5:ℝ)-2) n w * (J * Real.log (2*n/childAccuracy L A)^b)

theorem children_here (h : GateBounds.GateTheorem Main.data 5) :
    ∃ J b : ℝ, 0 < J ∧ 0 < b ∧ ∀ {L m W A : ℕ},
      (∀ i ∈ fourierChildren L m W,
        2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) →
      ChildSupply L m W A (childPrice J b L A) (fun _ => childAccuracy L A) := by
  obtain ⟨J,b,hj,hb,hf⟩ := h
  refine ⟨J,b,hj,hb,?_⟩
  intro L m W A hi i hx
  obtain ⟨hn,_,hw,_⟩ := hi i hx
  have hp : 0 < childAccuracy L A := lt_min (by norm_num) (Real.exp_pos _)
  obtain ⟨a,U,hg,hu⟩ := (hf i.1 2 i.2 (childAccuracy L A)
    hn le_rfl hw hp (min_le_left ..)).2.1
  exact ⟨min_le_right ..,a,U,hg,fun x y hv hm => (hu x y hv hm).1⟩

def at_node (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (K e : ℕ) : Prop :=
  ∃ (J b : ℝ) (c : ℕ), 0 < J ∧ 0 < b ∧
  ∀ a : ℝ, 0 < a → let A := ⌈a⌉₊
  ∀ {L m W : ℕ}, 1000+64*(A:ℝ) ≤ L → K ≤ L^2 →
    1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    let g := childPrice J b L A
    let r := degree c e 0
    let lib := joinBank table (L^2)
    ∃ (ts : Token → List ℕ) (D : Node m W ((L:ℝ)^r)),
      Resources V T lib L m W A e ts c r ∧
      List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
      ChildSupply L m W A g (fun _ => childAccuracy L A) ∧
      (narrow Main.data m W).both
        (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
          22*invoice g (fourierChildren L m W)) (Real.exp (-a*L))

theorem node_here (hp : access V table t K) (hl : Layer61 V T t K e)
    (hg : GateBounds.GateTheorem Main.data 5) : at_node V T table K e := by
  obtain ⟨J,b,hj,hb,hch⟩ := children_here hg
  obtain ⟨c,run⟩ := TransformReduction.reduction hl
  refine ⟨J,b,c,hj,hb,?_⟩
  intro a ha A L m W hL hK hw hw' hm he g r lib
  have hx : 1000 ≤ L := by
    exact_mod_cast (show (1000:ℝ) ≤ L by linarith [Nat.cast_nonneg (α:=ℝ) A])
  have ht : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) := by
    unfold InitCapacity.factor
    linarith
  obtain ⟨j,k,htime,hchild,_,stage⟩ := run a ha hL hK hw hw' hm he
  have ready : ∀ x ∈ tokens L m W A, TransformReduction.ready V lib t (L^2) (decode x) := by
    intro x hr
    obtain ⟨q,hq,ha'⟩ := List.mem_flatMap.mp hr
    have hc := TransformReduction.ticket_clock (by omega) hw hw' hm he ht hq (htime q hq) ha'
    exact ready_all hp hK hc.2.2.2.2.1
  obtain ⟨ts,book,pack⟩ := stage ready
  have hcost := (TransformReduction.overhead c e 0 (F:=0) (by positivity) hx).2.2
  obtain ⟨D,hd,htens,finish⟩ := pack ((L:ℝ)^r) hcost
  have hsup := hch (A:=A) hchild
  exact ⟨ts,D,TransformReduction.resources c 0 hx hw hw' hm he ht htime book,
    hd,htens,hsup,(finish _ _ hsup).1⟩

end FourierSchur.MainPhysical

end
end

-- Main Physical Whole
section

/-! One physical library for all tickets of the two traversal modes. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainPhysical
open QueryPhysical
open TransformReduction (Machine ready tape_clock)
open RecursionNode (Tree internal_precision priced_at_precision)
open RecursionNodePrint (usable usable_iff)
open RowHalvingPrint (decode)
open InteractionLayerNext (Layer61)
open RowEncoding (Complete)
variable {V T : Machine} {t K e k n W : ℕ} {ε : ℝ}
  {table : ℕ → ℕ → ℕ → Library}

theorem access_tape (h : access V table t K)
    (hk : 2 ≤ k) (hN : K ≤ (2000*k)^2) (hw : 1 ≤ W) (hw' : W ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hx : Real.log (2*n/ε) ≤ k) :
    let L := 2000*k
    ∀ z ∈ RowCircuitGenerator.tape L (2*k+1) n W 1,
      ready V (joinBank table (L^2)) t (L^2) (decode z.1) := by
  intro L z hz
  obtain ⟨hL,hlarge,_,hm,hsize,_⟩ := internal_precision hk (hw.trans hw') he he' hx
  obtain ⟨_,run⟩ := priced_at_precision
  obtain ⟨p,tree,_⟩ := run hk hw hw' he he' hx
  have ht : Tree L (2*k+1) n W ((1:ℕ):ℝ) p := by simpa only [Nat.cast_one] using tree
  have hu : usable L n W := (usable_iff ..).mpr ⟨by unfold L; omega, hw, hw', hm⟩
  have hc := tape_clock ht (A:=1) rfl hu hsize (by simpa [L] using hlarge) z hz
  exact ready_all h hN hc.2.2.2.2.1

def whole (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (K e : ℕ) : Prop :=
  ∀ stop : Bool, ∃ c : ℕ, ∀ {k n W : ℕ} {ε : ℝ},
    2 ≤ k → K ≤ (2000*k)^2 → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ k →
    let L := 2000*k
    Complete stop V T (joinBank table (L^2)) L (2*k+1) n W 1 e c ε

theorem both_modes (h : access V table t K) (ht : Layer61 V T t K e) :
    whole V T table K e := by
  intro stop
  obtain ⟨c,run⟩ := RowEncoding.at_precision stop ht
  refine ⟨c,?_⟩
  intro i m w err hi hK hw hm he he' hx
  exact run hi hK hw hm he he' hx (access_tape h hi hK hw hm he he' hx)

end FourierSchur.MainPhysical

end
end
