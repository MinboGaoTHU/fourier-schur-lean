import FourierSchur.PulseGeneration.Flag
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.ExteriorPowers.MomentEstimates
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import FourierSchur.HarmonicAnalysis.GroupPulseProduct
import FourierSchur.Interactions.LinkPlan
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Interactions.PriceChecked
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.SchurTransform.TrimmingCost

-- Row Halving Paid Assembly
section

/-! Combined physical bound for the length-by-length implementation.
Choose the halving depth before the changes, choose a common phase
program, then instantiate its actual schedules at all 2J+4 positions.
The displayed cost includes the length-selection overhead. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowHalvingPrint (explicitJ decode callCode_eq)
open RowRecursionPrice (boundary changes)
open InitLaunch (Domain)
open InitCapacity (factor)
open GateBounds (narrow)
open RowHalving (permutation)
open QueryPhysical (Library Priced)
open InteractionLayerLedger (Guard guard_priced)
open QueryPulseThreshold (callExponent)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)

theorem prices {lib : Library} {L M r v J G R : ℕ} {A B δ : ℝ}
    (hb : Devices lib L M r v J G R A B δ) : Priced (Guard lib) (22*R) := by
  have hc : undo L r v ⟨M,r,v,false⟩ ∈ calls L M r v J := by
    apply List.mem_append.mpr
    exact Or.inr (List.mem_map.mpr ⟨⟨M,r,v,false⟩,List.mem_reverse.mpr (by simp [changes]),rfl⟩)
  exact guard_priced (hb _ hc).prices

theorem physical (A : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C B₀ : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let N := scale A B L
    let codes := printed L M r v A
    B₀ ≤ N → codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ N^3 ∧
      Inside (-1) (program n p (-1)) ∧
      ∀ {G R t : ℕ} {δ : ℝ}, Devices lib L M r v J G R A B δ →
      δ ≤ Real.exp (-callExponent (power A) 1 10 * N) →
      2 ≤ t → G ≤ N^t → R ≤ N^t →
      ∃ ys : Schedules M N A, Working L M r v J N n p A ys ∧
        Priced (Guard lib) (22*R) ∧
        (Wired L M r v J N t n p A ys →
        ∃ T, Compiled (Guard lib) L M r v J (charge M N t A) (RowHalvingPaid.mass M N t A)
          (((M:ℝ)/r)*G) (allot A L) T ∧
        ∀ {g g' : ℝ},
        (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
        (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
        Certificate (Guard lib) (fun x : Domain M r v => InitWires.src x.val)
          (permutation (data h).2.2.1) (budget M L J (charge M N t A) A B g g' K C e c)
          (Real.exp (-(A:ℝ)*L)) ((2*J+4)*RowHalvingPaid.mass M N t A)
          (((M:ℝ)/r)*G) ((codes.map decode).flatMap (emit T))) := by
  obtain ⟨K,C,e,c,hx⟩ := execute A B hB
  obtain ⟨B₀,_,hg⟩ := generate A (by positivity)
  refine ⟨K,C,B₀,e,c,?_⟩
  intro lib L M r v h ha hl hL J N codes hN
  obtain ⟨b,_,hw,he,hlen,hcodes,hfg⟩ := hx (lib:=Guard lib) h ha hl hL
  have h4 : 4 ≤ L := by exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) A] : 4 ≤ (L:ℝ))
  obtain ⟨n,p,ho,hlg,hi,hbuild⟩ := hg h ha h4 hw he hN
  refine ⟨hlen,hcodes,n,p,ho,hlg,hi,?_⟩
  intro G R t δ hb hd ht hG hR
  obtain ⟨ys,hys,huse⟩ := hbuild hb hd ht hG hR
  refine ⟨ys,hys,prices hb,?_⟩
  intro hpaid
  obtain ⟨T,hT⟩ := huse hpaid
  exact ⟨T,hT,fun hf hf' => hfg hT hf hf'⟩

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Fit
section

/-! Aggregate all 2J+4 bills using the actual initialization length.
The same polynomial bounds the ordinary part and the sum of squared
tensor dimensions. Pricing individual devices yields a word of gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open QueryPhysical Model
open InitCapacity (factor)
variable {lib : Library} {X : Type} {n m S T R : ℕ} {x : X → Space n} {y : X → Space m}
  {w : List ℕ} {A B C δ ε H K : ℝ} {J b L M r q G : ℕ}

theorem Certificate.mono (h : Certificate lib x y B δ S H w) (hb : B ≤ C)
    (hs : S ≤ T) (hh : H ≤ K) (hd : δ ≤ ε) :
    Certificate lib x y C ε T K w := by
  obtain ⟨N,hx,hy,c,g,hg,hc,_,hw,_,_,he⟩ := h
  exact certify (x:=x) (y:=y)
    ⟨N,hx,hy,c,g,hg.trans hb,hc,fun i => (he i).1.trans hd⟩
    ⟨hw.1.trans hs,fun k hk => (hw.2 k hk).trans hh⟩

theorem Certificate.priced (h : Certificate lib x y B δ S H w) (hp : Priced lib R) :
    RoutedBoth x y (B + (S:ℝ)*R) δ := by
  obtain ⟨N,hx,hy,c,g,hg,_,_,_,_,hc,he⟩ := h
  refine ⟨N,hx,hy,c,(Nat.cast_le.mpr (hc R hp).1).trans ?_,he⟩
  rw [Nat.cast_add,Nat.cast_mul]
  exact add_le_add hg le_rfl

theorem total_calls (hl : 4 ≤ L) (ha : 16*(factor A B+1) ≤ (L:ℝ))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L) :
    2*J+4 ≤ L^2 := by
  have hu := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) L)
  have he : (J:ℝ) ≤ b := Nat.cast_le.mpr hj
  have hh : 4 ≤ (L:ℝ) := by exact_mod_cast hl
  exact_mod_cast (show 2*(J:ℝ)+4 ≤ (L:ℝ)^2 by
    linarith only [hu,he,hw,hh,Nat.cast_nonneg (α:=ℝ) b])

theorem amortize (hl : 4 ≤ L) (ha : 16*(factor A B+1) ≤ (L:ℝ))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L)
    (hG : G ≤ (scale A B L)^q) {g g' k c : ℝ} {i j : ℕ}
    (h : Certificate lib x y (budget M L J (M*(scale A B L)^q) A B g g' k c i j)
      δ ((2*J+4)*(M*(scale A B L)^q)) (((M:ℝ)/r)*G) w) :
    let N := scale A B L
    Certificate lib x y (M*(N:ℝ)^(q+2) + 3*(g+g') + extra M L A B k c i j)
      δ (M*N^(q+2)) (((M:ℝ)/r)*(N:ℝ)^q) w := by
  intro N
  have hn : L ≤ N := (enlarged (A+1) B (by omega : 1 ≤ L)).2.1
  have ht : (2*J+4)*(M*N^q) ≤ M*N^(q+2) := by
    refine (Nat.mul_le_mul_right _ ((total_calls hl ha hj hw).trans
      (Nat.pow_le_pow_left hn _))).trans_eq ?_
    ring
  refine h.mono (add_le_add (add_le_add ?_ le_rfl) le_rfl) ht
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  · exact_mod_cast ht
  · exact_mod_cast hG

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Guarded
section

/-! Algorithm 5.3 on the actual printed schedule. Use the least fitted
alphabet, perform each paid change in order, reverse the charged guarded
extension, then remove the prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowHalvingPrint (explicitJ explicitJ_eq callCode callCode_eq decode)
open RowRecursionPrice (boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open GateBounds (narrow)
open RowHalving (permutation)
open QueryPhysical (Library)

open RowRecursionLedger (Under)

def guarded_budget (M L J Q : ℕ) (A B g g' K C : ℝ) (e c : ℕ) :=
  22*(2*(J:ℝ)+4)*Q + 66*(g+g') + RowHalvingScale.overhead L M A B K C e c

theorem guarded (A : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let codes := printed L M r v A
    ∃ b : ℕ, J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
      ∀ {Q F : ℕ} {H g g' : ℝ} {T : Call → List ℕ},
      Compiled lib L M r v J Q F H (allot A L) T →
      (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
      Certificate (Under lib) (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (guarded_budget M L J Q A B g g' K C e c) (Real.exp (-(A:ℝ)*L))
        ((2*J+4)*F) H ((codes.map decode).flatMap (emit T)) := by
  have hA : 0 ≤ (A:ℝ) := by positivity
  obtain ⟨K,C,e,c,hend⟩ := guarded_end A B hA
  refine ⟨K,C,e,c,?_⟩
  intro lib L M r v h ha hl hL J codes
  obtain ⟨hpow,hbig,hr,_⟩ := data h
  have hm := (terminal_scale h ha).1
  have hl' : 7 ≤ (L:ℝ) := by linarith
  obtain ⟨j,b,hmin,hfit,hb,hw,he,_,hphys⟩ := traced_assembly (Under lib) hr h.site
    (by omega : 16 ≤ L^5) hbig hA hB hl hm v
  have hj : j = J := explicitJ_eq (by omega) hmin hfit
  subst j
  have hcodes : codes.map decode = calls L M r v J := callCode_eq ..
  have hlen : codes.length = 2*J+4 := by rw [← List.length_map (f:=decode),hcodes,call_count]
  refine ⟨b,hb,hw,he,hlen,hcodes,?_⟩
  intro Q F H g g' T hs hf hf'
  have last := hend h ha hl' hL hs hf hf'
  have hx := hphys (fun _ => Q) (fun _ => Q)
    (upper L M r v T) (lower L M r v T)
    (RowHalvingScale.endPrice L M r v (fun _ => Q) g g' K C e c) (forward L M r v T)
    (RowHalvingPaid.pairs h (promote hs)) last
  rw [hcodes]
  rw [← exact_order h] at hx
  have hp := RowHalvingScale.ordinary h ha hb hw he (fun _ => Q) g g' K C e c
  have eq (l : List Call) : (l.map (fun _ => |(Q:ℝ)|)).sum = l.length*(Q:ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_succ,
        abs_of_nonneg (by positivity : 0 ≤ (Q:ℝ))]
      ring
  rw [eq,call_count] at hp
  exact certify (hx.mono (hp.trans_eq (by unfold guarded_budget; push_cast; ring)) le_rfl)
    (book_bound hs)

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Print Plan
section

/-! A single finite-alphabet machine produces all execution parameters,
the exact rational requests and their digital deformations. The exponent A
and growth constant C are fixed across the family. The input contains the
unary size scale and three binary integers, with no advice about J or b. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open RowHalvingScale (Input base scale digits calls power)

open InitCapacity (factor)
open QueryPulseThreshold (callExponent pulseDegree)
open ElementaryFixed (val)

abbrev Job := Ix × ℕ × ℕ × ℕ
abbrev Header := Ix × Ix × Ix × ℕ × Ix × Ix × Ix

def header (A : ℕ) (C : ℝ) (L M r : ℕ) : Header :=
  let J := explicitJ L M r A
  (⟨initBits L A⟩,⟨initialWidth L M r A⟩,⟨J⟩,InitSchedule.size (base L r) J,
    ⟨scale A C L⟩,⟨A+1+1+4+6⟩,⟨digits A C L⟩)

def produce (A : ℕ) (C : ℝ) (x : Job) : Header × TMList.Rows Digital :=
  let L := x.1.val
  let M := x.2.1
  let r := x.2.2.1
  let v := x.2.2.2
  (header A C L M r,⟨tape (digits A C L) L M r v (explicitJ L M r A)⟩)

theorem asIx {α : Type} [Data α] {n : α → ℕ} (h : Small n) :
    Fast (fun a => Ix.mk (n a)) := h

theorem header_fast {α : Type} [Data α] {L M r : α → ℕ}
    (hL : Small L) (hM : Fast M) (hr : Fast r) (A : ℕ) (C : ℝ) :
    Fast (fun i => header A C (L i) (M i) (r i)) := by
  have hA := Small.const (α:=α) A
  have hJ := explicitJ_small hL hM hr hA
  have hsz := SmallUniform.nprod (A2TMSqrt.power hJ) (base_fast hL.binary hr)
  have hp := (fast_const (Ix.mk (A+1+1+4+6))).pair (asIx (digits_small A C hL))
  have hq := hsz.pair ((asIx (scale_small A C hL)).pair hp)
  exact (asIx (initBits_small hL hA)).pair ((asIx (initialWidth_small hL hM hr hA)).pair
    ((asIx hJ).pair hq))

theorem produce_fast (A : ℕ) (C : ℝ) : Fast (produce A C) := by
  have x := fast_id (α:=Job)
  have hL := Small.of_fast x.fst
  have hM := x.snd.fst
  have hr := x.snd.snd.fst
  have hv := x.snd.snd.snd
  have hA := Small.const (α:=Job) A
  have hJ := explicitJ_small hL hM hr hA
  exact (header_fast hL hM hr A C).pair (tape_fast (digits_small A C hL) hL.binary hM hr hv hJ)

theorem produce_eq (A : ℕ) (C : ℝ) (L M r v : ℕ) :
    let out := produce A C (⟨L⟩,M,r,v)
    (out.2.vals.map (fun x => (decode x.1,x.2)) =
      (calls L M r v (explicitJ L M r A)).map (printDigit (digits A C L))) ∧
    out.2.vals.length = 2*out.1.2.2.1.val + 4 ∧
    (out.1.2.2.2.2.2.1.val:ℝ) = power A := by
  refine ⟨tape_eq ..,?_,?_⟩
  · simp [produce,header,tape,callCode_length]
  · simp [produce,header,power]

variable {L M r v A : ℕ} {C : ℝ}

theorem bound (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hc : 0 ≤ C) :
    (initialWidth L M r A:ℝ)+1 ≤ factor A C * L ∧
    InitSchedule.size (base L r) (explicitJ L M r A) + M ≤ 2^initialWidth L M r A := by
  obtain ⟨hl,_,hr,_⟩ := RowHalvingScale.data h
  have hw := InitCapacity.width (by exact_mod_cast (by have := h.scale; omega : 1 ≤ L) : 1 ≤ (L:ℝ))
    (Nat.cast_nonneg (α:=ℝ) A) hc (RowHalvingScale.terminal_scale h ha).1 h.site
    (by omega : 0 < L^5)
  rw [initBits_eq] at hw
  exact ⟨hw,(schedule L M r A (by omega)).2.2.2.2⟩

theorem produce_valid (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hc : 0 ≤ C) (hl : 4 ≤ L) (a : Digital)
    (hm : a ∈ (produce A C (⟨L⟩,M,r,v)).2.vals) :
    let c := decode a.1
    let N := scale A C L
    let p := digits A C L
    RowHalvingScale.Valid M r N c ∧
    |val (p:=p) (BitVec.ofNat (2*p+4) a.2) - c.z| ≤ ((2:ℝ)^p)⁻¹ ∧
    ∀ δ ≤ Real.exp (-callExponent (power A) 1 10 * N),
      QueryPhysical.accuracy p M c.change.alphabet c.D δ ≤
        Real.exp (-(power A+1+pulseDegree (power A) 1 10)*N) := by
  obtain ⟨hw,he⟩ := bound (A:=A) h ha hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  have hmem : decode b ∈ calls L M r v (explicitJ L M r A) := by
    rw [← callCode_eq]
    exact List.mem_map_of_mem hb
  have hs := RowHalvingScale.stage h ha hl hw he _ hmem
  exact ⟨hs,clock_error hs,fun _ hd => RowHalvingScale.digital_precision h ha hl hw he _ hmem hd⟩

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Predicate Pad
section

/-! # Inspect all reserved qubits, including every bit after the active data -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallLayer (isWord)
open SmallBatch (word_iff clear clear_iff tail)
variable {H : ℕ}

def trailing (n N : ℕ) := N-n-1

theorem trail_eq (h : n < N) : n + (trailing n N + 1) = N := by unfold trailing; omega
theorem trail_le (h : n < N) : 0 + n ≤ N := by omega
theorem trail_room (h : n < N) {H : ℕ} (hh : 16*(2*N+2)+3 ≤ H) :
    3+(trailing n N+1) ≤ H := by unfold trailing; omega

theorem trail_blank {v : Bits N} (h : n < N) :
    isWord (fun _ : Unit => zeros (trailing n N + 1)) (v ∘ fieldAt (trail_eq h).le) =
      clear (tail n N) v := by
  apply Bool.eq_iff_iff.mpr
  rw [word_iff,clear_iff]
  constructor
  · rintro ⟨_,he⟩ i hi
    have hn := (Finset.mem_filter.mp hi).2
    let j : Fin (trailing n N+1) := ⟨i.val-n,by unfold trailing; omega⟩
    have heq : fieldAt (trail_eq h).le j = i := Fin.ext (Nat.add_sub_of_le hn)
    have hh := congrFun he j
    rw [Function.comp_apply,heq] at hh
    exact hh.symm
  · intro hv
    refine ⟨(),funext fun j => ?_⟩
    exact (hv _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right _ _⟩)).symm

def paddedTest (h : n < N) (ha : 3+a ≤ H) (ht : 16*(2*N+2)+3 ≤ H)
    (T : Circuit (n+(1+a))) : Circuit (N+(1+H)) :=
  conjunction (trail_le h) (trail_eq h).le ha (trail_room h ht) T (blankTest (trailing n N))

theorem padded_sets {I : Type} {f : I → Bits n} {T : Circuit (n+(1+a))}
    (h : n < N) (ha : 3+a ≤ H) (ht : 16*(2*N+2)+3 ≤ H) (hT : Sets (isWord f) T) :
    Sets (isWord (SmallLayer.extend h.le ∘ f)) (paddedTest h ha ht T) := by
  have he : isWord (SmallLayer.extend h.le ∘ f) =
      (fun v => isWord f (v ∘ fieldAt (trail_le h)) &&
        isWord (fun _ : Unit => zeros (trailing n N + 1)) (v ∘ fieldAt (trail_eq h).le)) := by
    funext v
    have hf : fieldAt (trail_le h) = Fin.castLE h.le := funext (fun i => Fin.ext (zero_add _))
    apply Bool.eq_iff_iff.mpr
    rw [SmallBatch.extend_iff,Bool.and_eq_true,hf,trail_blank h]
  rw [he]
  exact conjunction_sets _ _ _ _ hT (blank_flag _)

theorem padded_bound {G : ℕ} {T : Circuit (n+(1+a))}
    (h : n < N) (ha : 3+a ≤ H) (ht : 16*(2*N+2)+3 ≤ H) (hT : T.length ≤ G) :
    (paddedTest h ha ht T).length ≤ SmallBatch.price G (192*(2*N+2)+1) := by
  have hu : (blankTest (trailing n N)).length ≤ 192*(2*N+2)+1 := by
    rw [test_length,trailing]
    omega
  exact output_price hT hu _ _ _ _ _

theorem uniform_padded {m n' H' A : ℕ → ℕ} {T : ∀ q, Circuit (n' q+(1+A q))}
    (hT : Uniform parameters (fun q => n' q+(1+A q)) T)
    (fn' : Fast n') (fm : Fast m) (fH : Fast H')
    (h : ∀ q, n' q < m q) (ha : ∀ q, 3+A q ≤ H' q)
    (ht : ∀ q, 16*(2*m q+2)+3 ≤ H' q) :
    Uniform parameters (fun q => m q+(1+H' q))
      (fun q => paddedTest (h q) (ha q) (ht q) (T q)) := by
  have hx : Fast (fun q => trailing (n' q) (m q)) :=
    nat_sub.comp ((nat_sub.comp (fm.pair fn')).pair (fast_const 1))
  have hy := uniform_reindex uniform_blankTest hx
  exact uniform_conjunction hT hy (fast_const 0) fn' fn' (succ_fast.comp hx) fm fH
    (fun q => trail_le (h q)) (fun q => (trail_eq (h q)).le) ha
    (fun q => trail_room (h q) (ht q))

end FourierSchur.SmallUniform

end
end

-- Digital Pulse Clean
section

/-! # A clean output block on the actual register of all grid labels

All selected-array wires are read using one fixed group address. The
empty test uses the retained length. The time and the five pulse bits
are ordinary inputs, and so are all coordinates.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open BitCircuit RoutingCircuit Model NandCompiler PulseCoordinate HaarDynamics
open ShearGatesWords ShearGatesDigits
open scoped Classical
variable {g r K κ τ b f : ℕ}

abbrev Source (K g r κ τ : ℕ) :=
  (Fin (K+1) × Bool × PulseChoice × BitVec (τ+2)) × (Axis g r → BitVec κ)

def selectGroup (a : Fin g) (x : Source K g r κ τ) : Input r κ τ :=
  register a x.1.2.1 x.1.2.2.1 x.1.1.val x.1.2.2.2 (fun i => toMod κ (x.2 i))

def charge (K : ℕ) := 2 + (width (Fin (K+1))*2+2)

theorem groupCost (K r κ τ : ℕ) (a : Fin g) :
    HasCost (selectGroup (K:=K) (r:=r) (κ:=κ) (τ:=τ) a) (charge K) := by
  let X := Source K g r κ τ
  have h := From.self (fun x : X => x)
  have h0 : From (fun x : X => x) (fun x => decide (x.1.1.val = 0)) (charge K) := by
    have he := (h.fst.fst.pair (SchurFront.from_const (fun x : X => x)
      (0 : Fin (K+1)))).map (SmallGrowth.same_cost (Fin (K+1)))
    have e (x : X) : SmallGrowth.same (x.1.1, (0:Fin (K+1))) = decide (x.1.1.val = 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [SmallGrowth.same,decide_eq_true_eq]
      exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
    simp only [e] at he
    exact he
  have hg (arr : Bool) : From (fun x : X => x)
      (fun x => axesOf a (fun i => toMod κ (x.2 i)) arr) 0 := by
    simp only [axesOf,RingEquiv.symm_apply_apply]
    exact (From.wires fun i => From.wires fun j => h.snd.get ((arr,a,i,j),false)).pair
      (From.wires fun i => From.wires fun j => h.snd.get ((arr,a,i,j),true))
  have y := h.fst.snd.snd.fst
  exact from_id ((h0.pair (y.fst.pair (h.fst.snd.fst.pair (y.snd.fst.pair
    (y.snd.snd.snd.pair h.fst.snd.snd.snd))))).pair ((hg false).pair (hg true)))

def build (a : Fin g) (b f : ℕ) (z : ℤ) (x : Source K g r κ τ) :=
  output b f z (selectGroup a x)

def fee (K b κ τ f : ℕ) := charge K + budget b κ τ f

theorem build_cost (a : Fin g) (K r b τ f : ℕ) (z : ℤ) (hk : 1 ≤ κ) :
    HasCost (build (K:=K) (r:=r) (κ:=κ) (τ:=τ) a b f z) (fee K b κ τ f) :=
  (output_cost r b τ f z hk).comp (groupCost K r κ τ a)

abbrev inWidth (K g r κ τ : ℕ) := width (Source K g r κ τ)
abbrev outWidth (b f τ : ℕ) := width (Block b (f+τ+3))

theorem clean_control (a : Fin g) (K r b τ f : ℕ) (z : ℤ) (hk : 1 ≤ κ) :
    ∃ u, u ≤ 16*fee K b κ τ f ∧
      ∃ c : Circuit (inWidth K g r κ τ + outWidth b f τ + u),
        c.length ≤ 192*fee K b κ τ f + outWidth b f τ ∧
        ∀ x : Source K g r κ τ,
          let src := ket (join (join (code x) (zeros (outWidth b f τ))) (zeros u))
          let dst := ket (join (join (code x) (code (build a b f z x))) (zeros u))
          run c src = dst ∧ run (dagger c) dst = src := by
  obtain ⟨u,hu,c,hc,he⟩ := (build_cost a K r b τ f z hk).physical
  refine ⟨u,hu,c,hc,?_⟩
  intro x src dst
  have hx : run c src = dst := by
    simpa only [src,dst,zeros,Bool.false_xor] using he x (zeros (outWidth b f τ))
  exact ⟨hx,by rw [← hx,run_dagger,LinearIsometryEquiv.symm_apply_apply]⟩

open SmallCycleControl (tagged)
open GridFlagAux (bitvec code_bitvec code_pair pack_turn turn)
open ShuffleLift (slot slot_ket slot_run)
open Control (flat)

variable {A B X : Type} [Encoding A] [Encoding B] {n s : ℕ} {P δ : ℝ}

def loadCost (A B : Type) [Encoding A] [Encoding B] (n s : ℕ) :=
  192*s + 3*((width A+n) + (width A+(width B+n)))

theorem load (F : A → B) (h : HasCost F s) (a : X → A) (v : X → Space n) :
    Reach (fun i => tagged (code (a i)) (v i))
      (fun i => tagged (code (a i)) (tagged (code (F (a i))) (v i))) (loadCost A B n s) := by
  let u := fun i : Σ _ : X, Bits n => (a i.1,bitvec n i.2)
  let w := fun i : Σ _ : X, Bits n => (a i.1,F (a i.1),bitvec n i.2)
  have hu := From.self u
  have hw := From.self w
  have h₁ : From u w s := by
    simpa only [zero_add,add_zero] using hu.fst.pair ((hu.fst.map h).pair hu.snd)
  have h₂ : From w u 0 := hw.fst.pair hw.snd.snd
  have he := (Reach.of_from h₁ h₂).sum (fun i j => v i j)
  have et (t : Bits n) (x : A) :
      ket (code (x,bitvec n t)) = tagged (code x) (ket t) := by
    rw [tagged,slot_ket,pack_turn,code_pair,code_bitvec]
    rfl
  have et' (t : Bits n) (x : A) (y : B) :
      ket (code (x,y,bitvec n t)) = tagged (code x) (tagged (code y) (ket t)) := by
    rw [tagged,tagged,slot_ket,slot_ket,pack_turn,pack_turn,code_pair,code_pair,code_bitvec]
    rfl
  simp only [u,w,et,et',tagged,← map_smul,← map_sum,expand] at he
  exact he

theorem use_clean (F : A → B) (h : HasCost F s) (a : X → A) (v w : X → Space n)
    (hu : RoutedBoth (fun i => tagged (code (F (a i))) (v i))
      (fun i => tagged (code (F (a i))) (w i)) P δ) :
    RoutedBoth (fun i => tagged (code (a i)) (v i))
      (fun i => tagged (code (a i)) (w i))
      (loadCost A B n s + P + loadCost A B n s) δ := by
  have hstep : Routed (fun i => tagged (code (a i)) (tagged (code (F (a i))) (v i)))
      (fun i => tagged (code (a i)) (tagged (code (F (a i))) (w i))) P δ := by
    obtain ⟨N,hx,hy,c,hc,he⟩ := hu
    refine ⟨width A+N,Nat.add_le_add_left hx _,Nat.add_le_add_left hy _,
      Control.place (turn (flat (width A) N)) c,by rw [Control.place_length]; exact hc,?_⟩
    intro i
    unfold tagged
    rw [Reach.pad_front hx,Reach.pad_front hy,slot_run,← map_sub,LinearIsometry.norm_map]
    exact (he i).1
  apply Routed.both
  simpa only [zero_add,add_zero] using
    (((load F h a v).close.routed.trans hstep).trans (load F h a w).symm.close.routed)

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Derivative
section

/-! # The two graph coordinates controlling Appendix E.1

For every already-transformed subset, the position and momentum of a
fresh axis supply exactly the two Schwartz seminorms in the error estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 640
open HermiteState SchwartzMap GridOperators

open Oscillator FockFields

theorem fresh_level (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : V) (n : Axis g r → ℕ) (d : ℕ) :
    line N s m (atom v (Function.update n m d)) =
      level d (twist s n • remainder N m v n) := by
  have ht : twist s (Function.update n m d) = twist s n := by
    unfold twist
    congr 1
    exact sum_congr rfl (fun i hi => Function.update_of_ne (by rintro rfl;contradiction) _ _)
  have hr : remainder N m v (Function.update n m d) = remainder N m v n := by
    unfold remainder
    congr 1
    funext u
    congr 1
    apply prod_congr rfl
    intro i _
    rw [Function.update_of_ne i.property]
  rw [line_atom,Function.update_self,ht,hr]

theorem raise_line (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : V) (n : Axis g r → ℕ) :
    line N s m (fockMap V g r (create m) (atom v n)) =
      (↑(√((n m:ℝ)+1)) : ℂ) • level (n m+1) (twist s n • remainder N m v n) := by
  rw [atom,fock_tmul,create_basis,map_smul,TensorProduct.tmul_smul,map_smul]
  exact congrArg (fun w => (↑(√((n m:ℝ)+1)) : ℂ) • w) (fresh_level N s m hm v n _)

theorem lower_line (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : V) (n : Axis g r → ℕ) :
    line N s m (fockMap V g r (star (create m)) (atom v n)) =
      (↑(√(n m:ℝ)) : ℂ) • level (n m-1) (twist s n • remainder N m v n) := by
  rw [atom,fock_tmul,annihilate_basis,map_smul,TensorProduct.tmul_smul,map_smul]
  exact congrArg (fun w => (↑(√(n m:ℝ)) : ℂ) • w) (fresh_level N s m hm v n _)

theorem line_position (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : Domain V g r) :
    Errors.coordinate (line N s m v) = line N s m (fockMap V g r (Q false m) v) := by
  apply SchwartzMap.ext
  intro x
  rw [Errors.coordinate_apply]
  induction v using core_induction with
  | hz => simp
  | ha y z hy hz => simp only [map_add,add_apply,smul_add,hy,hz]
  | hb v n =>
    simp only [Q,Bool.false_eq_true,if_false,FockFields.position,map_smul,map_add,
      LinearMap.smul_apply,LinearMap.add_apply,raise_line N s m hm,lower_line N s m hm,
      line_atom,normFactor,Nat.cast_one,mul_one,smul_apply,add_apply,level_apply]
    simp only [← Complex.ofReal_inv,Complex.coe_smul,smul_smul,← add_smul,position_identity]

theorem line_momentum (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (v : Domain V g r) :
    derivCLM ℂ _ (line N s m v) = Complex.I • line N s m (fockMap V g r (Q true m) v) := by
  induction v using core_induction with
  | hz => simp
  | ha y z hy hz => simp only [map_add,smul_add,hy,hz]
  | hb v n =>
    simp only [Q,if_true,FockFields.momentum,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,
      raise_line N s m hm,lower_line N s m hm,line_atom,normFactor,Nat.cast_one,mul_one]
    rw [smul_comm Complex.I,smul_smul Complex.I,Complex.I_mul_I,neg_one_smul,← Complex.ofReal_inv]
    apply SchwartzMap.ext
    intro x
    change deriv (fun t => HermiteState.wave (n m) t • (twist s n • remainder N m v n)) x = _
    rw [((HermiteState.derivative (n m) x).smul_const _).deriv,← momentum_identity]
    simp only [smul_apply,neg_apply,sub_apply,level_apply,Complex.coe_smul,smul_neg,
      smul_smul,← sub_smul,neg_smul]

theorem line_estimate [CompleteSpace V] (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (s : Finset (Axis g r)) (m : Axis g r) (hm : m ∉ s) (v : Domain V g r) :
    let u := (line N s m v).toLp 2 volume
    let w := (line N (insert m s) m v).toLp 2 volume
    ‖GridOperators.D N _ (E N _ u) - E N _ w‖ +
      ‖ContinuousLinearMap.adjoint (E N _) (E N _ u) - u‖ ≤
      12 * Grid.spacing N * (‖v‖ + ‖fockMap V g r (Q false m) v‖ +
        ‖fockMap V g r (Q true m) v‖) := by
  have h := operator_error N hN hn (line N s m v)
  rw [Errors.radianUnitary_eq,line_fourier N s m hm,line_position N s m hm,
    line_momentum N s m hm,← toLpCLM_apply (𝕜:=ℂ) (f:=Complex.I • _),
    map_smul,norm_smul,Complex.norm_I,one_mul,toLpCLM_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (line_norm N s m _) (line_norm N s m _)) (line_norm N s m _))
    (mul_nonneg (by norm_num) (Grid.spacing_pos N).le))

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Width
section

/-! # Proposition 7.1. Width under an arbitrary injective change of alphabet

The probe criterion for width works for an arbitrary repeated row, including
the zero row. This permits rectangular letter maps with no dimension penalty.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir SiteWidth HighestWeight SlotBlocks Finset
open scoped Classical Matrix

variable {k j d w : ℕ}

theorem probe_repeated {v : V k j} (hv : Width w v)
    (r : Fin k → Fin j → ℂ) (A : Finset (Fin k)) (u : Fin j → ℂ)
    (ha : w < A.card) (hr : ∀ a ∈ A, r a = u) : probe r v = 0 := by
  by_cases hu : ∃ t, u t ≠ 0
  · obtain ⟨t,ht⟩ := hu
    let q : Fin j → ℂ := fun i => u i - (Pi.single t 1 : Fin j → ℂ) i
    let M : Mat j := Matrix.of fun a i => (Pi.single a 1 : Fin j → ℂ) i + if a = t then q i else 0
    let c (a : Fin k) (i : Fin j) := r a i - (r a t / u t) * q i
    have hc (a : Fin k) : c a t = r a t / u t := by
      simp only [c,q,Pi.single_eq_same]
      field_simp
      ring
    have he (a : Fin k) (i : Fin j) : ∑ b, c a b * M b i = r a i := by
      simp only [M,Matrix.of_apply,mul_add,sum_add_distrib,mul_ite,mul_zero,
        Pi.single_apply,sum_ite_eq',sum_ite_eq,mem_univ,if_true,mul_one,hc]
      simp [c]
    have ha' (a : Fin k) (h : a ∈ A) (i : Fin j) : c a i = (Pi.single t 1 : Fin j → ℂ) i := by
      simp only [c,hr a h,div_self ht,one_mul,q,sub_sub_cancel]
    rw [probe_expand v r M c he]
    apply sum_eq_zero
    intro y _
    by_cases h : A ⊆ univ.filter fun a => y a = t
    · rw [heavy_zero _ (LetterAction.width_preserved M _ w hv) y t
        (ha.trans_le (card_le_card h)),mul_zero]
    · obtain ⟨a,ha,hna⟩ := not_subset.mp h
      have hn : y a ≠ t := fun e => hna (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [prod_eq_zero (mem_univ a) (show c a (y a) = 0 by
        rw [ha' a ha,Pi.single_eq_of_ne hn]),zero_mul]
  · obtain ⟨a,h⟩ := card_pos.mp (Nat.zero_le w |>.trans_lt ha)
    apply sum_eq_zero
    intro y _
    rw [prod_eq_zero (mem_univ a) (show r a (y a) = 0 by
      rw [hr a h]; exact not_ne_iff.mp fun hn => hu ⟨_,hn⟩),zero_mul]

variable {X Y : Type*}

def push (e : X ↪ Y) : (X → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f y := if h : y ∈ Set.range e then f h.choose else 0
  map_add' f g := by funext y; simp only [Pi.add_apply]; split <;> simp
  map_smul' c f := by funext y; simp only [Pi.smul_apply]; split <;> simp

theorem push_at (e : X ↪ Y) (f : X → ℂ) (x : X) : push e f (e x) = f x := by
  have h : e x ∈ Set.range e := ⟨x,rfl⟩
  change (if h : e x ∈ Set.range e then f h.choose else 0) = f x
  rw [dif_pos h,e.injective h.choose_spec]

theorem push_out (e : X ↪ Y) (f : X → ℂ) (y : Y) (hy : y ∉ Set.range e) :
    push e f y = 0 := dif_neg hy

def word (k : ℕ) (e : Fin j ↪ Fin d) : Word k j ↪ Word k d :=
  ⟨fun x => e ∘ x, fun _ _ h => funext fun a => e.injective (congrFun h a)⟩

def padWord (k : ℕ) (e : Fin j ↪ Fin d) : V k j →ₗ[ℂ] V k d :=
  (vec k d).symm.toLinearMap.comp ((push (word k e)).comp (vec k j).toLinearMap)

theorem padWord_read (e : Fin j ↪ Fin d) (v : V k j) :
    vec k d (padWord k e v) = push (word k e) (vec k j v) := by simp [padWord]

theorem padWord_width (e : Fin j ↪ Fin d) {v : V k j} (hv : Width w v) :
    Width w (padWord k e v) := by
  apply (width_iff _ _).mpr
  intro U y b hy
  rw [padWord_read]
  let r (a : Fin k) (i : Fin j) := U.val (y a) (e i)
  have he : tensor k U.val (push (word k e) (vec k j v)) y = probe r v := by
    simp only [tensor,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
      Branching.tensorPower,probe]
    symm
    refine Fintype.sum_of_injective _ (word k e).injective _ _ ?_ ?_
    · intro z hz
      rw [push_out _ _ _ hz,mul_zero]
    · intro z
      rw [push_at]
      rfl
  rw [he]
  exact probe_repeated hv r (univ.filter fun a => y a = b) (fun i => U.val b (e i))
    hy (fun a h => by simp [r,(mem_filter.mp h).2])

end FourierSchur.OriginalAlphabet

end
end

-- Padded Orbit
section

/-! # The ideal orbit in the physical seed space

The generator acts on the width-restricted word pair. The trajectory is
transported through the same retained-seed isometry used by 7.4. Its
moments therefore hold at every intermediate value of the ideal time. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarLoops FockUnitary HaarDynamics HaarFinalParam
open scoped TensorProduct
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r L s : ℕ} {C a : ℝ}

def preparation (k l g r : ℕ) (dual : Bool) (D : Haar.Design (g*r)) :
    States k l g r →ₗ[ℂ] Space k l g r D.n where
  toFun := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
  map_add' ψ φ := by
    apply PiLp.ext
    intro z
    simp only [prepare,PiLp.toLp_apply,PiLp.add_apply,
      OpenProduct.physical,retained,smul_add,map_add,initial,TensorProduct.add_tmul]
  map_smul' c ψ := by
    apply PiLp.ext
    intro z
    have he : retained D (c • ψ) z = c • retained D ψ z := smul_comm _ _ _
    simp only [prepare,PiLp.toLp_apply,PiLp.smul_apply,RingHom.id_apply,
      OpenProduct.physical,he,map_smul,initial,← TensorProduct.smul_tmul']

theorem deriv_under_linear {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : E →ₗ[ℂ] V) {f : ℝ → E} {x : E} {t : ℝ} (h : HasDerivAt f x t) :
    HasDerivAt (fun u => T (f u)) (T x) t :=
  (T.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

def trajectory (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) (t : ℝ) :
    Space k l g r D.n :=
  prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (orbit dual y x t)

theorem trajectory_deriv (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ)
    (x : States k l g r) (t : ℝ) :
    HasDerivAt (trajectory (k:=k) (l:=l) (g:=g) (r:=r) dual D y x)
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (skewBlock k l (g*r) dual y
        (orbit dual y x t))) t :=
  deriv_under_linear (E:=States k l g r) (V:=Space k l g r D.n)
    (preparation k l g r dual D) (orbit_deriv dual y x t)

theorem trajectory_zero (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) :
    trajectory (k:=k) (l:=l) (g:=g) (r:=r) dual D y x 0 =
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x := by
  have he : orbit dual y x 0 = x := by simp [orbit,QueryFlow.pulse]
  rw [trajectory,he]

theorem seeded_support {x : States k l g r} (hx : SetZero x)
    (dual : Bool) (D : Haar.Design (g*r)) (y t : ℝ) (z : Fin D.n) :
    SetZero (basisChange k l dual (D.U z) (retained D (orbit dual y x t) z)) :=
  ((hx.orbit dual y t).smul _).basis dual _

theorem seeded_deriv (dual : Bool) (D : Haar.Design (g*r)) (y t : ℝ)
    (x : States k l g r) (z : Fin D.n) :
    HasDerivAt (fun u => basisChange k l dual (D.U z) (retained D (orbit dual y x u) z))
      (skewBlock k l (g*r) dual y
        (basisChange k l dual (D.U z) (retained D (orbit dual y x t) z))) t := by
  let f := (Real.sqrt (D.p z) : ℂ) • (basisChange k l dual (D.U z)).toLinearMap
  have h := deriv_under_linear f (orbit_deriv dual y x t)
  have hc : Commute (skewBlock k l (g*r) dual y) (basisChange k l dual (D.U z)) :=
    (block_move dual (D.U z)).smul_left _
  have he (a : States k l g r) : skewBlock k l (g*r) dual y (basisChange k l dual (D.U z) a) =
      basisChange k l dual (D.U z) (skewBlock k l (g*r) dual y a) := DFunLike.congr_fun hc.eq a
  simp only [retained,map_smul,he]
  exact h

theorem trajectory_moment [NeZero g] [NeZero r] (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) (y t u : ℝ)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1) :
    DuhamelRemainder.Moment (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual)) L
      (L^countPower) (((L:ℝ)^(degree countPower))⁻¹) (Real.exp ((4*a)*L))
      ((L:ℝ)^(degree countPower)) u (trajectory (k:=k) (l:=l) (g:=g) (r:=r) dual D y ψ t) :=
  moments (k:=k) (l:=l) (g:=g) (r:=r) hg dual D (orbit dual y ψ t) u
    hL ha hl hs₀ hs hC hD hk hk' ((orbit_norm dual y ψ t).trans hψ)

end FourierSchur.PaddedPhysical

end
end

-- Padded Repeat
section

/-! # Exact ideal end point of the loop of Algorithm 7.1

The target is the same exponential as in the precision estimate,
acting on the filtered pair of words. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair NormedSpace
variable {s k l : ℕ}

section Generic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem pulse_repeat (A : E →L[ℂ] E) (t : ℝ) (n : ℕ) (x : E) :
    (fun z => QueryFlow.pulse A t z)^[n] x = QueryFlow.pulse A (n*t) x := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  induction n with
  | zero => simp [QueryFlow.pulse]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_mul,one_mul,add_comm]
    change exp (t • A) (exp (((n:ℝ)*t) • A) x) = exp ((t+(n:ℝ)*t) • A) x
    rw [add_smul,exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _)]
    rfl

theorem pulse_end (A : E →L[ℂ] E) (D y : ℝ) (n : ℕ) (hn : 0 < n) (x : E) :
    (fun z => QueryFlow.pulse (((-Complex.I)*polarity y*(D:ℂ)⁻¹) • A)
      (PaddedTime.scale y n ^ 4) z)^[n] x = QueryPrecision.evolution A D y x := by
  rw [pulse_repeat,PaddedTime.scale_fourth,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  unfold QueryFlow.pulse QueryPrecision.evolution ModeDecomposition.rotation
  change exp (|y| • (((-Complex.I)*polarity y*(D:ℂ)⁻¹) • A)) x = _
  rw [← Complex.coe_smul,← mul_smul]
  congr 3
  unfold polarity
  split
  · next h => rw [abs_of_neg h]; push_cast; ring
  · next h => rw [abs_of_nonneg (not_lt.mp h)]; push_cast; ring

end Generic

theorem orbit_end (dual : Bool) (y : ℝ) (n : ℕ) (hn : 0 < n) (x : PairSpace k l s) :
    (fun z => orbit dual y z (PaddedTime.scale y n ^ 4))^[n] x =
      QueryPrecision.evolution (blockHamiltonian k l s dual) s y x := by
  have h := pulse_end (blockHamiltonian k l s dual) s y n hn x
  rw [Complex.ofReal_natCast] at h
  exact h

theorem SetZero.evolution {x : PairSpace k l s} (hx : SetZero x) (dual : Bool) (y : ℝ) :
    SetZero (QueryPrecision.evolution (blockHamiltonian k l s dual) s y x) := by
  rw [← orbit_end dual y 1 (by decide)]
  exact hx.orbit _ _ _

end FourierSchur.PaddedPhysical

end
end

-- Schedule Data
section

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse Fock FockWords FockCoupling Collective Finset Tableaux WordCasimir
open scoped TensorProduct

variable {k l g r d : ℕ}

def sitesL (k l : ℕ) : Finset (Sites k l) := univ.map Function.Embedding.inl
def sitesR (k l : ℕ) : Finset (Sites k l) := univ.map Function.Embedding.inr

theorem sites_disjoint (k l : ℕ) : Disjoint (sitesL k l) (sitesR k l) := by
  simp [sitesL,sitesR,Finset.disjoint_left]

theorem site_coord {S I Y : Type} [DecidableEq S] [DecidableEq I]
    (a : S) (u v : I ⊕ I) (x : S → I ⊕ I) (y : Y) (z : Vec (FockWords.Space S I Y)) :
    act (wordSite Y a u v) z (x,y) =
      if u = x a then z (Function.update x a v,y) else 0 := by
  have he := adjoint_pairing (wordSite Y a v u) (basis (x,y)) z
  rw [site_star,site_basis] at he
  by_cases h : u = x a <;>
    simpa [h,pairing,basis] using he.symm

theorem merge_coord (ψ : States k l g r) (v : FockDomain.domain (HaarLoops.Joint g r))
    (x : DataWord k l g r) (y : Occupation g r) :
    merge k l g r (ψ ⊗ₜ[ℂ] v) (x,y) =
      ψ.val ((joined k l g r).symm x) * fockIn g r v y := by
  rw [merge,LinearMap.comp_apply,TensorProduct.map_tmul,LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_apply_apply]
  rfl

theorem join_updateL (x : DataWord k l g r) (a : Fin k) (j : FockBasis.Alphabet g r) :
    (joined k l g r).symm (Function.update x (.inl a) j) =
      (Function.update ((joined k l g r).symm x).1 a (full g r j),
        ((joined k l g r).symm x).2) := by
  apply Prod.ext
  · funext b
    change full g r (Function.update x (.inl a) j (.inl b)) = _
    by_cases h : b = a
    · subst b; simp
    · dsimp only
      rw [Function.update_of_ne (mt Sum.inl.inj h),Function.update_of_ne h];rfl
  · funext b
    change full g r (Function.update x (.inl a) j (.inr b)) = _
    rw [Function.update_of_ne (by simp)];rfl

theorem join_updateR (x : DataWord k l g r) (a : Fin l) (j : FockBasis.Alphabet g r) :
    (joined k l g r).symm (Function.update x (.inr a) j) =
      (((joined k l g r).symm x).1,
        Function.update ((joined k l g r).symm x).2 a (full g r j)) := by
  apply Prod.ext
  · funext b
    change full g r (Function.update x (.inr a) j (.inl b)) = _
    rw [Function.update_of_ne (by simp)];rfl
  · funext b
    change full g r (Function.update x (.inr a) j (.inr b)) = _
    by_cases h : b = a
    · subst b; simp
    · dsimp only
      rw [Function.update_of_ne (mt Sum.inr.inj h),Function.update_of_ne h];rfl

theorem merge_left (i j : FockBasis.Alphabet g r) (ψ : States k l g r)
    (v : FockDomain.domain (HaarLoops.Joint g r)) :
    merge k l g r (HaarPair.leftOp (full g r i) (full g r j) ψ ⊗ₜ[ℂ] v) =
      act (wordUnits _ (sitesL k l) i j) (merge k l g r (ψ ⊗ₜ[ℂ] v)) := by
  ext ⟨x,y⟩
  rw [merge_coord,wordUnits,sitesL,act_sum,Finset.sum_map,Finsupp.finsetSum_apply]
  let z := (joined k l g r).symm x
  change vec k _ (E k _ _ (HaarPair.first z.2 ψ.val)) z.1 * _ = _
  rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [SiteRestriction.site_coeff,HaarPair.read_first,site_coord,ite_mul,zero_mul]
  change (if full g r (x (.inl a)) = full g r i then _ else _) =
    (if i = x (.inl a) then _ else _)
  have hup : (joined k l g r).symm (Function.update x (Function.Embedding.inl a) j) = _ :=
    join_updateL x a j
  simp only [(full g r).injective.eq_iff,eq_comm,merge_coord,hup,z]

theorem merge_right (i j : FockBasis.Alphabet g r) (ψ : States k l g r)
    (v : FockDomain.domain (HaarLoops.Joint g r)) :
    merge k l g r (HaarPair.rightOp (full g r i) (full g r j) ψ ⊗ₜ[ℂ] v) =
      act (wordUnits _ (sitesR k l) i j) (merge k l g r (ψ ⊗ₜ[ℂ] v)) := by
  ext ⟨x,y⟩
  rw [merge_coord,wordUnits,sitesR,act_sum,Finset.sum_map,Finsupp.finsetSum_apply]
  let z := (joined k l g r).symm x
  change vec l _ (E l _ _ (HaarPair.second z.1 ψ.val)) z.2 * _ = _
  rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [SiteRestriction.site_coeff,HaarPair.read_second,site_coord,ite_mul,zero_mul]
  change (if full g r (x (.inr a)) = full g r i then _ else _) =
    (if i = x (.inr a) then _ else _)
  have hup : (joined k l g r).symm (Function.update x (Function.Embedding.inr a) j) = _ :=
    join_updateR x a j
  simp only [(full g r).injective.eq_iff,eq_comm,merge_coord,hup,z]

def allSites (k l : ℕ) (w : Bool) := if w then sitesR k l else sitesL k l

theorem merge_ops (w : Bool) (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    merge k l g r
      (dataMap _ g r (HaarPair.ops k l (2*(g*r)) (g*r) w (full g r i) (full g r j)) u) =
      act (wordUnits _ (allSites k l w) i j) (merge k l g r u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    change merge k l g r (TensorProduct.map _ LinearMap.id (x ⊗ₜ[ℂ] y)) = _
    rw [TensorProduct.map_tmul]
    cases w
    · exact merge_left i j x y
    · exact merge_right i j x y

theorem merge_base (d w : Bool) (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    merge k l g r (HaarExpand.base k l g r d w (full g r i) (full g r j) u) =
      act ((if w then FockPhysical.representation g r (sitesR k l) d
        else FockPhysical.representation g r (sitesL k l) false) i j) (merge k l g r u) := by
  cases w
  · exact merge_ops false i j u
  · cases d
    · exact merge_ops true i j u
    · change merge k l g r (dataMap _ g r
        (-HaarPair.ops k l (2*(g*r)) (g*r) true (full g r j) (full g r i)) u) =
        act (-wordUnits _ (allSites k l true) j i) (merge k l g r u)
      rw [map_neg,LinearMap.neg_apply,map_neg,act_neg,merge_ops]

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Circuit
section

/-! Algorithm 5.1 on the promised subspace with all permutations expanded. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
open GateBounds (narrow)

theorem recursive_circuit (A : ℝ) (ha : 0 < A) :
    ∃ k : Rates, ∀ {L m W : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor (A+4) 2 + 1) ≤ (L:ℝ) →
    855+(A+4+1) ≤ (L:ℝ) →
    ∃ J b : Site → ℕ,
    (∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q) ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧
      1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ),
      (∀ q ∈ program L m W, feed L m (J q) q (G q) (tolerance (A+4) L)) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance (A+4) L / 80)) →
      (narrow Main.data m W).both
        ((program L m W).map (fun q => bill L m W (A+4) k (J q) (b q) (G q) F q)).sum
        (Real.exp (-A*L)) := by
  obtain ⟨p,t⟩ := compile_program A ha
  obtain ⟨k,hk,r⟩ := instantiate (A+4) (by linarith) p
  subst p
  refine ⟨k,?_⟩
  intro L m W hl hw hw' hm he hb hL
  obtain ⟨_,hv,_,hs⟩ := valid_children hl hw hw' hm
  choose! J b hr using r hl hw hw' hm he hb hL
  refine ⟨J,b,fun q hq => (hr q hq).1,hv,hs,?_⟩
  intro G F hg hf
  exact t hl hL he hw hw' hm _ fun q hq => (hr q hq).2 (G q) F (hg q hq) hf

end FourierSchur.RecursionNode

end
end

-- Small Uniform Path Test
section

/-! # Join the digit predicates to the two paths, preserving the counted scratch widths -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (left_inj right_inj Apart ZeroOn)
open SmallCycleControl (registers bits wires Digit off)
open SmallBatch (digitRoom digitPrice word_iff)
open SmallLayer (isWord before after destination pathRoom pathCost)
open SmallValid (Label label)
open Tableaux (FourierLabel)

abbrev labelBits (k : ℕ) := BitCircuit.width (Label k)
abbrev PathTest (k : ℕ) := Circuit (labelBits k + (1+pathRoom k))
def PathValid (k : ℕ) (T : PathTest k) :=
  T.length ≤ pathCost k ∧ Sets (isWord (BitCircuit.code ∘ (label (k:=k)))) T

theorem set_of_realizes {G : ℕ} {f : Bits n → Bool} (h : SmallBatch.Realizes f t G) :
    ∃ c : Circuit (n+(1+t)), c.length ≤ G ∧ Sets f c := by
  let dst := right n (1+t) ∘ left 1 t
  let tmp := right n (1+t) ∘ right 1 t
  let src := left n (1+t) ∘ SignPostPhase.readWire n
  have hd : Function.Injective dst := (right_inj _ _).comp (left_inj _ _)
  have ht : Function.Injective tmp := (right_inj _ _).comp (right_inj _ _)
  have hsd : Apart src dst := fun _ _ => separate _ _ _ _
  have hst : Apart src tmp := fun _ _ => separate _ _ _ _
  have hdt : Apart dst tmp := fun i j => (right_inj _ _).ne (separate _ _ i j)
  obtain ⟨c,hc,he⟩ := h src dst tmp hd ht hsd hst hdt
  refine ⟨c,hc,?_⟩
  intro x
  let v := join x (zeros (1+t))
  have hv : v ∘ src = BitCircuit.code x := by
    rw [← SignPostPhase.read_bits x]
    exact funext fun i => join_left _ _ _
  have hz : ZeroOn tmp v := fun _ => join_right _ _ _
  obtain ⟨y,hy,ey,_⟩ := he x v hv hz
  refine ⟨y,hy,?_⟩
  change y (dst 0) = _
  rw [ey,show v (dst 0) = false from join_right _ _ _,Bool.false_xor]
  rfl

theorem path_witness (hk : 0 < k) : ∃ c, PathValid k c :=
  set_of_realizes (SmallLayer.label_circuit hk)

def firstAux (k : ℕ) := SmallBatch.room (digitRoom k) (pathRoom k)
def goalAux (k : ℕ) := SmallBatch.room (16*(2*registers k+2)) (pathRoom (k+1))

theorem left_space {a : ℕ} (h : a ≤ n) (m : ℕ) : 3+a ≤ SmallBatch.room n m := by
  unfold SmallBatch.room
  omega

theorem right_space (n m : ℕ) : 3+m ≤ SmallBatch.room n m := by
  unfold SmallBatch.room
  omega

theorem first_scratch (k : ℕ) : 3+registers k ≤ firstAux k :=
  left_space (off_bounds k).2 _

theorem goal_scratch (k : ℕ) : 3+registers k ≤ goalAux k :=
  left_space (digitPhase_bounds true k).2.2 _

def firstInner (k : ℕ) (T : PathTest k) : Circuit (before k+(1+firstAux k)) :=
  conjunction (pair_left (registers k) (labelBits k)) le_rfl
    (first_scratch k) (right_space _ _) (offTest k) T

def goalInner (k : ℕ) (T : PathTest (k+1)) : Circuit (wires k+(1+goalAux k)) :=
  conjunction (pair_left (registers k) (after k)) le_rfl
    (goal_scratch k) (right_space _ _) (blankTest (bits k)) T

theorem first_inner_valid {T : PathTest k} (h : PathValid k T) :
    (firstInner k T).length ≤ SmallBatch.price (digitPrice k) (pathCost k) ∧
    Sets (isWord (SmallLayer.pair (k:=k))) (firstInner k T) := by
  refine ⟨output_price (off_bounds k).1 h.1 _ _ _ _ _,?_⟩
  have hp : SmallLayer.pair (k:=k) = fun z : Digit k × FourierLabel k =>
      join (off z.1) (BitCircuit.code (label z.2)) := by
    funext z
    rw [SmallLayer.pair,GridFlagAux.pack_turn]
    rfl
  rw [hp]
  exact pair_sets _ _ (off_sets k) h.2

theorem goal_inner_valid {T : PathTest (k+1)} (h : PathValid (k+1) T) :
    (goalInner k T).length ≤ SmallBatch.price (192*(2*registers k+2)+1) (pathCost (k+1)) ∧
    Sets (isWord (destination (k:=k))) (goalInner k T) := by
  refine ⟨output_price (digitPhase_bounds true k).2.1 h.1 _ _ _ _ _,?_⟩
  have hp : isWord (destination (k:=k)) = isWord (fun z : Unit × FourierLabel (k+1) =>
      join (SmallErase.blank k) (BitCircuit.code (label z.2))) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [word_iff,word_iff]
    simp only [SmallLayer.destination,GridFlagAux.pack_turn,Prod.exists,exists_const]
    rfl
  rw [hp]
  exact pair_sets _ _ (blankPredicate k) h.2

end FourierSchur.SmallUniform

end
end

-- Group Pulse Error
section

/-! # Algorithm 7.2. Error of the product of individually controlled groups

The comparison charges the union of overflow events only once, even
on the entangled seed and reference state of a physical schedule.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}
open HaarFinalParam

theorem groupedPulse_error (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r) :
    ‖groupedPulse k l p b t x - (p.groupH k l).U t x‖ ≤ 2 * ‖overflow k l p b x‖ := by
  let P := overflow k l p b
  let R := groupedPulse k l p b t
  let S := (p.groupH k l).U t
  have hk : P (x - P x) = 0 := by rw [map_sub,(overflow_flag k l p b).idem,sub_self]
  have he : R (x - P x) = S (x - P x) := groupedPulse_good p b t _ hk
  rw [map_sub,map_sub] at he
  change ‖R x - S x‖ ≤ 2 * ‖P x‖
  rw [show R x - S x = R (P x) - S (P x) by
    rw [sub_eq_iff_eq_add.mp he]
    abel]
  simpa only [LinearIsometryEquiv.norm_map,two_mul] using norm_sub_le (R (P x)) (S (P x))

theorem groupedPulse_seed {n : ℕ} (p : Pulse g r) (b : ℕ) (t : ℝ)
    (x : Multi (Fin n) (W k l g r)) :
    (2:ℝ)⁻¹ * ‖repeatU (Fin n) (groupedPulse k l p b t) x -
      repeatU (Fin n) ((p.groupH k l).U t) x‖ ≤ ‖diag (Fin n) (overflow k l p b) x‖ := by
  let U := (p.groupH k l).U t
  let R := groupedPulse k l p b t
  let P := overflow k l p b
  let A := R.toLinearEquiv.toLinearMap - U.toLinearEquiv.toLinearMap
  have h (v : W k l g r) : (2:ℝ)⁻¹ * ‖A v‖ ≤ ‖P v‖ :=
    (inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (groupedPulse_error p b t v)
  exact compare_seed (E:=W k l g r) (I:=Fin n) (A:=A) (B:=P) (by norm_num) h x

variable {K D L c h : ℕ} {a C A : ℝ}

theorem schedule_grouped_error {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : PulseChoice) (u : ℝ) (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
    let e := fun i => repeatU (Fin dist.n) (groupedPulse k l (op q) (capacity r L c) u) (v i) -
      repeatU (Fin dist.n) (((op q).groupH k l).U u) (v i)
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤ 2*Real.exp (-(A*L)) := by
  intro op v e
  have hb := schedule_overflow (k:=k) (l:=l) (g:=g) (r:=r) (K:=K) (c:=c) (h:=h)
    hg hr dual dist x p t hL ha hl hD hC hd hh hk hk' hx ht q hA
  have he := compare_reference (I:=I) (E:=Multi (Fin dist.n) (W k l g r))
    (x:=e) (y:=fun i => diag (Fin dist.n) (overflow k l (op q) (capacity r L c)) (v i))
    (m:=(2:ℝ)⁻¹) (by norm_num)
    (fun i => groupedPulse_seed (k:=k) (l:=l) (g:=g) (r:=r) (op q) (capacity r L c) u (v i))
    hb.1 hb.2
  rw [div_inv_eq_mul,mul_comm _ (2:ℝ)] at he
  exact he

end FourierSchur.HaarTail

end
end

-- Digital Pulse Arithmetic
section

/-! # Compute, use and erase the group control in Algorithm 7.2

Input words are the actual signed time, pulse selectors and grid labels.
The point inside a cell occurs only in the comparison state. The exact
reversible arithmetic is undone after the repeated tensor call.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open ShearGatesWords ShearGatesNumbers PulseCoordinate HaarPulse HaarDynamics
open Model BitCircuit
open TensorCall (fixedSrc InputWidth)
open SmallCycleControl (tagged)
open scoped Matrix Matrix.Norms.L2Operator Classical
variable {g r b q κ f τ e : ℕ} {z : ℤ} {P δ : ℝ}

def loss (r q κ e : ℕ) : ℝ :=
  cellError r (2^κ) + ((2:ℝ)^e)⁻¹ * (q/2 + cellError r (2^κ))

theorem loss_nonneg (r q κ e : ℕ) : 0 ≤ loss r q κ e := by
  have h := cellError_nonneg r (2^κ)
  unfold loss
  positivity

structure Frame (g r b q κ τ : ℕ) where
  a : Fin g
  dual : Bool
  y : PulseChoice
  k : Fin (b^2+1)
  v : BitVec (τ+2)
  w : Axis g r → ZMod (2^κ)
  u : Point g r
  x : V k.val (2*r)
  hg : ∃ h, g = 2^h
  ht : |(v.toInt:ℝ) / 2^τ| ≤ 1
  hu : u ∈ box w
  hz : u ∉ bad (chosen r hg dual y) (q/2)
  hx : ‖x‖ = 1

namespace Frame
variable (D : Frame g r b q κ τ)

def reg : Input r κ τ := register D.a D.dual D.y D.k.val D.v D.w
def op : Pulse g r := chosen r D.hg D.dual D.y
def M : Mat (2*r) := block D.op D.a D.u

theorem bound : 2 * ‖D.M‖ ≤ q := by
  have h : ‖D.M‖ ≤ q/2 := le_of_not_gt fun h => D.hz ⟨D.a,h⟩
  linarith

def group (hr : 2*r ≤ b) (ha : |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹) :
    Group (2*r) b q (loss r q κ e) where
  e := Fin.castLEEmb hr
  k := D.k
  dual := D.op.which && D.op.dual
  t := time D.reg
  Z := D.M
  Y := gain r q κ f z • block D.op D.a (PulseCoordinate.midpoint D.w)
  x := D.x
  ht := D.ht
  hz := D.bound
  hs := block_self _ _ _
  hy := by
    rw [IsSelfAdjoint,star_smul,star_trivial]
    rw [show star (block D.op D.a (PulseCoordinate.midpoint D.w)) =
      block D.op D.a (PulseCoordinate.midpoint D.w) from block_self _ _ _]
  hc := gain_matrix (box_error D.op (chosen_allowed r D.hg D.dual D.y).phase D.a D.w D.hu)
    D.bound ha
  hx := D.hx

theorem control (hr : 2*r ≤ b) (hr' : 0 < r) (hq : 0 < q) (hk : 1 ≤ κ)
    (ha : |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹) :
    (D.group hr ha).control (f+τ) = output b f z D.reg :=
  (controls_eq hr hr' hq hk D.a D.dual D.y D.k.val D.v D.w D.hg f z).symm

theorem promise (hr : 2*r ≤ b) (hr' : 0 < r) (hq : 0 < q) (hk : 1 ≤ κ)
    (ha : |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹)
    (hm : radius b q (f+τ) (loss r q κ e) ≤ 1/2) :
    let H := decode (f+τ) (output b f z D.reg)
    IsSelfAdjoint H ∧ ‖H‖ ≤ 1 := by
  rw [← D.control hr hr' hq hk ha]
  exact (D.group hr ha).promise hq hm

def initial (hr : 2*r ≤ b) (hb : 2 ≤ b) :=
  fixedSrc hb D.k (encodeWord (Fin.castLEEmb hr) D.x).ofLp

def final (hr : 2*r ≤ b) (hb : 2 ≤ b) :=
  fixedSrc hb D.k (wordInclusion D.k.val (Fin.castLEEmb hr) *ᵥ
    (NormedSpace.exp ((-Complex.I*(time D.reg:ℂ)) •
      J D.k.val (D.op.which && D.op.dual) D.M) *ᵥ D.x.ofLp))

def src (hr : 2*r ≤ b) (hb : 2 ≤ b) := tagged (code D.reg) (D.initial hr hb)
def dst (hr : 2*r ≤ b) (hb : 2 ≤ b) := tagged (code D.reg) (D.final hr hb)

end Frame

def stageLoad (r b κ τ f : ℕ) :=
  loadCost (Input r κ τ) (Block b (f+τ+3)) (InputWidth (b^2) b) (budget b κ τ f)

theorem cleaned (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b)
    (hq : 0 < q) (hk : 1 ≤ κ) (ha : |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹)
    (h : RoutedBoth (fun x : Group (2*r) b q (loss r q κ e) => x.src hb (f+τ))
      (fun x => x.dst hb (f+τ)) P δ) :
    RoutedBoth (fun x : Frame g r b q κ τ => x.src hr hb) (fun x => x.dst hr hb)
      (stageLoad r b κ τ f + P + stageLoad r b κ τ f) δ := by
  apply use_clean (output b f z) (output_cost r b τ f z hk) Frame.reg
    (fun x => x.initial hr hb) (fun x => x.final hr hb)
  obtain ⟨N,hx,hy,c,hc,he⟩ := h
  refine ⟨N,hx,hy,c,hc,?_⟩
  intro D
  have hd := he (D.group hr ha)
  dsimp only at hd
  rw [Group.dst_exponential,Group.src,D.control hr hr' hq hk ha] at hd
  exact hd

/-- The coefficient precision includes the two coordinate-index fields
    and enough guard bits for r and q. -/
def work (d : ℕ) := 5*d+1

def request (r q d : ℕ) : Request := ((r-1,q-1),⟨2*d⟩,⟨work d⟩)

theorem uniform_gain :
    ∃ Z : Request → ℤ, EffectiveLibraryBits.Fast Z ∧
      ∀ (r q d : ℕ), 0 < r → 0 < q → r ≤ 2^d → q ≤ 2^d →
      |gain r q (2*d) (work d) (Z (request r q d)) - 1| ≤ ((2:ℝ)^d)⁻¹ := by
  obtain ⟨Z,hZ,he⟩ := coeff_machine
  refine ⟨Z,hZ,?_⟩
  intro r q d hr hq hr' hq'
  have h := he (request r q d)
  simp only [request,Nat.sub_add_cancel hr,Nat.sub_add_cancel hq] at h
  exact gain_bits hr hq hr' hq' (by unfold work; omega) h

variable {A c L : ℝ}

def digits (A c L : ℝ) := precision (A+2) c L

theorem bits_control (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) :
    1 ≤ digits A c L ∧ Real.exp (c*L) ≤ (2:ℝ)^digits A c L ∧
      ((2:ℝ)^digits A c L)⁻¹ ≤ Real.exp (-(A+2+4*c+2)*L) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 < L := by linarith
  have h : (A+2+4*c+2)*L ≤ (digits A c L:ℝ) * Real.log 2 :=
    (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hh : (2:ℝ)^digits A c L = Real.exp (digits A c L * Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [hh,← Real.exp_neg,Real.exp_le_exp,Real.exp_le_exp]
  have hd : 0 < (digits A c L:ℝ) * Real.log 2 :=
    lt_of_lt_of_le (mul_pos (by linarith) hl) h
  exact ⟨by by_contra hn; rw [show digits A c L = 0 by omega] at hd; simp at hd,
    by nlinarith, by linarith⟩

theorem loss_bound (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hL' : (A+2+4*c+2)/Real.log 2 + 4 ≤ L)
    (hr : 2*r ≤ b) (hb : 2 ≤ b) (he : (b:ℝ) ≤ Real.exp (c*L))
    (hq : (q:ℝ) ≤ Real.exp (c*L)) :
    loss r q (2*digits A c L) (digits A c L) ≤ Real.exp (-(A+2*c+2)*L) := by
  have h₁ := cellError_precision hL hc hL' (by linarith : 0 < A+2) hr hb he
  have h₂ := (bits_control hA hc hL).2.2
  let d := digits A c L
  let η := cellError r (2^(2*d))
  have hm : η ≤ Real.exp (-(A+2+2*c+2)*L) := h₁
  have hx : η ≤ Real.exp (c*L) :=
    hm.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hu : ((2:ℝ)^d)⁻¹ * (q/2 + η) ≤ 2*Real.exp (-(A+2+2*c+2)*L) := by
    refine (mul_le_mul h₂ (by linarith : q/2+η ≤ 2*Real.exp (c*L))
      (by unfold η; have h := cellError_nonneg r (2^(2*d)); positivity) (by positivity)).trans ?_
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
  have h3 : 3 ≤ Real.exp (2*L) := by linarith [Real.add_one_le_exp (2*L)]
  refine le_trans (b:=3 * Real.exp (-(A+2+2*c+2)*L)) ?_ ?_
  · change η + ((2:ℝ)^d)⁻¹ * (q/2+η) ≤ _
    linarith
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem work_bound (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hL' : 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) (ht : τ ≤ digits A c L) :
    ((work (digits A c L) + τ + 3:ℕ):ℝ) ≤ L^c := by
  have hu := precision_upper (by linarith : 0 < A+2) (by linarith : 0 < c) hL
  have hh : work (digits A c L) + τ + 3 ≤ 6*(digits A c L+3) := by unfold work; omega
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hL' (by linarith : 0 ≤ L)).trans ?_
  rw [← pow_two,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hL hc

def Price (r b q d τ : ℕ) (P : ℝ) : ℝ :=
  stageLoad r b (2*d) τ (work d) + q*P + stageLoad r b (2*d) τ (work d)

def Implemented (g r b q d τ : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (P δ : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (p : I → Bits n), Function.Injective p →
    RoutedBoth (branches p (fun x : Frame g r b q (2*d) τ => x.src hr hb))
      (branches p (fun x => x.dst hr hb)) (Price r b q d τ P) δ

theorem from_group (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) (he : (b:ℝ) ≤ Real.exp (c*L))
    (hq' : (q:ℝ) ≤ Real.exp (c*L)) (hδ : 0 ≤ δ)
    (h : let d := digits A c L
         RoutedBoth (fun x : Group (2*r) b q (loss r q (2*d) d) => x.src hb (work d+τ))
           (fun x => x.dst hb (work d+τ)) (q*P) δ) :
    Implemented g r b q (digits A c L) τ hr hb P δ := by
  let d := digits A c L
  obtain ⟨hd,hm,_⟩ := bits_control hA hc hL
  have hq'' : q ≤ 2^d := by exact_mod_cast hq'.trans hm
  have hr'' : r ≤ 2^d :=
    (by omega : r ≤ b).trans (by exact_mod_cast he.trans hm)
  obtain ⟨Z,_,hz⟩ := uniform_gain
  have hg := hz r q d hr' hq hr'' hq''
  intro I hi n p hp
  exact add_reference p hp _ _ hδ (cleaned (f:=work d) (τ:=τ) g hr hr' hb hq
    (by omega) hg h)

theorem explicit {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b q τ : ℕ) (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      Implemented g r b q (digits A c L) τ hr hb
        (directCharge F B s E b σ A c L) (Real.exp (-A*L)) := by
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_cost hσ (by linarith : 0 < A+c+2) (by linarith : 0 < c)
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro g r b q τ L hr hb hr' hq hL hL' he hq' ht
  let _ : NeZero r := ⟨hr'.ne'⟩
  have hm := loss_bound hA hc hL (by linarith) hr hb he hq'
  apply from_group g hr hr' hb hq hA hc hL he hq' (Real.exp_pos _).le
  have hd : precision A c L ≤ work (digits A c L) + τ := by
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hu : precision A c L ≤ digits A c L :=
      Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ L)) hp.le)
    unfold work
    omega
  obtain ⟨hm',herr⟩ := precision_bound hA hL hb hq he hq' (loss_nonneg _ _ _ _) hm hd
  obtain ⟨N,hx,hy,d,hd',hstep⟩ := h (2*r) b q _ L _ hb hq hL he
    (work_bound hA hc hL hL' ht) hm'
  exact ⟨N,hx,hy,d,hd',fun x => ⟨(hstep x).1.trans herr,(hstep x).2.trans herr⟩⟩

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Transform
section

/-! # The centered DFT on every oscillator axis

The estimate holds for any order in which the axes are visited once.
Each register transform is an explicit conjugate of the centered DFT
by a reindexing, leaving the data and the other axes unchanged.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 640
open HermiteState SchwartzMap GridOperators

variable {M : Type} [Fintype M] [DecidableEq M]

def axisDFT (N : ℕ) [NeZero N] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (m : M) : SamplesOn M N V ≃ₗᵢ[ℂ] SamplesOn M N V :=
  ((pack N V m).trans (GridOperators.D N _)).trans (pack N V m).symm

theorem pack_axis (m : M) (a : SamplesOn M N V) :
    pack N V m (axisDFT N V m a) = GridOperators.D N _ (pack N V m a) :=
  (pack N V m).apply_symm_apply _

def gridDFTList (N : ℕ) [NeZero N] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : List M → SamplesOn M N V ≃ₗᵢ[ℂ] SamplesOn M N V
  | [] => LinearIsometryEquiv.refl _ _
  | m :: ms => (gridDFTList N V ms).trans (axisDFT N V m)

def sampleView (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (v : Domain V g r) :=
  averages N (fun u => view s u v)

theorem sample_end (N : ℕ) [NeZero N] (q : Bool) (v : Domain V g r) :
    sampleView N (if q then univ else ∅) v =
      boxE _ N V (measureBasis (H:=V) (g:=g) (r:=r) q v) := by
  ext z
  rw [boxE_apply N (measureBasis (H:=V) (g:=g) (r:=r) q v) (f:=fun u => read q u v) (waves_ae q v)]
  change average (fun u => view (if q then univ else ∅) u v) z = _
  simp only [view_end]

variable [CompleteSpace V]

theorem axis_error (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (s : Finset (Axis g r)) (m : Axis g r) (hm : m ∉ s) (v : Domain V g r) :
    ‖axisDFT N V m (sampleView N s v) - sampleView N (insert m s) v‖ ≤
      12 * Grid.spacing N * (‖v‖ + ‖fockMap V g r (Q false m) v‖ +
        ‖fockMap V g r (Q true m) v‖) := by
  have h := line_estimate N hN hn s m hm v
  dsimp only at h
  rw [← (pack N V m).norm_map,map_sub,pack_axis,sampleView,sampleView,pack_line,pack_line]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans h

theorem prefix_error (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (v : Domain V g r) :
    ‖gridDFTList N V ms (sampleView N ∅ v) - sampleView N ms.toFinset v‖ ≤
      ∑ m ∈ ms.toFinset, 12 * Grid.spacing N * (‖v‖ +
        ‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by
  induction ms with
  | nil => simp [gridDFTList]
  | cons m ms ih =>
    have hm : m ∉ ms.toFinset := by simpa only [List.mem_toFinset] using (List.nodup_cons.mp hd).1
    rw [List.toFinset_cons,sum_insert hm,gridDFTList,LinearIsometryEquiv.trans_apply,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (axisDFT N V m (sampleView N ms.toFinset v)) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add (ih (List.nodup_cons.mp hd).2) (axis_error N hN hn _ _ hm v)

theorem core_error (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ) (v : Domain V g r) :
    ‖gridDFTList N V ms (boxE _ N V (measureBasis (H:=V) (g:=g) (r:=r) false v)) -
        boxE _ N V (measureBasis (H:=V) (g:=g) (r:=r) true v)‖ ≤
      ∑ m : Axis g r, 12 * Grid.spacing N * (‖v‖ +
        ‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by
  have h := prefix_error N hN hn ms hd v
  rw [hu] at h
  rw [← sample_end,← sample_end]
  exact h

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Pair
section

/-! # The two-word inclusion on the simultaneous width subspace

Every coefficient, including those of entangled pairs of words, is
extended by zero in the larger alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir SiteWidth Collective HaarPair Finset
open scoped Classical

variable {k l j d w s : ℕ}

theorem padWord_ket (e : Fin j ↪ Fin d) (x : Word k j) :
    padWord k e (ket x) = ket (word k e x) := by
  apply (vec k d).injective
  rw [padWord_read,ket,ket,vec,vec,Finsupp.linearEquivFunOnFinite_single,
    Finsupp.linearEquivFunOnFinite_single]
  funext y
  by_cases h : y ∈ Set.range (word k e)
  · obtain ⟨z,rfl⟩ := h
    simp only [push_at,Pi.single_apply,(word k e).injective.eq_iff]
  · rw [push_out _ _ _ h,Pi.single_eq_of_ne (fun he => h ⟨x,he.symm⟩)]

theorem padWord_site (e : Fin j ↪ Fin d) (a : Fin k) (i b : Fin j) (v : V k j) :
    site a (e i) (e b) (padWord k e v) = padWord k e (site a i b v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single x c =>
    have h : Finsupp.single x c = c • ket x := by simp [ket,Finsupp.smul_single]
    rw [h,map_smul,map_smul,map_smul,map_smul,padWord_ket,site_ket,site_ket]
    have he : word k e (Function.update x a i) = Function.update (word k e x) a (e i) := by
      funext z
      change e (Function.update x a i z) = Function.update (e ∘ x) a (e i) z
      by_cases hz : z = a <;> simp [hz]
    simp only [show word k e x a = e (x a) from rfl,e.injective.eq_iff]
    split <;> simp only [padWord_ket,he,map_zero]

theorem padWord_E (e : Fin j ↪ Fin d) (i b : Fin j) (v : V k j) :
    E k (e i) (e b) (padWord k e v) = padWord k e (E k i b v) := by
  simp only [E,units,LinearMap.sum_apply,padWord_site,map_sum]

def pairWords (k l : ℕ) (e : Fin j ↪ Fin d) :
    Word k j × Word l j ↪ Word k d × Word l d :=
  (word k e).prodMap (word l e)

def padJoint (k l : ℕ) (e : Fin j ↪ Fin d) : Joint k l j →ₗ[ℂ] Joint k l d where
  toFun v := WithLp.toLp 2 (push (pairWords k l e) (fun p => v p))
  map_add' x y := by
    change WithLp.toLp 2 (push _ ((fun p => x p) + (fun p => y p))) = _
    rw [map_add]; rfl
  map_smul' c x := by
    change WithLp.toLp 2 (push _ (c • (fun p => x p))) = _
    rw [map_smul]; rfl

theorem padJoint_read (e : Fin j ↪ Fin d) (v : Joint k l j) (x : Word k j) (y : Word l j) :
    padJoint k l e v (word k e x,word l e y) = v (x,y) :=
  push_at (pairWords k l e) (fun p => v p) (x,y)

theorem padJoint_out (e : Fin j ↪ Fin d) (v : Joint k l j) (p : Word k d × Word l d)
    (h : p ∉ Set.range (pairWords k l e)) : padJoint k l e v p = 0 :=
  push_out (pairWords k l e) (fun p => v p) p h

theorem padJoint_first (e : Fin j ↪ Fin d) (v : Joint k l j) (y : Word l j) :
    first (word l e y) (padJoint k l e v) = padWord k e (first y v) := by
  apply (vec k d).injective
  rw [read_first,padWord_read,read_first]
  funext a
  by_cases h : a ∈ Set.range (word k e)
  · obtain ⟨x,rfl⟩ := h
    rw [push_at]
    exact padJoint_read e v x y
  · rw [push_out _ _ _ h]
    exact padJoint_out e v _ (fun ⟨p,hp⟩ => h ⟨p.1,congrArg Prod.fst hp⟩)

theorem padJoint_second (e : Fin j ↪ Fin d) (v : Joint k l j) (x : Word k j) :
    second (word k e x) (padJoint k l e v) = padWord l e (second x v) := by
  apply (vec l d).injective
  rw [read_second,padWord_read,read_second]
  funext b
  by_cases h : b ∈ Set.range (word l e)
  · obtain ⟨y,rfl⟩ := h
    rw [push_at]
    exact padJoint_read e v x y
  · rw [push_out _ _ _ h]
    exact padJoint_out e v _ (fun ⟨p,hp⟩ => h ⟨p.2,congrArg Prod.snd hp⟩)

theorem padJoint_first_out (e : Fin j ↪ Fin d) (v : Joint k l j) (y : Word l d)
    (h : y ∉ Set.range (word l e)) : first y (padJoint k l e v) = 0 := by
  apply (vec k d).injective
  rw [read_first,map_zero]
  funext a
  exact padJoint_out e v _ (fun ⟨p,hp⟩ => h ⟨p.2,congrArg Prod.snd hp⟩)

theorem padJoint_second_out (e : Fin j ↪ Fin d) (v : Joint k l j) (x : Word k d)
    (h : x ∉ Set.range (word k e)) : second x (padJoint k l e v) = 0 := by
  apply (vec l d).injective
  rw [read_second,map_zero]
  funext b
  exact padJoint_out e v _ (fun ⟨p,hp⟩ => h ⟨p.1,congrArg Prod.fst hp⟩)

theorem padJoint_width (e : Fin j ↪ Fin d) (hw : w ≤ s) {v : Joint k l j}
    (hv : v ∈ space k l j w) : padJoint k l e v ∈ space k l d s := by
  constructor
  · intro b
    by_cases h : b ∈ Set.range (word l e)
    · obtain ⟨y,rfl⟩ := h
      rw [padJoint_first]
      exact fun z hz => padWord_width e (w:=w) (hv.1 y) z (hw.trans_lt hz)
    · rw [padJoint_first_out e v _ h]
      exact Submodule.zero_mem _
  · intro a
    by_cases h : a ∈ Set.range (word k e)
    · obtain ⟨x,rfl⟩ := h
      rw [padJoint_second]
      exact fun z hz => padWord_width e (w:=w) (hv.2 x) z (hw.trans_lt hz)
    · rw [padJoint_second_out e v _ h]
      exact Submodule.zero_mem _

def pad (k l : ℕ) (e : Fin j ↪ Fin d) (hw : w ≤ s) :
    Space k l j w →L[ℂ] Space k l d s :=
  ((padJoint k l e).restrict (p:=space k l j w) (q:=space k l d s)
    fun _ h => padJoint_width e hw h).toContinuousLinearMap

theorem pad_norm (e : Fin j ↪ Fin d) (hw : w ≤ s) (x : Space k l j w) :
    ‖pad k l e hw x‖ = ‖x‖ := by
  change ‖padJoint k l e x.val‖ = ‖x.val‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_of_injective _ (pairWords k l e).injective _ _ ?_ ?_
  · intro p h
    rw [padJoint_out _ _ _ h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  · rintro ⟨a,b⟩
    exact congrArg (fun z : ℂ => ‖z‖^2) (padJoint_read e x.val a b).symm

theorem pad_ops (e : Fin j ↪ Fin d) (hw : w ≤ s) (u : Bool) (i b : Fin j)
    (x : Space k l j w) :
    ops k l d s u (e i) (e b) (pad k l e hw x) =
      pad k l e hw (ops k l j w u i b x) := by
  apply Subtype.ext
  cases u
  · change left (e i) (e b) (padJoint k l e x.val) = padJoint k l e (left i b x.val)
    ext ⟨a,y⟩
    suffices h : first y (left (e i) (e b) (padJoint k l e x.val)) =
        first y (padJoint k l e (left i b x.val)) by
      have t := congrArg (vec k d) h
      rw [read_first,read_first] at t
      exact congrFun t a
    rw [first_left]
    by_cases h : y ∈ Set.range (word l e)
    · obtain ⟨y,rfl⟩ := h
      rw [padJoint_first,padJoint_first,first_left,padWord_E]
    · rw [padJoint_first_out _ _ _ h,padJoint_first_out _ _ _ h,map_zero]
  · change right (e i) (e b) (padJoint k l e x.val) = padJoint k l e (right i b x.val)
    ext ⟨x',b'⟩
    suffices h : second x' (right (e i) (e b) (padJoint k l e x.val)) =
        second x' (padJoint k l e (right i b x.val)) by
      have t := congrArg (vec l d) h
      rw [read_second,read_second] at t
      exact congrFun t b'
    rw [second_right]
    by_cases h : x' ∈ Set.range (word k e)
    · obtain ⟨x',rfl⟩ := h
      rw [padJoint_second,padJoint_second,second_right,padWord_E]
    · rw [padJoint_second_out _ _ _ h,padJoint_second_out _ _ _ h,map_zero]

end FourierSchur.OriginalAlphabet

end
end

-- Schedule Field
section

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse HaarExpand HaarDynamics Fock FockCoupling Collective Finset
open scoped Matrix
variable {k l g r : ℕ}

theorem merge_raw (i : Entry g r) (q t : Bool) (u : Pulse.D k l g r) :
    merge k l g r (fockMap _ g r (HaarQuadrature.entry r q t (modes g r i)) u) =
      act (if t then star (FockLie.raw (Sites k l) q i) else FockLie.raw (Sites k l) q i)
        (merge k l g r u) := by
  rw [merge_entry,HaarQuadrature.actual]
  rfl

theorem merge_field (q t a : Bool) (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    let X := FockPhysical.oscillatorBlock (Sites k l) g r a q
    merge k l g r (fieldForm k l g r q t a (sums g r i) (sums g r j) u) =
      act (if t then star (X j i) else X i j) (merge k l g r u) := by
  cases t <;> cases a <;> cases i <;> cases j <;>
    simp [fieldForm,sums,blockOK,FockPhysical.oscillatorBlock,FockBasis.raw₁,FockBasis.raw₂,
      FockBasis.down,act_zero,oscillator,HaarQuadrature.mode,field_coordinate,
      upperBlock,FockBasis.local₂]
  all_goals
    rename_i x y
    rcases x with ⟨v,b⟩
    rcases y with ⟨w,c⟩
    by_cases h : v = w
    swap
    · simp [h,Ne.symm h,act_zero]
    simp [h]
  · exact merge_raw (.inl ((w,b),c)) q false u
  · exact merge_raw (.inr (b,w,c)) q false u
  · exact merge_raw (.inl ((w,c),b)) q true u
  · exact merge_raw (.inr (c,w,b)) q true u

theorem merge_Z (p : Pulse g r) (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    merge k l g r (p.Z k l (full g r i) (full g r j) u) =
      act (FockBasis.phase p.phase
        (FockPhysical.oscillatorBlock (Sites k l) g r p.array p.momentum) i j)
          (merge k l g r u) := by
  change merge k l g r (HaarExpand.Z k l p (sums g r i) (sums g r j) u) = _
  rw [Z_eq]
  simp only [Matrix.add_apply,Matrix.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,merge_field,FockBasis.phase,Matrix.conjTranspose_apply,
    star_smul,act_smul,act_add,if_true,Bool.false_eq_true,if_false]

def fockM (R : Type) [Ring R] [Algebra ℂ R] [StarRing R] (g r : ℕ) (a : Bool) :=
  if a then FockBasis.M₂ R g r else FockBasis.M₁ R g r

theorem lift_M (R : Type) [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
    (a : Bool) (i j : FockBasis.Alphabet g r) :
    fockM R g r a i j = algebraMap ℂ R (fockM ℂ g r a i j) := by
  cases a <;> cases i <;> cases j <;>
    simp [fockM,FockBasis.M₁,FockBasis.M₂,Matrix.one_apply,FockBasis.W] <;>
    split_ifs <;> simp [← algebraMap_star_comm]

theorem chosen_M (R : Type) [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
    (hg : ∃ b : ℕ, g = 2^b) (d w a m c : Bool) (x y : FockBasis.Alphabet g r) :
    fockM R g r a x y = algebraMap ℂ R
      ((chosen r hg d (w,a,m,c)).change.val (full g r x) (full g r y)) := by
  rw [lift_M,chosen_blocks]
  rfl

end FourierSchur.PaddedPhysical

end
end

-- Schedule Input
section

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse Fock FockWords FockCoupling Collective Finset
open scoped TensorProduct
variable {k l g r : ℕ}

def injectData (k l g r : ℕ) : States k l g r →ₗ[ℂ] Vec (Archive k l g r) where
  toFun x := merge k l g r (initial g r x)
  map_add' u v := by simp only [initial,TensorProduct.add_tmul,map_add]
  map_smul' z u := by simp only [initial,← TensorProduct.smul_tmul',map_smul,RingHom.id_apply]

theorem zero_image {ψ : States k l g r} (hψ : SetZero ψ)
    (x : DataWord k l g r) (hx : x ∈ (wordsIn k l g r ψ).support) :
    ∃ y : Sites k l → Letters g r, Sum.inl ∘ y = x := by
  have hv : ψ.val ((joined k l g r).symm x) ≠ 0 := Finsupp.mem_support_iff.mp hx
  have he := hψ _ _ hv
  have hz (a : Sites k l) : ∃ y, x a = Sum.inl y := by
    cases h : x a with
    | inl v => exact ⟨v,rfl⟩
    | inr v =>
      exfalso
      cases a with
      | inl a => exact he.1 a (finProdFinEquiv v) (congrArg (full g r) h)
      | inr a => exact he.2 a (finProdFinEquiv v) (congrArg (full g r) h)
  choose y hy using hz
  exact ⟨y,funext fun a => (hy a).symm⟩

theorem zero_embedding {ψ : States k l g r} (hψ : SetZero ψ) :
    ∃ v : WordSpace (Sites k l) (Letters g r),
      injectData k l g r ψ = embed (0 : Occupation g r) v := by
  let a := wordsIn k l g r ψ
  let E := (embed (0 : Occupation g r) : WordSpace (Sites k l) (Letters g r) →ₗ[ℂ] _)
  have he : a = ∑ x ∈ a.support, a x • basis x := by
    ext x
    simp [basis,Finsupp.single_apply,Finsupp.mem_support_iff]
  suffices hh : injectData k l g r ψ ∈ LinearMap.range E by
    obtain ⟨v,hv⟩ := hh
    exact ⟨v,hv.symm⟩
  change merge k l g r (initial g r ψ) ∈ _
  rw [merge_initial]
  change finsuppTensorFinsupp' ℂ _ _ (a ⊗ₜ[ℂ] basis (0 : Occupation g r)) ∈ _
  rw [he,TensorProduct.sum_tmul,map_sum]
  apply Submodule.sum_mem
  intro x hx
  obtain ⟨y,rfl⟩ := zero_image hψ x hx
  rw [← TensorProduct.smul_tmul',map_smul,basis,basis,
    finsuppTensorFinsupp'_single_tmul_single,one_mul]
  apply Submodule.smul_mem
  exact ⟨ket y,embed_ket _ _⟩

theorem inject_block (w : Bool) (i j : Letters g r) (ψ : States k l g r) :
    injectData k l g r
      (blockEntry k l (g*r) w (finProdFinEquiv i) (finProdFinEquiv j) ψ) =
    act (wordUnits _ (allSites k l w) (.inl i) (.inl j)) (injectData k l g r ψ) := by
  cases w
  · exact merge_left (.inl i) (.inl j) ψ (FockDomain.ontoDomain _ (basis (ground g r)))
  · exact merge_right (.inl i) (.inl j) ψ (FockDomain.ontoDomain _ (basis (ground g r)))

theorem inject_H (d : Bool) (ψ : States k l g r) (v : WordSpace (Sites k l) (Letters g r))
    (hv : injectData k l g r ψ = embed (0 : Occupation g r) v) :
    injectData k l g r (blockHamiltonian k l (g*r) d ψ) =
    embed (0 : Occupation g r) ((if d then
      contractSum (Collective.units (sitesL k l)) (Collective.units (sitesR k l))
      else swapSum (Collective.units (sitesL k l)) (Collective.units (sitesR k l))) v) := by
  cases d <;>
    simp only [blockHamiltonian,if_true,Bool.false_eq_true,if_false,contractSum,swapSum,
      _root_.sum_apply,mul_apply_eq_comp,map_sum,LinearMap.sum_apply,Module.End.mul_apply]
  all_goals
    rw [← Equiv.sum_comp (finProdFinEquiv (m:=g) (n:=r))]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (finProdFinEquiv (m:=g) (n:=r))]
    refine sum_congr rfl fun j _ => ?_
    rw [inject_block,inject_block,hv,units_embed,units_embed]
    rfl

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Expand
section

/-! Expansion of the Fourier calls down to direct leaves. The output
is a finite list of actual basis-change requests with their precisions.
The list and the price expression are chosen before any circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
open GateBounds (narrow)

abbrev Request := Call × ℝ

def available (G : Request → ℝ) (r : Request) : Prop :=
  ∀ h : 1 ≤ r.1.change.alphabet,
    AppendPort.Change r.1.change.cap r.1.change.alphabet r.1.change.limit h
      (Real.exp (-Real.pi*r.1.z)) (G r) r.2

structure Deck where
  requests : List Request
  fee : (Request → ℝ) → ℝ
  ledger : (Request → ℝ) → List (ℕ × ℝ)

def emptyDeck : Deck := ⟨[],fun _ => 0,fun _ => []⟩

instance : Inhabited Deck := ⟨emptyDeck⟩

def Deck.supplied (p : Deck) (G : Request → ℝ) : Prop :=
  ∀ r ∈ p.requests, available G r

def Deck.correct (p : Deck) (L m W : ℕ) (A : ℝ) : Prop :=
  ∀ G, p.supplied G → (narrow Main.data m W).both (p.fee G) (Real.exp (-A*L))

def Deck.merge (L m W : ℕ) (A : ℝ) (k : Rates) (J b : Site → ℕ)
    (p : ℕ × ℕ → Deck) : Deck where
  requests := (program L m W).flatMap (fun q =>
    (batch L m (J q) q).map (fun a => (a,tolerance (A+4) L))) ++
    (fourierChildren L m W).flatMap (fun i => (p i).requests)
  fee G := ((program L m W).map (fun q =>
    bill L m W (A+4) k (J q) (b q) (fun a => G (a,tolerance (A+4) L))
      (fun n w => (p (n,w)).fee G) q)).sum

  ledger G := (m,((program L m W).map (fun q =>
    bill L m W (A+4) k (J q) (b q) (fun a => G (a,tolerance (A+4) L)) 0 q)).sum) ::
    (fourierChildren L m W).flatMap (fun i => (p i).ledger G)

inductive Tree (L : ℕ) : ℕ → ℕ → ℕ → ℝ → Deck → Prop
  | grow {d m W : ℕ} {A : ℝ} (k : Rates) (J b : Site → ℕ) (p : ℕ × ℕ → Deck)
      (steps : ∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q)
      (children : ∀ i ∈ fourierChildren L m W,
        Tree L d i.1 i.2 (A+7) (p i))
      (child_circuits : ∀ i ∈ fourierChildren L m W, (p i).correct L i.1 i.2 (A+7)) :
      Tree L (d+1) m W A (Deck.merge L m W A k J b p)

variable {L m W d : ℕ} {A : ℝ}

theorem child_precision (hl : 100 ≤ L) (A : ℝ) :
    Real.exp (-(A+7)*L) ≤ tolerance (A+4) L / 80 := by
  have hx : (100:ℝ) ≤ L := by exact_mod_cast hl
  have h : 80 ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 80)).mpr
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  unfold tolerance
  rw [← Real.exp_add]
  congr 1
  ring

theorem small_children (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hd : m < 2^(d+1)) : ∀ i ∈ fourierChildren L m W, i.1 < 2^d := by
  intro i hi
  have h := (valid_children hl hw hw' hm).2.2.2
  have hx := member_le i.1 _ (List.mem_map.mpr ⟨i,hi,rfl⟩ :
    i.1 ∈ (fourierChildren L m W).map Prod.fst)
  rw [pow_succ] at hd
  omega

theorem expand_all (ha : 0 < A) (hL : 1000 + 64*(A + 7*d) ≤ (L:ℝ))
    (hw : 1 ≤ W) (hw' : W ≤ m) (hd : m < 2^d)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L) :
    ∃ p : Deck, Tree L d m W A p ∧ p.correct L m W A := by
  induction d generalizing m W A with
  | zero => simp only [pow_zero] at hd; omega
  | succ d ih =>
    rw [Nat.cast_succ] at hL
    have hn : (0:ℝ) ≤ d := by positivity
    have hl : 100 ≤ L := by
      exact_mod_cast (show (100:ℝ) ≤ L by linarith)
    obtain ⟨k,t⟩ := recursive_circuit A ha
    obtain ⟨J,b,ht,hv,_,run⟩ := t hl hw hw' hm he (by unfold InitCapacity.factor; linarith)
      (by linarith)
    have sub (i : ℕ × ℕ) (hi : i ∈ fourierChildren L m W) :
        ∃ p : Deck, Tree L d i.1 i.2 (A+7) p ∧ p.correct L i.1 i.2 (A+7) := by
      obtain ⟨_,hi',hw₁,hw₂⟩ := hv _ hi
      exact ih (by linarith) (by linarith) hw₁ (hw₂.le.trans (min_le_right _ _))
        (small_children hl hw hw' hm hd _ hi) (hi'.le.trans hm) ((Nat.cast_le.mpr hi'.le).trans he)
    choose! p hp using sub
    refine ⟨Deck.merge L m W A k J b p,.grow k J b p ht (fun i hi => (hp i hi).1)
      (fun i hi => (hp i hi).2),?_⟩
    intro G hg
    refine run (fun _ a => G (a,tolerance (A+4) L)) (fun n w => (p (n,w)).fee G) ?_ ?_
    · intro q hq a hx h
      exact hg (a,tolerance (A+4) L)
        (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
          ⟨q,hq,List.mem_map.mpr ⟨a,hx,rfl⟩⟩))) h
    · intro i hi
      have hs : (p i).supplied G := by
        intro r hr
        exact hg r (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i,hi,hr⟩)))
      obtain ⟨a,c,hc,hr⟩ := (hp i hi).2 G hs
      exact ⟨a,c,hc,fun x y h h' => (hr x y h h').1.trans (child_precision hl A)⟩

end FourierSchur.RecursionNode

end
end

-- Recursion Node Sensitivity
section

/-! Algorithm 5.1. Separate the recursive Fourier charges from all
nonrecursive prices. The extension uses a single copy of each request.
The terminal controlled extension in V pays a factor 22 on each request.
All lists count occurrences, including equal child sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call rect)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
variable {L m W : ℕ}

def Site.multiplier : Site → ℝ
  | .perm _ _ _ => 22
  | _ => 1

def clipped (W : ℕ) (F : ℕ → ℕ → ℝ) (i : ℕ × ℕ) : ℝ := F i.1 (min W i.1)

theorem bill_extend (L m W u s v : ℕ) (A : ℝ) (k : Rates) (J b : ℕ)
    (G : Call → ℝ) (F : ℕ → ℕ → ℝ) :
    let z := boundary L (cap m s v) u v
    bill L m W A k J b G F (.extend u s v) =
      bill L m W A k J b G 0 (.extend u s v) + 3*F z (min W z) := by
  simp only [bill,RecursionNodeRows.localCost,RecursionNodeRows.charge,
    RowRecursionPrice.linearCost,RowRecursion.linearPrice,RowRecursion.suffixPrice,Pi.zero_apply]
  ring

theorem bill_perm (L m W r v : ℕ) (inv : Bool) (A : ℝ) (k : Rates) (J b : ℕ)
    (G : Call → ℝ) (F : ℕ → ℕ → ℝ) :
    let z := rect L (cap m r v) r v
    let y := boundary L (cap m r v) r v
    bill L m W A k J b G F (.perm r v inv) =
      bill L m W A k J b G 0 (.perm r v inv) +
        22*(3*F z (min W z) + 3*F y (min W y)) := by
  simp only [bill,RowHalvingScale.cost,RowHalving.charge,RowHalvingScale.endPrice,
    RowRecursion.totalPrice,RowRecursion.suffixPrice,Pi.zero_apply]
  ring

theorem bill_eq (L m W : ℕ) (A : ℝ) (k : Rates) (J b : ℕ) (G : Call → ℝ)
    (F : ℕ → ℕ → ℝ) (q : Site) :
    bill L m W A k J b G F q = bill L m W A k J b G 0 q +
      q.multiplier * ((q.requests L m).map (clipped W F)).sum := by
  cases q with
  | small => simp [bill,Site.requests]
  | leaf => simp [bill,Site.requests]
  | extend u s v =>
    rw [bill_extend]
    simp only [Site.multiplier,Site.requests,RowRecursionPrice.fourier,List.replicate,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,clipped,cap]
    ring
  | perm r v inv =>
    rw [bill_perm]
    cases inv <;>
      simp only [Site.multiplier,Site.requests,if_true,Bool.false_eq_true,if_false,
        List.map_reverse,List.sum_reverse,RowHalvingScale.fourier,List.map_append,
        List.sum_append,List.replicate,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,clipped,cap] <;> ring

theorem bill_site_le (L m W : ℕ) (A : ℝ) (k : Rates) (J b : ℕ) (G : Call → ℝ)
    (F : ℕ → ℕ → ℝ) (q : Site)
    (hf : ∀ i ∈ q.requests L m, 0 ≤ clipped W F i) :
    bill L m W A k J b G F q ≤ bill L m W A k J b G 0 q +
      22 * ((q.requests L m).map (clipped W F)).sum := by
  have hp : 0 ≤ ((q.requests L m).map (clipped W F)).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact hf i hi
  have hm : q.multiplier ≤ 22 := by cases q <;> norm_num [Site.multiplier]
  rw [bill_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm hp)

theorem bill_list_le (L m W : ℕ) (A : ℝ) (k : Rates) (J b : Site → ℕ)
    (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ) (xs : List Site)
    (hf : ∀ i ∈ xs.flatMap (Site.requests L m), 0 ≤ clipped W F i) :
    (xs.map (fun q => bill L m W A k (J q) (b q) (G q) F q)).sum ≤
      (xs.map (fun q => bill L m W A k (J q) (b q) (G q) 0 q)).sum +
        22 * ((xs.flatMap (Site.requests L m)).map (clipped W F)).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    rw [List.flatMap_cons] at hf ⊢
    have hh := ih (fun i hi => hf i (List.mem_append_right _ hi))
    have hq := bill_site_le L m W A k (J q) (b q) (G q) F q
      (fun i hi => hf i (List.mem_append_left _ hi))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_append,
      List.sum_append]
    linarith only [hh,hq]

theorem bill_sum_le (A : ℝ) (k : Rates) (J b : Site → ℕ) (G : Site → Call → ℝ)
    (F : ℕ → ℕ → ℝ) (hf : ∀ i ∈ fourierChildren L m W, 0 ≤ F i.1 i.2) :
    ((program L m W).map (fun q => bill L m W A k (J q) (b q) (G q) F q)).sum ≤
      ((program L m W).map (fun q => bill L m W A k (J q) (b q) (G q) 0 q)).sum +
        22 * ((fourierChildren L m W).map (fun i => F i.1 i.2)).sum := by
  have hh : ∀ i ∈ requestList L m W, 0 ≤ clipped W F i := by
    intro i hi
    have hc : i.1 ∈ capacities L m W := List.mem_map.mpr ⟨i,hi,rfl⟩
    exact hf (i.1,min W i.1) (List.mem_map.mpr ⟨i.1,hc,rfl⟩)
  rw [fourierChildren,capacities,List.map_map,List.map_map]
  exact bill_list_le L m W A k J b G F _ hh

end FourierSchur.RecursionNode

end
end

-- Small Uniform Path TM
section

/-! # Uniform wiring and arithmetic for both tableau checks -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallCycleControl (registers bits wires)
open SmallBatch (digitRoom)
open SmallLayer (before after pathRoom firstRoom goalRoom)

theorem max_fast {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => max (f q) (g q)) := by
  simp only [max_def]
  exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (hf.pair hg)) hg hf

theorem labelBits_fast : Fast labelBits := by
  have he (k : ℕ) : labelBits k = 4*k*SmallValid.bits k := by
    change k*(SmallValid.bits k+SmallValid.bits k)+k*(SmallValid.bits k+SmallValid.bits k) = _
    ring
  rw [funext he]
  exact nprod (nprod (fast_const 4) (fast_id (α:=ℕ))) index_fast

theorem before_fast : Fast before := nplus registers_fast labelBits_fast

theorem pathRoom_fast : Fast pathRoom :=
  nprod (fast_const 4000000000)
    (nplus (fast_id (α:=ℕ)) (npow (nplus index_fast (fast_const 1)) 3))

theorem digitRoom_fast : Fast digitRoom :=
  room_fast (nprod (fast_const 16)
    (nplus (nprod (fast_const 4) bits_small.binary) (fast_const 10))) (fast_const 64)

theorem clearRoom_fast {α : Type} [Data α] {f : α → ℕ} (hf : Fast f) :
    Fast (fun q => 16*(2*f q+2)) :=
  nprod (fast_const 16) (nplus (nprod (fast_const 2) hf) (fast_const 2))

theorem firstAux_fast : Fast firstAux := room_fast digitRoom_fast pathRoom_fast

theorem goalAux_fast : Fast goalAux :=
  room_fast (clearRoom_fast registers_fast) (pathRoom_fast.comp succ_fast)

def testAux (k N : ℕ) := max (firstRoom k N) (goalRoom k N)

theorem testAux_fast {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => testAux (f q) (g q)) := by
  have h := clearRoom_fast hg
  exact max_fast (room_fast (firstAux_fast.comp hf) h) (room_fast (goalAux_fast.comp hf) h)

variable {u : ℕ → ℕ}

def PathMachine (u : ℕ → ℕ) (P : ∀ q, PathTest (u q)) :=
  Uniform parameters (fun q => labelBits (u q)+(1+pathRoom (u q))) P

theorem uniform_firstInner (hu : Fast u) {P : ∀ q, PathTest (u q)} (hp : PathMachine u P) :
    Uniform parameters (fun q => before (u q)+(1+firstAux (u q)))
      (fun q => firstInner (u q) (P q)) := by
  have ht := uniform_reindex uniform_offTest hu
  have hr := registers_fast.comp hu
  exact uniform_conjunction ht hp (fast_const 0) hr hr (labelBits_fast.comp hu)
    (before_fast.comp hu) (firstAux_fast.comp hu)
    (fun q => pair_left _ _) (fun q => le_rfl)
    (fun q => first_scratch (u q)) (fun q => right_space _ _)

theorem uniform_goalInner (hu : Fast u) {P : ∀ q, PathTest (u q+1)}
    (hp : PathMachine (fun q => u q+1) P) :
    Uniform parameters (fun q => wires (u q)+(1+goalAux (u q)))
      (fun q => goalInner (u q) (P q)) := by
  have ht := uniform_reindex uniform_blankTest (bits_small.binary.comp hu)
  have hr := registers_fast.comp hu
  exact uniform_conjunction ht hp (fast_const 0) hr hr (after_fast.comp hu)
    (wires_fast.comp hu) (goalAux_fast.comp hu)
    (fun q => pair_left _ _) (fun q => le_rfl)
    (fun q => goal_scratch (u q)) (fun q => right_space _ _)

end FourierSchur.SmallUniform

end
end

-- Group Pulse Repeat
section

/-! # Algorithm 7.2. Repetition count and duration

The q repetitions at duration t/q can be run under the same length
control. This identity is for the exact, continuous group dynamics,
before the quadrature grid and matrix rounding.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

theorem guardedBlock_add (k l : ℕ) (p : Pulse g r) (b : ℕ) (s t : ℝ) (a : Fin g) :
    guardedBlock k l p b (s+t) a = guardedBlock k l p b s a * guardedBlock k l p b t a := by
  apply LinearIsometryEquiv.ext
  intro x
  have hx : tooLong k l p b a (guardedBlock k l p b t a x) = tooLong k l p b a x := by
    rw [guardedBlock_flag]
    exact (guardedBlock_branches p b t a _).2 ((tooLong_flag k l p b a).idem x)
  change guardedBlock k l p b (s+t) a x = guardedBlock k l p b s a (guardedBlock k l p b t a x)
  rw [guardedBlock_apply,guardedBlock_apply,hx,guardedBlock_apply,add_sub_cancel_right,Flow.add]

theorem guardedBlock_pow (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (q : ℕ) :
    (guardedBlock k l p b t a)^q = guardedBlock k l p b (q*t) a := by
  induction q with
  | zero =>
    apply LinearIsometryEquiv.ext
    intro x
    rw [pow_zero,Nat.cast_zero,zero_mul,guardedBlock_apply,Flow.zero,sub_add_cancel]
    rfl
  | succ q ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,guardedBlock_add]

def repeatedGroups (k l : ℕ) (p : Pulse g r) (b q : ℕ) (t : ℝ) :
    W k l g r ≃ₗᵢ[ℂ] W k l g r :=
  groupProduct (fun a => (guardedBlock k l p b (t/q) a)^q) univ.toList

theorem repeatedGroups_eq (k l : ℕ) (p : Pulse g r) (b : ℕ) {q : ℕ} (hq : 0 < q) (t : ℝ) :
    repeatedGroups k l p b q t = groupedPulse k l p b t := by
  have he : (q:ℝ) * (t/q) = t := mul_div_cancel₀ t (by positivity)
  simp only [repeatedGroups,guardedBlock_pow,he,groupedPulse]

theorem repeatedGroups_error (p : Pulse g r) (b : ℕ) {q : ℕ} (hq : 0 < q) (t : ℝ)
    (x : W k l g r) :
    ‖repeatedGroups k l p b q t x - (p.groupH k l).U t x‖ ≤ 2 * ‖overflow k l p b x‖ := by
  rw [repeatedGroups_eq k l p b hq]
  exact groupedPulse_error p b t x

end FourierSchur.HaarTail

end
end

-- Digital Pulse Bank
section

/-! # A circuit writing the pulse coefficient from zero
The circuit has one addressed gate per bit, including zero bits. The
result is the little-endian word used in the modular multipliers.
-/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open Model Model.Generation BinaryQFT Toffoli SmallEraseTM
open A2TM EffectiveLibraryBits EffectiveLibraryBinary
open scoped Classical
variable {n p : ℕ}

def flipBit (b : Bool) : UnitaryOn 1 :=
  if b then Flip.bitFlip else LinearIsometryEquiv.refl ℂ _

def writeBit (i : Fin n) (b : Bool) : Gate n :=
  localGate (oneWire i) (.inl rfl) (flipBit b)

def bank (n z : ℕ) : Circuit n := (List.finRange n).map (fun i => writeBit i (z.testBit i.val))

theorem bank_length (n z : ℕ) : (bank n z).length = n := by simp [bank]

theorem bit_basis (i : Fin n) (b : Bool) (v : Bits n) :
    (writeBit i b).act (basis v) = basis (if b then flipAt i v else v) := by
  cases b
  · apply PiLp.ext
    intro x
    rw [writeBit,localGate_apply]
    exact slice_self _ _ _
  · have he := split_flip (localLayout (oneWire i)) 0 v
    rw [layout_active] at he
    exact extend_perm (localLayout (oneWire i)) (flipPerm 0) v (flipAt i v) he

theorem bank_list (z : ℕ) (l : List (Fin n)) (h : l.Nodup) (v : Bits n) :
    run (l.map (fun i => writeBit i (z.testBit i.val))) (basis v) =
      basis (fun i => if i ∈ l then v i ^^ z.testBit i.val else v i) := by
  induction l generalizing v with
  | nil => simp [run]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons,run]
    change run _ ((writeBit a (z.testBit a.val)).act (basis v)) = _
    rw [bit_basis,ih hl]
    apply congrArg basis
    funext i
    by_cases hi : i = a
    · subst i
      cases he : z.testBit a.val <;> simp [ha,flip_same]
    · cases he : z.testBit a.val <;> simp [hi,flip_other]

theorem bank_run (n z : ℕ) :
    run (bank n z) (NandCompiler.ket (NandCompiler.zeros n)) =
      NandCompiler.ket (BitCircuit.code (BitVec.ofNat n z)) := by
  change run (bank n z) (basis (NandCompiler.zeros n)) = basis _
  rw [bank,bank_list _ _ (List.nodup_finRange _)]
  apply congrArg basis
  funext i
  change _ = (BitVec.ofNat n z).getLsbD i.val
  rw [BitVec.getLsbD_ofNat]
  simp [NandCompiler.zeros,i.isLt]

theorem bank_unrun (n z : ℕ) :
    run (dagger (bank n z)) (NandCompiler.ket (BitCircuit.code (BitVec.ofNat n z))) =
      NandCompiler.ket (NandCompiler.zeros n) := by
  rw [← bank_run,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem bit_printer (b : Bool) :
    ∃ A : Ix → Numerators 1, Fast A ∧ ∀ i, Accurate (flipBit b) (A i) i.val := by
  apply matrix_printer (fun _ => flipBit b) (Small.of_fast (fast_id (α:=Ix)))
  intro x y
  have h₀ := @printable_exact Ix _ _ Exact.zero
  have h₁ := @printable_exact Ix _ _ Exact.one
  have he : entry 1 (flipBit false) x y = if x=y then 1 else 0 := basis_at y x
  cases b <;> simp only [he,show flipBit true = Flip.bitFlip by rfl,Flip.flip_entry]
  all_goals split <;> simp only [Complex.zero_re,Complex.one_re,Complex.zero_im,Complex.one_im]
  all_goals first | exact ⟨h₁,h₀⟩ | exact ⟨h₀,h₀⟩

theorem bit_record (i : Fin n) (b : Bool) (A : Numerators 1) (h : Accurate (flipBit b) A p) :
    Describes p (writeBit i b) (recordOne i.val A) := by
  have hw : TMParse.wire (writeBit i b) 0 = i.val := by
    change (localLayout (oneWire i) (.inl 0)).val = i.val
    rw [layout_active]
    rfl
  refine ⟨A,h,?_⟩
  rw [TMMatrix.record_eq (writeBit i b) A,(TMParse.one_heading (writeBit i b) rfl).1,hw]
  rfl

theorem fast_bit {α : Type} [Data α] {x i : α → ℕ} (hx : Fast x) (hi : Small i) :
    Fast (fun a => (x a).testBit (i a)) := by
  have hd := TMDiv.nat_div.comp (hx.pair (A2TMSqrt.power hi))
  have h := nat_eq.comp ((TMDiv.nat_mod.comp (hd.pair (fast_const 2))).pair (fast_const 1))
  simpa only [Nat.testBit_eq_decide_div_mod_eq] using h

def bankTape (T : Bool → Ix → Numerators 1) (n z p : ℕ) :=
  (List.range n).flatMap (fun i => recordOne i (T (z.testBit i) ⟨p⟩))

theorem bank_stream (T : Bool → Ix → Numerators 1)
    (h : ∀ b j, Accurate (flipBit b) (T b j) j.val) (n z p : ℕ) :
    Stream p (bank n z) (bankTape T n z p) := by
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [bank,bankTape,← e,List.flatMap_map]
  generalize List.finRange n = l
  induction l with
  | nil => exact Stream.empty _ _
  | cons i l ih =>
    rw [List.map_cons,List.flatMap_cons]
    exact Stream.cons (bit_record _ _ _ (h _ ⟨p⟩)) ih

theorem bank_fast {α : Type} [Data α] {w z p : α → ℕ}
    (T : Bool → Ix → Numerators 1) (ht : ∀ b, Fast (T b))
    (hw : Small w) (hz : Fast z) (hp : Small p) :
    Fast (fun x => bankTape T (w x) (z x) (p x)) := by
  apply fast_range hw (fun x i => recordOne i (T ((z x).testBit i) ⟨p x⟩))
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  have hb := fast_bit (hz.comp h.fst) hi
  have ht' (b : Bool) := (ht b).comp (show Fast (fun x : α × Ix => Ix.mk (p x.1)) from hp.comp h.fst)
  have he (a : Bool) (j : Ix) : T a j = if a then T true j else T false j := by cases a <;> rfl
  have hn := hb.branch (ht' true) (ht' false)
  exact fast_recordOne hi.binary (by simpa only [← he] using hn)

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Digital Pulse Flagged Frame
section

/-! # Algorithm 7.2. Using the clean group circuit under the retained capacity flag -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
variable {r b q τ : ℕ} {A c L P δ : ℝ}

theorem plain_from_group (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) (he : (b:ℝ) ≤ Real.exp (c*L))
    (hq' : (q:ℝ) ≤ Real.exp (c*L))
    (h : let d := digits A c L
         RoutedBoth (fun x : Group (2*r) b q (loss r q (2*d) d) => x.src hb (work d+τ))
           (fun x => x.dst hb (work d+τ)) (q*P) δ) :
    RoutedBoth (fun x : Frame g r b q (2*digits A c L) τ => x.src hr hb)
      (fun x => x.dst hr hb) (Price r b q (digits A c L) τ P) δ := by
  let d := digits A c L
  obtain ⟨hd,hm,_⟩ := bits_control hA hc hL
  have hq'' : q ≤ 2^d := by exact_mod_cast hq'.trans hm
  have hr'' : r ≤ 2^d :=
    (by omega : r ≤ b).trans (by exact_mod_cast he.trans hm)
  obtain ⟨Z,_,hz⟩ := uniform_gain
  have hg := hz r q d hr' hq hr'' hq''
  exact cleaned (f:=work d) (τ:=τ) g hr hr' hb hq (by omega) hg h

theorem explicit_plain {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b q τ : ℕ) (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      RoutedBoth (fun x : Frame g r b q (2*digits A c L) τ => x.src hr hb)
        (fun x => x.dst hr hb) (Price r b q (digits A c L) τ
          (directCharge F B s E b σ A c L)) (Real.exp (-A*L)) := by
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_cost hσ (by linarith : 0 < A+c+2) (by linarith : 0 < c)
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro g r b q τ L hr hb hr' hq hL hL' he hq' ht
  let _ : NeZero r := ⟨hr'.ne'⟩
  have hm := loss_bound hA hc hL (by linarith) hr hb he hq'
  apply plain_from_group g hr hr' hb hq hA hc hL he hq'
  have hd : precision A c L ≤ work (digits A c L) + τ := by
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hu : precision A c L ≤ digits A c L :=
      Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ L)) hp.le)
    unfold work
    omega
  obtain ⟨hm',herr⟩ := precision_bound hA hL hb hq he hq' (loss_nonneg _ _ _ _) hm hd
  obtain ⟨N,hx,hy,d,hd',hstep⟩ := h (2*r) b q _ L _ hb hq hL he
    (work_bound hA hc hL hL' ht) hm'
  exact ⟨N,hx,hy,d,hd',fun x => ⟨(hstep x).1.trans herr,(hstep x).2.trans herr⟩⟩

theorem flagged_frame {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q τ : ℕ) (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      RoutedBoth (guarded K (fun x : Frame g r b q (2*digits A c L) τ => x.k)
          (fun x => x.src hr hb))
        (guarded K (fun x => x.k) (fun x => x.dst hr hb))
        (guardedCost (K+b^2) (Price r b q (digits A c L) τ
          (directCharge F B s E b σ A c L))) (Real.exp (-A*L)) := by
  obtain ⟨F,B,s,E,hF,hB,h⟩ := explicit_plain hσ hA hc
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K g r b q τ L hr hb hr' hq hL hL' he hq' ht
  exact guarded_use K _ _ _ (Real.exp_pos _).le
    (h g r b q τ L hr hb hr' hq hL hL' he hq' ht)

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Graph
section

/-! # Basis change on the graph domain and on actual pulse prefixes -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open Finset UniformSpace
set_option synthInstance.maxSize 900
set_option maxHeartbeats 1200000

theorem graph_sum_error {E B C I : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (F : Family E) (S T : E →ₗᵢ[ℂ] B) (A : B →L[ℂ] C) (U : C ≃ₗᵢ[ℂ] C)
    (P Q : I → F.poly) (a : ℝ)
    (hb : ∀ x : E, ‖U (A (S x)) - A (T x)‖ ≤ ∑ i, a * (‖x‖ + ‖(P i).val x‖ + ‖(Q i).val x‖))
    (v : F.V) :
    ‖U (A (seen F S v)) - A (seen F T v)‖ ≤
      ∑ i, a * (‖v‖ + ‖F.lift (P i) v‖ + ‖F.lift (Q i) v‖) := by
  have h := Family.on_graph (F.graph_coords v)
    (P:=fun w => ‖U (A (image S (w 1))) - A (image T (w 1))‖ ≤
      ∑ i, a * (‖w 1‖ + ‖w (P i)‖ + ‖w (Q i)‖))
    (isClosed_le ((U.continuous.comp (A.continuous.comp ((continuous_image S).comp
      (continuous_apply _)))).sub (A.continuous.comp ((continuous_image T).comp
      (continuous_apply _)))).norm (continuous_finsetSum _ (fun i _ => by fun_prop)))
    (fun x => by
      simp only [F.jet_one,F.jet_apply,image_coe,Completion.norm_coe]
      exact hb x)
  simp only [F.coords_one,← F.lift_coe] at h
  exact h

theorem projected_error {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (F : Family (Domain V g r)) (P : Bool → Axis g r → F.poly)
    (hP : ∀ b m, (P b m).val = fockMap V g r (Q b m)) (v : F.V) :
    let A := boxE (Axis g r) N V
    let T := fun q => seen F (measureBasis (H:=V) (g:=g) (r:=r) q)
    ‖gridDFTList N V ms (A (T false v)) - A (T true v)‖ ≤
      ∑ m : Axis g r, 12 * Grid.spacing N * (‖v‖ +
        ‖F.lift (P false m) v‖ + ‖F.lift (P true m) v‖) :=
  graph_sum_error (E:=Domain V g r) (B:=Waves V g r)
    (C:=SamplesOn (Axis g r) N V) (I:=Axis g r) F
    (measureBasis (H:=V) (g:=g) (r:=r) false)
    (measureBasis (H:=V) (g:=g) (r:=r) true)
    (boxE (Axis g r) N V) (gridDFTList N V ms)
    (P false) (P true) (12 * Grid.spacing N)
    (fun x => by simp only [hP]; exact core_error N hN hn ms hd hu x) v

abbrev Digital (N k l g r : ℕ) := SamplesOn (Axis g r) N (States k l g r)

variable {N : ℕ} [NeZero N]

def encodeBasis (N k l g r : ℕ) [NeZero N] (q : Bool) :
    W k l g r →ₗ[ℂ] Digital N k l g r :=
  (boxE (Axis g r) N (States k l g r)).toLinearMap.comp (basisMap k l g r q).toLinearMap

theorem encodeBasis_norm (N : ℕ) [NeZero N] (q : Bool) (v : W k l g r) :
    ‖encodeBasis N k l g r q v‖ ≤ ‖v‖ :=
  (box_bound (M:=Axis g r) (V:=States k l g r) N (basisMap k l g r q v)).trans_eq ((basisMap k l g r q).norm_map v)

theorem graph_error (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ) (v : W k l g r) :
    ‖gridDFTList N (States k l g r) ms (encodeBasis N k l g r false v) - encodeBasis N k l g r true v‖ ≤
      ∑ m : Axis g r, 12 * Grid.spacing N * (‖v‖ +
        ‖qPhysical k l false m v‖ + ‖qPhysical k l true m v‖) :=
  projected_error (V:=States k l g r) N hN hn ms hd hu (family k l g r)
    (qPoly k l) (fun _ _ => rfl) v

def basisLoss (N g r h : ℕ) (T : ℝ) :=
  (Fintype.card (Axis g r):ℝ) * (12 * Grid.spacing N * (1 + 2 * spread g r h T))

theorem basisLoss_nonneg (N g r h : ℕ) (hT : 0 ≤ T) : 0 ≤ basisLoss N g r h T := by
  unfold basisLoss spread Grid.spacing
  positivity

theorem actual_error [NeZero g] [NeZero r] (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (ψ : States k l g r) :
    let v := run p t ((family k l g r).incl (initial g r ψ)) h
    ‖gridDFTList N (States k l g r) ms (encodeBasis N k l g r false v) - encodeBasis N k l g r true v‖ ≤
      basisLoss N g r h T * ‖ψ‖ := by
  intro v
  refine (graph_error N hN hn ms hd hu v).trans ?_
  have he : ‖v‖ = ‖ψ‖ := by unfold v; rw [run_norm,LinearIsometry.norm_map,initial_norm]
  rw [basisLoss,mul_assoc,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro m _
  rw [mul_assoc (12 * Grid.spacing N),he]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) (Grid.spacing_pos N).le)
  exact (add_le_add (add_le_add le_rfl (actual_component p t hk hl ha hT ht ψ false m))
    (actual_component p t hk hl ha hT ht ψ true m)).trans_eq (by ring)

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Exponential
section

/-! # Intertwining exact continuous-time evolutions between two Hilbert spaces -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarTrace NormedSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F]

theorem exp_intertwine (P : E →L[ℂ] F) (B : Op E) (C : Op F) (h : ∀ x, C (P x) = P (B x))
    (x : E) : exp C (P x) = P (exp B x) := by
  let e := (ContinuousLinearMap.apply ℂ E x : Op E →L[ℂ] E)
  let f := (ContinuousLinearMap.apply ℂ F (P x) : Op F →L[ℂ] F)
  have he := (exp_series_hasSum_exp' (𝕂:=ℂ) B).map (P.comp e) (P.comp e).continuous
  have hf := (exp_series_hasSum_exp' (𝕂:=ℂ) C).map f f.continuous
  have hp (n : ℕ) : (C^n) (P x) = P ((B^n) x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,h]
  have heq (n : ℕ) : f (((n.factorial:ℂ)⁻¹) • C^n) =
      (P.comp e) (((n.factorial:ℂ)⁻¹) • B^n) := by
    rw [map_smul,map_smul]
    exact congrArg ((n.factorial:ℂ)⁻¹ • ·) (hp n)
  change f (exp C) = (P.comp e) (exp B)
  exact hf.unique (by simpa only [Function.comp_def,heq] using he)

theorem evolution_intertwine (P : E →L[ℂ] F) (B : Op E) (C : Op F) (h : ∀ x, C (P x) = P (B x))
    (D s x : ℝ) (hs : 0 < s) (v : E) :
    QueryPrecision.evolution C s (x*s/D) (P v) = P (QueryPrecision.evolution B D x v) := by
  have ht : -(x*s/D)/s = -x/D := by
    rw [neg_div,neg_div,div_right_comm (x*s) D s,mul_div_cancel_right₀ _ hs.ne']
  rw [QueryPrecision.evolution,QueryPrecision.evolution,ht,
    ModeDecomposition.rotation,ModeDecomposition.rotation]
  exact exp_intertwine P _ _ (fun z => by rw [_root_.smul_apply,_root_.smul_apply,h,map_smul]) v

theorem duration {D s x : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (hx : |x| ≤ 1) :
    |x*s/D| ≤ s/D := by
  rw [abs_div,abs_mul,abs_of_nonneg hD,abs_of_nonneg hs]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hs hx) hD

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Parity
section

/-! # Parity of letters of the first word outside the original alphabet

This is the actual tensor power of a diagonal unitary, acting on the
width-restricted space, with no action on the second word. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir HighestWeight HaarPair HaarTrace Finset
open scoped Classical Matrix
variable {k l j d w s : ℕ}

def sign (e : Fin j ↪ Fin d) (a : Fin d) : ℂ :=
  if a ∈ Set.range e then 1 else -1

theorem sign_at (e : Fin j ↪ Fin d) (a : Fin j) : sign e (e a) = 1 :=
  if_pos ⟨a,rfl⟩

theorem sign_out (e : Fin j ↪ Fin d) (a : Fin d) (h : a ∉ Set.range e) :
    sign e a = -1 := if_neg h

theorem sign_star (e : Fin j ↪ Fin d) (a : Fin d) : star (sign e a) = sign e a := by
  unfold sign
  split <;> simp

theorem sign_self (e : Fin j ↪ Fin d) (a : Fin d) : sign e a * sign e a = 1 := by
  unfold sign
  split <;> simp

theorem diagonal_self (e : Fin j ↪ Fin d) :
    (Matrix.diagonal (sign e))ᴴ = Matrix.diagonal (sign e) := by
  ext i b
  by_cases h : i = b
  · simp [h,sign_star]
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem diagonal_sq (e : Fin j ↪ Fin d) :
    Matrix.diagonal (sign e) * Matrix.diagonal (sign e) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  simp only [sign_self,Matrix.diagonal_one]

def parity (k l w : ℕ) (e : Fin j ↪ Fin d) : Op (Space k l d w) :=
  paired (Matrix.diagonal (sign e)) 1

theorem right_one (x : Space k l d w) : R 1 x = x := by
  apply Subtype.ext
  ext ⟨a,b⟩
  change vec l d (changeWord l 1 (second a x.val)) b = _
  rw [read_change,tensor_one,read_second]

theorem parity_read (e : Fin j ↪ Fin d) (x : Space k l d w) (a : Word k d) (b : Word l d) :
    (parity k l w e x).val (a,b) = (∏ t, sign e (a t)) * x.val (a,b) := by
  rw [parity,paired,mul_apply_eq_comp,right_one]
  change vec k d (changeWord k (Matrix.diagonal (sign e)) (first b x.val)) a = _
  rw [read_change,tensor_eq,powerMatrix_diagonal,Matrix.toLin'_apply,
    Matrix.mulVec_diagonal,read_first]

theorem parity_count (e : Fin j ↪ Fin d) (x : Space k l d w) (a : Word k d) (b : Word l d) :
    (parity k l w e x).val (a,b) =
      (-1 : ℂ) ^ (univ.filter fun t => a t ∉ Set.range e).card * x.val (a,b) := by
  rw [parity_read,← prod_const,prod_filter]
  congr 1
  apply prod_congr rfl
  intro t _
  by_cases h : a t ∈ Set.range e <;> simp [sign,h]

theorem parity_squared (e : Fin j ↪ Fin d) (x : Space k l d w) :
    parity k l w e (parity k l w e x) = x := by
  apply Subtype.ext
  ext ⟨a,b⟩
  rw [parity_read,parity_read,← mul_assoc,← prod_mul_distrib]
  simp [sign_self]

theorem parity_inner (e : Fin j ↪ Fin d) (x y : Space k l d w) :
    inner ℂ (parity k l w e x) (parity k l w e y) = inner ℂ x y := by
  apply paired_inner
  · rw [diagonal_self,diagonal_sq]
  · simp

theorem parity_star (k l w : ℕ) (e : Fin j ↪ Fin d) :
    star (parity k l w e) = parity k l w e := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change inner ℂ (ContinuousLinearMap.adjoint _ x) y = _
  rw [ContinuousLinearMap.adjoint_inner_left,← parity_inner e x (parity k l w e y),parity_squared]

theorem parity_unitary (k l w : ℕ) (e : Fin j ↪ Fin d) :
    parity k l w e ∈ unitary (Op (Space k l d w)) := by
  have he : parity k l w e * parity k l w e = 1 :=
    ContinuousLinearMap.ext fun x => parity_squared e x
  exact ⟨by rw [parity_star,he],by rw [parity_star,he]⟩

theorem parity_pad (e : Fin j ↪ Fin d) (hw : w ≤ s) (x : Space k l j w) :
    parity k l s e (pad k l e hw x) = pad k l e hw x := by
  apply Subtype.ext
  ext ⟨a,b⟩
  rw [parity_read]
  change (∏ t, sign e (a t)) * padJoint k l e x.val (a,b) = padJoint k l e x.val (a,b)
  by_cases h : (a,b) ∈ Set.range (pairWords k l e)
  · obtain ⟨⟨u,v⟩,he⟩ := h
    have ha : a = word k e u := (congrArg Prod.fst he).symm
    have hp : (∏ t, sign e (a t)) = 1 := by
      rw [ha]
      exact prod_eq_one fun t _ => sign_at e (u t)
    rw [hp,one_mul]
  · rw [padJoint_out e x.val _ h,mul_zero]

theorem parity_left (e : Fin j ↪ Fin d) (i b : Fin d) (x : Space k l d w) :
    leftOp i b (parity k l w e x) =
      (sign e i * sign e b) • parity k l w e (leftOp i b x) := by
  have h : Matrix.diagonal (sign e) * (Matrix.diagonal (sign e))ᴴ = 1 := by
    rw [diagonal_self,diagonal_sq]
  rw [parity,left_move _ _ h,diagonal_self]
  simp [Matrix.diagonal_apply,ite_mul,mul_ite,ite_smul]

theorem parity_right (e : Fin j ↪ Fin d) (i b : Fin d) (x : Space k l d w) :
    rightOp i b (parity k l w e x) = parity k l w e (rightOp i b x) := by
  rw [parity,right_move _ _ (by simp)]
  simp [Matrix.one_apply,mul_ite,ite_smul]

end FourierSchur.OriginalAlphabet

end
end

-- Exterior Power Wire Route
section

/-! Exact routing between the signed complement layout and the two plain
words consumed by a swap call. Both the template data and all padding
letters are erased. The translations extend linearly to entangled inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ExteriorPowerWire.Route
open Tableaux BitCircuit RoutingCircuit GateBounds NandCompiler OriginalAlphabet
variable {X A : Type} [Encoding A] {l n j b r : ℕ}

abbrev Pair (l n d : ℕ) := Word l d × Word n d
abbrev Aux (l r : ℕ) := Word l (r+r) × HodgeMiddle.Side (capacity r) (r+r) r

def packet (x : Pair l (r*r) (r+r)) : Aux l r :=
  (x.1,(frame r).C,CosetPad.pad (k:=r*r) (frame r).hn x.2)

def inclusion (h : j ≤ b) : Fin j ↪ Fin b := ⟨Fin.castLE h,Fin.castLE_injective h⟩
def expand (h : j ≤ b) (x : Pair l n j) := pairWords l n (inclusion h) x

def fee (s : ℕ) := 7 * bits s + 9
def writeFee (r : ℕ) := 2 + capacity r * fee ((r+r)+capacity r)
def readFee (r : ℕ) := r*r * fee ((r+r)+capacity r)

theorem lift_letter (h : j ≤ b) {a : X → A} {x : X → Fin j} (hx : From a x 0) :
    From a (fun i => Fin.castLE h (x i)) (fee b) :=
  (hx.map (SchurTrim.widen h)).weaken (by unfold fee; omega)

theorem read_letter (hj : 0 < j) (h : j ≤ b) {a : X → A} {x : X → Fin j}
    (hx : From a (fun i => Fin.castLE h (x i)) 0) : From a x (fee b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  cases d with
  | zero => exact hx.weaken (Nat.zero_le _)
  | succ d =>
    let : NeZero j := ⟨hj.ne'⟩
    have hk := hx.map (SchurTrim.clip_cost (d:=j) (n:=d+1))
    have he : (fun i => SchurTrim.clip j (d+1) (Fin.castLE h (x i))) = x := by
      funext i
      rw [SchurTrim.clip,dif_pos (show (Fin.castLE h (x i)).val < j from (x i).isLt)]
      rfl
    rw [he] at hk
    exact hk.weaken (by unfold fee; omega)

theorem pack_from (l r : ℕ) :
    From (id : Pair l (r*r) (r+r) → _) packet (writeFee r) := by
  have hi := From.self (id : Pair l (r*r) (r+r) → _)
  have hx : From (id : Pair l (r*r) (r+r) → _)
      (fun x => CosetPad.pad (k:=r*r) (frame r).hn x.2) (capacity r * fee ((r+r)+capacity r)) := by
    apply From.tab
    intro k
    unfold CosetPad.pad
    by_cases hk : k.val < r*r
    · simp only [dif_pos hk]
      exact lift_letter (Nat.le_add_right _ _) (hi.snd.get ⟨k.val,hk⟩)
    · simp only [dif_neg hk]
      exact (SchurTrim.constant _ _).weaken (by unfold fee; omega)
  exact (hi.fst.pair ((SchurTrim.constant _ (frame r).C).pair hx)).weaken (by unfold writeFee; omega)

theorem unpack_from (l : ℕ) (hr : 0 < r) :
    From packet (id : Pair l (r*r) (r+r) → _) (readFee r) := by
  have hi := From.self (@packet l r)
  have hz : From (@packet l r) (fun x => x.2) (readFee r) := by
    apply From.tab
    intro k
    apply read_letter (by omega) (Nat.le_add_right (r+r) (capacity r))
    have h := hi.snd.snd.get (Fin.castLE (frame r).hn k)
    have he (x : Pair l (r*r) (r+r)) :
        (packet x).2.2 (Fin.castLE (frame r).hn k) =
          Fin.castLE (Nat.le_add_right (r+r) (capacity r)) (x.2 k) := by
      apply Fin.ext
      exact CosetPad.pad_at (frame r).hn x.2 k
    simp only [he] at h
    exact h
  exact (hi.fst.pair hz).weaken (by omega)

theorem wide_from (l n : ℕ) (h : j ≤ b) :
    From (id : Pair l n j → _) (expand h) ((l+n)*fee b) := by
  have hi := From.self (id : Pair l n j → _)
  have hx : From (id : Pair l n j → _) (fun x => (expand h x).1) (l*fee b) :=
    From.tab fun k => lift_letter h (hi.fst.get k)
  have hy : From (id : Pair l n j → _) (fun x => (expand h x).2) (n*fee b) :=
    From.tab fun k => lift_letter h (hi.snd.get k)
  rw [add_mul]
  exact hx.pair hy

theorem narrow_from (l n : ℕ) (hj : 0 < j) (h : j ≤ b) :
    From (expand h) (id : Pair l n j → _) ((l+n)*fee b) := by
  let a := expand (l:=l) (n:=n) h
  have hi := From.self a
  have hx : From a (fun x => x.1) (l*fee b) :=
    From.tab fun k => read_letter hj h (hi.fst.get k)
  have hy : From a (fun x => x.2) (n*fee b) :=
    From.tab fun k => read_letter hj h (hi.snd.get k)
  rw [add_mul]
  exact hx.pair hy

def charge (l r b : ℕ) :=
  192*(readFee r + writeFee r)+3*(BitCircuit.width (Aux l r)+BitCircuit.width (Pair l (r*r) (r+r))) +
  (192*((l+r*r)*fee b+(l+r*r)*fee b)+
    3*(BitCircuit.width (Pair l (r*r) (r+r))+BitCircuit.width (Pair l (r*r) b)))

theorem wires (l : ℕ) (hr : 0 < r) (h : r+r ≤ b) :
    Reach (fun x : Pair l (r*r) (r+r) => ket (code (packet x)))
      (fun x => ket (code (expand h x))) (charge l r b) :=
  (Reach.of_from (unpack_from l hr) (pack_from l r)).trans
    (Reach.of_from (wide_from l _ h) (narrow_from l _ (by omega) h))

end FourierSchur.ExteriorPowerWire.Route

namespace FourierSchur.ExteriorPowerWire.Route
open Tableaux HaarPair BitCircuit OriginalAlphabet HodgeLift GridFlagAux ShuffleLift
open NandCompiler (ket)
variable {l n j b r : ℕ}

def raw (v : Joint l n j) := ∑ x, v x • ket (code x)

def physical (v : Joint l (r*r) (r+r)) :=
  joinState (fun x : Word l (r+r) => code x) (fun x => encode r (fun z => v (x,z)))

theorem packed (v : Joint l (r*r) (r+r)) :
    physical v = ∑ x, v x • ket (code (packet x)) := by
  rw [Fintype.sum_prod_type]
  simp only [physical,joinState,encode,basis,map_sum,map_smul,slot_ket,pack_turn,
    packet,code_pair]
  rfl

theorem expanded (h : j ≤ b) (v : Joint l n j) :
    raw (padJoint l n (inclusion h) v) = ∑ x, v x • ket (code (expand h x)) := by
  symm
  unfold raw
  refine Fintype.sum_of_injective _ (pairWords l n (inclusion h)).injective _ _ ?_ ?_
  · intro x hx
    rw [padJoint_out _ _ _ hx,zero_smul]
  · rintro ⟨x,y⟩
    change _ = padJoint l n (inclusion h) v
      (word l (inclusion h) x,word n (inclusion h) y) • _
    rw [padJoint_read]
    rfl

theorem route (l : ℕ) (hr : 0 < r) (h : r+r ≤ b) :
    Reach (physical (l:=l) (r:=r)) (fun v => raw (padJoint l (r*r) (inclusion h) v))
      (charge l r b) := by
  have H := exact_mix (wires l hr h) (fun v : Joint l (r*r) (r+r) => fun x => v x)
  have he : physical (l:=l) (r:=r) =
      fun v : Joint l (r*r) (r+r) => ∑ x, v x • ket (code (packet x)) := funext packed
  rw [he]
  simp only [expanded]
  exact H

theorem norm_raw (v : Joint l n j) : ‖raw v‖ = ‖v‖ :=
  norm_basis (fun x : Pair l n j => code x) Encoding.inj (fun x => v x)

end FourierSchur.ExteriorPowerWire.Route

namespace FourierSchur.ExteriorPowerWire.Route
open Tableaux BitCircuit RoutingCircuit GateBounds

theorem charge_bound {r b : ℕ} (hr : 0 < r) (hb : r+r ≤ b) (l : ℕ) :
    charge l r b ≤ 10000*((l+capacity r+1)*(bits (b+capacity r)+1)) := by
  let P := l+capacity r+1
  let A := bits (b+capacity r)+1
  have hc : r*r ≤ capacity r := Nat.le_add_right _ _
  have hu {t : ℕ} (ht : t ≤ b+capacity r) : bits t ≤ A :=
    (Nat.clog_mono_right 2 ht).trans (Nat.le_succ _)
  have hw (i t : ℕ) (hi : i ≤ P) (ht : t ≤ b+capacity r) : i*bits t ≤ P*A :=
    Nat.mul_le_mul hi (hu ht)
  have hf (i t : ℕ) (hi : i ≤ P) (ht : t ≤ b+capacity r) : i*fee t ≤ 9*(P*A) := by
    rw [Nat.mul_left_comm 9]
    have h : bits t ≤ bits (b+capacity r) := Nat.clog_mono_right 2 ht
    exact Nat.mul_le_mul hi (by unfold fee A; omega)
  have hw₁ := hw l (r+r) (by unfold P; omega) (by omega)
  have hw₂ := hw (r*r) (r+r) (by unfold P; omega) (by omega)
  have hw₃ := hw (capacity r) (r+capacity r) (by unfold P; omega) (by omega)
  have hw₄ := hw (capacity r) ((r+r)+capacity r) (by unfold P; omega) (by omega)
  have hw₅ := hw l b (by unfold P; omega) (by omega)
  have hw₆ := hw (r*r) b (by unfold P; omega) (by omega)
  have hw₇ := hw 1 (capacity r+1) (by unfold P; omega) (by omega)
  rw [one_mul] at hw₇
  have hf₁ := hf (r*r) ((r+r)+capacity r) (by unfold P; omega) (by omega)
  have hf₂ := hf (capacity r) ((r+r)+capacity r) (by unfold P; omega) (by omega)
  have hf₃ := hf (l+r*r) b (by unfold P; omega) (by omega)
  have hp : 0 < P*A := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hw' (t : ℕ) : BitCircuit.width (Fin t) = bits t := rfl
  change charge l r b ≤ 10000*(P*A)
  simp only [charge,writeFee,readFee,Aux,Pair,HodgeMiddle.Side,HodgeCode.Control,Word,
    width_product,width_function,Fintype.card_fin,hw']
  omega

end FourierSchur.ExteriorPowerWire.Route

end
end

-- Schedule Pulse
section

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse HaarExpand HaarDynamics Fock FockCoupling Collective Finset
open scoped Matrix
variable {k l g r : ℕ}

theorem pull_P (R : Type) [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
    (hg : ∃ b : ℕ, g = 2^b) (d w a m c : Bool) (X : FockBasis.Full R g r)
    (i j : FockBasis.Alphabet g r) :
    let U := (chosen r hg d (w,a,m,c)).change.val
    FockBasis.change (fockM R g r a) X i j =
      ∑ x, ∑ y, (star (U (full g r x) (full g r i)) * U (full g r y) (full g r j)) • X x y := by
  rw [FockBasis.change,Matrix.mul_assoc,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_apply,chosen_M R hg d w a m c,chosen_M R hg d w a m c,
    ← algebraMap_star_comm,← Algebra.commutes _ (X x y),← mul_assoc,← map_mul,Algebra.smul_def]

theorem merge_pullback (hg : ∃ b : ℕ, g = 2^b) (d w a m c : Bool)
    (i j : FockBasis.Alphabet g r) (u : Pulse.D k l g r) :
    let p := chosen r hg d (w,a,m,c)
    merge k l g r (pullback p.change (p.Z k l) (full g r i) (full g r j) u) =
      act (FockBasis.change (fockM _ g r a) (FockBasis.phase p.phase
        (FockPhysical.oscillatorBlock (Sites k l) g r a m)) i j) (merge k l g r u) := by
  dsimp only
  rw [pullback,pull_P _ hg d w a m c]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,act_sum,act_smul]
  rw [← Equiv.sum_comp (full g r)]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (full g r)]
  refine sum_congr rfl fun y _ => ?_
  rw [merge_Z]
  rfl

theorem merge_pulse (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (i : PulseChoice)
    (u : Pulse.D k l g r) :
    merge k l g r ((-Complex.I) • (chosen r hg d i).H k l u) =
      act (fields g r (sitesL k l) (sitesR k l) d i) (merge k l g r u) := by
  rcases i with ⟨w,a,m,c⟩
  rw [map_smul,fields,act_smul]
  apply congrArg (fun x => (-Complex.I) • x)
  rw [Pulse.H,FockPhysical.H]
  simp only [J,LinearMap.sum_apply,Module.End.mul_apply,map_sum,act_sum,act_mul]
  rw [← Equiv.sum_comp (full g r)]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (full g r)]
  refine sum_congr rfl fun y _ => ?_
  change merge k l g r (HaarExpand.base k l g r d w (full g r x) (full g r y) _) = _
  rw [merge_base,merge_pullback]
  rfl
end FourierSchur.PaddedPhysical

end
end
