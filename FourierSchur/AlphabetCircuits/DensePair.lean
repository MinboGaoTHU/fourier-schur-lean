import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Interactions.PhaseLogCalls
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.Hecke.InitialState
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.RowOperations.LastRow

-- Original Alphabet Dense Pair
section

/-! # A fixed inverse-closed family in SU(4)

Each ordinary ray gate has determinant exp(4 i t). Multiplication by
exp(-i t) normalizes its determinant, with no root extraction. Any
special unitary is a commutator. The factors can be approximated by
ordinary ray words and both correcting phases then cancel.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open DenseLibrary Matrix Model SpecialLibrary
open scoped Matrix.Norms.L2Operator

abbrev Label := Tag (Bits 2) × Bool

def signed (b : Bool) := if b then -angle else angle

theorem signed_flip (b : Bool) : signed (!b) = -signed b := by cases b <;> simp [signed]

def plain (u : Label) : UnitaryOn 2 :=
  gateEquiv 2 (rotate (axis u.1) (4 * signed u.2))

theorem plain_closed : DesignSK.closed plain := by
  intro u
  exact ⟨(u.1,!u.2),by simp [plain,signed_flip,rotate_neg]⟩

theorem plain_dense (U : UnitaryOn 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : List Label, Near (DesignSK.value plain w) U δ := by
  let H := (DesignSK.generated plain).topologicalClosure
  have h : ∀ t : Tag (Bits 2), rotate (axis t) (4 * angle) ∈ H := by
    intro t
    apply Subgroup.le_topologicalClosure
    apply Subgroup.subset_closure
    exact ⟨(t,false),by simp [plain,signed]⟩
  obtain ⟨W,rfl⟩ := (gateEquiv 2).surjective U
  have ha := generate_all H (Subgroup.isClosed_topologicalClosure _) h W
  obtain ⟨V,hV,he⟩ := Metric.mem_closure_iff.mp ha δ hδ
  obtain ⟨w,hw⟩ := DesignSK.realize plain plain_closed hV
  refine ⟨w,?_⟩
  rw [hw]
  intro x hx
  exact (gate_error V W x hx).trans (by rw [dist_comm]; exact he.le)

def corrected (u : Label) : DesignSK.Four :=
  let U := rotate (axis u.1) (4 * signed u.2)
  let a := signed u.2
  ⟨phase (-a) • U.val,by
    have h : star (phase (-a)) = phase a := by rw [← phase_neg,neg_neg]
    constructor
    · rw [star_smul,h,smul_mul_assoc,mul_smul_comm,smul_smul,← phase_add,add_neg_cancel,
        phase_0,one_smul,U.property.1]
    · rw [star_smul,h,smul_mul_assoc,mul_smul_comm,smul_smul,← phase_add,neg_add_cancel,
        phase_0,one_smul,U.property.2]⟩

theorem corrected_det (u : Label) : (corrected u).val.det = 1 := by
  let a := signed u.2
  change (phase (-a) • spin (axis u.1) (4*a)).det = 1
  have fourth (t : ℝ) : (phase t)^4 = phase (4*t) := by
    unfold phase
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  rw [det_smul,show Fintype.card (Bits 2) = 4 by simp [Bits],fourth,spin,(axis u.1).det,
    add_sub_cancel,← phase_add,mul_neg,neg_add_cancel,phase_0]

def gate (u : Label) : UnitaryOn 2 := gateEquiv 2 (corrected u)

theorem gate_special (u : Label) : DesignSK.special (gate u) := by
  change LinearMap.det (corrected u).val.toEuclideanLin = 1
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℂ (Bits 2)),toEuclideanLin_eq_toLin,
    LinearMap.toMatrix_toLin,corrected_det]

theorem corrected_flip (u : Label) : corrected (u.1,!u.2) = (corrected u)⁻¹ := by
  apply Subtype.ext
  change phase (-signed (!u.2)) • spin (axis u.1) (4*signed (!u.2)) =
    star (phase (-signed u.2) • spin (axis u.1) (4*signed u.2))
  rw [star_smul,spin_star,← phase_neg,signed_flip,mul_neg]

theorem gate_closed : DesignSK.closed gate := by
  intro u
  exact ⟨(u.1,!u.2),by rw [gate,gate,corrected_flip,map_inv]⟩

theorem gate_action (u : Label) (x : Space 2) : gate u x = phase (-signed u.2) • plain u x := by
  let e := Matrix.toEuclideanCLM (n:=Bits 2) (𝕜:=ℂ)
  let U := rotate (axis u.1) (4 * signed u.2)
  change e (phase (-signed u.2) • U.val) x = phase (-signed u.2) • e U.val x
  rw [map_smul,ContinuousLinearMap.smul_apply]

theorem word_phase (w : List Label) : ∃ z : ℂ, ‖z‖ = 1 ∧
    ∀ x, DesignSK.value gate w x = z • DesignSK.value plain w x := by
  induction w with
  | nil => exact ⟨1,norm_one,fun x => (one_smul ℂ x).symm⟩
  | cons u l ih =>
    obtain ⟨z,hz,hw⟩ := ih
    refine ⟨phase (-signed u.2)*z,by rw [norm_mul,phase_norm,hz,mul_one],?_⟩
    intro x
    change gate u (DesignSK.value gate l x) =
      (phase (-signed u.2)*z) • plain u (DesignSK.value plain l x)
    rw [gate_action,hw,map_smul,smul_smul]

theorem gate_dense : DesignSK.dense gate := by
  intro V hV δ hδ
  obtain ⟨A,B,_,_,he⟩ := SKTransfer.special_factors V hV
  obtain ⟨a,ea⟩ := plain_dense A (δ/4) (by positivity)
  obtain ⟨b,eb⟩ := plain_dense B (δ/4) (by positivity)
  obtain ⟨z,hz,ha⟩ := word_phase a
  obtain ⟨w,hw,hb⟩ := word_phase b
  obtain ⟨p,_,hp⟩ := DesignSK.commutator gate gate_closed a b
  refine ⟨p,?_⟩
  rw [hp,scalar_cancel hz hw ha hb,he]
  exact DesignSK.norm hδ.le (SKTransfer.comm_error ea eb)

def code : Label ≃ Fin (63+1) := Fintype.equivFinOfCardEq (by simp [Label,Tag,Bits])

def library : PairLibrary where
  count := 63
  gate := gate ∘ code.symm
  special i := gate_special (code.symm i)
  closed := by
    intro i
    obtain ⟨j,hj⟩ := gate_closed (code.symm i)
    exact ⟨code j,by simp [hj]⟩
  dense := by
    intro V hV δ hδ
    obtain ⟨w,hw⟩ := gate_dense V hV δ hδ
    refine ⟨w.map code,?_⟩
    simpa [DesignSK.value,List.map_map,Function.comp_def] using hw

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- SK Complete
section

/-! # Applying the integer-only selection procedure to generated target records -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKComplete
open Model Generation Library SpecialLibrary SKCompiler EffectiveLibrary EffectiveLibraryTime
open SKInput Computability LibrarySynthesis Control
variable {G : Alphabet} {n : ℕ} {Y : Access}

def item (B : Data G) (Y : Access) (N : ℕ) (s : Slot n) : Circuit (n+1) :=
  place (withFlag s.g.wires) (localWord B Y s.g.active s.g.arity s.read N)

theorem replace (hc : Closed G) (B : Data G) (hy : Reliable G Y)
    (N : ℕ) (s : Slot n) :
    Allowed G (item B Y N s) ∧ (item B Y N s).length ≤ bound B N ∧
    Implements (item B Y N s) (clean n 1) ((clean n 1).comp s.g.act.toLinearIsometry)
      (1 / (N+1:ℝ)) := by
  classical
  let A : Feed n := Function.update (fun g _ _ _ => (0,0)) s.g s.read
  have e : A s.g = s.read := Function.update_self ..
  have hs := step_correct hc B hy s.g A (by rw [e]; exact s.acc) N
  unfold step at hs
  rw [e] at hs
  exact hs

def render (B : Data G) (Y : Access) (L : List (Slot n)) (r : ℕ) : Circuit (n+1) :=
  let w := SKAlgorithm.extra B n L.length
  (L.flatMap (item B Y (L.length*(r+3))) ++ w) ++ dagger w

theorem sequence (hc : Closed G) (B : Data G) (hy : Reliable G Y) (N : ℕ) (L : List (Slot n)) :
    let D := L.flatMap (item B Y N)
    Allowed G D ∧ D.length ≤ L.length * bound B N ∧
    Implements D (clean n 1) ((clean n 1).comp (run (L.map Slot.g)).toLinearIsometry)
      (L.length * (1 / (N+1:ℝ))) := by
  induction L with
  | nil =>
    refine ⟨fun _ h => (List.not_mem_nil h).elim,by simp,?_⟩
    intro ψ _
    change ‖clean n 1 ψ - clean n 1 ψ‖ ≤ (([] : List (Slot n)).length : ℝ) * _
    simp
  | cons s L ih =>
    obtain ⟨ha,hg,eg⟩ := replace hc B hy N s
    obtain ⟨hb,ht,et⟩ := ih
    simp only [List.flatMap_cons,List.map_cons,List.length_cons]
    refine ⟨DensePhysical.allowed_append ha hb,?_,?_⟩
    · rw [List.length_append,Nat.add_mul,one_mul,add_comm]
      exact Nat.add_le_add ht hg
    · intro ψ hψ
      change ‖run (item B Y N s ++ L.flatMap (item B Y N)) (clean n 1 ψ) -
        clean n 1 (run (L.map Slot.g) (s.g.act ψ))‖ ≤ _
      rw [run_append, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm ((L.length : ℝ) * _) _]
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (run (L.flatMap (item B Y N)) (clean n 1 (s.g.act ψ))) _).trans (add_le_add ?_ ?_)
      · rw [← map_sub, LinearIsometryEquiv.norm_map]
        exact eg ψ hψ
      · exact et (s.g.act ψ) (by rw [LinearIsometryEquiv.norm_map, hψ])

theorem correct (hc : Closed G) (B : Data G) (hy : Reliable G Y)
    (L : List (Slot n)) (r : ℕ) :
    Witness G (B.b+2) 26 r (L.map Slot.g) (render B Y L r) := by
  let N := L.length * (r+3)
  let w := SKAlgorithm.extra B n L.length
  let s := item (n := n) B Y N
  have hw : Allowed G w := by
    intro v hv
    rw [(List.mem_replicate.mp hv).2]
    exact B.mem
  obtain ⟨hd,hl,he⟩ := sequence hc B hy N L
  have hwlen : w.length = L.length := List.length_replicate
  have hlen : (render B Y L r).length = (L.flatMap s).length + L.length * 2 := by
    change ((L.flatMap s ++ w) ++ dagger w).length = _
    rw [List.length_append,List.length_append,dagger_cost,hwlen,Nat.mul_two,Nat.add_assoc]
  refine ⟨DensePhysical.allowed_append (DensePhysical.allowed_append hd hw)
    (allowed_dagger hc hw), by rw [List.length_map]; omega,?_,?_⟩
  · rw [hlen,List.length_map,Nat.add_mul B.b,Nat.mul_add]
    exact Nat.add_le_add hl (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity)))
  · intro x hx
    change ‖run ((L.flatMap s ++ w) ++ dagger w) (clean n 1 x) -
      clean n 1 (run (L.map Slot.g) x)‖ ≤ _
    rw [run_append,run_append,run_dagger,LinearIsometryEquiv.symm_apply_apply]
    exact (he x hx).trans (SKAlgorithm.precision _ _)

/-- The generated records on both sides of the input interface determine
one word per request, with no choice of a new net for any request. -/
theorem all_requests (hG : Good G) :
    ∃ (B : Data G) (Y : Access), Reliable G Y ∧ Supplied G Y ∧
    ∀ (ι : Type) (params : Encoding ι Bool) (width : ι → ℕ)
      (C : ∀ i, Circuit (width i)), Generation.Uniform params width C →
    ∃ L : ∀ i, List (Slot (width i)), (∀ i, (L i).map Slot.g = C i) ∧
      Writes (charge params C) (query params) (fun t => description (L t.1) t.2) ∧
      ∀ i r, Witness G (B.b+2) 26 r (C i) (render B Y (L i) r) ∧
        EffectiveLibraryOutput.Fixed (render B Y (L i) r) := by
  obtain ⟨B⟩ := fixed_data hG.2.2.1 hG.2.1
  obtain ⟨Y,hy,hp⟩ := supply hG
  refine ⟨B,Y,hy,hp,?_⟩
  intro ι params width C hu
  obtain ⟨L,hL,hout⟩ := input C hu
  refine ⟨L,hL,hout,fun i r => ?_⟩
  have h := correct hG.2.1 B hy (L i) r
  rw [hL] at h
  exact ⟨h,EffectiveLibraryOutput.every_word hG.2.2.2 _ h.1⟩

end FourierSchur.SKComplete

end
end

-- TM Eval Sweep
section

/-! # A.6. Right-to-left evaluation by a decreasing unary index

After k steps the accumulator is the exact raw product for the final k
gates. The same precision and original list are kept throughout.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMEval
open Model Model.Generation Library SKCompiler TMLetter TMList SKEvaluateCore

variable {G : Alphabet} {n : ℕ}

abbrev Input (G : Alphabet) (n : ℕ) := List Bool × Rows (Letter G n)
abbrev State (G : Alphabet) (n : ℕ) := Input G n × List Bool × Numerators n

def feed (Y : Access) (n : ℕ) : Source n := fun g => Y g.active g.U

def initial (n : ℕ) (q : ℕ) : Numerators n :=
  fun i j => if i = j then (2^q,0) else 0

def beginState (t : Input G n) : State G n :=
  (t, List.replicate t.2.vals.length false, initial n t.1.length)

def advance (Y : Access) (d : Letter G n) (s : State G n) : State G n :=
  let k := s.2.1.tail
  let g := (s.1.2.vals[k.length]?.getD d).g
  (s.1, k, multiply s.2.2 (place g.wires (Y g.active g.U s.1.1.length)))

def snapshot (Y : Access) (t : Input G n) (j : ℕ) : State G n :=
  (t, List.replicate j false,
    raw (feed Y n) t.1.length ((t.2.vals.drop j).map Letter.g))

theorem advance_snapshot (Y : Access) (d : Letter G n) (t : Input G n)
    (j : ℕ) (hj : j < t.2.vals.length) :
    advance Y d (snapshot Y t (j+1)) = snapshot Y t j := by
  simp only [advance,snapshot,List.replicate_succ,List.tail_cons]
  rw [List.length_replicate, List.getElem?_eq_getElem hj]
  rw [List.drop_eq_getElem_cons hj, List.map_cons,raw,cache_eq]
  rfl

theorem run_snapshot (Y : Access) (d : Letter G n) (t : Input G n)
    (k : ℕ) (hk : k ≤ t.2.vals.length) :
    (advance Y d)^[k] (beginState t) = snapshot Y t (t.2.vals.length-k) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.sub_zero,beginState,snapshot,List.drop_length,
      List.map_nil]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega),
      show t.2.vals.length-k = t.2.vals.length-(k+1)+1 by omega, advance_snapshot _ _ _ _ (by omega)]

theorem run_raw (Y : Access) (d : Letter G n) (t : Input G n) :
    ((advance Y d)^[t.2.vals.length] (beginState t)).2.2 =
      raw (feed Y n) t.1.length (t.2.vals.map Letter.g) := by
  rw [run_snapshot _ _ _ _ le_rfl, Nat.sub_self]
  rfl

theorem snapshot_size (hn : n ≤ 3) (Y : Access) (hy : Reliable G Y)
    (t : Input G n) (j : ℕ) (i k : Bits n) :
    ((snapshot Y t j).2.2 i k).1.natAbs < 2^width t.1.length t.2.vals.length ∧
    ((snapshot Y t j).2.2 i k).2.natAbs < 2^width t.1.length t.2.vals.length := by
  refine raw_size hn (feed Y n) ((t.2.vals.drop j).map Letter.g) t.1.length
    t.2.vals.length (by simp) ?_ i k
  intro g hg
  exact hy _ _ (TMLetter.allowed _ g hg) _

end FourierSchur.TMEval

end
end

-- TM Parse Core
section

/-! # A.6. Polynomial-time parsing of the target circuit stream

The escaped row format preserves both brackets of every target record.
Commas inside a row survive the conversion. The readers are total on
arbitrary alphabet strings. Correctness is proved on the canonical
descriptions of Definition 2.1. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMParse
open Computability Model Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryBits TMList SKInput

variable {n : ℕ}

/-- Select the part before or after the first occurrence of a fixed delimiter. -/
def cut (d : Γ') (after : Bool) : Reader Bool where
  initial := false
  next b a := b || decide (a = d)
  emit b a := if after then (if b then [a] else [])
    else (if b || decide (a = d) then [] else [a])
  finish _ := []

theorem cut_rest (d : Γ') (b : Bool) (y : Tape) :
    scan (cut d b) true y = if b then y else [] := by
  induction y with
  | nil => cases b <;> rfl
  | cons a y ih =>
    cases b
    · exact ih
    · exact congrArg (List.cons a) ih

theorem cut_at (d : Γ') (b : Bool) (x y : Tape) (hd : d ∉ x) :
    read (cut d b) (x ++ d :: y) = if b then y else x := by
  change scan (cut d b) false _ = _
  induction x with
  | nil =>
    simp only [List.nil_append,scan,cut,decide_true,Bool.false_or,if_true,if_false,
      Bool.false_eq_true,List.nil_append,ite_self]
    exact cut_rest d b y
  | cons a x ih =>
    have ha : a ≠ d := by rintro rfl; simp at hd
    have ht : d ∉ x := fun h => hd (List.mem_cons_of_mem _ h)
    specialize ih ht
    cases b <;> simp [scan,cut,ha] at ih ⊢ <;> exact ih

def bit (c : Γ') : Bool := decide (c = .bit true)
def bits (t : Tape) := t.map bit
def fieldBits (t : Tape) := bits (read (cut .comma false) t)
def number (t : Tape) := FlipTM.value (fieldBits t)
def rest (t : Tape) := read (cut .comma true) t
def body (t : Tape) := read (cut .ket false) t

theorem bits_fast : Fast bits := by
  have h : (fun t => code (bits t)) = (fun t : Tape => t.map (fun c => Γ'.bit (bit c))) := by
    funext t
    change (t.map bit).map Γ'.bit = _
    rw [List.map_map]
    rfl
  unfold Fast
  rw [h]
  exact poly_map _

theorem fieldBits_fast : Fast fieldBits := by
  have h : Fast (read (cut .comma false)) := poly_read _
  exact bits_fast.comp h

theorem number_fast : Fast number := by
  have h : Fast FlipTM.value := fast_normalize
  exact h.comp fieldBits_fast

theorem rest_fast : Fast rest := poly_read (cut .comma true)
theorem body_fast : Fast body := poly_read (cut .ket false)

theorem fieldBits_unsigned (k : ℕ) (t : Tape) :
    fieldBits (unsigned k ++ t) = encodeNat k := by
  rw [fieldBits,unsigned,List.append_assoc,List.singleton_append,
    cut_at _ _ _ _ (by simp),if_neg (by decide)]
  unfold bits
  have h : bit ∘ Γ'.bit = id := by funext b; cases b <;> rfl
  rw [List.map_map,h,List.map_id]

theorem number_unsigned (k : ℕ) (t : Tape) : number (unsigned k ++ t) = k := by
  rw [number,fieldBits_unsigned]
  exact (FlipTM.value_nat k).1

theorem rest_unsigned (k : ℕ) (t : Tape) : rest (unsigned k ++ t) = t := by
  rw [rest,unsigned,List.append_assoc,List.singleton_append,cut_at _ _ _ _ (by simp)]
  rfl

/-- An unfinished final fragment on a malformed input is still made a row. -/
def chunks : Tape → Tape → List Tape
  | a, [] => if a = [] then [] else [a]
  | a, c::t => if c = Γ'.ket then (a++[c]) :: chunks [] t else chunks (a++[c]) t

def rows (t : Tape) : Rows Tape := ⟨chunks [] t⟩

def escaping : Reader Bool where
  initial := false
  next _ c := decide (c ≠ Γ'.ket)
  emit _ c := tag c ++ if c = .ket then [Γ'.comma] else []
  finish b := if b then [Γ'.comma] else []

theorem escape_chunks (a t : Tape) :
    store id (chunks a t) = a.flatMap tag ++ scan escaping (decide (a ≠ [])) t := by
  induction t generalizing a with
  | nil =>
    by_cases h : a = []
    · subst a; rfl
    · simp [chunks,h,store,scan,escaping,pack]
  | cons c t ih =>
    rw [chunks,scan]
    by_cases h : c = Γ'.ket
    · subst c
      rw [if_pos rfl,store_cons,ih]
      simp [escaping,pack]
    · rw [if_neg h,ih]
      simp [escaping,h]

theorem rows_fast : Fast rows := by
  have he (t : Tape) : code (rows t) = read escaping t := escape_chunks [] t
  unfold Fast
  simp only [he]
  exact poly_read _

def split (t : Tape) : ℕ × Rows Tape := (number t,rows (rest t))

theorem split_fast : Fast split := number_fast.pair (rows_fast.comp rest_fast)

theorem chunks_record (x t a : Tape) (h : Γ'.ket ∉ x) :
    chunks a (x ++ Γ'.ket :: t) = (a ++ x ++ [Γ'.ket]) :: chunks [] t := by
  induction x generalizing a with
  | nil => simp [chunks]
  | cons c x ih =>
    have hc : c ≠ Γ'.ket := by rintro rfl; simp at h
    rw [List.cons_append,chunks,if_neg hc,ih _ (fun hx => h (List.mem_cons_of_mem _ hx))]
    simp

theorem clean_unsigned (k : ℕ) : Γ'.ket ∉ unsigned k := by simp [unsigned]
theorem clean_signed (z : ℤ) : Γ'.ket ∉ signed z := by simp [signed]

theorem clean_heading (g : Gate n) : Γ'.ket ∉ EffectiveLibraryOutput.heading g := by
  simp [EffectiveLibraryOutput.heading,clean_unsigned]

theorem clean_entries (A : Numerators n) :
    Γ'.ket ∉ (bitOrder n).flatMap (fun i => (bitOrder n).flatMap
      (fun j => signed (A i j).1 ++ signed (A i j).2)) := by
  simp [clean_signed]

theorem one_record (g : Gate n) (A : Numerators g.active) (t : Tape) :
    chunks [] (record g A ++ t) = record g A :: chunks [] t := by
  let u := EffectiveLibraryOutput.heading g
  let v := (bitOrder g.active).flatMap (fun i => (bitOrder g.active).flatMap
    (fun j => signed (A i j).1 ++ signed (A i j).2))
  have he : record g A = (u ++ v) ++ [Γ'.ket] := rfl
  have h : Γ'.ket ∉ u ++ v := by
    rw [List.mem_append]
    exact not_or.mpr ⟨clean_heading _,clean_entries _⟩
  rw [he,List.append_assoc (u ++ v),List.singleton_append,chunks_record _ _ _ h,List.nil_append]

theorem chunk_slots (L : List (Slot n)) (p : ℕ) :
    chunks [] (L.flatMap (fun s => s.tape p)) = L.map (fun s => s.tape p) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [List.flatMap_cons,List.map_cons,Slot.tape,one_record,ih]

theorem split_description (L : List (Slot n)) (p : ℕ) :
    split (description L p) = (n,Rows.mk (L.map (fun s => s.tape p))) := by
  rw [split,description,number_unsigned,rest_unsigned,rows,chunk_slots]

def wire (g : Gate n) (i : ℕ) :=
  if h : i < g.active then (g.wires (.inl ⟨i,h⟩)).val else 0

def extract (t : Tape) : Bool × ℕ × ℕ × Tape :=
  let u := t.drop 1
  let two := head (fieldBits u).tail
  let v := rest u
  let z := rest v
  (two,number v,(if two then number z else 0),body (if two then rest z else z))

theorem extract_fast : Fast extract := by
  have drop : Fast (fun t : Tape => t.drop 1) := EffectiveLibraryArithmetic.poly_drop 1
  have flag := (fieldBits_fast.comp drop).tail.head
  have hv := rest_fast.comp drop
  have hz := rest_fast.comp hv
  exact flag.pair ((number_fast.comp hv).pair
    ((flag.branch (number_fast.comp hz) (fast_const 0)).pair
      (body_fast.comp (flag.branch (rest_fast.comp hz) hz))))

theorem one_heading (g : Gate n) (h : g.active = 1) :
    EffectiveLibraryOutput.heading g = [Γ'.bra] ++ unsigned 1 ++ unsigned (wire g 0) ∧
      wire g 1 = 0 := by
  rcases g with ⟨k,hk,u,w,U⟩
  change k = 1 at h
  subst k
  constructor
  · simp [EffectiveLibraryOutput.heading,List.finRange_succ,wire]
  · simp [wire]

theorem two_heading (g : Gate n) (h : g.active = 2) :
    EffectiveLibraryOutput.heading g = [Γ'.bra] ++ unsigned 2 ++
      (unsigned (wire g 0) ++ unsigned (wire g 1)) := by
  rcases g with ⟨k,hk,u,w,U⟩
  change k = 2 at h
  subst k
  simp [EffectiveLibraryOutput.heading,List.finRange_succ,wire]

theorem body_end (t : Tape) (ht : Γ'.ket ∉ t) :
    body (t ++ [Γ'.ket]) = t := cut_at _ false t [] ht

theorem extract_heading (g : Gate n) (t : Tape) (ht : Γ'.ket ∉ t) :
    extract (EffectiveLibraryOutput.heading g ++ t ++ [Γ'.ket]) =
      (decide (g.active = 2),wire g 0,wire g 1,t) := by
  have hdrop (x : Tape) : ([Γ'.bra] ++ x).drop 1 = x := rfl
  rcases g.arity with h|h
  · obtain ⟨he,hz⟩ := one_heading g h
    have flag : head (encodeNat 1).tail = false := rfl
    rw [he,h,hz]
    simp only [List.append_assoc,extract,hdrop,fieldBits_unsigned,flag,rest_unsigned,number_unsigned,
      Bool.false_eq_true,if_false,body_end _ ht,show decide ((1:ℕ) = 2) = false by decide]
  · have flag : head (encodeNat 2).tail = true := rfl
    rw [two_heading g h,h]
    simp only [List.append_assoc,extract,hdrop,fieldBits_unsigned,flag,rest_unsigned,number_unsigned,
      if_true,body_end _ ht,decide_true]

end FourierSchur.TMParse

end
end

-- TM Read
section

/-!
# A.6, typed polynomial-time access to an embedded library matrix

The position of each active wire is a part of the letter. Selecting a
fixed matrix entry after dispatch either returns the indicated local entry
or zero, according to equality on the inactive wires.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMRead
open Model Model.Generation Library EffectiveLibraryBits

theorem fast_printed {k : ℕ} {hk : k=1 ∨ k=2} {U : UnitaryOn k} {Y : ℕ → Numerators k}
    (h : SKAccess.Printed hk U Y) : Fast (fun a : List Bool => Y a.length) := by
  exact (TMMatrix.entries_iff (u:=fun a : List Bool => Y a.length)).mp
    (TMReadTape.fast_entries h)

theorem fast_place {α : Type} [Data α] {n k a : ℕ}
    (e : Layout n k a) {f : α → Numerators k} (hf : Fast f) :
    Fast (fun x => SKEvaluateCore.place e (f x)) := by
  apply (TMMatrix.fast_iff _).mpr
  intro i j
  unfold SKEvaluateCore.place
  by_cases h : (splitBits e i).1 = (splitBits e j).1
  · simp only [if_pos h]
    exact (TMMatrix.fast_iff _).mp hf _ _
  · simp only [if_neg h]
    exact fast_const _

theorem fast_placed (n : ℕ) {G : Alphabet} (Y : SKCompiler.Access) (hp : SKInput.Supplied G Y) :
    Fast (fun z : TMLetter.Letter G n × List Bool =>
      SKEvaluateCore.place z.1.g.wires (Y z.1.g.active z.1.g.U z.2.length)) := by
  refine TMLetter.dispatch _ ?_
  intro l
  have h : Fast (fun a : List Bool => Y l.g.active l.g.U a.length) :=
    fast_printed (Y:=Y l.g.active l.g.U) (hp l.g.active l.g.U l.mem l.g.arity)
  exact fast_place l.g.wires (f:=fun a : List Bool => Y l.g.active l.g.U a.length) h

theorem of_good {G : Alphabet} (hG : EffectiveLibrary.Good G) :
    ∃ Y : SKCompiler.Access, SKCompiler.Reliable G Y ∧ SKInput.Supplied G Y ∧
      ∀ n : ℕ, Fast (fun z : TMLetter.Letter G n × List Bool =>
        SKEvaluateCore.place z.1.g.wires (Y z.1.g.active z.1.g.U z.2.length)) := by
  obtain ⟨Y,hY,hp⟩ := SKInput.supply hG
  exact ⟨Y,hY,hp,fun n => fast_placed n Y hp⟩

end FourierSchur.TMRead

end
end

-- TM Place Core
section

/-! # A.6. Printing a local library gate at dynamically supplied addresses

Only the active wire names change upon placement. A fixed library letter
therefore uses its native entry printer, with a separately computed header.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMPlaceCore
open Computability Model Model.Generation Library EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryOutput TMLetter TMList
open SKCompiler (Access)
variable {G : Alphabet} {n k a : ℕ} {α ι : Type} [Data α]

theorem cat {f g : α → Tape} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x ++ g x) :=
  Writes.append (y:=f) (z:=g) hf hg

theorem fast_unsigned : Fast unsigned := by
  have h : Fast (code : ℕ → Tape) := fast_id (α:=ℕ)
  exact cat h (fast_const ([Γ'.comma] : Tape))

theorem many (l : List ι) (f : α → ι → Tape) (h : ∀ i, Fast (fun x => f x i)) :
    Fast (fun x => l.flatMap (f x)) := by
  induction l with
  | nil => exact fast_const ([] : Tape)
  | cons i l ih =>
    simp only [List.flatMap_cons]
    exact cat (h i) ih

def render (Y : Access) (g : Gate k) (u : Fin k → ℕ) (p : ℕ) : Tape :=
  [Γ'.bra] ++ unsigned g.active ++
    (List.finRange g.active).flatMap (fun i => unsigned (u (g.wires (.inl i)))) ++
    entries (Y g.active g.U p)

theorem render_eq (Y : Access) (e : Layout n k a) (g : Gate k) (p : ℕ) :
    render Y g (fun i => (e (.inl i)).val) p =
      record (Control.placeGate e g) (Y g.active g.U p) := by
  exact (EffectiveLibraryOutput.record_eq (Control.placeGate e g) (Y g.active g.U p)).symm

theorem fast_render (Y : Access) (h : SKInput.Supplied G Y) (g : Gate k)
    (hg : g.U ∈ G g.active) {u : α → Fin k → ℕ} {p : α → List Bool}
    (hu : ∀ i, Fast (fun x => u x i)) (hp : Fast p) :
    Fast (fun x => render Y g (u x) (p x).length) := by
  have he : Fast (fun l : List Bool => entries (Y g.active g.U l.length)) :=
    TMReadTape.fast_entries (h _ _ hg g.arity)
  have hw := many (List.finRange g.active)
    (fun x i => unsigned (u x (g.wires (.inl i))))
    (fun i => fast_unsigned.comp (hu (g.wires (.inl i))))
  exact cat (cat (fast_const ([Γ'.bra] ++ unsigned g.active)) hw) (he.comp hp)

abbrev Header := ℕ × ℕ × ℕ × List Bool

/-- A local word on k data wires plus the flag uses the first two input
addresses in order, and the overall input width as the flag address. -/
def addr (k : ℕ) (x : Header) (i : Fin (k+1)) : ℕ :=
  if i.val = k then x.1 else if i.val = 0 then x.2.1 else x.2.2.1

theorem fast_addr (k : ℕ) (i : Fin (k+1)) : Fast (fun x => addr k x i) := by
  have h := fast_id (α:=Header)
  unfold addr
  by_cases hi : i.val = k
  · simp only [if_pos hi]
    exact h.fst
  simp only [if_neg hi]
  by_cases h0 : i.val = 0
  · simp only [if_pos h0]
    exact h.snd.fst
  simp only [if_neg h0]
  exact h.snd.snd.fst

def localGate (Y : Access) (k : ℕ) (x : Header × Letter G (k+1)) : Tape :=
  render Y x.2.g (addr k x.1) x.1.2.2.2.length

theorem dispatch_right {β : Type} [Data β] (f : α × Letter G n → β)
    (hf : ∀ l, Fast (fun x => f (x,l))) : Fast f := by
  have ht := TMLetter.dispatch (fun x : Letter G n × α => f (x.2,x.1)) hf
  have hi := fast_id (α:=α × Letter G n)
  exact ht.comp (hi.snd.pair hi.fst)

theorem fast_localGate (Y : Access) (h : SKInput.Supplied G Y) (k : ℕ) :
    Fast (localGate (G:=G) Y k) := by
  apply dispatch_right
  intro l
  unfold localGate
  exact fast_render (α:=Header) Y h l.g l.mem (u:=addr k) (p:=fun x => x.2.2.2)
    (fast_addr k) (fast_id (α:=Header)).snd.snd.snd

/-- The unary input is converted into the list of that many empty records,
one comma per symbol. -/
def copies (t : List Bool) : Rows Tape := ⟨List.replicate t.length []⟩

theorem copies_code (t : List Bool) :
    (code t).map (fun _ => Γ'.comma) = code (copies t) := by
  change (t.map Γ'.bit).map _ = store code (List.replicate t.length ([] : Tape))
  induction t with
  | nil => rfl
  | cons b t ih =>
    rw [List.map_cons,List.map_cons,List.length_cons,List.replicate_succ,store_cons,ih]
    rfl

theorem fast_copies : Fast copies := by
  have h := Writes.then_apply (fast_id (α:=List Bool))
    (EffectiveLibraryScan.poly_map (fun _ => Γ'.comma))
  simp only [copies_code] at h
  exact h

theorem replicate {t : α → List Bool} {f : α → Tape} (ht : Fast t) (hf : Fast f) :
    Fast (fun x => (List.replicate (t x).length (f x)).flatten) := by
  have h := (TMList.fast_map (f:=fun z : α × Tape => f z.1)
    (hf.comp (fast_id (α:=α × Tape)).fst)).comp
      ((fast_id (α:=α)).pair (fast_copies.comp ht))
  have h' := fast_concat.comp h
  simp only [copies,List.map_replicate] at h'
  exact h'

end FourierSchur.TMPlaceCore

end
end

-- TM Search Core
section

/-! # A.6. Matrix comparisons and typed selection by TM2 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.TMSearch
open Model Model.Generation Library SKCompiler TMList TMNet
open EffectiveLibraryBits EffectiveLibraryBinary

variable {α β ι : Type} [Data α] [Data β] {n : ℕ}

theorem fast_all (l : List ι) (p : α → ι → Bool) (h : ∀ i, Fast (fun a => p a i)) :
    Fast (fun a => l.all (p a)) := by
  induction l with
  | nil =>
    simp only [List.all_nil]
    exact fast_const _
  | cons i l ih =>
    simp only [List.all_cons]
    exact (h i).and ih

theorem fast_entries (l : List ι) (f : α → ι → β) (h : ∀ i, Fast (fun a => f a i)) :
    Fast (fun a => Rows.mk (l.map (f a))) := by
  induction l with
  | nil =>
    simp only [List.map_nil]
    exact fast_const _
  | cons i l ih =>
    exact fast_append.comp ((fast_singleton.comp (h i)).pair ih)

theorem fast_filter {p : α × β → Bool} (h : Fast p) :
    Fast (fun z : α × Rows β => Rows.mk (z.2.vals.filter (fun b => p (z.1,b)))) := by
  let f := fun z : α × β => if p z then Rows.mk [z.2] else Rows.mk []
  have hf : Fast f :=
    h.branch (fast_singleton.comp (fast_id (α := α × β)).snd) (fast_const _)
  have he (a : α) (l : List β) :
      l.filter (fun b => p (a,b)) = l.flatMap (fun b => (f (a,b)).vals) := by
    induction l with
    | nil => rfl
    | cons b l ih => cases hb : p (a,b) <;> simp [f,hb,ih]
  simp only [he]
  exact fast_flatMap hf

theorem fast_delta (t : ℕ) :
    Fast (fun z : ℤ × ℤ => decide (|z.1 - z.2| ≤ (t:ℤ))) :=
  int_le.comp ((int_abs.comp int_sub).pair (fast_const _))

theorem fast_close (n t : ℕ) :
    Fast (fun z : Numerators n × Numerators n => decide (SKReadout.Close z.1 z.2 t)) := by
  let p := fun (z : Numerators n × Numerators n) (a : Bits n × Bits n) =>
    decide (|(z.1 a.1 a.2).1 - (z.2 a.1 a.2).1| ≤ (t:ℤ)) &&
    decide (|(z.1 a.1 a.2).2 - (z.2 a.1 a.2).2| ≤ (t:ℤ))
  let l := (Finset.univ : Finset (Bits n × Bits n)).toList
  have he (z : Numerators n × Numerators n) :
      decide (SKReadout.Close z.1 z.2 t) = l.all (p z) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [l,p,List.all_eq_true,SKReadout.Close]
  rw [show (fun z : Numerators n × Numerators n => decide (SKReadout.Close z.1 z.2 t)) =
    (fun z => l.all (p z)) from funext he]
  apply fast_all l p
  intro a
  have h := fast_id (α := Numerators n × Numerators n)
  have hA := TMMatrix.coordinate _ h.fst a.1 a.2
  have hB := TMMatrix.coordinate _ h.snd a.1 a.2
  have hδ := ((fast_delta t).comp (hA.fst.pair hB.fst)).and
    ((fast_delta t).comp (hA.snd.pair hB.snd))
  exact hδ

theorem fast_encode (a : SKSelect.Address n) :
    Fast (fun B : Numerators n => SKSelect.encode B a) := by
  apply TMMatrix.assemble (fun B : Numerators n => SKSelect.encode B a)
  intro i j
  have h := TMMatrix.coordinate _ (fast_id (α := Numerators n)) i j
  exact (int_add.comp (h.fst.pair (fast_const (SKSelect.decode (a i j).1)))).pair
    (int_add.comp (h.snd.pair (fast_const (SKSelect.decode (a i j).2))))

end FourierSchur.TMSearch

end
end

-- TM Stage
section

/-! # A bottom-up implementation with one table per scale -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMStage
open Model Generation Library TMNet TMList SKSelect SKDictionary
variable {G : Alphabet} {n : ℕ}

theorem stable (M : Read n) (D : Table n) (k j l : ℕ) (hj : k ≤ j) (hl : k ≤ l) :
    SKBuild.build M D j k = SKBuild.build M D l k := by
  induction j generalizing k l with
  | zero =>
    cases l with
    | zero => rfl
    | succ l => rw [SKBuild.build,SKBuild.build,if_pos (by omega)]
  | succ j ih =>
    cases l with
    | zero => rw [SKBuild.build,SKBuild.build,if_pos (by omega)]
    | succ l =>
      conv_lhs => rw [SKBuild.build]
      conv_rhs => rw [SKBuild.build]
      split_ifs with h
      · rfl
      · rw [ih (k/2-2) l (by omega) (by omega),ih (k/2+14) l (by omega) (by omega),
          ih (k/2+30) l (by omega) (by omega)]

abbrev History (G : Alphabet) (n : ℕ) := Rows (Book G n)
abbrev State (G : Alphabet) (n : ℕ) := History G n × W G n
abbrev Input (n : ℕ) := Rows (Numerators n)

def atScale (T : Book G n) (L : History G n) (k : ℕ) := (L.vals[k]?).getD T
def fresh (h : Closed G) (M : Read n) (T : Book G n) (L : History G n) : Book G n :=
  let k := L.vals.length
  if k < 100 then T else
    improve h M k (atScale T L (k/2-2)) (atScale T L (k/2+14)) (atScale T L (k/2+30))

def feed (A : Input n) (p : ℕ) := (A.vals[p]?).getD (fun _ _ => (0,0))

def advance (h : Closed G) (M : Read n) (T : Book G n) (A : Input n) (s : State G n) :
    State G n :=
  let k := s.1.vals.length
  let b := fresh h M T s.1
  let d := if k = 0 then T else join ⟨[s.2]⟩ b
  (⟨s.1.vals ++ [b]⟩,TMNet.find M (k+32) (65536+2) (feed A (k+32)) d)

def initial (G : Alphabet) (n : ℕ) : State G n := (⟨[]⟩,⟨[]⟩)

def stage (h : Closed G) (M : Read n) (T : Book G n) (A : Input n) (k : ℕ) :=
  (advance h M T A)^[k] (initial G n)

theorem succ (h : Closed G) (M : Read n) (T : Book G n) (A : Input n) (k : ℕ) :
    stage h M T A (k+1) = advance h M T A (stage h M T A k) :=
  Function.iterate_succ_apply' _ _ _

def Good (M : Read n) (T : Book G n) (k : ℕ) (L : History G n) :=
  L.vals.length = k ∧
    ∀ j < k, view (atScale T L j) = SKBuild.build M (view T) j j

theorem next_eq (h : Closed G) {M : Read n} {T : Book G n} {L : History G n}
    {k : ℕ} (hl : Good M T k L) :
    view (fresh h M T L) = SKBuild.build M (view T) k k := by
  rw [stable M (view T) k k (k+1) le_rfl (Nat.le_succ _),SKBuild.build]
  simp only [fresh,hl.1]
  split_ifs with hx
  · rfl
  · rw [view_improve]
    have hs (j : ℕ) (hj : j < k) :
        view (atScale T L j) = SKBuild.build M (view T) k j :=
      (hl.2 j hj).trans (stable M _ j j k le_rfl hj.le)
    rw [hs _ (by omega),hs _ (by omega),hs _ (by omega)]

theorem history (h : Closed G) (M : Read n) (T : Book G n) (A : Input n) (k : ℕ) :
    Good M T k (stage h M T A k).1 := by
  induction k with
  | zero =>
    exact ⟨rfl,fun j hj => False.elim (by omega)⟩
  | succ k ih =>
    rw [succ]
    constructor
    · simp only [advance,List.length_append,List.length_singleton,ih.1]
    intro j hj
    simp only [advance,atScale]
    by_cases h' : j < k
    · rw [List.getElem?_append_left (by rw [ih.1]; exact h')]
      exact ih.2 j h'
    · have e : j = k := by omega
      subst j
      rw [List.getElem?_append_right (by rw [ih.1]),ih.1,Nat.sub_self]
      exact next_eq h ih

theorem realizes (h : Closed G) (M : Read n) (T : Book G n) (A : Input n)
    (z : ℕ → Numerators n) (k : ℕ) (hz : ∀ j ≤ k, feed A (j+32) = z (j+32)) :
    out (stage h M T A (k+1)).2 = SKProgram.program M (view T) z k := by
  induction k with
  | zero =>
    rw [succ, SKProgram.program]
    have h0 := history h M T A 0
    simp only [advance,h0.1,if_true,out_find,hz 0 le_rfl]
    rfl
  | succ k ih =>
    have hk := history h M T A (k+1)
    rw [succ,SKProgram.program]
    simp only [advance,hk.1,Nat.succ_ne_zero,if_false,out_find,hz _ le_rfl,view_join,next_eq h hk]
    change SKSelect.search _ _ _ _ (combine [out (stage h M T A (k+1)).2] _) = _
    rw [ih (fun j hj => hz j (Nat.le_succ_of_le hj))]
    rfl

end FourierSchur.TMStage

end
end

-- TM Word
section

/-! Computing dictionary products, inverse words and the fixed-order
commutator enumeration used by the local synthesis machine in A.6. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMWord
open Library EffectiveLibraryBits TMList TMNet
variable {G : Alphabet} {α β γ : Type} [Data α] [Data β] [Data γ]

theorem fast_cross {f : α × β → γ} (hf : Fast f) :
    Fast (fun z : Rows α × Rows β =>
      Rows.mk (z.1.vals.flatMap fun a => z.2.vals.map fun b => f (a,b))) := by
  have he := fast_id (α := Rows β × α)
  have hm := (TMList.fast_map hf).comp (he.snd.pair he.fst)
  have hl := TMList.fast_flatMap hm
  have hi := fast_id (α := Rows α × Rows β)
  exact hl.comp (hi.snd.pair hi.fst)

theorem fast_map_each {f : α → β} (hf : Fast f) :
    Fast (fun z : Rows α => Rows.mk (z.vals.map f)) := by
  have he := fast_id (α := Bool × α)
  exact (TMList.fast_map (hf.comp he.snd)).comp ((fast_const false).pair fast_id)

theorem fast_cat (G : Alphabet) (n : ℕ) :
    Fast (fun z : W G n × W G n => cat z.1 z.2) :=
  TMList.fast_append

theorem fast_inv (hc : Closed G) (n : ℕ) : Fast (TMNet.inv (n := n) hc) :=
  (fast_map_each (TMLetter.fast_dagger hc n)).comp fast_reverse

theorem fast_comm (hc : Closed G) (n : ℕ) :
    Fast (fun z : W G n × W G n => TMNet.comm hc z.1 z.2) := by
  have h := fast_id (α := W G n × W G n)
  have h₁ := (fast_cat G n).comp
    (((fast_inv hc n).comp h.snd).pair ((fast_inv hc n).comp h.fst))
  have h₂ := (fast_cat G n).comp (h₁.pair h.snd)
  exact (fast_cat G n).comp (h₂.pair h.fst)

theorem fast_join (G : Alphabet) (n : ℕ) :
    Fast (fun z : Book G n × Book G n => TMNet.join z.1 z.2) :=
  fast_cross (fast_cat G n)

theorem fast_pairs (hc : Closed G) (n : ℕ) :
    Fast (fun t : Book G n => TMNet.pairs hc t) :=
  (fast_cross (fast_comm hc n)).comp (fast_id.pair fast_id)

theorem fast_words (hc : Closed G) (n j : ℕ) :
    Fast (fun t : Book G n => TMNet.words hc t j) := by
  induction j with
  | zero =>
    exact fast_const (Rows.mk [Rows.mk ([] : List (TMLetter.Letter G n))])
  | succ j ih =>
    exact (fast_join G n).comp ((fast_pairs hc n).pair ih)

end FourierSchur.TMWord

end
end

-- A2 TM Index
section

/-! # A.2. Uniform unary indices and tabulation on the finite-alphabet machine -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryLoop EffectiveLibraryTime
open TMList

/-- Unary precision and degree parameters. Data and numerators use binary. -/
structure Ix where
  val : ℕ

instance : Data Ix := ⟨fun i => unary i.val⟩

theorem size_ix (i : Ix) : size i = i.val := unary_length _

variable {α β : Type} [Data α] [Data β] {m n : α → ℕ}

/-- Computing all of the indicated unary counter in polynomial time. -/
def Small (n : α → ℕ) : Prop := Fast (fun a => Ix.mk (n a))

theorem Small.of_fast {f : α → Ix} (hf : Fast f) : Small (fun a => (f a).val) := hf

theorem Small.const (n : ℕ) : Small (fun _ : α => n) := fast_const (Ix.mk n)

theorem Small.comp {f : β → α} (hn : Small n) (hf : Fast f) :
    Small (fun b => n (f b)) := Fast.comp (g:=fun a => Ix.mk (n a)) hn hf

theorem Small.add (hm : Small m) (hn : Small n) :
    Small (fun a => m a + n a) := by
  exact EffectiveLibraryArithmetic.add (m:=m) (n:=n) hm hn

theorem Small.sub (hm : Small m) (hn : Small n) :
    Small (fun a => m a - n a) := by
  exact EffectiveLibrarySigned.sub (m:=m) (n:=n) hm hn

theorem Small.mul (hm : Small m) (hn : Small n) :
    Small (fun a => m a * n a) := by
  exact EffectiveLibraryArithmetic.mul (m:=m) (n:=n) hm hn

theorem Small.pow (hm : Small m) (k : ℕ) : Small (fun a => m a ^ k) := by
  induction k with
  | zero => simpa using (Small.const (α:=α) 1)
  | succ k ih => simp only [pow_succ]; exact ih.mul hm

theorem Small.binary (hn : Small n) : Fast n := by
  exact EffectiveLibraryInteger.unsigned_iff.mp (EffectiveLibraryArithmetic.encode (n:=n) hn)

theorem Small.eq (hm : Small m) (hn : Small n) :
    Fast (fun a => decide (m a = n a)) := nat_eq.comp (hm.binary.pair hn.binary)

theorem Small.lt (hm : Small m) (hn : Small n) :
    Fast (fun a => decide (m a < n a)) := nat_lt.comp (hm.binary.pair hn.binary)

theorem Small.le (hm : Small m) (hn : Small n) :
    Fast (fun a => decide (m a ≤ n a)) := nat_le.comp (hm.binary.pair hn.binary)

theorem Small.digits (hn : Small n) :
    Fast (fun a => List.replicate (n a) false) := by
  unfold Fast
  simp only [unary_code]
  exact hn

theorem Small.bound (hn : Small n) :
    ∃ P : Polynomial ℕ, ∀ a, n a ≤ P.eval (size a) := by
  obtain ⟨P,hP⟩ := Writes.output_bound (show Fast (fun a => Ix.mk (n a)) from hn)
  exact ⟨P,fun a => (size_ix ⟨n a⟩).symm.trans_le (hP a)⟩

theorem Small.rows (hn : Small n) :
    Fast (fun a => Rows.mk ((List.range (n a)).map Ix.mk)) := by
  refine writes_congr (writes_range_unary (k:=n) hn) ?_
  intro a
  change _ = store code ((List.range (n a)).map Ix.mk)
  rw [store_map]
  rfl

theorem Small.tabulate (hn : Small n) {f : α → ℕ → β}
    (hf : Fast (fun s : α × Ix => f s.1 s.2.val)) :
    Fast (fun a => Rows.mk ((List.range (n a)).map (f a))) := by
  have h := (fast_map hf).comp (fast_id.pair hn.rows)
  simpa only [List.map_map,Function.comp_def] using h

end FourierSchur.A2TM

end
end

-- Two Groups Count
section

/-! # Uniform polynomial number and size bounds on the comb product -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsCount
open Finset TwistTree TwoGroupsProduct PrefixCoordinates

theorem arm_count {S : Type*} (b : Bool) (xs : List S) (s : Site S) :
    sites (arm b xs s) = xs.length + sites s := by
  induction xs generalizing s with
  | nil => simp [arm]
  | cons x xs ih =>
    change sites (arm b xs (TwistTree.attach b s x)) = _
    rw [ih,List.length_cons]
    cases b <;> simp [sites,TwistTree.attach] <;> omega

theorem comb_count (k : ℕ) : sites (comb k) = 2*k + 1 := by
  simp [comb,sites,half,arm_count,word,two_mul]

theorem letter_count {α : Type*} [LinearOrder α] {I : Finset α}
    {t : TwistTree.Tree I} (hb : Balanced t) : TwoGroupsProduct.letters t = I.card - 1 := by
  induction t with
  | leaf hi => rw [TwoGroupsProduct.letters]; omega
  | branch J l r hl hr =>
    rw [TwistTree.Balanced] at hb
    rw [TwoGroupsProduct.letters,hr hb.2.2.2.2,hl hb.2.2.2.1,hb.2.1,hb.2.2.1]
    omega

def budget (k d : ℕ) : ℝ :=
  size (Sites k) (Fin d) + ((2*k + 1 : ℕ) * (d - 1):ℕ)

theorem budget_ge (k d : ℕ) : 2 ≤ budget k d :=
  (lower (Sites k) (Fin d)).trans (le_add_of_nonneg_right (by positivity))

theorem budget_le (k d : ℕ) :
    budget k d ≤ 2 + (d:ℝ) + 4*k*d + 4*k^2*d^2 := by
  simp only [budget,size,Sites,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  have hd : ((d - 1 : ℕ):ℝ) ≤ (d:ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
  have hh := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ (2*k+1:ℕ) by positivity)
  push_cast at *
  linarith

theorem program (k : ℕ) {d : ℕ} [Nonempty (Fin d)]
    {t : TwistTree.Tree (univ : Finset (Fin d))} (hb : Balanced t) :
    Program (budget k d) ((2*k+1)*(d-1)) (fun h => eval Prod.fst h t (comb k)) := by
  have he := eval_program Prod.fst (K:=budget k d) (le_add_of_nonneg_right (by positivity))
    t (comb_valid k)
  rw [comb_count,letter_count hb,card_univ,Fintype.card_fin] at he
  exact he

end FourierSchur.TwoGroupsCount

end
end

-- Two Groups Tree
section

/-!
# The sibling identity on the entire tree

The ordered site pair can occur at arbitrary depth. Disjoint branches
commute with the corresponding generator. Ancestors see only the
classical generator on the input side.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsTree
open Finset TwistTree PrefixCoordinates TwoGroupsProjector TwoGroupsLines TwoGroupsAncestor

variable {k d u : ℕ} {b : Bool} {i j : Fin k} {q : ℝ} {W Z : O k d}

def Relation (q : ℝ) (b : Bool) (u : ℕ) (W : O k d) :=
  (2:ℂ) • (shift q k d b u * W) = traceValue q • (W * shift 1 k d b u)

theorem Relation.post (hw : Relation q b u W) (hz : Commute (shift q k d b u) Z) :
    Relation q b u (Z * W) := by
  rw [Relation,← mul_assoc,hz.eq,mul_assoc,← mul_smul_comm,hw,mul_smul_comm,mul_assoc]

theorem Relation.pre (hw : Relation q b u W) (hz : Commute (shift 1 k d b u) Z) :
    Relation q b u (W * Z) := by
  rw [Relation,← mul_assoc,← smul_mul_assoc,hw,smul_mul_assoc,mul_assoc,hz.eq,mul_assoc]

theorem Relation.pull (hw : Relation q b u W) (hU : W ∈ unitary (O k d)) :
    star W * shift q k d b u * W = (traceValue q / 2) • shift 1 k d b u := by
  apply smul_right_injective _ (two_ne_zero (α:=ℂ))
  dsimp only
  rw [mul_assoc,← mul_smul_comm,hw,mul_smul_comm,← mul_assoc,
    Unitary.star_mul_self_of_mem hU,one_mul,smul_smul,mul_div_cancel₀ _ (two_ne_zero (α:=ℂ))]

theorem here_sites {S : Type*} [DecidableEq S] {x y : S} {s : Site S}
    (hs : Sibling x y s) : x ∈ s.support ∧ y ∈ s.support := by
  induction hs with
  | here => simp [Site.support,Site.leaves]
  | left _ ih =>
    rw [Site.support_node]
    exact ⟨mem_union_left _ ih.1,mem_union_left _ ih.2⟩
  | right _ ih =>
    rw [Site.support_node]
    exact ⟨mem_union_right _ ih.1,mem_union_right _ ih.2⟩

theorem both_sites {s : Site (Sites k)} (hs : Sibling (first b i j) (second b i j) s) :
    (b,i) ∈ s.support ∧ (b,j) ∈ s.support := by
  cases b
  · exact here_sites hs
  · exact (here_sites hs).symm

variable [Nonempty (Fin d)] {t : TwistTree.Tree (univ : Finset (Fin d))}

theorem sibling (h : ℝ) (ht : TwoGroupsSibling.Ordered t) (hij : i.val+1 = j.val)
    {s : Site (Sites k)} (hs : Sibling (first b i j) (second b i j) s) (hv : s.Valid) :
    Relation (Real.exp (-Real.pi*h)) b i.val (eval Prod.fst h t s) := by
  induction hs with
  | here =>
    rw [eval,eval,eval,one_mul,one_mul]
    have hd : Disjoint ({first b i j} : Finset _) {second b i j} := by
      simpa using neq b hij
    have hc := cut_product Prod.fst h t hd
    have hm := intertwine (product_unitary hc) (Real.exp_pos _) hij (lines b hij ht hc)
    simpa only [Site.support,Site.leaves,List.toFinset_cons,List.toFinset_nil,
      insert_empty_eq,Relation] using hm
  | @left l r hs ih =>
    obtain ⟨hi,hj⟩ := both_sites hs
    rw [Site.valid_node] at hv
    have h1 := disjoint_left.mp hv.2.2 hi
    have h2 := disjoint_left.mp hv.2.2 hj
    rw [eval]
    exact ((ih hv.1).post (aside t h _ hij hv.2.1 h1 h2)).pre
      (ancestor hv.2.2 (cut_product _ _ _ hv.2.2) hij (iff_of_true hi hj) (iff_of_false h1 h2))
  | @right l r hs ih =>
    obtain ⟨hi,hj⟩ := both_sites hs
    rw [Site.valid_node] at hv
    have h1 := disjoint_left.mp hv.2.2.symm hi
    have h2 := disjoint_left.mp hv.2.2.symm hj
    rw [eval]
    exact ((ih hv.2.1).pre (aside t h _ hij hv.1 h1 h2)).pre
      (ancestor hv.2.2 (cut_product _ _ _ hv.2.2) hij (iff_of_false h1 h2) (iff_of_true hi hj))

end FourierSchur.TwoGroupsTree

end
end

-- Interaction Layer Route Shift
section

/-! Integer range tests and reversible alphabet shifts for one scan key. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open LabelRankBits (toWord toWord_cost narrow narrow_cost narrow_widen)
variable {w d n j : ℕ}

def same (x y : BitVec w) : Bool := !(x.ult y || y.ult x)

theorem same_true (x y : BitVec w) :
    same x y = true ↔ x.toNat = y.toNat := by
  simp [same,BitVec.ult_eq_decide]
  omega

theorem same_cost (w : ℕ) (y : BitVec w) :
    HasCost (fun x => same x y) (8*w+15) := by
  let h := HasCost.id (BitVec w)
  have b := HasCost.const (BitVec w) y
  exact (BitArithmetic.gate (fun u v => !(u || v)) ((unsigned w).comp (b.pair h))
    ((unsigned w).comp (h.pair b))).mono (by omega)

def differenceCost (w : ℕ) := 2 + 16*(w+1)^3 + 8*(w+1)^2

def fitsCard (j : ℕ) (r : Fields d) :=
  r.1 && same (r.2.2-r.2.1) (BitVec.ofNat (bits d) j)

theorem fitsCard_true {r : Fields d} (hj : j ≤ d) (h : r.2.1.toNat ≤ r.2.2.toNat) :
    fitsCard j r = true ↔ r.1 = true ∧ r.2.2.toNat - r.2.1.toNat = j := by
  have hp := capacity d
  rw [fitsCard,Bool.and_eq_true,same_true,BitVec.toNat_sub_of_le (show r.2.1 ≤ r.2.2 by rwa [BitVec.le_def]),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^bits d)]

def testCost (d : ℕ) := differenceCost (bits d) + (8*bits d+15) + 1

theorem fitsCard_cost (j d : ℕ) :
    HasCost (fun x : Fields d => fitsCard j x) (testCost d) := by
  let left := HasCost.fst Bool (BitVec (bits d) × BitVec (bits d))
  let right := HasCost.snd Bool (BitVec (bits d) × BitVec (bits d))
  have lo := (HasCost.fst _ _).comp right
  have hi := (HasCost.snd _ _).comp right
  have len := (ElementaryBits.subtract _).comp (hi.pair lo)
  have h := (same_cost _ (BitVec.ofNat (bits d) j)).comp len
  exact (BitArithmetic.gate (· && ·) left h).mono (by unfold testCost differenceCost; omega)

def down (x : Fin d) (lo : BitVec (bits d)) : Word (bits d) :=
  toWord (BitVec.ofNat (bits d) x.val - lo)

theorem down_val (x : Fin d) (lo : BitVec (bits d)) (h : lo.toNat ≤ x.val) :
    (down x lo).val = x.val-lo.toNat := by
  have hp := capacity d
  have he : (BitVec.ofNat (bits d) x.val).toNat = x.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change (BitVec.ofNat (bits d) x.val - lo).toNat = _
  rw [BitVec.toNat_sub_of_le (show lo ≤ BitVec.ofNat (bits d) x.val by rwa [BitVec.le_def,he]),he]

def downFee (d : ℕ) := bits d*2 + differenceCost (bits d)

theorem down_cost (d : ℕ) :
    HasCost (fun q : Fin d × BitVec (bits d) => down q.1 q.2) (downFee d) := by
  have a := (read_cost d).comp (HasCost.fst _ (BitVec (bits d)))
  have b := HasCost.snd (Fin d) (BitVec (bits d))
  exact ((toWord_cost _).comp ((ElementaryBits.subtract _).comp (a.pair b))).mono
    (by unfold downFee differenceCost; omega)

def digit (hj : 0 < j) (x : Word w) : Fin j :=
  narrow hj (toWord ((valBits x).setWidth (Nat.clog 2 j)))

theorem digit_eq (hj : 0 < j) (x : Word w) (a : Fin j) (h : x.val = a.val) :
    digit hj x = a := by
  have he : toWord ((valBits x).setWidth (Nat.clog 2 j)) = LabelRankBits.widen a := by
    apply Fin.ext
    change ((valBits x).setWidth (Nat.clog 2 j)).toNat = a.val
    rw [BitVec.toNat_setWidth,valBits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt x.isLt,h,
      Nat.mod_eq_of_lt (a.isLt.trans_le (Nat.le_pow_clog (by decide) j))]
  rw [digit,he,narrow_widen]

def digitFee (j : ℕ) := 9*Nat.clog 2 j+9

theorem digit_cost (hj : 0 < j) (w : ℕ) :
    HasCost (digit (w:=w) hj) (digitFee j) := by
  have h := (ElementaryBits.zero_extend w (Nat.clog 2 j)).comp (valBits_cost _)
  exact ((narrow_cost hj).comp ((toWord_cost _).comp h)).mono (by unfold digitFee; omega)

def up (hd : 0 < d) (x : Fin j) (lo : BitVec (bits d)) : Fin d :=
  digit hd (toWord ((toBits x).setWidth (bits d) + lo))

theorem up_eq (hd : 0 < d) (x : Fin j) (lo : BitVec (bits d))
    (a : Fin d) (h : x.val+lo.toNat = a.val) : up hd x lo = a := by
  apply digit_eq
  have hp := capacity d
  change ((toBits x).setWidth (bits d) + lo).toNat = _
  rw [BitVec.toNat_add,BitVec.toNat_setWidth,toBits_val,
    Nat.mod_eq_of_lt (by omega : x.val < 2^bits d),h,Nat.mod_eq_of_lt (by omega)]

def upFee (d : ℕ) := bits d*2 + 8*(bits d+1)^2 + digitFee d

theorem up_cost (hd : 0 < d) (j : ℕ) :
    HasCost (fun a : Fin j × BitVec (bits d) => up hd a.1 a.2) (upFee d) := by
  have hx : HasCost (fun x : Fin j => toBits x) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  have h := ((ElementaryBits.zero_extend _ (bits d)).comp hx).comp
    (HasCost.fst _ (BitVec (bits d)))
  have h' := (BitArithmetic.add _).comp (h.pair (HasCost.snd _ _))
  exact ((digit_cost hd _).comp ((toWord_cost _).comp h')).mono (by unfold upFee; omega)

end FourierSchur.InteractionLayerRoute

end
end

-- Seed Basis
section

/-! # Lemma 6.3. The wrapping tree sends the unweighted identity to the principal seed -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedBasis

open PrefixCoordinates SeedFrame SeedClassical SeedWrap HeckeTensor HeckeEncoding
open PhaseLogHecke PhaseLogImage TwistTree TwoGroupsSibling TwoGroupsWeights Matrix

variable {k d : ℕ} (T : Realization k d)

theorem principal_state (h : ℝ) (k d : ℕ) :
    pack (Hecke.vec (half k (principal (Real.exp (-Real.pi*h)) d))) =
      state (List.finRange k) (factors h d) (WithLp.toLp 2 fun _ => 1) := by
  apply PiLp.ext
  intro x
  change (half k (principal (Real.exp (-Real.pi*h)) d))
    (fun i => x (false,i)) (fun i => x (true,i)) = _
  rw [HeckeEncoding.half,HeckeTensor.D,Matrix.diagonal_apply,state_apply]
  have he : (List.finRange k).toFinset = Finset.univ := by ext; simp
  rw [he]
  split
  next h' => simp [pair,congrFun h',Hecke.weight,principal,factors]
  next h' =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h'
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pair,hi]),zero_mul]

theorem wrapped [Nonempty (Fin d)] (k : ℕ) (h : ℝ)
    {t : TwistTree.Tree (Finset.univ : Finset (Fin d))} (ht : Ordered t) :
    eval Prod.fst h t (wrap (List.finRange k)) (vec 1) =
      scalar h d ^ k • pack (Hecke.vec (half k (principal (Real.exp (-Real.pi*h)) d))) := by
  rw [vec_one,principal_state,matched h ht (List.nodup_finRange k) (fun _ _ _ _ _ => rfl),
    List.length_finRange]

theorem from_image {S : O k d} {t : ℝ} {v : V k d} {c : ℂ}
    (hS : S ∈ unitary (O k d)) (hv : P T v = v) (hc : c ≠ 0)
    (he : S v = c • pack (Hecke.vec (half k (principal t d)))) :
    Seed t ((op k d).symm S * atParameter T 0) := by
  let U := (op k d).symm S
  let A := atParameter T 0
  have hs : op k d U = S := (op k d).apply_symm_apply _
  have hp : op k d ((U*A)*(U*A)ᴴ) = S * P T * star S := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U A,map_mul,
      map_mul,← Matrix.star_eq_conjTranspose U,map_star,hs]
    rfl
  rw [Seed,Belongs,Matrix.mulVec_mulVec]
  apply pack_injective
  rw [← pack_mul,hp]
  apply smul_right_injective _ hc
  dsimp only
  rw [← map_smul,← he,← mul_apply_eq_comp,mul_assoc,Unitary.star_mul_self_of_mem hS,
    mul_one,mul_apply_eq_comp,hv]

end FourierSchur.SeedBasis

end
end

-- Seed Coupling
section

/-! # Lemma 6.3. Pair couplings on the matching vector -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedCoupling
open PrefixCoordinates PrefixWords SeedFrame SeedClassical MixedConnection
open HeckeTensor SiteConnection Finset TwistSites

variable {k d : ℕ} {b : Bool} {i j : Fin k}

def atom (d : ℕ) (r s : Sites k) : O k d :=
  omega (oriented Prod.fst r) (oriented Prod.fst s) univ

theorem atom_comm {r s : Sites k} (d : ℕ) (hrs : r ≠ s) :
    atom d r s = atom d s r :=
  omega_symm (oriented_commute Prod.fst hrs) _

theorem initial_cancel (r : Fin k) (u v : Fin d) :
    oriented Prod.fst (true,r) u v (vec (1 : Mat k d)) =
      -oriented Prod.fst (false,r) u v (vec (1 : Mat k d)) := by
  let l := (List.finRange k).erase r
  have hr : r ∉ l := by simp [l,(List.nodup_finRange k).mem_erase_iff]
  let f : V k d := WithLp.toLp 2 fun _ => 1
  have hf : Spectator f (r::l) := fun _ _ _ _ _ => rfl
  have he : vec (1 : Mat k d) = state (r::l) 1 f := by
    rw [vec_one]
    have hm : (r::l).toFinset = (List.finRange k).toFinset := by
      ext i
      by_cases hi : i = r
      · simp [hi]
      · simp [l,List.mem_erase_of_ne hi,hi]
    apply PiLp.ext
    intro x
    rw [state_apply,state_apply,hm]
  have hw := (SeedNeutral.frame hr hf).cup (by simp) u v
  rw [← SeedNeutral.vacuum hr] at hw
  simp only [block,Finset.sum_union (show Disjoint ({(false,r)} : Finset (Sites k))
    {(true,r)} by simp),Finset.sum_singleton,_root_.add_apply] at hw
  rw [he]
  exact eq_neg_of_add_eq_zero_right hw

theorem mixed (i j : Fin k) :
    atom d (false,i) (true,j) (vec 1) = -atom d (false,i) (false,j) (vec 1) := by
  simp only [atom,omega,_root_.sum_apply,mul_apply_eq_comp,initial_cancel,map_neg,Finset.sum_neg_distrib]

theorem coincide (i : Fin k) (v : V k d) :
    atom d (false,i) (false,i) v = (d:ℂ) • v := by
  apply PiLp.ext
  intro x
  simp only [atom,omega,oriented,Bool.false_eq_true,letter_product,↓reduceIte,
    _root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,letter_apply]
  simp [Finset.sum_ite_eq]

theorem same (T : Realization k d) (b : Bool) (hne : i ≠ j) :
    Commute (atom d (b,i) (b,j)) (P T) := by
  have ha : atom d (b,i) (b,j) ∈ algebra b k :=
    PrefixWords.pair d (by simp [positions]) (by simp [positions]) (by simp [hne])
  exact PrefixWords.mem.mp ha (P T) fun u _ => classical T b u

theorem initial (T : Realization k d) (i j : Fin k) :
    P T (atom d (false,i) (true,j) (vec 1)) = atom d (false,i) (true,j) (vec 1) := by
  rw [mixed,map_neg]
  by_cases h : i = j
  · subst j
    rw [coincide,map_smul,P_identity]
  · rw [← mul_apply_eq_comp,← (same T false h).eq,mul_apply_eq_comp,P_identity]

theorem letter_reindex (σ : Equiv.Perm (Sites k)) (M : O k d)
    (hm : ∀ f x, M f x = f (x ∘ σ)) (r : Sites k) (u v : Fin d) :
    letter r u v * M = M * letter (σ.symm r) u v := by
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro x
  have he := Function.update_comp_eq_of_injective x σ.injective (σ.symm r) v
  rw [Equiv.apply_symm_apply] at he
  rw [mul_apply_eq_comp,mul_apply_eq_comp,letter_apply,hm,hm,letter_apply,he,
    Function.comp_apply,Equiv.apply_symm_apply]

theorem covariant (p q : Fin k) (hpq : p.val+1 = q.val) (i j : Fin k) :
    atom d (false,i) (true,j) * G 1 k d false p.val =
      G 1 k d false p.val * atom d (false,Equiv.swap p q i) (true,j) := by
  let σ := Equiv.swap (false,p) (false,q)
  let M := G 1 k d false p.val
  have hm (f : V k d) (x : Sites k → Fin d) : M f x = f (x ∘ σ) := by
    simp [M,G_apply 1 false hpq,Hecke.diagonal,Hecke.exchange,σ]
  have h₁ : σ.symm (true,j) = (true,j) := by simp [σ,Equiv.swap_apply_def]
  have h₂ : σ.symm (false,i) = (false,Equiv.swap p q i) := by
    simp [σ,Equiv.swap_apply_def,apply_ite (fun z => (false,z))]
  change atom d (false,i) (true,j) * M = M * atom d (false,Equiv.swap p q i) (true,j)
  simp only [atom,omega,Finset.sum_mul,Finset.mul_sum,oriented,Bool.false_eq_true,if_false,
    if_true,Collective.dual]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_assoc,neg_mul,letter_reindex σ M hm,h₁,mul_neg,← mul_assoc,letter_reindex σ M hm,h₂]
  simp [mul_assoc]

end FourierSchur.SeedCoupling

end
end

-- Hodge Middle Base
section

/-! # D.3. Reversibly compute both halves, apply the sign, and erase the input -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeMiddle
open HodgeCode RectSpec Model NandCompiler BitCircuit RoutingCircuit
open HodgePhase (Reg)
variable {N d v s : ℕ}

abbrev Side (N d v : ℕ) := HodgeCode.Control N d v × Tableaux.Word N (d+N)

def start (p : Pair N d v) : Side N d v := (p.C,p.Z)
def stop (p : Pair N d v) : Side N d v := (p.C,p.Y)
def both (p : Pair N d v) : Reg N d v := (p.C,p.Y,p.Z)
def signOf (p : Pair N d v) : ℂ := kernel p.m p.u p.a p.b p.y p.z

def passage (N d v s : ℕ) :=
  192*s+3*(width (Side N d v)+width (Reg N d v))

def bill (N d v s : ℕ) :=
  passage N d v s + HodgePhase.cost N d v + passage N d v s

theorem entering (h : From (@start N d v) stop s) :
    Reach (fun p : Pair N d v => ket (code (start p))) (fun p : Pair N d v => ket (code (both p))) (passage N d v s) := by
  have hi := From.self (@start N d v)
  have hb := From.self (@both N d v)
  have hf : From (@start N d v) both s := hi.fst.pair (h.snd.pair hi.snd) |>.weaken (by omega)
  have hr : From (@both N d v) start 0 := hb.fst.pair hb.snd.snd
  exact Reach.of_from hf hr

theorem leaving (h : From (@stop N d v) start s) :
    Reach (fun p : Pair N d v => signOf p • ket (code (both p)))
      (fun p : Pair N d v => signOf p • ket (code (stop p))) (passage N d v s) := by
  have hi := From.self (@stop N d v)
  have hb := From.self (@both N d v)
  have hf : From (@stop N d v) both s := hi.fst.pair (hi.snd.pair h.snd) |>.weaken (by omega)
  have hr : From (@both N d v) stop 0 := hb.fst.pair hb.snd.fst
  obtain ⟨W,hx,hy,h₁,h₂,c,hc,he⟩ := (Reach.of_from hf hr).symm
  refine ⟨W,hx,hy,h₁,h₂,c,hc,fun p => ?_⟩
  rw [map_smul,map_smul,he,map_smul]

theorem assemble (hf : From (@stop N d v) start s) (hr : From (@start N d v) stop s) :
    Reach (fun p : Pair N d v => ket (code (start p)))
      (fun p : Pair N d v => signOf p • ket (code (stop p))) (bill N d v s) :=
  ((entering hr).trans (HodgePhase.reach N d v)).trans (leaving hf)

theorem widths (hd : d ≤ N) (hv : v ≤ N) :
    width (Side N d v)+width (Reg N d v) ≤ 32*(N+1)*(Nat.clog 2 (N+1)+1)^3 := by
  let a := Nat.clog 2 (N+1)
  let L := a+1
  have hp : 2*N ≤ 2^L := by
    dsimp [L,a]
    rw [pow_succ]
    have hn := Nat.le_pow_clog (by decide : 1 < 2) (N+1)
    omega
  have hd' : Nat.clog 2 (d+N) ≤ L := Nat.clog_le_of_le_pow (by omega)
  have hv' : Nat.clog 2 (v+N) ≤ L := Nat.clog_le_of_le_pow (by omega)
  have ht : a+1 ≤ L^3 := Nat.le_self_pow (by decide) _
  have h₁ := Nat.mul_le_mul_left N (hd'.trans ht)
  have h₂ := Nat.mul_le_mul_left N (hv'.trans ht)
  have hw (n : ℕ) : width (Fin n) = Nat.clog 2 n := rfl
  simp only [Side,Reg,HodgeCode.Control,Tableaux.Word,width_product,width_function,Fintype.card_fin,hw]
  change (a + (N*_ + (N*_ + (N*_+N*_))) + N*_) +
    (a + (N*_ + (N*_ + (N*_+N*_))) + (N*_ + N*_)) ≤ 32*(N+1)*L^3
  nlinarith only [ht,h₁,h₂,Nat.zero_le a,Nat.zero_le (N*L^3)]

theorem bill_le (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (hs : s ≤ 10000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3) :
    bill N d v s ≤ 10000000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 := by
  have h₁ : d ≤ N := hN.symm ▸ Nat.le_mul_of_pos_right d hv
  have h₂ : v ≤ N := hN.symm ▸ Nat.le_mul_of_pos_left v (by omega : 0 < d)
  have hw := widths h₁ h₂
  have hp := HodgePhase.cost_le h₁ h₂
  unfold bill passage
  nlinarith only [hw,hs,hp,Nat.zero_le ((N+1)*(Nat.clog 2 (N+1)+1)^3)]

end FourierSchur.HodgeMiddle

end
end

-- Rect Registers
section

/-! # Lemma 5.2. Register interfaces for a coherent rectangular call -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RectRegisters
open Tableaux Model NandCompiler RectSpec
open BitCircuit (code)

variable {N d v : ℕ}

abbrev W (N : ℕ) := (FourierCode.code N).wires
abbrev A (N d : ℕ) := BitCircuit.width (Fin (N+1)) + CosetCode.n N d
abbrev B (N d : ℕ) := BitCircuit.width (Fin (N+1)) + (CosetCode.n N (d+N) + W N)

def pad (l : Fin (N+1)) (x : Word l.val d) : Word N (d+N) :=
  fun i => if hi : i.val < l.val then Fin.castLE (Nat.le_add_right d N) (x ⟨i.val,hi⟩)
    else Fin.natAdd d i

def fj (l : Fin (N+1)) {s : Shape l.val} (μ : Word l.val d) (T P : SYT s) : Bits (B N d) :=
  join (code l) (join (code (pad l μ)) ((FourierCode.code N).output ⟨l,s,T,P⟩))

def basis (hd : 2 ≤ d) (l : Fin (N+1)) (L : SchurLabel l.val d) : Space (A N d) :=
  ∑ x, Canonical.basis L x • ket (SchurFront.variableWord hd l x)

def image (l : Fin (N+1)) (L : SchurLabel l.val d) : Space (B N d) :=
  ∑ T : SYT L.1, ((Canonical.vectors L.1 L.2.1).coeff T:ℂ) •
    ket (fj l (SchurBasis.μ L.2.1).val T L.2.2)

abbrev Branch (N d v : ℕ) :=
  {i : Σ l : Fin (N+1), SchurLabel l.val d // width i.2.1 ≤ v}

def src (hd : 2 ≤ d) (i : Branch N d v) := basis hd i.val.1 i.val.2
def dst (i : Branch N d v) := image i.val.1 i.val.2

/-- Full completion data. No choice function for shapes enters an implemented circuit. -/
structure Item (N d v : ℕ) where
  l : Fin (N+1)
  r : Shape l.val
  hd : height r ≤ d
  hv : width r ≤ v
  P : SYT r
  Q : SYT r
  n : ℕ
  size : l.val+n = N
  L : RectSpec.Layout n P hd hv

namespace Item
variable (i : Item N d v)
def last : Fin (N+1) := ⟨i.l.val+i.n,by rw [i.size]; omega⟩
def input : Bits (W N) := (FourierCode.code N).output ⟨i.l,i.r,i.P,i.Q⟩
def copyQ : Bits (W N) := (FourierCode.code N).output ⟨i.l,i.r,i.Q,i.Q⟩
def top := HighestWeight.highest i.L.R i.L.hr
def first : Bits (B N d) :=
  fj i.last (SchurBasis.μ i.top).val (standardize i.top) i.L.S
def ms := RectImage.blocks i.L
def us := RectImage.tail i.L
def a := rows i.L.C i.hd
def b := RectImage.bottom i.L
def short : Fin (N+1) := ⟨i.n,by have := i.size; omega⟩
def metaData :=
  (i.l,pad i.l i.ms,pad i.short i.us,pad i.l i.a,pad i.short i.b)
def tag := join i.copyQ (code i.metaData)
def final (hd : 2 ≤ d) : Space (A N d + A N d) :=
  ∑ x, ∑ y, RectTrace.W1 i.P i.Q i.hd x y •
    ket (join (SchurFront.variableWord hd i.l x) (SchurFront.variableWord hd i.l y))
end Item

end FourierSchur.RectRegisters

end
end

-- Cut Law
section

/-! # Iterated residual measurements -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open HeckeEncoding (Labels)
open HeckeSplit (Residual)
open AlphabetMask (Mask)
open AlphabetRestriction (lengths lengths_zero lengths_mono)
open PathMarginals (turn)
open ThresholdProject (chosenMask)

variable {k d c m r : ℕ}

/-- Conditional expectation under the successive single-letter kernels. -/
def expect (q : ℝ) (d : ℕ) (g : RowCut.Shape → ℝ) : ℕ → RowCut.Shape → ℝ
  | 0, l => g l
  | r+1, l => ∑ u ∈ RowCut.supportSet (d+r) l, RowCut.prob (d+r) q l u * expect q d g r u

def input (f : ℕ) (b : Bool) (p : Labels k c) : RowCut.Shape :=
  lengths (YoungPrefix.shape (Nat.min_le_right f k) (turn b p).2.1)

def time (f : ℕ) (u : Mask k r m) : ℕ :=
  (Finset.univ.filter (fun a => ∃ i : Fin k, i.val < f ∧ u.val i = Sum.inr a)).card

def output (f : ℕ) (b : Bool) (z : Residual k r d) : RowCut.Shape :=
  input (time f (chosenMask b z.1)) b z.2

end FourierSchur.CutLaw

end
end

-- Cut Width Joint
section

/-! # The joint Cartan component in the auxiliary split of Lemma 5.6

Embed two tensor algebras on disjoint contiguous intervals, then compute
the joint character of the two path projections and the central projection
onto the sum of their highest weights. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthJoint
open Tableaux HeckeTensor HeckeCharacter Matrix ResidualTrace
open HighestWeight (shapeWeight shapeWeight_antitone)
open ThresholdPullback (appendWords)

variable {k n m d : ℕ} {t : ℝ}

def Restricts {I : Type} (J : I → Word k d → Word m d) (X : Mat m d) (U : Mat k d) : Prop :=
  ∀ i f, (X *ᵥ f) ∘ J i = U *ᵥ (f ∘ J i)

theorem extends_interval {I : Type} (ht : 0 < t) (J : I → Word k d → Word m d)
    (e : Fin k → Fin m)
    (hs : ∀ i j : Fin k, i.val+1 = j.val → (e i).val+1 = (e j).val)
    (hj : ∀ z x i, J z x (e i) = x i)
    (he : ∀ z x i j, Hecke.exchange (e i) (e j) (J z x) = J z (Hecke.exchange i j x))
    (A : Blocks k) :
    ∃ B : Blocks m, Restricts J (lift m d t B) (lift k d t A) := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family t k)) :=
    HeckeUnits.generated ht k ▸ Algebra.mem_top
  induction hA using Algebra.adjoin_induction with
  | mem X h =>
    obtain ⟨u,rfl⟩ := h
    rw [lift_generator _ _ ht]
    by_cases hu : u+1 < k
    · let i : Fin k := ⟨u,by omega⟩
      let j : Fin k := ⟨u+1,hu⟩
      have hi : i.val+1 = j.val := rfl
      refine ⟨HeckeForm.family t m (e i).val,?_⟩
      intro z f
      change _ = family t k d i.val *ᵥ _
      rw [lift_generator _ _ ht, family_adj _ _ (hs i j hi), family_adj _ _ hi,
        LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      funext x
      simp [Hecke.tensor_apply,hj,he]
    · refine ⟨1,?_⟩
      rw [map_one, (HeckeTensor.relations ht k d).outside _ (by omega)]
      intro z f
      rw [one_mulVec,one_mulVec]
  | algebraMap r =>
    refine ⟨algebraMap ℂ _ r,?_⟩
    rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    intro z f
    rw [smul_mulVec,smul_mulVec,one_mulVec,one_mulVec]
    rfl
  | add A B _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    refine ⟨a+b,?_⟩
    intro z f
    rw [map_add,map_add,add_mulVec,add_mulVec,← ha,← hb]
    rfl
  | mul A B _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    refine ⟨a*b,?_⟩
    intro z f
    rw [map_mul,map_mul,← mulVec_mulVec,← mulVec_mulVec,ha,hb]

theorem extend_left (ht : 0 < t) (d n : ℕ) (A : Blocks k) :
    ∃ B : Blocks (k+n), Restricts (fun z x => Fin.append x z)
      (lift (k+n) d t B) (lift k d t A) := by
  refine extends_interval ht (I:=Word n d) (fun z x => Fin.append x z) (Fin.castAdd n)
    (fun _ _ h => h) (fun z x i => Fin.append_left x z i) ?_ A
  intro z x i j
  funext a
  obtain ⟨b|b,rfl⟩ := finSumFinEquiv.surjective a
  · change Fin.append x z (Equiv.swap (Fin.castAdd n i) (Fin.castAdd n j) (Fin.castAdd n b)) =
      Fin.append _ _ (Fin.castAdd n b)
    have h (p q : Fin k) : Fin.castAdd n p = Fin.castAdd n q ↔ p = q :=
      ⟨fun hx => Fin.ext (congrArg (@Fin.val (k+n)) hx),congrArg _⟩
    rw [Fin.append_left]
    simp only [Hecke.exchange, Function.comp_apply, Equiv.swap_apply_def, h]
    split_ifs <;> exact Fin.append_left _ _ _
  · have h (p : Fin k) : Fin.natAdd k b ≠ Fin.castAdd n p := by
      intro hx
      have hh := congrArg Fin.val hx
      change k+b.val = p.val at hh
      omega
    change Fin.append x z (Equiv.swap _ _ (Fin.natAdd k b)) = Fin.append _ _ (Fin.natAdd k b)
    rw [Equiv.swap_apply_of_ne_of_ne (h i) (h j), Fin.append_right, Fin.append_right]

theorem extend_right (ht : 0 < t) (d k : ℕ) (A : Blocks n) :
    ∃ B : Blocks (k+n), Restricts (fun x z => Fin.append x z)
      (lift (k+n) d t B) (lift n d t A) := by
  refine extends_interval ht (I:=Word k d) (fun x z => Fin.append x z) (Fin.natAdd k)
    (fun i j h => by simp; omega) (fun x z i => Fin.append_right x z i) ?_ A
  intro x z i j
  funext a
  obtain ⟨b|b,rfl⟩ := finSumFinEquiv.surjective a
  · have h (p : Fin n) : Fin.castAdd n b ≠ Fin.natAdd k p := by
      intro hx
      have hh := congrArg Fin.val hx
      change b.val = k+p.val at hh
      omega
    change Fin.append x z (Equiv.swap _ _ (Fin.castAdd n b)) = Fin.append _ _ (Fin.castAdd n b)
    rw [Equiv.swap_apply_of_ne_of_ne (h i) (h j), Fin.append_left, Fin.append_left]
  · change Fin.append x z (Equiv.swap (Fin.natAdd k i) (Fin.natAdd k j) (Fin.natAdd k b)) =
      Fin.append _ _ (Fin.natAdd k b)
    have h (p q : Fin n) : Fin.natAdd k p = Fin.natAdd k q ↔ p = q :=
      ⟨fun hx => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (k+n)) hx)),congrArg _⟩
    rw [Fin.append_right]
    simp only [Hecke.exchange,Function.comp_apply,Equiv.swap_apply_def,h]
    split_ifs <;> exact Fin.append_right _ _ _

theorem diagonal_entry {X Y : Mat (k+n) d} {U : Mat k d} {V : Mat n d}
    (hx : Restricts (fun z x => Fin.append x z) X U)
    (hy : Restricts (fun x z => Fin.append x z) Y V)
    (x y : Word k d) (z w : Word n d) :
    (X * Y) (Fin.append x z) (Fin.append y w) = U x y * V z w := by
  have hpair (u : Word k d) (v : Word n d) :
      Fin.append u v = Fin.append y w ↔ (u,v) = (y,w) := by
    change appendWords k n d (u,v) = appendWords k n d (y,w) ↔ _
    exact (appendWords k n d).injective.eq_iff
  have he : (fun a => Y a (Fin.append y w)) ∘ (fun u => Fin.append u z) =
      Pi.single y (V z w) := by
    funext u
    have he' := congrFun (hy u (Pi.single (Fin.append y w) 1)) z
    rw [Matrix.mulVec_single_one] at he'
    rw [Function.comp_apply]
    change Y (Fin.append u z) (Fin.append y w) = _
    rw [show Y (Fin.append u z) (Fin.append y w) = _ from he']
    by_cases h : u = y
    · subst u
      have e : (Pi.single (Fin.append y w) 1 : Word (k+n) d → ℂ) ∘ (fun v => Fin.append y v) =
          Pi.single w 1 := by
        funext v
        simp [Pi.single_apply,hpair]
      rw [e, Matrix.mulVec_single_one,Pi.single_eq_same]
      rfl
    · have e : (Pi.single (Fin.append y w) 1 : Word (k+n) d → ℂ) ∘ (fun v => Fin.append u v) =
          0 := by
        funext v
        simp [hpair,h]
      rw [e, Matrix.mulVec_zero, Pi.single_eq_of_ne h]
      rfl
  have h := congrFun (hx z (fun a => Y a (Fin.append y w))) x
  rw [he, Matrix.mulVec_single] at h
  exact h

theorem separated_trace {X Y : Mat (k+n) d} {U : Mat k d} {V : Mat n d}
    (hx : Restricts (fun z x => Fin.append x z) X U)
    (hy : Restricts (fun x z => Fin.append x z) Y V) (v : Fin d → ℂ) :
    (D (k+n) v * (X*Y)).trace = (D k v * U).trace * (D n v * V).trace := by
  rw [Matrix.trace, ← Equiv.sum_comp (appendWords k n d),Fintype.sum_prod_type,
    Matrix.trace,Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change (D (k+n) v * (X*Y)) (Fin.append x z) (Fin.append x z) = _
  simp only [D, Matrix.diagonal_mul, Matrix.diag_apply, diagonal_entry hx hy]
  have he : Hecke.weight v (Fin.append x z) = Hecke.weight v x * Hecke.weight v z := by
    unfold Hecke.weight
    rw [Fin.prod_univ_add]
    simp
  rw [he]
  ring

def parallel (U : Mat k d) (V : Mat n d) : Mat (k+n) d :=
  Matrix.of fun x y => U (x ∘ Fin.castAdd n) (y ∘ Fin.castAdd n) *
    V (x ∘ Fin.natAdd k) (y ∘ Fin.natAdd k)

theorem parallel_entry (U : Mat k d) (V : Mat n d) (x y : Word k d) (z w : Word n d) :
    parallel U V (Fin.append x z) (Fin.append y w) = U x y * V z w := by
  simp [parallel, Function.comp_def]

theorem parallel_mem (ht : 0 < t) (d : ℕ) (A : Blocks k) (B : Blocks n) :
    ∃ C : Blocks (k+n), lift (k+n) d t C = parallel (lift k d t A) (lift n d t B) ∧
      ∀ v : Fin d → ℂ, (D (k+n) v * lift (k+n) d t C).trace =
        (D k v * lift k d t A).trace * (D n v * lift n d t B).trace := by
  obtain ⟨X,hX⟩ := extend_left ht d n A
  obtain ⟨Y,hY⟩ := extend_right ht d k B
  refine ⟨X*Y,?_,?_⟩
  · rw [map_mul]
    ext x y
    obtain ⟨⟨a,b⟩,rfl⟩ := (appendWords k n d).surjective x
    obtain ⟨⟨c,e⟩,rfl⟩ := (appendWords k n d).surjective y
    exact (diagonal_entry hX hY a c b e).trans (parallel_entry _ _ _ _ _ _).symm
  · intro v
    rw [map_mul]
    exact separated_trace hX hY v

theorem parallel_mul (U X : Mat k d) (V Y : Mat n d) :
    parallel U V * parallel X Y = parallel (U*X) (V*Y) := by
  ext a b
  obtain ⟨⟨x,z⟩,rfl⟩ := (appendWords k n d).surjective a
  obtain ⟨⟨y,w⟩,rfl⟩ := (appendWords k n d).surjective b
  rw [Matrix.mul_apply, ← Equiv.sum_comp (appendWords k n d), Fintype.sum_prod_type]
  simp only [appendWords, Equiv.coe_fn_mk, parallel_entry, Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem parallel_star (U : Mat k d) (V : Mat n d) :
    (parallel U V)ᴴ = parallel Uᴴ Vᴴ := by
  ext
  simp [parallel]

theorem central (t : ℝ) (A : Blocks k) (a : Fin d → ℕ) :
    Commute (lift k d t (select k a)) (lift k d t A) := by
  change lift k d t (select k a) * lift k d t A = _
  rw [← map_mul, ← map_mul]
  congr 1
  funext s
  simp only [select,Pi.mul_apply]
  split <;> simp

variable {a : Shape k} {b : Shape n} {s : Shape (k+n)}

/-- The disjoint path projections acting simultaneously on two blocks. -/
def pair (d : ℕ) (t : ℝ) (P : SYT a) (Q : SYT b) : Mat (k+n) d :=
  parallel (lift k d t (unit P P)) (lift n d t (unit Q Q))

/-- Intersection with total type s. -/
def joint (d : ℕ) (t : ℝ) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) : Mat (k+n) d :=
  lift (k+n) d t (select (k+n) (shapeWeight s d)) * pair d t P Q

theorem joint_idem (ht : 0 < t) (d : ℕ) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    IsIdempotentElem (joint d t P Q s) := by
  obtain ⟨A,hA,_⟩ := parallel_mem ht d (unit P P) (unit Q Q)
  have hm : IsIdempotentElem (pair d t P Q) := by
    change parallel _ _ * parallel _ _ = _
    rw [parallel_mul,unit_product,unit_product]
    rfl
  have hc := central t A (shapeWeight s d)
  rw [hA] at hc
  exact (select_idem _ _ _).mul_of_commute hc hm

theorem joint_star (ht : 0 < t) (d : ℕ) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    (joint d t P Q s)ᴴ = joint d t P Q s := by
  obtain ⟨A,hA,_⟩ := parallel_mem ht d (unit P P) (unit Q Q)
  have hc := central t A (shapeWeight s d)
  rw [hA] at hc
  rw [joint,pair,Matrix.conjTranspose_mul,parallel_star,unit_star _ ht,unit_star _ ht,
    select_star ht, hc.eq]

theorem joint_character (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) (v : Fin d → ℂ) :
    (D (k+n) v * joint d t P Q s).trace = character s v := by
  obtain ⟨A,hA,htr⟩ := parallel_mem ht d (unit P P) (unit Q Q)
  have hcoeff := CutWidthCartan.cartan_sum ht (shapeWeight_antitone a d) hb A (by
    intro x
    rw [htr x,trace_path ht,trace_path ht,character_eq_schur a ha])
  rw [joint,pair,← hA, trace_select ht, character_eq_schur s hs, hsum, hcoeff, one_mul]

theorem joint_rank (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) :
    Module.finrank ℂ (LinearMap.range (joint d t P Q s).toLin') = Fintype.card (SSYT s d) := by
  have hi : IsIdempotentElem (joint d t P Q s).toLin' := by
    change (joint d t P Q s).toLin'.comp (joint d t P Q s).toLin' = _
    rw [← Matrix.toLin'_mul, (joint_idem ht d P Q s).eq]
  have he := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
  have ht' := joint_character ht ha hb hs hsum P Q (fun _ => 1)
  have h1 : D (k+n) (fun _ : Fin d => (1:ℂ)) = 1 := by
    simp [D, Hecke.weight, ← Matrix.diagonal_one]
  rw [h1,one_mul] at ht'
  have hh : character s (fun _ : Fin d => (1:ℂ)) = (Fintype.card (SSYT s d) : ℂ) := by
    simp [character]
  rw [Matrix.trace_toLin'_eq, ht', hh] at he
  exact_mod_cast he.symm

/-- The selected summand exists for every positive t, including the
classical specialization. -/
theorem joint_nonzero (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) : joint d t P Q s ≠ 0 := by
  have hn : Nonempty (SSYT s d) := ⟨HighestWeight.highest s hs⟩
  have he := joint_rank ht ha hb hs hsum P Q
  intro h
  rw [h] at he
  have he' := Fintype.card_pos (α := SSYT s d)
  rw [← he] at he'
  have hzero : (0 : Mat (k+n) d).toLin' = 0 := map_zero _
  rw [hzero, LinearMap.range_zero, finrank_bot] at he'
  exact Nat.lt_irrefl 0 he'

end FourierSchur.CutWidthJoint

end
end

-- Query Capacity Pack Lookup
section

/-! # Section 6.1. Slot correspondence before the capacity sort -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingRecord QueryScan
variable {n d b w t : ℕ} (z : Input n w)

def nth (i : Fin n) (c : Bool) (p : ℕ) (h : p < freq z i c) : Fin n :=
  (rank_filled (strand z i c) p h).choose

theorem nth_spec (i : Fin n) (c : Bool) (p : ℕ) (h : p < freq z i c) :
    (z (nth z i c p h)).1 = (z i).1 ∧ (z (nth z i c p h)).2 = c ∧
      QueryScan.pos z (nth z i c p h) = p := by
  obtain ⟨hm,he⟩ := (rank_filled (strand z i c) p h).choose_spec
  obtain ⟨u,v⟩ := (mem_strand z i _ c).mp hm
  exact ⟨u,v,(strand_rank z hm).symm.trans he⟩

def entry (x : Letters n b) (i : Fin n) (c : Bool) (p : ℕ) : Bool × Word b :=
  if h : p < freq z i c then (true,x (nth z i c p h)) else (false,0)

theorem read_eq (x : Letters n b) (i j : Fin n) (c : Bool)
    (h : row (marks z) j = row (marks z) i) :
    read (marks z) x c j = entry z x i c (QueryScan.pos z j) := by
  unfold entry
  split
  · rename_i hp
    obtain ⟨u,v,r⟩ := nth_spec z i c _ hp
    apply read_hit (valid z) x (((row_iff z _ _).mpr u).trans h.symm) _ v
    apply Fin.ext
    rw [pos_val,pos_val,r]
  · rename_i hp
    apply read_miss
    intro k hk he hc
    have u := (row_iff z _ _).mp (hk.trans h)
    have hm := (mem_strand z i k c).mpr ⟨u,hc⟩
    apply hp
    rw [← pos_val,← he,pos_val,← strand_rank z hm]
    exact rank_bound hm

theorem pair_len (i : Fin n) : extent (marks z) (pair z i) = QueryScan.len z i := by
  have e : name (valid z) i = pair z i := Fin.ext (row_val z i)
  rw [← e,extent_name,len_val]

theorem payload_eq (x : Letters n b) (i : Fin n) (p : ℕ) (hp : p < QueryScan.len z i) :
    payload (valid z) x (pair z i) p =
      pairCode b (entry z x i false p, entry z x i true p) := by
  let a : Live (marks z) := ⟨pair z i,⟨p,by rw [pair_len]; exact hp⟩⟩
  have ha : ref (valid z) (place (valid z) a) = a := (cover (valid z) a).choose_spec.1
  have he : row (marks z) (place (valid z) a) = row (marks z) i := by
    apply Fin.ext
    rw [row_val z i]
    exact congrArg (fun q : Live (marks z) => q.1.val) ha
  have hr : QueryScan.pos z (place (valid z) a) = p := by
    rw [← pos_val]
    exact congrArg (fun q : Live (marks z) => q.2.val) ha
  refine (payload_at (valid z) x a).trans ?_
  rw [column,read_eq z x i _ false he,read_eq z x i _ true he,hr]

theorem recorded_length (key : Seq n d → Input n w) (τ : Model.Bits t)
    (u : Seq n d) (i : Fin n) :
    (records key τ u).2.1.len (pair (key u) i) = QueryScan.len (key u) i :=
  pair_len (key u) i

theorem recorded_pair (key : Seq n d → Input n w) (τ : Model.Bits t)
    (u : Seq n d) (i : Fin n) (p : ℕ) (hp : p < QueryScan.len (key u) i) :
    (records key τ u).2.2 (pair (key u) i) p =
      pairCode (Nat.clog 2 d) (entry (key u) (digits u) i false p,
        entry (key u) (digits u) i true p) :=
  payload_eq (key u) _ i p hp

theorem fixed (key : Seq n d → Input n w) (τ : Model.Bits t)
    {u v : Seq n d} (h : key u = key v) :
    (records key τ v).1 = (records key τ u).1 ∧
      (records key τ v).2.1 =
        CapacityPayload.write (records key τ u).2.1 (records key τ v).2.2 := by
  have e (x y : Input n w) (he : x = y) :
      NandCompiler.join τ (code (annotations y)) = NandCompiler.join τ (code (annotations x)) ∧
        layout (valid y) (digits v) = CapacityPayload.write (layout (valid x) (digits u))
          (layout (valid y) (digits v)).value := by
    subst y
    exact ⟨rfl,rfl⟩
  exact e _ _ h

theorem recorded_update (key : Seq n d → Input n w) (τ : Model.Bits t)
    {u v : Seq n d} (h : key u = key v) :
    QueryPhysical.initial (records key τ v) =
      QueryPhysical.initial ((records key τ u).1,(records key τ u).2.1,
        (records key τ v).2.2) := by
  obtain ⟨r,s⟩ := fixed key τ h
  unfold QueryPhysical.initial
  rw [r,s]
  rfl

theorem word_zero (b : ℕ) : code (0 : Word b) = NandCompiler.zeros _ := by
  funext i
  rw [SortedJoin.code_word]
  simp [NandCompiler.zeros]

theorem product_zero {A B : Type} [Encoding A] [Encoding B] {x : A} {y : B}
    (hx : code x = NandCompiler.zeros _) (hy : code y = NandCompiler.zeros _) :
    code (x,y) = NandCompiler.zeros _ := by
  have h : code (x,y) = NandCompiler.join (code x) (code y) := GridFlagAux.code_pair x y
  rw [h,hx,hy]
  funext i
  rw [join_at]
  split <;> rfl

theorem pair_zero (b : ℕ) : pairCode b ((false,0),(false,0)) = 0 := by
  have h : code false = NandCompiler.zeros _ := rfl
  apply (RectMark.digits (bits b)).injective
  change RectMark.digits (bits b) ((RectMark.digits (bits b)).symm
    (code (((false,0),(false,0)) : CellPair b))) = _
  rw [Equiv.apply_symm_apply,product_zero (product_zero h (word_zero b))
    (product_zero h (word_zero b))]
  funext i
  exact (congrFun (word_zero (bits b)) (Fin.cast (SortedJoin.width_word (bits b)).symm i)).symm

theorem past_end (x : Letters n b) (i : Fin n) (c : Bool) (p : ℕ)
    (hp : QueryScan.len z i ≤ p) : entry z x i c p = (false,0) := by
  have h : freq z i c ≤ QueryScan.len z i := by
    cases c
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [entry,dif_neg (not_lt.mpr (h.trans hp))]

theorem slots (key : Seq n d → Input n w) (τ : Model.Bits t)
    (u : Seq n d) (i : Fin n) (p : ℕ) :
    let y := records key τ u
    let ℓ := CapacityPayload.write y.2.1 y.2.2
    (ofLex (ofLex (ofLex (Capacity.slot ℓ (pair (key u) i) p)).2).2).2 =
      pairCode (Nat.clog 2 d) (entry (key u) (digits u) i false p,
        entry (key u) (digits u) i true p) := by
  change (if p < (records key τ u).2.1.len (pair (key u) i) then
    (records key τ u).2.2 (pair (key u) i) p else 0) = _
  rw [recorded_length]
  split
  · rename_i h
    exact recorded_pair _ _ _ _ _ h
  · rename_i h
    rw [past_end _ _ _ _ _ (not_lt.mp h),past_end _ _ _ _ _ (not_lt.mp h),pair_zero]

theorem bounded {M : ℕ} (key : Seq n d → Input n w) (τ : Model.Bits t)
    (u : Seq n d) (h : ∀ i, QueryScan.len (key u) i ≤ M) :
    ∀ j, (records key τ u).2.1.len j ≤ M := by
  intro j
  change extent (marks (key u)) j ≤ M
  rw [extent,len_val]
  split
  · exact h j
  · exact Nat.zero_le _

theorem sorted_payload {M K : ℕ}
    (key : Seq (2*M) d → Input (2*M) w) (τ : Model.Bits t)
    (u : Seq (2*M) d) (i : Fin (2*M))
    (h : ∀ j, QueryScan.len (key u) j ≤ M)
    (hK : K ∈ QueryCapacity.buckets M)
    (hi : pair (key u) i ∈ QueryCapacity.bucket M (records key τ u).2.1.len K)
    (p : ℕ) (hp : p < K) :
    let y := records key τ u
    let r := pair (key u) i
    let j := CapacityOrder.rank y.2.1 (QueryCapacity.stride K) r
    j < 4*M/K ∧
      ∃ q : Fin (CapacityCircuit.N (2*M)), q.val = j * QueryCapacity.stride K + p ∧
        (ofLex (ofLex (ofLex
          (((CapacityPayload.replace y.2.1 y.2.2).2 (QueryCapacity.bank hK)).1 q)).2).2).2 =
        pairCode (Nat.clog 2 d) (entry (key u) (digits u) i false p,
          entry (key u) (digits u) i true p) := by
  let y := records key τ u
  let r := pair (key u) i
  have hl := bounded key τ u h
  have hr := QueryCapacity.index_bound y.2.1 hl hK r hi
  refine ⟨hr.1,⟨_,hr.2 p (hp.trans_le (QueryCapacity.bucket_spec hK).2.1)⟩,rfl,?_⟩
  rw [QueryCapacity.routed_letter y.2.1 hl hK r hi y.2.2 p hp]
  exact slots key τ u i p

end FourierSchur.QueryCapacityPack

end
end

-- Row Halving Scale Bill
section

/-! The placement, conjugation and adjoint closure of a slot library.
There is no increase in device price or call dimension. The certificate
records the order of the actual subcircuits, including in the adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryPhysical
open Model Control
variable {k n t g R : ℕ} {lib : Library} {l : List ℕ} {c : Circuit k}

inductive Extended (lib : Library) : ∀ n : ℕ, ℕ → Circuit n → Prop
  | seed {n b : ℕ} {c : Circuit n} (hc : lib n b c) : Extended lib n b c
  | inverse {n b : ℕ} {c : Circuit n} (hc : Extended lib n b c) :
      Extended lib n b (Model.dagger c)
  | conjugate {n b : ℕ} {c : Circuit n} (hc : Extended lib n b c) :
      Extended lib n b (c.map QuerySegmentsConjugate.gate)
  | layout {n k a b : ℕ} (e : Layout n k a) {c : Circuit k} (hc : Extended lib k b c) :
      Extended lib n b (Control.place e c)

theorem extended_priced (hr : Priced lib R) : Priced (Extended lib) R := by
  intro n b c hc
  induction hc with
  | seed hx => exact hr _ _ _ hx
  | inverse hx ih => rw [dagger_cost]; exact ih
  | conjugate hx ih => rw [List.length_map]; exact ih
  | layout e hx ih => rw [place_length]; exact ih

namespace Billed

theorem extend (h : Billed lib c g l) : Billed (Extended lib) c g l := by
  induction h with
  | gates c => exact .gates c
  | call hc => exact .call (.seed hc)
  | seq _ _ ih ik => exact .seq ih ik

theorem dagger (h : Billed (Extended lib) c g l) :
    Billed (Extended lib) (Model.dagger c) g l.reverse := by
  induction h with
  | gates c => simpa only [dagger_cost,List.reverse_nil] using
      (Billed.gates (lib:=Extended lib) (Model.dagger c))
  | call hc => exact .call (.inverse hc)
  | seq _ _ ih ik =>
    rw [Model.dagger,List.reverse_append,List.map_append,List.reverse_append,Nat.add_comm]
    exact .seq ik ih

theorem conjugate (h : Billed (Extended lib) c g l) :
    Billed (Extended lib) (c.map QuerySegmentsConjugate.gate) g l := by
  induction h with
  | gates c => simpa only [List.length_map] using
      (Billed.gates (lib:=Extended lib) (c.map QuerySegmentsConjugate.gate))
  | call hc => exact .call (.conjugate hc)
  | seq _ _ ih ik => rw [List.map_append]; exact .seq ih ik

theorem place (h : Billed (Extended lib) c g l) (e : Layout n k t) :
    Billed (Extended lib) (Control.place e c) g l := by
  induction h with
  | gates c => simpa only [place_length] using
      (Billed.gates (lib:=Extended lib) (Control.place e c))
  | call hc => exact .call (.layout e hc)
  | seq _ _ ih ik => rw [Control.place,List.map_append]; exact .seq ih ik

theorem pad (h : Billed (Extended lib) c g l) (hk : k ≤ n) :
    ∃ d : Circuit n, d.length = c.length ∧ Billed (Extended lib) d g l ∧
      ∀ v, run d (ReachPad hk v) = ReachPad hk (run c v) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact ⟨Control.place (flat k a) c,place_length _ _,h.place _,fun v => by
    rw [ReachPad_add]; exact CountLayout.active (flat k a) c v⟩

end Billed
end FourierSchur.QueryPhysical

end
end

-- Count Full
section

/-! # Lemma E.2. Physical finite occupation encoder on the full subspace

The array labels carry no promise beyond the stated total degree bound.
The ideal output is a coherent sum of normalized cell integrals, evaluated
at all physical addresses by 'CountEncoding.image_at'. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.CountFull
open Model Control BitCircuit GridFlagAux
open ExactThree (ket zeroBits ket_norm)
open CountEncoding
open CountEncoder (fee fee_growth encode)
open LinearOccupationParallel
open LinearOccupationArray (N B)
open Finset
open scoped Classical

variable {a m κ t : ℕ} {A C c L ε : ℝ}

open MeasureTheory ShearCells

/-- The continuous occupation embedding Bₐ before sampling. -/
def wave (α : Occ a → ℂ) (z : Coord a → ℂ) :=
  ∑ u, α u * Shears.array u.val z

/-- Every physical coordinate agrees with normalized cell averaging Eₐ
on the coherent superposition, including cells at the signed wrap. -/
theorem image_integral (α : Occ a → ℂ) (k : Code (2^(2*κ)) (Coord a)) :
    CountEncoding.image κ α (address a κ k) =
      CellPermutation.sample (Grid.spacing (2^(2*κ)) ^ (a^2)) (boxC k) (wave α) := by
  have hf : volume (boxC k) ≠ ⊤ := by
    rw [volume_box]
    exact ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hi (u : Occ a) : IntegrableOn (fun z => α u * Shears.array u.val z) (boxC k) :=
    (CellPermutation.local_integrable hf (Shears.array_memLp _)).const_mul _
  rw [image_at,CellPermutation.sample]
  unfold wave
  rw [integral_finsetSum _ (fun u _ => hi u),Finset.mul_sum,Complex.ofReal_pow,inv_pow]
  exact Finset.sum_congr rfl fun _ _ => by rw [integral_const_mul]; ring

theorem input_norm (κ t : ℕ) (α : Occ a → ℂ) :
    ‖input κ t α‖ = Real.sqrt (∑ u, ‖α u‖^2) := by
  let n := N (a^2) κ+t
  let b := B (a^2)
  let f : Occ a → Bits b := fun u => code (register u)
  have hf : Function.Injective f := fun _ _ h => register_inj (Encoding.inj h)
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),← (split (flat n b)).norm_map,PiLp.norm_sq_eq_of_L2]
  have hz (i : Bits b) : split (flat n b) (input κ t α) i =
      ∑ u, α u • if i = f u then ket (zeroBits n) else 0 := by
    rw [input,map_sum,WithLp.ofLp_sum,Finset.sum_apply]
    simp only [map_smul,PiLp.smul_apply,branch_at]
    rfl
  rw [← sum_subset (subset_univ (univ.image f)) ?_,sum_image hf.injOn]
  · refine sum_congr rfl fun x hx => ?_
    rw [hz,sum_eq_single_of_mem x hx]
    · rw [if_pos rfl,norm_smul,ket_norm,mul_one]
    · intro j _ hj
      rw [if_neg (hf.ne hj.symm),smul_zero]
  · intro i _ hi
    rw [hz,sum_eq_zero]
    · simp
    · intro x hx
      rw [if_neg (fun h => hi (mem_image.mpr ⟨x,hx,h.symm⟩)),smul_zero]

theorem empty (κ : ℕ) (S : Finset (Labels 0)) :
    ∃ H : Circuit (N 0 κ+0+B 0), H.length = 0 ∧ ∀ β : Labels 0 → ℂ,
      run H (∑ x ∈ S, β x • branch (code x) (ket (zeroBits (N 0 κ+0)))) =
        branch (zeroBits (B 0)) (clean (N 0 κ) 0 (∑ x ∈ S, β x • CountArray.output κ x)) := by
  obtain ⟨H,hH,h⟩ := LinearOccupationArray.prepare_zero κ S
  have hz (x : Labels 0) : code x = zeroBits (B 0) := by
    funext j
    have h₀ : B 0 = 0 := by simp [B, Labels]
    have hj : j.val < B 0 := j.isLt
    omega
  refine ⟨H,hH,fun β => (h β).trans ?_⟩
  rw [map_sum,map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [hz,map_smul,map_smul]
  rfl

theorem all_sizes (hκ : 2 ≤ κ) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (h : (m:ℝ) ≤ Real.exp (2*c*L)) (hk : CountBudget.slope A c * L ≤ (κ:ℝ))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ m*fee κ ∧ ∃ H : Circuit (N m κ+t+B m), H.length ≤ m*fee κ ∧
      (dagger H).length ≤ m*fee κ ∧ ∀ α : Labels m → ℂ,
      ‖run H (∑ x ∈ S, α x • branch (code x) (ket (zeroBits (N m κ+t)))) -
        branch (zeroBits (B m)) (clean (N m κ) t (∑ x ∈ S, α x • CountArray.output κ x))‖ ≤
          Real.exp (-A*L) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  by_cases hm : 0 < m
  · exact encode hm hκ (Real.exp_le_one_iff.mpr (by nlinarith))
      (CountRates.exponential hm hL h hk) S hv
  · have : m = 0 := by omega
    subst m
    obtain ⟨H,hH,he⟩ := empty κ S
    refine ⟨0,by simp,H,by simp [hH],by simp [dagger_cost,hH],?_⟩
    intro α
    rw [he,sub_self,norm_zero]
    positivity

def threshold (A c : ℝ) := max 2 (CountBudget.slope A c)

def precision (C L : ℝ) := ⌈C * L⌉₊

def polynomial (a : ℕ) (C L : ℝ) := (a:ℝ)^2 * (fee 1:ℝ) * ((C+2)*L)^22

theorem resources (a : ℕ) (hC : 2 ≤ C) (hL : 1 ≤ L) :
    ((a^2 * fee (precision C L) : ℕ):ℝ) ≤ polynomial a C L := by
  have hu : (precision C L : ℝ)+1 ≤ (C+2)*L := by
    have h : (precision C L : ℝ) < C*L+1 := Nat.ceil_lt_add_one (by nlinarith)
    linarith
  have hv := Nat.mul_le_mul_left (a^2) (fee_growth.le (precision C L))
  refine (Nat.cast_le (α:=ℝ) |>.mpr hv).trans ?_
  unfold polynomial
  push_cast
  rw [← mul_assoc]
  have hpos : 0 ≤ (precision C L:ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hw := pow_le_pow_left₀ hpos hu 22
  exact mul_le_mul_of_nonneg_left hw
    (mul_nonneg (sq_nonneg (a:ℝ)) (Nat.cast_nonneg (fee 1)))

theorem schedule (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (a:ℝ) ≤ Real.exp (c*L))
    (hC : threshold A c ≤ C) :
    ∃ t : ℕ, (t:ℝ) ≤ polynomial a C L ∧
      ∃ H : Circuit (size a (precision C L) t), (H.length:ℝ) ≤ polynomial a C L ∧
        ((dagger H).length:ℝ) ≤ polynomial a C L ∧
        ∀ α : Occ a → ℂ,
          ‖run H (input (precision C L) t α) - desired (precision C L) t α‖ ≤
            Real.exp (-A*L) * Real.sqrt (∑ u, ‖α u‖^2) := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hC
  have h₃ : C*L ≤ (precision C L : ℝ) := Nat.le_ceil _
  have hk : 2 ≤ precision C L := by
    exact_mod_cast (show (2:ℝ) ≤ (precision C L : ℝ) by nlinarith)
  have hm : ((a^2:ℕ):ℝ) ≤ Real.exp (2*c*L) := by
    rw [show 2*c*L = c*L+c*L by ring, Real.exp_add,Nat.cast_pow,sq]
    gcongr
  have hs := (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L by linarith)).trans h₃
  obtain ⟨t,ht,H,hH,hi,he⟩ := all_sizes hk hA hL hm hs (allLabels a) all_valid
  have hu := resources a h₁ hL
  exact ⟨t,(Nat.cast_le.mpr ht).trans hu,H,(Nat.cast_le.mpr hH).trans hu,
    (Nat.cast_le.mpr hi).trans hu,transfer H he⟩

/-- Spectator registers may contain arbitrary coherent correlations. -/
def Reference (H : Circuit (size a κ t)) (ε : ℝ) : Prop :=
  ∀ {n r : ℕ} (e : Layout n (size a κ t) r) (v : Bits r → Occ a → ℂ),
    ‖run (place e H) ((split e).symm (WithLp.toLp 2 (fun j => input κ t (v j)))) -
      (split e).symm (WithLp.toLp 2 (fun j => desired κ t (v j)))‖ ≤
      ε * Real.sqrt (∑ j, ∑ u, ‖v j u‖^2) ∧
    ‖run (dagger (place e H)) ((split e).symm (WithLp.toLp 2 (fun j => desired κ t (v j)))) -
      (split e).symm (WithLp.toLp 2 (fun j => input κ t (v j)))‖ ≤
      ε * Real.sqrt (∑ j, ∑ u, ‖v j u‖^2)

theorem lemma_E_2 (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (a:ℝ) ≤ Real.exp (c*L))
    (hC : threshold A c ≤ C) :
    ∃ t : ℕ, (t:ℝ) ≤ polynomial a C L ∧
      ∃ H : Circuit (size a (precision C L) t), (H.length:ℝ) ≤ polynomial a C L ∧
        ((dagger H).length:ℝ) ≤ polynomial a C L ∧ Reference H (Real.exp (-A*L)) ∧
        ∀ α : Occ a → ℂ, ‖input (precision C L) t α‖ = 1 →
          ‖run H (input (precision C L) t α) - desired (precision C L) t α‖ ≤
            Real.exp (-A*L) ∧
          ‖run (dagger H) (desired (precision C L) t α) - input (precision C L) t α‖ ≤
            Real.exp (-A*L) := by
  obtain ⟨t,ht,H,hH,hi,he⟩ := schedule hA hL ha hC
  refine ⟨t,ht,H,hH,hi,?_,?_⟩
  · intro n r e v
    have hv := LinearOccupationArray.reference univ (input _ _) (desired _ _) H
      (Real.exp_pos _).le he e v
    exact ⟨hv,(LinearOccupationArray.reverse _ _ _).trans_le hv⟩
  · intro α hα
    have hu := he α
    rw [← input_norm (precision C L) t α, hα,mul_one] at hu
    exact ⟨hu,(LinearOccupationArray.reverse _ _ _).trans_le hu⟩

end FourierSchur.CountFull

end
end

-- Shear End Budget
section

/-! # E.3, full gate and wire budgets

The count encoder is used twice, once in each direction. We charge all
wires including the retained Hamiltonian, both arrays, counts and all
workspace. The degree of the polynomial in precision is 22.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearEndBudget

open ShearEndWires ShearGatesBudget CountEncoder
open LinearOccupationSort (bits)
open LinearOccupationArray (N B)

variable {n p κ t a : ℕ} {τ K : ℝ}

def bound (K τ : ℝ) (n p κ : ℕ) := K * (n:ℝ)^τ * (parameter n p κ:ℝ)^22

def constant (K : ℝ) := K + 2*(7+2*(fee 1:ℝ))

theorem labels_bits (n : ℕ) : bits (modes n) ≤ 2 + Nat.clog 2 n * 2 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_mul]
  unfold modes
  rw [← mul_assoc, show (2:ℕ)*2 = 2^2 by decide]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _)

theorem width_eq (n p κ : ℕ) :
    N (modes n) κ + B (modes n) + controlWidth n p =
      modes n * (4*κ + bits (modes n) + p) := by
  rw [show controlWidth n p = n^2*p + n^2*p from IntegerGates.width_inputs _ _]
  change Fintype.card (Fin (modes n)) * (2*κ+2*κ) +
    Fintype.card (Fin (modes n)) * bits (modes n) + (n^2*p + n^2*p) = _
  rw [Fintype.card_fin]
  unfold modes
  ring

theorem small_charge (n p κ : ℕ) :
    N (modes n) κ + B (modes n) + controlWidth n p + 2 * (modes n * fee κ) ≤
      modes n * ((7 + 2*fee 1)*parameter n p κ ^ 22) := by
  rw [width_eq, mul_left_comm 2, ← mul_add]
  apply Nat.mul_le_mul_left
  have hp : 1 ≤ parameter n p κ := by unfold parameter; omega
  have hl : 4*κ + bits (modes n) + p ≤ 7*parameter n p κ := by
    unfold parameter
    have := labels_bits n
    omega
  have hm : parameter n p κ ≤ parameter n p κ ^ 22 :=
    Nat.le_self_pow (by decide) _
  have hf := (fee_growth.le κ).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show κ+1 ≤ parameter n p κ by
      unfold parameter; omega) 22))
  rw [add_mul, mul_assoc 2]
  exact Nat.add_le_add (hl.trans (Nat.mul_le_mul_left _ hm)) (Nat.mul_le_mul_left _ hf)

theorem constant_pos (hK : 0 < K) : 0 < constant K := by
  have h (f : ℕ) : 0 < K + 2 * (7 + 2*(f:ℝ)) := by positivity
  exact h (fee 1)

theorem charge (hn : 1 ≤ n) (hτ : Rank.omega < τ) (hK : 0 < K) :
    ((N (modes n) κ + B (modes n) + controlWidth n p + 2*(modes n * fee κ) : ℕ) : ℝ) +
      budget K τ n p κ ≤ bound (constant K) τ n p κ := by
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : (n:ℝ)^2 ≤ (n:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num; linarith [Rank.two_le_omega])
  have h₃ : 1 ≤ (parameter n p κ:ℝ) := by
    exact_mod_cast (show 1 ≤ parameter n p κ by unfold parameter; omega)
  have hs : ((N (modes n) κ + B (modes n) + controlWidth n p + 2*(modes n * fee κ) : ℕ) : ℝ) ≤
      2 * (n:ℝ)^2 * ((7+2*(fee 1:ℝ)) * (parameter n p κ:ℝ)^22) := by
    exact_mod_cast small_charge n p κ
  have nn (f g : ℕ) : 0 ≤ (7 + 2*(f:ℝ)) * (g:ℝ)^22 := by positivity
  calc
    _ ≤ 2 * (n:ℝ)^τ * ((7+2*(fee 1:ℝ)) * (parameter n p κ:ℝ)^22) +
        K * (n:ℝ)^τ * (parameter n p κ:ℝ)^22 := by
      apply add_le_add
      · apply hs.trans
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
          (by norm_num : (0:ℝ) ≤ 2)) (nn (fee 1) (parameter n p κ))
      · unfold budget
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₃ (by decide)) (by positivity)
    _ = _ := by unfold bound constant; ring

theorem price {j s : ℕ} (hn : 1 ≤ n) (hτ : Rank.omega < τ) (hK : 0 < K)
    (ht : t ≤ modes n * fee κ) (hj : j ≤ modes n * fee κ)
    (ha : (a:ℝ) ≤ budget K τ n p κ) (hs : (s:ℝ) ≤ budget K τ n p κ) :
    ((N (modes n) κ + t + B (modes n) + controlWidth n p + a : ℕ) : ℝ) ≤
      bound (constant K) τ n p κ ∧
    ((2*j+s : ℕ):ℝ) ≤ bound (constant K) τ n p κ := by
  constructor
  · rw [Nat.cast_add]
    exact (add_le_add (Nat.cast_le.mpr (by omega)) ha).trans (charge hn hτ hK)
  · rw [Nat.cast_add]
    exact (add_le_add (Nat.cast_le.mpr (by omega)) hs).trans (charge hn hτ hK)

end FourierSchur.ShearEndBudget

end
end

-- Shear End Encoder
section

/-! # E.3, applying the occupation encoder once to both arrays

The second half of the occupations is zero. The actual E.2 encoder
therefore prepares the vacuum in parallel with the occupied array.
The count wires of that half start and finish at zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.ShearEndEncoder

open Model Finset Real
open ShearGatesReference ShearEndWires ShearEndAggregate
open LinearOccupationParallel
open LinearOccupationArray (B N)

variable {n κ t : ℕ} {A c L : ℝ}

def threshold (A c : ℝ) := max 2
  (max (CountBudget.slope (A+2) (c+1)) (ShearGatesDecay.slope A c))

theorem threshold_bound (hL : 1 ≤ L) (hk : threshold A c * L ≤ (κ:ℝ)) :
    2 ≤ κ ∧ CountBudget.slope (A+2) (c+1) * L ≤ (κ:ℝ) ∧
      ShearGatesDecay.slope A c * L ≤ (κ:ℝ) := by
  have hl : 0 ≤ L := by linarith
  unfold threshold at hk
  rw [max_mul_of_nonneg _ _ hl, max_mul_of_nonneg _ _ hl] at hk
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨h₁,h₂,h₃⟩ := hk
  exact ⟨by exact_mod_cast (show (2:ℝ) ≤ κ by linarith),h₂,h₃⟩

theorem room (hL : 1 ≤ L) (hn : (n:ℝ) ≤ exp (c*L)) :
    (modes n:ℝ) ≤ exp (2*(c+1)*L) := by
  rw [show 2*(c+1)*L = 2*L + c*L + c*L by ring, exp_add,exp_add]
  have he : 2 ≤ exp (2*L) := by linarith [Real.add_one_le_exp (2*L)]
  unfold modes
  push_cast
  rw [sq,← mul_assoc]
  gcongr

theorem spare (hL : 1 ≤ L) (A : ℝ) :
    exp (-(A+2)*L) ≤ exp (-A*L)/5 := by
  have he : 5 ≤ exp (2*L) := by
    rw [two_mul,exp_add]
    have : 5/2 ≤ exp L := by
      linarith [exp_le_exp.mpr hL, exp_one_gt_d9]
    nlinarith
  rw [show -(A+2)*L = -A*L - 2*L by ring,exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) he

def Tested (s : Finset (Levels n)) (δ : ℝ) (J : Circuit (SumWidth n κ t)) : Prop :=
  ∀ x : Levels n → ℂ, ‖run J (start κ t s x) - stored κ t s x‖ ≤
    δ * Real.sqrt (∑ u ∈ s, ‖x u‖^2)

def extendBy (s : Finset (Levels n)) (x : Levels n → ℂ) (v : Labels (modes n)) :=
  ∑ u ∈ s, if label u = v then x u else 0

theorem inject (hn : 1 ≤ n) {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) :
    Set.InjOn (label (n:=n)) s := by
  exact fun u hu v hv => label_inj hn u v (hs u hu) (hs v hv)

theorem extension (hn : 1 ≤ n) {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) (u : Levels n) (hu : u ∈ s) : extendBy s x (label u) = x u := by
  rw [extendBy, sum_eq_single_of_mem u hu,if_pos rfl]
  exact fun v hv hne => if_neg fun hh => hne (inject hn hs hv hu hh)

theorem reindex {X : Type} [AddCommMonoid X] (hn : 1 ≤ n)
    {s : Finset (Levels n)} (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) (f : Labels (modes n) → ℂ → X) :
    ∑ v ∈ s.image label, f v (extendBy s x v) = ∑ u ∈ s, f (label u) (x u) := by
  rw [sum_image (inject hn hs)]
  exact sum_congr rfl fun u hu => by rw [extension hn hs x u hu]

theorem physical (hn : 1 ≤ n) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ exp (c*L)) (hk : threshold A c * L ≤ (κ:ℝ))
    (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2) :
    ∃ t, t ≤ modes n * CountEncoder.fee κ ∧ ∃ J : Circuit (SumWidth n κ t),
      J.length ≤ modes n * CountEncoder.fee κ ∧
      Tested (κ:=κ) (t:=t) s (exp (-A*L)/5) J := by
  have hm : 1 < modes n := by unfold modes; nlinarith
  have hv : ∀ z ∈ s.image label, valid z := by
    intro z h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact label_valid hn u (hs u hu)
  obtain ⟨hκ,hb,_⟩ := threshold_bound hL hk
  obtain ⟨t,ht,J,hj,_,he⟩ := CountEncoder.physical hm hκ (by linarith : 0 ≤ A+2)
    hL (room hL ha) hb (s.image label) hv
  refine ⟨t,ht,J,hj,?_⟩
  intro x
  have h := he (extendBy s x)
  have h₁ := reindex hn hs x (fun v y => y • GridFlagAux.branch (BitCircuit.code v)
    (ExactThree.ket (ExactThree.zeroBits (N (modes n) κ + t))))
  have h₂ := reindex hn hs x (fun v y => y • CountArray.output κ v)
  have h₃ := reindex hn hs x (fun _ y => ‖y‖^2)
  rw [h₁,h₂,h₃] at h
  exact h.trans (mul_le_mul_of_nonneg_right (spare hL A) (Real.sqrt_nonneg _))

end FourierSchur.ShearEndEncoder

end
end

-- Refine Input
section

/-! # Algorithm 4.2. From retained labels to the input of C.1
The same list constructor works for cell contents and for numbered
positions in the sorted sequence of letters. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineInput
open BitCircuit RoutingCircuit RefineCode

variable {n d h L : ℕ}

theorem site_controls (_hn : 2 ≤ n) (_hd : 2 ≤ d) (_hN : 32*n ≤ 2^L) :
    From (fun l : Label n d => data l) (fun l => ((sites l).letter,(sites l).col))
      (n*Nat.clog 2 d*cost.eval L) :=
  (sites_key _ _).weaken (Nat.zero_le _)

theorem consecutive_key (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    From (fun l : Label n d => data l)
      (fun l => ((consecutive l).letter,(consecutive l).col)) (2*cap n d L) := by
  let K : Keys n 0 := fun _ => ⟨0,by simp⟩
  let src := fun l : Label n d => data l
  have a := sites_key n d
  have hq := (From.self src).map (HasCost.const _ K)
  have hc := (From.self src).map (HasCost.const _ (id : Fin n → Fin n))
  have h₁ := a.fst.pair (a.snd.pair (hq.pair a.fst))
  have h₂ := h₁.trans (RefineSort.sort sites (fun _ => K) (fun l => (sites l).letter))
  simp only [sorted_letters] at h₂
  have hs := cap_sort hd hN (show 0 ≤ 4*L by omega)
    (show width (Fin d) ≤ Nat.clog 2 d + 6*L+4 from by
      change Nat.clog 2 d ≤ _; omega)
  have := cap_low hn hd L
  exact (h₂.pair hc).weaken (by omega)

theorem consecutive_controls (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    From (fun l : Label n d => data l)
      (fun l => ((consecutive l).letter,(consecutive l).col)) (n*Nat.clog 2 d*cost.eval L) :=
  (consecutive_key hn hd hN).weaken (by rw [cost_eq]; omega)

abbrev Pair (n d h : ℕ) := Label n d × Keys n h

def keys (z : Pair n d h) := (data z.1,z.2)

def gather (A : Label n d → Sites n d) (L : ℕ) (z : Pair n d h) :=
  (((A z.1).letter,(A z.1).col),z.2,fun i => tick n L ((A z.1).pos i))

theorem gather_cost (A : Label n d → Sites n d)
    (hk : From (fun l => data l) (fun l => ((A l).letter,(A l).col)) (2*cap n d L))
    (ht : From (fun l => data l) (fun l i => tick n L ((A l).pos i)) (cap n d L)) :
    From (@keys n d h) (gather A L) (3*cap n d L) := by
  let z := From.self (@keys n d h)
  have a := z.fst.trans (hk.restrict (fun i : Pair n d h => i.1))
  have b := z.fst.trans (ht.restrict (fun i : Pair n d h => i.1))
  exact (a.pair (z.snd.pair b)).weaken (by omega)

theorem arrange (A : Label n d → Sites n d) (L : ℕ) :
    From (gather (h:=h) A L)
      (fun z => ((A z.1).letter,(A z.1).col,z.2,row (A z.1) z.2 L)) 0 := by
  have g := From.self (gather (h:=h) A L)
  have hr : From (gather (h:=h) A L) (fun z => row (A z.1) z.2 L) 0 := by
    apply From.wires
    intro i
    exact ((g.fst.fst.get i).pair (g.snd.fst.get i)).pair (g.snd.snd.get i)
  exact g.fst.fst.pair (g.fst.snd.pair (g.snd.fst.pair hr))

theorem input_cost (A : Label n d → Sites n d)
    (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L)
    (hk : From (fun l => data l) (fun l => ((A l).letter,(A l).col)) (2*cap n d L))
    (ht : From (fun l => data l) (fun l i => tick n L ((A l).pos i)) (cap n d L)) :
    From (@keys n d h)
      (fun z => CBuildLists.encoded (RefineLists.lists (A z.1) z.2) L)
      (n*Nat.clog 2 d*cost.eval L) := by
  let u := fun z : Pair n d h => A z.1
  let q := fun z : Pair n d h => z.2
  have hs := RefineSort.sort u q (fun z => row (u z) (q z) L)
  have hr := (gather_cost (h:=h) A hk ht).trans (arrange A L)
  refine (((hr.trans hs).trans (decode u q L))).weaken ?_
  have h₁ := cap_sort hd hN hh (record_width hh d)
  have h₂ := cap_flags hd n hh
  rw [cost_eq]
  omega

theorem site_input (_hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L) :
    From (fun z : Label n d × Keys n h => (data z.1,z.2))
      (fun z => CBuildLists.encoded (RefineLists.lists (sites z.1) z.2) L)
      (n*Nat.clog 2 d*cost.eval L) := by
  exact input_cost sites hd hN hh ((sites_key _ _).weaken (Nat.zero_le _))
    ((site_ticks hN).weaken (cap_ticks hd n L))

theorem consecutive_input (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L) :
    From (fun z : Label n d × Keys n h => (data z.1,z.2))
      (fun z => CBuildLists.encoded (RefineLists.lists (consecutive z.1) z.2) L)
      (n*Nat.clog 2 d*cost.eval L) := by
  exact input_cost consecutive hd hN hh (consecutive_key hn hd hN)
    ((consecutive_ticks _ _ _).weaken ((by decide : 2 ≤ 4).trans (cap_low hn hd L)))

end FourierSchur.RefineInput

end
end

-- C Build Decode
section

/-! C.4. Exact decoding of the finite signed blocks. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildDecode
open CBuildBase CBuildBand CBuildFixed CBuildValues CBuildBlocks
open CBuildLists (Context)
open CFourSlots CFourKernel
open CFourCoeff (Deg)
open ElementaryFixed (val ofNatWord)
open CFourNumeric (L_pos)
variable {m L : ℕ} {A : Sites m L} {y : Fin m → Context L} {i : Fin m}

theorem grid (L : ℕ) : CFourNumeric.budget L ≤ (2:ℝ)^p L := by
  rw [CBuildCorrect.grid]
  exact pow_le_pow_right₀ (by norm_num) (by unfold p; omega)

theorem neg_base (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (c : Bool) :
    val (0 - base L c (y i)) = -val (base L c (y i)) := by
  apply neg_eq
  apply le_trans _ (grid L)
  have h := CBuildCorrect.valid A y hy
  exact CBuildModel.bound_perturb (CFourNumeric.budget_two A.large)
    (h.exp i c) (CFourCoeff.exp_budget A i c)

theorem neg_coeff (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (c b : Bool)
    (s : Code L) (a : Deg L) :
    val (0 - coeff L c b s a (y i)) = -val (coeff L c b s a (y i)) := by
  apply neg_eq
  apply le_trans _ (grid L)
  let j : (↑(Finset.univ : Finset (Fin m))) := ⟨i,Finset.mem_univ _⟩
  have h := CBuildModel.tap_bound A (weights y) Finset.univ (CBuildCorrect.valid A y hy)
    (j,c) (j,b,s,a)
  simp only [CBuildModel.taps,Matrix.of_apply,if_true,pow_one] at h
  exact h

theorem neg_power (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (b : Bool) (a : Deg L) :
    val (0 - ofNatWord (p L) ((y i b).1.1.2 a)) = -CFourCoeff.power A b i a := by
  have hp : val (ofNatWord (p L) ((y i b).1.1.2 a)) = CFourCoeff.power A b i a := by
    rw [ElementaryFixed.val_ofNatWord (CBuildPower.power_le (L_pos A.large)),(hy i b).2.1]
    simp [CFourCoeff.power]
  rw [neg_eq,hp]
  rw [hp]
  exact (CFourCoeff.power_budget A b i a).trans (grid L)

set_option maxHeartbeats 900000 in
theorem home_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) (h : Option Bool) :
    CTwoRound.decode (home L h (y i)) = (band A (weights y)).diag i h := by
  ext x z
  rcases x with (_|c|⟨b,s,a⟩) <;> rcases z with (_|d|⟨b',t,a'⟩) <;>
    simp only [CTwoRound.decode,band,Matrix.of_apply,home,localEntry,weights,
      neg_base hy,neg_coeff hy,zero_eq] <;>
    split_ifs <;> simp only [neg_power hy,one_eq,half_eq (L_pos A.large),zero_eq,neg_zero]

theorem adjacent {x : Context L} (hx : CBuildLists.Valid A i x) (j : Fin m) (d : Bool)
    (h : ∀ c, rank c i = rank c j + 1 ↔ c = d) :
    CTwoRound.decode (nextTo L d x) = Matrix.of (nearEntry A i j) := by
  ext u v
  rcases u with (_|c|⟨b,s,a⟩) <;> rcases v with (_|e|⟨c,t,a'⟩) <;>
    simp only [CTwoRound.decode,Matrix.of_apply,nextTo,nearEntry,zero_eq]
  by_cases he : c = d
  · rw [(hx c).2.2.2.1 j ((h c).mpr he) t s]
    simp only [h,he,decide_eq_true_eq]
    split_ifs <;> simp only [minus_eq,zero_eq,neg_zero] <;> tauto
  · simp [h,he,val]

theorem boundary {x : Context L} (hx : CBuildLists.Valid A i x) (d : Bool)
    (h : rank d i = 0) :
    CTwoRound.decode (nextTo L d x) = 0 := by
  ext u v
  rcases u with (_|c|⟨b,s,a⟩) <;> rcases v with (_|e|⟨c,t,a'⟩) <;>
    simp only [CTwoRound.decode,Matrix.of_apply,nextTo,zero_eq,Matrix.zero_apply]
  by_cases he : c = d
  · subst c
    simp [(hx d).2.2.2.2 h,val]
  · simp [he,val]

theorem lower_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) :
    CTwoRound.decode (nextTo L true (y i)) =
      if i.val = 0 then 0 else (band A (weights y)).lo i := by
  split
  · exact boundary (hy i) true (by simp [rank]; omega)
  simp only [band,dif_pos (show 0 < i.val by omega)]
  apply adjacent (hy i)
  intro c
  cases c <;> simp [rank] <;> omega

theorem upper_eq (hy : ∀ i, CBuildLists.Valid A i (y i)) (i : Fin m) :
    CTwoRound.decode (nextTo L false (y i)) =
      if i.val + 1 = m then 0 else (band A (weights y)).hi i := by
  split
  · exact boundary (hy i) false (by simp [rank]; omega)
  simp only [band,dif_pos (show i.val + 1 < m by omega)]
  apply adjacent (hy i)
  intro c
  cases c <;> simp [rank] <;> omega

end FourierSchur.CBuildDecode

end
end

-- C Build Lists
section

/-! Both directional scans are shared. Each site reads its own state and its
neighboring state through wires. No scan is repeated for individual targets. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildLists
open COneLaw CBuildBase CFourKernel CFourSlots CFourCoeff CBuildScan
variable {m n L : ℕ}

open Polynomial BitCircuit

def tablePrice : Polynomial ℕ := CBuildScan.budget + 2 + ((X+1)*3+1)^2 * 3

def budget : Polynomial ℕ := 2 * (CBuildPower.budget + CBuildScan.allBudget + tablePrice)

theorem tablePrice_eval (L : ℕ) :
    tablePrice.eval L = CBuildScan.budget.eval L + 2 + width (Code L → Code L → Bool)*3 := by
  simp [tablePrice,show width Bool = 1 from rfl,sq]

theorem chain_one_cost (L : ℕ) (b : Bool) (i : Fin m) :
    HasCost (fun x => chain m L b x i) (CBuildPower.budget.eval L) := by
  have hi := (HasCost.id (RawInput m L)).get i
  have ht := ((HasCost.fst (Bool → Tick L) (Bool → Bool)).comp hi).get b
  have hf := ((HasCost.snd (Bool → Tick L) (Bool → Bool)).comp hi).get b
  have hz := ((CBuildPower.site_cost L).comp ht).pair hf
  simp only [zero_add, add_zero] at hz
  exact hz

theorem chain_cost (m L : ℕ) (b : Bool) :
    HasCost (chain m L b) (m * CBuildPower.budget.eval L) := by
  have h := HasCost.tabulate (f := fun i x => chain m L b x i) (chain_one_cost L b)
  rw [Fintype.card_fin] at h
  exact h

theorem snapshot_cost (m L : ℕ) (b : Bool) :
    HasCost (snapshot m L b) (m * CBuildScan.allBudget.eval L) := by
  have h := (HasCost.id _).pair (CBuildScan.all_cost m L b)
  rw [zero_add] at h
  exact h

theorem record_cost (L : ℕ) (b : Bool) (i : Fin m) :
    HasCost (record m L b i) (tablePrice.eval L) := by
  have hi := (HasCost.fst (CBuildScan.Chain m L) (Fin m → SlotState L)).get i
  have hq := HasCost.snd (CBuildScan.Chain m L) (Fin m → SlotState L)
  have hz := (HasCost.fst (SiteInfo L) Bool).comp hi
  have hf := (HasCost.snd (SiteInfo L) Bool).comp hi
  have hr := (CBuildScan.route_cost L).comp ((hq.get (previous b i)).pair hz)
  have h0 := HasCost.const (Bundle m L) (fun _ _ : Code L => false)
  have ht := (RoutingCircuit.select (Code L → Code L → Bool)).comp (hf.pair (hr.pair h0))
  have h := (hz.pair (hq.get i)).pair ht
  simp only [zero_add] at h
  rw [tablePrice_eval]
  exact h

theorem directional_cost (m L : ℕ) (b : Bool) :
    HasCost (directional m L b)
      (m * CBuildPower.budget.eval L + m * CBuildScan.allBudget.eval L + m * tablePrice.eval L) := by
  have h := HasCost.tabulate (f := fun i z => record m L b i z) (record_cost L b)
  rw [Fintype.card_fin] at h
  exact h.comp ((snapshot_cost m L b).comp (chain_cost m L b))

theorem exchange_cost (m L : ℕ) :
    HasCost (fun z : Bool → Fin m → Half L => fun i b => z b i) 0 := by
  have h (i : Fin m) (b : Bool) := ((HasCost.id (Bool → Fin m → Half L)).get b).get i
  have he := HasCost.tabulate (f := fun i (z : Bool → Fin m → Half L) b => z b i)
    (fun i => HasCost.tabulate (f := fun b (z : Bool → Fin m → Half L) => z b i) (h i))
  simp only [mul_zero] at he
  exact he

theorem contexts_cost (m L : ℕ) : HasCost (contexts m L) (m * budget.eval L) := by
  have h := HasCost.tabulate (f := directional m L) (directional_cost m L)
  have he := (exchange_cost m L).comp h
  rw [Fintype.card_bool,add_zero] at he
  refine he.mono ?_
  simp only [budget,eval_mul,eval_ofNat,eval_add]
  exact le_of_eq (by ring)

end FourierSchur.CBuildLists

end
end
