import FourierSchur.PulseCircuits.FlexMask
import FourierSchur.PulseGeneration.RouteInsertRateDense
import FourierSchur.TensorPowers.Rate
import FourierSchur.ExteriorPowers.ExteriorDualWoven
import FourierSchur.CollectiveSwaps.Seed

-- Exterior Sparse Ask
section

/-! Binary uniform reversible extraction of the ordered requests
of one masked data word. The output has exactly the prefix layout
of the one-mode sorted directory. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed.Ask
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open DigitalPulse.Edge.Directory (prefixSize prefix_fast)
open DigitalPulse.Edge.Directory.Feed (ports entry initial ports_fast)
open DigitalPulse.Edge.Directory
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd)
open OriginalAlphabet.GroupFlat (buffer words get front state)
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (asks)
open PulseSparse (codeQ)
open NandCompiler (ket)
open scoped Classical
variable {K p : ℕ}

abbrev width (K p : ℕ) := GroupFlat.width (Feed.ports K p) (DigitalPulse.Edge.Directory.prefixSize K p) (Feed.fee K p)
def base (K p : ℕ) := Feed.ports K p + DigitalPulse.Edge.Directory.prefixSize K p
def rows (K p : ℕ) := Feed.collect (base K p) K p (entry p)
def output (K p : ℕ) :=
  buffer (base K p) (DigitalPulse.Edge.Directory.prefixSize K p) (interleave (p+1) (Feed.requests (base K p) p))

theorem valid (K p : ℕ) : Live (base K p) (Feed.fee K p) (rows K p) ∧
    Results (base K p) (DigitalPulse.Edge.Directory.prefixSize K p) (Feed.fee K p) (output K p) := by
  have hi : Available (base K p) K (p+2) (entry p) :=
    GroupFlat.available (by change 0+K*(p+2) ≤ K*(p+2) + DigitalPulse.Edge.Directory.prefixSize K p; omega)
  exact ⟨Feed.live hi,GroupFlat.buffer_safe (interleave_safe (Feed.ready (base K p) K p))
    (by unfold Feed.fee; omega) _⟩

def circuit (K p : ℕ) : Circuit (width K p) :=
  GroupFlat.device (s:=Feed.ports K p) (n:=DigitalPulse.Edge.Directory.prefixSize K p) (valid K p).1 (valid K p).2 le_rfl

def tape (u : Initial p 0 K) (h : ℕ → Bool) : Bits (width K p) :=
  state (Feed.ports K p) (DigitalPulse.Edge.Directory.prefixSize K p) (Feed.fee K p) (words (initial u)) (fun _ => false) h

theorem run_tape (u : Initial p 0 K) :
    run (circuit K p) (ket (tape u (fun _ => false))) =
      ket (tape u (words (codeQ (asks u)))) := by
  refine GroupFlat.output (s:=Feed.ports K p) (n:=DigitalPulse.Edge.Directory.prefixSize K p) (valid K p).1
    (valid K p).2 le_rfl _ _ _ _ ?_
  intro v hv hr i _
  have hi : RankScan.values v (entry p) (initial u) := by
    apply GroupFlat.values_in
    intro j hj
    have hj' : j < Feed.ports K p := hj
    rw [Nat.zero_add,hv _ (by omega),GroupFlat.front,if_pos hj']
  obtain ⟨hz,ha⟩ := Feed.read hi hr
  have he := GroupFlat.buffer_read (GroupFlat.values_out ha) hz.1 i
  change v (output K p i) = get (DigitalPulse.Edge.Directory.prefixSize K p) (words (codeQ (asks u))) i at he
  rw [he]
  simp [GroupFlat.get]

theorem release_tape (u : Initial p 0 K) :
    run (dagger (circuit K p)) (ket (tape u (words (codeQ (asks u))))) =
      ket (tape u (fun _ => false)) := by
  rw [← run_tape,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem cost (K p : ℕ) : (circuit K p).length ≤ 12*(2+4*(p+1)*K)+(K*(p+1)+1) :=
  GroupFlat.cost (s:=Feed.ports K p) (n:=DigitalPulse.Edge.Directory.prefixSize K p) (valid K p).1 (valid K p).2 le_rfl

open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Flex (same_asks requested)
open PulseRoute (Source mask)
open PulseSparse (occupied request)
variable {k l : ℕ}

def masked (c : Frame p 0 K k) (d : Frame p 0 K l) (w : Bool)
    (u : Source p 0 k) (v : Source p 0 l) := if w then d.fill v else c.fill u

theorem occupied_eq (c : Frame p 0 K k) (d : Frame p 0 K l) (w : Bool)
    (u : Source p 0 k) (v : Source p 0 l) :
    occupied (asks (masked c d w u v)) = occupied (PulseSparse.requests K (w,u,v)) := by
  cases w
  · exact PulseSlot.Variable.Flex.requested c u
  exact PulseSlot.Variable.Flex.requested d v

theorem mask_eq (c : Frame p 0 K k) (u v : Source p 0 k) (h : request K u = request K v) :
    mask u = mask v := by
  funext i
  have hi := congrFun h ⟨i.val,i.isLt.trans_le c.le⟩
  simp only [PulseSparse.request,dif_pos i.isLt,Fin.eta,Option.some.injEq] at hi
  exact hi

theorem masked_eq (c : Frame p 0 K k) (d : Frame p 0 K l) (w : Bool)
    (u u' : Source p 0 k) (v v' : Source p 0 l)
    (h : PulseSparse.requests K (w,u,v) = PulseSparse.requests K (w,u',v')) :
    asks (masked c d w u v) = asks (masked c d w u' v') := by
  cases w
  · exact same_asks c u u' (mask_eq c u u' h)
  exact same_asks d v v' (mask_eq d v v' h)

theorem unwrite_changed (c : Frame p 0 K k) (d : Frame p 0 K l) (w : Bool)
    (u u' : Source p 0 k) (v v' : Source p 0 l)
    (h : PulseSparse.requests K (w,u,v) = PulseSparse.requests K (w,u',v')) :
    let A := masked c d w u v
    let B := masked c d w u' v'
    run (dagger (circuit K p)) (ket (tape B (words (codeQ (asks A))))) =
      ket (tape B (fun _ => false)) := by
  intro A B
  have he : asks A = asks B := masked_eq c d w u u' v v' h
  rw [he, release_tape]

variable {D P : ℕ → ℕ}

theorem base_fast (hk : Fast D) (hp : Fast P) :
    Fast (fun z => base (D z) (P z)) := fadd (Feed.ports_fast hk hp) (prefix_fast hk hp)

theorem rows_fast (hk : Fast D) (hp : Fast P) :
    TableRows (fun z => rows (D z) (P z)) :=
  Feed.collect_fast (base_fast hk hp) hk hp (wordAt_fast (fast_const 0) (fadd hp (fast_const 2)))

theorem output_fast (hk : Fast D) (hp : Fast P) :
    TableBits (fun z => output (D z) (P z)) :=
  GroupFlat.buffer_fast (base_fast hk hp) (prefix_fast hk hp)
    (interleave_fast (fadd hp (fast_const 1)) (Feed.requests_fast (base_fast hk hp) hp))

theorem uniform (hk : Fast D) (hp : Fast P) :
    Uniform parameters (fun z => width (D z) (P z)) (fun z => circuit (D z) (P z)) := by
  have h := TMPair.unpair.fst
  exact GroupFlat.uniform (Feed.ports_fast hk hp) (prefix_fast hk hp)
    (Feed.fee_fast hk hp) (Feed.fee_fast hk hp)
    (R:=fun z => rows (D z) (P z)) (O:=fun z => output (D z) (P z))
    (rows_fast (hk.comp h) (hp.comp h)) (output_fast (hk.comp h) (hp.comp h))
    (fun _ => (valid _ _).1) (fun _ => (valid _ _).2) (fun _ => le_rfl)

end FourierSchur.ExteriorJoin.Indexed.Ask

end
end

-- Exterior Sparse Select
section

/-! Partition the actual two data words by replacing just the letters
of a selected group. All coefficients in each resulting block have
the same ordered request list, even for repeated group labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (groupOf request)
open PulseCompact (OutsideOnly insert inside outside mask mask_insert unpack_surjective)
open SiteWidth (Outside)
open HaarTail (groupCountWord)
open ExteriorTint.Local (letters in_group Clause Data takeL takeR clauseL clauseR)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l : ℕ}

abbrev LocalWord (j : ℕ) := Tableaux.Word j (1+1)

theorem size_insert (a : Fin (2^p)) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1)))
    (hx : OutsideOnly (letters 1 a) s x) (u : LocalWord s.card) :
    s.card = groupCountWord a (insert (letters 1 a) s x u) := by
  have h := mask_insert (letters 1 a) s x hx u
  simp only [mask,in_group] at h
  exact congrArg Finset.card h.symm

theorem same_request (K : ℕ) (a : Fin (2^p)) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1)))
    (u v : LocalWord s.card) :
    request K (insert (letters 1 a) s x u) = request K (insert (letters 1 a) s x v) := by
  have he (i : Fin k) : groupOf (insert (letters 1 a) s x u i) =
      groupOf (insert (letters 1 a) s x v i) := by
    by_cases hi : i ∈ s
    · obtain ⟨j,hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨i,hi⟩
      have ht : (s.orderIsoOfFin rfl j).val = i := congrArg Subtype.val hj
      have hr (c : Fin (1+1)) : groupOf (letters 1 a c) = a := (in_group a _).mp ⟨c,rfl⟩
      rw [← ht,inside,inside,hr,hr]
    rw [outside _ _ _ _ _ hi,outside _ _ _ _ _ hi]
  funext i
  rw [request,request]
  split
  · rw [he]
  · rfl

theorem insert_injective (a : Fin (2^p)) (s : Finset (Fin k)) (x : Outside s (2*(2^p*1))) :
    Function.Injective (insert (letters 1 a) s x) := by
  intro u v h
  funext i
  have he := congrFun h (s.orderIsoOfFin rfl i).val
  rw [inside,inside] at he
  exact (letters 1 a).injective he

theorem select_word (K : ℕ) (w : Bool) (a : Fin (2^p)) (u : Digits p k) (v : Digits p l) :
    ∃ (j : ℕ) (T : Data k l (2^p) 1 j)
        (A : LocalWord j → Digits p k × Digits p l) (u₀ : LocalWord j),
      j = (if w then groupCountWord a v else groupCountWord a u) ∧
      Clause a w T ∧ Function.Injective A ∧ A u₀ = (u,v) ∧
      (∀ c, requests K w (A c).1 (A c).2 = requests K w u v) ∧
      (∀ φ c, T φ c = φ.val (A c)) := by
  cases w
  · obtain ⟨⟨s,⟨x,hx⟩,u₀⟩,hu⟩ := unpack_surjective (letters 1 a) u
    change insert (letters 1 a) s x u₀ = u at hu
    subst u
    refine ⟨s.card,takeL a s x v,fun c => (insert (letters 1 a) s x c,v),u₀,
      size_insert a s x hx u₀,clauseL a s x hx v,
      fun _ _ h => insert_injective a s x (congrArg Prod.fst h),rfl,fun c => same_request K a s x c u₀,?_⟩
    exact fun φ c => congrFun (HaarPair.read_first φ.val v) (insert (letters 1 a) s x c)
  obtain ⟨⟨s,⟨x,hx⟩,u₀⟩,hv⟩ := unpack_surjective (letters 1 a) v
  change insert (letters 1 a) s x u₀ = v at hv
  subst v
  refine ⟨s.card,takeR a s x u,fun c => (u,insert (letters 1 a) s x c),u₀,
    size_insert a s x hx u₀,clauseR a s x hx u,
    fun _ _ h => insert_injective a s x (congrArg Prod.snd h),rfl,fun c => same_request K a s x c u₀,?_⟩
  exact fun φ c => congrFun (HaarPair.read_second φ.val u) (insert (letters 1 a) s x c)

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Unitary
section

/-! Each local column preserves its squared mass even when the data
are entangled with the other words and the exterior slots. This
identity precedes any filtration or occupancy restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open HaarPair (Joint first second read_first read_second first_left second_right)
open OriginalAlphabet (fullEntries fullHamiltonian)
open ExteriorHaar (W standardHamilton)
open ExteriorTint.Local (Fiber slice_phase)
open ExteriorFlow (phase)
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance 9000] HaarLoops.space_complete
variable {k l g r b : ℕ} {q w : Bool} {a : Fin g}

theorem first_product (x y : Joint k l b) :
    inner ℂ x y = ∑ t, Haar.ip (first t x) (first t y) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',Fintype.sum_prod_type,
    Haar.ip,Coset.ip,read_first]
  exact Finset.sum_comm

theorem second_product (x y : Joint k l b) :
    inner ℂ x y = ∑ t, Haar.ip (second t x) (second t y) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',Fintype.sum_prod_type,
    Haar.ip,Coset.ip,read_second]

theorem full_entry_star (k l b : ℕ) (w : Bool) (i j : Fin b) :
    star (fullEntries k l b w i j) = fullEntries k l b w j i := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change inner ℂ ((ContinuousLinearMap.adjoint (fullEntries k l b w i j)) x) y = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  cases w
  · change inner ℂ x (HaarPair.left i j y) = inner ℂ (HaarPair.left j i x) y
    rw [first_product,first_product]
    simp only [first_left,Haar.E_ip]
  change inner ℂ x (HaarPair.right i j y) = inner ℂ (HaarPair.right j i x) y
  rw [second_product,second_product]
  simp only [second_right,Haar.E_ip]

theorem full_self (k l b : ℕ) (d : Bool) :
    IsSelfAdjoint (fullHamiltonian k l b d) := by
  refine PaddedPhysical.paired_self (fullEntries k l b) (full_entry_star k l b) ?_ d
  intro i j u v
  apply ContinuousLinearMap.ext
  exact fun x => HaarPair.commute i j u v x

theorem fiber_norm (z : Fiber k l r q w a) (d : Bool) (t : ℝ) (x : W k l g r) :
    ‖Fiber.read z (phase (standardHamilton k l r d w q a) (-t) x)‖ =
      ‖Fiber.read z x‖ := by
  unfold Fiber.read
  rw [slice_phase (Fiber.clause z)]
  exact ContinuousLinearMap.norm_map_of_mem_unitary
    (QueryPrecision.evolution_unitary (full_self _ _ _ _) _ _) _

theorem fiber_sum (z : Fiber k l r q w a) (x : W k l g r) :
    ∑ s : Fiber.Payload z, ‖(x (Fiber.restore z s).1).val (Fiber.restore z s).2‖^2 =
      ‖Fiber.read z x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ => by rw [Fiber.read_restore]

end FourierSchur.ExteriorJoin.Indexed

end
end
