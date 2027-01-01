import FourierSchur.CollectiveSwaps.WideCeiling
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.CollectiveSwaps.RatioLarge
import FourierSchur.ExteriorPowers.ExteriorFlowBinary
import FourierSchur.PulseCircuits.Run
import FourierSchur.PulseCircuits.RetainedRegistersPath
import FourierSchur.CircuitAssembly.PhysicalIdle

-- Main Swap Wide Stamp
section

/-! Apply the physical charge to the actual shared-pair printer. The
two marker gates are paid for every visit, including empty table rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Slot (Job paddedProgram tableJobs orderedNodup orderedTable)
open QueryCapacity (requests)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {P N M d D n A G : ℕ} {δ : ℝ}

namespace Rack

theorem raw (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A) (hD : d ≤ D)
    (u : Job n (slotBits N)) (hk : 0 < u.K) (hm : u.K ≤ M)
    (hj : 0 < u.j) (hd : u.j ≤ d) :
    Billed (Extended (slotLibrary V N M d D)) (u.code V N D A) 0 [u.K] := by
  have hv := h.slots u.K u.j hk hm hj (hd.trans hD)
  have hs := hv.fits hm
  have he : Slot.width (slotBits N) u.K u.j ≤ (V (printSlotKey N D u.K u.j)).1 ∧
      (V (printSlotKey N D u.K u.j)).1 - Slot.width (slotBits N) u.K u.j ≤ A :=
    ⟨hs.1,hs.2.trans hA⟩
  let v := V (printSlotKey N D u.K u.j)
  have hb : Billed (Extended (slotLibrary V N M d D)) v.2 0 [u.K] :=
    .call (.seed ⟨u.j,hk,hm,hj,hd,rfl⟩)

  rw [Job.code,Slot.single,dif_pos he]
  exact (hb.place (Slot.dock u.e he.1)).place
    (SmallUniform.widenLayout (Nat.add_le_add_left he.2 n))

theorem padded_outer (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) :
    Billed (Extended (slotLibrary V N M d D)) (paddedProgram V N D A hp s)
      (2*s.length) (s.map Job.K) := by
  induction s with
  | nil =>
    rw [List.length_nil,mul_zero]
    exact .gates []
  | cons u s ih =>
    rw [List.map_cons] at hq
    obtain ⟨hk,hm,hj,hd⟩ := hq u.K u.j List.mem_cons_self
    have hc := h.raw hA hD u hk hm hj hd
    have hm' : Billed (Extended (slotLibrary V N M d D)) (Slot.stamp hp) 2 [] := by
      simpa only [Slot.stamp_length] using
        (Billed.gates (lib:=Extended (slotLibrary V N M d D)) (Slot.stamp hp))
    rw [paddedProgram,List.flatMap_cons,List.map_cons,List.length_cons,Nat.mul_succ,
      Nat.add_comm (2*s.length)]
    exact (hc.seq hm').seq (ih (fun k j h' => hq k j (List.mem_cons_of_mem _ h')))

theorem padded_trace (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hD : d ≤ D) (hp : 0 < n+A) (s : List (Job n (slotBits N)))
    (hq : Suitable M d (s.map Job.tag)) {B : ℕ}
    (hw : n+A ≤ B*(P+1)) (hg : work (s.map Job.tag)*(2+G) ≤ B) :
    ∃ l, Trace V lib P N M d D B (max 1 ((M:ℝ)/D)*G)
      ⟨n+A,paddedProgram V N D A hp s⟩ l := by
  have hn := count_le _ hq
  rw [List.length_map] at hn
  refine h.trace hD (h.padded_outer hA hD hp s hq) hw (le_trans ?_ hg) le_rfl
  rw [mul_add (work _),mul_comm _ 2]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 hn) (by rw [work,List.map_map]; exact le_rfl)

theorem calls_width (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (s : List (ℕ × ℕ)) (hq : Suitable M d s) :
    (s.map fun u => Slot.width (slotBits N) u.1 u.2).sum ≤ work s*(G*(P+1)) := by
  induction s with
  | nil => simp [work]
  | cons u s ih =>
    obtain ⟨K,j⟩ := u
    obtain ⟨hk,hm,hj,hd⟩ := hq K j List.mem_cons_self
    have hv := h.slots K j hk hm hj (hd.trans hD)
    rw [List.map_cons,List.sum_cons,
      show work ((K,j)::s) = K + work s by simp [work],add_mul]
    exact Nat.add_le_add ((hv.fits hm).1.trans hv.1)
      (ih fun k j h' => hq k j (List.mem_cons_of_mem _ h'))

theorem table_terms (h : Rack V lib P N M D G δ) (hm : 0 < M) (hD : d ≤ D)
    {js : List ℕ} (hu : js.Nodup) (hs : js.length ≤ 2) (hj : ∀ j ∈ js, 0 < j ∧ j ≤ d) (n : ℕ) :
    let m := Slot.span (slotBits N) n (orderedTable M js)
    let s := tableJobs (slotBits N) n (orderedNodup M hu)
    Suitable M d (s.map Job.tag) ∧ work (s.map Job.tag) ≤ capBill M ∧
      m ≤ capBill M*(G*(P+1))+n := by
  have hp := tagged_permutation M n (slotBits N) hu
  have hs' : js.toFinset.card ≤ 2 := (List.toFinset_card_le js).trans hs
  have hq : Suitable M d (requests M js.toFinset) := by
    intro K j hx
    obtain ⟨hk,hj'⟩ := QueryCapacity.requests_mem hx
    exact ⟨QueryCapacity.bucket_pos hm hk,(QueryCapacity.bucket_spec hk).1,
      hj j (List.mem_toFinset.mp hj')⟩
  have ha : Suitable M d ((tableJobs (slotBits N) n (orderedNodup M hu)).map Job.tag) :=
    fun k j hk => hq k j (hp.mem_iff.mp hk)
  have hw : work ((tableJobs (slotBits N) n (orderedNodup M hu)).map Job.tag) ≤ capBill M :=
    (hp.map Prod.fst).sum_eq.trans_le (QueryCapacity.requests_bill M hs')
  refine ⟨ha,hw,?_⟩
  have hc := (h.calls_width hD _ ha).trans (Nat.mul_le_mul_right (G*(P+1)) hw)
  rw [Slot.tableJobs_tag,List.map_map] at hc
  rw [Slot.span_sum]
  exact Nat.add_le_add_right hc n

end Rack
end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Pointwise
section

/-! Assembling the timed circuit on every retained seed. The external
encoding may be contractive, which also accommodates sparse storage. -/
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

open Model (Circuit Bits Space Layout)
open Control (place)
open HaarTail (Flag capacity)
open PaddedPhysical (prefix_budget)
open Timer (fire fired rack)
open BitCircuit (code)
open ElementaryFixed (quant)
open PulseCompact (clock clockWord)
open NandCompiler (zeros join)
variable {m b M p τ e : ℕ} {ε : ℝ}

def physical (p m : ℕ) (tape : Bits e) (f : W k l g r → Space b) (v : W k l g r) :=
  rack m (join tape (zeros (2*p+4))) (f v)

theorem physical_distance (p m : ℕ) (tape : Bits e) (f : W k l g r → Space b)
    (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖) (v w : W k l g r) :
    ‖physical p m tape f v - physical p m tape f w‖ ≤ ‖v-w‖ := by
  rw [physical,physical,← map_sub,LinearIsometry.norm_map]
  exact hf v w

theorem step_comparison (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (layout : Layout M (e+(2*p+4)+b+m) h) (tags : Fin n → Bits h)
    (htags : Function.Injective tags)
    (hp : τ+1 ≤ p) (address : Fin (τ+2) → Fin e) (tape : Bits e)
    (f : W k l g r → Space b) (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖)
    (U : Circuit (2*p+4+b+m)) (hε : 0 ≤ ε)
    (Q : Module.End ℂ (W k l g r)) (hQ : HaarTail.Flag (U:=W k l g r) Q)
    (x : Total k l g r n) (hx : ‖x‖ ≤ 1)
    (q : PulseChoice) (u v : ℝ) (ht : clock τ u = u)
    (hread : tape ∘ address = code (clockWord τ u))
    (hu : ∀ i, let z := x i - Q (x i)
                let z' := phase (generator k l g r dual (choice q)) (-(signed q (u/2))) z
                let localize := fun w => rack m (code (quant p (u/2))) (f w)
                ‖Model.run U (localize z) - localize z'‖ ≤ ε * ‖z‖) :
    let J := bundle layout tags (physical p m tape f)
    let V := place layout (fire b m p address U)
    let F := grid k l r n hg dual
    ‖Model.run V (J x) - J (F.P q (v/2) x)‖ ≤
      ε + 2*‖diag (Fin n) Q x‖ + ‖F.P q (u/2) x - F.P q (v/2) x‖ := by
  intro J V F
  have hn := physical_distance p m tape f hf
  have h₂ := bundle_distance (E:=W k l g r) layout tags htags (physical p m tape f) hn
    (F.P q (u/2) x) (F.P q (v/2) x)
  have ha₁ := smooth_step (E:=W k l g r) layout tags htags (physical p m tape f) hn
    (fire b m p address U) x
  have ha₂ := ha₁ Q hQ
  have ha₃ := ha₂ (F.P q (u/2))
  have h₁ := ha₃ (F.norm q (u/2)) hε hx
  have hc := h₁ (by
    intro i
    dsimp only [physical,F]
    rewrite [fired hp address tape ht hread,grid_apply]
    exact hu i)
  have h₃ := add_le_add hc h₂
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (Model.run V (J x)) (J (F.P q (u/2) x))
    (J (F.P q (v/2) x))
  dsimp only [J,V] at h₄ ⊢
  with_reducible exact h₄.trans h₃

theorem prefix_norm (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : ‖ψ‖ = 1)
    (L i : ℕ) (y σ : ℝ) :
    ‖prefixState hg dual L y σ (ready dual D ψ) i‖ = 1 := by
  rw [prefixState,Duhamel.evolve_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [PiLp.norm_sq_eq_of_L2,one_pow]
  exact seed_energy D dual ψ hψ

def discard (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ)
    (q : PulseChoice) : Module.End ℂ (W k l g r) :=
  let op := install k l r hg dual (choice q)
  op.bad (install_data (choice q) dual) L (capacity r L countPower) ((L:ℝ)^degree countPower)

theorem discard_flag (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (L : ℕ) (q : PulseChoice) : HaarTail.Flag (U:=W k l g r) (discard k l r hg dual L q) :=
  (install k l r hg dual (choice q)).bad_flag (install_data (choice q) dual) _ _ _

theorem pointwise [NeZero g] [NeZero r] (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : ‖ψ‖ = 1)
    (y σ : ℝ) (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hl : 80*(a+1)+1 ≤ L) (hA : 0 < A)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (hC : 128*(a+1) ≤ C) (hD : D.Good (4*cut L countPower)
      (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (hB : Real.exp (PulseGrid.quality A a countPower+1+4*(a+1)) ≤ L)
    (i : ℕ) (hi : i < OriginalAlphabet.PulseAddress.total L)
    (layout : Layout M (e+(2*p+4)+b+m) h) (tags : Fin D.n → Bits h)
    (htags : Function.Injective tags)
    (hp : τ+1 ≤ p) (address : Fin (τ+2) → Fin e) (tape : Bits e)
    (f : W k l g r → Space b) (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖)
    (U : Circuit (2*p+4+b+m)) (u : ℝ) (ht : clock τ u = u)
    (hread : tape ∘ address = code (clockWord τ u))
    (herr : |u-PulseGrid.traceTimes L dual y σ i| ≤
      ((2:ℝ)^PulseGrid.clockDepth a (PulseGrid.quality A a countPower) L countPower)⁻¹)
    (hu : ∀ j, let q := OriginalAlphabet.PulseAddress.choice L i
                let x := prefixState hg dual L y (σ/2) (ready dual D ψ) i j
                let z := x - discard k l r hg dual L q x
                let z' := phase (generator k l g r dual (choice q)) (-(signed q (u/2))) z
                let localize := fun w => rack m (code (quant p (u/2))) (f w)
                ‖Model.run U (localize z) - localize z'‖ ≤
                  Real.exp (-(PulseGrid.quality A a countPower+1)*L) * ‖z‖) :
    let B := PulseGrid.quality A a countPower
    let J := bundle layout tags (physical p m tape f)
    let V := place layout (fire b m p address U)
    let x := prefixState hg dual L y (σ/2) (ready dual D ψ)
    ‖Model.run V (J (x i)) - J (x (i+1))‖ ≤ 4*Real.exp (-(B+1)*L) := by
  intro B J V x
  let q := OriginalAlphabet.PulseAddress.choice L i
  let v := PulseGrid.traceTimes L dual y σ i
  have hc₀ := step_comparison (k:=k) (l:=l) (n:=D.n) hg dual layout tags htags hp
    address tape f hf U (Real.exp_pos (-(B+1)*L)).le
  have hc₁ := hc₀ (discard k l r hg dual L q) (discard_flag k l r hg dual L q)
  have hn := prefix_norm hg dual D ψ hψ L i y (σ/2)
  have hc₂ := hc₁ (x i) hn.le q u v ht hread
  have hc := hc₂ (by
    intro j
    have hh := hu j
    dsimp only at hh
    dsimp only [x,q,B]
    with_reducible exact hh)
  dsimp only [x]
  rewrite [prefix_next hg dual _ _ _ _ _ hi,half_time]
  dsimp only [q,v,B,x] at hc
  dsimp only [J,V,B]
  with_reducible refine hc.trans ?_
  have ht' := half_bound hσ
  have hp' := prefix_budget hL ht' dual y i
  have ha' : (power countPower:ℝ) ≤ a+1 := by linarith
  have hb := prefix_error hg dual D ψ (σ/2) hL ha' hl hs₀ hs hC hD hk hk' hψ
    _ hp'.1 hp'.2 q hB
  have hm := conditions hg dual D ψ (σ/2) hL ha' hl hs₀ hs hC hD hk hk' hψ
  have hd := (prefix_timing hg dual y (ready dual D ψ) hL ht' hm i q (u/2) (v/2)).trans
    (timing_budget hL ha (PulseGrid.quality_pos hA ha) herr)
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))) hd).trans ?_
  rw [neg_mul]
  exact le_of_eq (by ring)

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Pair
section

/-! Uniform generation and physical routing for the two alphabet
sizes belonging to a bisection depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Slot (Job sharedPair pairJobs)
open SmallCycleControl (registers)
open SmallUniform (nprod npow nplus)
open EffectiveLibraryBits
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {P N M d D n t G f g e : ℕ} {δ : ℝ}

theorem charged_space {r a s B : ℕ} (P : ℕ) (h : r+n+a+capBill M*(2+G) ≤ B)
    (h₁ : s ≤ capBill M*(G*(P+1))+n) :
    r+s+a*(P+1) ≤ B*(P+1) := by
  have h₂ := Nat.mul_le_mul_right (P+1) h
  have h₃ := Nat.le_mul_of_pos_right (r+n) (show 0 < P+1 by omega)
  rw [add_mul,add_mul (r+n),mul_add (capBill M),add_mul (capBill M*2),
    mul_assoc (capBill M) G] at h₂
  omega

theorem shared_pair (h : Rack V lib P N M D G δ) (hm : 0 < M) (hD : d ≤ D)
    (hj : ∀ j ∈ Slot.two f g, 0 < j ∧ j ≤ d) (n : ℕ) {A B : ℕ}
    (hA : M*G ≤ A) (hb : registers M+n+A+capBill M*(2+G) ≤ B) :
    ∃ l, Trace V lib P N M d D B (max 1 ((M:ℝ)/D)*G)
      (sharedPair V N D (A*(P+1)) M n f g) l := by

  obtain ⟨hq,hw,hs⟩ :=
    h.table_terms hm hD (Slot.two_nodup f g) (Slot.two_length f g) hj n
  rw [Slot.tableJobs_tag] at hq hw
  have ha : Suitable M d ((pairJobs M (slotBits N) n f g).map Job.tag) := by
    rw [Slot.pairJobs_tags]
    exact hq
  refine h.padded_trace ?_ hD (Slot.shift_room M _ _) _ ha (charged_space P hb hs) ?_
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hA
  rw [Slot.pairJobs_tags]
  exact (Nat.mul_le_mul_right _ hw).trans ((Nat.le_add_left ..).trans hb)

theorem compact_bound (hN : 4 ≤ N) (hM : 0 < M) (hc : Nat.clog 2 M + 1 ≤ N^2)
    (hg : G ≤ N^t) (hn : n ≤ M*N^t) :
    registers M + n + M*N^t + capBill M*(2+G) ≤ M*N^(t+6) := by
  have hb := padded_budget hN hc hg hn
  have hr : registers M ≤ 2*M := by
    change Nat.clog 2 (M+1)+1 ≤ _
    have hcl : Nat.clog 2 (M+1) ≤ M := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    omega
  have hp : M ≤ M*N^(t+5) := Nat.le_mul_of_pos_right _ (by
    have : 0 < N := by omega
    positivity)
  calc
    _ ≤ M*N^(t+5)*4 := by omega
    _ ≤ M*N^(t+5)*N := Nat.mul_le_mul_left _ hN
    _ = M*N^(t+6) := by rw [mul_assoc,pow_succ N (t+5)]

def pair (V : ℕ → Σ n, Circuit n) (t N D M d e n : ℕ) :=
  sharedPair V N D (M*N^t*(extra V N M D+1)) M n (lowerSize d e) (upperSize d e)

theorem depth_trace (h : Pool V lib N M D G δ) (hM : 0 < M)
    (hd : 0 < d) (hD : d ≤ D) (he : e ≤ Nat.clog 2 d)
    (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t) (hn : n ≤ M*N^t) :
    ∃ l, Trace V lib (extra V N M D) N M d D (M*N^(t+6))
      (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) (pair V t N D M d e n) l := by
  have hN := (QueryPulseThreshold.base h.threshold).1
  have he' : (M:ℝ) ≤ Real.exp (1*N) := by simpa using hm
  have hb := compact_bound hN hM (QueryPulseThreshold.digits h.threshold he').1 hg hn
  have hu : G ≤ N^(t+6) := hg.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨l,ht⟩ := shared_pair h hM hD (Slot.widthsAt_valid hd he).2.2 n
    (Nat.mul_le_mul_left M hg) hb
  exact ⟨l,ht.mono le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by positivity))⟩

theorem extra_binary {N D M : ℕ → ℕ} (h : Fast (fun i => (V i).1))
    (hN : Fast N) (hD : Fast D) (hm : Fast M) :
    Fast (fun q => extra V (N q) (M q) (D q)) := by
  simp only [extra,dif_pos h]
  exact (width_ceiling h).choose_spec.1.comp (printSlotKey_fast hN hD hm hD)

theorem pair_printed {N D M d e n : ℕ → ℕ}
    (hv : Printed V) (t : ℕ) (hN : Fast N) (hD : Fast D)
    (hm : Fast M) (hd : Fast d) (he : Fast e) (hn : Fast n)
    (hM : ∀ q, 0 < M q) :
    Printed (fun q => pair V t (N q) (D q) (M q) (d q) (e q) (n q)) :=
  Slot.sharedPair_printed hv hN hD
    (nprod (nprod hm (npow hN t)) (nplus (extra_binary hv.1 hN hD hm) (fast_const 1)))
    hm hn (lowerSize_fast hd he) (upperSize_fast hd he) hM

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Ledger
section

/-! Physical budget preserved by sequence, inversion, mirroring,
and routing to a larger workspace. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical Control InteractionLayerNext
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {P N M d D B F n m a k g k' g' K j R G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

theorem of_receipt (h : Receipt V lib N M d D H c k g ks l)
    (hn : n ≤ B*(P+1)) (hk : k ≤ B) (hg : g ≤ B)
    (hs : ks.sum ≤ B) (hl : squares l ≤ B) :
    Trace V lib P N M d D B H ⟨n,c⟩ l :=
  ⟨hn,⟨k,hk,ks,hs,h.outer⟩,⟨g,hg,h.inner,h.inner.dagger⟩,hl,h.cap⟩

namespace Trace
variable {v : Σ n, Circuit n}

theorem receipt (h : Trace V lib P N M d D B H v l) :
    ∃ k ≤ B, ∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧
      Receipt V lib N M d D H v.2 k g ks l := by
  obtain ⟨_,⟨k,hk,ks,hs,ho⟩,⟨g,hg,hi,_⟩,_,hm⟩ := h
  exact ⟨k,hk,g,hg,ks,hs,ho,hi,hm⟩

theorem gates (c : Circuit n) (hn : n ≤ B*(P+1)) (hc : c.length ≤ B) :
    Trace V lib P N M d D B H ⟨n,c⟩ [] :=
  of_receipt (Receipt.gates c) hn hc hc (Nat.zero_le _) (Nat.zero_le _)

theorem length (h : Trace V lib P N M d D B H v l) (hr : Priced lib R) :
    v.2.length ≤ B*(1+R) := by
  obtain ⟨g,hg,hb,_⟩ := h.2.2.1
  rw [mul_add,mul_one]
  exact (priced (extended_priced hr) hb).trans
    (Nat.add_le_add hg (Nat.mul_le_mul_right R h.2.2.2.1))

theorem dagger (h : Trace V lib P N M d D B H v l) :
    Trace V lib P N M d D B H ⟨v.1,Model.dagger v.2⟩ l.reverse := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  exact of_receipt hc.dagger h.1 hk hg (by simpa only [List.sum_reverse] using hs)
    (by simpa [squares] using h.2.2.2.1)

theorem conjugate (h : Trace V lib P N M d D B H v l) :
    Trace V lib P N M d D B H ⟨v.1,v.2.map QuerySegmentsConjugate.gate⟩ l := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  exact of_receipt hc.conjugate h.1 hk hg hs h.2.2.2.1

theorem place (h : Trace V lib P N M d D B H v l) (e : Layout m v.1 a) (hm : m ≤ B*(P+1)) :
    Trace V lib P N M d D B H ⟨m,Control.place e v.2⟩ l := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  exact of_receipt (hc.place e) hm hk hg hs h.2.2.2.1

theorem seq (h : Trace V lib P N M d D B H ⟨n,c⟩ l)
    (h' : Trace V lib P N M d D F H ⟨n,c'⟩ l') :
    Trace V lib P N M d D (B+F) H ⟨n,c++c'⟩ (l++l') := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  obtain ⟨k',hk',g',hg',ks',hs',hc'⟩ := h'.receipt
  refine of_receipt (hc.seq hc') (h.1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) (Nat.add_le_add hk hk')
    (Nat.add_le_add hg hg') ?_ ?_
  · rw [List.sum_append]; exact Nat.add_le_add hs hs'
  · rw [squares_append]; exact Nat.add_le_add h.2.2.2.1 h'.2.2.2.1

end Trace

theorem Trace.selectCall {v : Σ n, Circuit n} (h : Trace V lib P N M d D B H v l)
    (c inv : Bool) :
    Trace V lib P N M d D B H (Slot.selectCall v c inv) (if inv then l.reverse else l) := by
  cases c <;> cases inv
  · exact h
  · exact h.dagger
  · exact h.conjugate
  · exact h.conjugate.dagger

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Segment
section

/-! End-to-end comparison of a chronological list, with every
seed label and the entire timer workspace present on both sides. -/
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

open Model (Circuit Bits Space Layout)
open Control (place)
open HaarTail (Flag capacity)
open PaddedPhysical (prefix_budget)
open Timer (fire fired rack)
open BitCircuit (code)
open ElementaryFixed (quant)
open PulseCompact (clock clockWord)
open NandCompiler (zeros join)
variable {m b M p τ e : ℕ} {ε : ℝ}

open PaddedPhysical (SetZero orbit orbit_norm blockHamiltonian)
open HaarDynamics (chosen_count chosen_regime)
open PulseGrid (quality clockDepth evolutionReady)
variable [NeZero g] [NeZero r]

def encoded (dual : Bool) (D : Haar.Design (g*r))
    (layout : Layout M (e+(2*p+4)+b+m) h) (tags : Fin D.n → Bits h)
    (tape : Bits e) (f : W k l g r → Space b) (ψ : States k l g r) :=
  bundle layout tags (physical p m tape f) (ready dual D ψ)

theorem segment_error
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : SetZero ψ)
    (hL : evolutionReady a A L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖ψ‖ = 1)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (layout : Layout M (e+(2*p+4)+b+m) h) (tags : Fin D.n → Bits h)
    (htags : Function.Injective tags)
    (hp : τ+1 ≤ p) (address : ℕ → Fin (τ+2) → Fin e) (tape : Bits e)
    (f : W k l g r → Space b) (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖)
    (U : ℕ → Circuit (2*p+4+b+m)) (u : ℕ → ℝ)
    (ht : ∀ i < OriginalAlphabet.PulseAddress.total L, clock τ (u i) = u i)
    (hread : ∀ i < OriginalAlphabet.PulseAddress.total L, tape ∘ address i = code (clockWord τ (u i))) :
    let B := quality ((A+1)+1) a countPower
    let N := repetitions L (A+1) a
    let σ := PaddedTime.scale y N
    let X := prefixState (chosen_count hg) dual L y (σ/2)
    let J := encoded dual D layout tags tape f
    (∀ i < OriginalAlphabet.PulseAddress.total L, |u i-PulseGrid.traceTimes L dual y σ i| ≤
      ((2:ℝ)^clockDepth a B L countPower)⁻¹) →
    (∀ v : States k l g r, SetZero v → ‖v‖ = 1 →
      ∀ i < OriginalAlphabet.PulseAddress.total L, ∀ j,
        let q := OriginalAlphabet.PulseAddress.choice L i
        let x := X (ready dual D v) i j
        let z := x - discard k l r (chosen_count hg) dual L q x
        let z' := phase (generator k l g r dual (choice q)) (-(signed q (u i/2))) z
        let localize := fun w => rack m (code (quant p (u i/2))) (f w)
        ‖Model.run (U i) (localize z) - localize z'‖ ≤ Real.exp (-(B+1)*L) * ‖z‖) →
    ‖Model.run (segment A a L layout address U) (J ψ) -
      J (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤
        Real.exp (-A*L) := by
  intro B N σ X J herr hu
  obtain ⟨hL₀,hl,hB,_,he₀⟩ := hL
  have heq : g*r = 2^bits L countPower d := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL₀ hd heq (smallPower ((A+1)+1) (a+1))
  have hσ : |σ| ≤ ((L:ℝ)^smallPower ((A+1)+1) (a+1))⁻¹ := (hN.2 y hy).1
  obtain ⟨hm,hs',_⟩ := chosen_regime hL₀ ha hs hg hr
  let P := fun x : States k l g r => SetZero x ∧ ‖x‖ = 1
  let F := fun x : States k l g r => orbit dual y x (4*(σ/2)^4)
  have hf' (x : States k l g r) (h : P x) : P (F x) :=
    ⟨h.1.orbit _ _ _,(orbit_norm dual y x _).trans h.2⟩
  let V := instanceList layout address U
  let I := bundle layout tags (physical p m tape f)
  have hr' (v : States k l g r) (hv : P v) :
      ‖Model.run (gates V (OriginalAlphabet.PulseAddress.total L)) (J v)-J (F v)‖ ≤
        2*Real.exp (-((A+1)+1)*L) := by
    let r := X (ready dual D v)
    have hw (i : ℕ) (hi : i < OriginalAlphabet.PulseAddress.total L) :
        ‖Model.run (V i) (I (r i)) - I (r (i+1))‖ ≤ 4*Real.exp (-(B+1)*L) :=
      pointwise (chosen_count hg) dual D v hv.2 y σ hL₀ ha hl (by linarith)
        hm hs' hC hD hk hk' hσ hB i hi layout tags htags hp (address i) tape f hf (U i)
        (u i) (ht i hi) (hread i hi) (herr i hi) (hu v hv.1 hv.2 i hi)
    have hc := (single_error V I r _ hw).trans
      (charge_segment (A:=(A+1)+1) hL₀ ha (by
        rw [← OriginalAlphabet.PulseAddress.count L dual y]
        exact (PaddedPhysical.schedule_budget hL₀ dual y).1))
    have ht₀ := continuous_step (a:=a+1) (A:=(A+1)+1) (chosen_count hg) dual y D v hv.1
      hL₀ (by linarith) hl hm hs' hC hD hk hk' hv.2 (half_bound hσ)
    dsimp only [r,X] at hc
    rw [prefix_zero,prefix_full] at hc
    rw [two_mul]
    dsimp only [J,encoded,F]
    dsimp only [I] at hc
    with_reducible refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hc ?_)
    exact (bundle_distance layout tags htags _ (physical_distance p m tape f hf) _ _).trans ht₀
  have h₀ := batch_bound V J P F _ (period A a L) hf' ψ ⟨hψ,hn⟩ hr'
  have hend : F^[period A a L] ψ =
      QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ :=
    ideal_end dual y N hN.1 ψ
  rw [hend] at h₀
  have h₁ := charge_all (A:=A+1) hL₀ he₀
  rw [add_sub_cancel_right] at h₁
  exact h₀.trans h₁

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Correct
section

/-! Norm control on the real, marked and padded uniform program, with
physical storage separated from the logical cap. -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerNext InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open QueryCapacity (requests)
open InteractionLayerRoute (table table_map)
open InteractionLayerShare (Positive collect)
open SmallCycleControl (registers)
variable {M N d R A : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}
  {sizes : Finset ℕ} {l : List InteractionLayerNext.Slot.Item}

variable {P : ℕ}

section
variable {x y : X → Space n}

theorem scheduled_error (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hd : 0 < d) (hD : d ≤ D) {l : List (Job n (bits N))}
    (hq : Suitable M d (l.map Job.tag)) (hs : Runs D l x y) :
    correct A (program V N D A l) x y (l.length * (δ + roundoff (bits N) M d D)) := by
  induction l generalizing x with
  | nil =>
    change x = y at hs
    subst y
    apply correct_of_forward
    intro i
    change ‖x i‖ = ‖x i‖ ∧ ‖clean n A (x i) - clean n A (x i)‖ ≤ _
    simp
  | cons u l ih =>
    obtain ⟨z,hu,hz⟩ := hs
    obtain ⟨hk,hK,hj,hJ⟩ := hq u.K u.j List.mem_cons_self
    have hv := h.slots u.K u.j hk hK hj (hJ.trans hD)
    have hδ := h.nonneg
    have hc : correct A (u.code V N D A) x z (δ + roundoff (bits N) M d D) :=
      correct_of_forward (fun i => ⟨((Job.step hu).norm i).symm,
        Job.error hu hv hA hK hJ hδ (hd.trans_le hD) i⟩)
    rw [program_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (δ+_)]
    exact correct_append hc (ih (fun K j h' => hq K j (List.mem_cons_of_mem _ h')) hz)

end

theorem scheduled_perm (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hM : 0 < M) (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {s : List (Job n (bits N))} (hp : (s.map Job.tag).Perm (requests M sizes))
    {x y : X → Space n} (hs : Runs D s x y) :
    correct A (program V N D A s) x y (QueryPhysical.accuracy (bits N) M d D δ) := by
  have hq : Suitable M d (s.map Job.tag) := by
    intro K j hk
    obtain ⟨hm,hj'⟩ := QueryCapacity.requests_mem (hp.mem_iff.mp hk)
    exact ⟨QueryCapacity.bucket_pos hM hm,(QueryCapacity.bucket_spec hm).1,hj j hj'⟩
  have hδ := h.nonneg
  have hc := count_le _ hq
  rw [List.length_map] at hc
  have hw : work (s.map Job.tag) ≤ capBill M :=
    (hp.map Prod.fst).sum_eq.trans_le (QueryCapacity.requests_bill M hsz)
  exact correct_mono (scheduled_error h hA hd hD hq hs)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.trans hw)) (by unfold roundoff; positivity))

theorem coherent (h : Rack V lib P N M D G δ) (hA : M*(G*(P+1)) ≤ A)
    (hM : 0 < M) (hd : 0 < d) (hD : d ≤ D)
    (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (hl : l.Nodup) (hr : l.Perm (table M sizes))
    {x y : X × Positive M → Space (span (bits N) n l)}
    (hs : Runs D (tableJobs (bits N) n hl) x y)
    (hw : 0 < registers M+span (bits N) n l+A) (a : X → ℂ) :
    correct A
      (paddedProgram V N D A hw ((tableJobs (bits N) n hl).map (Job.shift (registers M))))
      (collect a x) (collect a y) (QueryPhysical.accuracy (bits N) M d D δ) := by
  have hp := table_permutation (bits N) n hl hr
  apply padded_correct hw
  refine scheduled_perm h hA hM hd hD hsz hj
    (s:=(tableJobs (bits N) n hl).map (Job.shift (registers M))) ?_ ?_
  · rw [shift_tags]
    exact hp
  · apply hs.shared a
    intro u hu
    have hm : (u.K,u.j) ∈ requests M sizes := hp.mem_iff.mp (List.mem_map_of_mem (f:=Job.tag) hu)
    exact (hj _ (QueryCapacity.requests_mem hm).2).1

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Loop
section

/-! All nested loops use the full physical reserve. The charge is
proportional only to the logical reserve and ordinary loop markers. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open CircuitPrinter (entry stream stream_succ slab slabFee fee Family)
variable {V U : Family} {lib : Library} {P N M d D w r B : ℕ} {H : ℝ}
    {l : List ℕ} {v : Σ n, Circuit n} {f : Family}

theorem widened (w P B : ℕ) : w*(P+1)+1 ≤ (w+1+B)*(P+1) := by
  rw [add_mul,add_mul,one_mul]
  omega

theorem entry_trace (h : Trace V lib P N M d D B H v l)
    (hv : v.1 ≤ w*(P+1)+1) :
    Trace V lib P N M d D (w+1 + (B+2)) H ⟨_,entry (w*(P+1)) v⟩ l := by
  obtain ⟨k,hk,g,hg,ks,hs,hr⟩ := h.receipt
  have ht := (hr.pad hv).seq (Receipt.gates (Slot.stamp (Nat.succ_pos _)))
  rw [List.append_nil,List.append_nil,Slot.stamp_length] at ht
  rw [entry,reserve_eq v hv]
  exact of_receipt ht (widened ..) (by omega) (by omega) (by omega)
    (h.2.2.2.1.trans (by omega))

theorem stream_trace
    (h : ∀ i < r, (f i).1 ≤ w*(P+1)+1 ∧ ∃ l, Trace V lib P N M d D B H (f i) l) :
    ∃ l, Trace V lib P N M d D (fee w r B) H (stream (w*(P+1)) r f) l := by
  induction r with
  | zero =>
    exact ⟨[],Trace.gates [] (widened ..) (Nat.zero_le _)⟩
  | succ r ih =>
    obtain ⟨hv,l,hl⟩ := h r (Nat.lt_succ_self _)
    obtain ⟨l',hl'⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have ht := hl'.seq (entry_trace hl hv)
    rw [show CircuitPrinter.fee w (r+1) B = CircuitPrinter.fee w r B + (w+1+(B+2)) by
      rw [CircuitPrinter.fee,CircuitPrinter.fee,Nat.succ_mul,← Nat.add_assoc (w+1)]]
    refine ⟨l'++l,?_⟩
    change Trace V lib P N M d D _ H
      ⟨w*(P+1)+1,(stream (w*(P+1)) (r+1) f).2⟩ _
    rw [stream_succ]
    exact ht

theorem slab_trace {q i j rows cycles bands : ℕ}
    (h : ∀ r < rows, ∀ c < cycles, ∀ b < bands,
      let v := U (CircuitPrinter.itemKey q i j r c b)
      v.1 ≤ w*(P+1)+1 ∧ ∃ l, Trace V lib P N M d D B H v l) :
    ∃ l, Trace V lib P N M d D (slabFee w rows cycles bands B) H
      (slab U (w*(P+1)) rows cycles bands (CircuitPrinter.placeKey q i j)) l := by
  refine stream_trace (fun r hr => ⟨le_rfl,stream_trace (fun c hc => ⟨le_rfl,?_⟩)⟩)
  exact stream_trace (h r hr c hc)

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Machine
section

/-! Generate all slab, cycle, band and pulse directions at the actual
physical width. Charges use the independent logical count. -/
set_option autoImplicit false
set_option maxRecDepth 7400
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model EffectiveLibraryBits A2TM InteractionLayerNext QueryPhysical
open SmallUniform (nplus nprod npow)
open CircuitPrinter (Family placeKey requestOf requestOf_fast bandSize ticks ticks_fast bandSize_fast
  stream slab loop loop_printed issue issue_printed visitCount visitCount_fast)

variable {V U A : Family}
def body (V U : Family) (s : ℕ) (z : ℕ) :=
  let q := requestOf z
  slab U (room V s q) (reqN q ^ 6) (ticks (reqN q))
    (bandSize (reqM q) (reqd q)) z

theorem body_eq (V U : Family) (s q i j : ℕ) :
    body V U s (placeKey q i j) =
      slab U (room V s q) (reqN q ^ 6) (ticks (reqN q))
        (bandSize (reqM q) (reqd q)) (placeKey q i j) := by
  simp only [body,requestOf,placeKey,Nat.unpair_pair]

theorem body_printed (hv : Printed V) (hu : Printed U) (s : ℕ) :
    Printed (body V U s) := by
  let w := fun z => room V s (requestOf z)
  let r := fun z => reqN (requestOf z) ^ 6
  let c := fun z => ticks (reqN (requestOf z))
  let b := fun z => bandSize (reqM (requestOf z)) (reqd (requestOf z))
  have hm := reqM_fast.comp requestOf_fast
  have hn := reqN_fast.comp requestOf_fast
  have hw : Fast w := (room_fast hv.1 s).comp requestOf_fast
  have hr : Fast r := npow hn 6
  have hc : Fast c := ticks_fast hn
  have hb : Fast b := bandSize_fast hm (reqd_fast.comp requestOf_fast)
  let f := loop (fun z => w (requestOf z)) (fun z => b (requestOf z)) U
  have hf : Printed f := loop_printed (hw.comp requestOf_fast) (hb.comp requestOf_fast) hu
  let g := loop (fun z => w z.unpair.1) (fun z => c z.unpair.1) f
  have hg : Printed g :=
    loop_printed (hw.comp TMPair.unpair.fst) (hc.comp TMPair.unpair.fst) hf
  have he : body V U s = loop w r g := by
    funext z
    simp only [body,slab,g,f,loop,w,r,c,b,requestOf,Nat.unpair_pair]
  rw [he]
  exact loop_printed hw hr hg

def core (V U : Family) (s q : ℕ) :=
  stream (room V s q) (visitCount (reqN q)) (CircuitPrinter.issue (body V U s) q)

def mounted (V A U : Family) (s q : ℕ) :=
  chain (chain (A q) (core V U s q)) (Slot.undoCall (A q))

def machine (V A U : Family) (s : ℕ) := dispatch (mounted V A U s)

theorem core_printed (hv : Printed V) (hu : Printed U) (s : ℕ) : Printed (core V U s) := by
  let F := fun z : ℕ => CircuitPrinter.issue (body V U s) z.unpair.1 z.unpair.2
  have hf : Printed F := issue_printed (body_printed hv hu s) TMPair.unpair.fst TMPair.unpair.snd
  let w := fun q => room V s q
  let r := fun q => visitCount (reqN q)
  have he : core V U s = loop w r F := by
    funext q
    simp only [core,loop,w,r,F,Nat.unpair_pair]
  rw [he]
  exact loop_printed (room_fast hv.1 s) (visitCount_fast reqN_fast) hf

theorem machine_printed (hv : Printed V) (ha : Printed A) (hu : Printed U) (s : ℕ) :
    Printed (machine V A U s) :=
  dispatch_printed (chain_printed (chain_printed ha (core_printed hv hu s))
    (Slot.undoCall_printed ha))

theorem issued_width (V U : Family) (s q r : ℕ) :
    (CircuitPrinter.issue (body V U s) q r).1 = room V s q+1 := by
  simp only [CircuitPrinter.issue,Slot.selectCall_width,body_eq,slab,stream]

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Program
section

/-! The sequence of the four orientations, fully billed even if
physical workspace exceeds the logical bound. -/
set_option autoImplicit false
set_option maxRecDepth 7400
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model EffectiveLibraryBits InteractionLayerNext QueryPhysical
open CircuitPrinter (Family bandSize itemKey ticks issue pLevel indexI indexJ slabFee coreFee
  barred adjoint)

theorem chain_trace {P N M d D B F : ℕ} {H : ℝ} {V : Family} {lib : Library}
    {c c' : Σ n, Circuit n} {l l' : List ℕ}
    (h : Trace V lib P N M d D B H c l)
    (h' : Trace V lib P N M d D F H c' l') :
    Trace V lib P N M d D (B+F) H (chain c c') (l++l') := by
  obtain ⟨k,hk,g,hg,ks,hs,hc⟩ := h.receipt
  obtain ⟨k',hk',g',hg',ks',hs',hc'⟩ := h'.receipt
  have hp := (hc.pad (le_max_left c.1 c'.1)).seq (hc'.pad (le_max_right c.1 c'.1))
  refine of_receipt hp (max_le (h.1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (h'.1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
    (Nat.add_le_add hk hk') (Nat.add_le_add hg hg') ?_ ?_
  · rw [List.sum_append]
    exact Nat.add_le_add hs hs'
  rw [squares_append]
  exact Nat.add_le_add h.2.2.2.1 h'.2.2.2.1

section
variable {V A U : Family} {lib : Library} {N M d w D a b s B C : ℕ}
    {H : ℝ} {l : List ℕ}

def ItemTrace (V U : Family) (lib : Library) (N M d w D a b s B : ℕ) (H : ℝ) :=
  ∀ i j, ∀ r < N^6, ∀ c < ticks N, ∀ k < bandSize M d,
    let v := U (itemKey (request N M d w D a b) i j r c k)
    v.1 ≤ M*N^s*(extra V N M D+1)+1 ∧ ∃ l, Trace V lib (extra V N M D) N M d D B H v l

theorem issued_trace (h : ItemTrace V U lib N M d w D a b s B H) (r : ℕ) :
    let q := request N M d w D a b
    ∃ l, Trace V lib (extra V N M D) N M d D (slabFee (M*N^s) (N^6) (ticks N) (bandSize M d) B) H
      (CircuitPrinter.issue (body V U s) q r) l := by
  intro q
  let i := indexI (pLevel N) r
  let j := indexJ (pLevel N) r
  obtain ⟨l,hl⟩ := slab_trace (h i j)
  have ht := hl.selectCall (barred j r) (adjoint r)
  refine ⟨if adjoint r then l.reverse else l,?_⟩
  simp only [q,CircuitPrinter.issue,body_eq,room,reqN_request,reqM_request,reqd_request,reqD_request]
  with_reducible exact ht

theorem core_trace (h : ItemTrace V U lib N M d w D a b s B H) :
    ∃ l, Trace V lib (extra V N M D) N M d D (coreFee N M d s B) H
      (core V U s (request N M d w D a b)) l := by
  simp only [core,room,reqN_request,reqM_request,reqD_request,coreFee]
  refine stream_trace (fun r _ => ⟨?_,issued_trace h r⟩)
  rw [issued_width,room,reqM_request,reqN_request,reqD_request]

theorem mounted_trace (h : ItemTrace V U lib N M d w D a b s B H)
    (ha : Trace V lib (extra V N M D) N M d D C H (A (request N M d w D a b)) l) :
    ∃ v, Trace V lib (extra V N M D) N M d D (C+coreFee N M d s B+C) H
      (mounted V A U s (request N M d w D a b)) v := by
  obtain ⟨v,hv⟩ := core_trace h
  exact ⟨_,chain_trace (chain_trace ha hv) ha.dagger⟩

end
end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Motion
section

/-! The two physical pulses use the public, padded packet.  A single
error estimate applies simultaneously to every positive length. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerNext InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerRoute (table table_nodup rotating total)
open InteractionLayerEvolve (rects cutFrame cutWidth clocks)
open InteractionLayerShare (guarded Positive collect)
open QuerySegmentsLayer (Full)
open QueryCapacity (Pulse zone)
open SmallCycleControl (registers)
variable {M d w N R A : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

theorem turn_correct (hi : Pool V lib N M D G δ) (hM : 0 < M)
    (hA : M*(G*(extra V N M D+1)) ≤ A)
    (hd : 0 < d) (hD : d ≤ D)
    (e : X × Positive M → Fin (2*M) ≃ Sites M)
    (blank : Fin d) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
    {q w : X × Positive M → ℕ} {c : X × Positive M → Bool}
    {P Q : ∀ x, Fin (q x) → Finset (Sites M)}
    (h : ∀ x, Pulse (rects (P x) (Q x) d)) (he : ∀ x i, P x i ∪ Q x i ⊆ zone M (c x))
    (hw : ∀ x, w x ≤ D) (tag : X × Positive M → Bits n)
    (v : X × Positive M → Full M d)
    (hv : ∀ x U, guarded (w x) (e x) (P x) (Q x)
      (InteractionLayerEvolve.run Prod.fst (rects (P x) (Q x) d) D (τ x) U (v x))) (a : X → ℂ) :
    let hjs := two_nodup d d
    let enc := realize (bits N) n (orderedNodup M hjs) (ordered_one M d)
    correct A (sharedPair V N D A M n d d).2
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x) (v x)))
      (collect a fun x => enc (rotating (bits N) (τ x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (τ x) (v x)))) (QueryPhysical.accuracy (bits N) M d D δ) := by
  intro hjs enc
  exact coherent hi hA hM hd hD (by simp)
    (by intro j hj; obtain rfl := Finset.mem_singleton.mp hj; exact ⟨hd,le_rfl⟩)
    (orderedNodup M hjs) (ordered_one M d)
    (turns (bits N) (ordered_one M d) e blank τ ht (hd.trans_le hD) h he hw tag v hv) (shift_room M _ _) a

theorem pair_root (V : ℕ → Σ n, Circuit n) (t N D M n : ℕ) (hd : 0 < d) :
    pair V t N D M d 0 n = sharedPair V N D (M*N^t*(extra V N M D+1)) M n d d := by
  simp [pair,lowerSize,upperSize,max_eq_right (show 1 ≤ d from hd),Nat.sub_add_cancel hd]

end FourierSchur.MainSwap.Wide
namespace FourierSchur.MainSwap.Wide
open InteractionLayerNext InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerRoute (table)
open InteractionLayerEvolve (cutFrame cutWidth clocks)
open InteractionLayerShare (Positive collect sizes)
open QueryCutLevel QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M d N R w : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

variable {b : ℕ}
  (hi : Pool V lib N M D G δ) (hM : 0 < M) (hg : G ≤ N^t) (hd : 0 < d) (hD : d ≤ D)
  (hb : b ≤ Nat.clog 2 d)
  (e : X × Positive M → Fin (2*M) ≃ Sites M)
  {rs : X × Positive M → QueryKey.Layer (Sites M) d}
  (hl : ∀ i, Level m (rs i)) (hr : ∀ i, QuerySegmentsStatic.Regular Prod.fst (rs i) ∧ QueryKey.Static (rs i))
  (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n)
  (u : ∀ i, QueryFlow.Sector (QuerySegmentsTemplate.sector (e i) (rs i) w)) (a : X → ℂ)
include hi hM hg hd hD hb hl hr hj hw ht

theorem retag_depth (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := (realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho).trans
      (retag (bits N) (orderedNodup M (widthsAt_valid hd hb).1) f)
    correct (M*N^t*(extra V N M D+1)) (pair V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) (QueryPhysical.accuracy (bits N) M d D δ) := by
  intro ho enc
  refine coherent hi (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hg)) hM hd hD
    (InteractionLayerShare.sizes_card d b) (InteractionLayerShare.sizes_bound d b)
    (orderedNodup M (widthsAt_valid hd hb).1) ho ?_ (shift_room M _ _) a
  apply Runs.pointwise
  intro i
  apply retag_runs (orderedNodup M (widthsAt_valid hd hb).1) f
  exact fixed_arms (bits N) (e i) (hl i) (hr i) (fun j h => (InteractionLayerShare.sizes_bound d b j h).1)
    (hj i) hw (fun _ : Unit => τ i) (fun _ => ht i) (fun _ => tag i) (fun _ => u i) ho

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Pulse
section

/-! Genuine coherent turn and retagged cut devices, including the
vacuum and common external tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerGeneral
open Model InteractionLayerNext QueryPhysical
open InteractionLayerShare (Positive FullFamily collect ordering inflate)
open InteractionLayerRoute (fullFrame rotating)
open InteractionLayerAddress (readKeys)
open InteractionLayerCommon (index)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {M d D w N G R m t n : ℕ} {V : CircuitPrinter.Family} {lib : Library}
  {X : Type} {δ τ : ℝ} {x y : FullFamily M d X}

theorem turn_pulse (hi : Pool V lib N M D G δ) (hM : 0 < M) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D)
    {g e j : Fin (bandCount M)} {b : Bool} {en : ℕ → Bool}
    (h : ∀ k : Positive M, RegisterBus.Fired D w m (g,.inl (b,e,j))
      (en k.val.val) τ (x k) (y k)) (tag : X × Positive M → Bits n) (a : X → ℂ) :
    Pointwise (pair V t N D M d 0 n)
      (turnState N hd g.val e.val j.val b en τ tag a x)
      (turnState N hd g.val e.val j.val b en τ tag a y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  obtain ⟨r,hr⟩ := RegisterBus.turn_rows h hd
  have hc := turn_correct hi hM (A:=M*N^t*(extra V N M D+1))
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hg)) hd hD
    (fun _ : X × Positive M => ordering M) ⟨0,hd⟩ (fun z => (r z.2).t) (fun z => (r z.2).ht)
    (q:=fun _ => 2^g.val) (w:=fun _ => w) (c:=fun _ => b)
    (P:=fun z => (r z.2).P) (Q:=fun z => (r z.2).Q)
    (fun z => (r z.2).pulse) (fun z => (r z.2).side) (fun _ => hw) tag
    (fun z => inflate hd z.2.val (x z.2 z.1)) (fun z => (r z.2).safe z.1) a
  simp only [← fun k => (r k).result] at hc
  simp only [rotating,← fun k => (r k).key,fun k => (hr k).1,fun k => (hr k).2] at hc
  rw [pair_root _ _ _ _ _ _ hd]
  exact one_correct hc

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open InteractionLayerGeneral
open Model InteractionLayerNext QueryPhysical
open InteractionLayerShare (Positive FullFamily collect ordering inflate sizes live_sizes)
open InteractionLayerLink (Branch Strips full phased lift_level lift_regular lift_static
    static_of_cut grow_sector extend_evolution)
open InteractionLayerEvolve (cutWidth cutFrame clocks)
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open QueryCutLevel (Level)
open InteractionLayerWire (hamiltonian)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M d D w N G R m t n : ℕ} {V : CircuitPrinter.Family} {lib : Library}
  {X : Type} {δ : ℝ} {x y : FullFamily M d X}

theorem retag_pulse (hi : Pool V lib N M D G δ) (hM : 0 < M) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D) (hm : m ≤ Nat.clog 2 d)
    {rs : Strips M d} (hl : ∀ k, Level m (rs k)) {τ : Positive M → ℝ} {j : Fin 3}
    (hb : ∀ k, Branch D w j (rs k) (τ k) (x k) (y k))
    (tag : X × Positive M → Bits n) (a : X → ℂ)
    (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) :
    Pointwise (pair V t N D M d m (cutWidth n M d))
      (cutReordered N hd hm f rs τ tag a (phased rs j x))
      (cutReordered N hd hm f rs τ tag a (phased rs j y))
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  have hs (z : X × Positive M) :
      ∃ u : QueryFlow.Sector (QuerySegmentsTemplate.sector (ordering M) (full rs z.2) w),
        QueryFlow.embed (ordering M) _ u =
        inflate hd z.2.val (phased rs j x z.2 z.1) := by
    obtain ⟨v,hv⟩ := (hb z.2).initial z.1
    obtain ⟨u,hu⟩ := grow_sector (rs:=rs z.2) (w:=w) hd z.2.val (source z.2.val.val) v
    exact ⟨u,hu.trans (congrArg (inflate hd z.2.val) hv)⟩
  choose u hu using hs
  have ht (z : X × Positive M) :
      QueryPrecision.evolution (hamiltonian (full rs z.2)) D (τ z.2)
        (QueryFlow.embed (ordering M) _ (u z)) =
        inflate hd z.2.val (phased rs j y z.2 z.1) := by
    rw [hu]
    exact (extend_evolution (rs:=rs z.2) hd z.2.val (hb z.2).valid.1 D (τ z.2)
      (phased rs j x z.2 z.1)).symm.trans
        (congrArg (inflate hd z.2.val) ((hb z.2).result z.1))
  have hp := retag_depth hi hM hg hd hD hm (fun _ : X × Positive M => ordering M)
    (rs:=fun z => full rs z.2)
    (fun z => lift_level (k:=z.2.val) (hl z.2))
    (fun z => ⟨lift_regular (k:=z.2.val) (hb z.2).valid.1,
      lift_static (k:=z.2.val) (static_of_cut (hb z.2).valid)⟩)
    (fun z => live_sizes (lift_level (k:=z.2.val) (hl z.2)))
    hw (fun z => τ z.2) (fun z => (hb z.2).clock) tag u a f
  simp only [ht] at hp
  simp only [hu] at hp
  exact one_correct hp

end FourierSchur.MainSwap.Wide

end
end
