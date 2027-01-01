import FourierSchur.PulseCircuits.VariableRepeat
import FourierSchur.PulseCircuits.VariableScan
import FourierSchur.PulseCircuits.TapePrinted
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.Encodings.RectCreateRoute

-- Pulse Slot Restrict Flip
section

/-! The compiled sign on the whole direct sum of occupied words. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

def reflect (h : j ≤ 2^p*2^w) (x : inputs p w K) : inputs p w K :=
  ⟨WithLp.toLp 2 (fun i => ⟨parity _ _ (2^p*2^w) (inside h) (x.val i).val,
    parity_zero h _ (x.val i).property⟩),by
    intro i hi
    apply Subtype.ext
    change parity _ _ _ _ (x.val i).val = _
    rw [x.property i hi]
    exact map_zero _⟩

theorem twice (h : j ≤ 2^p*2^w) (x : inputs p w K) : reflect h (reflect h x) = x := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  apply Subtype.ext
  exact parity_squared (inside h) (x.val i).val

theorem phase (K : ℕ) (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) :
    ∃ G : Circuit (width (Pair p w K)), G.length ≤ fee K p w ∧
      ∀ x : inputs p w K, run G (encodeWords x) = encodeWords (reflect h x) := by
  obtain ⟨G,hG,hg⟩ := masked_phase K h hj
  refine ⟨G,hG,fun x => ?_⟩
  rw [encodeWords,encodeWords,collect,collect,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact hg (.sites i.1.1 i.1.2) (.sites i.2.1 i.2.2) (x.val i).val

theorem reflect_norm (h : j ≤ 2^p*2^w) (x : inputs p w K) : ‖reflect h x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(reflect h x).val‖^2 = ‖x.val‖^2
  refine (PiLp.norm_sq_eq_of_L2 _ (reflect h x).val).trans (Eq.trans ?_ (PiLp.norm_sq_eq_of_L2 _ x.val).symm)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a : ℝ => a^2)
    (ContinuousLinearMap.norm_map_of_mem_unitary (parity_unitary _ _ _ (inside h)) (x.val i).val)

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Threshold
section

/-! Diagonal action of the exact list for the augmented threshold,
including thresholds in the upper half of the letter range. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open Control
open Hot (bankLayout_at)

theorem one_site (e : d = 2^b) (h : j < 2^(b+1)) (i : Fin k)
    (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)) :
    run (atSite l b j i) v x = scalar j ((pairIndex k l e x).1 i).val * v x := by
  let f := slotAt b l i
  have hx : (splitBits f x).2 = GridTensorCore.read (dataWires k l b) x (.inl i) := by
    funext u
    rw [splitBits_active,read_at]
    exact congrArg x (bankLayout_at _ _ _)
  have hv : Model.split f v (splitBits f x).1 (splitBits f x).2 = v x := by
    rw [split_apply]
    exact congrArg v ((splitBits f).symm_apply_apply _)
  change run (place f (letter b j)) v x = _
  rw [run_place,extend_apply,letter_action h,hv,hx,pairIndex_left,letterIndex_val,scalar]
  split <;> simp

theorem many (e : d = 2^b) (h : j < 2^(b+1)) (t : List (Fin k)) (ht : t.Nodup)
    (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)) :
    run (t.flatMap (atSite l b j)) v x =
      (∏ i ∈ t.toFinset, scalar j ((pairIndex k l e x).1 i).val) * v x := by
  induction t generalizing v with
  | nil => simp [Model.run]
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp ht
    rw [List.flatMap_cons,run_append,ih ht,one_site e h,List.toFinset_cons,
      Finset.prod_insert (by simpa using hi),mul_left_comm,← mul_assoc]

def phase (p w K j : ℕ) : Circuit (dataSize K K (digits p w)) := Threshold.Parity.program (K,K,digits p w,limit p w j)

theorem read (h : j ≤ 2^p*2^w) (x : Pair p w K) (v : Space (dataSize K K (digits p w))) :
    run (phase p w K j) v (words x) =
      (∏ i, if x.1.1 i then OriginalAlphabet.sign (inside h) (x.1.2 i) else 1) * v (words x) := by
  have ha : (List.finRange K).toFinset = Finset.univ := by ext; simp
  change Model.run (Threshold.word K K (digits p w) (limit p w j)) v (words x) = _
  rw [Threshold.word,many (digits_eq p w) (limit_lt h) _ (List.nodup_finRange K),ha]
  simp only [words,Equiv.apply_symm_apply,threshold h]

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Factor
section

/-! Independent of the contents of unused sites. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open SiteWidth
theorem product (s : Bits K) (x : Source p w K) (u : CharAt p w → ℂ) :
    (∏ i, if s i then u (x i) else 1) =
      ∏ i, u ((wordEquiv (occupied s) x).2 i) := by
  have hv : (∏ i ∈ (occupied s)ᶜ, if s i then u (x i) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact if_neg (fun h => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
  rw [← Finset.prod_mul_prod_compl (occupied s),hv,mul_one,← Finset.prod_coe_sort,
    ← Equiv.prod_comp ((occupied s).orderIsoOfFin rfl).toEquiv]
  apply Finset.prod_congr rfl
  intro i _
  exact if_pos (Finset.mem_filter.mp ((occupied s).orderIsoOfFin rfl i).property).2

theorem factor (c : Frame p w K k) (x : Source p w k) (u : CharAt p w → ℂ) :
    (∏ i, if (c.fill x).1 i then u ((c.fill x).2 i) else 1) = ∏ i, u (x i) := by
  cases c with
  | sites s z =>
    change (∏ i, if s i then u (live s z x i) else 1) = _
    rw [product]
    simp only [live,Equiv.apply_symm_apply]

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Steps
section

/-! The same parity conjugation acts on every summand. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
variable {Z : Circuit s}

abbrev Program := FourierSchur.Pulse.Word (Fin 2)

def step (h : j ≤ 2^p*2^w) (i : Fin 2) (t : ℝ) (x : inputs p w K) :=
  if i = 0 then evolveAt true t x else reflect h (evolveAt true t (reflect h x))

noncomputable def execute (h : j ≤ 2^p*2^w) : Program → inputs p w K → inputs p w K
  | [],x => x
  | (i,t)::xs,x => execute h xs (step h i t x)

theorem step_at (h : j ≤ 2^p*2^w) (i : Fin 2) (t : ℝ) (x : inputs p w K) (z : Sectors p w K) :
    ((step h i t x).val z).val = (pulseFlow _ _ h).P i t (x.val z).val := by
  rw [pulse_actual,step]
  split <;> rfl

theorem execute_at (h : j ≤ 2^p*2^w) (u : Program) (x : inputs p w K) (z : Sectors p w K) :
    ((execute h u x).val z).val = Duhamel.evolve (pulseFlow _ _ h) u 1 (x.val z).val := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i,t⟩ := a
    rw [execute,ih,step_at,Duhamel.evolve,Module.End.mul_apply,mul_one]

theorem step_norm (h : j ≤ 2^p*2^w) (i : Fin 2) (t : ℝ) (x : inputs p w K) :
    ‖step h i t x‖ = ‖x‖ := by
  have hh (y : inputs p w K) : ‖evolveAt true t y‖ = ‖y‖ := by
    rw [← normalize_time (le_refl 1),action_norm]
  unfold step
  split <;> simp only [hh,reflect_norm]

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Input
section

/-! The Schur width implies the required restriction on each
nonzero sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

abbrev Block (j D : ℕ) (i : Sectors p w K) :=
  Retained.State (occupied i.1.1).card (occupied i.2.1).card j D

abbrev Raw (p w K j D : ℕ) :=
  PiLp 2 (Block (p:=p) (w:=w) (K:=K) j D)

def Fits (p w K j D : ℕ) :=
  ∀ n, n ≤ K → n ≤ j*D → n ≤ (2^p)*(2^w)*(2^w)

theorem fit (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (h : j ≤ D) :
    Fits p w K j D :=
  fun n => (chosen_regime hL ha hD hg hr).2.2 n _ h

theorem capacity (hc : Fits p w K j D) (x : Raw p w K j D) (i : Sectors p w K)
    (hi : ¬permitted i) : x i = 0 := by
  by_contra hn
  have he := OriginalAlphabet.lengths (x i) hn
  exact hi ⟨hc _ (Frame.le (.sites i.1.1 i.1.2)) he.1,hc _ (Frame.le (.sites i.2.1 i.2.2)) he.2⟩

def embed (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (x : Raw p w K j D) : inputs p w K :=
  ⟨WithLp.toLp 2 (fun i => ⟨pad _ _ (inside h) hw (x i),pad_setZero h hw (x i)⟩),by
    intro i hi
    apply Subtype.ext
    change pad _ _ (inside h) hw (x i) = _
    rw [capacity hc x i hi]
    exact map_zero _⟩

theorem embed_norm (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (x : Raw p w K j D) : ‖embed h hw hc x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(embed h hw hc x).val‖^2 = _
  refine (PiLp.norm_sq_eq_of_L2 _ (embed h hw hc x).val).trans
    (Eq.trans ?_ (PiLp.norm_sq_eq_of_L2 _ x).symm)
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℝ => z^2) (pad_norm (inside h) hw (x i))

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Pulse
section

/-! One counted outer pulse on arbitrary superpositions of lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

def realizes (Z : Circuit s) (d q B : ℕ) (F : inputs p w K → inputs p w K) (δ : ℝ) : Prop :=
  ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ V : Circuit M, budget Z d V q B ∧
    ∀ x, ‖x‖ = 1 → ‖defect V e (encodeWords x) (encodeWords (F x))‖ ≤ δ

theorem of_block (hδ : 0 ≤ δ) {dual : Bool} {t : ℝ}
    (hf : cleanBlock.{0} Z d q K p w B dual t δ) :
    realizes Z d q (2*saveCost p w K+B) (evolveAt (p:=p) (w:=w) (K:=K) dual t) δ := by
  obtain ⟨M,e,V,hV,hv⟩ := together_block hδ hf
  refine ⟨M,e,V,hV,fun x hx => ?_⟩
  have he : ‖collect (wordsAt x)‖ = 1 := (encodeWords_norm x).trans hx
  have h := hv (wordsAt x) (allowed x)
  rw [he,one_mul] at h
  exact h

theorem pulse (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) (i : Fin 2) (t : ℝ)
    (hf : realizes Z d q B (evolveAt (p:=p) (w:=w) (K:=K) true t) δ) :
    realizes Z d q (2*fee K p w+B) (step (K:=K) h i t) δ := by
  obtain ⟨M,e,V,hV,hv⟩ := hf
  by_cases hi : i = 0
  · refine ⟨M,e,V,hV.mono (Nat.le_add_left ..),fun x hx => ?_⟩
    rw [step,if_pos hi]
    exact hv x hx
  obtain ⟨C,hC,hc⟩ := phase K h hj
  refine ⟨M,e,surround e C V,Visit.wrapped e hC hV,fun x hx => ?_⟩
  rw [surround_norm (le_refl _) e,ReachPad_self,ReachPad_self,step,if_neg hi,hc,hc,twice]
  exact hv _ ((reflect_norm h x).trans hx)

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Frame
section

/-! A threshold letter program implements the first-word involution on
each frame, including arbitrary spare words. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PulseRoutePlace (transport transport_apply transport_ket)
open NandCompiler (ket)

theorem phase_ket (h : j ≤ 2^p*2^w) (x : Pair p w K) :
    Model.run (phase p w K j) (ket (words x)) =
      (∏ i, if x.1.1 i then OriginalAlphabet.sign (inside h) (x.1.2 i) else 1) • ket (words x) := by
  apply PiLp.ext
  intro u
  obtain ⟨y,rfl⟩ := words_full p w K u
  rw [read h,PiLp.smul_apply,smul_eq_mul]
  by_cases he : words y = words x
  · have hy : y = x := by
      apply Encoding.inj
      funext i
      obtain ⟨i,rfl⟩ := (wires K p w).surjective i
      rw [← order,← order] at he
      exact congrFun he i
    rw [hy]
  simp [ket,he]

theorem phase_frame (h : j ≤ 2^p*2^w) (c : Frame p w K k) (f : Frame p w K l)
    (v : States k l (2^p) (2^w)) :
    let W := transport (wires K p w).symm
    Model.run (phase p w K j) (W (registerPair c f v)) =
      W (registerPair c f (parity k l (2^p*2^w) (inside h) v)) := by
  intro W
  rw [registerPair,registerPair,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  unfold W
  rw [map_smul,map_smul,map_smul,transport_ket,Equiv.symm_symm,order,phase_ket h,parity_read]
  have he : (∏ i, if (paired c f (x,y)).1.1 i then
      OriginalAlphabet.sign (inside h) ((paired c f (x,y)).1.2 i) else 1) =
        ∏ i, OriginalAlphabet.sign (inside h) (x i) :=
    factor c x (OriginalAlphabet.sign (inside h))
  rw [he,smul_smul,mul_comm (v.val (x,y))]

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Action
section

/-! The actual width-restricted interaction, summed over pairs of masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

def act (dual : Bool) (t : ℝ) (x : Raw p w K j D) : Raw p w K j D :=
  WithLp.toLp 2 (fun i => Retained.evolution _ _ j D dual t (x i))

theorem act_zero (dual : Bool) (x : Raw p w K j D) : act dual 0 x = x := by
  apply PiLp.ext
  exact fun i => Retained.evolution_zero dual (x i)

theorem act_add (dual : Bool) (t u : ℝ) (x : Raw p w K j D) :
    act dual (t+u) x = act dual t (act dual u x) := by
  apply PiLp.ext
  exact fun i => Retained.evolution_add dual t u (x i)

theorem act_norm (dual : Bool) (t : ℝ) (x : Raw p w K j D) : ‖act dual t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine (PiLp.norm_sq_eq_of_L2 _ (act dual t x)).trans (Eq.trans ?_ (PiLp.norm_sq_eq_of_L2 _ x).symm)
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun z : ℝ => z^2) (Retained.evolution_norm dual t (x i))

theorem embed_act (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (x : Raw p w K j D) (dual : Bool) (t : ℝ) (i : Sectors p w K) :
    ((embed h hw hc (act dual t x)).val i).val =
      QueryPrecision.evolution (restricted _ _ h dual) ((2^p*2^w:ℕ):ℝ)
        (t*((2^p*2^w:ℕ):ℝ)/D) ((embed h hw hc x).val i).val :=
  (exact_evolution h hw (by positivity) dual D t (x i)).symm

theorem swap (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (t : ℝ) (x : Raw p w K j D) :
    embed h hw hc (act false t x) = evolveAt false (t*((2^p*2^w:ℕ):ℝ)/D) (embed h hw hc x) := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  apply Subtype.ext
  exact embed_act h hw hc x false t i

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Sequence
section

/-! Reuse clean wires across a whole word, with the actual sum of costs. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

theorem combine (F G : inputs p w K → inputs p w K)
    (hF : ∀ x, ‖F x‖ = ‖x‖) (h₁ : realizes Z d q B F δ)
    {Q D : ℕ} {ε : ℝ} (h₂ : realizes Z d Q D G ε) :
    realizes Z d (q+Q) (B+D) (fun x => G (F x)) (δ+ε) := by
  obtain ⟨m,h,C,hC,hc⟩ := h₁
  obtain ⟨N,i,V,hV,hv⟩ := h₂
  refine ⟨max m N,h.trans (le_max_left _ _),
    extendCircuit (le_max_left m N) C ++ extendCircuit (le_max_right m N) V,
    (Visit.extend hC _).join (Visit.extend hV _),fun x hx => ?_⟩
  exact (serial_bound C V h i _ (encodeWords (F x)) _).trans
    (add_le_add (hc x hx) (hv _ ((hF x).trans hx)))

theorem series (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) (u : Program)
    (hf : ∀ z ∈ u, realizes Z d q B (evolveAt (p:=p) (w:=w) (K:=K) true z.2) δ) :
    realizes Z d (u.length*q) (u.length*(2*fee K p w+B)) (execute (K:=K) h u)
      (u.length*δ) := by
  induction u with
  | nil =>
    let n := width (Pair p w K)
    refine ⟨n,le_refl _,[],by simpa using (Visit.ordinary Z d ([] : Circuit n)),fun v _ => ?_⟩
    simp [defect,Model.run,execute]
  | cons y u ih =>
    obtain ⟨i,t⟩ := y
    have hf' := hf (i,t) (List.mem_cons_self ..)
    dsimp only at hf'
    have h₁ := pulse (K:=K) h hj i t hf'
    have h₂ := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons,Nat.succ_mul,Nat.succ_mul,Nat.add_comm (u.length*q),
      Nat.add_comm (u.length*_),Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
    change realizes Z d _ _ (fun x => execute h u (step h i t x)) _
    exact combine (step (K:=K) h i t) (execute h u) (step_norm h i t) h₁ h₂

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Sum
section

/-! On the direct sum the two explicit orientations implement the same
reflection, with no ancillas and no assumptions on spare letters. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PulseRoutePlace (transport transport_apply transport_ket)
open NandCompiler (ket)

open Restrict (reflect twice)

def state (x : inputs p w K) := transport (wires K p w).symm (encodeWords x)

theorem state_norm (x : inputs p w K) : ‖state x‖ = ‖x‖ :=
  ((transport (wires K p w).symm).norm_map _).trans (encodeWords_norm x)

theorem physical_phase (h : j ≤ 2^p*2^w) (x : inputs p w K) :
    Model.run (phase p w K j) (state x) = state (reflect h x) := by
  unfold state encodeWords collect
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact phase_frame h (.sites i.1.1 i.1.2) (.sites i.2.1 i.2.2) (x.val i).val

theorem backward (h : j ≤ 2^p*2^w) (x : inputs p w K) :
    Model.run (dagger (phase p w K j)) (state x) = state (reflect h x) := by
  rw [run_dagger]
  exact (Model.run (phase p w K j)).symm_apply_eq.mpr
    ((physical_phase h (reflect h x)).trans (congrArg state (twice h x))).symm

theorem phase_fee (p w K j : ℕ) :
    (phase p w K j).length ≤ K*((digits p w+1)*(4*(digits p w+1)^4)) :=
  Threshold.cost K K _ _ (Nat.succ_pos _)

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Scale
section

/-! Extend the homogeneous outer-word estimate to arbitrary amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

theorem homogeneous {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F G : Module.End ℂ E) (h : ∀ u, ‖u‖ = 1 → ‖F u - G u‖ ≤ δ) (v : E) :
    ‖F v - G v‖ ≤ ‖v‖*δ := by
  by_cases hz : v = 0
  · simp [hz]
  let c := (‖v‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖v‖⁻¹ := by simp [c]
  have h₀ := norm_pos_iff.mpr hz
  have hv := h (c • v) (by rw [norm_smul,hc,inv_mul_cancel₀ h₀.ne'])
  rw [map_smul,map_smul,← smul_sub,norm_smul,hc] at hv
  exact (inv_mul_le_iff₀ h₀).mp hv

theorem scaled {S : ℕ} (h : j ≤ S) (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : S = 2^bits L countPower D) (hs' : (S:ℝ) ≤ Real.exp ((a+1)*L))
    {y : ℝ} (hy : |y| ≤ (S:ℝ)/D) (he : (2*bill A a)^2 ≤ L)
    (v : HaarPair.PairSpace k l S) :
    ‖Duhamel.evolve (pulseFlow k l h) (sequence L (A+1) (a+1) y) 1 v -
      QueryPrecision.evolution (restricted k l h true) S y v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) :=
  homogeneous (Duhamel.evolve (pulseFlow k l h) (sequence L (A+1) (a+1) y) 1)
    (QueryPrecision.evolution (averaged k l h) S y).toLinearMap
    (fun u hu => (contraction_program h hL hd hs hs' hy (bill_exponent he) u hu).2.2) v

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Request
section

/-! The binary request for the ordered phase contains only the existing
size key and the cutoff j. No mask or occupied-word size is input. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open Computability Model.Generation
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

def field (x : ℕ) := bits (All.L x) countPower (All.d x)
def issue (z : ℕ) : Threshold.Parity.Input :=
  let x := z.unpair.1
  let b := field x+1
  (upper x,upper x,b,2^b+z.unpair.2)

theorem small_field : Small field := by
  have hd : Fast All.d := GridPrinter.Request.parse_fast.snd.snd.snd.fst
  exact PulseAddress.small_width All.L_fast hd

theorem issue_fast : Fast (fun z => Threshold.Parity.key (issue z)) := by
  have hu := upper_fast.comp TMPair.unpair.fst
  have hb := (fadd small_field.binary (fast_const 1)).comp TMPair.unpair.fst
  have hs := (WalkPrinter.power_fast (fast_const 2) small_field).comp TMPair.unpair.fst
  have ht := fadd (fmul hs (fast_const 2)) TMPair.unpair.snd
  unfold Threshold.Parity.key issue
  simp only [pow_succ]
  exact pair_nat (pair_nat hu hu) (pair_nat hb ht)

def size (z : ℕ) := Threshold.Parity.size (issue z)
def program (z : ℕ) : Circuit (size z) := Threshold.Parity.program (issue z)

theorem uniform : Generation.Uniform SmallEraseTM.parameters size program := by
  let f := fun t => unsigned (Threshold.Parity.key (issue (TMParse.number t))) ++ TMParse.rest t
  have hf : Poly f :=
    cat (fast_unsigned.comp (issue_fast.comp TMParse.number_fast)) TMParse.rest_fast
  refine uniform_pullback Threshold.Parity.uniform issue SmallEraseTM.parameters f hf ?_
  intro x r
  unfold f Threshold.Parity.parameters
  rw [SmallEraseTM.query_eq,TMParse.number_unsigned,TMParse.rest_unsigned,Retained.Printer.request]
  rfl

theorem uniform_inverse : Generation.Uniform SmallEraseTM.parameters size
    (fun z => dagger (program z)) := TMAdjoint.uniform_dagger uniform

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Approx
section

/-! Summing squared sector errors without paying a factor for the number
of possible masks or inactive letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

theorem approximation (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : 2^p*2^w = 2^bits L countPower D)
    (hs' : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    {t : ℝ} (ht : |t| ≤ 1) (he : (2*bill A a)^2 ≤ L)
    (v : Raw p w K j D) :
    let y := t*((2^p*2^w:ℕ):ℝ)/D
    let u := sequence L (A+1) (a+1) y
    ‖encodeWords (execute h u (embed h hw hc v)) -
      encodeWords (embed h hw hc (act true t v))‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by
  intro y u
  rw [encoded_sub]
  let z := embed h hw hc v
  let x := execute h u z - embed h hw hc (act true t v)
  change ‖x.val‖ ≤ ‖v‖ * _
  have hy : |y| ≤ ((2^p*2^w:ℕ):ℝ)/D := PaddedTime.rescale ht _ _
  have hi (i : Sectors p w K) : ‖x.val i‖ ≤ ‖z.val i‖ * Real.exp (-(A+1)*L) := by
    change ‖((execute h u z).val i).val - ((embed h hw hc (act true t v)).val i).val‖ ≤ _
    rw [execute_at,embed_act]
    exact scaled h hL hd hs hs' hy he (z.val i).val
  have ha := (DigitalPulse.Edge.compare_reference
    (D:=fun i => ‖x.val i‖) (v:=fun i => ‖z.val i‖)
    (Real.exp_pos _).le (hasSum_fintype _).summable (fun i => ⟨norm_nonneg _,hi i⟩)).2
  simp only [tsum_fintype] at ha
  have hn (a : inputs p w K) : √(∑ i, ‖a.val i‖^2) = ‖a‖ :=
    (congrArg Real.sqrt (PiLp.norm_sq_eq_of_L2 _ a.val).symm).trans (Real.sqrt_sq (norm_nonneg _))
  rw [hn x,hn z,show ‖z‖ = ‖v‖ from embed_norm h hw hc v] at ha
  exact ha

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Price
section

/-! The extra bit for the mask fits the former budget for a
controlled threshold, including the two shortest allowed digits. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

theorem field_pos (x : ℕ) : 1 ≤ field x := by
  let L := All.L x
  let C := HaarFinalParam.cut L countPower
  have hL : 0 < L := Nat.succ_pos _
  have hC : 0 < C := Nat.mul_pos (by omega) (pow_pos hL _)
  have h := Nat.le_pow_clog (by decide : 1 < 2) (max (All.d x) (4*C))
  change max (All.d x) (4*C) ≤ 2^field x at h
  by_contra! h0
  rw [show field x = 0 by omega, pow_zero] at h
  omega

theorem fifth (hn : 2 ≤ n) : (n+1)*(4*(n+1)^4) ≤ 22*(n*(4*n^4)) := by
  have hh := Nat.pow_le_pow_left (show 2*(n+1) ≤ 3*n by omega) 5
  rw [mul_pow,mul_pow] at hh
  calc
    _ = 4*(n+1)^5 := by ring
    _ ≤ 22*(4*n^5) := by norm_num at hh; omega
    _ = _ := by ring

theorem fee (K j : ℕ) (hp : 1 ≤ p+w) : (phase p w K j).length ≤ Restrict.fee K p w := by
  refine (phase_fee ..).trans ?_
  have h : 2 ≤ digits p w := Nat.succ_le_succ hp
  refine (Nat.mul_le_mul_left K (fifth h)).trans_eq ?_
  unfold Restrict.fee digits
  ring

theorem issued (x j : ℕ) (e : p+w = field x) :
    issue (Nat.pair x j) = (upper x,upper x,digits p w,limit p w j) := by
  unfold issue limit
  rw [Nat.unpair_pair,digits_eq]
  simp only [digits,e]

theorem printed (x j : ℕ) (e : p+w = field x) :
    HEq (program (Nat.pair x j)) (phase p w (upper x) j) := by
  change HEq (Threshold.Parity.program (issue (Nat.pair x j))) _
  rw [issued x j e]
  rfl

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Actual
section

/-! Contraction and swaps with the outer sequence charged to its actual
number of occupied visits, with workspace error on the original alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

open PulseAddress (Used direct of_member)

def data (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Raw p w K j D) := encodeWords (embed h hw hc v)

theorem data_norm (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Raw p w K j D) : ‖data h hw hc v‖ = ‖v‖ :=
  (encodeWords_norm _).trans (embed_norm h hw hc v)

def single (Z : Circuit s) (d q B : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (t δ : ℝ) : Prop :=
  ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ V : Circuit M, budget Z d V q B ∧
    ∀ v, ‖v‖ = 1 → ‖defect V e (data h hw hc v) (data h hw hc (act dual t v))‖ ≤ δ

theorem transfer (e : n ≤ M) (V : Circuit M) (x y z : Space n) :
    ‖defect V e x z‖ ≤ ‖defect V e x y‖ + ‖y-z‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad e y) _).trans ?_
  rw [← map_sub (ReachPad e) y,LinearIsometry.norm_map]
  exact le_rfl

def cost (K p w L B : ℕ) (A a : ℝ) := L^bill A a * (2*fee K p w+(2*saveCost p w K+B))

theorem actual (h : j ≤ 2^p*2^w) (hj : 1 ≤ j)
    (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (hL : 240 ≤ L) (hd : 1 ≤ D)
    (hs : 2^p*2^w = 2^bits L countPower D)
    (hs' : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    {t : ℝ} (ht : |t| ≤ 1) (he : (2*bill A a)^2 ≤ L) (dual : Bool)
    (hf : ∀ y, Used L A a dual (t*((2^p*2^w:ℕ):ℝ)/D) y →
      cleanBlock.{0} Z d q K p w B dual y (Real.exp (-(A+1+1)*L))) :
    single Z d (Visit.earlier L A a dual*q) (cost K p w L B A a)
      h hw hc dual t (Real.exp (-A*L)) := by
  let y := t*((2^p*2^w:ℕ):ℝ)/D
  have hb := fun v hv => of_block (Real.exp_pos _).le (hf v hv)
  cases dual
  · obtain ⟨M,e,V,hV,hv⟩ := hb y (direct ..)
    refine ⟨M,e,V,?_,fun v hn => ?_⟩
    · rw [Visit.earlier,if_neg (by decide),one_mul]
      have hpos : 0 < L := by omega
      exact hV.mono ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (pow_pos hpos _)))
    rw [data,data,swap]
    exact (hv _ ((embed_norm h hw hc v).trans hn)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  · let u := sequence L (A+1) (a+1) y
    have hy : |y| ≤ ((2^p*2^w:ℕ):ℝ)/D := PaddedTime.rescale ht _ _
    have hu : u.length ≤ L^bill A a := (sequence_cost hL hd hs hy (A+1) (a+1)).1
    obtain ⟨M,e,V,hV,hv⟩ := series h hj u (fun z hz => hb z.2 (of_member hz))
    refine ⟨M,e,V,?_,fun v hn => ?_⟩
    · have hl : u.length = Visit.earlier L A a true := PulseAddress.Outer.length_eq _ _ _ _
      rw [← hl]
      exact hV.mono (Nat.mul_le_mul_right _ hu)
    have he' := approximation h hw hc hL hd hs hs' ht he v
    rw [hn,one_mul] at he'
    exact (transfer e V _ (encodeWords (execute h u (embed h hw hc v))) _).trans
      ((add_le_add (hv _ ((embed_norm h hw hc v).trans hn)) he').trans (error_sum hL he hu))

end FourierSchur.PulseSlot.Variable.Restrict

end
end
