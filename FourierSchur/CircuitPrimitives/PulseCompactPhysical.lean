import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.Interactions.PhaseLogBounds
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.AlphabetCircuits.Generators

-- Pulse Compact Physical
section

/-! # Algorithm 7.2, lines 3–5 on the entire joint word
The target on the output wires is the actual guarded continuous evolution.
One gate list suffices for all masks, inputs, times and retained grid labels.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 285000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open MeasureTheory
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def dataLeft (p : Pulse g r) (a : Fin g) (v : States k l g r) : Distribution k l r a :=
  fun y s x => takeLeft p a s x.val y v

def wireLeft {τ : ℕ} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :=
  assembled hr hb hk (address (k:=k) (l:=l) (r:=r) (a:=a)) dual y (clockWord τ t) z
    (dataLeft (k:=k) (l:=l) (chosen r hg dual y) a v)

theorem wireLeft_norm [NeZero r] (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :
    ‖wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [wireLeft,assembly_mass _ _ _ _ (address_inj a)]
  exact (left_mass (k:=k) (l:=l) (chosen r hg dual y) a v).symm

theorem physicalLeft [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := width (Labels k l g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 := by
  intro A m
  let p := chosen r hg dual y
  let F := dataLeft (k:=k) (l:=l) p a
  have hp : p.which = false := hy
  rw [left_mass p a v]
  exact assembled_error hw hg a dual y hk _ (address_inj a) ht z u hu hz
    (F v) (F (branch (k:=k) (l:=l) p b t a u v))
    (fun j s x => guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u
      (takeLeft p a s x.val j) (takeLeft_unit p hp a s x.val x.property j)
      (takeLeft_flag p hp a s x.val x.property j b) v)

theorem physicalLeft_ae [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := width (Labels k l g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q τ δ)^2 := by
  intro p T A m
  filter_upwards [branch_ae (k:=k) (l:=l) p b t a v] with u he hu hz
  rw [he]
  exact physicalLeft (k:=k) (l:=l) hw hg a dual y hy hk ht z u hu hz (T v u)

def dataRight (p : Pulse g r) (a : Fin g) (v : States k l g r) : Distribution l k r a :=
  fun y s x => takeRight p a s x.val y v

def wireRight {τ : ℕ} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : l ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :=
  assembled hr hb hk (address (k:=l) (l:=k) (r:=r) (a:=a)) dual y (clockWord τ t) z
    (dataRight (k:=k) (l:=l) (chosen r hg dual y) a v)

theorem wireRight_norm [NeZero r] (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : l ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :
    ‖wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [wireRight,assembly_mass _ _ _ _ (address_inj a)]
  exact (right_mass (k:=k) (l:=l) (chosen r hg dual y) a v).symm

theorem physicalRight [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := width (Labels l k g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 := by
  intro A m
  let p := chosen r hg dual y
  let F := dataRight (k:=k) (l:=l) p a
  have hp : p.which = true := hy
  rw [right_mass p a v]
  exact assembled_error hw hg a dual y hk _ (address_inj a) ht z u hu hz
    (F v) (F (branch (k:=k) (l:=l) p b t a u v))
    (fun j s x => guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u
      (takeRight p a s x.val j) (takeRight_unit p hp a s x.val x.property j)
      (takeRight_flag p hp a s x.val x.property j b) v)

theorem physicalRight_ae [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := width (Labels l k g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q τ δ)^2 := by
  intro p T A m
  filter_upwards [branch_ae (k:=k) (l:=l) p b t a v] with u he hu hz
  rw [he]
  exact physicalRight (k:=k) (l:=l) hw hg a dual y hy hk ht z u hu hz (T v u)

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Digit Control
section

/-! # Coherent decoding of a single random-walk digit

Only the chosen row is used for each selection. The sum of the gate
counts therefore depends on the alphabet of this digit, even though the
cardinality of the design itself can be exponentially large.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control BitCircuit NandCompiler InitUniform
open scoped Classical
variable {n u b q w' r a : ℕ}

theorem select_symbols {I : Type} [DecidableEq I] (key : I → Bits r)
    (hk : Function.Injective key) (gate : I → Gate b) (s : Finset I) :
    ∃ c : Circuit (b+r), c.length ≤ s.card*(18*(r+2)^4) ∧
      ∀ (x : Space (b+r)) (j : I), split (flat b r) (run c x) (key j) =
        if j ∈ s then (gate j).act (split (flat b r) x (key j)) else split (flat b r) x (key j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,?_⟩
    intro x j
    rw [if_neg (Finset.notMem_empty j)]
    rfl
  | @insert i s hi ih =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨d,hd,he⟩ := MultiplexLinear.select_gate (key i) (gate i)
    refine ⟨c++d,?_,?_⟩
    · rw [List.length_append,Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact Nat.add_le_add hc hd
    · intro x j
      rw [run_append,he,h]
      simp only [hk.eq_iff]
      by_cases hj : j=i <;> simp [hj,hi]

theorem select_embedded (e : Layout w' r a) (key : Fin u → Bits r)
    (hk : Function.Injective key) (gate : Fin u → Gate b) :
    ∃ c : Circuit (b+w'), c.length ≤ u*(18*(r+2)^4) ∧
      ∀ (x : Space (b+w')) (z : Bits w') (i : Fin u),
        (splitBits e z).2 = key i →
        split (flat b w') (run c x) z = (gate i).act (split (flat b w') x z) := by
  obtain ⟨c,hc,h⟩ := select_symbols key hk gate Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hc
  refine ⟨place (promote (flat b w') e) c,by rw [place_length]; exact hc,?_⟩
  intro x z i hi
  have hp : pack e (splitBits e z).1 (key i) = z := by
    rw [← hi,pack]
    exact (splitBits e).symm_apply_apply _
  rw [← hp,← split_promote,place_run,h,if_pos (Finset.mem_univ _),split_promote]

def symbol (u q : ℕ) (j : Fin u) : Bits (rowWidth u q) :=
  (row (m q) (Fin.ofNat (2^(w u)) (u-1)) (Fin.ofNat (2^(w u)) j.val)).val

theorem symbol_injective (u q : ℕ) : Function.Injective (symbol u q) := by
  intro i j h
  have hr : row (m q) (Fin.ofNat (2^(w u)) (u-1)) (Fin.ofNat (2^(w u)) i.val) =
      row (m q) (Fin.ofNat (2^(w u)) (u-1)) (Fin.ofNat (2^(w u)) j.val) := by
    exact congrArg FisherParallel.Raw.mk h
  have he := congrArg (fun z => (Fisher.unroll z).2.val) hr
  have hu := Nat.le_pow_clog (by decide : 1 < 2) u
  simp only [unroll_row,Fin.ofNat,w,Nat.mod_eq_of_lt (i.isLt.trans_le hu),
    Nat.mod_eq_of_lt (j.isLt.trans_le hu)] at he
  exact Fin.ext he

def rowWires (u q : ℕ) (i : Fin n) : Fin (rowWidth u q) ↪ Fin (seedWidth n u q) where
  toFun j := loc (Fin n) (rowWidth u q) (i,j)
  inj' _ _ h := (Prod.mk.inj ((loc (Fin n) (rowWidth u q)).injective h)).2

theorem read_symbol (i : Fin n) (e : Layout (seedWidth n u q) (rowWidth u q) a)
    (he : ∀ j, e (.inl j) = rowWires u q i j) (v : Tableaux.Word n u) :
    (splitBits e (seedCode q v)).2 = symbol u q (v i) := by
  funext j
  rw [splitBits_active,he]
  have h := code_loc (dest q (Fin.last n) v) i j
  refine h.trans ?_
  have hi : i.val < (Fin.last n).val := i.isLt
  simp only [dest,boundDigit,if_pos hi,value,dif_pos hi]
  rfl

def digitCost (u q : ℕ) := u*(18*(rowWidth u q+2)^4)

theorem control_digit (q : ℕ) (i : Fin n) (gate : Fin u → Gate b) :
    ∃ c : Circuit (b+seedWidth n u q), c.length ≤ digitCost u q ∧
      ∀ (x : Space (b+seedWidth n u q)) (v : Tableaux.Word n u),
        split (flat b (seedWidth n u q)) (run c x) (seedCode q v) =
        (gate (v i)).act (split (flat b (seedWidth n u q)) x (seedCode q v)) := by
  obtain ⟨a,e,he⟩ := layout_exists (rowWires u q i)
  obtain ⟨c,hc,h⟩ := select_embedded e (symbol u q) (symbol_injective u q) gate
  exact ⟨c,hc,fun x v => h x _ _ (read_symbol i e he v)⟩

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Mixer
section

/-! # Exact two-level mixing gates

The mixing ratio is 1 to n. The second output optionally carries an i
phase. The values needed for the printer are just two square roots of
rational numbers, with no spectral choices.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Mixer
open Model Toffoli RationalPair
open scoped Classical InnerProductSpace ComplexConjugate

def keep (n : ℕ) := Real.sqrt ((n:ℝ)/(n+1))
def send (n : ℕ) := Real.sqrt (1/((n:ℝ)+1))

theorem norm_rule (n : ℕ) : (keep n : ℂ)^2 + (send n : ℂ)^2 = 1 := by
  have h : (keep n)^2 + (send n)^2 = 1 := by
    rw [keep,send,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← add_div,
      div_self (by positivity)]
  exact_mod_cast h

def block (i j : Bits 2) (n : ℕ) (b : Bool) : Space 2 →ₗ[ℂ] Space 2 where
  toFun x := WithLp.toLp 2 fun k =>
    if k = i then (keep n : ℂ)*x i - (send n : ℂ)*x j
    else if k = j then tone b * ((send n : ℂ)*x i + (keep n : ℂ)*x j)
    else x k
  map_add' x y := by
    apply PiLp.ext
    intro k
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro k
    simp only [RingHom.id_apply,PiLp.smul_apply,smul_eq_mul]
    split_ifs <;> ring

theorem block_at (i j : Bits 2) (n : ℕ) (b : Bool) (x : Space 2) (k : Bits 2) :
    block i j n b x k =
      if k = i then (keep n : ℂ)*x i - (send n : ℂ)*x j
      else if k = j then tone b * ((send n : ℂ)*x i + (keep n : ℂ)*x j)
      else x k := rfl

theorem block_inner {i j : Bits 2} (h : i ≠ j) (n : ℕ) (b : Bool) (x y : Space 2) :
    ⟪block i j n b x,block i j n b y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have hi := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase _ (fun k => ⟪x k,y k⟫_ℂ) hi,
    ← Finset.add_sum_erase _ _ hj,← Finset.add_sum_erase _ (fun k => ⟪x k,y k⟫_ℂ) hj,
    ← add_assoc,← add_assoc]
  apply congrArg₂ (· + ·)
  · have u : tone b * conj (tone b) = 1 := tone_unit' b
    simp only [RCLike.inner_apply,block_at,if_true,if_neg h.symm,map_sub,map_mul,
      map_add,Complex.conj_ofReal]
    linear_combination (y i * conj (x i) + y j * conj (x j)) * norm_rule n +
      ((send n : ℂ)*y i + (keep n : ℂ)*y j) *
      ((send n : ℂ)*conj (x i) + (keep n : ℂ)*conj (x j)) * u
  · apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hk
    simp only [block_at,if_neg hkj,if_neg (Finset.mem_erase.mp hk').1]

def mix (i j : Bits 2) (h : i ≠ j) (n : ℕ) (b : Bool) : UnitaryOn 2 :=
  ((block i j n b).isometryOfInner (block_inner h n b)).toLinearIsometryEquiv rfl

theorem mix_at (i j : Bits 2) (h : i ≠ j) (n : ℕ) (b : Bool) (x : Space 2) (k : Bits 2) :
    mix i j h n b x k = block i j n b x k := rfl

theorem mix_basis (i j : Bits 2) (h : i ≠ j) (n : ℕ) (b : Bool) :
    mix i j h n b (basis i) =
      (keep n : ℂ) • basis i + (tone b * (send n : ℂ)) • basis j := by
  apply PiLp.ext
  intro k
  rw [mix_at,block_at]
  by_cases hk : k=i
  · subst k; simp [basis_at,h,h.symm]
  by_cases hk' : k=j
  · subst k; simp [basis_at,h.symm]
  simp [basis_at,hk,hk']

theorem mix_fixed (i j : Bits 2) (h : i ≠ j) (n : ℕ) (b : Bool)
    (v : Bits 2) (hi : i ≠ v) (hj : j ≠ v) :
    mix i j h n b (basis v) = basis v := by
  apply PiLp.ext
  intro k
  rw [mix_at,block_at]
  by_cases hk : k=i
  · subst k; simp [basis_at,hi,hj]
  by_cases hk' : k=j
  · subst k; simp [basis_at,hj,hi]
  simp [hk,hk']

end FourierSchur.OriginalAlphabet.Mixer

end
end

-- Original Alphabet Unary TM
section

/-! # From a binary arity pair to a polynomial-time uniform circuit family -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation Computability EffectiveLibraryTime EffectiveLibraryBits
open SmallEraseTM A2TM
open Polynomial (X eval_X)
open TMPlaceCore (cat fast_unsigned)

abbrev Header := Ix × Ix × Ix

def counters (t : ℕ × ℕ) : Header :=
  (⟨t.1.unpair.1⟩,⟨t.1.unpair.2⟩,⟨t.2⟩)

variable {w : ℕ → ℕ → ℕ} (C : ∀ n u, Circuit (w n u))

def family (k : ℕ) := C k.unpair.1 k.unpair.2

theorem load_counters (h₁ : ∀ n u, n ≤ (C n u).length) (h₂ : ∀ n u, u ≤ (C n u).length) :
    Writes (charge parameters (family C)) (query parameters) (fun t => code (counters t)) := by
  let W := charge parameters (family C)
  have hk : Writes W (query parameters) (fun t => code t.1) := by
    have h := Poly.apply (show Poly (fun s => code (TMParse.number s)) from TMParse.number_fast)
      (query_bound parameters (family C))
    simpa only [SmallEraseTM.query_eq,TMParse.number_unsigned] using h
  have hn := (fast_unsigned.comp TMPair.unpair.fst).apply (u:=fun t : ℕ × ℕ => t.1) hk
  have hu := (fast_unsigned.comp TMPair.unpair.snd).apply (u:=fun t : ℕ × ℕ => t.1) hk
  have hn' : Writes W (query parameters) (fun t => code (Ix.mk t.1.unpair.1)) := by
    apply EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.1.unpair.1) hn X
    intro t
    rw [eval_X]
    unfold W charge family
    exact (h₁ t.1.unpair.1 t.1.unpair.2).trans (by omega)
  have hu' : Writes W (query parameters) (fun t => code (Ix.mk t.1.unpair.2)) := by
    apply EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.1.unpair.2) hu X
    intro t
    rw [eval_X]
    unfold W charge family
    exact (h₂ t.1.unpair.1 t.1.unpair.2).trans (by omega)
  have hp := (fast_id (α:=Ix × Ix)).snd.apply (u:=SmallEraseTM.input) (parse (family C))
  exact EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => Ix.mk t.1.unpair.1)
    (g:=fun t => (Ix.mk t.1.unpair.2,Ix.mk t.2)) hn' (EffectiveLibraryInteger.tuple hu' hp)

theorem from_counters (h₁ : ∀ n u, n ≤ (C n u).length) (h₂ : ∀ n u, u ≤ (C n u).length)
    (tape : ℕ → ℕ → ℕ → Tape)
    (ht : Fast (fun a : Header => tape a.1.val a.2.1.val a.2.2.val))
    (hw : Fast (fun a : Header => w a.1.val a.2.1.val))
    (hs : ∀ n u p, Stream p (C n u) (tape n u p)) :
    Generation.Uniform parameters (fun k => w k.unpair.1 k.unpair.2) (family C) := by
  apply (uniform_iff _ _).mpr
  refine ⟨_,(cat (fast_unsigned.comp hw) ht).apply (u:=counters) (load_counters C h₁ h₂),?_⟩
  intro t
  obtain ⟨ts,h₁',h₂'⟩ := hs t.1.unpair.1 t.1.unpair.2 t.2
  exact ⟨ts,h₁',congrArg (fun s => unsigned (w t.1.unpair.1 t.1.unpair.2) ++ s) h₂'⟩

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Small Uniform Cell
section

/-! # One controlled two-cell Young operator for all positions in the descending loop -/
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

open Control (flat promote pack)
open GridFlagAux (turn pack_turn)
open SmallCycleControl (bits registers budget tagged mark Digit)
open SmallYoung (w d fee Distinct mag)
open BitCircuit (width)

abbrev pairBits (k : ℕ) := d (k+1) + d (k+1)
abbrev cellBank (k p : ℕ) := registers k + pairBits k + budget k p

def flagLayout (k : ℕ) : Layout (registers k) 1 (bits k) := turn (flat (bits k) 1)
def readMark (k : ℕ) (b : Bits (registers k)) := b (flagLayout k (.inl 0))

theorem readMark_mark (i d : Digit k) : readMark k (mark i d) = decide (d < i) := by
  unfold readMark flagLayout mark
  rw [GridFlagAux.code_pair]
  exact pack_right (flat (bits k) 1) (BitCircuit.code (decide (d < i))) (BitCircuit.code d) 0

def cellOutput (c s : BitVec (w (k+1)) → ℝ) (q : Distinct (k+1)) : Space (pairBits k) :=
  (SmallYoung.diag c q.val : ℂ) • ket (BitCircuit.code q.val) +
    (s (mag q.val) : ℂ) • ket (BitCircuit.code q.val.swap)

def CellAction (k p : ℕ) (C : Circuit (cellBank k p))
    (c s : BitVec (w (k+1)) → ℝ) : Prop :=
  ∀ (b : Bits (registers k)) (q : Distinct (k+1)),
    run C (clean _ (budget k p) (tagged b (ket (BitCircuit.code q.val)))) =
      clean _ (budget k p) (tagged b
        (if readMark k b then cellOutput c s q else ket (BitCircuit.code q.val)))

def CellReady (k p : ℕ) (C : Circuit (cellBank k p)) : Prop :=
  C.length ≤ 22*fee (k+1) p ∧
  ∃ c s : BitVec (w (k+1)) → ℝ,
    (∀ x, |c x - YoungRotation.cosine x| ≤ ((2:ℝ)^(p+1))⁻¹) ∧
    (∀ x, |s x - YoungRotation.sine x| ≤ ((2:ℝ)^(p+1))⁻¹) ∧ CellAction k p C c s

theorem cell_exists (k p : ℕ) : ∃ C, CellReady k p C := by
  obtain ⟨c,s,hc,hs,hr⟩ := YoungRotation.rotate (w (k+1)) (p+1)
  let X := Bits (registers k) × Distinct (k+1)
  have h := (SmallYoung.on_pair (k:=k+1) hr).reindex (fun a : X => a.2)
  have ha := SmallCycleControl.on_flag h (fun a : X => a.1) (flagLayout k)
  obtain ⟨C,hC,eC⟩ := SmallCycleControl.bank ha
  have hb : 22*fee (k+1) p ≤ budget k p := by
    unfold budget SmallCycleControl.charge
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  let hN := Nat.add_le_add_left hb (registers k + pairBits k)
  refine ⟨widen hN C,(widen_length hN C).le.trans hC,c,s,hc,hs,fun b q => ?_⟩
  exact pad_widen_run hb C (eC (b,q))

theorem pairBits_fast : Fast pairBits := by
  have h := nplus bits_small.binary bits_small.binary
  exact nplus h h

theorem cellBank_fast {α : Type} [Data α] {u v : α → ℕ} (hu : Fast u) (hv : Fast v) :
    Fast (fun q => cellBank (u q) (v q)) :=
  nplus (nplus (registers_fast.comp hu) (pairBits_fast.comp hu)) (budget_family hu hv)

end FourierSchur.SmallUniform

end
end

-- Pulse Route Place Gate
section

/-! # Readdressing one- and two-wire gates without modifying their matrices -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model NandCompiler Control
variable {n m a k : ℕ}

def transport (e : Fin n ≃ Fin m) : Space n ≃ₗᵢ[ℂ] Space m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))

theorem transport_apply (e : Fin n ≃ Fin m) (v : Space n) (y : Bits m) :
    transport e v y = v (y ∘ e) := rfl

theorem transport_ket (e : Fin n ≃ Fin m) (x : Bits n) :
    transport e (ket x) = ket (x ∘ e.symm) :=
  EuclideanSpace.piLpCongrLeft_single (Equiv.arrowCongr e (Equiv.refl Bool)) x 1

theorem Wiring.transport {X A B : Type} [BitCircuit.Encoding A] [BitCircuit.Encoding B]
    {a : X → A} {b : X → B} (w : Wiring a b) (x : X) :
    PulseRoutePlace.transport w.wires (ket (BitCircuit.code (b x))) =
      ket (BitCircuit.code (a x)) := by
  rw [transport_ket]
  congr 1
  funext j
  obtain ⟨i,rfl⟩ := w.wires.surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply,w.read]

def onGate (e : Fin n ≃ Fin m) (g : Gate n) : Gate m :=
  ⟨g.active,g.arity,g.inactive,g.wires.trans e,g.U⟩

def relabel (e : Fin n ≃ Fin m) (c : Circuit n) : Circuit m := c.map (onGate e)

theorem relabel_length (e : Fin n ≃ Fin m) (c : Circuit n) :
    (relabel e c).length = c.length := by simp [relabel]

theorem pack_relabel (e : Fin n ≃ Fin m) (r : Layout n k a) (t : Bits a) (v : Bits k) :
    pack (r.trans e) t v ∘ e = pack r t v := by
  funext i
  obtain ⟨s,rfl⟩ := r.surjective i
  cases s with
  | inl i => exact (pack_left (r.trans e) t v i).trans (pack_left r t v i).symm
  | inr i => exact (pack_right (r.trans e) t v i).trans (pack_right r t v i).symm

theorem split_relabel (e : Fin n ≃ Fin m) (r : Layout n k a) (ψ : Space n) :
    split (r.trans e) (transport e ψ) = split r ψ := by
  apply PiLp.ext
  intro s
  apply PiLp.ext
  intro v
  rw [split_pack,transport_apply,pack_relabel,split_pack]

theorem extend_relabel (e : Fin n ≃ Fin m) (r : Layout n k a) (U : UnitaryOn k) (ψ : Space n) :
    extend (r.trans e) U (transport e ψ) = transport e (extend r U ψ) := by
  apply (split (r.trans e)).injective
  apply PiLp.ext
  intro s
  rw [extend_block,split_relabel,split_relabel,extend_block]

theorem run_relabel (e : Fin n ≃ Fin m) (c : Circuit n) (ψ : Space n) :
    run (relabel e c) (transport e ψ) = transport e (run c ψ) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g c ih =>
    change run (relabel e c) (extend (g.wires.trans e) g.U (transport e ψ)) =
      transport e (run c (extend g.wires g.U ψ))
    rw [extend_relabel,ih]

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Average Part
section

/-! # Linear maps from arbitrary data amplitudes to all the initialized wires -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops PulseCoordinate Tableaux Finset
open scoped Classical Matrix
attribute [local instance 9000] space_complete
variable {k l K n b g r κ τ : ℕ}

def partMap (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : n ≤ K)
    (R : Input r κ τ) (i : Option (Word n (2*r))) :
    (Word n (2*r) → ℂ) →ₗ[ℂ] Space (totalWidth K r b κ τ) where
  toFun v := packetPart hr hb hn R v i
  map_add' v w := by
    cases i with
    | none =>
      simp only [packetPart]
      split
      · rw [WithLp.toLp_add,map_add]
      · simp
    | some i =>
      simp only [packetPart,SmallCycleControl.tagged,Pi.add_apply,add_smul,map_add]
      split <;> simp
  map_smul' c v := by
    cases i with
    | none =>
      simp only [packetPart,RingHom.id_apply]
      split
      · rw [WithLp.toLp_smul,map_smul]
      · simp
    | some i =>
      simp only [packetPart,SmallCycleControl.tagged,Pi.smul_apply,smul_eq_mul,
        ← smul_smul,map_smul,RingHom.id_apply]
      split <;> simp

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Selected Walk
section

/-! # Coherent, exact walk implementation on a qubit register

The same circuit realizes all words, including in superposition. The
conjugated and inverse versions have the same cost. The predicate on
blocks is an equality for every input, including arbitrary entangled
spectators, and does not grant a gate oracle.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control QuerySegmentsConjugate HaarFinalParam PaddedPhysical
open scoped Classical
variable {I : Type} {n b u a q d s L k t : ℕ}
variable {key : I → Bits a} {c : Circuit (b+a)} {U : I → UnitaryOn b}

def Branches (key : I → Bits a) (c : Circuit (b+a)) (U : I → UnitaryOn b) : Prop :=
  ∀ (x : Space (b+a)) (z : I), split (flat b a) (run c x) (key z) =
    U z (split (flat b a) x (key z))

theorem Branches.dagger (h : Branches key c U) :
    Branches key (Model.dagger c) (fun z => (U z).symm) := by
  intro x z
  rw [run_dagger]
  exact ((U z).eq_symm_apply).mpr (by rw [← h,LinearIsometryEquiv.apply_symm_apply])

theorem Branches.mirror (h : Branches key c U) :
    Branches key (c.map gate) (fun z => mirrored (U z)) := by
  intro x z
  have he := run_bar c (bar x)
  rw [bar_twice] at he
  rw [he,split_bar,h,split_bar]
  rfl

theorem Branches.place (h : Branches key c U) (e : Layout n b t) :
    Branches key (Control.place (QueryPhysical.wires e a) c) (fun z => extend e (U z)) := by
  intro x z
  apply (split e).injective
  apply PiLp.ext
  intro v
  rw [extend_block,← QueryPhysical.split_wires,place_run,h,QueryPhysical.split_wires]

theorem control_list (q : ℕ) (gate' : Fin u → Gate b) (p : List (Fin n)) :
    ∃ c : Circuit (b+seedWidth n u q), c.length ≤ p.length * digitCost u q ∧
      Branches (seedCode q) c (fun v : Tableaux.Word n u =>
        run (p.map fun i => gate' (v i))) := by
  induction p with
  | nil => exact ⟨[],by simp,fun _ _ => rfl⟩
  | cons i p ih =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨d,hd,he⟩ := control_digit q i gate'
    refine ⟨d++c,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add hc hd
    · intro x v
      rw [run_append,h,he]
      rfl

namespace PairLibrary
variable (G : PairLibrary)

def controlCost (b n q : ℕ) := n*digitCost (G.choices b) q

theorem control_walk (n b q : ℕ) :
    ∃ c : Circuit (b+seedWidth n (G.choices b) q), c.length ≤ G.controlCost b n q ∧
      Branches (fun z => seedCode q (G.digits n b z)) c (fun z => run (G.circuit z)) := by
  let f := fun j : Fin (G.choices b) => G.gateAt ((G.digitEquiv b).symm j)
  obtain ⟨c,hc,h⟩ := control_list q f (List.ofFn (fun i : Fin n => i)).reverse
  rw [List.length_reverse,List.length_ofFn] at hc
  refine ⟨c,hc,?_⟩
  intro x z
  have hs (i : Fin n) : f (G.digits n b z i) = G.gateAt (z i) :=
    congrArg (G.gateAt (b:=b)) ((G.digitEquiv b).symm_apply_apply _)
  have ht := h x (G.digits n b z)
  simpa only [List.map_reverse,List.map_ofFn,Function.comp_def,hs,circuit] using ht

theorem control_sampler (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    let b := bits L countPower d
    let n := G.length L d a
    let u := G.choices b
    ∃ c : Circuit (b+seedWidth n u q), c.length ≤ G.controlCost b n q ∧
      Branches (G.seedBits e hL a q) c
        (fun z => run (G.circuit (G.sampleWord e hL a z))) := by
  intro b n u
  obtain ⟨c,hc,h⟩ := G.control_walk n b q
  exact ⟨c,hc,fun x z => h x (G.sampleWord e hL a z)⟩

theorem control_cost (hL : 240 ≤ L) {a A : ℝ} (ha : (power countPower:ℝ) ≤ a)
    (hl : 80*(a+1)+1 ≤ L) (hs : (d:ℝ) ≤ Real.exp (a*L))
    (hm : G.count+1 ≤ L) (hR : G.constant ≤ L) :
    let n := G.length L d a
    G.controlCost (bits L countPower d) n (seedPrecision L n A) ≤
      L^seedPower countPower * (L^3 * (18*(19*maxPrecision L A+1+2)^4)) := by
  intro n
  have hn : n ≤ L^seedPower countPower := G.length_bound hL ha hl hs hm hR
  have hu := G.choices_upper hm (bits_upper hL ha hl hs)
  have hq := maxPrecision_mono hn A
  have hw := (rowWidth_bound (precision_valid hu n A)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _)
  exact Nat.mul_le_mul hn (Nat.mul_le_mul hu
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hw _) _)))

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Hot Bit
section

/-! # Exact single-excitation splitting and initialization -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Toffoli BinaryQFT Mixer
open DigitalPulse.Arithmetic (writeBit bit_basis)
variable {n m r : ℕ}

def vac (n : ℕ) : Bits n := fun _ => false

def hot (i : Fin n) : Bits n := fun j => decide (j = i)

theorem hot_inj (n : ℕ) : Function.Injective (hot (n:=n)) := by
  intro i j h
  have he := congrFun h i
  simpa [hot] using he.symm

theorem split_hot (e : Layout n m r) (i : Fin m) :
    splitBits e (hot (e (.inl i))) = ⟨vac r,hot i⟩ := by
  apply Sigma.ext
  · funext j
    rw [splitBits_inactive]
    simp [hot,vac,e.injective.eq_iff]
  · apply heq_of_eq
    funext j
    rw [splitBits_active]
    simp [hot,e.injective.eq_iff]

def splitter (r : ℕ) : UnitaryOn 2 :=
  mix (hot 0) (hot 1) ((hot_inj _).ne (by decide)) r false

def spread (i j : Fin n) (h : i ≠ j) (r : ℕ) : Gate n :=
  localGate (pair i j h) (Or.inr rfl) (splitter r)

theorem spread_pair (i j : Fin n) (h : i ≠ j) (r : ℕ) :
    (spread i j h r).act (basis (hot i)) =
      (keep r : ℂ) • basis (hot i) + (send r : ℂ) • basis (hot j) := by
  let e := localLayout (pair i j h)
  have h₀ : splitBits e (hot i) = ⟨vac _,hot 0⟩ := by
    have hv := split_hot e 0
    rw [show e (.inl 0) = i from layout_active _ _] at hv
    exact hv
  have h₁ : splitBits e (hot j) = ⟨vac _,hot 1⟩ := by
    have hv := split_hot e 1
    rw [show e (.inl 1) = j from layout_active _ _] at hv
    exact hv
  change extend e (splitter r) (basis (hot i)) = _
  apply (split e).injective
  apply PiLp.ext
  intro v
  rw [extend_block,map_add,map_smul,map_smul,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,
    split_basis,split_basis,h₀,h₁]
  split
  · simp [splitter,mix_basis,RationalPair.tone]
  · simp

theorem spread_off (i j : Fin n) (h : i ≠ j) (r : ℕ) (k : Fin n) (hi : i ≠ k) (hj : j ≠ k) :
    (spread i j h r).act (basis (hot k)) = basis (hot k) := by
  let e := localLayout (pair i j h)
  have he : (splitBits e (hot k)).2 = vac 2 := by
    funext a
    rw [splitBits_active,layout_active]
    fin_cases a
    · exact decide_eq_false hi
    · exact decide_eq_false hj
  have hu : splitter r (basis (vac 2)) = basis (vac 2) := by
    apply mix_fixed
    · intro h; have he : true = false := congrFun h 0; contradiction
    · intro h; have he : true = false := congrFun h 1; contradiction
  change extend e (splitter r) (basis (hot k)) = _
  apply (split e).injective
  apply PiLp.ext
  intro v
  rw [extend_block,split_basis,he]
  split
  · exact hu
  · exact map_zero _

theorem initialize_hot (i : Fin n) : (writeBit i true).act (basis (vac n)) = basis (hot i) := by
  rw [bit_basis,if_pos rfl]
  apply congrArg basis
  funext j
  by_cases h : j=i
  · subst j; simp [flip_same,vac,hot]
  · simp [flip_other h,vac,hot,h]

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Mixer TM
section

/-! # A joint printer for address changes and seed rotations -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Mixer
open Model Model.Generation Toffoli RationalPair A2TM EffectiveLibraryBits SmallEraseTM
open scoped Classical

variable {α : Type} [Data α] {n p : α → ℕ}

theorem printer (i j : Bits 2) (h : i ≠ j) (b : Bool) (hn : Fast n) (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧ ∀ x, Accurate (mix i j h (n x) b) (A x) (p x) := by
  have he : Exact (fun a => (n a : ℝ)) := by
    simpa using Exact.integer (EffectiveLibraryBinary.nat_cast.comp hn)
  have hc : Printable (fun a => keep (n a)) :=
    @Printable.sqrt α _ _ (@printable_exact α _ _ (he.div (he.add Exact.one)))
  have hs : Printable (fun a => send (n a)) :=
    @Printable.sqrt α _ _ (@printable_exact α _ _ (Exact.one.div (he.add Exact.one)))
  have hz := @printable_exact α _ _ Exact.zero
  have hu := @printable_exact α _ _ Exact.one
  have hm := @Printable.neg α _ _ hs
  apply matrix_printer _ hp
  intro x y
  have e (a : α) : entry 2 (mix i j h (n a) b) x y =
      if x = i then (keep (n a) : ℂ) * basis y i - (send (n a) : ℂ) * basis y j
      else if x = j then tone b * ((send (n a) : ℂ) * basis y i + (keep (n a) : ℂ) * basis y j)
      else basis y x := rfl
  simp only [e,basis_at]
  by_cases hxi : x = i
  · subst x
    by_cases hyi : i = y
    · subst y
      simp [h.symm]
      exact ⟨hc,hz⟩
    by_cases hyj : j = y <;> simp [hyi,hyj]
    · exact ⟨hm,hz⟩
    · exact @hz
  by_cases hxj : x = j
  · subst x
    by_cases hyi : i = y
    · subst y
      cases b <;> simp [h.symm,tone]
      · exact ⟨hs,hz⟩
      · exact ⟨hz,hs⟩
    by_cases hyj : j = y
    · subst y
      cases b <;> simp [h.symm,h,tone]
      · exact ⟨hc,hz⟩
      · exact ⟨hz,hc⟩
    simp [h.symm,hyi,hyj]
    exact @hz
  simp only [if_neg hxi,if_neg hxj]
  by_cases hxy : x = y <;> simp [hxy]
  · exact ⟨hu,hz⟩
  · exact @hz

end FourierSchur.OriginalAlphabet.Mixer

end
end

-- Small Uniform Cell Placed
section

/-! # Act on the selected cells, preserving all other coordinates and the comparison bit -/
set_option autoImplicit false
set_option maxHeartbeats 225000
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

open Control (flat promote pack pack_promote)
open GridFlagAux (turn pack_turn)
open SmallCycleControl (bits registers budget tagged mark Digit wires)
open SmallYoung (w d fee Distinct mag Place Targets coord rest column input image grow grow_pad)
open SmallValid (Label label)
open Tableaux (FourierLabel)

def attachTag (r : ℕ) (e : Layout N n t) : Layout (r+N) (r+n) t := promote (flat r N) e

theorem slot_tag (r : ℕ) (e : Layout N n t) (z : Bits t) (b : Bits r) (x : Space n) :
    slot (attachTag r e) z (tagged b x) = tagged b (slot e z x) := by
  have h (a : Bits n) : slot (attachTag r e) z (tagged b (ket a)) =
      tagged b (slot e z (ket a)) := by
    rw [attachTag,tagged,slot_ket,slot_ket,pack_turn,pack_promote,tagged,slot_ket,slot_ket,pack_turn]
  rw [← NandCompiler.expand x]
  simp only [tagged,map_sum,map_smul] at h ⊢
  simp only [h]

theorem local_run {r : ℕ} (e : Layout N n t) (z : Bits t) (b : Bits r)
    {C : Circuit (r+n+a)} {x y : Space n}
    (h : run C (clean _ a (tagged b x)) = clean _ a (tagged b y)) :
    run (place (grow (attachTag r e) a) C) (clean _ a (tagged b (slot e z x))) =
      clean _ a (tagged b (slot e z y)) := by
  rw [← slot_tag,← slot_tag,grow_pad,grow_pad,slot_run,h]

def cellPlaced (e : Place (k+1) t) (p : ℕ) (C : Circuit (cellBank k p)) :
    Circuit (cycleWidth k p) := place (grow (attachTag (registers k) e) (budget k p)) C

theorem placed_column {i : Fin k} {e : Place (k+1) t} (he : Targets i.castSucc i.succ e)
    {C : Circuit (cellBank k p)} {c s : BitVec (w (k+1)) → ℝ} (h : CellAction k p C c s)
    (a : Digit k) (L : FourierLabel (k+1)) :
    run (cellPlaced e p C) (clean (wires k) (budget k p)
      (tagged (mark i.succ a) (ket (BitCircuit.code (label L))))) =
    clean _ _ (tagged (mark i.succ a) (if a < i.succ then column i.castSucc i.succ c s L
      else ket (BitCircuit.code (label L)))) := by
  let q : Distinct (k+1) :=
    ⟨coord i.castSucc i.succ (label L),Tableaux.axial_ne_zero L.2.1 (i:=i.castSucc) (j:=i.succ) rfl⟩
  have hh := local_run e (rest e (label L)) (mark i.succ a) (h _ q)
  simp only [readMark_mark,decide_eq_true_eq] at hh
  by_cases ha : a < i.succ
  · simp only [if_pos ha,q,cellOutput,map_add,map_smul,slot_ket,SmallYoung.pack_coord he,
      SmallYoung.pack_swapped he] at hh ⊢
    exact hh
  · simp only [if_neg ha,q,slot_ket,SmallYoung.pack_coord he] at hh ⊢
    exact hh

theorem cellPlaced_core {i : Fin k} {e : Place (k+1) t} (he : Targets i.castSucc i.succ e)
    {C : Circuit (cellBank k p)} (h : CellReady k p C) : Core i p (cellPlaced e p C) := by
  obtain ⟨hl,c,s,hc,hs,hu⟩ := h
  refine ⟨(place_length _ _).le.trans hl,c,s,hc,hs,fun a z => ?_⟩
  have hh := placed_column he hu a
  by_cases ha : a < i.succ
  · simp only [if_pos ha,tagged] at hh
    simp only [if_pos ha,SmallYoung.input,image,tagged,map_sum,map_smul,hh]
  · simp only [if_neg ha,tagged] at hh
    simp only [if_neg ha,SmallYoung.input,tagged,map_sum,map_smul,hh]

end FourierSchur.SmallUniform

end
end

-- Pulse Route Place Pad
section

/-! # Static rewiring commutes with the clean ancillary tail and preserves defects -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model NandCompiler
open PulseCompact (defect)
variable {n m N M : ℕ}

def liftWires (e : Fin n ≃ Fin m) (a : ℕ) : Fin (n+a) ≃ Fin (m+a) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv)

theorem lift_join (e : Fin n ≃ Fin m) (a : ℕ) (x : Bits n) (y : Bits a) :
    join x y ∘ (liftWires e a).symm = join (x ∘ e.symm) y := by
  apply bits_ext
  · intro i
    have h : (liftWires e a).symm (left m a i) = left n a (e.symm i) := by
      simp [liftWires,left]
    rw [Function.comp_apply,h,join_left,join_left]
    rfl
  · intro i
    have h : (liftWires e a).symm (right m a i) = right n a i := by
      simp [liftWires,right]
    rw [Function.comp_apply,h,join_right,join_right]

theorem transport_clean (e : Fin n ≃ Fin m) (a : ℕ) (x : Space n) :
    transport (liftWires e a) (clean n a x) = clean m a (transport e x) := by
  rw [← expand x]
  simp only [map_sum,map_smul,clean_ket,transport_ket,lift_join]

def padWires (e : Fin n ≃ Fin m) (a : ℕ) (h : n+a = N) (j : m+a = M) :
    Fin N ≃ Fin M :=
  (finCongr h.symm).trans ((liftWires e a).trans (finCongr j))

theorem transport_pad (e : Fin n ≃ Fin m) (a : ℕ) (h : n+a = N) (j : m+a = M)
    (hn : n ≤ N) (hm : m ≤ M) (v : Space n) :
    transport (padWires e a h j) (ReachPad hn v) = ReachPad hm (transport e v) := by
  subst N M
  rw [ReachPad_add,ReachPad_add]
  exact transport_clean e a v

theorem defect_relabel (e : Fin n ≃ Fin m) (a : ℕ) (h : n+a = N) (j : m+a = M)
    (hn : n ≤ N) (hm : m ≤ M) (c : Circuit N) (x y : Space n) :
    defect (relabel (padWires e a h j) c) hm (transport e x) (transport e y) =
      transport (padWires e a h j) (defect c hn x y) := by
  rw [defect,defect,← transport_pad e a h j hn hm x,← transport_pad e a h j hn hm y,
    run_relabel,map_sub]

theorem defect_norm (e : Fin n ≃ Fin m) (a : ℕ) (h : n+a = N) (j : m+a = M)
    (hn : n ≤ N) (hm : m ≤ M) (c : Circuit N) (x y : Space n) :
    ‖defect (relabel (padWires e a h j) c) hm (transport e x) (transport e y)‖ =
      ‖defect c hn x y‖ := by
  rw [defect_relabel e a h j hn,LinearIsometryEquiv.norm_map]

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Average Linear
section

/-! # Linear maps from arbitrary data amplitudes to all the initialized wires -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops PulseCoordinate Tableaux Finset
open scoped Classical Matrix
attribute [local instance 9000] space_complete
variable {k l K n b g r κ τ : ℕ}

def coherentMap {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {m : ℕ} (p : I → Bits m) (F : I → E →ₗ[ℂ] Space n) :
    E →L[ℂ] Space (m+n) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v => join p (fun i => F i v)
       map_add' := by
         intro v w
         simp only [join,TensorCall.controlled,one_smul,map_add,Finset.sum_add_distrib]
       map_smul' := by
         intro c v
         simp only [join,TensorCall.controlled,one_smul,map_smul,RingHom.id_apply,Finset.smul_sum]
    } : E →ₗ[ℂ] Space (m+n))

def assemblyMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K) (a : Fin g)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) (z : Axis g r → ZMod (2^κ))
    (F : Word l (2*(g*r)) → ∀ s : Finset (Fin k), Spectators (letters r a) s →
      E →ₗ[ℂ] (Word s.card (2*r) → ℂ)) :
    E →L[ℂ] Space (width (Labels k l g r) + totalWidth K r b κ τ) :=
  coherentMap (n:=totalWidth K r b κ τ) (address (k:=k) (l:=l) (r:=r) (a:=a))
    (fun i => (partMap hr hb (mask_le hk i.2.1)
      (register a dual y i.2.1.card v z) i.2.2.2).comp (F i.1 i.2.1 i.2.2.1))

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Shared Seed
section

/-! # Exact tensor application with a shared quantum seed

Placing a controlled circuit on each letter reuses the same seed wires.
The tensor formula is proved for all product states, then used for the
matrix entries on the full, entangled two-word space.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore
open scoped Classical
variable {I J : Type} [Fintype J] {a b N : ℕ}

theorem shared_partial (L : Wires (fun _ : J => b) N) (key : I → Bits a)
    (c : J → Circuit (b+a)) (C : J → I → Circuit b)
    (h : ∀ i, Branches key (c i) (fun z => run (C i z))) (s : Finset J) :
    ∃ d : Circuit (N+a), ∃ D : I → Circuit N,
      d.length = ∑ i ∈ s, (c i).length ∧ Branches key d (fun z => run (D z)) ∧
      ∀ z (v : J → Space b), run (D z) (state L v) =
        state L (stage s v (fun i => run (C i z) (v i))) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],fun _ => [],by simp,fun _ _ => rfl,?_⟩
    intro z v
    rw [show stage ∅ v (fun i => run (C i z) (v i)) = v by funext i; simp [stage]]
    rfl
  | @insert i s hi ih =>
    obtain ⟨d,D,hc,he,ht⟩ := ih
    obtain ⟨m,e,hE⟩ := slot L i
    let f := QueryPhysical.wires e a
    refine ⟨d ++ place f (c i),fun z => D z ++ place e (C i z),?_,?_,?_⟩
    · rw [List.length_append,place_length,hc,Finset.sum_insert hi,add_comm]
    · intro x z
      have hu := (h i).place e
      dsimp only [f]
      rw [run_append,hu,he]
      dsimp only
      rw [run_append,run_place]
    · intro z v
      let y := fun j => run (C j z) (v j)
      let w := stage s v y
      have hw : w i = v i := by simp [w,stage,hi]
      have hupdate : stage (insert i s) v y = Function.update w i (y i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [stage]
        · simp [w,stage,hj]
      dsimp only
      rw [run_append,ht,hupdate,placed L w i e hE,hw]

theorem shared_tensor (L : Wires (fun _ : J => b) N) (key : I → Bits a)
    (c : J → Circuit (b+a)) (C : J → I → Circuit b)
    (h : ∀ i, Branches key (c i) (fun z => run (C i z))) :
    ∃ d : Circuit (N+a), ∃ D : I → Circuit N,
      d.length = ∑ i, (c i).length ∧ Branches key d (fun z => run (D z)) ∧
      ∀ z (v : J → Space b), run (D z) (state L v) =
        state L (fun i => run (C i z) (v i)) := by
  obtain ⟨d,D,hc,he,ht⟩ := shared_partial L key c C h Finset.univ
  refine ⟨d,D,hc,he,fun z v => ?_⟩
  have hs : stage Finset.univ v (fun i => run (C i z) (v i)) =
      fun i => run (C i z) (v i) := by funext i; simp [stage]
  rw [ht,hs]

def plainLetter (c : Circuit b) : Circuit (b+1) := place (flat b 1) c

def codedLetter (c : Circuit (b+a)) : Circuit (b+1+a) :=
  place (QueryPhysical.wires (flat b 1) a) c

def oriented {n : ℕ} (dual : Bool) (c : Circuit n) : Circuit n :=
  if dual then c.map QuerySegmentsConjugate.gate else c

theorem oriented_length (dual : Bool) {n : ℕ} (c : Circuit n) :
    (oriented dual c).length = c.length := by cases dual <;> simp [oriented]

theorem oriented_action (dual : Bool) (c : Circuit b) :
    run (oriented dual c) =
      if dual then QuerySegmentsConjugate.mirrored (run c) else run c := by
  cases dual with
  | false => rfl
  | true =>
    ext x : 1
    have h := QuerySegmentsConjugate.run_bar c (QuerySegmentsConjugate.bar x)
    rw [QuerySegmentsConjugate.bar_twice] at h
    exact h

theorem Branches.orient {key : I → Bits a} {c : Circuit (b+a)} {C : I → Circuit b}
    (h : Branches key c (fun z => run (C z))) (dual : Bool) :
    Branches key (codedLetter (b:=b) (a:=a) (oriented dual c))
      (fun z => run (plainLetter (oriented dual (C z)))) := by
  have hu : Branches key (oriented dual c) (fun z => run (oriented dual (C z))) := by
    cases dual with
    | false => exact h
    | true =>
      simp only [oriented_action,if_true]
      exact h.mirror
  simp only [plainLetter,run_place]
  exact hu.place (flat b 1)

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Hot Row
section

/-! # Uniform superposition of all letters in a single row

The final wire holds the unsent amplitude. Each of the preceding wires
gets exactly one equal share in a single two-qubit operation.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Toffoli Mixer
open DigitalPulse.Arithmetic (writeBit)
variable {u : ℕ}

def mass (r : ℕ) : ℂ := (Real.sqrt r : ℝ)

theorem mass_keep (r : ℕ) : mass (r+1) * (keep r : ℂ) = mass r := by
  have h : Real.sqrt ((r:ℝ)+1) * keep r = Real.sqrt r := by
    rw [keep,← Real.sqrt_mul (by positivity),mul_div_cancel₀ _ (by positivity)]
  unfold mass
  push_cast
  exact_mod_cast h

theorem mass_send (r : ℕ) : mass (r+1) * (send r : ℂ) = 1 := by
  have h : Real.sqrt ((r:ℝ)+1) * send r = 1 := by
    rw [send,← Real.sqrt_mul (by positivity),mul_div_cancel₀ _ (by positivity),Real.sqrt_one]
  unfold mass
  push_cast
  exact_mod_cast h

def step (i : Fin u) (r : ℕ) :=
  spread (Fin.last u) i.castSucc (Fin.castSucc_ne_last i).symm r

def chain : List (Fin u) → Circuit (u+1)
  | [] => []
  | i :: l => step i (l.length+1) :: chain l

theorem chain_length (l : List (Fin u)) : (chain l).length = l.length := by
  induction l <;> simp_all [chain]

theorem chain_off (l : List (Fin u)) (i : Fin u) (hi : i ∉ l) :
    run (chain l) (basis (hot i.castSucc)) = basis (hot i.castSucc) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    change run (chain l) ((step j _).act (basis (hot i.castSucc))) = _
    rw [step,spread_off _ _ _ _ _ (Fin.castSucc_ne_last i).symm
      ((Fin.castSucc_injective _).ne (Ne.symm hi.1))]
    exact ih hi.2

theorem chain_action (l : List (Fin u)) (hl : l.Nodup) :
    mass (l.length+1) • run (chain l) (basis (hot (Fin.last u))) =
      (l.map (fun i => basis (hot i.castSucc))).sum + basis (hot (Fin.last u)) := by
  induction l with
  | nil => simp [chain,mass,run]
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    change mass (l.length+1+1) •
      run (chain l) ((step i (l.length+1)).act (basis (hot (Fin.last u)))) = _
    rw [step,spread_pair,map_add,map_smul,map_smul,smul_add,smul_smul,smul_smul,
      mass_keep,mass_send,one_smul,ih hl',chain_off _ i hi,List.map_cons,List.sum_cons]
    abel

def prepare (u : ℕ) : Circuit (u+1) :=
  writeBit (Fin.last u) true :: chain (List.finRange u)

theorem prepare_length (u : ℕ) : (prepare u).length = u+1 := by
  simp [prepare,chain_length]

theorem prepare_action (u : ℕ) :
    run (prepare u) (basis (vac (u+1))) =
      (mass (u+1))⁻¹ • ∑ i : Fin (u+1), basis (hot i) := by
  have hm : mass (u+1) ≠ 0 := by
    rw [mass,Complex.ofReal_ne_zero]; positivity
  change run (chain (List.finRange u)) ((writeBit (Fin.last u) true).act (basis (vac _))) = _
  rw [initialize_hot,Fin.sum_univ_castSucc,Fin.sum_univ_def]
  have h := chain_action (List.finRange u) (List.nodup_finRange _)
  rw [List.length_finRange] at h
  rw [← h,inv_smul_smul₀ hm]

theorem unprepare_action (u : ℕ) :
    run (dagger (prepare u)) ((mass (u+1))⁻¹ • ∑ i : Fin (u+1), basis (hot i)) =
      basis (vac (u+1)) := by
  rw [← prepare_action,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem chain_get (l : List (Fin u)) (i : ℕ) (h : i < (chain l).length) :
    (chain l)[i] = step (l[i]'(by rwa [chain_length] at h)) (l.length-i) := by
  induction l generalizing i with
  | nil => simp [chain] at h
  | cons j l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [chain,List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right]
      exact ih _ _

theorem prepare_eq (u : ℕ) :
    prepare u = writeBit (Fin.last u) true ::
      (List.finRange u).map (fun i => step i (u-i.val)) := by
  unfold prepare
  congr 1
  apply List.ext_getElem
  · simp [chain_length]
  intro i h h'
  rw [chain_get,List.getElem_map]
  apply congrArg (step _)
  simp

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Ray Basis
section

/-! # Explicit eigenvectors for the fixed gate alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open Model Toffoli Mixer Matrix
open scoped InnerProductSpace

def frame (t : Tag (Bits 2)) : UnitaryOn 2 :=
  if h : t.1 = t.2.1 then 1 else mix t.1 t.2.1 h 1 t.2.2

theorem balanced (i j : Bits 2) (h : i ≠ j) (b : Bool) :
    (mix i j h 1 b (basis i)).ofLp =
      (send 1 : ℂ) • (Pi.single i 1 + Pi.single j (tone b)) := by
  have h₁ : keep 1 = send 1 := by simp [keep,send]
  rw [mix_basis,h₁]
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp [basis_at,Pi.single_apply,hi,hj,h,h.symm,mul_comm]

theorem frame_projector (t : Tag (Bits 2)) :
    (axis t).P = vecMulVec (frame t (basis t.1)).ofLp (star (frame t (basis t.1)).ofLp) := by
  rcases t with ⟨i,j,b⟩
  by_cases h : i = j
  · subst j
    simp only [axis,frame,dif_pos rfl,axial,ray,Complex.ofReal_one,one_smul]
    rfl
  · simp only [axis,frame,dif_neg h,between,ray,balanced,star_smul,
      Complex.star_def,Complex.conj_ofReal,smul_vecMulVec,vecMulVec_smul,smul_smul]
    have hs : send 1 * send 1 = 1/2 := by
      rw [← sq,send,Real.sq_sqrt (by positivity)]
      norm_num
    rw [← Complex.ofReal_mul,hs]

theorem projector_action (t : Tag (Bits 2)) (x : Space 2) :
    (axis t).P *ᵥ x.ofLp = ((frame t).symm x t.1) • (frame t (basis t.1)).ofLp := by
  let y := frame t (basis t.1)
  have h : star y.ofLp ⬝ᵥ x.ofLp = (frame t).symm x t.1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct]
    change ⟪frame t (basis t.1),x⟫_ℂ = _
    rw [LinearIsometryEquiv.inner_map_eq_flip,basis,EuclideanSpace.inner_single_left,
      map_one,one_mul]
  rw [frame_projector,vecMulVec_mulVec,h]
  funext i
  exact mul_comm _ _

def atPoint (i : Bits 2) (z : ℂ) (x : Space 2) : Space 2 :=
  x + (z-1) • (x i • basis i)

theorem atPoint_apply (i : Bits 2) (z : ℂ) (x : Space 2) (k : Bits 2) :
    atPoint i z x k = if k = i then z * x k else x k := by
  by_cases h : k = i <;> simp [atPoint,basis_at,h]
  ring

theorem plane_action (v : Label) (x : Space 2) :
    plain v x = frame v.1
      (atPoint v.1.1 (phase (4*signed v.2)) ((frame v.1).symm x)) := by
  apply PiLp.ext
  intro k
  change (spin (axis v.1) (4*signed v.2) *ᵥ x.ofLp) k = _
  rw [spin,add_mulVec,one_mulVec,smul_mulVec,projector_action,atPoint,map_add,
    LinearIsometryEquiv.apply_symm_apply,map_smul,map_smul]
  rfl

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Small Uniform Cell Address
section

/-! # The active pair is a contiguous field in the first tableau, in packed coordinate order -/
set_option autoImplicit false
set_option maxHeartbeats 205000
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

open Control (flat promote nest)
open GridFlagAux (turn)
open SmallCycleControl (bits registers budget wires)
open SmallYoung (d Place Targets grow active atCell)
open SmallLayer (after)

theorem active_value (i : Fin k) (b : Fin (pairBits k)) :
    (active i.castSucc i.succ b).val = b.val + d (k+1)*i.val := by
  cases b using Fin.addCases with
  | left b =>
    rw [active,Fin.append_left]
    rfl
  | right b =>
    rw [active,Fin.append_right]
    change b.val + d (k+1)*(i.val+1) = (d (k+1)+b.val) + d (k+1)*i.val
    ring

theorem attach_left (e : Layout N n t) (r : ℕ) (i : Fin r) :
    (attachTag r e (.inl (left r n i))).val = i.val := by
  change (promote (flat r N) e (.inl (flat r n (.inl i)))).val = _
  simp [promote,flat]

theorem attach_right (e : Layout N n t) (r : ℕ) (i : Fin n) :
    (attachTag r e (.inl (right r n i))).val = r+(e (.inl i)).val := by
  change (promote (flat r N) e (.inl (flat r n (.inr i)))).val = _
  simp [promote,flat]

theorem grow_left (e : Layout N n t) (r : ℕ) (i : Fin n) :
    (grow e r (.inl (left n r i))).val = (e (.inl i)).val := by
  change (grow e r (.inl (flat n r (.inl i)))).val = _
  simp [grow,promote,nest,turn,flat]

theorem grow_right (e : Layout N n t) (r : ℕ) (i : Fin r) :
    (grow e r (.inl (right n r i))).val = N + i.val := by
  change (grow e r (.inl (flat n r (.inr i)))).val = _
  simp [grow,promote,nest,turn,flat]

abbrev CellParams := ℕ × ℕ × ℕ × ℕ

def cellAddress (p : CellParams) (j : ℕ) :=
  if j < p.1 then j else if j < p.2.1 then j+p.2.2.1 else p.2.2.2+(j-p.2.1)

def cellParams (i : Fin k) : CellParams :=
  (registers k,registers k+pairBits k,d (k+1)*i.val,wires k)

theorem cell_address_at (e : Layout N n t) (r a v : ℕ)
    (he : ∀ j, (e (.inl j)).val = j.val+v) (j : Fin (r+n+a)) :
    (grow (attachTag r e) a (.inl j)).val = cellAddress (r,r+n,v,r+N) j.val := by
  obtain ⟨j,rfl⟩ := (flat (r+n) a).surjective j
  cases j with
  | inl j =>
    change (grow _ a (.inl (left (r+n) a j))).val = cellAddress _ j.val
    rw [grow_left]
    obtain ⟨j,rfl⟩ := (flat r n).surjective j
    cases j with
    | inl j =>
      change (attachTag _ _ (.inl (left r n j))).val = cellAddress _ j.val
      rw [attach_left]
      simp [cellAddress]
    | inr j =>
      change (attachTag _ _ (.inl (right r n j))).val = cellAddress _ (r+j.val)
      rw [attach_right,he]
      simp [cellAddress,Nat.add_assoc]
  | inr j =>
    change (grow _ a (.inl (right (r+n) a j))).val = cellAddress _ (r+n+j.val)
    rw [grow_right]
    have h₁ : ¬ r+n+j.val < r := by omega
    have h₂ : ¬ r+n+j.val < r+n := by omega
    simp only [cellAddress,if_neg h₁,if_neg h₂,Nat.add_sub_cancel_left]

theorem cell_address {i : Fin k} {e : Place (k+1) t} (he : Targets i.castSucc i.succ e)
    (p : ℕ) (j : Fin (cellBank k p)) :
    (grow (attachTag (registers k) e) (budget k p) (.inl j)).val =
      cellAddress (cellParams i) j.val :=
  cell_address_at e (registers k) (budget k p) (d (k+1)*i.val)
    (fun b => (congrArg Fin.val (he b)).trans (active_value i b)) j

theorem cellAddress_fast :
    Fast (fun z : CellParams × ℕ => cellAddress z.1 z.2) := by
  have h := fast_id (α:=CellParams × ℕ)
  have hj := h.snd
  have ht := h.fst.snd.fst
  exact A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (hj.pair h.fst.fst)) hj
    (A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (hj.pair ht))
      (nplus hj h.fst.snd.snd.fst)
      (nplus h.fst.snd.snd.snd (nat_sub.comp (hj.pair ht))))

end FourierSchur.SmallUniform

end
end

-- Pulse Average Physical
section

/-! # Algorithm 7.2. Actual wire error on all cells, including the bad component -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open MeasureTheory hiding average
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem guard_point_norm (p : Pulse g r) (a : Fin g) (b : ℕ) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, ‖T (guardedBlock k l p b t a v) u‖ = ‖T v u‖ := by
  intro T
  filter_upwards [branch_ae (k:=k) (l:=l) p b t a v] with u he
  exact (congrArg norm he).trans (branch_norm (k:=k) (l:=l) p a b t u (T v u))

theorem averageLeft [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : |t| ≤ 1) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
    let m := width (Labels k l g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by
  intro p T A m V
  let B := fun z : Axis g r → ZMod (2^κ) =>
    assemblyMap (E:=States k l g r) (k:=k) (l:=l) hr hb hk a dual y (clockWord τ t) z
      (fun j s x => takeLeft p a s x.val j)
  have hBA (z x) : B z x = A z x := rfl
  have ha (z x) : ‖A z x‖ = ‖x‖ :=
    wireLeft_norm (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z x
  have hu (z : Axis g r → ZMod (2^κ)) : ∀ᵐ u ∂volume, u ∈ cube z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A z (T v u)) (A z (T V u))‖^2 ≤ ‖T v u‖^2 * (penalty b q τ δ)^2 := by
    filter_upwards [physicalLeft_ae (k:=k) (l:=l) hw hg a dual y hy hk ht z v] with u he hz hu
    exact he (fun i => hz i (Set.mem_univ _)) hu
  have hc := integrated_fn (M:=Axis g r) (E:=States k l g r) (L:=2^κ)
    (T v) (T V) (bad_measurable p (q/2)) (Nat.add_le_add_left h m)
    (place (turn (flat m N)) U) (penalty b q τ δ) A B hBA ha
    (guard_point_norm (k:=k) (l:=l) p a b t v) hu
  rw [T.norm_map] at hc
  exact hc

theorem averageRight [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : |t| ≤ 1) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
    let m := width (Labels l k g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by
  intro p T A m V
  let B := fun z : Axis g r → ZMod (2^κ) =>
    assemblyMap (E:=States k l g r) (k:=l) (l:=k) hr hb hk a dual y (clockWord τ t) z
      (fun j s x => takeRight p a s x.val j)
  have hBA (z x) : B z x = A z x := rfl
  have ha (z x) : ‖A z x‖ = ‖x‖ :=
    wireRight_norm (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z x
  have hu (z : Axis g r → ZMod (2^κ)) : ∀ᵐ u ∂volume, u ∈ cube z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A z (T v u)) (A z (T V u))‖^2 ≤ ‖T v u‖^2 * (penalty b q τ δ)^2 := by
    filter_upwards [physicalRight_ae (k:=k) (l:=l) hw hg a dual y hy hk ht z v] with u he hz hu
    exact he (fun i => hz i (Set.mem_univ _)) hu
  have hc := integrated_fn (M:=Axis g r) (E:=States k l g r) (L:=2^κ)
    (T v) (T V) (bad_measurable p (q/2)) (Nat.add_le_add_left h m)
    (place (turn (flat m N)) U) (penalty b q τ δ) A B hBA ha
    (guard_point_norm (k:=k) (l:=l) p a b t v) hu
  rw [T.norm_map] at hc
  exact hc

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Word Coordinates
section

/-! # Computational coordinates for the two-set paired data register

Each physical letter has b low wires and one set wire. A conjugated
walk is used on the second word precisely in the contraction case.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore NandCompiler
open HaarPair (secondUnitary)
open MPSCoordinates (index)
open scoped Classical
variable {b k l s : ℕ}

def letterIndex (e : s = 2^b) : Bits (b+1) ≃ Fin (2*s) :=
  (splitBits (flat b 1)).trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodCongr (index 1) ((index b).trans (finCongr e.symm))).trans finProdFinEquiv))

theorem letterIndex_pack (e : s = 2^b) (u : Bits 1) (x : Bits b) :
    letterIndex e (pack (flat b 1) u x) =
      finProdFinEquiv ((index 1 u : Fin 2),finCongr e.symm (index b x)) := by
  simp only [letterIndex,pack,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem bar_basis (x : Bits b) : QuerySegmentsConjugate.bar (ket x) = ket x := by
  ext y
  by_cases h : y=x <;> simp [QuerySegmentsConjugate.bar_apply,ket,h]

theorem oriented_entry (dual : Bool) (c : Circuit b) (x y : Bits b) :
    run (oriented dual c) (ket x) y =
      secondUnitary (DesignWalk.asMatrix b (run c)) dual (index b y) (index b x) := by
  cases dual with
  | false => exact (DesignWalk.entry _ _ _).symm
  | true =>
    rw [oriented_action,if_pos rfl]
    change QuerySegmentsConjugate.bar (run c (QuerySegmentsConjugate.bar (ket x))) y =
      Haar.bar _ _ _
    rw [bar_basis,Haar.bar_eq,DesignWalk.entry]
    rfl

theorem letter_entry (e : s = 2^b) (dual : Bool) (c : Circuit b) (x y : Bits (b+1)) :
    run (plainLetter (oriented dual c)) (ket x) y =
      Haar.onSets (secondUnitary (PairLibrary.matrixCast e (run c)) dual)
        (letterIndex e y) (letterIndex e x) := by
  subst s
  obtain ⟨⟨u,x⟩,rfl⟩ := (splitBits (flat b 1)).symm.surjective x
  obtain ⟨⟨v,y⟩,rfl⟩ := (splitBits (flat b 1)).symm.surjective y
  change run (plainLetter (oriented dual c)) (ket (pack (flat b 1) u x)) (pack (flat b 1) v y) =
    Haar.onSets _ (letterIndex rfl (pack (flat b 1) v y)) (letterIndex rfl (pack (flat b 1) u x))
  rw [letterIndex_pack,letterIndex_pack,Haar.onSets_eq,← split_pack,
    plainLetter,place_run,GridFlagAux.split_ket]
  by_cases h : v=u
  · subst v
    rw [if_pos rfl,if_pos rfl]
    exact oriented_entry _ _ _ _
  · rw [if_neg h,if_neg ((index 1).injective.ne h),map_zero]
    rfl

abbrev Site (k l : ℕ) := Fin k ⊕ Fin l
def dataSize (k l b : ℕ) := (k+l)*(b+1)

def dataWires (k l b : ℕ) : GridTensorCore.Wires (fun _ : Site k l => b+1) (dataSize k l b) :=
  (Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

abbrev WordPair (k l s : ℕ) := Tableaux.Word k (2*s) × Tableaux.Word l (2*s)

def pairIndex (k l : ℕ) (e : s = 2^b) : Bits (dataSize k l b) ≃ WordPair k l s :=
  (read (dataWires k l b)).trans ((Equiv.arrowCongr (Equiv.refl _) (letterIndex e)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _))

theorem pairIndex_left (e : s = 2^b) (x : Bits (dataSize k l b)) (i : Fin k) :
    (pairIndex k l e x).1 i = letterIndex e (read (dataWires k l b) x (.inl i)) := rfl

theorem pairIndex_right (e : s = 2^b) (x : Bits (dataSize k l b)) (i : Fin l) :
    (pairIndex k l e x).2 i = letterIndex e (read (dataWires k l b) x (.inr i)) := rfl

def onRight (dual : Bool) : Site k l → Bool := Sum.elim (fun _ => false) (fun _ => dual)

theorem product_ket {J : Type} [Fintype J] {N : ℕ}
    (L : GridTensorCore.Wires (fun _ : J => b) N) (x : Bits N) :
    state L (fun i => ket (read L x i)) = ket x := by
  apply PiLp.ext
  intro y
  rw [state_at]
  by_cases h : y=x
  · subst y
    simp [ket]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ((read L).injective.ne h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ket,hi])]
    simp [ket,h]

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet One Control
section

/-! # A nine-gate implementation of each one-bit-controlled alphabet letter

The scalar correction is necessary on coherent superpositions of seeds.
It is applied on both values of the low data bit when the control is set.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open Model
open Control (pairGate flat lc address addressEquiv selective split_address
  selective_apply pairGate_run phase_gate pairGate_length selective_length)

def relative (z : ℂ) (hz : ‖z‖ = 1) : Circuit 3 :=
  pairGate lc (Control.phase z hz false true) ++
  pairGate lc (Control.phase z hz true true)

theorem relative_action (z : ℂ) (hz : ‖z‖ = 1) (x : Space 3) (c : Bits 1) :
    split (flat 2 1) (run (relative z hz) x) c =
      if c 0 then z • split (flat 2 1) x c else split (flat 2 1) x c := by
  apply PiLp.ext
  intro k
  obtain ⟨i,hi⟩ := addressEquiv.surjective k
  change address i = k at hi
  subst k
  rw [split_address,relative,run_append,phase_gate,phase_gate]
  let v := Control.triple (Primitives.tagLo i) (Primitives.tagHi i) (c 0)
  change Primitives.controlled (Primitives.phaseEntry z true (Primitives.tagLo i)) (decide (c 0 = true))
    (Primitives.controlled (Primitives.phaseEntry z false (Primitives.tagLo i)) (decide (c 0 = true))
      (x v)) = _
  cases hc : c 0 <;> cases h : Primitives.tagLo i <;>
    simp [Primitives.controlled,Primitives.phaseEntry,split_address,v,h,hc]

def middle (v : Label) : Circuit 3 :=
  selective (phase (2*signed v.2)) (phase_norm _) (addressEquiv.symm v.1.1) true

theorem middle_action (v : Label) (x : Space 3) (c : Bits 1) :
    split (flat 2 1) (run (middle v) x) c =
      if c 0 then atPoint v.1.1 (phase (4*signed v.2)) (split (flat 2 1) x c)
      else split (flat 2 1) x c := by
  apply PiLp.ext
  intro k
  obtain ⟨i,hi⟩ := addressEquiv.surjective k
  change address i = k at hi
  subst k
  have he : (i = addressEquiv.symm v.1.1) ↔ address i = v.1.1 :=
    addressEquiv.eq_symm_apply
  have hp : phase (4*signed v.2) = phase (2*signed v.2) * phase (2*signed v.2) := by
    rw [← phase_add,show 2*signed v.2 + 2*signed v.2 = 4*signed v.2 by ring]
  rw [split_address,middle,selective_apply,Primitives.select_phase_exact _ (phase_norm _)]
  cases hc : c 0 <;> simp [hc,atPoint_apply,he,hp,split_address,mul_assoc]

def controlled (v : Label) : Circuit 3 :=
  pairGate (flat 2 1) (frame v.1).symm ++ middle v ++
    pairGate (flat 2 1) (frame v.1) ++ relative (phase (-signed v.2)) (phase_norm _)

theorem controlled_length (v : Label) : (controlled v).length = 9 := by
  simp [controlled,relative,middle,pairGate_length,selective_length]

theorem controlled_action (v : Label) (x : Space 3) (c : Bits 1) :
    split (flat 2 1) (run (controlled v) x) c =
      if c 0 = true then gate v (split (flat 2 1) x c) else split (flat 2 1) x c := by
  rw [controlled,run_append,relative_action,run_append,pairGate_run,extend_block,
    run_append,middle_action,pairGate_run,extend_block]
  split
  · rw [gate_action,plane_action]
  · rw [LinearIsometryEquiv.apply_symm_apply]

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Small Uniform Cell TM
section

/-! # All controlled adjacent positions are wired by integer arithmetic from one two-cell list -/
set_option autoImplicit false
set_option maxHeartbeats 215000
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

open SmallCycleControl (bits registers budget wires)
open SmallYoung (d Place Targets grow)

theorem pair_layout (i : Fin k) : ∃ t, ∃ e : Place (k+1) t, Targets i.castSucc i.succ e :=
  SmallYoung.layout (ne_of_lt (Fin.castSucc_lt_succ_iff.mpr (le_refl i)))

def idleCount (i : Fin k) := (pair_layout i).choose
def atPair (i : Fin k) : Place (k+1) (idleCount i) := (pair_layout i).choose_spec.choose

theorem atPair_targets (i : Fin k) : Targets i.castSucc i.succ (atPair i) :=
  (pair_layout i).choose_spec.choose_spec

def position (hk : 0 < k) (j : ℕ) : Fin k := ⟨k-1-j,by omega⟩

def allCores (hk : 0 < k) (p : ℕ) (C : Circuit (cellBank k p)) (j : ℕ) :=
  cellPlaced (atPair (position hk j)) p C

theorem allCores_valid (hk : 0 < k) {C : Circuit (cellBank k p)}
    (h : CellReady k p C) : Cores k p (allCores hk p C) := by
  intro i
  have e : position hk (k-i.succ.val) = i := by
    apply Fin.ext
    change k-1-(k-i.succ.val) = i.val
    rw [Fin.val_succ]; omega
  rw [allCores,e]
  exact cellPlaced_core (atPair_targets i) h

variable {u v : ℕ → ℕ}

theorem uniform_indexedLayout {w t a : ℕ → ℕ} {C : ∀ q, Circuit (w q)}
    (L : ∀ q, Layout (t q) (w q) (a q)) (d : ℕ → CellParams)
    (hc : Uniform parameters w C) (ht : Fast t) (hd : Fast d)
    (he : ∀ q j, (L q (.inl j)).val = cellAddress (d q) j.val) :
    Uniform parameters t (fun q => place (L q) (C q)) := by
  have hk := binary_k C
  exact uniform_place hc L d cellAddress cellAddress_fast he
    ((fast_unsigned.comp ht).apply (u:=Prod.fst) hk) (hd.apply (u:=Prod.fst) hk)

theorem uniform_atPair (hu : Fast u) (hv : Fast v)
    {i : ∀ q, Fin (u q)} (hi : Fast (fun q => (i q).val))
    {C : ∀ q, Circuit (cellBank (u q) (v q))}
    (hc : Uniform parameters (fun q => cellBank (u q) (v q)) C) :
    Uniform parameters (fun q => cycleWidth (u q) (v q))
      (fun q => cellPlaced (atPair (i q)) (v q) (C q)) := by
  have hr := registers_fast.comp hu
  have hd := nplus (bits_small.binary.comp hu) (bits_small.binary.comp hu)
  have hf : Fast (fun q => cellParams (i q)) :=
    hr.pair ((nplus hr (pairBits_fast.comp hu)).pair ((nprod hd hi).pair (wires_fast.comp hu)))
  exact uniform_indexedLayout (w:=fun q => cellBank (u q) (v q))
    (t:=fun q => cycleWidth (u q) (v q)) (a:=fun q => idleCount (i q)) (C:=C)
    (fun q => grow (attachTag (registers (u q)) (atPair (i q))) (budget (u q) (v q)))
    (fun q => cellParams (i q)) hc (cycleWidth_family hu hv) hf
    (fun q => cell_address (atPair_targets (i q)) (v q))

theorem uniform_allCores (hu : Fast u) (hv : Fast v) (hk : ∀ q, 0 < u q)
    {C : ∀ q, Circuit (cellBank (u q) (v q))}
    (hc : Uniform parameters (fun q => cellBank (u q) (v q)) C) :
    Uniform parameters (fun z => cycleWidth (u z.unpair.1) (v z.unpair.1))
      (indexed (fun q => allCores (hk q) (v q) (C q))) := by
  have hx := hu.comp TMPair.unpair.fst
  have hi := nat_sub.comp ((nat_sub.comp (hx.pair (fast_const 1))).pair TMPair.unpair.snd)
  exact uniform_atPair hx (hv.comp TMPair.unpair.fst)
    (i:=fun z => position (hk z.unpair.1) z.unpair.2) hi (uniform_reindex hc TMPair.unpair.fst)

end FourierSchur.SmallUniform

end
end

-- Pulse Average Cost
section

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open MeasureTheory hiding average
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def costLeft (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : k ≤ K) (t : ℝ) (v : W k l g r) : ℝ :=
  let p := chosen r hg dual y
  let T := basisMap k l g r p.momentum
  let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
  let m := width (Labels k l g r)
  let V := guardedBlock k l p b t a v
  ‖defect (beside (gridBits g r κ) (beside m U))
    (Nat.add_le_add_left (Nat.add_le_add_left h m) (gridBits g r κ))
    (allCells (fun z => A z (average (T v) z))) (allCells (fun z => A z (average (T V) z)))‖

theorem costLeft_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = false) (hk : k ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by
  unfold costLeft
  refine (allCells_error _ _ _ (Nat.add_le_add_left h (width (Labels k l g r)))).trans_le ?_
  exact averageLeft (k:=k) (l:=l) hw hg a dual y hy hk ht v

def costRight (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : l ≤ K) (t : ℝ) (v : W k l g r) : ℝ :=
  let p := chosen r hg dual y
  let T := basisMap k l g r p.momentum
  let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
  let m := width (Labels l k g r)
  let V := guardedBlock k l p b t a v
  ‖defect (beside (gridBits g r κ) (beside m U))
    (Nat.add_le_add_left (Nat.add_le_add_left h m) (gridBits g r κ))
    (allCells (fun z => A z (average (T v) z))) (allCells (fun z => A z (average (T V) z)))‖

theorem costRight_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = true) (hk : l ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (costRight (k:=k) (l:=l) hr hb h U hg a dual y hk t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by
  unfold costRight
  refine (allCells_error _ _ _ (Nat.add_le_add_left h (width (Labels l k g r)))).trans_le ?_
  exact averageRight (k:=k) (l:=l) hw hg a dual y hy hk ht v

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Word Action
section

/-! # From the shared walk circuit to the restricted paired physical basis change

The tensor product of the actual letter gates has the exact matrix
entries of the two simultaneous word actions. Linear extension is on
the full word register, so no separability assumption is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore NandCompiler HighestWeight WordCasimir
open HaarPair (Joint PairSpace changeLeft changeRight first second changeWord
  read_change read_first read_second secondUnitary basisChange)
open scoped Classical
variable {b k l s d : ℕ}

def pairEncode (k l : ℕ) (e : s = 2^b) :
    Joint k l (2*s) ≃ₗᵢ[ℂ] Space (dataSize k l b) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pairIndex k l e).symm

theorem pairEncode_apply (e : s = 2^b) (v : Joint k l (2*s)) (x : Bits (dataSize k l b)) :
    pairEncode k l e v x = v (pairIndex k l e x) := by simp [pairEncode]

theorem left_apply (A : Haar.Mat d) (v : Joint k l d)
    (x : Tableaux.Word k d) (y : Tableaux.Word l d) :
    changeLeft A v (x,y) = ∑ z, powerMatrix k A x z * v (z,y) := by
  change vec k d (changeWord k A (first y v)) x = _
  rw [read_change,read_first,tensor_eq,Matrix.toLin'_apply]
  rfl

theorem right_apply (B : Haar.Mat d) (v : Joint k l d)
    (x : Tableaux.Word k d) (y : Tableaux.Word l d) :
    changeRight B v (x,y) = ∑ z, powerMatrix l B y z * v (x,z) := by
  change vec l d (changeWord l B (second x v)) y = _
  rw [read_change,read_second,tensor_eq,Matrix.toLin'_apply]
  rfl

def pairedEntry (dual : Bool) (U : Haar.Group s) (y x : WordPair k l s) : ℂ :=
  powerMatrix k (Haar.onSets U.val) y.1 x.1 *
    powerMatrix l (Haar.onSets (secondUnitary U dual)) y.2 x.2

theorem paired_apply (dual : Bool) (U : Haar.Group s)
    (v : PairSpace k l s) (y : WordPair k l s) :
    (basisChange k l dual U v).val y = ∑ x, pairedEntry dual U y x * v.val x := by
  obtain ⟨y₁,y₂⟩ := y
  change changeLeft (Haar.onSets U.val)
    (changeRight (Haar.onSets (secondUnitary U dual)) v.val) (y₁,y₂) = _
  rw [left_apply,Fintype.sum_prod_type]
  simp only [right_apply,Finset.mul_sum,pairedEntry,mul_assoc]

def tensorAction (k l : ℕ) (dual : Bool) (c : Circuit b)
    (D : Circuit (dataSize k l b)) : Prop :=
  ∀ v : Site k l → Space (b+1), run D (state (dataWires k l b) v) =
    state (dataWires k l b) (fun i => run (plainLetter (oriented (onRight dual i) c)) (v i))

theorem tensor_entry (e : s = 2^b) (dual : Bool) (c : Circuit b)
    (D : Circuit (dataSize k l b)) (h : tensorAction k l dual c D)
    (x y : Bits (dataSize k l b)) :
    run D (ket x) y = pairedEntry dual (PairLibrary.matrixCast e (run c))
      (pairIndex k l e y) (pairIndex k l e x) := by
  rw [← product_ket (dataWires k l b) x,h,state_at,Fintype.prod_sum_type]
  simp only [letter_entry e,pairedEntry,powerMatrix,Matrix.of_apply,Branching.tensorPower,
    pairIndex_left,pairIndex_right]
  rfl

theorem tensor_physical (e : s = 2^b) (dual : Bool) (c : Circuit b)
    (D : Circuit (dataSize k l b)) (h : tensorAction k l dual c D) (v : PairSpace k l s) :
    run D (pairEncode k l e v.val) =
      pairEncode k l e (basisChange k l dual (PairLibrary.matrixCast e (run c)) v).val := by
  apply PiLp.ext
  intro y
  rw [pairEncode_apply,paired_apply,← expand (pairEncode k l e v.val),map_sum,InitUniform.sum_eval]
  apply Fintype.sum_equiv (pairIndex k l e)
  intro x
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,tensor_entry e dual c D h,pairEncode_apply,mul_comm]

end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Physical Family
section

/-! # A single two-cell program per stage and the complete forward and reverse family -/
set_option autoImplicit false
set_option maxHeartbeats 215000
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

open SmallGrowth (bankSize)
open SmallCornersBits (cap)
variable {L : ℕ}

abbrev Pieces (k L n p : ℕ) := GrowthParts k L n ×
  Circuit (cellBank k p) × PathTest k × PathTest (k+1)

def wired (hk : 0 < k) (R : Pieces k L n p) : Ingredients k L n p :=
  ⟨R.1,allCores hk p R.2.1,R.2.2⟩

def PiecesValid (hk : 0 < k) (hn : SmallGrowth.room k L ≤ n) (R : Pieces k L n p) : Prop :=
  GrowthValid hk hn R.1 ∧ CellReady k p R.2.1 ∧ PathValid k R.2.2.1 ∧ PathValid (k+1) R.2.2.2

theorem wired_valid {hk : 0 < k} {hn : SmallGrowth.room k L ≤ n}
    {R : Pieces k L n p} (h : PiecesValid hk hn R) :
    Works hk hn (wired hk R) :=
  ⟨h.1,allCores_valid hk h.2.1,h.2.2⟩

theorem pieces_exist (hk : 0 < k) (h : cap k ≤ 2^L) (hn : SmallGrowth.room k L ≤ n)
    (p : ℕ) : ∃ R : Pieces k L n p, PiecesValid hk hn R := by
  obtain ⟨B,hb⟩ := growth_parts hk h hn
  obtain ⟨C,hc⟩ := cell_exists k p
  obtain ⟨P,hp⟩ := path_witness hk
  obtain ⟨Q,hq⟩ := path_witness (Nat.succ_pos k)
  exact ⟨⟨B,C,P,Q⟩,hb,hc,hp,hq⟩

def PiecesPrinted (u v w r : ℕ → ℕ) (R : ∀ q, Pieces (u q) (v q) (w q) (r q)) : Prop :=
  PrintGrowth u v w (fun q => (R q).1) ∧
  Uniform parameters (fun q => cellBank (u q) (r q)) (fun q => (R q).2.1) ∧
  PathMachine u (fun q => (R q).2.2.1) ∧
  PathMachine (fun q => u q+1) (fun q => (R q).2.2.2)

theorem wired_printed {u v w r : ℕ → ℕ} (hu : Fast u) (hr : Fast r) (hk : ∀ q, 0 < u q)
    {R : ∀ q, Pieces (u q) (v q) (w q) (r q)} (h : PiecesPrinted u v w r R) :
    Prints u v w r (fun q => wired (hk q) (R q)) :=
  ⟨h.1,uniform_allCores hu hr hk h.2.1,h.2.2⟩

abbrev DataLists := ∀ q j, Pieces (level q j) (timeBits q) (stageBank q j) (timeBits q)
def routed (R : DataLists) : Inputs := fun q j => wired (level_pos q j) (R q j)
def machineLists (R : DataLists) := built (runInputs (routed R))

def DataValid (R : DataLists) :=
  ∀ q j, PiecesValid (level_pos q j) (growth_fits (level q j) (timeBits q) (timeBits q)) (R q j)

def DataGenerated (R : DataLists) :=
  PiecesPrinted (fun z => level z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => stageBank z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => R z.unpair.1 z.unpair.2)

theorem routed_valid {R : DataLists} (h : DataValid R) : InputsValid (routed R) :=
  fun q j => wired_valid (h q j)

theorem routed_generated {R : DataLists} (h : DataGenerated R) : InputsGenerated (routed R) :=
  wired_printed level_fast (timeBits_fast.comp TMPair.unpair.fst)
    (fun z => level_pos z.unpair.1 z.unpair.2) h

theorem physical_lists : ∃ R : DataLists, DataValid R ∧ Correct (machineLists R) ∧
    Bounds (machineLists R) := by
  have h (q j : ℕ) := pieces_exist (n:=stageBank q j) (level_pos q j)
    (SmallDigits.addresses (level_lt q j) q.unpair.2)
    (growth_fits (level q j) (timeBits q) (timeBits q)) (timeBits q)
  let R : DataLists := fun q j => (h q j).choose
  have hR : DataValid R := fun q j => (h q j).choose_spec
  have hc := built_correct (runInputs_valid (routed_valid hR))
  exact ⟨R,hR,hc,bounds hc⟩

theorem generated_lists {R : DataLists} (h : DataValid R) (hu : DataGenerated R) :
    Uniform parameters work (assemble (machineLists R)) ∧
    Uniform parameters work (fun q => dagger (assemble (machineLists R) q)) ∧
    Bounds (machineLists R) :=
  print_inputs (routed_valid h) (routed_generated hu)

end FourierSchur.SmallUniform

end
end

-- Pulse Average Both
section

/-! # The same list of gates for all sixteen Walsh pulse choices -/
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option synthInstance.maxHeartbeats 265000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def groupCost (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool)
    (y : PulseChoice) (hk : k ≤ K) (hl : l ≤ K) (t : ℝ) (v : W k l g r) : ℝ :=
  if y.1 then costRight (k:=k) (l:=l) hr hb h U hg a dual y hl t v
  else costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk t v

theorem groupCost_bound [NeZero r] (hw : works hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hk : k ≤ K) (hl : l ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (groupCost hr hb h U hg a dual y hk hl t v)^2 ≤
        ‖v‖^2 * (penalty b q τ δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by
  unfold groupCost
  cases hy : y.1
  · exact costLeft_bound (k:=k) (l:=l) hw hg a dual y hy hk ht v
  · exact costRight_bound (k:=k) (l:=l) hw hg a dual y hy hl ht v

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Basis Circuit
section

/-! # Exact controlled basis changes and their adjoints on the two-word encoding

The circuit depends on the design parameters, never on an individual
seed or input. Its action on the encoded Schur sectors is proved in
both directions, including arbitrary superpositions of the seeds.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control GridTensorCore HaarFinalParam PaddedPhysical
open HaarPair (PairSpace basisChange)
open ShuffleLift (slot slot_block)
open scoped Classical InnerProductSpace
variable {I : Type} {a b k l s N L d : ℕ}

theorem slot_test (t : Bits a) (x : Space b) (y : Space (b+a)) :
    ⟪slot (flat b a) t x,y⟫_ℂ = ⟪x, split (flat b a) y t⟫_ℂ := by
  rw [← (split (flat b a)).inner_map_map,PiLp.inner_apply,Finset.sum_eq_single t]
  · rw [slot_block,if_pos rfl]
  · intro v _ hv
    rw [slot_block,if_neg hv,inner_zero_left]
  · simp

theorem Branches.slot_run {key : I → Bits a} {c : Circuit (b+a)} {U : I → UnitaryOn b}
    (h : Branches key c U) (z : I) (x : Space b) :
    run c (slot (flat b a) (key z) x) = slot (flat b a) (key z) (U z x) := by
  apply ext_inner_right ℂ
  intro y
  rw [LinearIsometryEquiv.inner_map_eq_flip,slot_test,slot_test,← run_dagger,
    h.dagger,LinearIsometryEquiv.inner_map_eq_flip]

theorem encoded_tensor (k l : ℕ) (dual : Bool) (key : I → Bits a)
    (c : Circuit (b+a)) (C : I → Circuit b)
    (h : Branches key c (fun z => run (C z))) :
    ∃ f : Circuit (dataSize k l b+a), ∃ F : I → Circuit (dataSize k l b),
      f.length = (k+l)*c.length ∧ Branches key f (fun z => run (F z)) ∧
      ∀ z, tensorAction k l dual (C z) (F z) := by
  let u := fun i : Site k l => codedLetter (b:=b) (a:=a) (oriented (onRight dual i) c)
  let v := fun (i : Site k l) z => plainLetter (oriented (onRight dual i) (C z))
  obtain ⟨f,F,hf,he,hF⟩ := shared_tensor (dataWires k l b) key u v
    (fun i => h.orient (onRight dual i))
  refine ⟨f,F,?_,he,hF⟩
  rw [hf]
  simp [u,codedLetter,place_length,oriented_length,Site]

def register (k l : ℕ) (e : s = 2^b) (key : I → Bits a) (z : I) (v : PairSpace k l s) :
    Space (dataSize k l b+a) :=
  slot (flat _ _) (key z) (pairEncode k l e v.val)

def packets [Fintype I] (e : s = 2^b) (key : I → Bits a) (v : I → PairSpace k l s) :
    Space (dataSize k l b+a) := ∑ z, register k l e key z (v z)

theorem packets_norm [Fintype I] (e : s = 2^b) (key : I → Bits a)
    (hk : Function.Injective key) (v : I → PairSpace k l s) :
    ‖packets e key v‖^2 = ∑ z, ‖v z‖^2 := by
  rw [packets]
  unfold register
  rw [HodgeLift.norm_sq _ key hk]
  simp

theorem controlled_basis (k l : ℕ) (dual : Bool) (e : s = 2^b) (key : I → Bits a)
    (c : Circuit (b+a)) (C : I → Circuit b) (h : Branches key c (fun z => run (C z)))
    (U : I → Haar.Group s) (hU : ∀ z, U z = PairLibrary.matrixCast e (run (C z))) :
    ∃ f : Circuit (dataSize k l b+a), f.length = (k+l)*c.length ∧
      ∀ z (v : PairSpace k l s),
        run f (register k l e key z v) = register k l e key z (basisChange k l dual (U z) v) ∧
        run (dagger f) (register k l e key z v) =
          register k l e key z (star (basisChange k l dual (U z)) v) := by
  obtain ⟨f,F,hf,he,ht⟩ := encoded_tensor k l dual key c C h
  refine ⟨f,hf,?_⟩
  intro z
  have hwrite (v : PairSpace k l s) : run f (register k l e key z v) =
      register k l e key z (basisChange k l dual (U z) v) := by
    unfold register
    rw [he.slot_run]
    rw [hU,tensor_physical e dual (C z) (F z) (ht z)]
  intro v
  refine ⟨hwrite v,?_⟩
  rw [run_dagger]
  apply (run f).injective
  rw [LinearIsometryEquiv.apply_symm_apply,hwrite]
  have hu := unitary_of_inner _ (HaarPair.basisChange_inner (k:=k) (l:=l) dual (U z))
  exact congrArg (register k l e key z)
    (DFunLike.congr_fun (Unitary.mul_star_self_of_mem hu) v).symm

namespace PairLibrary
variable (G : PairLibrary)

theorem basis_circuit (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    let b := bits L countPower d
    let n := G.length L d a
    let key := G.seedBits e hL a q
    let D := G.sampler e hL a
    ∃ f : Circuit (dataSize k l b+seedWidth n (G.choices b) q),
      f.length + (dagger f).length ≤ 2*((k+l)*G.controlCost b n q) ∧
      ∀ v : Fin D.n → PairSpace k l s,
        run f (packets e key v) = packets e key (fun z => basisChange k l dual (D.U z) (v z)) ∧
        run (dagger f) (packets e key v) =
          packets e key (fun z => star (basisChange k l dual (D.U z)) (v z)) := by
  intro b n key D
  obtain ⟨c,hc,h⟩ := G.control_sampler e hL a q
  obtain ⟨f,hf,he⟩ := controlled_basis k l dual e key c
    (fun z => G.circuit (G.sampleWord e hL a z)) h D.U (G.sampler_run e hL a)
  refine ⟨f,?_,?_⟩
  · rw [dagger_cost,hf,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ hc)
  · intro v
    unfold packets
    rw [map_sum,map_sum]
    exact ⟨Finset.sum_congr rfl (fun z _ => (he z (v z)).1),
      Finset.sum_congr rfl (fun z _ => (he z (v z)).2)⟩

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold
section

/-! # Positive and negative Boolean folds on nonempty batches of path responses -/
set_option autoImplicit false
set_option maxHeartbeats 185000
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

open NandCompiler (right_inj)

def positiveRow (n j : ℕ) : Circuit (testWidth n) :=
  triple (readAt n j) (accAt n j) (destAt n j)
    (separate _ _ _ _) (separate _ _ _ _) (acc_ne_dest n j)

def literal (b : Bool) (n j : ℕ) := if b then positiveRow n j else testRow n j

theorem literal_run (b : Bool) (n j : ℕ) (v : Bits (testWidth n)) :
    run (literal b n j) (ket v) = ket (Function.update v (destAt n j)
      (v (destAt n j) ^^ (decide (v (readAt n j) = b) && v (accAt n j)))) := by
  cases b
  · erw [literal,if_neg (by decide : false ≠ true),testRow,negativeAnd_run]
    simp
  · erw [literal,if_pos rfl,positiveRow,triple_action]
    simp

def foldRows (b : Bool) (n j : ℕ) := beginTest n ++ (List.range j).flatMap (literal b n)
def foldGate (b : Bool) (n : ℕ) := foldRows b n (n+1)
def matchBits (b : Bool) (x : Bits n) := decide (∀ i, x i = b)

def FoldFlag (b : Bool) (x : Bits (n+1)) (j : ℕ) (y : Bits (testWidth n)) : Prop :=
  (∀ i : Fin (n+1), y (left _ _ i) = x i) ∧
  (∀ i : Fin (1+(n+1)), i.val < n+1-j → y (right _ _ i) = false) ∧
  (y (right _ _ (current n j)) = true ↔ ∀ i : Fin (n+1), i.val < j → x i = b)

theorem first_literal (b : Bool) (x : Bits (n+1)) :
    ∃ y, run (beginTest n) (ket (join x (zeros (1+(n+1))))) = ket y ∧ FoldFlag b x 0 y := by
  obtain ⟨y,hy,hx,hz,hi⟩ := begin_flag x
  refine ⟨y,hy,hx,hz,?_⟩
  simp [hi]

theorem next_literal {j : ℕ} (hj : j < n+1) {b : Bool} (x : Bits (n+1)) (y : Bits (testWidth n))
    (h : FoldFlag b x j y) :
    ∃ z, run (literal b n j) (ket y) = ket z ∧ FoldFlag b x (j+1) z := by
  obtain ⟨hi,hz,ha⟩ := h
  have he : min j n = j := min_eq_left (by omega)
  have ht : y (destAt n j) = false := by
    apply hz
    simp only [current]
    omega
  refine ⟨_,literal_run _ _ _ _,?_,?_,?_⟩
  · intro i
    rw [destAt,Function.update_of_ne (separate _ _ _ _)]
    exact hi _
  · intro i h
    have hn : i ≠ current n (min j n+1) := by
      intro e
      subst i
      simp only [current] at h
      omega
    rw [destAt,Function.update_of_ne ((right_inj _ _).ne hn)]
    exact hz _ (by omega)
  · have hd : right (n+1) (1+(n+1)) (current n (j+1)) = destAt n j := by rw [destAt,he]
    rw [hd,Function.update_self,ht,Bool.false_xor,Bool.and_eq_true,decide_eq_true_eq,
      readAt,hi,accAt,he,ha]
    constructor
    · rintro ⟨h,h'⟩ i hi'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hh|hh
      · exact h' _ hh
      · have e : i = item n j := Fin.ext (hh.trans he.symm)
        exact e.symm ▸ h
    · intro h
      exact ⟨h _ (by unfold item; simp only; omega),fun i hi' => h i (by omega)⟩

theorem folded_flag {j : ℕ} (hj : j ≤ n+1) (b : Bool) (x : Bits (n+1)) :
    ∃ y, run (foldRows b n j) (ket (join x (zeros (1+(n+1))))) = ket y ∧ FoldFlag b x j y := by
  induction j with
  | zero => simpa only [foldRows,List.range_zero,List.flatMap_nil,List.append_nil] using first_literal b x
  | succ j ih =>
    obtain ⟨y,hy,ey⟩ := ih (by omega)
    obtain ⟨z,hz,ez⟩ := next_literal (by omega : j < n+1) x y ey
    refine ⟨z,?_,ez⟩
    rw [foldRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      ← List.append_assoc,run_append,← foldRows,hy,hz]

theorem foldGate_sets (b : Bool) (n : ℕ) :
    Sets (matchBits b) (foldGate b n) := by
  intro x
  obtain ⟨y,hy,_,_,h⟩ := folded_flag le_rfl b x
  refine ⟨y,hy,?_⟩
  have he : wire (n+1) (n+1) = right (n+1) (1+(n+1)) (current n (n+1)) := by
    apply congrArg (right _ _)
    apply Fin.ext
    change 0 = n+1-(n+1)
    omega
  apply Bool.eq_iff_iff.mpr
  rw [he,h,matchBits,decide_eq_true_eq]
  exact ⟨fun hh i => hh i i.isLt,fun hh i _ => hh i⟩

end FourierSchur.SmallUniform

end
end

-- Pulse Average Actual
section

/-! # A concrete per-group budget, with the seed and reference kept coherently -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ L c D h : ℕ} {A a C : ℝ}

universe u

def achieved (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (A C : ℝ) : Prop :=
  ∀ {I : Type u} {k l h : ℕ} (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ),
    (letI : NeZero (g*r) := chosen_nonzero hg hr
     dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
    h ≤ cap L c → k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
    (∀ i < h, |t i| ≤ duration L c) →
    ∀ (y : PulseChoice) (j : Fin g) (u : ℝ) (as : List (Fin g)) (hk : k ≤ K) (hl : l ≤ K),
    |u| ≤ 1 →
    let op := chosen r (chosen_count hg) dual
    let V := groupProduct (guardedBlock k l (op y) b u) as
    let f := groupCost hrb hb hw U (chosen_count hg) j dual y hk hl u
    let e := fun i => ∑ z, (f (V (pulseState (k:=k) (l:=l) (g:=g) (r:=r)
      dual dist (x i) (op ∘ p) t h z)))^2
    Summable e ∧ Real.sqrt (∑' i, e i) ≤ Real.exp (-A*L)

theorem achieve [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (hA' : Real.exp (A+1+4*(a+1)) ≤ L)
    (hw : totalWidth K r (capacity r L c) κ (digits (A+1) (a+degree c+2) L) ≤ N)
    {U : Circuit N} (hu : works (capacity_room r hL c) (capacity_two hL c) hw U g
      (repeats L (degree c)) (Real.exp (-(A+1)*L))) :
    achieved.{u} hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C := by
  intro I k l h dual dist x p t hd hh hk hl' hx ht y j u as h₁ h₂ hu'
  refine apply_schedule (k:=k) (l:=l) (A:=A) (h:=h) hg hr dual dist x p t hL ha hl hD hC
    hd hh hk hl' hx ht y hA' (capacity r L c) u as _
    (penalty_nonneg _ _ _ (Real.exp_pos _).le)
    (group_accuracy (A:=A+1) (by linarith) ha hL hg hr hD)
    (groupCost (capacity_room r hL c) (capacity_two hL c) hw U (chosen_count hg) j dual y h₁ h₂ u) ?_
  intro v
  have e := groupCost_bound hu (chosen_count hg) j dual y h₁ h₂ hu' v
  rw [cutoff_exact] at e
  exact e

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Hot Array
section

/-! # Explicitly ordered tensor products and the uniform quantum seed -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Toffoli GridTensorCore Control
open scoped Classical
variable {I : Type} {m n u N : ℕ}

def bankLayout (L : Wires (fun _ : I => m) N) (i : I) : Layout N m (slot L i).choose :=
  (slot L i).choose_spec.choose

theorem bankLayout_at (L : Wires (fun _ : I => m) N) (i : I) (j : Fin m) :
    bankLayout L i (.inl j) = L ⟨i,j⟩ := (slot L i).choose_spec.choose_spec j

def batch (L : Wires (fun _ : I => m) N) (c : I → Circuit m) (l : List I) : Circuit N :=
  l.flatMap (fun i => place (bankLayout L i) (c i))

theorem batch_length (L : Wires (fun _ : I => m) N) (c : I → Circuit m) (l : List I)
    (d : ℕ) (h : ∀ i, (c i).length = d) :
    (batch L c l).length = l.length*d := by
  induction l with
  | nil => simp [batch]
  | cons i l ih =>
    change (place (bankLayout L i) (c i) ++ batch L c l).length = _
    rw [List.length_append,place_length,h,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem batch_action [Fintype I] (L : Wires (fun _ : I => m) N) (c : I → Circuit m)
    (l : List I) (h : l.Nodup) (v : I → Space m) :
    run (batch L c l) (state L v) =
      state L (fun i => if i ∈ l then run (c i) (v i) else v i) := by
  induction l generalizing v with
  | nil => simp [batch,run]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    change run (place (bankLayout L i) (c i) ++ batch L c l) _ = _
    rw [run_append,placed L v i _ (bankLayout_at L i),ih hl]
    apply congrArg (state L)
    funext j
    by_cases he : j=i
    · subst j; simp [hi]
    · simp [he]

def rows (n m : ℕ) : Wires (fun _ : Fin n => m) (n*m) :=
  (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv

theorem rows_at (i : Fin n) (j : Fin m) :
    (bankLayout (rows n m) i (.inl j)).val = j.val + m*i.val := by
  rw [bankLayout_at]
  rfl

def seed (n u : ℕ) : Circuit (n*(u+1)) :=
  batch (rows n (u+1)) (fun _ => prepare u) (List.finRange n)

theorem seed_length (n u : ℕ) : (seed n u).length = n*(u+1) := by
  rw [seed,batch_length _ _ _ (u+1) (fun _ => prepare_length _),List.length_finRange]

def label (z : Fin n → Fin m) : Bits (n*m) := (read (rows n m)).symm (fun i => hot (z i))

theorem read_label (z : Fin n → Fin m) (i : Fin n) :
    read (rows n m) (label z) i = hot (z i) := by rw [label,Equiv.apply_symm_apply]

theorem label_injective (n m : ℕ) : Function.Injective (label (n:=n) (m:=m)) := by
  intro x y h
  funext i
  apply hot_inj
  rw [← read_label x,← read_label y,h]

theorem label_basis (z : Fin n → Fin m) :
    state (rows n m) (fun i => basis (hot (z i))) = basis (label z) := by
  simpa only [read_label,basis,NandCompiler.ket] using product_ket (rows n m) (label z)

theorem distribute (n m : ℕ) (a : ℂ) :
    state (rows n m) (fun _ => a • ∑ i : Fin m, basis (hot i)) =
      ∑ z : Fin n → Fin m, a ^ n • basis (label z) := by
  apply PiLp.ext
  intro v
  rw [state_at,InitUniform.sum_eval]
  simp only [PiLp.smul_apply,smul_eq_mul,InitUniform.sum_eval,Finset.prod_mul_distrib,
    Fintype.prod_sum,← label_basis,state_at,Finset.mul_sum,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem seed_action (n u : ℕ) :
    run (seed n u) (basis (vac _)) =
      ∑ z : Fin n → Fin (u+1), (mass (u+1))⁻¹ ^ n • basis (label z) := by
  have hv : state (rows n (u+1)) (fun _ => basis (vac _)) =
      basis (vac (n*(u+1))) := by
    exact product_ket (rows n (u+1)) (vac (n*(u+1)))
  rw [← hv,seed,batch_action _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,if_true,prepare_action]
  exact distribute _ _ _

theorem seed_inverse (n u : ℕ) :
    run (dagger (seed n u))
      (∑ z : Fin n → Fin (u+1), (mass (u+1))⁻¹ ^ n • basis (label z)) = basis (vac _) := by
  rw [← seed_action,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Original Alphabet Seed Product
section

/-! # Encoding the initialized seed, including the clean auxiliary wires

The tensoring equality is on all data vectors. The encoding starts with
zero scratch, sets the bound fields of all digits, and reverses the
entire operation on readout.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model Control NandCompiler GridFlagAux BitCircuit
open HaarPair (PairSpace)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {I : Type} {a b k l s n u q : ℕ}

def withSeed (v : Space b) (w : Space a) : Space (b+a) :=
  ∑ i, v i • slot (turn (flat b a)) i w

theorem withSeed_norm (v : Space b) (w : Space a) : ‖withSeed v w‖ = ‖v‖ * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := HodgeLift.norm_sq (turn (flat b a)) id Function.injective_id
    (fun i : Bits b => v i • w)
  simp only [id_eq,map_smul,norm_smul,mul_pow,← Finset.sum_mul] at h
  rw [mul_pow,PiLp.norm_sq_eq_of_L2 (fun _ : Bits b => ℂ)]
  exact h

theorem withSeed_sub (v : Space b) (w y : Space a) :
    withSeed v w - withSeed v y = withSeed v (w-y) := by
  simp only [withSeed,map_sub,smul_sub,Finset.sum_sub_distrib]

theorem withSeed_distance (v : Space b) (w y : Space a) :
    ‖withSeed v w - withSeed v y‖ = ‖v‖ * ‖w-y‖ := by
  rw [withSeed_sub,withSeed_norm]

theorem withSeed_ket (v : Space b) (t : Bits a) :
    withSeed v (ket t) = slot (flat b a) t v := by
  unfold withSeed
  simp only [slot_ket,pack_turn]
  simp only [← slot_ket,← map_smul,← map_sum,expand]

theorem withSeed_clean (v : Space b) (a : ℕ) :
    withSeed v (ket (zeros a)) = clean b a v := by
  rw [withSeed_ket]
  rfl

theorem withSeed_run (v : Space b) (w : Space a) (c : Circuit a) :
    run (place (turn (flat b a)) c) (withSeed v w) = withSeed v (run c w) := by
  simp only [withSeed,map_sum,map_smul,slot_run]

theorem withSeed_sum [Fintype I] (v : Space b) (t : I → Bits a) (p : I → ℂ) :
    withSeed v (∑ z, p z • ket (t z)) = ∑ z, p z • slot (flat b a) (t z) v := by
  simp only [← withSeed_ket,withSeed,map_sum,map_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem withSeed_packets [Fintype I] (e : s = 2^b) (t : I → Bits a)
    (p : I → ℂ) (v : PairSpace k l s) :
    withSeed (pairEncode k l e v.val) (∑ z, p z • ket (t z)) =
      packets e t (fun z => p z • v) := by
  rw [withSeed_sum]
  simp only [packets,register,Submodule.coe_smul_of_tower,map_smul]

theorem set_start (n u q : ℕ) :
    ∃ c : Circuit (seedWidth n u q), c.length ≤ seedWidth n u q ∧
      run c (ket (zeros _)) = seedStart n u q :=
  set_bits_all (code (InitUniform.start u q (Fin.last n)))

theorem initialize_seed (b : ℕ) (c : Circuit (seedWidth n u q)) (w : Space (seedWidth n u q)) :
    ∃ d : Circuit (b+seedWidth n u q), d.length ≤ seedWidth n u q + c.length ∧
      ∀ v : Space b, ‖run d (clean b _ v) - withSeed v w‖ =
        ‖v‖ * ‖run c (seedStart n u q) - w‖ := by
  obtain ⟨p,hp,he⟩ := set_start n u q
  refine ⟨place (turn (flat b _)) (p++c),?_,?_⟩
  · rw [place_length,List.length_append]
    exact Nat.add_le_add_right hp _
  · intro v
    rw [← withSeed_clean,withSeed_run,run_append,he,withSeed_distance]

end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold TM
section

/-! # One binary printer for either response rule, including the all-or-some polarity -/
set_option autoImplicit false
set_option maxHeartbeats 168000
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

variable {v j : ℕ → ℕ} {f : ℕ → Bool}

theorem literal_cost (b : Bool) (n j : ℕ) :
    0 < (literal b n j).length ∧ (literal b n j).length ≤ 7 := by
  cases b
  · exact ⟨show 0 < 7 by decide,le_rfl⟩
  · exact ⟨show 0 < 5 by decide,show 5 ≤ 7 by decide⟩

theorem uniform_literal (hf : Fast f) (hv : Fast v) (hj : Fast j) :
    Uniform parameters (fun q => testWidth (v q))
      (fun q => literal (f q) (v q) (j q)) := by
  have hw := testWidth_fast.comp hv
  have hx := readAt_family hv hj
  have hy := accAt_family hv hj
  have hz := destAt_family hv hj
  have hp := uniform_triple hw hx hy hz (fun q => (acc_ne_read (v q) (j q)).symm)
    (fun q => read_ne_dest (v q) (j q)) (fun q => acc_ne_dest (v q) (j q))
  have hn := uniform_negativeAnd hw hx hy hz (fun q => (acc_ne_read (v q) (j q)).symm)
    (fun q => read_ne_dest (v q) (j q)) (fun q => acc_ne_dest (v q) (j q))
  exact uniform_branch hp hn hf 7 (fun _ => show 5 ≤ 7 by decide) (fun _ => le_rfl)

theorem uniform_foldGate (hf : Fast f) (hv : Fast v) :
    Uniform parameters (fun q => testWidth (v q)) (fun q => foldGate (f q) (v q)) := by
  have h := uniform_literal (hf.comp TMPair.unpair.fst) (hv.comp TMPair.unpair.fst) TMPair.unpair.snd
  refine TMAdjoint.uniform_append (uniform_reindex uniform_beginTest hv)
    (uniform_range (fun q => literal (f q) (v q)) (testWidth_fast.comp hv)
      (succ_fast.comp hv) ?_ h)
  intro q
  have he := row_count (literal (f q) (v q)) (List.range (v q+1)) (fun i _ => (literal_cost _ _ _).1)
  rwa [List.length_range] at he

theorem foldGate_length (b : Bool) (n : ℕ) : (foldGate b n).length ≤ 1+(n+1)*7 := by
  have h (q : ℕ) : ((List.range q).flatMap (literal b n)).length ≤ q*7 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
      exact Nat.add_le_add ih (literal_cost _ _ _).2
  rw [foldGate,foldRows,List.length_append]
  exact Nat.add_le_add_left (h _) _

def tailFlip (b : Bool) (n : ℕ) : Circuit (testWidth n) :=
  let g := bitNot (wire (n+1) (n+1))
  if b then [g] else [g] ++ [g]

def failure (b : Bool) (n : ℕ) := foldGate b n ++ tailFlip b n
def failed (b : Bool) (x : Bits n) := if b then !matchBits b x else matchBits b x

theorem failure_sets (b : Bool) (n : ℕ) : Sets (failed b) (failure b n) := by
  intro x
  obtain ⟨y,hy,ey⟩ := foldGate_sets b n x
  rw [failure,run_append,hy]
  cases b
  · rw [tailFlip,if_neg (by decide : false ≠ true),run_append,not_run,not_run]
    refine ⟨_,rfl,?_⟩
    rw [flip_same,flip_same,Bool.not_not,ey]; rfl
  · rw [tailFlip,if_pos rfl,not_run]
    refine ⟨_,rfl,?_⟩
    rw [flip_same,ey]; rfl

theorem failure_cost (b : Bool) (n : ℕ) : (failure b n).length ≤ 3+(n+1)*7 := by
  have h : (tailFlip b n).length ≤ 2 := by
    cases b
    · exact le_rfl
    · exact Nat.le_succ 1
  have g := foldGate_length b n
  rw [failure,List.length_append]
  omega

theorem uniform_failure (hf : Fast f) (hv : Fast v) :
    Uniform parameters (fun q => testWidth (v q)) (fun q => failure (f q) (v q)) := by
  have h := uniform_not (i:=fun q => wire (v q+1) (v q+1)) (testWidth_fast.comp hv) (succ_fast.comp hv)
  have ht := uniform_branch h (TMAdjoint.uniform_append h h) hf 2 (fun _ => Nat.le_succ 1)
    (fun _ => le_rfl)
  exact TMAdjoint.uniform_append (uniform_foldGate hf hv) ht

end FourierSchur.SmallUniform

end
end

-- Pulse Average Circuit
section

/-! # A single physical implementation for all populated group inputs
The direct Fourier price in this theorem is kept separate from the
recursive call accounting of Proposition 7.1. The inputs include the
compacted registers and the selected basis of the coordinate grid.
-/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open scoped Classical Matrix
universe u
variable {c : ℕ} {A a σ : ℝ}

def selected (σ A d F B : ℝ) (s E : ℕ) {K D L g r c : ℕ} [NeZero r] (hL : 240 ≤ L)
    (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) : Prop :=
      let b := capacity r L c
      let q := repeats L (degree c)
      let τ := digits (A+1) d L
      ∃ N, ∃ h : totalWidth K r b (2*τ) τ ≤ N, ∃ U : Circuit N,
        (U.length:ℝ) ≤ guardedCost (K+b^2) (Price r b q τ τ
          (directCharge F B s E b σ (A+1) d L)) ∧
        works (capacity_room r hL c) (capacity_two (r:=r) hL c) h U g q (Real.exp (-(A+1)*L)) ∧
        ∀ C : ℝ, 128*(a+1) ≤ C →
          achieved.{u} hg hr (capacity_room r hL c) (capacity_two (r:=r) hL c) h U A C

theorem circuit_schedule (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power c:ℝ) ≤ a) :
    let d := a + (degree c:ℝ) + 2
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K D L g r : ℕ) [NeZero r] (hL : 240 ≤ L)
        (hg : g = Moments.groupCount K (bits L c D))
        (hr : r = Moments.groupSize K (bits L c D)),
      80*(a+1)+1 ≤ (L:ℝ) → (D:ℝ) ≤ Real.exp (a*L) →
      Real.exp (A+1+4*(a+1)) ≤ L → 6*((A+1+2+4*d+2)/Real.log 2 + 4) ≤ (L:ℝ) →
      selected.{u} (a:=a) σ A d F B s E hL hg hr := by
  intro d
  have hd : (degree c:ℝ)+2 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) (power c)]
  have hd' : 2 ≤ d := by linarith [Nat.cast_nonneg (α:=ℝ) (degree c)]
  obtain ⟨F,B,s,E,hF,hB,h⟩ := frame_circuit (A:=A+1) hσ (by linarith) hd'
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K D L g r inst hL hg hr hl hD he hdL
  unfold selected
  intro b q τ
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨N,hw,U,hcost,hu⟩ := h K g r b q τ L (capacity_room r hL c)
    (capacity_two (r:=r) hL c) (NeZero.pos r) (repeats_pos h₁ (degree c)) h₁ hdL
    (capacity_exp hg hr hL ha hD) (repeats_le h₁ hd) le_rfl
  exact ⟨N,hw,U,hcost,hu,fun _ hC => achieve.{u} hg hr hL ha hl hD hC hA he hw hu⟩

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Controlled TM
section

/-! # Polynomial-time compilation of all fixed controlled blocks

The gate matrices, including the basis changes, the coherent scalar
correction and the two toggles, have entry printers at arbitrary precision.
The mirrored blocks use conjugate entries.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open Model Model.Generation Computability A2TM EffectiveLibraryBits SmallEraseTM
open Control (pairGate flat lc ch toggleU)
open QuerySegmentsConjugate (bar mirrored)
open TMPlaceCore (cat many fast_unsigned)
open scoped ComplexConjugate
variable {n k r : ℕ}

def Available (U : UnitaryOn k) : Prop :=
  ∃ A : Ix → Numerators k, Fast A ∧ ∀ p, Accurate U (A p) p.val

theorem Available.rational (U : UnitaryOn k) (h : ∀ i j, Gaussian (entry k U i j)) :
    Available U := ⟨_,numerators_fast U h (Small.of_fast (fast_id (α:=Ix))),
      fun _ => numerators_accurate _ _⟩

theorem Available.inverse {U : UnitaryOn k} (h : Available U) : Available U.symm := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨_,(TMAdjointGate.fast_adjoint k).comp hA,fun p => (he p).symm⟩

theorem Available.conjugate {U : UnitaryOn k} (h : Available U) : Available (mirrored U) := by
  obtain ⟨A,hA,he⟩ := h
  let B : Ix → Numerators k := fun p i j => ((A p i j).1,-(A p i j).2)
  refine ⟨B,?_,?_⟩
  · apply TMMatrix.assemble
    intro i j
    have hu := TMMatrix.coordinate A hA i j
    exact hu.fst.pair (EffectiveLibraryBinary.int_neg.comp hu.snd)
  · intro p i j
    have hm : entry k (mirrored U) i j = conj (entry k U i j) := by
      change conj (U (bar (NandCompiler.ket j)) i) = _
      rw [bar_basis]; rfl
    rw [hm,Complex.conj_re,Complex.conj_im]
    exact ⟨(he p i j).1,accurate_neg (he p i j).2⟩

theorem available_frame (t : Tag (Bits 2)) : Available (frame t) := by
  unfold frame
  split
  · apply Available.rational
    intro i j
    change Gaussian (Toffoli.basis j i)
    rw [Toffoli.basis_at]
    split
    · exact Gaussian.one
    · exact Gaussian.zero
  · exact Mixer.printer _ _ _ _ (fast_const 1) (Small.of_fast (fast_id (α:=Ix)))

theorem available_toggle (b : Bool) : Available (toggleU b) := by
  apply Available.rational
  intro i j
  change Gaussian (Toffoli.basis j (Control.toggle b i))
  rw [Toffoli.basis_at]
  split
  · exact Gaussian.one
  · exact Gaussian.zero

theorem available_phase {z : ℂ} (hz : ‖z‖ = 1) (h : Gaussian z) (a b : Bool) :
    Available (Control.phase z hz a b) := by
  apply Available.rational
  intro i j
  change Gaussian (Control.phase z hz a b (Toffoli.basis j) i)
  have hv : Gaussian (Toffoli.basis j i) := by
    rw [Toffoli.basis_at]
    split
    · exact Gaussian.one
    · exact Gaussian.zero
  rw [Control.phase_apply]
  unfold Primitives.controlled Primitives.phaseEntry
  split_ifs <;> first | exact hv | exact h.mul hv

def Supplied (c : Circuit n) : Prop := ∀ g ∈ c, Available g.U

theorem Supplied.pair (e : Layout n 2 r) {U : UnitaryOn 2} (h : Available U) :
    Supplied (pairGate e U) := by
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact h

theorem Supplied.append {c d : Circuit n} (hc : Supplied c) (hd : Supplied d) :
    Supplied (c++d) := by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact hc g h
  · exact hd g h

theorem Supplied.orient {c : Circuit n} (hc : Supplied c) (b : Bool) :
    Supplied (oriented b c) := by
  cases b
  · exact hc
  · intro g hg
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    exact (hc _ hv).conjugate

theorem supplied_middle (v : Label) : Supplied (middle v) := by
  have hu : Gaussian (phase (2*signed v.2)) := by
    rw [two_mul,phase_add]
    exact (signed_gaussian _).mul (signed_gaussian _)
  have hi : Gaussian ((phase (2*signed v.2))⁻¹) := by
    rw [show (phase (2*signed v.2))⁻¹ = star (phase (2*signed v.2)) by
      apply inv_eq_of_mul_eq_one_right
      rw [← phase_neg,← phase_add,add_neg_cancel,phase_0]]
    exact hu.conjugate
  exact ((((Supplied.pair (flat 2 1) (available_phase _ hu _ _)).append
    (Supplied.pair ch (available_toggle true))).append
    (Supplied.pair (flat 2 1) (available_phase _ hi _ _))).append
    (Supplied.pair ch (available_toggle true))).append (Supplied.pair lc (available_phase _ hu _ _))

theorem supplied_controlled (v : Label) : Supplied (controlled v) := by
  have hu : Gaussian (phase (-signed v.2)) := by rw [phase_neg]; exact (signed_gaussian _).conjugate
  exact (((Supplied.pair (flat 2 1) (available_frame v.1).inverse).append
    (supplied_middle v)).append (Supplied.pair (flat 2 1) (available_frame v.1))).append
    ((Supplied.pair lc (available_phase _ hu _ _)).append (Supplied.pair lc (available_phase _ hu _ _)))

def Renders (c : Circuit k) (F : (Fin k → ℕ) → ℕ → Tape) : Prop :=
  (∀ {α : Type} [Data α] {w : α → Fin k → ℕ} {p : α → ℕ},
    (∀ i, Fast (fun x => w x i)) → Small p → Fast (fun x => F (w x) (p x))) ∧
  ∀ {n r : ℕ} (e : Layout n k r) (p : ℕ),
    Stream p (Control.place e c) (F (fun i => (e (.inl i)).val) p)

theorem render_exists (c : Circuit k) (hc : Supplied c) : ∃ F, Renders c F := by
  induction c with
  | nil => exact ⟨fun _ _ => [],fun _ _ => fast_const _,fun _ _ => Stream.empty _ _⟩
  | cons g c ih =>
    obtain ⟨F,hF,eF⟩ := ih (fun q h => hc q (List.mem_cons_of_mem _ h))
    obtain ⟨A,hA,eA⟩ := hc g List.mem_cons_self
    let G := fun (w : Fin k → ℕ) (p : ℕ) =>
      [Γ'.bra] ++ unsigned g.active ++
      (List.finRange g.active).flatMap (fun j => unsigned (w (g.wires (.inl j)))) ++
      EffectiveLibraryBits.code (A ⟨p⟩) ++ [Γ'.ket]
    refine ⟨fun w p => G w p ++ F w p,?_,?_⟩
    · intro α _ w p hw hp
      have hh := many (List.finRange g.active)
        (fun x j => unsigned (w x (g.wires (.inl j))))
        (fun j => fast_unsigned.comp (hw (g.wires (.inl j))))
      exact cat (cat (cat (cat (fast_const _) hh) (hA.comp hp)) (fast_const _)) (hF hw hp)
    · intro n r e p
      apply Stream.cons _ (eF e p)
      exact ⟨_,eA ⟨p⟩,(TMMatrix.record_eq (Control.placeGate e g) (A ⟨p⟩)).symm⟩

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Original Alphabet Hot TM
section

/-! # Definition 2.1 for exact coherent seed preparation and erasure -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot
open Model Model.Generation Computability Control Toffoli BinaryQFT
open SmallEraseTM A2TM EffectiveLibraryBits
open TMPlaceCore (cat)
open DigitalPulse.Arithmetic (writeBit flipBit bit_printer)
variable {n u p : ℕ}

structure Tables where
  X : Ix → Numerators 1
  S : ℕ × Ix → Numerators 2
  fx : Fast X
  fs : Fast S
  ax : ∀ q, Accurate (flipBit true) (X q) q.val
  asplit : ∀ a, Accurate (splitter a.1) (S a) a.2.val

theorem tables_exist : Nonempty Tables := by
  obtain ⟨X,fx,hx⟩ := bit_printer true
  have h := fast_id (α:=ℕ × Ix)
  obtain ⟨S,fs,hs⟩ := Mixer.printer (hot 0) (hot 1) ((hot_inj _).ne (by decide)) false
    h.fst (Small.of_fast h.snd)
  exact ⟨X,S,fx,fs,hx,hs⟩

def rowTape (T : Tables) (u i p : ℕ) :=
  let offset := (u+1)*i
  recordOne (u+offset) (T.X ⟨p⟩) ++ (List.range u).flatMap (fun j =>
    recordTwo (u+offset) (j+offset) (T.S (u-j,⟨p⟩)))

theorem flip_description (T : Tables) (i : Fin n) :
    Describes p (placeGate (bankLayout (rows n (u+1)) i) (writeBit (Fin.last u) true))
      (recordOne (u+(u+1)*i.val) (T.X ⟨p⟩)) := by
  let g := placeGate (bankLayout (rows n (u+1)) i) (writeBit (Fin.last u) true)
  have hw : TMParse.wire g 0 = u+(u+1)*i.val := by
    change (bankLayout (rows n (u+1)) i
      (.inl (localLayout (oneWire (Fin.last u)) (.inl 0)))).val = _
    rw [layout_active,rows_at]
    rfl
  refine ⟨_,T.ax ⟨p⟩,?_⟩
  refine Eq.trans ?_ (TMMatrix.record_eq g (T.X ⟨p⟩)).symm
  rw [(TMParse.one_heading g rfl).1,hw]
  rfl

theorem step_description (T : Tables) (i : Fin n) (j : Fin u) :
    Describes p (placeGate (bankLayout (rows n (u+1)) i) (step j (u-j.val)))
      (recordTwo (u+(u+1)*i.val) (j.val+(u+1)*i.val) (T.S (u-j.val,⟨p⟩))) := by
  let g := placeGate (bankLayout (rows n (u+1)) i) (step j (u-j.val))
  let w := pair (Fin.last u) j.castSucc (Fin.castSucc_ne_last j).symm
  have hw₀ : TMParse.wire g 0 = u+(u+1)*i.val := by
    change (bankLayout (rows n (u+1)) i (.inl (localLayout w (.inl 0)))).val = _
    rw [layout_active,rows_at]
    rfl
  have hw₁ : TMParse.wire g 1 = j.val+(u+1)*i.val := by
    change (bankLayout (rows n (u+1)) i (.inl (localLayout w (.inl 1)))).val = _
    rw [layout_active,rows_at]
    rfl
  refine ⟨_,T.asplit (u-j.val,⟨p⟩),?_⟩
  refine Eq.trans ?_ (TMMatrix.record_eq g (T.S (u-j.val,⟨p⟩))).symm
  rw [TMParse.two_heading g rfl,hw₀,hw₁]
  rfl

theorem row_stream (T : Tables) (u p : ℕ) (i : Fin n) :
    Stream p (place (bankLayout (rows n (u+1)) i) (prepare u)) (rowTape T u i.val p) := by
  have hr : (List.finRange u).map Fin.val = List.range u := by apply List.ext_getElem <;> simp
  rw [prepare_eq,place,List.map_cons,List.map_map,rowTape]
  apply Stream.cons (flip_description T i)
  rw [← hr,List.flatMap_map]
  generalize List.finRange u = l
  induction l with
  | nil => exact Stream.empty _ _
  | cons j l ih =>
    rw [List.map_cons,List.flatMap_cons]
    exact Stream.cons (step_description T i j) ih

def seedTape (T : Tables) (n u p : ℕ) := (List.range n).flatMap (fun i => rowTape T u i p)

theorem seed_stream (T : Tables) (n u p : ℕ) :
    Stream p (seed n u) (seedTape T n u p) := by
  have hr : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  rw [seed,batch,seedTape,← hr,List.flatMap_map]
  generalize List.finRange n = l
  induction l with
  | nil => exact Stream.empty _ _
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact Stream.append (row_stream T u p i) ih

theorem row_fast (T : Tables) {α : Type} [Data α] {u i p : α → ℕ}
    (hu : Small u) (hi : Small i) (hp : Small p) :
    Fast (fun x => rowTape T (u x) (i x) (p x)) := by
  have hf := (hu.add (Small.const 1)).mul hi
  have hr := hu.add hf
  refine cat (fast_recordOne hr.binary (T.fx.comp hp)) ?_
  apply fast_range hu (fun a j => recordTwo (u a + (u a+1)*i a) (j+(u a+1)*i a)
    (T.S (u a-j,⟨p a⟩)))
  have h := fast_id (α:=α × Ix)
  have hj := Small.of_fast h.snd
  have hb := (hu.comp h.fst).sub hj
  exact fast_recordTwo (hr.comp h.fst).binary (hj.add (hf.comp h.fst)).binary
    (T.fs.comp (hb.binary.pair (hp.comp h.fst)))

theorem seed_fast (T : Tables) {α : Type} [Data α] {n u p : α → ℕ}
    (hn : Small n) (hu : Small u) (hp : Small p) :
    Fast (fun x => seedTape T (n x) (u x) (p x)) := by
  apply fast_range hn (fun a i => rowTape T (u a) i (p a))
  have h := fast_id (α:=α × Ix)
  exact row_fast T (hu.comp h.fst) (Small.of_fast h.snd) (hp.comp h.fst)

theorem seed_uniform :
    Generation.Uniform parameters (fun k => (k.unpair.1+1)*(k.unpair.2+1))
      (fun k => seed (k.unpair.1+1) k.unpair.2) := by
  obtain ⟨T⟩ := tables_exist
  have h := fast_id (α:=Header)
  have hn := (Small.of_fast h.fst).add (Small.const 1)
  have hu := Small.of_fast h.snd.fst
  refine from_counters (w:=fun n u => (n+1)*(u+1)) (fun n u => seed (n+1) u)
    ?_ ?_ (fun n u p => seedTape T (n+1) u p)
    (seed_fast T hn hu (Small.of_fast h.snd.snd)) (hn.mul (hu.add (Small.const 1))).binary
    (fun _ _ _ => seed_stream _ _ _ _)
  · intro n u; rw [seed_length,Nat.mul_succ]; omega
  · intro n u; rw [seed_length,Nat.succ_mul]; omega

theorem seed_inverse_uniform :
    Generation.Uniform parameters (fun k => (k.unpair.1+1)*(k.unpair.2+1))
      (fun k => dagger (seed (k.unpair.1+1) k.unpair.2)) :=
  TMAdjoint.uniform_dagger seed_uniform

end FourierSchur.OriginalAlphabet.Hot

end
end

-- Interaction Layer Next Order Concrete
section

/-! Proposed alternative to the definition of BitCircuit.loc.
There is no instance override. This file gives a separate encoding and
does not identify the previous arbitrary equivalence with the row order.
For indices of type Fin M the proposed address is b + n*i, including
when M or n is zero. For other types the original fallback is retained. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open BitCircuit (code width Encoding)
open OriginalAlphabet
open EffectiveLibraryBits
open scoped Classical

def concreteCore {ι : Type} [Fintype ι] {m : ℕ} (n : ℕ) (h : ι = Fin m) :
    ι × Fin n ≃ Fin (Fintype.card ι * n) :=
  let e := Equiv.cast h
  let t : Fintype.card ι = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  ((Equiv.prodCongr e (Equiv.refl (Fin n))).trans finProdFinEquiv).trans
    (finCongr (congrArg (· * n) t.symm))

def concreteLoc (ι : Type) [Fintype ι] (n : ℕ) :
    ι × Fin n ≃ Fin (Fintype.card ι * n) :=
  if h : ∃ m : ℕ, ι = Fin m then concreteCore n (Classical.choose_spec h)
  else Fintype.equivFinOfCardEq (by simp)

theorem fin_eq_size {M m : ℕ} (h : Fin M = Fin m) : M = m := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.cast h)

theorem chosen_size {M : ℕ} (h : ∃ m : ℕ, Fin M = Fin m) :
    Classical.choose h = M := (fin_eq_size (Classical.choose_spec h)).symm

theorem concreteCore_fin {M m n : ℕ} (h : Fin M = Fin m) (i : Fin M) (b : Fin n) :
    (concreteCore n h (i,b)).val = b.val + n*i.val := by
  obtain rfl := fin_eq_size h
  rfl

theorem concreteLoc_fin {M n : ℕ} (i : Fin M) (b : Fin n) :
    (concreteLoc (Fin M) n (i,b)).val = b.val + n*i.val := by
  have h : ∃ m : ℕ, Fin M = Fin m := ⟨M,rfl⟩
  rw [concreteLoc,dif_pos h]
  exact concreteCore_fin (Classical.choose_spec h) i b

theorem concreteLoc_rows {M n : ℕ} (i : Fin M) (b : Fin n) :
    concreteLoc (Fin M) n (i,b) =
      finCongr (congrArg (· * n) (Fintype.card_fin M).symm) (Hot.rows M n ⟨i,b⟩) :=
  Fin.ext (concreteLoc_fin i b)

theorem concreteLoc_other {ι : Type} [Fintype ι] (n : ℕ) (h : ¬ ∃ m : ℕ, ι = Fin m) :
    concreteLoc ι n = BitCircuit.loc ι n := by
  rw [concreteLoc,dif_neg h]
  rfl

@[instance_reducible] def concreteEncoding (ι A : Type) [Fintype ι] [Encoding A] : Encoding (ι → A) where
  width := Fintype.card ι * width A
  code f j := code (f ((concreteLoc ι (width A)).symm j).1)
    ((concreteLoc ι (width A)).symm j).2
  inj := by
    intro f g h
    funext i
    apply Encoding.inj
    funext b
    simpa only [Equiv.symm_apply_apply] using congrFun h (concreteLoc ι (width A) (i,b))

theorem concreteCode_loc {ι A : Type} [Fintype ι] [Encoding A] (f : ι → A)
    (i : ι) (b : Fin (width A)) :
    (concreteEncoding ι A).code f (concreteLoc ι (width A) (i,b)) = code (f i) b := by
  let L := concreteLoc ι (width A)
  change code (f (L.symm (L (i,b))).1) (L.symm (L (i,b))).2 = _
  rw [Equiv.symm_apply_apply]

theorem concreteCode_rows {M : ℕ} {A : Type} [Encoding A] (f : Fin M → A) :
    (concreteEncoding (Fin M) A).code f ∘
        finCongr (congrArg (· * width A) (Fintype.card_fin M).symm) =
      (GridTensorCore.read (Hot.rows M (width A))).symm (fun i => code (f i)) := by
  apply (GridTensorCore.read (Hot.rows M (width A))).injective
  rw [Equiv.apply_symm_apply]
  funext i b
  exact (congrArg ((concreteEncoding (Fin M) A).code f)
    (concreteLoc_rows i b).symm).trans (concreteCode_loc f i b)

def concreteAddress (n i b : ℕ) : ℕ := b+n*i

theorem concreteAddress_eq {M n : ℕ} (i : Fin M) (b : Fin n) :
    concreteAddress n i.val b.val = (concreteLoc (Fin M) n (i,b)).val :=
  (concreteLoc_fin i b).symm

theorem concreteAddress_fast {α : Type} [Data α] {n i b : α → ℕ}
    (hn : Fast n) (hi : Fast i) (hb : Fast b) :
    Fast (fun q => concreteAddress (n q) (i q) (b q)) :=
  EffectiveLibraryBinary.nat_add.comp
    (hb.pair (EffectiveLibraryBinary.nat_mul.comp (hn.pair hi)))

end FourierSchur.InteractionLayerNext.Order

end
end

-- Original Alphabet Design Input
section

/-! # Digital preparation and uncomputation of the entire data and seed part of (7.6)

The oscillator vacuum is a separate tensor factor. All the auxiliary
qubits of the seed and the letter controls are included in the norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarFinalParam HaarLoops
open PaddedPhysical (countPower)
open HaarPair (PairSpace basisChange)
open scoped Classical
variable {b k l s L d g r : ℕ} {a A : ℝ}

def seededData (dual : Bool) (D : Haar.Design s) (v : PairSpace k l s) (z : Fin D.n) :=
  basisChange k l dual (D.U z) ((Real.sqrt (D.p z):ℂ) • v)

theorem seededData_initial (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r)
    (z : Fin D.n) :
    initial g r (seededData dual D v z) =
      OpenProduct.physical (k:=k) (l:=l) (g:=g) (r:=r) dual D v z := rfl

theorem strict_parameters (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (d : ℕ) :
    2 ≤ bits L countPower d ∧ 1 ≤ order L countPower ∧
      0 < Real.exp (-(accuracy L countPower a:ℝ)) ∧
      Real.exp (-(accuracy L countPower a:ℝ)) < 1 := by
  have ht := cut_pos hL countPower
  have ha0 := le_trans (Nat.cast_nonneg _) ha
  have hc : 0 < designCoefficient a := Nat.ceil_pos.mpr (by positivity)
  have hL0 : 0 < L := by omega
  have hm : 0 < cut L countPower := ht
  refine ⟨(by decide : 2 ≤ 3).trans (bits_lower hL _ _),?_,Real.exp_pos _,?_⟩
  · unfold order
    omega
  · rw [Real.exp_lt_one_iff,neg_neg_iff_pos]
    unfold accuracy
    positivity

def designOverhead (L : ℕ) (A : ℝ) : ℕ :=
  L^seedPower countPower*(19*maxPrecision L A+1) +
  10^50*L^seedPower countPower*(maxPrecision L A+1)^20 +
  2*(L^seedPower countPower*(L^3*(18*(19*maxPrecision L A+1+2)^4)))

namespace PairLibrary
variable (G : PairLibrary)

def inputCost (k l L d : ℕ) (a A : ℝ) :=
  let n := G.length L d a
  let u := G.choices (bits L countPower d)
  let q := seedPrecision L n A
  seedWidth n u q + InitUniform.budget n u q +
    (k+l) * G.controlCost (bits L countPower d) n q

theorem inputCost_bound {K : ℕ} (hK : 1 ≤ K) (hk : k ≤ K) (hk' : l ≤ K)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hl : 80*(a+1)+1 ≤ L) (hs : (d:ℝ) ≤ Real.exp (a*L))
    (hm : G.count+1 ≤ L) (hR : G.constant ≤ L) (A : ℝ) :
    G.inputCost k l L d a A ≤ K*designOverhead L A := by
  let n := G.length L d a
  let u := G.choices (bits L countPower d)
  let q := seedPrecision L n A
  have hn : n ≤ L^seedPower countPower := G.length_bound hL ha hl hs hm hR
  have hu : u ≤ L^3 := G.choices_upper hm (bits_upper hL ha hl hs)
  have hp : u ≤ 2^q := precision_valid hu n A
  have hq : q ≤ maxPrecision L A := maxPrecision_mono hn A
  have hw := (seedWidth_eq n u q).le.trans (Nat.mul_le_mul hn
    ((rowWidth_bound hp).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _)))
  have hb := (seed_budget_bound n hp).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hn) (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) 20))
  rw [designOverhead,mul_add,← mul_assoc K 2]
  refine Nat.add_le_add ((Nat.add_le_add hw hb).trans (Nat.le_mul_of_pos_left _ hK)) ?_
  exact Nat.mul_le_mul (by omega) (G.control_cost (A:=A) hL ha hl hs hm hR)

theorem prepare_input (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a A : ℝ) :
    let b := bits L countPower d
    let n := G.length L d a
    let u := G.choices b
    let q := seedPrecision L n A
    let key := G.seedBits e hL a q
    let D := G.sampler e hL a
    ∃ c : Circuit (dataSize k l b+seedWidth n u q), c.length ≤ G.inputCost k l L d a A ∧
      (dagger c).length ≤ G.inputCost k l L d a A ∧
      ∀ v : PairSpace k l s,
        let x := clean _ (seedWidth n u q) (pairEncode k l e v.val)
        let y := packets e key (seededData dual D v)
        ‖run c x - y‖ ≤ ‖v‖ * Real.exp (-(A+2)*L) ∧
        ‖run (dagger c) y - x‖ ≤ ‖v‖ * Real.exp (-(A+2)*L) := by
  intro b n u q key D
  obtain ⟨p,hp,_,he,_⟩ := G.prepare_seed e hL a q
  obtain ⟨c,hc,h⟩ := initialize_seed (dataSize k l b) p (G.seedState e hL a q)
  obtain ⟨f,hf,hf'⟩ := G.basis_circuit k l dual e hL a q
  have hn : f.length ≤ (k+l)*G.controlCost b n q := by
    rw [dagger_cost,two_mul] at hf
    exact Nat.le_of_mul_le_mul_left (by rw [two_mul,two_mul]; exact hf) (by decide : 0 < 2)
  have hc' : (c++f).length ≤ G.inputCost k l L d a A := by
    rw [List.length_append]
    exact Nat.add_le_add (hc.trans (Nat.add_le_add_left hp _)) hn
  refine ⟨c++f,hc',(dagger_cost _).le.trans hc',?_⟩
  intro v x y
  have hy : y = run f (withSeed (pairEncode k l e v.val) (G.seedState e hL a q)) := by
    rw [seedState,withSeed_packets,hf' _ |>.1]
    rfl
  rw [inverse_prepare,hy,run_append,← map_sub,LinearIsometryEquiv.norm_map]
  have he' := h (pairEncode k l e v.val)
  rw [LinearIsometryEquiv.norm_map] at he'
  have hh := he'.le.trans (mul_le_mul_of_nonneg_left
    (he.trans (precision_error L n A)) (norm_nonneg _))
  exact ⟨hh,hh⟩

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Fold Rows
section

/-! # Rectangular path-response batches with a linear reusable bank of temporary wires -/
set_option autoImplicit false
set_option maxHeartbeats 198000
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

def area (m n : ℕ) := (m+1)*(n+1)
def foldRoom (m n : ℕ) := m+8+max m n
abbrev foldWidth (m n : ℕ) := area m n + (1+foldRoom m n)
def outAddr (m n : ℕ) (i : Fin (m+1)) := area m n+1+i.val

theorem rowRead_bound (n : ℕ) (i : Fin (m+1)) :
    i.val*(n+1)+(n+1) ≤ area m n := by
  rw [area,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

def rowBit (n : ℕ) (i : Fin (m+1)) (j : Fin (n+1)) : Fin (area m n) :=
  ⟨i.val*(n+1)+j.val,(Nat.add_lt_add_left j.isLt _).trans_le (rowRead_bound n i)⟩

theorem row_field (n : ℕ) (i : Fin (m+1)) :
    i.val*(n+1)+(n+1) ≤ outAddr m n i := (rowRead_bound n i).trans (by unfold outAddr;omega)

theorem row_scratch (n : ℕ) (i : Fin (m+1)) :
    outAddr m n i + 3 + (1+(n+1)) ≤ foldWidth m n := by
  unfold outAddr foldWidth foldRoom
  omega

def resultBit (n : ℕ) (i : Fin (m+1)) : Fin (foldWidth m n) :=
  ⟨outAddr m n i,by have := row_scratch n i; omega⟩

theorem bit_zone (n : ℕ) (i : Fin (m+1)) :
    outAddr m n i ≤ (resultBit n i).val ∧ (resultBit n i).val < outAddr m n i+3 :=
  ⟨le_rfl,by unfold resultBit; dsimp;omega⟩

def checkRow (b : Bool) (m n j : ℕ) : Circuit (foldWidth m n) :=
  probe (row_field n (item m j)) (row_scratch n (item m j))
    (resultBit n (item m j)) (bit_zone n (item m j)) (failure b n)

def checkRows (b : Bool) (m n r : ℕ) := (List.range r).flatMap (checkRow b m n)
def failures (b : Bool) (x : Bits (area m n)) (i : Fin (m+1)) :=
  failed b (x ∘ rowBit n i)

def PartialFold (b : Bool) (x : Bits (area m n)) (r : ℕ) (v : Bits (foldWidth m n)) :=
  (∀ i : Fin (area m n), v (left _ _ i) = x i) ∧
  v (wire (area m n) (foldRoom m n)) = false ∧
  (∀ i : Fin (m+1), i.val < r → v (resultBit n i) = failures b x i) ∧
  ∀ i, area m n+1+r ≤ i.val → v i = false

theorem partial_base (b : Bool) (x : Bits (area m n)) :
    PartialFold b x 0 (join x (zeros (1+foldRoom m n))) :=
  ⟨join_left _ _,join_right _ _ _,fun _ hi => (Nat.not_lt_zero _ hi).elim,
    fun i hi => bank_zero x i (by omega)⟩

theorem partial_step {b : Bool} {r : ℕ} (hr : r < m+1)
    {x : Bits (area m n)} {v : Bits (foldWidth m n)} (h : PartialFold b x r v) :
    ∃ y, run (checkRow b m n r) (ket v) = ket y ∧ PartialFold b x (r+1) y := by
  have hi : (item m r).val = r := min_eq_left (by omega)
  have hj : (resultBit n (item m r)).val = area m n+1+r := by
    change area m n+1+(item m r).val = _
    rw [hi]
  have hv := probe_run (row_field n (item m r)) (row_scratch n (item m r))
    (resultBit n (item m r)) (bit_zone n (item m r)) (failure_sets b n)
    v (x ∘ rowBit n (item m r))
    (fun j i he => (congrArg v (show i = left _ _ (rowBit n (item m r) j) from Fin.ext he)).trans
      (h.1 _))
    (fun i he => h.2.2.2 i (by unfold outAddr at he;omega)) (h.2.2.2 _ hj.ge)
  refine ⟨_,hv,?_,?_,?_,?_⟩
  · intro i
    have hne : left (area m n) (1+foldRoom m n) i ≠ resultBit n (item m r) := by
      intro e
      have hu : i.val = (resultBit n (item m r)).val := congrArg Fin.val e
      omega
    rw [Function.update_of_ne hne]
    exact h.1 i
  · have hne : wire (area m n) (foldRoom m n) ≠ resultBit n (item m r) := by
      intro e
      have hu : area m n = (resultBit n (item m r)).val := congrArg Fin.val e
      omega
    rw [Function.update_of_ne hne]
    exact h.2.1
  · intro i hlt
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt|he
    · have hne : resultBit n i ≠ resultBit n (item m r) := by
        intro e
        have hu : area m n+1+i.val = (resultBit n (item m r)).val := congrArg Fin.val e
        omega
      rw [Function.update_of_ne hne]
      exact h.2.2.1 i hlt
    · rw [show i = item m r from Fin.ext (he.trans hi.symm),Function.update_self]
      rfl
  · intro i hlt
    have hne : i ≠ resultBit n (item m r) := fun e => by subst i;omega
    rw [Function.update_of_ne hne]
    exact h.2.2.2 _ (by omega)

theorem checks_run (b : Bool) (x : Bits (area m n)) {r : ℕ} (hr : r ≤ m+1) :
    ∃ y, run (checkRows b m n r) (ket (join x (zeros (1+foldRoom m n)))) =
      ket y ∧ PartialFold b x r y := by
  induction r with
  | zero => exact ⟨_,rfl,partial_base b x⟩
  | succ r ih =>
    obtain ⟨v,hv,ev⟩ := ih (by omega)
    obtain ⟨y,hy,ey⟩ := partial_step (by omega : r < m+1) ev
    refine ⟨y,?_,ey⟩
    rw [checkRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,
      ← checkRows,hv,hy]

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Digital Precision
section

/-! # One grid precision for all three operations of Algorithm 7.2

The stored label on each oscillator axis has twice as many bits as
the clock. The forward and inverse estimates use the precision of
the physical all-cell circuit, including the rounding of (7.2).
-/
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
open DigitalPulse.Arithmetic HaarFinalParam
variable {K D L c : ℕ} {a A : ℝ}

def clockDepth (a A : ℝ) (L c : ℕ) := digits (A+1) (a + (degree c:ℝ) + 2) L

theorem clock_bounds (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) :
    2 ≤ clockDepth a A L c ∧
    ((2:ℝ)^clockDepth a A L c)⁻¹ ≤
      Real.exp (-(A+1+2+4*(a + (degree c:ℝ) + 2)+2)*L) := by
  let d := a + (degree c:ℝ) + 2
  have hd : 2 ≤ d := by
    unfold d
    linarith [Nat.cast_nonneg (α:=ℝ) (power c), Nat.cast_nonneg (α:=ℝ) (degree c)]
  have hl : (240:ℝ) ≤ L := by exact_mod_cast hL
  have hc := bits_control (A:=A+1) (L:=L) (by linarith) hd (by linarith)
  refine ⟨?_,hc.2.2⟩
  by_contra! h
  have hx : (2:ℝ)^clockDepth a A L c ≤ 2 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : clockDepth a A L c ≤ 1)).trans_eq
      (pow_one _)
  have he : Real.exp (d*L) ≤ 2 := hc.2.1.trans hx
  nlinarith [Real.add_one_le_exp (d*L)]

theorem loss_clock [NeZero g] [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hA : 0 < A) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L)) (hh : h ≤ cap L c) :
    basisLoss (2^(2*clockDepth a A L c)) g r h (duration L c) ≤ Real.exp (-(A*L)) := by
  have ht : h * duration L c ≤ 1 := by
    have hp := (duration_range hL c).1
    calc
      _ ≤ h * (duration L c * (1+8*radius L c^2)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le (by nlinarith [sq_nonneg (radius L c)]))
          (by positivity)
      _ ≤ 1/2 := small_time hL hh
      _ ≤ _ := by norm_num
  have he : (3024:ℝ) ≤ Real.exp L := by
    have hl : (240:ℝ) ≤ L := by exact_mod_cast hL
    rw [show (L:ℝ) = L/2+L/2 by ring,Real.exp_add]
    nlinarith [Real.add_one_le_exp ((L:ℝ)/2)]
  refine (loss_polynomial (g:=g) (r:=r) (clockDepth a A L c) ht).trans ?_
  rw [div_eq_mul_inv]
  refine (mul_le_mul (mul_le_mul he (pow_le_pow_left₀ (by positivity) hs 4)
    (by positivity) (by positivity)) (clock_bounds hL ha hA).2 (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) L,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (degree c)) (Nat.cast_nonneg (α:=ℝ) L)]

theorem common_precision {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q q' : Bool) (hA : 0 < A) :
    let κ := clockDepth a A L c
    let N := 2^(2*κ)
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
    let ms := (univ : Finset (Axis g r)).toList
    let e := fun i => ∑ z, ‖changeDefect (k:=k) (l:=l) N ms q q' (v i z)‖^2
    let f := fun i => ∑ z, ‖inverseDefect (k:=k) (l:=l) N ms q q' (v i z)‖^2
    (Summable e ∧ √(∑' i, e i) ≤ Real.exp (-(A*L))) ∧
      (Summable f ∧ √(∑' i, f i) ≤ 2 * Real.exp (-(A*L))) := by
  obtain ⟨hm,hs,_⟩ := chosen_regime hL ha hD hg hr
  have hc := cut_pos hL c
  let _ : NeZero g := ⟨by intro hz; rw [hz,zero_mul] at hm; omega⟩
  let _ : NeZero r := ⟨by intro hz; rw [hz,mul_zero] at hm; omega⟩
  have hd := (clock_bounds hL ha hA).1
  have h₁ := reference_error (k:=k) (l:=l) (g:=g) (r:=r) (h:=h)
    (clockDepth a A L c) hd (univ : Finset (Axis g r)).toList
    (nodup_toList _) (toList_toFinset _) ((chosen r (chosen_count hg) dual) ∘ p) t
    hk hk' (fun i _ => (chosen_allowed r (chosen_count hg) dual (p i)).phase)
    (duration_range hL c).1.le ht q q' dual dist x hx
  have h₂ := inverse_reference (k:=k) (l:=l) (g:=g) (r:=r) (h:=h)
    (clockDepth a A L c) hd (univ : Finset (Axis g r)).toList
    (nodup_toList _) (toList_toFinset _) ((chosen r (chosen_count hg) dual) ∘ p) t
    hk hk' (fun i _ => (chosen_allowed r (chosen_count hg) dual (p i)).phase)
    (duration_range hL c).1.le ht q q' dual dist x hx
  have hv := loss_clock hL ha hA hs hh
  exact ⟨⟨h₁.1,h₁.2.trans hv⟩,h₂.1,h₂.2.trans (mul_le_mul_of_nonneg_left hv (by norm_num))⟩

end FourierSchur.PulseGrid

end
end
