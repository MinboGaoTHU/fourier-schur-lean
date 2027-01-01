import FourierSchur.MatrixMultiplication.Tables
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.TensorPowers.Rate
import FourierSchur.ExteriorPowers.ExteriorFieldGroupsStandard
import FourierSchur.ExteriorPowers.ExteriorFlowBinary
import FourierSchur.ExteriorPowers.ExteriorFlowFlags
import FourierSchur.TensorPowers.Depth
import FourierSchur.Workspace.Ledger
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Interactions.PriceChecked
import FourierSchur.AlphabetCircuits.FanRequest

-- Main Horner Tree Bound
section

/-! An integer bound on all levels of the reversible recursion. Searching
with one extra pass guarantees an additive rank gap of at least one.
The algorithm pays only the actual m passes. Neither the coefficient
search nor its time constant needs a comparison of real numbers. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
namespace FourierSchur.MainHorner.Tables

variable {v R m n p q : ℕ} {τ : ℝ}

def treeFactor (v p c : ℕ) := (1+c)*v^p

theorem treeFactor_pos (hv : 0 < v) (p c : ℕ) : 0 < treeFactor v p c := by
  unfold treeFactor
  positivity

theorem tree_bound (hv : 2 ≤ v) (hR : v^2 ≤ R) (hm : 0 < m) (hq : 0 < q)
    (hr : (((m+1)*R:ℕ):ℝ) < (v:ℝ)^((p:ℝ)/q)) (ht : (p:ℝ)/q ≤ τ)
    (c : ℕ) (hn : 0 < n) :
    (Rank.arithmetic v (m*R) c (Nat.clog v n):ℝ) ≤
      (treeFactor v p c:ℝ) * (n:ℝ)^τ := by
  let z := (p:ℝ)/q
  have hz : 0 ≤ z := by unfold z; positivity
  have hs : v^2 ≤ m*R := hR.trans (Nat.le_mul_of_pos_left R hm)
  have hr' : ((m*R:ℕ):ℝ) + 1 ≤ (v:ℝ)^z := by
    have h : m*R + 1 ≤ (m+1)*R := by rw [add_mul,one_mul]; nlinarith
    exact (by exact_mod_cast h : ((m*R:ℕ):ℝ) + 1 ≤ (((m+1)*R:ℕ):ℝ)).trans hr.le
  have hg : 1 ≤ (v:ℝ)^z - ↑(m*R:ℕ) := by linarith only [hr']
  have hg' : ((m*R:ℕ):ℝ) < (v:ℝ)^z := by linarith only [hr']
  have hf : 1 + (c:ℝ) / ((v:ℝ)^z - ↑(m*R:ℕ)) ≤ 1 + (c:ℝ) :=
    add_le_add le_rfl (div_le_self (by positivity) hg)
  have hp : (v:ℝ)^Nat.clog v n ≤ (v:ℝ)*n := by exact_mod_cast (Rank.padding hv hn).2
  have hp' : ((v:ℝ)^z)^Nat.clog v n ≤ (v:ℝ)^z * (n:ℝ)^z := by
    rw [Real.rpow_pow_comm (Nat.cast_nonneg _),
      ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) hp hz
  have hv' : (v:ℝ)^z ≤ (v:ℝ)^p := by
    rw [← Real.rpow_natCast]
    have h : (1:ℝ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
    exact Real.rpow_le_rpow_of_exponent_le h
      (div_le_self (by positivity) (by exact_mod_cast hq : (1:ℝ) ≤ q))
  have hn' : (n:ℝ)^z ≤ (n:ℝ)^τ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ht
  refine (Rank.geometric_bound hs hg' c _).trans ?_
  simp only [treeFactor,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,mul_assoc]
  rw [Nat.cast_mul] at hf
  exact mul_le_mul hf (hp'.trans (mul_le_mul hv' hn' (by positivity) (by positivity)))
    (by positivity) (by positivity)

theorem searched_tree (hm : 0 < m) (hq : 0 < q)
    (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) (c : ℕ) (hn : 0 < n) :
    let x := forPasses (m+1) p q hq hp
    (Rank.arithmetic x.1 (m*x.2.1) c (Nat.clog x.1 n):ℝ) ≤
      (treeFactor x.1 p c:ℝ) * (n:ℝ)^τ := by
  have h := passes_spec (m+1) hq hp
  exact tree_bound h.1.1 h.1.2.1 hm hq (passes_rate (m+1) hq le_rfl h) ht c hn

theorem two_pass_program {k : ℕ} (hk : 0 < k) :
    let x := forPasses 3 (9*k+1) (4*k) (by positivity) (exponent_gt hk)
    let v := x.1
    let R := x.2.1
    2 ≤ v ∧ v^2 ≤ R ∧ 0 < x.2.2.1 ∧
      Rank.ZIdentity x.2.2.1 (table x.2.2.2.1) (table x.2.2.2.2.1) (table x.2.2.2.2.2) ∧
      ∀ c n, 0 < n → (Rank.arithmetic v (2*R) c (Nat.clog v n):ℝ) ≤
        (treeFactor v (9*k+1) c:ℝ) * (n:ℝ)^exponent k := by
  have hq : 0 < 4*k := by positivity
  have aux (x : Candidate) (h : FitsPasses 3 (9*k+1) (4*k) x) :
      let v := x.1
      let R := x.2.1
      2 ≤ v ∧ v^2 ≤ R ∧ 0 < x.2.2.1 ∧
        Rank.ZIdentity x.2.2.1 (table x.2.2.2.1) (table x.2.2.2.2.1) (table x.2.2.2.2.2) ∧
        ∀ c n, 0 < n → (Rank.arithmetic v (2*R) c (Nat.clog v n):ℝ) ≤
          (treeFactor v (9*k+1) c:ℝ) * (n:ℝ)^exponent k := by
    intro v R
    have hs := h.1
    exact ⟨hs.1,hs.2.1,hs.2.2.1,(certified_iff _ _ _ _).mp hs.2.2.2.2,
      fun c _ hn => tree_bound (m:=2) hs.1 hs.2.1 (by decide) hq
        (passes_rate 3 hq le_rfl h) le_rfl c hn⟩
  exact aux _ (passes_spec 3 hq (exponent_gt hk))

end FourierSchur.MainHorner.Tables

end

-- Main Install Coin
section

/-! Two clean binary wires halve the success amplitude in both
directions. The rejected part is kept in the operator norm. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model
open NandCompiler (ket zeros join left right join_left join_right)
open Control (flat split_pack)
open GridFlagAux (turn pack_turn)
open BinaryQFT (transform run_at)
open FlagFourier (coeff inverse_zero)
open DiscreteGaussianMain (draw spread)
open scoped Classical
variable {n : ℕ} {ι : Type} [Fintype ι] {P Q : Bits n → Bool} {U : UnitaryOn n}
  {X Y : ι → Space n} {a : ι → ℝ} {δ : ℝ}

def further (P : Bits n → Bool) (x : Bits (n+2)) :=
  P (x ∘ left n 2) && decide (x ∘ right n 2 = zeros 2)

theorem next_join (P : Bits n → Bool) (x : Bits n) (z : Bits 2) :
    further P (join x z) = (P x && decide (z = zeros 2)) := by
  have hl : join x z ∘ left n 2 = x := funext (join_left _ _)
  have hr : join x z ∘ right n 2 = z := funext (join_right _ _)
  rw [further,hl,hr]

def zeroSlice (x : Space (n+2)) := split (flat n 2) x (zeros 2)

theorem padded (P : Bits n → Bool) (x : Space (n+2)) :
    projection (further P) x = clean n 2 (projection P (zeroSlice x)) := by
  apply PiLp.ext
  intro z
  obtain ⟨i,j,rfl⟩ := UniformDigitCoin.join_surj (n:=n) (a:=2) z
  rw [projection_apply,next_join]
  change _ = split (flat n 2) (clean n 2 _) j i
  change _ = split finSumFinEquiv (clean n 2 _) j i
  rw [clean_block]
  by_cases h : j = zeros 2
  · subst j
    rw [if_pos (show zeros 2 = (fun _ => false) by rfl),projection_apply]
    simp only [decide_true,Bool.and_true]
    rfl
  · have hh : j ≠ (fun _ => false) := h
    simp [h,hh]

theorem zeroSlice_clean (x : Space n) : zeroSlice (clean n 2 x) = x := by
  unfold zeroSlice flat
  rw [clean_block,if_pos (show zeros 2 = (fun _ => false) by rfl)]

theorem coin_coeff : coeff 2 = (2:ℂ)⁻¹ := by
  unfold coeff
  rw [show (Real.sqrt 2:ℂ)^2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem draw_slice (x : Space n) :
    zeroSlice (run (draw n 2) (clean n 2 x)) = (2:ℂ)⁻¹ • x := by
  apply PiLp.ext
  intro i
  change run (draw n 2) (clean n 2 x) (join i (zeros 2)) = _
  rw [spread,coin_coeff,PiLp.smul_apply,smul_eq_mul]

theorem draw_inverse (n : ℕ) : dagger (draw n 2) = SchurControl.carry n (dagger (transform 2)) := by
  simp only [draw,SchurControl.carry,Control.place,dagger,← List.map_reverse,List.map_map]
  rfl

theorem inverse_slice (v : Space n) :
    zeroSlice ((run (draw n 2)).symm (clean n 2 v)) = (2:ℂ)⁻¹ • v := by
  rw [← run_dagger,draw_inverse]
  apply PiLp.ext
  intro x
  rw [zeroSlice,split_pack,← pack_turn,← split_pack,SchurControl.carry,Control.place_run,run_at]
  have cs (i : Bits 2) : split (flat n 2) (clean n 2 v) i = if i = zeros 2 then v else 0 :=
    clean_block v i
  simp only [split_pack (turn _),pack_turn,← split_pack (flat _ _),cs]
  rw [Finset.sum_eq_single (zeros 2)]
  · rw [inverse_zero,if_pos rfl,coin_coeff,PiLp.smul_apply,smul_eq_mul]
  · intro i _ hi
    rw [if_neg hi,PiLp.zero_apply,mul_zero]
  · simp

def diluted (U : UnitaryOn n) : UnitaryOn (n+2) :=
  (extend (flat n 2) U).trans (run (draw n 2))

theorem diluted_front (P : Bits n → Bool) (U : UnitaryOn n) (x : Space n) :
    projection (further P) (diluted U (clean n 2 x)) =
      clean n 2 ((2:ℂ)⁻¹ • projection P (U x)) := by
  rw [padded,diluted,LinearIsometryEquiv.trans_apply]
  have h : extend (flat n 2) U (clean n 2 x) = clean n 2 (U x) := extend_clean U x
  rw [h,draw_slice,map_smul]

theorem diluted_back (P : Bits n → Bool) (U : UnitaryOn n) (x : Space n) :
    projection (further P) ((diluted U).symm (clean n 2 x)) =
      clean n 2 ((2:ℂ)⁻¹ • projection P (U.symm x)) := by
  rw [padded,diluted,LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.trans_apply,← extend_symm]
  have h (y : Space (n+2)) : zeroSlice (extend (flat n 2) U.symm y) = U.symm (zeroSlice y) :=
    extend_block _ _ _ _
  rw [h,inverse_slice,map_smul,map_smul]

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Iterate
section

/-! Recursive amplification with two extra physical wires at each level.
Each ideal predicate phase can be delegated to a shared workspace since
the compiled test and its inverse both restore that workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model SmallReflection
open scoped Classical
variable {n : ℕ} {ι : Type} [Fintype ι] {P Q : Bits n → Bool} {U : UnitaryOn n}
  {X Y : ι → Space n} {a : ι → ℝ} {δ : ℝ}

def cleanPair (X : ι → Space n) (i : ι) := clean n 2 (X i)

theorem wave_cleanPair (X : ι → Space n) (t : ι → ℂ) :
    wave (cleanPair X) t = clean n 2 (wave X t) := by
  simp only [wave,cleanPair,map_sum,map_smul]

theorem wave_half (a : ι → ℝ) (X : ι → Space n) (t : ι → ℂ) :
    wave X (band (fun i => a i/2) t) = (2:ℂ)⁻¹ • wave X (band a t) := by
  simp only [wave,band,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  push_cast
  exact congrArg (fun z : ℂ => z • X i) (by ring)

theorem half_norm {x y : Space n} {b : ℝ} (h : ‖x-y‖ ≤ b) :
    ‖clean n 2 ((2:ℂ)⁻¹ • x)-clean n 2 ((2:ℂ)⁻¹ • y)‖ ≤ b := by
  rw [← map_sub,LinearIsometry.norm_map,← smul_sub,norm_smul,norm_inv,Complex.norm_ofNat]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (2:ℝ)⁻¹ ≤ 1)).trans h

theorem Sector.dilute (h : Sector P Q U X Y a δ) :
    Sector (further P) (further Q) (diluted U) (cleanPair X) (cleanPair Y)
      (fun i => a i/2) δ := by
  refine ⟨?_,?_,?_,h.nonneg,?_,?_⟩
  · intro t
    rw [wave_cleanPair,padded,zeroSlice_clean,h.source]
  · intro t
    rw [wave_cleanPair,padded,zeroSlice_clean,h.target]
  · intro i
    obtain ⟨h₀,h₁⟩ := h.interval i
    constructor <;> linarith
  · intro t
    rw [wave_cleanPair,wave_cleanPair,diluted_front,wave_half]
    exact half_norm (h.forward t)
  · intro t
    rw [wave_cleanPair,wave_cleanPair,diluted_back,wave_half]
    exact half_norm (h.reverse t)

def more (P Q : Bits n → Bool) (U : UnitaryOn n) :=
  walk (further P) (further Q) (diluted U)

theorem Sector.one_more (h : Sector P Q U X Y a δ) :
    Sector (further P) (further Q) (more P Q U) (cleanPair X) (cleanPair Y)
      (fun i => boost (a i)) (15*δ) :=
  h.dilute.round h.interval

def width (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ) n (fun _ u => u + 2)

theorem width_at_succ (n j : ℕ) : width n (j+1) = width n j + 2 := rfl

theorem width_eq (n j : ℕ) : width n j = n+2*j := by
  induction j with
  | zero => simp [width]
  | succ j ih => rw [width_at_succ,ih]; omega

def active (P : Bits n → Bool) : (j : ℕ) → Bits (width n j) → Bool
  := Nat.rec (motive:=fun j => Bits (width n j) → Bool) P (fun _ prev => further prev)

def cleanList (X : ι → Space n) : (j : ℕ) → ι → Space (width n j)
  := Nat.rec (motive:=fun j => ι → Space (width n j)) X (fun _ prev => cleanPair prev)

def evolved (P Q : Bits n → Bool) (U : UnitaryOn n) : (j : ℕ) → UnitaryOn (width n j)
  := Nat.rec (motive:=fun j => UnitaryOn (width n j)) U
    (fun j prev => more (active P j) (active Q j) prev)

theorem Sector.powers (h : Sector P Q U X Y a δ) (j : ℕ) :
    Sector (active P j) (active Q j) (evolved P Q U j)
      (cleanList X j) (cleanList Y j) (fun i => gain (a i) j) (15^j*δ) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact h
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact ih.one_more

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Converge
section

/-! The rejection amplitude is measured in the full Hilbert space.
The estimate is uniform over coherent superpositions of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 281000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model
open scoped Classical InnerProductSpace
variable {n : ℕ} {ι : Type} [Fintype ι] {P Q : Bits n → Bool} {U : UnitaryOn n}
  {X Y : ι → Space n} {a : ι → ℝ} {δ ε : ℝ}

theorem rejection {x y : Space n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : projection Q y = y) (he : ‖projection Q x - y‖ ≤ ε) :
    ‖x-y‖^2 ≤ 2*ε := by
  have ho : ⟪projection Q x,y⟫_ℂ = ⟪x,y⟫_ℂ := by rw [projection_left,hf]
  have h := (Complex.re_le_norm ⟪y-projection Q x,y⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  rw [inner_sub_left,ho,Complex.sub_re,inner_self_eq_norm_sq_to_K,
    hy,RCLike.ofReal_one,one_pow,Complex.one_re,norm_sub_rev,mul_one] at h
  rw [norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,hx,hy]
  linarith

theorem difference (Y : ι → Space n) (a : ι → ℝ) (t : ι → ℂ) :
    wave Y t - wave Y (band a t) = wave Y (band (fun i => 1-a i) t) := by
  simp only [wave,band,← Finset.sum_sub_distrib,← sub_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun z : ℂ => z • Y i) (by push_cast; ring)

theorem size_bound (he : 0 ≤ ε) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ ε) (t : ι → ℂ) :
    size (band a t) ≤ ε * size t := by
  unfold size
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖(a i:ℂ)*t i‖^2 ≤ ε^2 * ‖t i‖^2
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha i).1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i).1 (ha i).2 _) (sq_nonneg _)

theorem clean_norm (X : ι → Space n) (j : ℕ) (t : ι → ℂ) :
    ‖wave (cleanList X j) t‖ = ‖wave X t‖ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ‖wave (cleanPair (cleanList X j)) t‖ = ‖wave X t‖
    rw [wave_cleanPair,LinearIsometry.norm_map,ih]

theorem add_errors {x y z : Space n} (h : ‖x-y‖ ≤ ε) (g : ‖y-z‖ ≤ δ) :
    ‖x-z‖ ≤ ε+δ := by
  have ht := (norm_add_le (x-y) (y-z)).trans (add_le_add h g)
  rw [sub_add_sub_cancel] at ht
  exact ht

attribute [local irreducible] rounds evolved cleanList gain width
theorem Sector.converge (h : Sector P Q U X Y a δ) (ha : ∀ i, 15/16 ≤ a i)
    (hx : ∀ t, ‖wave X t‖ = size t) (hy : ∀ t, ‖wave Y t‖ = size t)
    (p : ℕ) {t : ι → ℂ} (ht : size t = 1) :
    ‖evolved P Q U (rounds p) (wave (cleanList X (rounds p)) t) -
        wave (cleanList Y (rounds p)) t‖^2 ≤
      2*(15^rounds p * δ) + ((2:ℝ)^p)⁻¹ ^ 2 := by
  let j := rounds p
  let e := ((2:ℝ)^p)⁻¹ ^ 2 / 2
  let b := fun i => gain (a i) j
  have g := h.powers j
  have hb : ∀ i, 0 ≤ 1-b i ∧ 1-b i ≤ e := by
    intro i
    refine ⟨sub_nonneg.mpr (g.interval i).2,?_⟩
    change 1-gain (a i) (rounds p) ≤ ((2:ℝ)^p)⁻¹ ^ 2 / 2
    linarith [precision (ha i) (h.interval i).2 p]
  have he : ‖wave (cleanList Y j) (band b t) - wave (cleanList Y j) t‖ ≤ e := by
    rw [norm_sub_rev,difference,clean_norm,hy]
    exact (size_bound (by unfold e; positivity) hb t).trans_eq (by rw [ht,mul_one])
  have hg := g.forward t
  rw [ht,mul_one] at hg
  have ht' := add_errors hg he
  refine (rejection ?_ ?_ (g.target t) ht').trans_eq ?_
  · rw [LinearIsometryEquiv.norm_map,clean_norm,hx,ht]
  · rw [clean_norm,hy,ht]
  · unfold e j
    ring

end FourierSchur.MainInstall.Hook

end
end

-- Exterior Sparse Growth
section

/-! A full group sweep, or any prefix of the sweep, can add at most
one occupied group per letter. This is proved for the exponential
itself, with both the defining and dual data representations. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open ExteriorHaar (Register W localData localField standardData standardHamilton)
open ExteriorPulse (Row)
open WordCasimir (vec E)
open ExteriorFlow (phase Choice)
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l K : ℕ} {x : W k l (2^p) 1} {w : Bool}

theorem field_zero (hx : x ∈ quiet k l p m w)
    {a : Fin (2^p)} (q : Bool) (i j : Row 1) (z : Register (2^p) 1)
    (u : Digits p k) (v : Digits p l)
    (ha : a ∈ visit w u v) (hz : ¬ Small m (visit w u v) z) :
    (localField k l 1 q a i j x z).val (u,v) = 0 := by
  let s : ExteriorPulse.Slot (Bool × Fin (2^p)) 1 := (((q,a),0),0)
  have hstep : localField k l 1 q a i j x z =
      if i = z.2 s then x (z.1,Function.update z.2 s j) else 0 := by
    simp only [localField,ExteriorHaar.sectorUnits,ExteriorPulse.unit,Fintype.sum_unique]
    change ExteriorHaar.fibersAux _ (ExteriorPulse.site Unit s i j) x z = _
    rw [ExteriorHaar.fibersAux_apply,ExteriorHaar.pair_apply]
    have h (y : Register (2^p) 1) :
        Fock.act (ExteriorPulse.site Unit s i j) (Fock.basis y) z =
        star (Fock.act (ExteriorPulse.site Unit s j i) (Fock.basis z) y) := by
      rw [← Fock.act_star,ExteriorPulse.site_star]
    obtain ⟨z₁,z₂⟩ := z
    simp only [h,ExteriorPulse.site_basis]
    split <;> simp [Fock.basis,Finsupp.single_apply,ite_smul]
  rw [hstep]
  split
  · exact hx _ u v (fun h => hz (small_restore (z:=z) ha q j h))
  rfl

theorem coupled (hx : x ∈ quiet k l p m w) (q : Bool) (a : Fin (2^p))
    (i j i' j' : Row 1) :
    localData (standardData k l (2^p) 1 false w) a i j
      (localField k l 1 q a i' j' x) ∈ quiet k l p m w := by
  let y := localField k l 1 q a i' j' x
  intro z u v hz
  rw [localData,standardData,ExteriorHaar.onData_apply]
  cases w
  · change vec k _ (E k (mark a i) (mark a j) (HaarPair.first v (y z).val)) u = 0
    rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [SiteRestriction.site_coeff,HaarPair.read_first]
    split
    · rename_i h
      apply field_zero hx q i' j' z (Function.update u t (mark a j)) v
      · change a ∈ sites (Function.update u t (mark a j))
        rw [sites_edit h]
        exact sites_mem h
      · change ¬ Small m (sites (Function.update u t (mark a j))) z
        rw [sites_edit h]
        exact hz
    rfl
  · change vec l _ (E l (mark a i) (mark a j) (HaarPair.second u (y z).val)) v = 0
    rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [SiteRestriction.site_coeff,HaarPair.read_second]
    split
    · rename_i h
      apply field_zero hx q i' j' z u (Function.update v t (mark a j))
      · change a ∈ sites (Function.update v t (mark a j))
        rw [sites_edit h]
        exact sites_mem h
      · change ¬ Small m (sites (Function.update v t (mark a j))) z
        rw [sites_edit h]
        exact hz
    rfl

theorem generator_mem (hx : x ∈ quiet k l p m w) (d q : Bool) (a : Fin (2^p)) :
    standardHamilton k l 1 d w q a x ∈ quiet k l p m w := by
  rw [ExteriorHaar.standard_form]
  split
  · change ((-((1:ℕ):ℂ)⁻¹) • Collective.contractSum
      (localData (standardData k l (2^p) 1 false w) a) (localField k l 1 q a)) x ∈ _
    simp only [LinearMap.smul_apply,Collective.contractSum,LinearMap.sum_apply,
      Module.End.mul_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.sum_mem _ fun j _ => coupled hx q a j i j i)
  · change (((1:ℕ):ℂ)⁻¹ • Collective.swapSum
      (localData (standardData k l (2^p) 1 false w) a) (localField k l 1 q a)) x ∈ _
    simp only [LinearMap.smul_apply,Collective.swapSum,LinearMap.sum_apply,
      Module.End.mul_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.sum_mem _ fun j _ => coupled hx q a j i i j)

theorem phase_invariant {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (S : Submodule ℂ E)
    (H : E →L[ℂ] E) (hH : ∀ {y}, y ∈ S → H y ∈ S) (t : ℝ) {x : E} (hx : x ∈ S) :
    phase H t x ∈ S := by
  let P := S.subtypeL
  let z : ℂ := t * Complex.I
  let B : S →L[ℂ] S :=
    (H.toLinearMap.restrict (p:=S) (fun _ h => hH h)).toContinuousLinearMap
  have he (v : S) : (z • H) (P v) = P ((z • B) v) := by
    rw [_root_.smul_apply,_root_.smul_apply,map_smul]
    rfl
  have h := OriginalAlphabet.exp_intertwine P _ _ he (⟨x,hx⟩ : S)
  change NormedSpace.exp (z • H) (P (⟨x,hx⟩ : S)) ∈ S
  rw [h]
  exact (fun y : S => show P y ∈ S from y.property) _

attribute [local irreducible] ExteriorFlow.phase ExteriorHaar.standardHamilton ExteriorFlow.install quiet

theorem local_mem (hx : x ∈ quiet k l p m w) (d q : Bool) (a : Fin (2^p)) (t : ℝ) :
    phase (standardHamilton (g:=2^p) k l 1 d w q a) t x ∈ quiet k l p m w := by
  exact phase_invariant (E:=W k l (2^p) 1) (quiet k l p m w)
    (standardHamilton (g:=2^p) k l 1 d w q a) (fun hy => generator_mem hy d q a) t hx

theorem sweep_mem (d : Bool) (v : Choice) (L : List (Fin (2^p))) (t : ℝ)
    (hx : x ∈ quiet k l p m v.1) :
    ExteriorHaar.rawGroups k l 1 d v L t x ∈ quiet k l p m v.1 := by
  induction L with
  | nil => exact hx
  | cons a L ih => exact local_mem ih d v.2.1 a (-t)

theorem Supported.route {x : W k l (2^p) 1} (hx : Supported m x)
    (P : HaarPulse.Pulse (2^p) 1) : Supported m (ExteriorHaar.route k l P x) := by
  intro z hz
  rw [ExteriorHaar.route_at,hx z hz,map_zero]

theorem Supported.unroute {x : W k l (2^p) 1} (hx : Supported m x)
    (P : HaarPulse.Pulse (2^p) 1) : Supported m (ExteriorHaar.unroute k l P x) := by
  intro z hz
  rw [ExteriorHaar.unroute_at,hx z hz,map_zero]

theorem Supported.sweep (hx : Supported m x) (hk : k ≤ K) (hl : l ≤ K)
    (d : Bool) (v : Choice) (L : List (Fin (2^p))) (t : ℝ) :
    Supported (m+K) (ExteriorHaar.rawGroups k l 1 d v L t x) :=
  quiet_supported (sweep_mem d v L t (hx.quiet_mem _)) hk hl

attribute [local irreducible] Supported ExteriorHaar.route ExteriorHaar.unroute
theorem Supported.pulse (hx : Supported m x) (hk : k ≤ K) (hl : l ≤ K)
    (hg : ∃ b : ℕ, 2^p = 2^b) (d : Bool) (v : Choice) (t : ℝ) :
    Supported (m+K) (phase (ExteriorFlow.install (g:=2^p) k l 1 hg d v).hamilton (-t) x) := by
  let L := (Finset.univ : Finset (Fin (2^p))).toList
  have h := ExteriorHaar.concrete_phase hg d v L (Finset.nodup_toList _)
    (fun i => Finset.mem_toList.mpr (Finset.mem_univ i)) t x
  dsimp only at h
  rw [← h]
  exact ((hx.route _).sweep hk hl d v L t).unroute _

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Guard
section

/-! Sparse storage on the actual retained trajectory. The length
and width tests are spectral cuts of operators on the data alone.
Their projectors therefore leave the support bound unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open ExteriorHaar (Register W)
open ExteriorFlow (Choice install install_data phase actual_generator)
open HaarLoops (States Alphabet)
open scoped Classical Matrix
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l K : ℕ} {x : W k l (2^p) 1}

def restrictRows (k l p m : ℕ) : Module.End ℂ (W k l (2^p) 1) where
  toFun v := WithLp.toLp 2 (fun z => if Fits m z then v z else 0)
  map_add' v w := by
    apply PiLp.ext
    intro z
    change (if Fits m z then v z + w z else 0) =
      (if Fits m z then v z else 0) + (if Fits m z then w z else 0)
    split <;> simp
  map_smul' c v := by
    apply PiLp.ext
    intro z
    change (if Fits m z then c • v z else 0) = c • (if Fits m z then v z else 0)
    split <;> simp

theorem restrictRows_apply (x : W k l (2^p) 1) (z : Register (2^p) 1) :
    restrictRows k l p m x z = if Fits m z then x z else 0 := rfl

theorem supported_iff : Supported m x ↔ restrictRows k l p m x = x := by
  constructor
  · intro hx
    apply PiLp.ext
    intro z
    rw [restrictRows_apply]
    split
    · rfl
    exact (hx z ‹¬ Fits m z›).symm
  intro hx z hz
  exact (congrArg (fun u : W k l (2^p) 1 => u z) hx).symm.trans (if_neg hz)

theorem Supported.mono (hx : Supported m x) {n : ℕ} (hn : m ≤ n) : Supported n x :=
  fun z hz => hx z fun h => hz fun side => (h side).trans hn

theorem Supported.sub {y : W k l (2^p) 1} (hx : Supported m x) (hy : Supported m y) :
    Supported m (x - y) := by
  intro z hz
  change x z - y z = 0
  rw [hx z hz,hy z hz,sub_zero]

theorem Supported.bad (hx : Supported m x) (hg : ∃ b : ℕ, 2^p = 2^b)
    (d : Bool) (v : Choice) (L b : ℕ) (M : ℝ) :
    Supported m ((install k l 1 hg d v).bad (install_data v d) L b M x) := by
  let P := install k l 1 hg d v
  let T := restrictRows k l p m
  have hc (i j : Alphabet (2^p) 1) : Commute (P.A i j) T := by
    change P.A i j * T = T * P.A i j
    apply LinearMap.ext
    intro y
    apply PiLp.ext
    intro z
    change ExteriorHaar.movedData k l d v.1 (ExteriorFlow.mix 1 hg v) i j (T y) z =
      T (ExteriorHaar.movedData k l d v.1 (ExteriorFlow.mix 1 hg v) i j y) z
    simp only [T,ExteriorHaar.movedData,ExteriorHaar.onData_apply,restrictRows_apply]
    split <;> simp
  rw [supported_iff,← Module.End.mul_apply,← (P.bad_independent (install_data v d) L b M T hc).eq,
    Module.End.mul_apply]
  exact congrArg (P.bad (install_data v d) L b M) (supported_iff.mp hx)

theorem Supported.generator (hx : Supported m x) (hk : k ≤ K) (hl : l ≤ K)
    (d : Bool) (v : Choice) (t : ℝ) :
    Supported (m+K) (phase (ExteriorFlow.generator k l (2^p) 1 d v) (-t) x) := by
  rw [← actual_generator k l 1 (g:=2^p) ⟨p,rfl⟩]
  exact hx.pulse hk hl _ _ _ _

theorem trajectory_supported (hk : k ≤ K) (hl : l ≤ K)
    (d : Bool) (D : Haar.Design (2^p*1)) (v : ℕ → Choice) (t : ℕ → ℝ)
    (h : ℕ) (ψ : States k l (2^p) 1) (z : Fin D.n) :
    Supported (h*K) (ExteriorFlow.trajectory d D v t h ψ z) := by
  induction h with
  | zero =>
    rw [ExteriorFlow.trajectory_zero]
    exact view_supported _ _
  | succ h ih =>
    rw [Nat.succ_mul,ExteriorFlow.trajectory_succ,ExteriorFlow.pulse_signed]
    exact ih.generator hk hl _ _ _

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Skip
section

/-! On each output coefficient the full routed exponential equals
the product over exactly the distinct requested groups. This holds
before imposing any support or width promise, even when the two data
words and exterior banks are entangled. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open ExteriorHaar (Register W localData localField standardData standardHamilton rawGroups route routing)
open ExteriorPulse (Row)
open ExteriorFlow (phase install Choice)
open WordCasimir (vec E)
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l : ℕ} {w : Bool} {u : Digits p k} {v : Digits p l} {a : Fin (2^p)}

def coefficient (z : Register (2^p) 1) (u : Digits p k) (v : Digits p l) :
    W k l (2^p) 1 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x => (x z).val (u,v)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : W k l (2^p) 1 →ₗ[ℂ] ℂ)

theorem data_absent (ha : a ∉ visit w u v) (z : Register (2^p) 1)
    (i j : Row 1) (x : W k l (2^p) 1) :
    coefficient z u v (localData (standardData k l (2^p) 1 false w) a i j x) = 0 := by
  change (localData (standardData k l (2^p) 1 false w) a i j x z).val (u,v) = 0
  rw [localData,standardData,ExteriorHaar.onData_apply]
  cases w
  · change vec k _ (E k (mark a i) (mark a j) (HaarPair.first v (x z).val)) u = 0
    rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [SiteRestriction.site_coeff,if_neg (fun h => ha (sites_mem h))]
  · change vec l _ (E l (mark a i) (mark a j) (HaarPair.second u (x z).val)) v = 0
    rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [SiteRestriction.site_coeff,if_neg (fun h => ha (sites_mem h))]

theorem term_absent (ha : a ∉ visit w u v) (z : Register (2^p) 1) (d q : Bool)
    (x : W k l (2^p) 1) :
    coefficient z u v (standardHamilton k l 1 d w q a x) = 0 := by
  rw [ExteriorHaar.standard_form]
  split
  · change coefficient z u v (((-((1:ℕ):ℂ)⁻¹) • Collective.contractSum
      (localData (standardData k l (2^p) 1 false w) a) (localField k l 1 q a)) x) = 0
    simp only [LinearMap.smul_apply,Collective.contractSum,LinearMap.sum_apply,
      Module.End.mul_apply,map_sum,map_smul,data_absent ha,Finset.sum_const_zero,smul_zero]
  · change coefficient z u v (((((1:ℕ):ℂ)⁻¹) • Collective.swapSum
      (localData (standardData k l (2^p) 1 false w) a) (localField k l 1 q a)) x) = 0
    simp only [LinearMap.smul_apply,Collective.swapSum,LinearMap.sum_apply,
      Module.End.mul_apply,map_sum,map_smul,data_absent ha,Finset.sum_const_zero,smul_zero]

theorem inactive_phase {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (P : E →L[ℂ] ℂ) (H : E →L[ℂ] E)
    (h : ∀ y, P (H y) = 0) (t : ℝ) (x : E) : P (phase H t x) = P x := by
  have hh (y : E) : (0 : ℂ →L[ℂ] ℂ) (P y) = P (((t * Complex.I : ℂ) • H) y) := by
    rw [_root_.smul_apply,map_smul,h,smul_zero]
    rfl
  have he := OriginalAlphabet.exp_intertwine P _ _ hh x
  rw [NormedSpace.exp_zero] at he
  exact he.symm

attribute [local irreducible] ExteriorFlow.phase ExteriorHaar.standardHamilton coefficient
theorem step_absent (ha : a ∉ visit w u v) (z : Register (2^p) 1) (d q : Bool)
    (t : ℝ) (x : W k l (2^p) 1) :
    coefficient z u v (phase (standardHamilton k l 1 d w q a) t x) = coefficient z u v x := by
  exact inactive_phase (E:=W k l (2^p) 1) (coefficient z u v)
    (standardHamilton (g:=2^p) k l 1 d w q a) (fun y => term_absent ha z d q y) t x

theorem skip_absent (z : Register (2^p) 1) (d : Bool) (c : Choice)
    (t : ℝ) (x : W k l (2^p) 1) (G L : List (Fin (2^p)))
    (hG : ∀ a ∈ G, a ∉ visit c.1 u v) :
    coefficient z u v (rawGroups k l 1 d c (G ++ L) t x) =
      coefficient z u v (rawGroups k l 1 d c L t x) := by
  induction G with
  | nil => rfl
  | cons a G ih =>
    have ha := hG a List.mem_cons_self
    change coefficient z u v (phase (standardHamilton k l 1 d c.1 c.2.1 a) (-t)
      (rawGroups k l 1 d c (G ++ L) t x)) = _
    rw [step_absent ha,ih (fun i hi => hG i (List.mem_cons_of_mem a hi))]

attribute [local irreducible] ExteriorFlow.install ExteriorHaar.route ExteriorHaar.routing
theorem only_requested (z : Register (2^p) 1) (hg : ∃ n : ℕ, 2^p = 2^n)
    (d : Bool) (c : Choice) (t : ℝ) (x : W k l (2^p) 1)
    (L : List (Fin (2^p))) (hL : L.Nodup) (hm : ∀ a, a ∈ L ↔ a ∈ visit c.1 u v) :
    let R := route k l (routing 1 hg d c)
    (R (phase (install (g:=2^p) k l 1 hg d c).hamilton (-t) x) z).val (u,v) =
      (rawGroups k l 1 d c L t (R x) z).val (u,v) := by
  intro R
  let G := (visit c.1 u v)ᶜ.toList
  have hG (a) : a ∈ G ↔ a ∉ visit c.1 u v := by simp [G]
  have hn : (G ++ L).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _,hL,?_⟩
    intro a ha b hb hab
    subst b
    exact (hG a).mp ha ((hm a).mp hb)
  have hf (a : Fin (2^p)) : a ∈ G ++ L := by
    rw [List.mem_append,hG,hm]
    exact or_iff_not_imp_left.mpr not_not.mp
  have he := ExteriorHaar.concrete_phase hg d c (G ++ L) hn hf t x
  dsimp only at he
  unfold R
  rw [← he,ExteriorHaar.route_unroute]
  have heq := skip_absent (u:=u) (v:=v) z d c t (R x) G L (fun a ha => (hG a).mp ha)
  unfold coefficient at heq
  exact heq

theorem sorted_phase (z : Register (2^p) 1) (hg : ∃ n : ℕ, 2^p = 2^n)
    (d : Bool) (c : Choice) (t : ℝ) (x : W k l (2^p) 1)
    (u : Digits p k) (v : Digits p l) :
    let R := route k l (routing 1 hg d c)
    let L := ((visit c.1 u v).sort (· ≤ ·)).reverse
    (R (phase (install (g:=2^p) k l 1 hg d c).hamilton (-t) x) z).val (u,v) =
      (rawGroups k l 1 d c L t (R x) z).val (u,v) := by
  intro R L
  exact only_requested z hg d c t x L (List.nodup_reverse.mpr ((visit c.1 u v).sort_nodup (· ≤ ·)))
    (fun a => by simp [L])

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Program
section

/-! Every seed and every physical program prefix uses at most i*K
non-vacuum entries per bank after i pulses. Projecting to the safe
input at the next step does not increase this number. -/
set_option autoImplicit false
set_option maxHeartbeats 303000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open ExteriorHaar (Register W route routing rawGroups)
open ExteriorFlow (Choice install install_data generator phase)
open ExteriorFlow.Program (Total grid ready orders intervals choice evolve_entry)
open HaarLoops (States)
open HaarDynamics (PulseChoice)
open scoped Classical Matrix
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l K n : ℕ}

theorem evolve_supported (hk : k ≤ K) (hl : l ≤ K) (hg : ∃ b : ℕ, 2^p = 2^b)
    (d : Bool) (D : Haar.Design (2^p*1)) (ψ : States k l (2^p) 1)
    (q : PulseChoice) (w : Pulse.Word PulseChoice) (u : ℝ) (z : Fin D.n) :
    Supported (w.length*K)
      (Duhamel.evolve (E:=Total k l (2^p) 1 D.n) (grid k l 1 D.n hg d) w u (ready d D ψ) z) := by
  rw [evolve_entry hg d q]
  exact trajectory_supported hk hl d D (orders q (Pulse.reverseWord w))
    (intervals q (Pulse.reverseWord w) u) w.length ψ z

attribute [local irreducible] Supported ExteriorFlow.install ExteriorFlow.phase
theorem guard_supported {x : W k l (2^p) 1} (hx : Supported m x)
    (hg : ∃ b : ℕ, 2^p = 2^b) (d : Bool) (v : Choice) (L b : ℕ) (M : ℝ) :
    let P := (install k l 1 hg d v).bad (install_data v d) L b M
    Supported m (x - P x) ∧ P (x - P x) = 0 := by
  intro P
  refine ⟨hx.sub (hx.bad hg d v L b M),?_⟩
  have he : P (P x) = P x := ((install k l 1 hg d v).bad_flag (install_data v d) L b M).idem _
  rw [map_sub,he,sub_self]

theorem program_rows (hk : k ≤ K) (hl : l ≤ K) (hg : ∃ b : ℕ, 2^p = 2^b)
    (d : Bool) (D : Haar.Design (2^p*1)) (ψ : States k l (2^p) 1)
    (w : Pulse.Word PulseChoice) (hw : w.length < n) (u : ℝ) (z : Fin D.n)
    (q : PulseChoice) (L b : ℕ) (M t : ℝ) (G : List (Fin (2^p))) :
    let v := choice q
    let x := Duhamel.evolve (E:=Total k l (2^p) 1 D.n) (grid k l 1 D.n hg d) w u (ready d D ψ) z
    let P := (install k l 1 hg d v).bad (install_data v d) L b M
    let y := x - P x
    let R := route k l (routing 1 hg d v)
    Supported (w.length*K) y ∧ P y = 0 ∧
    Supported (n*K) (phase (generator k l (2^p) 1 d v) (-t) y) ∧
    ∃ y', P y' = 0 ∧ Supported (n*K) y' ∧
      rawGroups k l 1 d v G t (R y) = R y' := by
  intro v x P y R
  have hx : Supported (w.length*K) x := evolve_supported hk hl hg d D ψ q w u z
  obtain ⟨hy,hP⟩ := guard_supported hx hg d v L b M
  have hcap : w.length*K+K ≤ n*K := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hw
  refine ⟨hy,hP,(hy.generator hk hl d v t).mono hcap,?_⟩
  obtain ⟨y',hP',he⟩ := ExteriorTint.Local.good_prefix hP G t
  refine ⟨y',hP',?_,he⟩
  have hs : Supported (n*K) (route k l (routing 1 hg d v) y') := by
    rw [← he]
    exact ((hy.route _).sweep hk hl d v G t).mono hcap
  have ht := hs.unroute (routing 1 hg d v)
  rw [ExteriorHaar.unroute_route] at ht
  exact ht

open PulseSparse (blocked opened selected key)
theorem program_directory (hk : k ≤ K) (hl : l ≤ K) (hg : ∃ b : ℕ, 2^p = 2^b)
    (d : Bool) (D : Haar.Design (2^p*1)) (ψ : States k l (2^p) 1)
    (w : Pulse.Word PulseChoice) (hw : w.length < n) (u : ℝ) (z : Fin D.n)
    (q : PulseChoice) (L b : ℕ) (M t : ℝ) (G : List (Fin (2^p))) :
    let v := choice q
    let x := Duhamel.evolve (E:=Total k l (2^p) 1 D.n) (grid k l 1 D.n hg d) w u (ready d D ψ) z
    let P := (install k l 1 hg d v).bad (install_data v d) L b M
    let R := routing 1 hg d v
    let y := rawGroups k l 1 d v G t (route k l R (x-P x))
    ∀ (s : Register (2^p) 1) (a : Digits p k) (c : Digits p l),
      (y s).val (a,c) ≠ 0 →
      ∃ hs : Fits (n*K) s, ∀ side,
        let F := make (fun _ => PulseSparse.requests K (R.which,a,c)) side s hs
        blocked F = false ∧ ∀ j, 0 < HaarTail.routeCount R j (a,c) →
          ∃! i, selected F i = true ∧ (opened F).2.1 i = (PulseSparse.key j,payloads s side j) := by
  intro v x P R y s a c ha
  have hx : Supported (w.length*K) x := evolve_supported hk hl hg d D ψ q w u z
  have hy : y ∈ quiet k l p (w.length*K) v.1 := by
    have hz := (guard_supported hx hg d v L b M).1
    exact sweep_mem d v G t ((hz.route R).quiet_mem _)
  have hcap : w.length*K+K ≤ n*K := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hw
  obtain ⟨hs,h⟩ := active_rows hy hk hl hcap s a c ha
  refine ⟨hs,fun side => ⟨(h side).1,fun j hj => (h side).2.2 j ?_⟩⟩
  rw [← requested v.1 a c hk hl]
  exact (PulseSparse.actual_addresses hk hl R (a,c) j).mpr hj

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Main Space Print Tensor
section

/-! Binary random access to the recursive tensor calls, with arbitrary
directions and addresses. The child printer is called on the actual
triple. Its gate count is charged once for each occurrence, including
all repeated keys. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 252000
noncomputable section
namespace FourierSchur.MainInstall.TensorStream
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime QueryPhysical
open A2TM (Small)
open InteractionLayerNext (Printed)
open InteractionLayerNext.Rows (directed printed_signed)
open FourierSchur.Uniform (Instance params)
open MainTensor (lookup count keys query_count query_index query_fast count_fast)
open Sequencer (row atIndex tape marked marked_printed marked_run marked_length tape_length)
open SmallEraseTM (parameters)

variable {W : Instance → ℕ} {U : ∀ x, Circuit (W x)}
variable {A S E H : ℕ → ℕ} {n : ℕ}

def triple (j : ℕ) : Instance := (j.unpair.1,j.unpair.2.unpair)
def code (x : Instance) : ℕ := Nat.pair x.1 (Nat.pair x.2.1 x.2.2)

theorem triple_code (x : Instance) : triple (code x) = x := by simp [triple,code]
theorem code_triple (j : ℕ) : code (triple j) = j := by simp [triple,code]

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem code_fast {x : ℕ → Instance} (hx : Fast x) : Fast (fun j => code (x j)) :=
  TMPair.pair.comp (hx.fst.pair (TMPair.pair.comp (hx.snd.fst.pair hx.snd.snd)))

def binary (U : ∀ x, Circuit (W x)) (j : ℕ) : Σ n, Circuit n :=
  ⟨W (triple j),U (triple j)⟩

theorem binary_printed (hw : Fast (fun j => W (triple j)))
    (hu : Uniform params W U) : Printed (binary U) := by
  have hp : Uniform parameters (fun j => W (triple j)) (fun j => U (triple j)) := by
    apply uniform_pullback hu triple parameters id EffectiveLibraryScan.poly_id
    intro j p
    change query parameters (j,p) = query parameters (code (triple j),p)
    rw [code_triple]
  exact ⟨hw,hp,TMAdjoint.uniform_dagger hp⟩

def entry (U : ∀ x, Circuit (W x)) (x : Instance) (rev : Bool) :=
  directed (binary U (code x)) rev

theorem entry_width (U : ∀ x, Circuit (W x)) (x : Instance) (rev : Bool) :
    (entry U x rev).1 = W x := by
  change W (triple (code x)) = W x
  rw [triple_code]

theorem entry_length (U : ∀ x, Circuit (W x)) (x : Instance) (rev : Bool) :
    (entry U x rev).2.length = (U x).length := by
  unfold entry directed binary
  dsimp only
  rw [triple_code]
  split
  · exact Model.dagger_cost _
  · rfl

theorem enumeration (a s v : ℕ) :
    (List.range (count a s)).map (lookup a s v) = keys a s v := by
  apply List.ext_getElem
  · simp [query_count]
  · intro j _ hj
    rw [List.getElem_map,List.getElem_range]
    have hi : j < count a s := by simpa only [query_count] using hj
    have h := query_index a s v j
    rw [List.getElem?_eq_getElem hj,if_pos hi] at h
    exact (Option.some.inj h).symm

def stream (U : ∀ x, Circuit (W x)) (a s v : ℕ) (hn : 0<n)
    (off : ℕ → ℕ) (rev : ℕ → Bool) :=
  marked hn (count a s) off (fun j => entry U (lookup a s v j) (rev j))

theorem stream_printed (hw : Fast (fun j => W (triple j))) (hu : Uniform params W U)
    {off : ℕ → ℕ → ℕ} {rev : ℕ → ℕ → Bool}
    (ha : Fast A) (hs : Fast S) (he : Small E) (hh : Fast H)
    (hn : ∀ q, 0<H q) (ho : Fast (atIndex off)) (hr : Fast (atIndex rev)) :
    Printed (fun q => ⟨H q,stream U (A q) (S q) (E q) (hn q) (off q) (rev q)⟩) := by
  have hi := TMPair.unpair.fst
  have hj := query_fast (ha.comp hi) (hs.comp hi) (he.comp hi) TMPair.unpair.snd
  exact marked_printed
    (F:=fun q j => entry U (lookup (A q) (S q) (E q) j) (rev q j))
    hh hn (count_fast ha hs) ho (printed_signed (binary_printed hw hu) (code_fast hj) hr)

theorem stream_run (U : ∀ x, Circuit (W x)) (a s v : ℕ) (hn : 0<n)
    (off : ℕ → ℕ) (rev : ℕ → Bool) (z : Space n) :
    run (stream U a s v hn off rev) z =
      run (tape n (count a s) off (fun j => entry U (lookup a s v j) (rev j))) z :=
  marked_run hn _ off _ z

theorem stream_length (U : ∀ x, Circuit (W x)) (a s v : ℕ) (hn : 0<n)
    (off : ℕ → ℕ) (rev : ℕ → Bool)
    (fit : ∀ j<count a s, off j + W (lookup a s v j) ≤ n) :
    (stream U a s v hn off rev).length =
      ((keys a s v).map (fun x => (U x).length)).sum + 2*count a s := by
  unfold stream
  rw [marked_length,tape_length,← enumeration]
  · simp only [entry_length,List.map_map,Function.comp_def]
  · intro j hj
    rw [entry_width]
    exact fit j hj

end FourierSchur.MainInstall.TensorStream

end
end

-- Main Space Print Tensor Source
section

/-! The segment length in this machine is the floor from Proposition 3.2.
Only the child's extra workspace requires a separate width printer. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainInstall.TensorStream
open Model Model.Generation EffectiveLibraryBits
open FourierSchur.Uniform (Instance params)
open InteractionLayerNext (Printed)
open MainTensor (binarySegment binary_segment_fast binary_segment_eq)
open Recursion (segmentSize radius)
open Sequencer (atIndex)
open SmallUniform (nplus nprod)
open A2TM (Small)

variable {B : Instance → ℕ}
variable {A S E H M T X : ℕ → ℕ}

def width (B : Instance → ℕ) (x : Instance) := (FourierCode.code x.1).wires + B x

theorem width_fast (hb : Fast (fun j => B (triple j))) :
    Fast (fun j => width B (triple j)) := by
  have hi := TMPair.unpair.fst
  exact nplus (nprod (nplus (nprod hi (fast_const 4)) (fast_const 1))
    (SmallEraseTM.bits_small.binary.comp hi)) hb

theorem stride_fast (hm : Fast M) (ht : Fast T) (hx : Fast X) :
    Fast (fun q => segmentSize (radius (M q) (T q)) (X q:ℝ)) := by
  simpa only [binary_segment_eq] using binary_segment_fast hm ht hx

theorem narrow {U : ∀ x, Circuit (width B x)}
    (hb : Fast (fun j => B (triple j))) (hu : Uniform params (width B) U)
    {off : ℕ → ℕ → ℕ} {rev : ℕ → ℕ → Bool}
    (hm : Fast M) (ht : Fast T) (hx : Fast X)
    (ha : Fast A) (he : Small E) (hh : Fast H)
    (hn : ∀ q, 0<H q) (ho : Fast (atIndex off)) (hr : Fast (atIndex rev)) :
    Printed (fun q => ⟨H q,stream U (A q)
      (segmentSize (radius (M q) (T q)) (X q:ℝ)) (E q) (hn q) (off q) (rev q)⟩) :=
  stream_printed (width_fast hb) hu ha (stride_fast hm ht hx) he hh hn ho hr

end FourierSchur.MainInstall.TensorStream

end
end

-- Exterior Flow Orbit Stride
section

/-! Dyadic exponents permit the segment size to be printed by a
fixed finite number of integer square roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1170000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Boost
open EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallUniform (npow)
open OriginalAlphabet.Fan.Request (dim input_fast)
variable {b : ℕ}

def root (k b : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) b (fun _ c => Nat.sqrt c) k

theorem root_next (k b : ℕ) : root (k+1) b = Nat.sqrt (root k b) := rfl

def size (k b : ℕ) := b^2 / root k b
def widthAt (k z : ℕ) := size k (OriginalAlphabet.Fan.Request.dim z)
def loss (k : ℕ) := (1/2:ℝ)^k

theorem root_fast (k : ℕ) : Fast (root k) := by
  induction k with
  | zero => exact fast_id
  | succ k ih => exact TMPair.nat_sqrt.comp ih

theorem size_fast (k : ℕ) : Fast (size k) :=
  TMDiv.nat_div.comp ((npow (fast_id (α:=ℕ)) 2).pair (root_fast k))

attribute [local irreducible] EffectiveLibraryBits.Fast OriginalAlphabet.Fan.Request.input Nat.unpair
section
attribute [local irreducible] OriginalAlphabet.Fan.Request.dim size
theorem width_fast (k : ℕ) : Fast (widthAt k) :=
  by
    have project (f : ℕ → OriginalAlphabet.GridPrinter.Request.Input) (h : Fast f) :
        Fast (fun z => (f z).2.2.2.1) := h.snd.snd.snd.fst
    have hdim : Fast OriginalAlphabet.Fan.Request.dim :=
      by unfold OriginalAlphabet.Fan.Request.dim; exact project OriginalAlphabet.Fan.Request.input OriginalAlphabet.Fan.Request.input_fast
    have aux (f g : ℕ → ℕ) (hf : Fast f) (hg : Fast g) : Fast (fun x => f (g x)) := hf.comp hg
    unfold widthAt
    exact aux (size k) OriginalAlphabet.Fan.Request.dim (size_fast k) hdim
end

theorem loss_pos (k : ℕ) : 0 < loss k := by unfold loss; positivity

theorem loss_le (k : ℕ) : loss k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem root_range (k b : ℕ) :
    (root k b:ℝ) ≤ (b:ℝ)^loss k ∧ (b:ℝ)^loss k < root k b + 1 := by
  induction k with
  | zero => simp [loss,root]
  | succ k ih =>
    rw [show loss (k+1) = loss k * (1/2) by simp only [loss,pow_succ],
      Real.rpow_mul (Nat.cast_nonneg _),← Real.sqrt_eq_rpow,root]
    have hl : (Nat.sqrt (root k b):ℝ)^2 ≤ (root k b:ℝ) := by
      exact_mod_cast Nat.sqrt_le' (root k b)
    have hu : (root k b:ℝ) + 1 ≤ ((Nat.sqrt (root k b):ℝ)+1)^2 := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' (root k b))
    exact ⟨(Real.le_sqrt (by positivity) (by positivity)).mpr (hl.trans ih.1),
      (Real.sqrt_lt' (by positivity)).mpr (ih.2.trans_le hu)⟩

theorem root_bounds (k : ℕ) (hb : 1 ≤ b) : 1 ≤ root k b ∧ root k b ≤ b := by
  induction k with
  | zero => exact ⟨hb,le_rfl⟩
  | succ k ih =>
    rw [root_next]
    exact ⟨Nat.le_sqrt'.mpr (by simpa using ih.1),(Nat.sqrt_le_self _).trans ih.2⟩

theorem size_pos (k : ℕ) (hb : 1 ≤ b) : 1 ≤ size k b := by
  obtain ⟨hl,hu⟩ := root_bounds k hb
  exact (Nat.le_div_iff_mul_le hl).mpr (by rw [one_mul];exact hu.trans (le_self_pow₀ hb (by decide)))

theorem size_le (k b : ℕ) : size k b ≤ b^2 := Nat.div_le_self ..

theorem size_upper (k : ℕ) (hb : 1 ≤ b) :
    (size k b:ℝ) ≤ 2*(b:ℝ)^(2-loss k) := by
  have hx : (1:ℝ) ≤ root k b := by exact_mod_cast (root_bounds k hb).1
  have hu : (b:ℝ)^loss k ≤ 2*(root k b:ℝ) := by linarith [(root_range k b).2]
  have hd : (size k b:ℝ)*(root k b:ℝ) ≤ (b:ℝ)^2 := by
    exact_mod_cast Nat.div_mul_le_self (b^2) (root k b)
  rw [Real.rpow_sub (by positivity : (0:ℝ)<b),Real.rpow_two,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (by linarith)

theorem size_lower (k : ℕ) (hb : 1 ≤ b) :
    (b:ℝ)^2 ≤ (size k b:ℝ)*(2*(b:ℝ)^loss k) := by
  obtain ⟨hx,_⟩ := root_bounds k hb
  have h : b^2 % root k b < root k b := Nat.mod_lt _ hx
  have ht : root k b ≤ size k b * root k b := Nat.le_mul_of_pos_left _ (size_pos k hb)
  have he := Nat.div_add_mod' (b^2) (root k b)
  have hd : (b:ℝ)^2 ≤ 2*((size k b:ℝ)*root k b) := by
    unfold size at ht ⊢
    exact_mod_cast (show b^2 ≤ 2*(b^2/root k b * root k b) by omega)
  exact hd.trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root_range k b).1
      (by positivity)) (by positivity))

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end
