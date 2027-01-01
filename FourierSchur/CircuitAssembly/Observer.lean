import FourierSchur.MatrixMultiplication.TreeBound
import FourierSchur.PulseGeneration.Flag
import FourierSchur.TensorPowers.Rate
import FourierSchur.CollectiveSwaps.WideStamp
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.ExteriorPowers.ExteriorSparseAsk
import FourierSchur.CollectiveSwaps.Seed

-- Main Install Observer
section

/-! A future pair of coin wires remains a spectator, even for the
workspace-clearing tests used by earlier stages. Both directions are
needed because the gate list contains the adjoint of every prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model SmallReflection
open NandCompiler (ket zeros)
open scoped Classical
variable {n k p b : ℕ} {P Q C : Bits n → Bool} {U V : UnitaryOn n}

def blank (e : Layout n 2 b) (x : Bits n) : Bool := decide ((splitBits e x).2 = zeros 2)

def Preserves (C : Bits n → Bool) (U : UnitaryOn n) : Prop :=
  ∀ v, projection C (U v) = U (projection C v)

theorem Preserves.inverse (h : Preserves C U) : Preserves C U.symm := by
  intro v
  apply U.injective
  rw [← h,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem Preserves.seq (h : Preserves C U) (g : Preserves C V) : Preserves C (U.trans V) := by
  intro v
  rw [LinearIsometryEquiv.trans_apply,g,h,LinearIsometryEquiv.trans_apply]

theorem phase_preserves (C P : Bits n → Bool) (b : Bool) : Preserves C (phase P b) := by
  intro v
  apply PiLp.ext
  intro x
  rw [projection_apply,phase_apply,phase_apply,projection_apply]
  split <;> simp

theorem Preserves.walk (h : Preserves C U) (P Q : Bits n → Bool) :
    Preserves C (Hook.walk P Q U) :=
  h.seq (((phase_preserves C Q true).seq h.inverse).seq ((phase_preserves C P false).seq h))

theorem field_preserves (e : Layout n 2 b) (f : Layout n k p)
    (hd : ∀ (i : Fin 2) (j : Fin k), e (.inl i) ≠ f (.inl j)) (W : UnitaryOn k) :
    Preserves (blank e) (extend f W) := by
  intro v
  apply PiLp.ext
  intro x
  have hab (y : Bits k) : blank e (overwrite f x y) = blank e x := by
    have ho : (splitBits e (overwrite f x y)).2 = (splitBits e x).2 := by
      funext i
      rw [splitBits_active,splitBits_active]
      obtain ⟨u,hu⟩ := f.surjective (e (.inl i))
      cases u with
      | inl j => exact (hd i j hu.symm).elim
      | inr j => rw [← hu,overwrite_inactive]
    rw [blank,blank,ho]
  have hs : split f (projection (blank e) v) (splitBits f x).1 =
      if blank e x then split f v (splitBits f x).1 else 0 := by
    apply PiLp.ext
    intro y
    change projection (blank e) v (overwrite f x y) = _
    rw [projection_apply,hab]
    split <;> rfl
  rw [projection_apply,extend_apply,extend_apply,hs]
  split <;> simp

theorem absorb (h : ∀ x, P x = true → C x = true) (v : Space n) :
    projection P (projection C v) = projection P v := by
  apply PiLp.ext
  intro x
  rw [projection_apply,projection_apply,projection_apply]
  by_cases hp : P x = true
  · rw [if_pos hp,if_pos (h x hp),if_pos hp]
  · rw [if_neg hp,if_neg hp]

theorem part (h : ∀ x, P x = true → C x = true) {v : Space n}
    (hv : projection P v = v) : projection C v = v := by
  rw [← hv]
  apply PiLp.ext
  intro x
  rw [projection_apply,projection_apply]
  by_cases hp : P x = true
  · rw [if_pos (h x hp)]
  · rw [if_neg hp,ite_self]

theorem sandwich (e : Layout n 2 b) (R : UnitaryOn 2)
    (hR : R (ket (zeros 2)) (zeros 2) = (2:ℂ)⁻¹)
    {z : Space n} (hz : projection (blank e) z = z) :
    projection (blank e) (extend e R z) = (2:ℂ)⁻¹ • z := by
  have hv (x : Bits n) : (if blank e x then z x else 0) = z x := by
    rw [← projection_apply,hz]
  apply PiLp.ext
  intro x
  rw [projection_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases hc : blank e x = true
  · have he := of_decide_eq_true hc
    have hs : split e z (splitBits e x).1 = z x • ket (zeros 2) := by
      apply PiLp.ext
      intro y
      rw [split_apply,PiLp.smul_apply,smul_eq_mul,ket,PiLp.single_apply]
      by_cases hy : y = zeros 2
      · subst y
        rw [if_pos rfl,mul_one,← he,Equiv.symm_apply_apply]
      · have hu := hv ((splitBits e).symm ⟨(splitBits e x).1,y⟩)
        simp only [blank,Equiv.apply_symm_apply,decide_eq_true_eq,hy,if_false] at hu
        rw [if_neg hy,mul_zero]
        exact hu.symm
    rw [if_pos hc,extend_apply,hs,he,map_smul,PiLp.smul_apply,smul_eq_mul,hR,mul_comm]
  · have hu := hv x
    rw [if_neg hc] at hu
    rw [if_neg hc,← hu,mul_zero]

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Reservoir
section

/-! A single fixed pair of tests checks the entire reservoir. The last
unused wire avoids a special binary request for an empty reservoir. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model
open NandCompiler (join zeros left right join_left join_right)
open Control (flat)
open BinaryQFT (transform localLayout layout_active)
open SmallUniform (conjunction conjunction_sets blankTest blank_flag fieldAt)
open SmallReflectionTM (Sets)
open scoped Classical
variable {n j k b r a' H : ℕ} {ι : Type} [Fintype ι] {P Q : Bits n → Bool}
  {X Y : ι → Space n} {U : UnitaryOn n} {a : ι → ℝ} {δ : ℝ}

def accepts (P : Bits n → Bool) (r : ℕ) (x : Bits (n+r)) :=
  P (x ∘ left n r) && decide (x ∘ right n r = zeros r)

theorem accepts_join (P : Bits n → Bool) (x : Bits n) (y : Bits r) :
    accepts P r (join x y) = (P x && decide (y = zeros r)) := by
  have hl : join x y ∘ left n r = x := funext (join_left _ _)
  have hr : join x y ∘ right n r = y := funext (join_right _ _)
  rw [accepts,hl,hr]

theorem accepts_clean (P : Bits n → Bool) (r : ℕ) (x : Space n) :
    projection (accepts P r) (clean n r x) = clean n r (projection P x) := by
  apply PiLp.ext
  intro z
  obtain ⟨i,l,rfl⟩ := UniformDigitCoin.join_surj (n:=n) (a:=r) z
  rw [projection_apply,accepts_join]
  change (if _ then split finSumFinEquiv (clean n r x) l i else 0) =
    split finSumFinEquiv (clean n r (projection P x)) l i
  rw [clean_block,clean_block]
  by_cases h : l = (fun _ => false)
  · subst l
    simp only [decide_eq_true (show (fun _ : Fin r => false) = zeros r from rfl),Bool.and_true,ite_true,↓reduceIte]
    exact (projection_apply P x i).symm
  · simp [show zeros r = (fun _ : Fin r => false) from rfl,h]

def reserve (X : ι → Space n) (r : ℕ) (i : ι) := clean n r (X i)

theorem wave_reserve (X : ι → Space n) (r : ℕ) (t : ι → ℂ) :
    wave (reserve X r) t = clean n r (wave X t) := by
  simp only [reserve,wave,map_sum,map_smul]

theorem Sector.reserve (h : Sector P Q U X Y a δ) (r : ℕ) :
    Sector (accepts P r) (accepts Q r) (extend (flat n r) U)
      (Hook.reserve X r) (Hook.reserve Y r) a δ := by
  refine ⟨?_,?_,h.interval,h.nonneg,?_,?_⟩
  · intro t
    rw [wave_reserve,accepts_clean,h.source]
  · intro t
    rw [wave_reserve,accepts_clean,h.target]
  · intro t
    rw [wave_reserve,wave_reserve,flat,extend_clean,accepts_clean,
      ← map_sub,LinearIsometry.norm_map]
    exact h.forward t
  · intro t
    rw [wave_reserve,wave_reserve,← extend_symm,flat,extend_clean,accepts_clean,
      ← map_sub,LinearIsometry.norm_map]
    exact h.reverse t

theorem prefix_fits (n r : ℕ) : 0+n ≤ n+(r+1) := by omega

def examine (r : ℕ) (ha : 3+a' ≤ H) (hr : 3+(r+1) ≤ H)
    (T : Circuit (n+(1+a'))) : Circuit (n+(r+1)+(1+H)) :=
  conjunction (prefix_fits n r) (le_refl (n+(r+1))) ha hr T (blankTest r)

theorem examine_sets {T : Circuit (n+(1+a'))} (hT : Sets P T) (r : ℕ)
    (ha : 3+a' ≤ H) (hr : 3+(r+1) ≤ H) :
    Sets (accepts P (r+1)) (examine r ha hr T) := by
  have hh := conjunction_sets (prefix_fits n r) (le_refl (n+(r+1))) ha hr hT (blank_flag r)
  have he : (fun x : Bits (n+(r+1)) => P (x ∘ fieldAt (prefix_fits n r)) &&
      SmallLayer.isWord (fun _ : Unit => zeros (r+1)) (x ∘ fieldAt (le_refl (n+(r+1))))) =
      accepts P (r+1) := by
    have hf : fieldAt (prefix_fits n r) = left n (r+1) := by
      funext i
      exact Fin.ext (zero_add _)
    have hg : fieldAt (le_refl (n+(r+1))) = right n (r+1) := by
      funext i
      exact Fin.ext rfl
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [accepts,hf,hg,Bool.and_eq_true,Bool.and_eq_true,SmallBatch.word_iff,
      decide_eq_true_eq]
    simp only [eq_comm]
    exact and_congr_right fun _ => ⟨fun h => h.choose_spec,fun h => ⟨(),h⟩⟩
  rw [he] at hh
  exact hh

def socket (n : ℕ) (hk : k < j) : Fin 2 ↪ Fin (n+(2*j+1)) :=
  ⟨fun i => ⟨n+2*k+i.val,by omega⟩, by
    intro i l h
    have hh : n+2*k+i.val = n+2*k+l.val := congrArg Fin.val h
    exact Fin.ext (by omega)⟩

def port (n : ℕ) (hk : k < j) := localLayout (socket n hk)

theorem port_val (n : ℕ) (hk : k < j) (i : Fin 2) :
    (port n hk (.inl i)).val = n+2*k+i.val := by
  rw [port,layout_active]
  rfl

theorem free (P : Bits n → Bool) (hk : k < j) (x : Bits (n+(2*j+1)))
    (hx : accepts P (2*j+1) x = true) : blank (port n hk) x = true := by
  have hy : x ∘ right n (2*j+1) = zeros (2*j+1) :=
    by rw [accepts,Bool.and_eq_true] at hx; exact of_decide_eq_true hx.2
  unfold blank
  apply decide_eq_true
  funext i
  rw [splitBits_active]
  let z : Fin (2*j+1) := ⟨2*k+i.val,by omega⟩
  have he : port n hk (.inl i) = right n (2*j+1) z := by
    apply Fin.ext
    rw [port_val]
    change n+2*k+i.val = n+(2*k+i.val)
    omega
  rw [he]
  exact congrFun hy z

theorem base_free (hk : k < j) (U : UnitaryOn n) :
    Preserves (blank (port n hk)) (extend (flat n (2*j+1)) U) := by
  apply field_preserves
  intro i l he
  have h := congrArg Fin.val he
  rw [port_val] at h
  change n+2*k+i.val = l.val at h
  omega

theorem pair_free (n : ℕ) {l : ℕ} (hk : k < j) (hl : l < j) (h : l < k)
    (R : UnitaryOn 2) :
    Preserves (blank (port n hk)) (extend (port n hl) R) := by
  apply field_preserves
  intro i s he
  have h' := congrArg Fin.val he
  rw [port_val,port_val] at h'
  omega

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Injection
section

/-! Reusing the same predicates after each cubic step. Coin k is
untouched by all preceding stages and halving therefore holds for the
adjoint as well as the forward operator. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model
open NandCompiler (ket zeros)
open Control (flat)
open BinaryQFT (transform)
open FlagFourier (transform_zero inverse_zero)
open scoped Classical
variable {n j k b : ℕ} {ι : Type} [Fintype ι] {P Q : Bits n → Bool}
  {X Y : ι → Space n} {U : UnitaryOn n} {a : ι → ℝ} {δ : ℝ}

def coin (e : Layout n 2 b) := extend e (run (transform 2))

theorem front (e : Layout n 2 b) (h : Preserves (blank e) U)
    (hp : ∀ x, P x = true → blank e x = true)
    (hq : ∀ x, Q x = true → blank e x = true)
    {z : Space n} (hz : projection P z = z) :
    projection Q ((U.trans (coin e)) z) = (2:ℂ)⁻¹ • projection Q (U z) := by
  have hc : run (transform 2) (ket (zeros 2)) (zeros 2) = (2:ℂ)⁻¹ :=
    (transform_zero (zeros 2)).trans coin_coeff
  have hu : projection (blank e) (U z) = U z := by rw [h,part hp hz]
  rw [LinearIsometryEquiv.trans_apply,coin,← absorb hq,sandwich e _ hc hu,map_smul]

theorem back (e : Layout n 2 b) (h : Preserves (blank e) U)
    (hp : ∀ x, P x = true → blank e x = true)
    (hq : ∀ x, Q x = true → blank e x = true)
    {z : Space n} (hz : projection Q z = z) :
    projection P ((U.trans (coin e)).symm z) = (2:ℂ)⁻¹ • projection P (U.symm z) := by
  have hc : run (dagger (transform 2)) (ket (zeros 2)) (zeros 2) = (2:ℂ)⁻¹ :=
    (inverse_zero (zeros 2)).trans coin_coeff
  rw [LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.trans_apply,coin,← extend_symm,
    ← run_dagger,← absorb hp,h.inverse,sandwich e _ hc (part hq hz),map_smul,map_smul]

theorem scale_down {x y : Space n} {r : ℝ} (h : ‖x-y‖ ≤ r) :
    ‖(2:ℂ)⁻¹ • x-(2:ℂ)⁻¹ • y‖ ≤ r := by
  rw [← smul_sub,norm_smul,norm_inv,Complex.norm_ofNat]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (2:ℝ)⁻¹ ≤ 1)).trans h

theorem Sector.add_coin (g : Sector P Q U X Y a δ) (e : Layout n 2 b)
    (h : Preserves (blank e) U)
    (hp : ∀ x, P x = true → blank e x = true)
    (hq : ∀ x, Q x = true → blank e x = true) :
    Sector P Q (walk P Q (U.trans (coin e))) X Y
      (fun i => boost (a i)) (15*δ) := by
  apply Sector.round _ g.interval
  refine ⟨g.source,g.target,?_,g.nonneg,?_,?_⟩
  · intro i
    obtain ⟨h₀,h₁⟩ := g.interval i
    constructor <;> linarith
  · intro t
    rw [front e h hp hq (g.source t),wave_half]
    exact scale_down (g.forward t)
  · intro t
    rw [back e h hp hq (g.target t),wave_half]
    exact scale_down (g.reverse t)

def installation (P Q : Bits n → Bool) (U : UnitaryOn n) (j : ℕ) :
    (k : ℕ) → k ≤ j → UnitaryOn (n+(2*j+1))
  := Nat.rec (motive:=fun k => k ≤ j → UnitaryOn (n+(2*j+1)))
    (fun _ => extend (flat n (2*j+1)) U)
    (fun k prev h => walk (accepts P (2*j+1)) (accepts Q (2*j+1))
      ((prev (Nat.le_of_succ_le h)).trans (coin (port n h))))

theorem installation_next (P Q : Bits n → Bool) (U : UnitaryOn n) (j k : ℕ) (h : k+1 ≤ j) :
    installation P Q U j (k+1) h = walk (accepts P (2*j+1)) (accepts Q (2*j+1))
      ((installation P Q U j k (Nat.le_of_succ_le h)).trans (coin (port n h))) := rfl

theorem available (P Q : Bits n → Bool) (U : UnitaryOn n) (h : k ≤ j)
    (l : ℕ) (hl : l < j) (hkl : k ≤ l) :
    Preserves (blank (port n hl)) (installation P Q U j k h) := by
  induction k with
  | zero => exact base_free hl U
  | succ k ih =>
    rw [installation_next]
    exact ((ih (by omega) (by omega)).seq (pair_free n hl h hkl _)).walk _ _

theorem Sector.installation (g : Sector P Q U X Y a δ) (h : k ≤ j) :
    Sector (accepts P (2*j+1)) (accepts Q (2*j+1)) (Hook.installation P Q U j k h)
      (Hook.reserve X (2*j+1)) (Hook.reserve Y (2*j+1)) (fun i => gain (a i) k)
      (15^k*δ) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    exact g.reserve _
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (ih (by omega)).add_coin (port n h) (available P Q U _ k h le_rfl)
      (free P h) (free Q h)

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Stage
section

/-! Physical coin insertion, signed tests and the identical reversed
prefix in one gate list. The flag and both test computations share a
single workspace outside the coin reservoir. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model SmallReflection SmallReflectionTM
open BinaryQFT (transform transform_cost)
open Control (flat place run_place place_length)
open scoped Classical
variable {n k j a b H : ℕ} {P Q : Bits n → Bool} {U V : UnitaryOn n}

def Executes (A : Circuit (n+b)) (U : UnitaryOn n) : Prop :=
  ∀ z, run A (clean n b z) = clean n b (U z)

theorem Executes.raise (A : Circuit n) (b : ℕ) :
    Executes (place (flat n b) A) (run A) := by
  intro z
  rw [run_place,flat,extend_clean]

theorem Executes.append {A B : Circuit (n+b)} (h : Executes A U) (g : Executes B V) :
    Executes (A++B) (U.trans V) := by
  intro z
  rw [run_append,h,g,LinearIsometryEquiv.trans_apply]

theorem Executes.reverse {A : Circuit (n+b)} (h : Executes A U) :
    Executes (dagger A) U.symm := by
  intro z
  apply (run A).injective
  rw [run_dagger,LinearIsometryEquiv.apply_symm_apply,h,LinearIsometryEquiv.apply_symm_apply]

theorem Executes.cubic {A S D : Circuit (n+b)} (h : Executes A U)
    (hs : Executes S (phase Q true)) (hd : Executes D (phase P false)) :
    Executes (SmallAmplify.program A S D 1) (walk P Q U) := by
  intro z
  simp only [SmallAmplify.program,run_append,h _,hs _,hd _,h.reverse _,
    walk,SmallAmplify.step,LinearIsometryEquiv.trans_apply]

def full (n j H : ℕ) := n+(2*j+1)+(1+H)

def rotate (n H : ℕ) (h : k < j) : Circuit (full n j H) :=
  place (flat (n+(2*j+1)) (1+H)) (place (port n h) (transform 2))

theorem rotates (n H : ℕ) (h : k < j) :
    Executes (rotate n H h) (coin (port n h)) := by
  have g := Executes.raise (place (port n h) (transform 2)) (1+H)
  rw [run_place] at g
  exact g

theorem rotate_cost (n H : ℕ) (h : k < j) : (rotate n H h).length ≤ 6 := by
  erw [rotate,Control.place_length,Control.place_length]
  exact transform_cost 2

def beginAt (A : Circuit n) (j H : ℕ) : Circuit (full n j H) :=
  place (flat (n+(2*j+1)) (1+H)) (place (flat n (2*j+1)) A)

theorem begin_run (A : Circuit n) (j H : ℕ) :
    Executes (beginAt A j H) (extend (flat n (2*j+1)) (run A)) := by
  have g := Executes.raise (place (flat n (2*j+1)) A) (1+H)
  rw [run_place] at g
  exact g

def stages (A : Circuit n) (j H : ℕ) (S D : Circuit (full n j H)) :
    (k : ℕ) → k ≤ j → Circuit (full n j H)
  := Nat.rec (motive:=fun k => k ≤ j → Circuit (full n j H))
    (fun _ => beginAt A j H)
    (fun k prev h => SmallAmplify.program
      (prev (Nat.le_of_succ_le h) ++ rotate n H h) S D 1)

theorem stages_start (A : Circuit n) (j H : ℕ) (S D : Circuit (full n j H)) (h : 0 ≤ j) :
    stages A j H S D 0 h = beginAt A j H := rfl

theorem stages_next (A : Circuit n) (j H : ℕ) (S D : Circuit (full n j H)) (k : ℕ) (h : k+1 ≤ j) :
    stages A j H S D (k+1) h = SmallAmplify.program
      (stages A j H S D k (Nat.le_of_succ_le h) ++ rotate n H h) S D 1 := rfl

theorem stages_run (A : Circuit n) {S D : Circuit (full n j H)}
    (hs : Executes S (phase (accepts Q (2*j+1)) true))
    (hd : Executes D (phase (accepts P (2*j+1)) false))
    (h : k ≤ j) : Executes (stages A j H S D k h) (installation P Q (run A) j k h) := by
  induction k with
  | zero => exact begin_run A j H
  | succ k ih =>
    rw [stages_next,installation_next]
    exact ((ih (by omega)).append (rotates n H h)).cubic hs hd

def amplifier (A : Circuit n) (j : ℕ) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (hr : 3+(2*j+1) ≤ H) (T : Circuit (n+(1+a))) (R : Circuit (n+(1+b))) :=
  stages A j H (reflect true (examine (2*j) hb hr R))
    (reflect false (examine (2*j) ha hr T)) j le_rfl

theorem amplifier_run (A : Circuit n) (j : ℕ) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (hr : 3+(2*j+1) ≤ H) {T : Circuit (n+(1+a))} {R : Circuit (n+(1+b))}
    (hT : Sets P T) (hR : Sets Q R) :
    Executes (amplifier A j ha hb hr T R) (installation P Q (run A) j j le_rfl) :=
  stages_run A (reflect_run true (examine_sets hR (2*j) hb hr))
    (reflect_run false (examine_sets hT (2*j) ha hr)) le_rfl

theorem stages_cost (A : Circuit n) (S D : Circuit (full n j H)) (h : k ≤ j) :
    (stages A j H S D k h).length + (S.length+D.length+18) ≤
      3^k * (A.length + (S.length+D.length+18)) := by
  induction k with
  | zero => erw [stages_start,beginAt,place_length,place_length,pow_zero,one_mul]
  | succ k ih =>
    have hi := ih (by omega)
    have hr := rotate_cost n H h
    rw [stages_next,SmallAmplify.cost,List.length_append,pow_succ',mul_assoc]
    omega

end FourierSchur.MainInstall.Hook

end
end

-- Exterior Sparse Order
section

/-! The physical sweep scans the sorted directory in order. The
address sequence of its live rows agrees with the exact retained
group-product order, including all repetitions of a data group. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame key key_mono selected selected_iff selected_once opened opened_rep
  occupied blocked)
open ExteriorHaar (Register W rawGroups route routing)
open ExteriorFlow (phase install Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p m K k l : ℕ}

def address (B : Frame p 1 m K) (i : Fin m) : Option (Fin (2^p)) :=
  if selected B i then some ⟨((opened B).2.1 i).1.val % 2^p,Nat.mod_lt _ (Nat.two_pow_pos p)⟩
  else none

def addresses (B : Frame p 1 m K) := (List.finRange m).filterMap (address B)

theorem address_spec (B : Frame p 1 m K) (i : Fin m) (a : Fin (2^p)) :
    address B i = some a ↔ selected B i = true ∧ ((opened B).2.1 i).1 = PulseSparse.key a := by
  by_cases h : selected B i = true
  · obtain ⟨_,b,_,he⟩ := (selected_iff B i).mp h
    have hr : address B i = some b := by
      rw [address,if_pos h]
      apply congrArg some
      apply Fin.ext
      change ((opened B).2.1 i).1.val % 2^p = b.val
      rw [he]
      exact Nat.mod_eq_of_lt b.isLt
    simp only [hr,Option.some.injEq,h,true_and,he,PulseSparse.key_inj.eq_iff]
  simp [address,h]

theorem address_strict (B : Frame p 1 m K) : (addresses B).SortedLT := by
  apply List.sortedLT_iff_pairwise.mpr
  apply List.Pairwise.filterMap (address B) _ (List.sortedLT_finRange m).pairwise
  intro i j hij a ha b hb
  have hi := ((address_spec B i a).mp ha).2
  have hj := ((address_spec B j b).mp hb).2
  have hk : ((opened B).2.1 i).1 ≤ ((opened B).2.1 j).1 := (opened_rep B).sorted hij.le
  rw [hi,hj] at hk
  have hne : a ≠ b := by
    intro he
    subst b
    exact hij.ne ((opened_rep B).unique i j a hi hj)
  exact lt_of_le_of_ne (key_mono.le_iff_le.mp hk) hne

theorem address_mem (B : Frame p 1 m K) (hb : blocked B = false) (a : Fin (2^p)) :
    a ∈ addresses B ↔ a ∈ occupied B.q := by
  rw [addresses,List.mem_filterMap]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨hsel,hk⟩ := (address_spec B i a).mp hi
    obtain ⟨_,c,hc,he⟩ := (selected_iff B i).mp hsel
    exact PulseSparse.key_inj (he.symm.trans hk) ▸ hc
  intro ha
  obtain ⟨i,⟨hs,hi⟩,_⟩ := selected_once B hb a ha
  exact ⟨i,List.mem_finRange i,(address_spec B i a).mpr ⟨hs,congrArg Prod.fst hi⟩⟩

theorem addresses_sorted (B : Frame p 1 m K) (hb : blocked B = false) :
    addresses B = (occupied B.q).sort (· ≤ ·) := by
  apply (address_strict B).eq_of_mem_iff (occupied B.q).sortedLT_sort
  intro a
  rw [address_mem B hb,Finset.mem_sort]

def before (B : Frame p 1 m K) (j : ℕ) :=
  (((List.finRange m).take j).filterMap (address B)).reverse

theorem before_zero (B : Frame p 1 m K) : before B 0 = [] := by simp [before]

theorem before_all (B : Frame p 1 m K) : before B m = (addresses B).reverse := by
  have he : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
  rw [before,he]
  rfl

theorem before_slot (B : Frame p 1 m K) (i : Fin m) :
    before B (i.val+1) = (address B i).toList ++ before B i.val := by
  have hi : i.val < (List.finRange m).length := by simpa using i.isLt
  rw [before,List.take_succ_eq_append_getElem hi,List.getElem_finRange,List.filterMap_append,
    List.reverse_append]
  cases h : address B i <;> simp [before,h]

theorem before_live (B : Frame p 1 m K) (i : Fin m) (a : Fin (2^p))
    (ha : address B i = some a) :
    before B (i.val+1) = a :: before B i.val := by
  rw [before_slot,ha]
  rfl

theorem before_idle (B : Frame p 1 m K) (i : Fin m) (hi : selected B i = false) :
    before B (i.val+1) = before B i.val := by
  simp [before_slot,address,hi]

theorem Same.address_eq {A B : Frame p 1 m K} (h : Same A B) : address A = address B := by
  funext i
  have hi : ((opened A).2.1 i).1 = ((opened B).2.1 i).1 := congrFun h.2.2 i
  simp only [address,h.selected_eq,hi]

theorem Same.before_eq {A B : Frame p 1 m K} (h : Same A B) (j : ℕ) :
    before A j = before B j := by rw [before,before,h.address_eq]

theorem before_step (B : Frame p 1 m K) (i : Fin m)
    (d : Bool) (c : Choice) (t : ℝ) (x : W k l (2^p) 1) :
    let Y := rawGroups k l 1 d c (before B i.val) t x
    rawGroups k l 1 d c (before B (i.val+1)) t x =
      match address B i with
      | some a => phase (ExteriorHaar.standardHamilton k l 1 d c.1 c.2.1 a) (-t) Y
      | none => Y := by
  intro Y
  rw [before_slot]
  cases address B i <;> rfl

attribute [local irreducible] ExteriorFlow.phase ExteriorFlow.install ExteriorHaar.route ExteriorHaar.routing ExteriorHaar.rawGroups
theorem sweep_exact (B : Frame p 1 m K) (hb : blocked B = false)
    (z : Register (2^p) 1) (hg : ∃ n : ℕ, 2^p = 2^n)
    (d : Bool) (c : Choice) (t : ℝ) (x : W k l (2^p) 1)
    (u : Digits p k) (v : Digits p l) (he : occupied B.q = visit c.1 u v) :
    let R := route k l (routing 1 hg d c)
    (R (phase (install (g:=2^p) k l 1 hg d c).hamilton (-t) x) z).val (u,v) =
      (rawGroups k l 1 d c (addresses B).reverse t (R x) z).val (u,v) := by
  rw [addresses_sorted B hb,he]
  exact sorted_phase z hg d c t x u v

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Flow Sparse Domain
section

/-! Storage along every signed G.1 trajectory. One extra group of K
directory rows suffices even for reversing the call at the last mark.
The ideal point used for that reversal is still in the good subspace. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 1700
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Directory
open ExteriorHaar (W)
open ExteriorJoin.Indexed (Supported evolve_supported guard_supported)
open OriginalAlphabet.PulseAddress (total)
open OriginalAlphabet.PulseAddress.Bank (total_pos)
open HaarDynamics (PulseChoice)
open HaarLoops (States)
open PaddedPhysical (countPower schedule)
open HaarFinalParam (degree)
open HaarTail (capacity)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {k l K j L : ℕ}

def banks (L K : ℕ) := (total L+1)*K

theorem prefix_space (hk : k ≤ K) (hl : l ≤ K) (hg : ∃ b : ℕ, 2^j = 2^b)
    (dual : Bool) (D : Haar.Design (2^j*1)) (ψ : States k l (2^j) 1)
    (L : ℕ) (y u : ℝ) (i : ℕ) (hi : i < total L) (z : Fin D.n) (q : PulseChoice) :
    let x := prefixState hg dual L y u (ready dual D ψ) i z
    let P := discard k l 1 hg dual L q
    ExteriorJoin.Indexed.Supported ((total L-1)*K) (x - P x) := by
  intro x P
  let w := (PaddedPhysical.schedule L dual y).take i
  have hw : w.length ≤ total L-1 := by
    unfold w
    rw [List.length_take]
    omega
  have hx : ExteriorJoin.Indexed.Supported (w.length*K) x := evolve_supported hk hl hg dual D ψ q w u z
  exact (guard_supported hx hg dual (choice q) L (capacity 1 L countPower)
    ((L:ℝ)^degree countPower)).1.mono (Nat.mul_le_mul_right K hw)

attribute [local irreducible] ExteriorFlow.phase ExteriorFlow.install ExteriorJoin.Indexed.Supported
theorem step_space (hL : 0 < L) (hk : k ≤ K) (hl : l ≤ K)
    (hg : ∃ b : ℕ, 2^j = 2^b) (dual : Bool) (q : PulseChoice)
    (x : W k l (2^j) 1) (hx : ExteriorJoin.Indexed.Supported ((total L-1)*K) x)
    (hP : discard k l 1 hg dual L q x = 0) (t : ℝ) :
    let y := phase (generator k l (2^j) 1 dual (choice q)) (-t) x
    ExteriorJoin.Indexed.Supported (total L*K) y ∧ discard k l 1 hg dual L q y = 0 ∧ ‖y‖ = ‖x‖ ∧
    phase (generator k l (2^j) 1 dual (choice q)) (- -t) y = x := by
  intro y
  have hy := hx.generator hk hl dual (choice q) t
  rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (total_pos hL)] at hy
  refine ⟨hy,?_⟩
  let op := install k l 1 hg dual (choice q)
  let step := op.step (install_data (choice q) dual) (install_field (choice q) dual)
  unfold y
  rw [← actual_generator k l 1 hg dual (choice q)]
  change discard k l 1 hg dual L q (step t x) = 0 ∧ ‖step t x‖ = ‖x‖ ∧ step (-t) (step t x) = x
  refine ⟨?_,(step t).norm_map x,?_⟩
  · unfold discard at hP ⊢
    unfold step op
    rw [Physical.bad_step,hP,map_zero]
  · unfold step
    rw [op.step_neg,LinearIsometryEquiv.symm_apply_apply]

theorem capacity_gap (L K : ℕ) : total L*K + K = banks L K := by
  rw [banks,Nat.add_mul,one_mul]

end FourierSchur.ExteriorFlow.Program.Directory

end
end

-- Exterior Sparse Prefix
section

/-! A single intermediate array indexed by the physical storage
addresses and the two data words. The required prefix depends on the
basis label. The array is defined even at overflowing addresses. On
any supported input it starts and ends at the exact routed amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame selected key opened occupied blocked domain)
open PulseSlot.Variable.Flex (asks)
open ExteriorHaar (Register W rawGroups route routing)
open ExteriorFlow (phase install Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p m n K k l : ℕ}

abbrev Label (p m k l : ℕ) := Archive p m × (Digits p k × Digits p l)

variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
  (v : Choice)

def desk (E : Label p m k l) : Frame p 1 m K :=
  make (fun _ => asks (Ask.masked cL cR v.1 E.2.1 E.2.2)) v.2.1 E.1.val E.1.property

theorem desk_occupied (E : Label p m k l) :
    occupied (desk cL cR v E).q = visit v.1 E.2.1 E.2.2 :=
  (Ask.occupied_eq cL cR v.1 E.2.1 E.2.2).trans (requested _ _ _ cL.le cR.le)

def line (d : Bool) (t : ℝ) (x : W k l (2^p) 1) (j : ℕ) (E : Label p m k l) :=
  (rawGroups k l 1 d v (before (desk cL cR v E) j) t x E.1.val).val E.2

theorem line_begin (d : Bool) (t : ℝ) (x : W k l (2^p) 1) (E : Label p m k l) :
    line cL cR v d t x 0 E = (x E.1.val).val E.2 := by
  rw [line,before_zero]
  rfl

theorem line_live (d : Bool) (t : ℝ) {x : W k l (2^p) 1} (hx : Supported n x)
    (hm : n+K ≤ m) (E : Label p m k l) (L : List (Fin (2^p)))
    (h : (rawGroups k l 1 d v L t x E.1.val).val E.2 ≠ 0) :
    blocked (desk cL cR v E) = false := by
  have hu := sweep_mem d v L t (hx.quiet_mem v.1)
  have hs : Small n (visit v.1 E.2.1 E.2.2) E.1.val :=
    Classical.byContradiction fun hz => h (hu _ _ _ hz)
  have he := hs.domain_bound (visit_card v.1 E.2.1 E.2.2 cL.le cR.le) v.2.1 _
    (desk_occupied cL cR v E)
  exact decide_eq_false (Nat.not_lt.mpr (he.trans hm))

theorem line_end (hg : ∃ a : ℕ, 2^p = 2^a) (d : Bool) (t : ℝ) {x : W k l (2^p) 1}
    (hx : Supported n x) (hm : n+K ≤ m) (E : Label p m k l) :
    let R := route k l (routing 1 hg d v)
    line cL cR v d t (R x) m E = (R (phase (install k l 1 hg d v).hamilton (-t) x) E.1.val).val E.2 := by
  intro R
  let B := desk cL cR v E
  rw [line,before_all]
  by_cases hb : blocked B = false
  · exact (sweep_exact B hb E.1.val hg d v t x E.2.1 E.2.2 (desk_occupied cL cR v E)).symm
  have hz (L : List (Fin (2^p))) : (rawGroups k l 1 d v L t (R x) E.1.val).val E.2 = 0 :=
    Classical.byContradiction fun h => hb (line_live cL cR v d t (hx.route _) hm E L h)
  rw [hz]
  exact ((sorted_phase E.1.val hg d v t x E.2.1 E.2.2).trans (hz _)).symm

theorem line_idle (d : Bool) (t : ℝ) (x : W k l (2^p) 1) (i : Fin m)
    (E : Label p m k l) (hi : selected (desk cL cR v E) i = false) :
    line cL cR v d t x (i.val+1) E = line cL cR v d t x i.val E := by
  rw [line,line,before_idle _ i hi]

theorem line_group (d : Bool) (t : ℝ) (x : W k l (2^p) 1) (i : Fin m)
    (E : Label p m k l) (a : Fin (2^p)) (ha : address (desk cL cR v E) i = some a) :
    let Y := rawGroups k l 1 d v (before (desk cL cR v E) i.val) t x
    line cL cR v d t x (i.val+1) E =
      (phase (ExteriorHaar.standardHamilton k l 1 d v.1 v.2.1 a) (-t) Y E.1.val).val E.2 := by
  intro Y
  rw [line,before_live _ i a ha]
  rfl

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Station
section

/-! Sorting the directory determines an address and a history for
each active row. Both are constant on the whole corresponding local
fiber, including coefficient labels not in the initial support. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6100
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Frame selected_iff occupied blocked domain)
open PulseSlot.Variable.Flex (asks)
open ExteriorTint.Local (Fiber Field setWord replace_twice)
open ExteriorFlow (Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m : ℕ} {q w : Bool} {a : Fin (2^p)}

abbrev Raw (p k l : ℕ) := ExteriorTint.Local.Label k l (2^p) 1

def archive (E : Raw p k l) (h : Fits m E.1) : Label p m k l := (⟨E.1,h⟩,E.2)

theorem request_constant (K : ℕ) (z : Fiber k l 1 q w a)
    (u v : Fiber.Payload z) :
    PulseSparse.requests K (w,(Fiber.restore z u).2) =
      PulseSparse.requests K (w,(Fiber.restore z v).2) := by
  cases w
  · exact same_request K a z.2.2.1 z.2.2.2.val u.1 v.1
  exact same_request K a z.2.2.1 z.2.2.2.val u.1 v.1

theorem restore_edit (z : Fiber k l 1 q w a) (u v : Fiber.Payload z) :
    (Fiber.restore z v).1 = edit (Fiber.restore z u).1 q a (v.2 0) := by
  have he : v.2 = fun _ => v.2 0 := funext fun i => congrArg v.2 (show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)))
  change setWord z.1.val q a v.2 = edit (setWord z.1.val q a u.2) q a (v.2 0)
  exact (replace_twice q a z.1.val u.2 v.2).symm.trans
    (congrArg (setWord (setWord z.1.val q a u.2) q a) he)

variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
    (v : Choice) (i : Fin m)

def ticket (a : Fin (2^p)) (E : Raw p k l) : Option (List (Fin (2^p))) :=
  if h : Fits m E.1 then
    let B := desk cL cR v (archive E h)
    if address B i = some a then some (before B i.val) else none
  else none

theorem ticket_spec (a : Fin (2^p)) (E : Raw p k l) (G : List (Fin (2^p))) :
    ticket cL cR v i a E = some G ↔
      ∃ h : Fits m E.1, address (desk cL cR v (archive E h)) i = some a ∧
        before (desk cL cR v (archive E h)) i.val = G := by
  unfold ticket
  by_cases h : Fits m E.1
  · rw [dif_pos h]
    dsimp only
    constructor
    · intro hh
      split at hh
      · rename_i ha
        exact ⟨h,ha,Option.some.inj hh⟩
      contradiction
    rintro ⟨_,ha,hb⟩
    rw [if_pos ha,hb]
  rw [dif_neg h]
  exact ⟨fun e => by contradiction,fun ⟨hf,_⟩ => (h hf).elim⟩

theorem ticket_move (z : Fiber k l 1 v.2.1 v.1 a)
    (u f : Fiber.Payload z) (G : List (Fin (2^p)))
    (ht : ticket cL cR v i a (Fiber.restore z u) = some G) :
    ticket cL cR v i a (Fiber.restore z f) = some G := by
  obtain ⟨h,ha,hG⟩ := (ticket_spec cL cR v i a _ _).mp ht
  let E := Fiber.restore z u
  let J := Fiber.restore z f
  let B := desk cL cR v (archive E h)
  obtain ⟨hs,hk⟩ := (address_spec B i a).mp ha
  obtain ⟨hb,b,hb',he⟩ := (selected_iff B i).mp hs
  have hr : a ∈ occupied B.q := PulseSparse.key_inj (he.symm.trans hk) ▸ hb'
  have hc : (domain B.x B.q).card ≤ m :=
    Nat.le_of_not_gt (of_decide_eq_false hb)
  have hF : Fits m J.1 := by
    rw [show J.1 = edit E.1 v.2.1 a (f.2 0) from restore_edit z u f]
    exact fits_edit h _ _ B.q hr hc _
  let A := desk cL cR v (archive J hF)
  have hq : A.q = B.q := Ask.masked_eq cL cR v.1 J.2.1 E.2.1 J.2.2 E.2.2
    (request_constant K z f u)
  have hd : domain A.x A.q = domain B.x B.q := by
    rw [hq]
    change domain (payloads J.1 v.2.1) B.q = domain (payloads E.1 v.2.1) B.q
    rw [show J.1 = edit E.1 v.2.1 a (f.2 0) from restore_edit z u f]
    exact domain_edit _ _ _ _ _ hr
  have H := same_of_domain hq hd hc
  exact (ticket_spec cL cR v i a _ _).mpr ⟨hF,
    (congrFun H.address_eq i).trans ha,(H.before_eq i.val).trans hG⟩

theorem ticket_constant (z : Fiber k l 1 v.2.1 v.1 a) (u f : Fiber.Payload z) :
    ticket cL cR v i a (Fiber.restore z u) = ticket cL cR v i a (Fiber.restore z f) := by
  cases hu : ticket cL cR v i a (Fiber.restore z u) with
  | some G => exact (ticket_move cL cR v i z u f G hu).symm
  | none =>
    cases hf : ticket cL cR v i a (Fiber.restore z f) with
    | none => rfl
    | some G => exact hu.symm.trans (ticket_move cL cR v i z f u G hf)

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Mass
section

/-! Norm accounting for a coherent physical row. A single directory
position can represent different active groups and different sweep
prefixes in different branches. Split the squared change over the
possible active groups, then sum each contribution on complete fibers.
This proves the intermediate ideal isometry without summing errors
over alphabet labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6250
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open ExteriorHaar (W rawGroups standardHamilton)
open ExteriorTint.Local (Fiber)
open ExteriorFlow (phase Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m : ℕ}
variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
    (v : Choice) (d : Bool) (t : ℝ) (x : W k l (2^p) 1)

def cell (m j : ℕ) (E : Raw p k l) : ℝ :=
  if h : Fits m E.1 then ‖line cL cR v d t x j (archive E h)‖^2 else 0

def flux (i : Fin m) (a : Fin (2^p)) (E : Raw p k l) : ℝ :=
  match ticket cL cR v i a E with
  | none => 0
  | some G =>
    let Y := rawGroups k l 1 d v G t x
    let Z := phase (standardHamilton k l 1 d v.1 v.2.1 a) (-t) Y
    ‖(Z E.1).val E.2‖^2 - ‖(Y E.1).val E.2‖^2

theorem flux_zero (i : Fin m) (a : Fin (2^p)) :
    ∑ E, flux cL cR v d t x i a E = 0 := by
  rw [← Equiv.sum_comp (Fiber.chart k l 1 v.2.1 v.1 a),Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun z _ => ?_
  change ∑ s : Fiber.Payload z, flux cL cR v d t x i a (Fiber.restore z s) = 0
  by_cases hh : Nonempty (Fiber.Payload z)
  · obtain ⟨u⟩ := hh
    cases ht : ticket cL cR v i a (Fiber.restore z u) with
    | none =>
      have hn (s : Fiber.Payload z) := (ticket_constant cL cR v i z s u).trans ht
      simp [flux,hn]
    | some G =>
      have hs (s : Fiber.Payload z) := (ticket_constant cL cR v i z s u).trans ht
      simp only [flux,hs,Finset.sum_sub_distrib]
      rw [fiber_sum,fiber_sum,fiber_norm,sub_self]
  exact Finset.sum_eq_zero fun s _ => (hh ⟨s⟩).elim

theorem flux_row (i : Fin m) (E : Raw p k l) :
    cell cL cR v d t x m (i.val+1) E - cell cL cR v d t x m i.val E =
      ∑ a, flux cL cR v d t x i a E := by
  by_cases h : Fits m E.1
  · let B := desk cL cR v (archive E h)
    simp only [cell,dif_pos h]
    cases ha : address B i with
    | none =>
      have hn (a : Fin (2^p)) : ticket cL cR v i a E = none := by
        rw [ticket,dif_pos h]
        change (if address B i = some a then some (before B i.val) else none) = none
        rw [ha,if_neg (by simp)]
      rw [line,line,before_slot]
      change ‖(rawGroups k l 1 d v ((address B i).toList ++ before B i.val) t x E.1).val E.2‖^2 -
        ‖(rawGroups k l 1 d v (before B i.val) t x E.1).val E.2‖^2 = _
      simp [ha,flux,hn]
    | some a =>
      rw [Finset.sum_eq_single a]
      · have ht := (ticket_spec cL cR v i a E (before B i.val)).mpr ⟨h,ha,rfl⟩
        rw [line_group cL cR v d t x i _ a ha,flux,ht]
        rfl
      · intro b _ hb
        have hn : ticket cL cR v i b E = none := by
          rw [ticket,dif_pos h]
          change (if address B i = some b then some (before B i.val) else none) = none
          rw [ha,if_neg (fun e => hb (Option.some.inj e).symm)]
        rw [flux,hn]
      simp
  simp [cell,flux,ticket,h]

theorem cell_step (i : Fin m) :
    ∑ E, cell cL cR v d t x m (i.val+1) E = ∑ E, cell cL cR v d t x m i.val E := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp only [flux_row]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => flux_zero cL cR v d t x i a

theorem cells_start (hx : Supported m x) :
    ∑ E, cell cL cR v d t x m 0 E = ‖x‖^2 := by
  calc
    _ = ∑ E : Raw p k l, ‖(x E.1).val E.2‖^2 := by
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [cell]
      split
      · rw [line_begin]
        rfl
      · rename_i h
        rw [hx E.1 h]
        change 0 = ‖(0:ℂ)‖^2
        norm_num
    _ = _ := by
      rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      exact (PiLp.norm_sq_eq_of_L2 _ (x z).val).symm

theorem cell_norm (hx : Supported m x) (j : ℕ) (hj : j ≤ m) :
    ∑ E, cell cL cR v d t x m j E = ‖x‖^2 := by
  induction j with
  | zero => exact cells_start cL cR v d t x hx
  | succ j ih => exact (cell_step cL cR v d t x (⟨j,hj⟩ : Fin m)).trans (ih (by omega))

theorem line_norm (hx : Supported m x) (j : ℕ) (hj : j ≤ m) :
    ∑ E : Label p m k l, ‖line cL cR v d t x j E‖^2 = ‖x‖^2 := by
  have he := cell_norm cL cR v d t x hx j hj
  let f : Label p m k l → Raw p k l := fun E => (E.1.val,E.2)
  have hf : Function.Injective f := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x : Raw p k l => x.2) h)
  refine Eq.trans ?_ he
  refine Fintype.sum_of_injective f hf _ _ ?_ ?_
  · intro E h
    exact dif_neg (fun h' : Fits m E.1 => h ⟨archive E h',rfl⟩)
  intro E
  rw [cell,dif_pos (show Fits m (f E).1 from E.1.property)]
  rfl

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Volume
section

/-! At an arbitrary physical address, count exactly the amplitudes
charged to nonempty local invocations. Summing every active block
over every possible address label costs at most one input norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open ExteriorHaar (W rawGroups)
open ExteriorTint.Local (Fiber)
open ExteriorFlow (Choice)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m : ℕ} {q w : Bool} {a : Fin (2^p)}

def anchor (z : Fiber k l 1 q w a) : Fiber.Payload z := (fun _ => 0,fun _ => 0)

variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
    (v : Choice) (i : Fin m) (d : Bool) (t : ℝ) (x : W k l (2^p) 1)

def history (z : Fiber k l 1 v.2.1 v.1 a) :=
  ticket cL cR v i a (Fiber.restore z (anchor z))

def score (z : Fiber k l 1 v.2.1 v.1 a) :=
  ∑ s : Fiber.Payload z,
    if (ticket cL cR v i a (Fiber.restore z s)).isSome
    then cell cL cR v d t x m i.val (Fiber.restore z s) else 0

theorem score_none (z : Fiber k l 1 v.2.1 v.1 a) (h : history cL cR v i z = none) :
    score cL cR v i d t x z = 0 := by
  have hh (s : Fiber.Payload z) := (ticket_constant cL cR v i z s (anchor z)).trans h
  simp [score,hh]

theorem score_some (z : Fiber k l 1 v.2.1 v.1 a)
    {G : List (Fin (2^p))} (h : history cL cR v i z = some G) :
    score cL cR v i d t x z = ‖Fiber.read z (rawGroups k l 1 d v G t x)‖^2 := by
  rw [score,← fiber_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hh := (ticket_constant cL cR v i z s (anchor z)).trans h
  obtain ⟨hs,_,he⟩ := (ticket_spec cL cR v i a _ G).mp hh
  rw [hh,if_pos (show (some G).isSome = true from rfl),cell,dif_pos hs,line,he]
  rfl

theorem score_group (a : Fin (2^p)) :
    ∑ z : Fiber k l 1 v.2.1 v.1 a, score cL cR v i d t x z =
      ∑ E, if (ticket cL cR v i a E).isSome then cell cL cR v d t x m i.val E else 0 := by
  rw [← Equiv.sum_comp (Fiber.chart k l 1 v.2.1 v.1 a),Fintype.sum_sigma]
  rfl

theorem score_label (E : Raw p k l) :
    (∑ a, if (ticket cL cR v i a E).isSome then cell cL cR v d t x m i.val E else 0)
      ≤ cell cL cR v d t x m i.val E := by
  by_cases h : Fits m E.1
  · have hn : 0 ≤ cell cL cR v d t x m i.val E := by
      rw [cell,dif_pos h]
      exact sq_nonneg _
    simp only [ticket,dif_pos h]
    cases ha : address (desk cL cR v (archive E h)) i with
    | none => simpa using hn
    | some a =>
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      simp
  simp [cell,ticket,h]

theorem score_total (hx : Supported m x) :
    (∑ a : Fin (2^p), ∑ z : Fiber k l 1 v.2.1 v.1 a, score cL cR v i d t x z) ≤
      ‖x‖^2 := by
  simp only [score_group]
  rw [Finset.sum_comm,← cell_norm cL cR v d t x hx i.val i.isLt.le]
  exact Finset.sum_le_sum fun E _ => score_label cL cR v i d t x E

end FourierSchur.ExteriorJoin.Indexed

end
end
