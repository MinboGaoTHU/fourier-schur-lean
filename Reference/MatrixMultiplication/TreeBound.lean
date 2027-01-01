import Reference.MatrixMultiplication.Tables
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.TensorPowers.Rate
import Reference.ExteriorPowers.ExteriorFieldGroupsStandard
import Reference.ExteriorPowers.ExteriorFlowBinary
import Reference.ExteriorPowers.ExteriorFlowFlags
import Reference.TensorPowers.Depth
import Reference.Workspace.Ledger
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Uniformity.GeneratedCircuits
import Reference.Interactions.PriceChecked
import Reference.AlphabetCircuits.FanRequest

-- Main Horner Tree Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An integer bound on all levels of the reversible recursion. Searching
with one extra pass guarantees an additive rank gap of at least one.
The algorithm pays only the actual m passes. Neither the coefficient
search nor its time constant needs a comparison of real numbers. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
namespace FourierSchur.MainHorner.Tables

variable {v R m n p q : ℕ} {τ : ℝ}

def treeFactor (v p c : ℕ) := (1+c)*v^p

theorem treeFactor_pos (hv : 0 < v) (p c : ℕ) : 0 < treeFactor v p c := by sorry

theorem tree_bound (hv : 2 ≤ v) (hR : v^2 ≤ R) (hm : 0 < m) (hq : 0 < q)
    (hr : (((m+1)*R:ℕ):ℝ) < (v:ℝ)^((p:ℝ)/q)) (ht : (p:ℝ)/q ≤ τ)
    (c : ℕ) (hn : 0 < n) :
    (Rank.arithmetic v (m*R) c (Nat.clog v n):ℝ) ≤
      (treeFactor v p c:ℝ) * (n:ℝ)^τ := by sorry

theorem searched_tree (hm : 0 < m) (hq : 0 < q)
    (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ) (c : ℕ) (hn : 0 < n) :
    let x := forPasses (m+1) p q hq hp
    (Rank.arithmetic x.1 (m*x.2.1) c (Nat.clog x.1 n):ℝ) ≤
      (treeFactor x.1 p c:ℝ) * (n:ℝ)^τ := by sorry

theorem two_pass_program {k : ℕ} (hk : 0 < k) :
    let x := forPasses 3 (9*k+1) (4*k) (by positivity) (exponent_gt hk)
    let v := x.1
    let R := x.2.1
    2 ≤ v ∧ v^2 ≤ R ∧ 0 < x.2.2.1 ∧
      Rank.ZIdentity x.2.2.1 (table x.2.2.2.1) (table x.2.2.2.2.1) (table x.2.2.2.2.2) ∧
      ∀ c n, 0 < n → (Rank.arithmetic v (2*R) c (Nat.clog v n):ℝ) ≤
        (treeFactor v (9*k+1) c:ℝ) * (n:ℝ)^exponent k := by sorry

end FourierSchur.MainHorner.Tables

end

-- Main Install Coin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    further P (join x z) = (P x && decide (z = zeros 2)) := by sorry

def zeroSlice (x : Space (n+2)) := split (flat n 2) x (zeros 2)

theorem padded (P : Bits n → Bool) (x : Space (n+2)) :
    projection (further P) x = clean n 2 (projection P (zeroSlice x)) := by sorry

theorem zeroSlice_clean (x : Space n) : zeroSlice (clean n 2 x) = x := by sorry

theorem coin_coeff : coeff 2 = (2:ℂ)⁻¹ := by sorry

theorem draw_slice (x : Space n) :
    zeroSlice (run (draw n 2) (clean n 2 x)) = (2:ℂ)⁻¹ • x := by sorry

theorem draw_inverse (n : ℕ) : dagger (draw n 2) = SchurControl.carry n (dagger (transform 2)) := by sorry

theorem inverse_slice (v : Space n) :
    zeroSlice ((run (draw n 2)).symm (clean n 2 v)) = (2:ℂ)⁻¹ • v := by sorry

def diluted (U : UnitaryOn n) : UnitaryOn (n+2) :=
  (extend (flat n 2) U).trans (run (draw n 2))

theorem diluted_front (P : Bits n → Bool) (U : UnitaryOn n) (x : Space n) :
    projection (further P) (diluted U (clean n 2 x)) =
      clean n 2 ((2:ℂ)⁻¹ • projection P (U x)) := by sorry

theorem diluted_back (P : Bits n → Bool) (U : UnitaryOn n) (x : Space n) :
    projection (further P) ((diluted U).symm (clean n 2 x)) =
      clean n 2 ((2:ℂ)⁻¹ • projection P (U.symm x)) := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Iterate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    wave (cleanPair X) t = clean n 2 (wave X t) := by sorry

theorem wave_half (a : ι → ℝ) (X : ι → Space n) (t : ι → ℂ) :
    wave X (band (fun i => a i/2) t) = (2:ℂ)⁻¹ • wave X (band a t) := by sorry

theorem half_norm {x y : Space n} {b : ℝ} (h : ‖x-y‖ ≤ b) :
    ‖clean n 2 ((2:ℂ)⁻¹ • x)-clean n 2 ((2:ℂ)⁻¹ • y)‖ ≤ b := by sorry

theorem Sector.dilute (h : Sector P Q U X Y a δ) :
    Sector (further P) (further Q) (diluted U) (cleanPair X) (cleanPair Y)
      (fun i => a i/2) δ := by sorry

def more (P Q : Bits n → Bool) (U : UnitaryOn n) :=
  walk (further P) (further Q) (diluted U)

theorem Sector.one_more (h : Sector P Q U X Y a δ) :
    Sector (further P) (further Q) (more P Q U) (cleanPair X) (cleanPair Y)
      (fun i => boost (a i)) (15*δ) := by sorry

def width (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ) n (fun _ u => u + 2)

theorem width_at_succ (n j : ℕ) : width n (j+1) = width n j + 2 := by sorry

theorem width_eq (n j : ℕ) : width n j = n+2*j := by sorry

def active (P : Bits n → Bool) : (j : ℕ) → Bits (width n j) → Bool
  := Nat.rec (motive:=fun j => Bits (width n j) → Bool) P (fun _ prev => further prev)

def cleanList (X : ι → Space n) : (j : ℕ) → ι → Space (width n j)
  := Nat.rec (motive:=fun j => ι → Space (width n j)) X (fun _ prev => cleanPair prev)

def evolved (P Q : Bits n → Bool) (U : UnitaryOn n) : (j : ℕ) → UnitaryOn (width n j)
  := Nat.rec (motive:=fun j => UnitaryOn (width n j)) U
    (fun j prev => more (active P j) (active Q j) prev)

theorem Sector.powers (h : Sector P Q U X Y a δ) (j : ℕ) :
    Sector (active P j) (active Q j) (evolved P Q U j)
      (cleanList X j) (cleanList Y j) (fun i => gain (a i) j) (15^j*δ) := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Converge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖x-y‖^2 ≤ 2*ε := by sorry

theorem difference (Y : ι → Space n) (a : ι → ℝ) (t : ι → ℂ) :
    wave Y t - wave Y (band a t) = wave Y (band (fun i => 1-a i) t) := by sorry

theorem size_bound (he : 0 ≤ ε) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ ε) (t : ι → ℂ) :
    size (band a t) ≤ ε * size t := by sorry

theorem clean_norm (X : ι → Space n) (j : ℕ) (t : ι → ℂ) :
    ‖wave (cleanList X j) t‖ = ‖wave X t‖ := by sorry

theorem add_errors {x y z : Space n} (h : ‖x-y‖ ≤ ε) (g : ‖y-z‖ ≤ δ) :
    ‖x-z‖ ≤ ε+δ := by sorry

attribute [local irreducible] rounds evolved cleanList gain width
theorem Sector.converge (h : Sector P Q U X Y a δ) (ha : ∀ i, 15/16 ≤ a i)
    (hx : ∀ t, ‖wave X t‖ = size t) (hy : ∀ t, ‖wave Y t‖ = size t)
    (p : ℕ) {t : ι → ℂ} (ht : size t = 1) :
    ‖evolved P Q U (rounds p) (wave (cleanList X (rounds p)) t) -
        wave (cleanList Y (rounds p)) t‖^2 ≤
      2*(15^rounds p * δ) + ((2:ℝ)^p)⁻¹ ^ 2 := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Exterior Sparse Growth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (localField k l 1 q a i j x z).val (u,v) = 0 := by sorry

theorem coupled (hx : x ∈ quiet k l p m w) (q : Bool) (a : Fin (2^p))
    (i j i' j' : Row 1) :
    localData (standardData k l (2^p) 1 false w) a i j
      (localField k l 1 q a i' j' x) ∈ quiet k l p m w := by sorry

theorem generator_mem (hx : x ∈ quiet k l p m w) (d q : Bool) (a : Fin (2^p)) :
    standardHamilton k l 1 d w q a x ∈ quiet k l p m w := by sorry

theorem phase_invariant {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (S : Submodule ℂ E)
    (H : E →L[ℂ] E) (hH : ∀ {y}, y ∈ S → H y ∈ S) (t : ℝ) {x : E} (hx : x ∈ S) :
    phase H t x ∈ S := by sorry

attribute [local irreducible] ExteriorFlow.phase ExteriorHaar.standardHamilton ExteriorFlow.install quiet

theorem local_mem (hx : x ∈ quiet k l p m w) (d q : Bool) (a : Fin (2^p)) (t : ℝ) :
    phase (standardHamilton (g:=2^p) k l 1 d w q a) t x ∈ quiet k l p m w := by sorry

theorem sweep_mem (d : Bool) (v : Choice) (L : List (Fin (2^p))) (t : ℝ)
    (hx : x ∈ quiet k l p m v.1) :
    ExteriorHaar.rawGroups k l 1 d v L t x ∈ quiet k l p m v.1 := by sorry

theorem Supported.route {x : W k l (2^p) 1} (hx : Supported m x)
    (P : HaarPulse.Pulse (2^p) 1) : Supported m (ExteriorHaar.route k l P x) := by sorry

theorem Supported.unroute {x : W k l (2^p) 1} (hx : Supported m x)
    (P : HaarPulse.Pulse (2^p) 1) : Supported m (ExteriorHaar.unroute k l P x) := by sorry

theorem Supported.sweep (hx : Supported m x) (hk : k ≤ K) (hl : l ≤ K)
    (d : Bool) (v : Choice) (L : List (Fin (2^p))) (t : ℝ) :
    Supported (m+K) (ExteriorHaar.rawGroups k l 1 d v L t x) := by sorry

attribute [local irreducible] Supported ExteriorHaar.route ExteriorHaar.unroute
theorem Supported.pulse (hx : Supported m x) (hk : k ≤ K) (hl : l ≤ K)
    (hg : ∃ b : ℕ, 2^p = 2^b) (d : Bool) (v : Choice) (t : ℝ) :
    Supported (m+K) (phase (ExteriorFlow.install (g:=2^p) k l 1 hg d v).hamilton (-t) x) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    restrictRows k l p m x z = if Fits m z then x z else 0 := by sorry

theorem supported_iff : Supported m x ↔ restrictRows k l p m x = x := by sorry

theorem Supported.mono (hx : Supported m x) {n : ℕ} (hn : m ≤ n) : Supported n x := by sorry

theorem Supported.sub {y : W k l (2^p) 1} (hx : Supported m x) (hy : Supported m y) :
    Supported m (x - y) := by sorry

theorem Supported.bad (hx : Supported m x) (hg : ∃ b : ℕ, 2^p = 2^b)
    (d : Bool) (v : Choice) (L b : ℕ) (M : ℝ) :
    Supported m ((install k l 1 hg d v).bad (install_data v d) L b M x) := by sorry

theorem Supported.generator (hx : Supported m x) (hk : k ≤ K) (hl : l ≤ K)
    (d : Bool) (v : Choice) (t : ℝ) :
    Supported (m+K) (phase (ExteriorFlow.generator k l (2^p) 1 d v) (-t) x) := by sorry

theorem trajectory_supported (hk : k ≤ K) (hl : l ≤ K)
    (d : Bool) (D : Haar.Design (2^p*1)) (v : ℕ → Choice) (t : ℕ → ℝ)
    (h : ℕ) (ψ : States k l (2^p) 1) (z : Fin D.n) :
    Supported (h*K) (ExteriorFlow.trajectory d D v t h ψ z) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Skip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    coefficient z u v (localData (standardData k l (2^p) 1 false w) a i j x) = 0 := by sorry

theorem term_absent (ha : a ∉ visit w u v) (z : Register (2^p) 1) (d q : Bool)
    (x : W k l (2^p) 1) :
    coefficient z u v (standardHamilton k l 1 d w q a x) = 0 := by sorry

theorem inactive_phase {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (P : E →L[ℂ] ℂ) (H : E →L[ℂ] E)
    (h : ∀ y, P (H y) = 0) (t : ℝ) (x : E) : P (phase H t x) = P x := by sorry

attribute [local irreducible] ExteriorFlow.phase ExteriorHaar.standardHamilton coefficient
theorem step_absent (ha : a ∉ visit w u v) (z : Register (2^p) 1) (d q : Bool)
    (t : ℝ) (x : W k l (2^p) 1) :
    coefficient z u v (phase (standardHamilton k l 1 d w q a) t x) = coefficient z u v x := by sorry

theorem skip_absent (z : Register (2^p) 1) (d : Bool) (c : Choice)
    (t : ℝ) (x : W k l (2^p) 1) (G L : List (Fin (2^p)))
    (hG : ∀ a ∈ G, a ∉ visit c.1 u v) :
    coefficient z u v (rawGroups k l 1 d c (G ++ L) t x) =
      coefficient z u v (rawGroups k l 1 d c L t x) := by sorry

attribute [local irreducible] ExteriorFlow.install ExteriorHaar.route ExteriorHaar.routing
theorem only_requested (z : Register (2^p) 1) (hg : ∃ n : ℕ, 2^p = 2^n)
    (d : Bool) (c : Choice) (t : ℝ) (x : W k l (2^p) 1)
    (L : List (Fin (2^p))) (hL : L.Nodup) (hm : ∀ a, a ∈ L ↔ a ∈ visit c.1 u v) :
    let R := route k l (routing 1 hg d c)
    (R (phase (install (g:=2^p) k l 1 hg d c).hamilton (-t) x) z).val (u,v) =
      (rawGroups k l 1 d c L t (R x) z).val (u,v) := by sorry

theorem sorted_phase (z : Register (2^p) 1) (hg : ∃ n : ℕ, 2^p = 2^n)
    (d : Bool) (c : Choice) (t : ℝ) (x : W k l (2^p) 1)
    (u : Digits p k) (v : Digits p l) :
    let R := route k l (routing 1 hg d c)
    let L := ((visit c.1 u v).sort (· ≤ ·)).reverse
    (R (phase (install (g:=2^p) k l 1 hg d c).hamilton (-t) x) z).val (u,v) =
      (rawGroups k l 1 d c L t (R x) z).val (u,v) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (Duhamel.evolve (E:=Total k l (2^p) 1 D.n) (grid k l 1 D.n hg d) w u (ready d D ψ) z) := by sorry

attribute [local irreducible] Supported ExteriorFlow.install ExteriorFlow.phase
theorem guard_supported {x : W k l (2^p) 1} (hx : Supported m x)
    (hg : ∃ b : ℕ, 2^p = 2^b) (d : Bool) (v : Choice) (L b : ℕ) (M : ℝ) :
    let P := (install k l 1 hg d v).bad (install_data v d) L b M
    Supported m (x - P x) ∧ P (x - P x) = 0 := by sorry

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
      rawGroups k l 1 d v G t (R y) = R y' := by sorry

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
          ∃! i, selected F i = true ∧ (opened F).2.1 i = (PulseSparse.key j,payloads s side j) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Main Space Print Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem triple_code (x : Instance) : triple (code x) = x := by sorry

theorem code_triple (j : ℕ) : code (triple j) = j := by sorry

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem code_fast {x : ℕ → Instance} (hx : Fast x) : Fast (fun j => code (x j)) := by sorry

def binary (U : ∀ x, Circuit (W x)) (j : ℕ) : Σ n, Circuit n :=
  ⟨W (triple j),U (triple j)⟩

theorem binary_printed (hw : Fast (fun j => W (triple j)))
    (hu : Uniform params W U) : Printed (binary U) := by sorry

def entry (U : ∀ x, Circuit (W x)) (x : Instance) (rev : Bool) :=
  directed (binary U (code x)) rev

theorem entry_width (U : ∀ x, Circuit (W x)) (x : Instance) (rev : Bool) :
    (entry U x rev).1 = W x := by sorry

theorem entry_length (U : ∀ x, Circuit (W x)) (x : Instance) (rev : Bool) :
    (entry U x rev).2.length = (U x).length := by sorry

theorem enumeration (a s v : ℕ) :
    (List.range (count a s)).map (lookup a s v) = keys a s v := by sorry

def stream (U : ∀ x, Circuit (W x)) (a s v : ℕ) (hn : 0<n)
    (off : ℕ → ℕ) (rev : ℕ → Bool) :=
  marked hn (count a s) off (fun j => entry U (lookup a s v j) (rev j))

theorem stream_printed (hw : Fast (fun j => W (triple j))) (hu : Uniform params W U)
    {off : ℕ → ℕ → ℕ} {rev : ℕ → ℕ → Bool}
    (ha : Fast A) (hs : Fast S) (he : Small E) (hh : Fast H)
    (hn : ∀ q, 0<H q) (ho : Fast (atIndex off)) (hr : Fast (atIndex rev)) :
    Printed (fun q => ⟨H q,stream U (A q) (S q) (E q) (hn q) (off q) (rev q)⟩) := by sorry

theorem stream_run (U : ∀ x, Circuit (W x)) (a s v : ℕ) (hn : 0<n)
    (off : ℕ → ℕ) (rev : ℕ → Bool) (z : Space n) :
    run (stream U a s v hn off rev) z =
      run (tape n (count a s) off (fun j => entry U (lookup a s v j) (rev j))) z := by sorry

theorem stream_length (U : ∀ x, Circuit (W x)) (a s v : ℕ) (hn : 0<n)
    (off : ℕ → ℕ) (rev : ℕ → Bool)
    (fit : ∀ j<count a s, off j + W (lookup a s v j) ≤ n) :
    (stream U a s v hn off rev).length =
      ((keys a s v).map (fun x => (U x).length)).sum + 2*count a s := by sorry

end FourierSchur.MainInstall.TensorStream

end
end

-- Main Space Print Tensor Source
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun j => width B (triple j)) := by sorry

theorem stride_fast (hm : Fast M) (ht : Fast T) (hx : Fast X) :
    Fast (fun q => segmentSize (radius (M q) (T q)) (X q:ℝ)) := by sorry

theorem narrow {U : ∀ x, Circuit (width B x)}
    (hb : Fast (fun j => B (triple j))) (hu : Uniform params (width B) U)
    {off : ℕ → ℕ → ℕ} {rev : ℕ → ℕ → Bool}
    (hm : Fast M) (ht : Fast T) (hx : Fast X)
    (ha : Fast A) (he : Small E) (hh : Fast H)
    (hn : ∀ q, 0<H q) (ho : Fast (atIndex off)) (hr : Fast (atIndex rev)) :
    Printed (fun q => ⟨H q,stream U (A q)
      (segmentSize (radius (M q) (T q)) (X q:ℝ)) (E q) (hn q) (off q) (rev q)⟩) := by sorry

end FourierSchur.MainInstall.TensorStream

end
end

-- Exterior Flow Orbit Stride
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem root_next (k b : ℕ) : root (k+1) b = Nat.sqrt (root k b) := by sorry

def size (k b : ℕ) := b^2 / root k b
def widthAt (k z : ℕ) := size k (OriginalAlphabet.Fan.Request.dim z)
def loss (k : ℕ) := (1/2:ℝ)^k

theorem root_fast (k : ℕ) : Fast (root k) := by sorry

theorem size_fast (k : ℕ) : Fast (size k) := by sorry

attribute [local irreducible] EffectiveLibraryBits.Fast OriginalAlphabet.Fan.Request.input Nat.unpair
section
attribute [local irreducible] OriginalAlphabet.Fan.Request.dim size
theorem width_fast (k : ℕ) : Fast (widthAt k) := by sorry

end

theorem loss_pos (k : ℕ) : 0 < loss k := by sorry

theorem loss_le (k : ℕ) : loss k ≤ 1 := by sorry

theorem root_range (k b : ℕ) :
    (root k b:ℝ) ≤ (b:ℝ)^loss k ∧ (b:ℝ)^loss k < root k b + 1 := by sorry

theorem root_bounds (k : ℕ) (hb : 1 ≤ b) : 1 ≤ root k b ∧ root k b ≤ b := by sorry

theorem size_pos (k : ℕ) (hb : 1 ≤ b) : 1 ≤ size k b := by sorry

theorem size_le (k b : ℕ) : size k b ≤ b^2 := by sorry

theorem size_upper (k : ℕ) (hb : 1 ≤ b) :
    (size k b:ℝ) ≤ 2*(b:ℝ)^(2-loss k) := by sorry

theorem size_lower (k : ℕ) (hb : 1 ≤ b) :
    (b:ℝ)^2 ≤ (size k b:ℝ)*(2*(b:ℝ)^loss k) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end
