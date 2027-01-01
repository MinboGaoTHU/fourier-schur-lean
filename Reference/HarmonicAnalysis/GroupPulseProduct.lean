import Reference.HarmonicAnalysis.HaarFinalTraceGroup
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.HarmonicAnalysis.HermiteState

-- Group Pulse Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Finite products of the physical group evolutions

Differentiate the product on the common invariant domain, retaining
the domain topology in the difference quotients. Uniqueness for the
skew generator identifies this product with the actual pulse (7.4).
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

section Product
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {A B : Module.End ℂ E} {T : I → Module.End ℂ E}

theorem forward_deriv (G : Flow A) {f : ℝ → E} (h : ∀ t, HasDerivAt f (B (f t)) t)
    (hc : ∀ t, Commute B (op G t)) (t : ℝ) :
    HasDerivAt (fun s => G.U s (f s)) ((A+B) (G.U t (f t))) t := by sorry

theorem flows_commute (G : Flow A) (H : Flow B) (s t : ℝ)
    (hc : Commute A (op H t)) : Commute (op G s) (op H t) := by sorry

def groupProduct (R : I → E ≃ₗᵢ[ℂ] E) : List I → E ≃ₗᵢ[ℂ] E
  | [] => LinearIsometryEquiv.refl ℂ E
  | i :: is => (groupProduct R is).trans (R i)

omit [IsScalarTower ℝ ℂ E] in
theorem groupProduct_zero (G : ∀ i, Flow (T i)) (is : List I) (x : E) :
    groupProduct (fun i => (G i).U 0) is x = x := by sorry

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem list_sum_commute (A : Module.End ℂ E) (h : ∀ i, Commute (T i) A) (is : List I) :
    Commute (is.map T).sum A := by sorry

theorem groupProduct_deriv (G : ∀ i, Flow (T i))
    (hc : ∀ i j t, Commute (T i) (op (G j) t)) (is : List I) (x : E) (t : ℝ) :
    HasDerivAt (fun s => groupProduct (fun i => (G i).U s) is x)
      ((is.map T).sum (groupProduct (fun i => (G i).U t) is x)) t := by sorry

theorem groupProduct_eq [Fintype I] (G : ∀ i, Flow (T i))
    (hc : ∀ i j t, Commute (T i) (op (G j) t)) (H : Flow A) (h : ∑ i, T i = A)
    (x : E) (t : ℝ) :
    groupProduct (fun i => (G i).U t) univ.toList x = H.U t x := by sorry

end Product

theorem blockFlow_commute (k l : ℕ) (p : Pulse g r) (a d : Fin g) (s t : ℝ) :
    Commute (op (blockFlow k l p a) s) (op (blockFlow k l p d) t) := by sorry

theorem physical_factorization (p : Pulse g r) (t : ℝ) (x : W k l g r) :
    groupProduct (fun a => (blockFlow k l p a).U t) univ.toList x = (p.groupH k l).U t x := by sorry

end FourierSchur.HaarTail

end
end

-- Pulse Coordinate Compressed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. The full group generator in the 2r-letter coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCoordinate
open HaarLoops HaarPulse Pulse HaarTail FockDomain HaarTrace Finset
open scoped Classical TensorProduct Matrix.Norms.L2Operator
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g r k l : ℕ}

theorem read_data (q : Bool) (u : Point g r) (A : Op H) (v : Domain H g r) :
    read q u (dataMap H g r A v) = A (read q u v) := by sorry

theorem outside_group (a : Fin g) (i : Alphabet g r)
    (h : i ∉ Set.range (letter r a)) : i.2.1 ≠ a := by sorry

theorem group_sum {R : Type} [AddCommMonoid R] (a : Fin g) (f : Alphabet g r → R)
    (hf : ∀ i, i.2.1 ≠ a → f i = 0) :
    ∑ i, f i = ∑ i : Fin (2*r), f (letter r a i) := by sorry

def slot (r : ℕ) (a : Fin g) (i : Fin (2*r)) := letterIndex (letter r a i)

theorem compressed (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    blockH k l p a = ∑ i : Fin (2*r), ∑ j : Fin (2*r),
      dataMap _ g r (p.inBasis k l (slot r a i) (slot r a j)) *
        p.Z k l (slot r a i) (slot r a j) := by sorry

def blockAction (k l : ℕ) (p : Pulse g r) (a : Fin g) (u : Point g r) :
    Op (States k l g r) :=
  (-Complex.I) • ∑ i : Fin (2*r), ∑ j : Fin (2*r),
    block p a u i j • p.inBasis k l (slot r a i) (slot r a j)

theorem continuous_action (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Continuous (blockAction k l p a) := by sorry

theorem read_blockOp (p : Pulse g r) (a : Fin g) (u : Point g r) (v : D k l g r) :
    read p.momentum u ((blockOp k l p a).val v) =
      blockAction k l p a u (read p.momentum u v) := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Group Pulse Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Skip precisely the groups with more than b² letters

Each factor is controlled by its own group flag. For every joint
pattern of length flags, the resulting pulse equals the product with
time zero on flagged groups and the original time on all other groups.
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

theorem blockFlag_apply (k l : ℕ) (p : Pulse g r) (b : ℕ) (a d : Fin g) (t : ℝ)
    (x : W k l g r) :
    tooLong k l p b a ((blockFlow k l p d).U t x) =
      (blockFlow k l p d).U t (tooLong k l p b a x) := by sorry

def guardedBlock (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) :
    W k l g r ≃ₗᵢ[ℂ] W k l g r where
  toLinearMap := guarded (tooLong k l p b a) ((blockFlow k l p a).U t)
  invFun := guarded (tooLong k l p b a) ((blockFlow k l p a).U (-t))
  left_inv := (tooLong_flag k l p b a).guarded_inverse (blockFlag_apply k l p b a a t)
    _ (cancel (blockFlow k l p a) t)
  right_inv := (tooLong_flag k l p b a).guarded_inverse (blockFlag_apply k l p b a a (-t))
    _ (fun x => by rw [← Flow.add,add_neg_cancel,Flow.zero])
  norm_map' := (tooLong_flag k l p b a).guarded_norm (blockFlag_apply k l p b a a t)

theorem guardedBlock_apply (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (x : W k l g r) :
    guardedBlock k l p b t a x =
      (blockFlow k l p a).U t (x - tooLong k l p b a x) + tooLong k l p b a x := by sorry

theorem guardedBlock_branches (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (x : W k l g r) :
    (tooLong k l p b a x = 0 → guardedBlock k l p b t a x = (blockFlow k l p a).U t x) ∧
    (tooLong k l p b a x = x → guardedBlock k l p b t a x = x) := by sorry

theorem guardedBlock_flag (p : Pulse g r) (b : ℕ) (t : ℝ) (a d : Fin g) (x : W k l g r) :
    tooLong k l p b a (guardedBlock k l p b t d x) =
      guardedBlock k l p b t d (tooLong k l p b a x) := by sorry

theorem guardedBlock_commute (p : Pulse g r) (b : ℕ) (s t : ℝ) (a d : Fin g)
    (x : W k l g r) :
    guardedBlock k l p b s a (guardedBlock k l p b t d x) =
      guardedBlock k l p b t d (guardedBlock k l p b s a x) := by sorry

def groupedPulse (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) :
    W k l g r ≃ₗᵢ[ℂ] W k l g r :=
  groupProduct (guardedBlock k l p b t) univ.toList

theorem groupProduct_flag (p : Pulse g r) (b : ℕ) (t : ℝ) (is : List (Fin g)) (a : Fin g)
    (x : W k l g r) :
    tooLong k l p b a (groupProduct (guardedBlock k l p b t) is x) =
      groupProduct (guardedBlock k l p b t) is (tooLong k l p b a x) := by sorry

theorem groupedPulse_flag (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (x : W k l g r) :
    tooLong k l p b a (groupedPulse k l p b t x) =
      groupedPulse k l p b t (tooLong k l p b a x) := by sorry

theorem groupedPulse_pattern (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r)
    (bad : Fin g → Prop) [DecidablePred bad] (hx : ∀ a, tooLong k l p b a x = if bad a then x else 0) :
    groupedPulse k l p b t x =
      groupProduct (fun a => (blockFlow k l p a).U (if bad a then 0 else t)) univ.toList x := by sorry

theorem groupedPulse_counts (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r)
    (z : Fin g → ℝ) (n : Fin g → ℕ) (hz : ∀ a, |z a| = (n a:ℝ))
    (hx : ∀ a, groupNumber k l p a x = (z a:ℂ) • x) :
    groupedPulse k l p b t x =
      groupProduct (fun a => (blockFlow k l p a).U (if b^2 < n a then 0 else t)) univ.toList x := by sorry

theorem kill_kept {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {bad : I → Module.End ℂ U} (hp : ∀ i, Flag (bad i)) (hc : ∀ i j, Commute (bad i) (bad j))
    (is : List I) {i : I} (hi : i ∈ is) (x : U) : bad i (keep bad is x) = 0 := by sorry

theorem groupedPulse_good (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r)
    (hx : overflow k l p b x = 0) :
    groupedPulse k l p b t x = (p.groupH k l).U t x := by sorry

end FourierSchur.HaarTail

end
end

-- Group Pulse Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Routing and the literal length flags

A strict spectral length cut on the full invariant domain is the
lift of the ordinary data flag. After the prescribed basis change,
this flag simply tests the number of positions in the chosen group.
This holds for superpositions, without an eigenvector hypothesis.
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

section Spectral
variable {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]

theorem Sectors.read_high {N : Module.End ℂ E} (S : Sectors N) (f : E →ₗ[ℂ] ℂ)
    (d : ℝ) (hf : ∀ x, f (N x) = (d:ℂ) * f x) (B : ℝ) (x : E) :
    f (S.high B x) = if B < |d| then f x else 0 := by sorry

variable [FiniteDimensional ℂ E]

theorem lift_spectral_flag (F : HaarTrace.Op E →ₐ[ℂ] Module.End ℂ U) (A : HaarTrace.Op E)
    (S : Sectors (restrictMap E A)) (T : Sectors (F A))
    (hp : ∀ x y, ⟪F A x,y⟫_ℂ = ⟪x,F A y⟫_ℂ) (B : ℝ) :
    T.high B = F (LinearMap.toContinuousLinearMap (S.high B)) := by sorry

end Spectral

def routeSectors (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Sectors (restrictMap (States k l g r) (groupData k l p a)) :=
  decompose (restrictMap _) (groupData k l p a) (groupData_self k l p a)

def routeFlag (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) : HaarTrace.Op (States k l g r) :=
  LinearMap.toContinuousLinearMap ((routeSectors k l p a).high ((b:ℝ)^2))

theorem routeFlag_lift (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) :
    tooLong k l p b a = liftData (States k l g r) g r (routeFlag k l p b a) := by sorry

def routeRead (p : Pulse g r) (x : PairWords k l g r) : States k l g r →ₗ[ℂ] ℂ where
  toFun v := (routeBasis k l p v).val x
  map_add' u v := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

theorem routeFlag_read (p : Pulse g r) (b : ℕ) (a : Fin g) (v : States k l g r)
    (x : PairWords k l g r) :
    (routeBasis k l p (routeFlag k l p b a v)).val x =
      if b^2 < routeCount p a x then (routeBasis k l p v).val x else 0 := by sorry

end FourierSchur.HaarTail

end
end

-- Pulse Coordinate Evolution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Joint coordinate readout of a physical group and its flag
These are exact identities on the invariant domain, for either quadrature
and both word orientations. They do not discard overflow amplitudes.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 340000
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {g r k l : ℕ}

theorem blockFlow_ae (p : Pulse g r) (a : Fin g) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T ((blockFlow k l p a).U t v) u =
      orbit (blockAction k l p a u) t (T v u) := by sorry

theorem data_ae {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : Bool) (A : HaarTrace.Op H) (v : (filtration H g r).V) :
    let T := seen (B:=Waves H g r) (filtration H g r) (measureBasis (g:=g) (r:=r) q)
    ∀ᵐ u ∂volume, T (liftData H g r A v) u = A (T v u) := by sorry

theorem length_ae (p : Pulse g r) (a : Fin g) (b : ℕ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T (tooLong k l p b a v) u = routeFlag k l p b a (T v u) := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual block generator in (7.4) is real-linear and skew-adjoint
at every point, with arbitrary pulse phase and data orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.SchwartzBounds
open HaarLoops hiding block
open HaarPulse Pulse PulseCoordinate HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r : ℕ} (k l : ℕ) (p : Pulse g r) (a : Fin g)

theorem scalar_add (u v : Point g r) (m : Mode g r) :
    scalar p (u+v) m = scalar p u m + scalar p v m := by sorry

theorem scalar_real (s : ℝ) (u : Point g r) (m : Mode g r) :
    scalar p (s • u) m = s • scalar p u m := by sorry

theorem block_add (u v : Point g r) (i j : Fin (2*r)) :
    block p a (u+v) i j = block p a u i j + block p a v i j := by sorry

theorem block_real (s : ℝ) (u : Point g r) (i j : Fin (2*r)) :
    block p a (s • u) i j = s • block p a u i j := by sorry

def generator : Point g r →L[ℝ] Op (States k l g r) where
  toFun := blockAction k l p a
  map_add' u v := by
    simp only [blockAction,block_add,add_smul,sum_add_distrib,smul_add]
  map_smul' s u := by
    simp only [blockAction,block_real,RingHom.id_apply,smul_assoc,smul_sum]
    simp only [smul_comm (-Complex.I) s]
  cont := continuous_action k l p a

theorem sum_skew {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (T : Fin n → Fin n → Op H) (hT : ∀ i j, star (T i j) = T j i) :
    star ((-Complex.I) • ∑ i, ∑ j, A i j • T i j) =
      -((-Complex.I) • ∑ i, ∑ j, A i j • T i j) := by sorry

theorem generator_star (u : Point g r) :
    star (blockAction k l p a u) = -blockAction k l p a u := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Multiplier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact compatibility of (7.4) with the continuous automorphism on
Schwartz functions in the selected quadrature coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory PulseCoordinate
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

abbrev Test (k l g r : ℕ) := SchwartzMap (Point g r) (States k l g r)

def Represents (q : Bool) (v : W k l g r) (f : Test k l g r) : Prop :=
  ∀ᵐ u ∂volume, basisMap k l g r q v u = f u

def localPulse (k l : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) :
    Test k l g r ≃L[ℂ] Test k l g r :=
  automorphism (generator k l p a) (generator_star k l p a) t

theorem localPulse_at (p : Pulse g r) (a : Fin g) (t : ℝ)
    (f : Test k l g r) (u : Point g r) :
    localPulse k l p a t f u = orbit (blockAction k l p a u) t (f u) := by sorry

theorem localPulse_read (p : Pulse g r) (a : Fin g) (t : ℝ)
    {v : W k l g r} {f : Test k l g r} (hf : Represents p.momentum v f) :
    Represents p.momentum ((blockFlow k l p a).U t v) (localPulse k l p a t f) := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Composing the coordinate automorphisms in physical group order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory PulseCoordinate
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

def localProduct (k l : ℕ) (p : Pulse g r) (t : ℝ) :
    List (Fin g) → Test k l g r ≃L[ℂ] Test k l g r
  | [] => ContinuousLinearEquiv.refl ℂ _
  | a :: as => (localProduct k l p t as).trans (localPulse k l p a t)

theorem localProduct_read (p : Pulse g r) (t : ℝ) (as : List (Fin g))
    {v : W k l g r} {f : Test k l g r} (hf : Represents p.momentum v f) :
    Represents p.momentum (groupProduct (fun a => (blockFlow k l p a).U t) as v)
      (localProduct k l p t as f) := by sorry

def inBasis (k l : ℕ) (p : Pulse g r) (t : ℝ) :
    Test k l g r ≃L[ℂ] Test k l g r :=
  localProduct k l p t Finset.univ.toList

theorem inBasis_read (p : Pulse g r) (t : ℝ)
    {v : W k l g r} {f : Test k l g r} (hf : Represents p.momentum v f) :
    Represents p.momentum ((p.groupH k l).U t v) (inBasis k l p t f) := by sorry

theorem orbit_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (h : star A = -A) (t : ℝ) (x : H) :
    ‖orbit A t x‖ = ‖x‖ := by sorry

theorem localProduct_norm (p : Pulse g r) (t : ℝ) (as : List (Fin g))
    (f : Test k l g r) (u : Point g r) :
    ‖localProduct k l p t as f u‖ = ‖f u‖ := by sorry

theorem inBasis_norm (p : Pulse g r) (t : ℝ) (f : Test k l g r) :
    ‖(inBasis k l p t f).toLp 2‖ = ‖f.toLp 2‖ := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 7.1 after (7.4). Every physical pulse, in a single common
position representation, acts by a continuous automorphism of the entire
Schwartz space. Momentum pulses use angular Fourier conjugation. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory PulseCoordinate
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

def chooseBasis (k l g r : ℕ) (q : Bool) :=
  switch (Axis g r) (States k l g r) q

def pulse (k l : ℕ) (p : Pulse g r) (t : ℝ) :=
  transport (A:=Axis g r) (V:=States k l g r) p.momentum (inBasis k l p t)

def domain (k l g r : ℕ) : Set (W k l g r) :=
  {v | ∃ f : Test k l g r, Represents false v f}

theorem all_seminorms (p : Pulse g r) (t : ℝ) (f : Test k l g r) (i j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Point g r,
      ‖u‖^i * ‖iteratedFDeriv ℝ j (pulse k l p t f) u‖ ≤ C := by sorry

theorem domain_dense (k l g r : ℕ) : Dense (domain k l g r) := by sorry

theorem Represents.toLp {q : Bool} {v : W k l g r} {f : Test k l g r}
    (hf : Represents q v f) : basisMap k l g r q v = f.toLp 2 := by sorry

def hilbertPulse (k l : ℕ) (p : Pulse g r) (t : ℝ) :=
  unitaryTransport (A:=Axis g r) (V:=States k l g r) p.momentum
    (inBasis k l p t) (inBasis_norm p t)

/-- For each actual pulse every Schwartz representative is propagated by a
continuous Schwartz automorphism, and the entire Schwartz range in L² is invariant. -/
theorem full_schwartz (k l : ℕ) (p : Pulse g r) (t : ℝ) :
    Realization (A:=Axis g r) (V:=States k l g r) p.momentum (inBasis k l p t)
      (pulse k l p t) (hilbertPulse k l p t) := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The Schwartz operator and its L² extension intertwine the actual
Fock evolution, in a common position representation for both pulse types. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory PulseCoordinate
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

theorem chooseBasis_iff (q : Bool) (v : W k l g r) (f : Test k l g r) :
    Represents false v f ↔ Represents q v (chooseBasis k l g r q f) := by sorry

theorem pulse_read (p : Pulse g r) (t : ℝ)
    {v : W k l g r} {f : Test k l g r} (hf : Represents false v f) :
    Represents false ((p.groupH k l).U t v) (pulse k l p t f) := by sorry

/-- Invariance in both time directions, for either choice of quadrature. -/
theorem preserves_schwartz (p : Pulse g r) (t : ℝ) (v : W k l g r) :
    (p.groupH k l).U t v ∈ domain k l g r ↔ v ∈ domain k l g r := by sorry

/-- In particular each signed pulse prefix in H.3 preserves the same domain. -/
theorem run_preserves_schwartz (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ)
    (v : W k l g r) :
    Pulse.run p t v n ∈ domain k l g r ↔ v ∈ domain k l g r := by sorry

/-- All derivative orders and weights for actual evolved finite-occupation inputs. -/
theorem run_core_schwartz (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ) (x : D k l g r) :
    ∃ f : Test k l g r,
      Represents false (Pulse.run p t ((family k l g r).incl x) n) f ∧
      ∀ i j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ u : Point g r,
        ‖u‖^i * ‖iteratedFDeriv ℝ j f u‖ ≤ C := by sorry

theorem hilbertPulse_read (p : Pulse g r) (t : ℝ) (v : W k l g r) :
    basisMap k l g r false ((p.groupH k l).U t v) =
      hilbertPulse k l p t (basisMap k l g r false v) := by sorry

end FourierSchur.SchwartzBounds

end
end
