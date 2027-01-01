import Reference.HarmonicAnalysis.HaarActionPin
import Reference.HarmonicAnalysis.HaarGramBound
import Reference.HarmonicAnalysis.Oscillator

-- Haar Trajectory Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix H.3. Crude tests on the *evolved* vector, retaining the whole
seed register. A field consumes a slot in the quadrature string. A data
entry commutes past the entire string and is bounded on the common graph
domain. In particular no norm of an unbounded field on the full Hilbert
space is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse Finset
open scoped InnerProductSpace Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r n N h d : ℕ} {B T M : ℝ}

def Good (B : ℝ) (N : ℕ) (M : ℝ) (x : Multi (Fin n) (W k l g r)) : Prop :=
  ∀ j ≤ N, ∀ a : Fin j → Coordinate g r,
    ‖diag (Fin n) (chain k l a) x‖ ≤ B^j * M

variable {x : Multi (Fin n) (W k l g r)}

theorem Good.norm (hx : Good B N M x) : ‖x‖ ≤ M := by sorry

theorem Good.restrict (hx : Good B N M x) (hd : d ≤ N) :
    Good B d M x := by sorry

theorem Good.mono (hx : Good B N M x) {M' : ℝ} (hb : 0 ≤ B) (hm : M ≤ M') :
    Good B N M' x := by sorry

theorem Good.zero (hb : 0 ≤ B) (hm : 0 ≤ M) :
    Good (k:=k) (l:=l) (g:=g) (r:=r) (n:=n) B N M 0 := by sorry

theorem Good.scale (hx : Good B N M x) (c : ℂ) :
    Good B N (‖c‖*M) (c • x) := by sorry

theorem Good.smul (hx : Good B N M x) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Good B N M (c • x) := by sorry

theorem Good.sum {I : Type*} [Fintype I] (f : I → Multi (Fin n) (W k l g r))
    (hf : ∀ i, Good B N M (f i)) :
    Good B N (Fintype.card I * M) (∑ i, f i) := by sorry

theorem Good.mean {I : Type*} [Fintype I] [Nonempty I]
    (f : I → Multi (Fin n) (W k l g r)) (hf : ∀ i, Good B N M (f i)) :
    Good B N M ((Fintype.card I : ℂ)⁻¹ • ∑ i, f i) := by sorry

theorem good_run [NeZero g] [NeZero r]
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (hB : 2*N + h*(N*(3*((g*r:ℕ):ℝ))*T) ≤ B) :
    Good (k:=k) (l:=l) (g:=g) (r:=r) (n:=D.n) B N 1
      (WithLp.toLp 2 fun z => prior k l p t h
        ((family k l g r).incl (OpenProduct.physical dual D ψ z))) := by sorry

/-- Right multiplication by a quadrature appends one coordinate, without
any commutation or appeal to boundedness. -/
theorem chain_append (k l : ℕ) (a : Fin d → Coordinate g r) (b : Coordinate g r) :
    ∃ c : Fin (d+1) → Coordinate g r, chain k l a * physicalX k l b = chain k l c := by sorry

theorem Good.coordinate (hx : Good B (N+1) M x) (b : Coordinate g r) :
    Good B N (B*M) (diag (Fin n) (physicalX k l b) x) := by sorry

theorem field_entry_cases (k l g r : ℕ) (q b u : Bool) (i j : Alphabet g r) :
    (family k l g r).lift (xPacket k l g r q b u i j) = 0 ∨
    ∃ a : Coordinate g r, (family k l g r).lift (xPacket k l g r q b u i j) =
      physicalX k l a := by sorry

theorem Good.field (hx : Good B (N+1) M x) (hb : 0 ≤ B)
    (q b u : Bool) (i j : Alphabet g r) :
    Good B N (B*M) (diag (Fin n) ((family k l g r).lift (xPacket k l g r q b u i j)) x) := by sorry

theorem data_chain_commute (k l : ℕ) (dual w : Bool) (i j : Alphabet g r)
    (a : Fin d → Coordinate g r) :
    Commute ((family k l g r).lift (dPacket k l g r dual w i j)) (chain k l a) := by sorry

theorem data_entry_bound [NeZero g] [NeZero r] (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (dual w : Bool) (i j : Alphabet g r) (v : W k l g r) :
    ‖(family k l g r).lift (dPacket k l g r dual w i j) v‖ ≤ 3*((g*r:ℕ):ℝ) * ‖v‖ := by sorry

theorem Good.data [NeZero g] [NeZero r] (hx : Good B (N+1) M x)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hb : 3*((g*r:ℕ):ℝ) ≤ B)
    (dual w : Bool) (i j : Alphabet g r) :
    Good B N (B*M) (diag (Fin n) ((family k l g r).lift (dPacket k l g r dual w i j)) x) := by sorry

theorem data_pair (k l : ℕ) (dual w : Bool) (i j : Alphabet g r) (x y : W k l g r) :
    ⟪(family k l g r).lift (dPacket k l g r dual w i j) x,y⟫_ℂ =
    ⟪x,(family k l g r).lift (dPacket k l g r dual w j i) y⟫_ℂ := by sorry

theorem field_pair (k l : ℕ) (q b u : Bool) (i j : Alphabet g r) (x y : W k l g r) :
    ⟪(family k l g r).lift (xPacket k l g r q b u i j) x,y⟫_ℂ =
    ⟪x,(family k l g r).lift (xPacket k l g r q (!b) u j i) y⟫_ℂ := by sorry

theorem data_diag_inner (k l : ℕ) (dual w : Bool) (i j : Alphabet g r)
    (x y : Multi (Fin n) (W k l g r)) :
    ⟪diag (Fin n) ((family k l g r).lift (dPacket k l g r dual w i j)) x,y⟫_ℂ =
    ⟪x,diag (Fin n) ((family k l g r).lift (dPacket k l g r dual w j i)) y⟫_ℂ := by sorry

theorem field_diag_inner (k l : ℕ) (q b u : Bool) (i j : Alphabet g r)
    (x y : Multi (Fin n) (W k l g r)) :
    ⟪diag (Fin n) ((family k l g r).lift (xPacket k l g r q b u i j)) x,y⟫_ℂ =
    ⟪x,diag (Fin n) ((family k l g r).lift (xPacket k l g r q (!b) u j i)) y⟫_ℂ := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Actual Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix H.3. The trace of the pulled-back action on the open identity
column is the inverse physical prefix applied to the trace on the evolved
state. The equality precedes taking the norm, seed by seed. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse Finset

variable {k l g r : ℕ} (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)

theorem trace_conjugate {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (incl : Register k l g r →ₗᵢ[ℂ] U) (P : U ≃ₗᵢ[ℂ] U)
    (A : HaarAction.Mat g r U) (z : Fin D.n) :
    HaarAction.trace g r D.n U (seedLift g r D.n U (applyAll g r P (act A))
      (HaarAction.L incl dual D ψ 1)) z =
    P.symm (A.trace (P (incl (OpenProduct.physical dual D ψ z)))) := by sorry

theorem trace_conjugate_norm {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (incl : Register k l g r →ₗᵢ[ℂ] U) (P : U ≃ₗᵢ[ℂ] U)
    (A : HaarAction.Mat g r U) :
    ‖HaarAction.trace g r D.n U (seedLift g r D.n U (applyAll g r P (act A))
      (HaarAction.L incl dual D ψ 1))‖ =
    ‖diag (Fin D.n) A.trace (WithLp.toLp 2 fun z => P (incl (OpenProduct.physical dual D ψ z)))‖ := by sorry

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

theorem actual_trace (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ)
    (A : Lifted k l g r) (z : Fin D.n) :
    HaarAction.trace g r D.n (W k l g r)
      (seedLift g r D.n (W k l g r) (applyAll g r (prior k l p t h) (act A))
        (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ 1)) z =
    (prior k l p t h).symm (A.trace
      (Pulse.run p t ((family k l g r).incl (OpenProduct.physical dual D ψ z)) h)) := by sorry

theorem actual_trace_norm (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ)
    (A : Lifted k l g r) :
    ‖HaarAction.trace g r D.n (W k l g r)
      (seedLift g r D.n (W k l g r) (applyAll g r (prior k l p t h) (act A))
        (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ 1))‖ =
    ‖diag (Fin D.n) A.trace (WithLp.toLp 2 fun z =>
      Pulse.run p t ((family k l g r).incl (OpenProduct.physical dual D ψ z)) h)‖ := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # H.3. Column estimates on the common physical domain

Take the supremum over a single leading numerical contraction. Consecutive
numerical factors combine, independently of how often a product was
pinched. At each genuine letter only two alphabet indices are summed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow Finset
open scoped Classical InnerProductSpace
variable {k l g r n J j : ℕ} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {B C M : ℝ}

theorem numerical_entry (D : Numerical g r) (i j : Alphabet g r) :
    ‖D.matrix i j‖ ≤ 1 := by sorry

abbrev scalarOp (n : ℕ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (A : Numerical g r) := HaarAction.act n (HaarAction.num U A)

theorem scalar_append (n : ℕ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (A D : Numerical g r) :
    scalarOp n U (A.append D) = scalarOp n U A * scalarOp n U D := by sorry

theorem scalar_unit (g r n : ℕ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    scalarOp n U (Numerical.unit g r) = 1 := by sorry

def Across (P : U ≃ₗᵢ[ℂ] U) (Q : ℕ → ℝ → Multi (Fin n) U → Prop)
    (j : ℕ) (M : ℝ) (x : HaarAction.Space g r n U) :=
  ∀ (D : Numerical g r) i a, Q j M (slice P i a (scalarOp n U D x))

variable {P : U ≃ₗᵢ[ℂ] U} {Q : ℕ → ℝ → Multi (Fin n) U → Prop}
  {x : HaarAction.Space g r n U}

theorem Across.entry (hx : Across P Q j M x) (i a : Alphabet g r) :
    Q j M (slice P i a x) := by sorry

theorem Across.scalar (hx : Across P Q j M x) (A : Numerical g r) :
    Across P Q j M (scalarOp n U A x) := by sorry

structure Stable (Q : ℕ → ℝ → Multi (Fin n) U → Prop) : Prop where
  mono : ∀ {j M M' x}, Q j M x → M ≤ M' → Q j M' x
  scale : ∀ {j M x} {z : ℂ}, Q j M x → ‖z‖ ≤ 1 → Q j M (z • x)
  sum : ∀ {j M} {I : Type} [Fintype I] (f : I → Multi (Fin n) U),
    (∀ i, Q j M (f i)) → Q j (Fintype.card I * M) (∑ i, f i)
  mean : ∀ {j M} {I : Type} [Fintype I] [Nonempty I] (f : I → Multi (Fin n) U),
    (∀ i, Q j M (f i)) → Q j M ((Fintype.card I : ℂ)⁻¹ • ∑ i, f i)

theorem Stable.average (hs : Stable Q) (f : Signs g → HaarAction.Space g r n U)
    (hf : ∀ i, Across P Q j M (f i)) :
    Across P Q j M ((Fintype.card (Signs g):ℂ)⁻¹ • ∑ i, f i) := by sorry

theorem Stable.action (hs : Stable Q) (A : HaarAction.Mat g r U)
    (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C)
    (hA : ∀ i a {y}, Q (j+1) M y → Q j (B*M) (diag (Fin n) (A i a) y))
    (hm : 0 ≤ M) (hx : Across P Q (j+1) M x) :
    Across P Q j (C*M) (seedLift g r n U (applyAll g r P (act A)) x) := by sorry

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

abbrev TestVec (k l g r n : ℕ) := Multi (Fin n) (W k l g r)

def DualGood (B : ℝ) (J j : ℕ) (M : ℝ) (x : TestVec k l g r n) : Prop :=
  ∀ (Y : ℝ) (y : TestVec k l g r n), Good B (J-j) Y y → ‖⟪y,x⟫_ℂ‖ ≤ Y * M

theorem stable_good (hb : 0 ≤ B) :
    Stable (Good (k:=k) (l:=l) (g:=g) (r:=r) (n:=n) B) := by sorry

theorem stable_dual (B : ℝ) (J : ℕ) :
    Stable (DualGood (k:=k) (l:=l) (g:=g) (r:=r) (n:=n) B J) := by sorry

theorem DualGood.pull {x : TestVec k l g r n} (hx : DualGood B J (j+1) M x)
    (hj : j < J) (A A' : Module.End ℂ (W k l g r))
    (hA : ∀ y z : TestVec k l g r n, ⟪diag (Fin n) A' y,z⟫_ℂ = ⟪y,diag (Fin n) A z⟫_ℂ)
    (hp : ∀ {Y} {y : TestVec k l g r n}, Good B (J-(j+1)+1) Y y →
      Good B (J-(j+1)) (B*Y) (diag (Fin n) A' y)) :
    DualGood B J j (B*M) (diag (Fin n) A x) := by sorry

variable [NeZero g] [NeZero r]
variable (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ)

theorem stable_control
    (Q : ℕ → ℝ → TestVec k l g r D.n → Prop) (hs : Stable Q)
    (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C)
    (hd : ∀ {j M x}, j < J → Q (j+1) M x → ∀ w i a,
      Q j (B*M) (diag (Fin D.n) ((family k l g r).lift (dPacket k l g r dual w i a)) x))
    (hf : ∀ {j M x}, j < J → Q (j+1) M x → ∀ q b u i a,
      Q j (B*M) (diag (Fin D.n) ((family k l g r).lift (xPacket k l g r q b u i a)) x)) :
    Control (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) J C
      (Across (g:=g) (r:=r) (prior k l p t h) Q) := by sorry

theorem strong_control (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (hb : 3*((g*r:ℕ):ℝ) ≤ B) (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C) :
    Control (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) J C
      (Across (g:=g) (r:=r) (prior k l p t h) (Good (k:=k) (l:=l) (g:=g) (r:=r) B)) := by sorry

theorem dual_control (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (hb : 3*((g*r:ℕ):ℝ) ≤ B) (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C) :
    Testing (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) J C
      (Across (g:=g) (r:=r) (prior k l p t h) (DualGood (k:=k) (l:=l) (g:=g) (r:=r) B J)) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Weak
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # H.3. The weak error for an actual trace

The exact trace supplies the bra. The right-hand factors are replaced in
the ket with its original seed and column indices intact. The powers in
the two estimates use the same degree and the very same physical prefix.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow HaarFinalParam Finset
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r n d m h u L c : ℕ} {B C R v δ T a : ℝ}

theorem trace_pair (P : W k l g r ≃ₗᵢ[ℂ] W k l g r)
    {x y : HaarAction.Space g r n (W k l g r)} {M M' : ℝ}
    (hx : Across P (Good (k:=k) (l:=l) (g:=g) (r:=r) B) d M x)
    (hy : Across P (DualGood (k:=k) (l:=l) (g:=g) (r:=r) B d) 0 M' y) :
    ‖⟪HaarAction.trace g r n (W k l g r) x,HaarAction.trace g r n (W k l g r) y⟫_ℂ‖ ≤
      (2*((g*r:ℕ):ℝ))^2 * M * M' := by sorry

/-- The weak estimate is tested on the exact trace itself. It does not
refer to any mixed sequence of independently conjugated factors. -/
def weak_pair (L c : ℕ) (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ) : Prop :=
  ∀ Y : Formula dual k l g r, Y.degree ≤ 2*L → Y.exposed ≤ 1 →
  ∀ P : Poly dual k l g r,
    Matched (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      dual (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) (cut L c) (radius L c^2) (2*radius L c^2)
      (factor g (crude g r)^h * err (cut L c) g r (radius L c)) Y.degree Y.exposed
      (pulled (g:=g) (r:=r) (U:=W k l g r) D.n (prior k l p t h) Y.lift) P →
    let J := evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ
    let tr := HaarAction.trace g r D.n (W k l g r)
    let X := pulled (g:=g) (r:=r) (U:=W k l g r) D.n (prior k l p t h) Y.lift
    ‖⟪tr (X (J 1)),tr (X (J 1)) - tr (J (P.value (cut L c)))⟫_ℂ‖ ≤ 1

variable [NeZero g] [NeZero r]
theorem initial_across (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (hT : 0 ≤ T)
    (ht : ∀ i < h, |t i| ≤ T)
    (hB : 2*d + h*(d*(3*((g*r:ℕ):ℝ))*T) ≤ B) :
    Across (g:=g) (r:=r) (n:=D.n) (U:=W k l g r) (prior k l p t h)
      (Good (k:=k) (l:=l) (g:=g) (r:=r) B) d 1
      (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ 1) := by sorry

theorem weak_trace (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (hT : 0 ≤ T)
    (ht : ∀ i < h, |t i| ≤ T)
    (hb : 3*((g*r:ℕ):ℝ) ≤ B)
    (hB : 2*((2*d:ℕ):ℝ) + h*(((2*d:ℕ):ℝ)*(3*((g*r:ℕ):ℝ))*T) ≤ B)
    (hc : (Fintype.card (Alphabet g r):ℝ)^2 * B ≤ C) (hC : 1 ≤ C)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hgv : g*v ≤ C)
    {X : Module.End ℂ (HaarAction.Space g r D.n (W k l g r))}
    {S : Poly dual k l g r}
    (hm : Matched (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      dual (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) m R v δ d u X S) :
    let J := evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ
    let tr := HaarAction.trace g r D.n (W k l g r)
    ‖⟪tr (X (J 1)),tr (X (J 1)) - tr (J (S.value m))⟫_ℂ‖ ≤
      (2*((g*r:ℕ):ℝ))^2 * (C^d)^2 * d * δ := by sorry

theorem actual_weak (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c)
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c) :
    weak_pair L c dual D ψ p t h := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Moment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # H.3. From weak error bounds per trace to both physical moments

The state retains the seed. In the bracket, the innermost Hamiltonian
is specified separately so that the empty list gives length one.
-/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow HaarFinalParam
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r L c h d u : ℕ} {a : ℝ} {dual : Bool}
    {D : Haar.Design (g*r)} {ψ : States k l g r} {p : ℕ → Pulse g r} {t : ℕ → ℝ}

/-- Physical seed amplitudes, with a common signed pulse sequence. -/
def pulseState (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ) : Multi (Fin D.n) (W k l g r) :=
  WithLp.toLp 2 fun z =>
    Pulse.run p t ((family k l g r).incl (OpenProduct.physical dual D ψ z)) h

def onSeed {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {n : ℕ} (x : Multi (Fin n) U) : Module.End ℂ U →ₗ[ℂ] Multi (Fin n) U where
  toFun B := diag (Fin n) B x
  map_add' B C := by ext i; rfl
  map_smul' z B := by ext i; rfl

theorem seed_sum_bound {U I : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Fintype I] {n : ℕ} {A B : ℝ} (x : Multi (Fin n) U) (T : Module.End ℂ U)
    (P : I → Module.End ℂ U) (z : I → ℂ)
    (he : T = ∑ i, z i • P i) (hz : (∑ i, ‖z i‖) ≤ A)
    (hb : 0 ≤ B) (hp : ∀ i, ‖diag (Fin n) (P i) x‖ ≤ B) :
    ‖diag (Fin n) T x‖ ≤ A * B := by sorry

variable [NeZero g] [NeZero r]

/-- A bound for any of the expansions in H.3, with its measured
absolute coefficient sum and the number of exposed data factors. -/
theorem sum_physical {A : ℝ} {B : HaarExpand.WEnd k l g r}
    (hL : 240 ≤ L) (hh : h ≤ cap L c)
    (hR : FullRegime (cut L c) D) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hw : weak_pair L c dual D ψ p t h) (hd : d ≤ 2*L) (hu : u ≤ 1)
    (hexp : HaarExpand.OnDomain (k:=k) (l:=l) (g:=g) (r:=r) dual d u A B) :
    ‖diag (Fin D.n) B (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤
      A * (2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^d * (g:ℝ)^u) + 1) := by sorry

theorem bracket_moment (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c)
    (hR : FullRegime (cut L c) D) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hw : weak_pair L c dual D ψ p t h)
    (ps : List (Pulse g r)) (q : Pulse g r) (hq : HaarExpand.Allowed dual q)
    (hps : ∀ q' ∈ ps, HaarExpand.Allowed dual q') (hj : ps.length+1 ≤ L+1) :
    ‖diag (Fin D.n) (HaarExpand.bracketList k l ps q)
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤
      Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^(ps.length+1) := by sorry

theorem even_moment (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c)
    (hR : FullRegime (cut L c) D) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hw : weak_pair L c dual D ψ p t h) (q : Pulse g r) (hq : HaarExpand.Allowed dual q) :
    let x := pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l q)
    let T := (family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l q)
    let M := Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L
    ‖diag (Fin D.n) (Z^(2*L)).trace x‖ ≤ M ∧
    ‖diag (Fin D.n) (T^(2*L)).trace x‖ ≤ M := by sorry

end FourierSchur.HaarDynamics

end
end
