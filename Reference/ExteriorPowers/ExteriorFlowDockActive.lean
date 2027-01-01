import Reference.ExteriorPowers.ExteriorFlowFixed
import Reference.CollectiveSwaps.WideOutput
import Reference.ExteriorPowers.ExteriorFlowClockedError
import Reference.ExteriorPowers.ExteriorTintPlace
import Reference.CollectiveSwaps.RatioLarge
import Reference.CollectiveSwaps.Outer
import Reference.ExteriorPowers.ExteriorJoinVacAll
import Reference.PulseCircuits.PrepareSample
import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.ExteriorPowers.ExteriorDualDensePlaced
import Reference.ExteriorPowers.ExteriorDualDenseBundle
import Reference.CollectiveSwaps.Seed
import Reference.ExteriorPowers.ExteriorTintOperationPrint
import Reference.PulseGeneration.RouteSwitchMass

-- Exterior Flow Dock Active
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An inactive sector contributes zero both before and after the
evolution.  This is what permits any K, even if K exceeds the square
of the promised Schur width. No extra hypothesis is needed about the
action of an oracle on such sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.MainSwap.Packet
open Model Control
open PulseSlot.Variable PulseSlot.Variable.Physical
open OriginalAlphabet.ActiveKeys (Stamp)
open OriginalAlphabet.RationalPair (library)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
open PulseCompact (defect)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K p w L D n m : ℕ} {a y δ : ℝ} {dual : Bool}

theorem piece_zero (h : Masked.total K p w ≤ n) (x : inputs p w K)
    (i : Sectors p w K) (hi : ¬permitted i) : piece h x i = 0 := by sorry

theorem aggregate_active (hk : 0 < K) (h : Masked.total K p w + 1 ≤ n) (hδ : 0 ≤ δ)
    {F : Circuit n}
    (act : ∀ i : Sectors p w K, permitted i → ∀ v : Active i, PaddedPhysical.SetZero v →
      let e := fun z => Masked.loaded K p w (registerPair (Stamp.entry i) (Stamp.exitWord i) z)
      ‖defect F ((Nat.le_succ _).trans h) (e v)
        (e (OriginalAlphabet.VacuumGrid.target _ _ (2^p) (2^w) dual y v))‖ ≤ ‖v‖*δ)
    (x : inputs p w K) :
    let Z := (check hk h).protect F
    let h₀ := ((fit K p w).trans ((Nat.le_succ _).trans h)).trans
      (Nat.le_add_right n (extent K p w))
    let t := evolveAt dual y x
    ‖defect Z h₀ (state x) (state t)‖ ≤ ‖x‖*δ ∧
      ‖defect (dagger Z) h₀ (state t) (state x)‖ ≤ ‖x‖*δ := by sorry

theorem prepared_active (nk : 0 < K)
    (he : bits L countPower D = p+w) (e : 2^p*2^w = 2^bits L countPower D)
    (hL : 240 ≤ L) (ha : 0 ≤ a) (dual : Bool) (hδ : 0 ≤ δ)
    {U : Circuit (frameSize L D K p w a m)}
    (hs : ∀ i : Sectors p w K, permitted i →
      Steps he e hL dual (Stamp.entry i) (Stamp.exitWord i) y δ U)
    (x : inputs p w K) :
    let Z := prepared nk (Prepare.positive he hL ha) dual U
    let h₀ := ((fit K p w).trans (Nat.le_add_right _ (keySize L D p w a + m))).trans
      (Nat.le_add_right _ (extent K p w))
    let t := evolveAt dual y x
    ‖defect Z h₀ (state x) (state t)‖ ≤ ‖x‖*δ ∧
      ‖defect (dagger Z) h₀ (state t) (state x)‖ ≤ ‖x‖*δ := by sorry

end FourierSchur.MainSwap.Packet

end
end

-- Main Swap Wide Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The swap branch with unrestricted ancillary width. The physical
gate charge is evaluated from dimension logs alone. The precision
index, tape and bank keys still refer to the very same invocations. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical EffectiveLibraryBits
open TransformReduction (Machine)
open PulseSlot.Variable.Physical.Query.Wire (nativeWorks)
open InteractionLayerNext (slotBits printSlotKey)
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (clock valid)
open RecursionNode (dial digitalTolerance)
open Recursion (weight)
variable {K N t L G r d a j B : ℕ} {p C δ : ℝ}
  {lib : Library} {v : Σ n, Circuit n} {V : Machine}
  {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

theorem native_port (ha : 0 < a) (h : nativeWorks v.2 (slotBits N) a j B δ)
    (pay : ∃ g ≤ a*G, ∃ l, Billed lib v.2 g l ∧ Billed lib (dagger v.2) g l ∧
      squares l ≤ a*G ∧ ∀ b ∈ l, (b:ℝ) ≤ max 1 ((a:ℝ)/B)*G) :
    Port lib v N a j B G δ := by sorry

def Physical (V : Machine) (D : ∀ z, Circuit (w z)) (r t K : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
  ∀ M B : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ B^2 → (B:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
  ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ 0 ≤ δ ∧ δ ≤ digitalTolerance L ∧
    ∀ u j : ℕ, 0 < u → u ≤ M → 0 < j → j ≤ B →
    let F := V (Direct.rawKey L u j B)
    let lib := library D (L^3) r
    nativeWorks F.2 (dial L) u j B δ ∧
    ∃ g ≤ u*G, ∃ l, Billed lib F.2 g l ∧ Billed lib (dagger F.2) g l ∧
      squares l ≤ u*G ∧ ∀ b ∈ l, (b:ℝ) ≤ max 1 ((u:ℝ)/B)*G

theorem Physical.source (h : Physical V D r t K) (hC : 0 < C)
    (hD : Whole p C d D) (ht : 2 ≤ t) :
    Source V (fun l => library D (l^3) r) t
      (max minimum (max K ⌈(22:ℝ)^r*C⌉₊)) (p-2) (3*d+1) := by sorry

theorem run (hp : 2 ≤ p) (h : Physical V D r t K) (hC : 0 < C)
    (hD : Whole p C d D) (ht : 2 ≤ t) :
    ∃ (H e : ℕ) (T : Machine) (J c : ℝ),
      0 < J ∧ 0 < c ∧ Layer V T t H e ∧ Direct.Public H ∧
      (Fast (fun q => (V q).1) → Fast (fun q => (T q).1)) ∧ (∀ q, (T q).1 = room V e q) ∧
      ∀ x : Instance, valid x →
        Direct.Fourier D H r e (weight (p-2)) J c x := by sorry

theorem linear (h : Physical V D r t K) (hC : 0 < C) (hD : Whole 2 C d D) (ht : 2 ≤ t) :
    ∃ (H e : ℕ) (J c : ℝ), 0 < J ∧ 0 < c ∧ Direct.Public H ∧
      ∀ x : Instance, valid x → Direct.Fourier D H r e (fun n _ => (n:ℝ)) J c x := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Match the ordered raw gate stream, its change of coordinates,
and each named invocation in the final Fourier circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (clock width valid eps entries machine)
open RowHalvingScale (Bounded)
open TransformReduction (Machine data)
open Recursion (radius weight)
open SmallUniform (targetCost)
open RowEncoding (names markers Lock)
open InteractionLayerNext (Printed)
open InteractionLayerGeneral (Loader)
open MainPhysical (interpret)
open scoped Classical
variable {V T B : Machine} {p C : ℝ} {r e t k K L d : ℕ}
  {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

theorem Physical.raise (h : Physical V D r t K) (ht : t ≤ k) :
    Physical V D r k K := by sorry

theorem loader_raise (h : Loader B t K) (ht : t ≤ k) : Loader B k K := by sorry

def Issued (V T : Machine) (D : ∀ z, Circuit (w z)) (K r e : ℕ)
    (cost : ℕ → ℕ → ℝ) (J c : ℝ) (x : Instance) :=
  let L := clock K x
  let Q := GateBounds.narrow Main.data x.1 x.2.1
  let U := interpret T
  let lib := library D (L^3) r
  ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (Q.wires+a))
    (k j : ℕ) (s : List ℕ),
    (∀ z ∈ (entries K x).vals, Actual V U lib L e z (ts z)) ∧
    (RowEncoding.names K x true).Perm (markers K x) ∧ (RowEncoding.names K x true).reverse = RowEncoding.names K x false ∧
    Billed (Extended (Lock U)) u (2*x.1+k) (RowEncoding.names K x true) ∧
    Billed (Extended (Lock U)) (dagger u) (2*x.1+k) (RowEncoding.names K x false) ∧
    u.length = k + (RowCircuitGenerator.machine K (data U) x).length ∧
    s.Perm ((entries K x).vals.flatMap ts) ∧
    Bounded (2*L^6*x.1*((L^2)^e)) (radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
    (∃ f, Direct.Outline lib u (2*x.1+j) s f) ∧
    (∃ f, Direct.Outline lib (dagger u) (2*x.1+j) s.reverse f) ∧
    (∀ a ∈ s, Direct.Occurs D L r a u ∧ Direct.Occurs D L r a (dagger u)) ∧
    x.1 ≤ u.length ∧ (u.length:ℝ) ≤ targetCost cost J c x ∧
    ∀ y z, Q.valid y z → ‖y‖ = 1 →
      ‖Model.run u (clean Q.wires a y) - clean Q.wires a z‖ ≤ eps x ∧
      ‖Model.run (dagger u) (clean Q.wires a z) - clean Q.wires a y‖ ≤ eps x

theorem ordered_tree (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (hV : Printed V) (hP : Physical V D r t K)
    (hB : Printed B) (hL : Loader B k L) :
    ∃ (T : Machine) (H e : ℕ) (J c : ℝ), 0 < J ∧ 0 < c ∧
      Printed T ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
      Layer V (interpret T) (max 10 (max t k)) H e ∧ Direct.Public H ∧
      (∀ q, (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length) ∧
      ∀ x : Instance, valid x → Issued V T D H r e (weight (p-2)) J c x := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary decision on the original request now removes the entire
small-ratio branch from the section I.1 simulation. In particular the
swap circuit is never requested with a one-dimensional ambient register.
No assumption is made about padding the output wires of the simulator. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open TransformReduction (Machine)
open PulseSlot.Variable.Physical.Query.Wire (nativeWorks)
open PulseSlot.Variable.Physical.Digit.Unified (Generated select select_fast select_uniform)
open PaddedPhysical (countPower)
open RecursionNode (dial digitalTolerance)
open Ratio (small small_fast)
open Direct (rawKey)
open Moments (groupSize)
open HaarFinalParam (bits)
variable {K L B t e H k u j r d : ℕ} {V S : Machine}
  {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

def join (k : ℕ) (S V : Machine) (q : ℕ) :=
  PulseSlot.Variable.Physical.Digit.Unified.select (small k q) (S q).2 (V q).2

theorem join_generated (hs : Generated S) (hv : Generated V) (k : ℕ) :
    Generated (join k S V) := by sorry

theorem join_small (hL : 1 ≤ L) (hu : 0 < u) (hj : j ≤ B) (hl : u ≤ B*(L^2)^k) :
    join k S V (rawKey L u j B) = S (rawKey L u j B) := by sorry

theorem join_large (hL : 1 ≤ L) (hu : 0 < u) (hj : j ≤ B) (hl : B*(L^2)^k < u) :
    join k S V (rawKey L u j B) = V (rawKey L u j B) := by sorry

def Large (V : Machine) (D : ∀ z, Circuit (w z)) (r t K e : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
  ∀ u j B : ℕ, 0 < j → j ≤ B → (u:ℝ) ≤ Real.exp L → u ≤ B^2 →
    (B:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    let s := bits (L^2) countPower B
    let g := groupSize u s
    (L^2)^(countPower+4+e) < B → s = Nat.clog 2 B →
    B ≤ 2^s → 2^s ≤ 2*B → 2^s < u → u ≤ 2^s*g → 2^s*g ≤ 2*u →
    (L^2)^e < g →
    let F := V (rawKey L u j B)
    let lib := library D (L^3) r
    nativeWorks F.2 (dial L) u j B (digitalTolerance L) ∧
    ∃ n ≤ u*((L^2)^t), ∃ l, Billed lib F.2 n l ∧ Billed lib (dagger F.2) n l ∧
      squares l ≤ u*((L^2)^t) ∧ ∀ b ∈ l, (b:ℝ) ≤ max 1 ((u:ℝ)/B)*((L^2)^t:ℕ)

theorem combine (h : Large V D r t K e)
    (hs : Ratio.Works S (countPower+4+e) k H) :
    Physical (join (countPower+4+e) S V) D r (max t k) (max K H) := by sorry

theorem assemble (h : Large V D r t K e) (hg : Generated V) :
    ∃ (T : Machine) (t₀ K₀ : ℕ), Generated T ∧ 2 ≤ t₀ ∧ Physical T D r t₀ K₀ := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Exposed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (clock width valid eps entries machine)
open RowHalvingScale (Bounded)
open TransformReduction (Machine data)
open Recursion (radius weight)
open SmallUniform (targetCost)
open RowEncoding (names markers Lock)
open InteractionLayerNext (Printed)
open InteractionLayerGeneral (Loader)
open MainPhysical (interpret)
open scoped Classical
variable {V T B : Machine} {p C : ℝ} {r e t k K L d : ℕ}
  {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

def Exposed (V T : Machine) (D : ∀ z, Circuit (w z)) (K r e : ℕ)
    (cost : ℕ → ℕ → ℝ) (J c : ℝ) (x : Instance) :=
  let L := clock K x
  let Q := GateBounds.narrow Main.data x.1 x.2.1
  let U := interpret T
  let lib := library D (L^3) r
  ∃ (ts : RowCircuitGenerator.Ticket → List ℕ) (a : ℕ) (u : Circuit (Q.wires+a))
    (k j : ℕ) (s : List ℕ),
    (∀ z ∈ (entries K x).vals, Actual V U lib L e z (ts z)) ∧
    (RowEncoding.names K x true).Perm (markers K x) ∧ (RowEncoding.names K x true).reverse = RowEncoding.names K x false ∧
    Billed (Extended (Lock U)) u (2*x.1+k) (RowEncoding.names K x true) ∧
    Billed (Extended (Lock U)) (dagger u) (2*x.1+k) (RowEncoding.names K x false) ∧
    RawCalls.Aligned T K x true u (2*x.1+k) ∧
    RawCalls.Aligned T K x false (dagger u) (2*x.1+k) ∧
    u.length = k + (RowCircuitGenerator.machine K (data U) x).length ∧
    s.Perm ((entries K x).vals.flatMap ts) ∧
    Bounded (2*L^6*x.1*((L^2)^e)) (radius x.1 (width x)*((L^2)^e:ℕ)) s ∧
    (∃ f, Direct.Outline lib u (2*x.1+j) s f) ∧
    (∃ f, Direct.Outline lib (dagger u) (2*x.1+j) s.reverse f) ∧
    (∀ a ∈ s, Direct.Occurs D L r a u ∧ Direct.Occurs D L r a (dagger u)) ∧
    x.1 ≤ u.length ∧ (u.length:ℝ) ≤ targetCost cost J c x ∧
    ∀ y z, Q.valid y z → ‖y‖ = 1 →
      ‖Model.run u (clean Q.wires a y) - clean Q.wires a z‖ ≤ eps x ∧
      ‖Model.run (dagger u) (clean Q.wires a z) - clean Q.wires a y‖ ≤ eps x

theorem expose {cost : ℕ → ℕ → ℝ} {J c : ℝ} {x : Instance}
    (h : Issued V T D K r e cost J c x) : Exposed V T D K r e cost J c x := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Dense Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preserve the actual native width supplied by the dense exchange
family as well as the signed bill. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
open TransformReduction (Machine)
open PulseSlot.Variable.Physical.Query.Wire (nativeWorks)
open PulseSlot.Variable.Physical.Digit.Unified (Generated select select_fast select_uniform)
open PaddedPhysical (countPower)
open RecursionNode (dial digitalTolerance)
open Ratio (small small_fast)
open Direct (rawKey)
open Moments (groupSize)
open HaarFinalParam (bits)
variable {K L B t e H k u j r d : ℕ} {V S : Machine}
  {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

def Fits (V : Machine) (t K e : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
  ∀ u j B : ℕ, 0 < j → j ≤ B → (u:ℝ) ≤ Real.exp L → u ≤ B^2 →
    (B:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) → B*(L^2)^(countPower+4+e) < u →
    (V (rawKey L u j B)).1 ≤ u*((L^2)^t)

theorem measured {t' : ℕ} (h : Large V D r t K e) (hf : Fits V t' K e)
    (hs : Ratio.Works S (countPower+4+e) k H) :
    Direct.Native (join (countPower+4+e) S V) D r (max (max t k) t') (max K H) := by sorry

theorem native {t' : ℕ} (h : Large V D r t K e) (hf : Fits V t' K e) (hg : Generated V) :
    ∃ (T : Machine) (t₀ K₀ : ℕ), Generated T ∧ 10 ≤ t₀ ∧ Direct.Native T D r t₀ K₀ := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Dock Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Place the exterior vacuum in exactly the available clean wires,
retaining the one-hot seed plus all its scratch bits. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8700
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit Space Bits Layout clean dagger)
open Control (flat place)
open NandCompiler (join zeros)
open ShuffleLift (slot)
open PulseSlot.Variable (Frame registerPair)
open PulseSlot.Variable.Physical.Masked (loaded)
open ExteriorJoin (issuedWidth lines data start_fit docked docked_error)
open ExteriorTint.Local (stack reference)
open ExteriorTint.Masked (shell room branch_norm)
open HaarLoops (States)
open OriginalAlphabet (seededData)
open OriginalAlphabet.VacuumGrid (seeded_mass)
open Program (physical encoded bundle ready)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K j w k l h q m s p a : ℕ}

abbrev span (K j w h q s m : ℕ) := data K j w + (h + (issuedWidth (2^j) w q + (s+m)))

def stage (K j w h q s m : ℕ) : Circuit (span K j w h q s m) :=
  place (lanes (data K j w) h (issuedWidth (2^j) w q) s m) (docked K j w q)

def inside (K j w h q s m : ℕ) :=
  body (data K j w) h (issuedWidth (2^j) w q) s m (room K j w)
    (Nat.add_le_add_left (start_fit (2^j) w q) _)

def entry (q s m : ℕ) (dual : Bool) (T : Haar.Design (2^j*2^w))
    (tags : Fin T.n → Bits h) (c : PulseSlot.Variable.Frame j w K k) (f : PulseSlot.Variable.Frame j w K l)
    (ψ : States k l (2^j) (2^w)) : Space (span K j w h q s m) :=
  ∑ i, slot (flat (data K j w) _) (join (tags i) (zeros (issuedWidth (2^j) w q+(s+m))))
    (loaded K j w (registerPair c f (seededData dual T ψ i)))

def signal (p a m : ℕ) (dual : Bool) (T : Haar.Design (2^j*2^w))
    (tags : Fin T.n → Bits h) (c : PulseSlot.Variable.Frame j w K k) (f : PulseSlot.Variable.Frame j w K l)
    (ψ : States k l (2^j) (2^w)) :=
  encoded (p:=p) (m:=m) dual T (flat (a+(2*p+4)+room K j w+m) h) tags (zeros a) (shell c f) ψ

def loss (j w q : ℕ) : ℝ := (lines (2^j) (2^w):ℝ)*(1/(q:ℝ))

theorem stage_error (hq : 0 < q) (a p m : ℕ) (dual : Bool) (T : Haar.Design (2^j*2^w))
    {tags : Fin T.n → Bits h} (htags : Function.Injective tags)
    (c : PulseSlot.Variable.Frame j w K k) (f : PulseSlot.Variable.Frame j w K l) (ψ : States k l (2^j) (2^w)) :
    let s := a+(2*p+4)
    let X := entry q s m dual T tags c f ψ
    let Y := slot (inside K j w h q s m) (zeros _) (signal p a m dual T tags c f ψ)
    ‖X‖ = ‖ψ‖ ∧ ‖Model.run (stage K j w h q s m) X - Y‖ ≤ loss j w q * ‖ψ‖ := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Tint Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The selected mask is exactly the upper half of the complete
physical request table. A change in that group preserves the padding,
the sorting workspace and every spectator wire of the actual circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler OriginalAlphabet
open ExteriorDual.Dense (requests pins line bankBits)
open PulseSlot.Variable.Physical.Masked.Link (group)
open PulseRoute (Source bank packed)
open Hot (rows)
open GridTensorCore (read)
open scoped Classical
variable {g e s n K p w b : ℕ}

theorem requests_unique (hg : g = 2^p) : PulseRoute.Unique (requests hg) := by sorry

theorem requests_total (hg : g = 2^p) : Total (requests hg) := by sorry

theorem upper_request (a : Fin (2^p)) :
    requests (g:=2^p) (q:=p) rfl (Fin.natAdd (2^p) a) = some (group true a) := by sorry

theorem same_rest (a : Fin g) (u : Bits s) (v v' : Bits (g*e)) (x y : Bits ((g+g)*n))
    (hv : ∀ i, i ≠ a → read (rows g e) v i = read (rows g e) v' i)
    (hx : ∀ i, i ≠ Fin.natAdd g a → read (rows (g+g) n) x i = read (rows (g+g) n) y i) :
    (splitBits (line s e n a) (join (join u v) x)).1 =
      (splitBits (line s e n a) (join (join u v') y)).1 := by sorry

theorem other_rows (a : Fin (2^p)) (x y : Source (p+1) w K)
    (h : GroupRows.field K (2^p+2^p) w b ≤ n) (hs : Stay (group true a) x y)
    (i : Fin (2^p+2^p)) (hi : i ≠ Fin.natAdd (2^p) a) :
    read (rows _ _) (bankBits h (q:=p) rfl x) i =
      read (rows _ _) (bankBits h (q:=p) rfl y) i := by sorry

theorem same_active (a : Fin g) (u : Bits s) (v : Bits (g*e)) (x : Bits ((g+g)*n)) :
    (splitBits (line s e n a) (join (join u v) x)).2 =
      join u (join (read (rows g e) v a) (read (rows (g+g) n) x (Fin.natAdd g a))) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Gather
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clock, the chosen exterior tray and the gathered data block
form the three inputs of each concrete relay. The input ordering here
is the ordering of the binary gate list generated by Dense.programAt. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler OriginalAlphabet
open ExteriorDual.Dense (requests line bankBits letterCount allocated row_fits)
open PulseSlot.Variable.Physical.Masked.Link (source group)
open PulseSlot.Variable (Frame)
open PulseRoute (Source)
open PulseCompact (OutsideOnly)
open SiteWidth (Outside)
open Tableaux (Word)
open Hot (rows)
open GridTensorCore (read)
open ExteriorHaar (Register)
open ExteriorTint.Masked (groupWord)
open ExteriorCompress (longCode longWidth)
open ExteriorJoin (timeBits)
open BitCircuit (code)
open scoped Classical
variable {g r n K k p w b j : ℕ}

def signals (z : Register g r) (q : Bool) :=
  (read (rows g (longWidth r))).symm (fun i => longCode (groupWord z q i))

theorem signal_read (z : Register g r) (q : Bool) (i : Fin g) :
    read (rows g (longWidth r)) (signals z q) i = longCode (groupWord z q i) := by sorry

abbrev lane (K w b p n : ℕ) (a : Fin (2^j)) :=
  line (timeBits p) (longWidth (2^w)) (allocated K (2^j) w b p n) a

def gathered (b n : ℕ) (t : ElementaryFixed.W p) (q : Bool)
    (z : Register (2^j) (2^w)) (y : Source (j+1) w K) :=
  join (join (code t) (signals z q))
    (bankBits (row_fits K (2^j) w b p n) (q:=j) rfl y)

theorem lane_payload (n : ℕ) (t : ElementaryFixed.W p) (q : Bool)
    (z : Register (2^j) (2^w)) (a : Fin (2^j)) (c : Frame j w K k)
    (s : Finset (Fin k)) (hs : s.card ≤ b^2)
    (x : Outside s (2*(2^j*2^w))) (hx : OutsideOnly (letters (2^w) a) s x)
    (v : Word s.card (2^w+2^w)) (f : Field (2^w)) :
    let y := source (c.fill (PulseCompact.insert (letters (2^w) a) s x v))
    (splitBits (lane K w b p n a) (gathered b n t q (setWord z q a f) y)).2 =
      rowBits b n (Nat.two_pow_pos w)
        (RowMove.Field.label (letterCount K (2^j)) s.card) t v f := by sorry

theorem lane_rest (n : ℕ) (t : ElementaryFixed.W p) (q : Bool)
    (z : Register (2^j) (2^w)) (a : Fin (2^j)) {y y' : Source (j+1) w K}
    (h : Stay (group true a) y y') (f f' : Field (2^w)) :
    (splitBits (lane K w b p n a) (gathered b n t q (setWord z q a f) y)).1 =
    (splitBits (lane K w b p n a) (gathered b n t q (setWord z q a f') y')).1 := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Shell Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conversion from the two addressed masked words and exterior
registers to the exact binary input of the physical selection map. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1450
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler OriginalAlphabet
open ExteriorHaar (W Register)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame paired paired_inj)
open PulseSlot.Variable.Physical.Masked
open PulseRoutePlace (transport transport_ket)
open BitCircuit (code)
open ExteriorJoin (timeBits)
open ExteriorCompress (longWidth)
open GridTensorCore (read)
open Hot (rows)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {g r n K k l p w b j m u v : ℕ}

theorem cast_join (ha : n = m) (hb : u = v) (x : Bits n) (y : Bits u) :
    join x y ∘ (finCongr (congrArg₂ Nat.add ha hb)).symm =
      join (x ∘ (finCongr ha).symm) (y ∘ (finCongr hb).symm) := by sorry

theorem cast_rows (ha : n = m) (x : Fin g → Bits n) :
    ((read (rows g n)).symm x) ∘ (finCongr (congrArg (g*·) ha)).symm =
      (read (rows g m)).symm (fun i => x i ∘ (finCongr ha).symm) := by sorry

theorem cast_signals (z : Register (2^j) (2^w)) (q : Bool) :
    signals z q ∘ (finCongr (tray_size j w)).symm = trayBits z q := by sorry

abbrev BinaryLabel (k l j w : ℕ) := Label k l (2^j) (2^w)
abbrev wideSize (K j w b p n : ℕ) :=
  ExteriorDual.Select.size (timeBits p) (wordSize K j w) (Link.scratch K)
    (traySize j w) (workSize K j w b p n)

def wide (b n : ℕ) (t : ElementaryFixed.W p) (c : Frame j w K k) (f : Frame j w K l)
    (z : BinaryLabel k l j w) : Bits (wideSize K j w b p n) :=
  ExteriorDual.Select.full (workSize K j w b p n) (code t)
    (Unpack.plain (Link.source (c.fill z.2.1))) (Unpack.plain (Link.source (f.fill z.2.2)))
    (zeros (Link.scratch K)) (signals z.1 false) (signals z.1 true)

theorem cast_wide (b n : ℕ) (t : ElementaryFixed.W p)
    (c : Frame j w K k) (f : Frame j w K l) (z : BinaryLabel k l j w) :
    wide b n t c f z ∘ (finCongr (total_size K j w b p n)).symm =
      join (join (code t) (join (join (Link.packed (paired c f z.2)) (zeros (Link.scratch K)))
        (bothBanks z.1))) (zeros (workSize K j w b p n)) := by sorry

def loadedSum (b n : ℕ) (t : ElementaryFixed.W p) (c : Frame j w K k) (f : Frame j w K l)
    (x : W k l (2^j) (2^w)) : Space (wideSize K j w b p n) :=
  ∑ z : BinaryLabel k l j w, (x z.1).val z.2 • ket (wide b n t c f z)

theorem loaded_table (b n : ℕ) (t : ElementaryFixed.W p)
    (c : Frame j w K k) (f : Frame j w K l) (x : W k l (2^j) (2^w)) :
    transport (finCongr (total_size K j w b p n)) (loadedSum b n t c f x) =
      ExteriorTint.Masked.table (workSize K j w b p n) (code t) c f x := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Group
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One clock, one physical relay, and one error budget for all
simultaneous length and spectator components of an active group.
Forward and reverse errors are both relative to the original state. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops Model Control
open ExteriorHaar (W route routing rawGroups standardHamilton)
open ExteriorFlow (Choice install install_data)
open ExteriorDual.Dense (letterCount envelope relay)
open ExteriorJoin (SwapAction tariff)
open ElementaryFixed (quant)
open scoped Classical ExteriorHaar
attribute [local instance 9000] space_complete
variable {k l r g K n m u L b p R : ℕ} {q w : Bool} {a : Fin g}
variable {hg : ∃ j : ℕ, g = 2^j} {M : ℝ} {d : Bool} {v : Choice}

def Fiber.count (K : ℕ) (z : Fiber k l r q w a) : Bits (letterCount K g) :=
  fun j => (Fiber.size z).testBit j.val

theorem Fiber.fits (z : Fiber k l r q w a) (hk : k ≤ K) (hl : l ≤ K) :
    Fiber.size z < 2^letterCount K g := by sorry

abbrev cardWidth (p K g b r n : ℕ) := envelope p (letterCount K g) (b^2) r b n

def Fiber.loaded [NeZero r] (K b n : ℕ) (p : ℕ) (t : ℝ) (x : W k l g r)
    (z : Fiber k l r q w a) : Space (cardWidth p K g b r n) :=
  rowBlock b n (NeZero.pos r) (Fiber.count K z) (quant p t) (Fiber.read z x)

theorem group_relay [NeZero r] (hL : 0 < L) (hM : 0 ≤ M)
    (hb : (r:ℝ) * M ≤ b) (hr : r+r ≤ b) (hk : k ≤ K) (hl : l ≤ K)
    {x : W k l g r} (ha : Alternating x)
    (hx : (install k l r hg d v).bad (install_data v d) L b M x = 0)
    (G : List (Fin g)) {U : Circuit n} {ε t : ℝ} (hs : SwapAction U p (b^2) b ε)
    (hR : b = R*r) (hy : |t| ≤ 1) (hε : 0 ≤ ε)
    (e : Layout m (cardWidth p K g b r n) u)
    {tag : Fiber k l r v.2.1 v.1 a → Bits u} (hi : Function.Injective tag) :
    let F := relay p (letterCount K g) R (NeZero.pos r) (show r*r ≤ b^2 by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) hr (v.1 && d) U
    let y := rawGroups k l r d v G t (route k l (routing r hg d v) x)
    let y' := ExteriorFlow.phase (standardHamilton k l r d v.1 v.2.1 a) (-t) y
    let B := fun z : W k l g r => Fiber.joined e tag (Fiber.loaded K b n p t z)
    let δ := tariff p K R ε * ‖x‖
    ‖run (place e F) (B y) - B y'‖ ≤ δ ∧
      ‖run (dagger (place e F)) (B y') - B y‖ ≤ δ := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Main Swap Dense Dimensions
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The unused workspace in the dense implementation scales with
the number of subrows. The length of the primitive itself is never
used to bound this workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.MainSwap.Dense.Limits
open ExteriorDual.Dense
open ExteriorJoin (baseWidth front short wide headBits timeBits)
open ExteriorCompress (longWidth total_limit long_le)
open OriginalAlphabet
open ExteriorTint.Masked (workSize allowance)

theorem leg_bound {r : ℕ} (hr : 0 < r) (p d K b m n : ℕ) :
    longWidth r + leg p d K r b n ≤ rowCharge p d K r b m + n := by sorry

theorem bank_bound (K g j w b n : ℕ) :
    Unpack.bank K (g+g) (j+1) w (b^2) n ≤ overhead K g j w b + n := by sorry

theorem load_bound (K j w b p m n : ℕ) :
    workSize K j w b p n ≤
      2*(allowance K j w b p m + 2*(2*p+4)) + (2^j+2^j)*n := by sorry

end FourierSchur.MainSwap.Dense.Limits

end
end

-- Exterior Tint Wide Inj
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete binary input encodes all data and auxiliary labels,
including the masked letters of both words. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1450
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler OriginalAlphabet
open ExteriorHaar (Register)
open ExteriorTint.Masked
open PulseSlot.Variable (Frame paired paired_inj Initial)
open PulseSlot.Variable.Physical.Masked
open PulseRoute (Source)
open scoped Classical
variable {n K k l p w b j m : ℕ}

theorem parts {x y : Bits n} {v z : Bits m} (h : join x v = join y z) :
    x = y ∧ v = z := by sorry

theorem source_inj : Function.Injective (Link.source (p:=j) (w:=w) (K:=K)) := by sorry

theorem plain_source_inj :
    Function.Injective (fun x : Initial j w K => Unpack.plain (Link.source x)) := by sorry

theorem wide_inj (b n : ℕ) (t : ElementaryFixed.W p) (c : Frame j w K k)
    (f : Frame j w K l) : Function.Injective (wide b n t c f) := by sorry

end FourierSchur.ExteriorTint.Local

end
end
