import Reference.CollectiveSwaps.One
import Reference.PulseCircuits.TapePrinted
import Reference.Encodings.RectCreateRoute
import Reference.CollectiveSwaps.Seed
import Reference.CollectiveSwaps.Outer
import Reference.ExteriorPowers.ExteriorTintPlace
import Reference.PulseCircuits.WireSides
import Reference.PulseCircuits.VacuaPrintDesignPrice
import Reference.PulseCircuits.PortIntro
import Reference.PulseCircuits.QueryReceipt

-- Exterior Flow Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Single-precision accounting.  Restrict a book to a chosen time
before certifying it.  An entry outside that time has zero cost and
zero gates, and can be deleted from the transcript. The surviving
entries are literal placements of the corresponding exchange or its
adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit dagger dagger_cost)
open QueryPhysical (Library Billed squares squares_append)
open PulseSlot.Visit (parts block_dagger)
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)} {n b T g : ℕ}
    {S : Circuit n} {l : List ℕ}

def freeze (D : ∀ z, Circuit (N z)) (T : ℕ) (z : ℕ) : Circuit (N z) :=
  if z.unpair.2 = T then D z else []

theorem freeze_at (D : ∀ z, Circuit (N z)) (b T : ℕ) :
    freeze D T (Nat.pair b T) = D (Nat.pair b T) := by sorry

def fixed (D : ∀ z, Circuit (N z)) (T : ℕ) : Library :=
  fun n b S => 1 ≤ T ∧ (b:ℝ) ≤ Real.exp T ∧ parts (D (Nat.pair b T)) b 0 n b S

theorem fixed_inv (h : fixed D T n b S) : fixed D T n b (dagger S) := by sorry

theorem reverse (h : Billed (fixed D T) S g l) :
    Billed (fixed D T) (dagger S) g l.reverse := by sorry

theorem leaf (h : MainSwap.library (freeze D T) T 0 n b S) :
    fixed D T n b S ∨ S.length = 0 := by sorry

theorem exact_script (h : Billed (MainSwap.library (freeze D T) T 0) S g l) :
    ∃ l', squares l' ≤ squares l ∧ (∀ b ∈ l', b ∈ l) ∧ Billed (fixed D T) S g l' := by sorry

theorem guarantees (h : Billed (fixed D T) S g l) :
    ∀ b ∈ l, 1 ≤ T ∧ (b:ℝ) ≤ Real.exp T := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Exterior Join Native Account
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual exchange leaves may differ from one another in dimension,
precision, orientation and embedding. The ledger stays on the very
same sublists through placement, inverse and concatenation. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model Control QueryPhysical PulseSlot.Visit
variable {n m k t a b g h T R : ℕ} {P : ℕ → Prop}
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {x y : Circuit n} {l : List ℕ}

def Account (D : ∀ z, Circuit (w z)) (T R : ℕ) (P : ℕ → Prop)
    (g : ℕ) (x : Circuit n) : Prop :=
  ∃ f ≤ g, ∃ l, squares l ≤ g ∧ (∀ a ∈ l, P a) ∧ Billed (library D T R) x f l

def Receipt (D : ∀ z, Circuit (w z)) (T R : ℕ) (P : ℕ → Prop)
    (g : ℕ) (x : Circuit n) : Prop :=
  ∃ f ≤ g, ∃ l, squares l ≤ g ∧ (∀ a ∈ l, P a) ∧ Billed (library D T R) x f l ∧
    Billed (library D T R) (dagger x) f l.reverse

theorem reverse_call (hx : library D T R n a x) : library D T R n a (dagger x) := by sorry

theorem reverse_record (hx : Billed (library D T R) x g l) :
    Billed (library D T R) (dagger x) g l.reverse := by sorry

theorem place_record (hx : Billed (library D T R) x g l) (e : Layout m n a) :
    Billed (library D T R) (Control.place e x) g l := by sorry

theorem Account.receipt (hx : Account D T R P g x) : Receipt D T R P g x := by sorry

theorem Account.ordinary (x : Circuit n) : Account D T R P x.length x := by sorry

theorem Account.mono (hx : Account D T R P g x) (hb : g ≤ h) : Account D T R P h x := by sorry

theorem Account.join (hx : Account D T R P g x) (hy : Account D T R P h y) :
    Account D T R P (g+h) (x++y) := by sorry

theorem Account.place (hx : Account D T R P g x) (e : Layout m n a) :
    Account D T R P g (Control.place e x) := by sorry

theorem Account.close (hx : Account D T R P g x) (A : Circuit n) :
    Account D T R P (2*A.length+g) (A ++ x ++ dagger A) := by sorry

end FourierSchur.MainSwap.Native

end
end

-- Main Swap Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The digital machine is addressed by the actual GridPrinter key.
The dimension-dependent price is charged to the real swap library
before releasing the basis-call addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open PulseSlot.Variable.Physical.Query.Wire (closesUnderWires parts_close)
open TransformReduction (Machine)
open RecursionNode (Weighted charges dial digitalTolerance)
open QueryPulseThreshold (threshold callExponent)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {V₀ : Machine}
variable {d t r K L N M B : ℕ} {p C : ℝ}

theorem closed (D : ∀ z, Circuit (w z)) (N r : ℕ) :
    closesUnderWires (library D N r) := by sorry

theorem adjusted (h : ⌈(22:ℝ)^r*C⌉₊ ≤ L) (d : ℕ) :
    surcharge C d (L^3) r ≤ (L:ℝ)^(3*d+1) := by sorry

theorem weighted (hC : 0 < C) (hD : Whole p C d D) (h : ⌈(22:ℝ)^r*C⌉₊ ≤ L) :
    Weighted (library D (L^3) r) (charges (p-2) ((L:ℝ)^(3*d+1))) := by sorry

theorem global_price (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (h : ⌈(22:ℝ)^r*C⌉₊ ≤ L) :
    Priced (library D (L^3) r)
      ⌈(Real.exp ((L^3:ℕ):ℝ))^(p-2)*(L:ℝ)^(3*d+1)⌉₊ := by sorry

/-- The endpoint p=2 has a polynomial global price, even when
the largest dimension is exponential in L. -/
theorem square_price (hC : 0 < C) (hD : Whole 2 C d D) (h : ⌈(22:ℝ)^r*C⌉₊ ≤ L) :
    Priced (library D (L^3) r) (L^(3*d+1)) := by sorry

def floorClock (K r : ℕ) (C : ℝ) :=
  max K (max ⌈(22:ℝ)^r*C⌉₊
    (max (threshold ((1:ℝ)+4+6) 1 10) ⌈callExponent ((1:ℝ)+4+6) 1 10⌉₊))

theorem dial_error (h : floorClock K r C ≤ L) :
    Real.exp (-((L^3:ℕ):ℝ)) ≤ digitalTolerance L := by sorry

def Field (V₀ : Machine) (D : ∀ z, Circuit (w z)) (r t L M B : ℕ) :=
  ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ 0 ≤ δ ∧ δ ≤ digitalTolerance L ∧
    ∀ u j, 0 < u → u ≤ M → 0 < j → j ≤ B →
    Ticket (library D (L^3) r) (V₀ (rawKey L u j B)) (dial L) u j B G δ

def Native (V₀ : Machine) (D : ∀ z, Circuit (w z)) (r t K : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
  ∀ M B : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ B^2 →
    (B:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) → Field V₀ D r t L M B

theorem provision (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (native : Native V₀ D r t K) :
    Source V₀ (fun L => library D (L^3) r) t (floorClock K r C) (p-2) (3*d+1) := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Flow Mixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A pulse may reverse its Hamiltonian by using the adjoint circuit.
There is one entry of the same dimension at each marked occurrence,
even when signs alternate in the middle of a subdivision. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model QueryPhysical
open DigitalPulse.Edge.Guard (Trace inverted charged)
variable {w t j i m q r n : ℕ} {W : ℕ → ℕ} {D : ∀ z, Circuit (W z)}
variable {F : Circuit n} {S T : Circuit m}

def Both (lib : Library) (F : Circuit n) (w : ℕ) (S : Circuit m) (j : ℕ) : Prop :=
  ∃ k, S.length = k + j*F.length ∧ Billed lib S k (List.replicate j w) ∧
    Billed lib (dagger S) k (List.replicate j w)

variable {lib : Library}

theorem Both.free (S : Circuit m) : Both lib F w S 0 := by sorry

theorem Both.join (h₁ : Both lib F w S i) (h₂ : Both lib F w T j) :
    Both lib F w (S++T) (i+j) := by sorry

theorem Both.surround (P : Circuit m) (hs : Both lib F w S j) :
    Both lib F w (P ++ S ++ dagger P) j := by sorry

theorem Both.word (V : ℕ → Circuit m) (n : ℕ)
    (h : ∀ i < n, Both lib F w (V i) j) :
    Both lib F w (gates V n) (n*j) := by sorry

theorem Both.repeated (V : ℕ → Circuit m) (n l : ℕ)
    (h : ∀ i < n, Both lib F w (V i) j) :
    Both lib F w (batch V n l) (l*n*j) := by sorry

theorem Both.trace (ht : 1 ≤ t) (hw : 1 ≤ w) (he : (w:ℝ) ≤ Real.exp t)
    (hs : Trace (D (Nat.pair w t)) S j ∨ Trace (dagger (D (Nat.pair w t))) S j) :
    Both (MainSwap.library D t r) (D (Nat.pair w t)) w S j := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Join Native Constant
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed local alphabet gives the very same script in both
directions. Changing public upper bounds does not change a sublist. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model QueryPhysical
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
variable {n b G g T R t r : ℕ} {P Q : ℕ → Prop} {x : Circuit n} {l : List ℕ}

theorem grow_record (ht : T ≤ t) (hr : R ≤ r) (h : Billed (library D T R) x g l) :
    Billed (library D t r) x g l := by sorry

theorem Account.grow (ht : T ≤ t) (hr : R ≤ r) (h : Account D T R P G x) :
    Account D t r P G x := by sorry

theorem Account.weaken (h : Account D T R P G x) (hp : ∀ a, P a → Q a) :
    Account D T R Q G x := by sorry

theorem Account.inv (h : Account D T R P G x) : Account D T R P G (dagger x) := by sorry

theorem Receipt.uniform (h : Receipt D T R P G x) (hb : ∀ a, P a → a = b) :
    ∃ f ≤ G, ∃ l, Billed (library D T R) x f l ∧ Billed (library D T R) (dagger x) f l ∧
      squares l ≤ G ∧ ∀ a ∈ l, P a := by sorry

theorem Receipt.constant (h : Receipt D T R (fun a => a = b) G x) :
    ∃ f ≤ G, ∃ l, Billed (library D T R) x f l ∧ Billed (library D T R) (dagger x) f l ∧
      squares l ≤ G ∧ ∀ a ∈ l, a = b := by sorry

end FourierSchur.MainSwap.Native

end
end

-- Exterior Join Native Drive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signed-time driver on the original clock. Each digit executes
its literal exchange leaves unconditionally between two routing
networks. In particular the number of controls of a leaf is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model Control QueryPhysical
open PulseSlot.Variable.Physical
open OriginalAlphabet.Retained (front)
open PulseSlot.Signed (addresses)
open PulseRoutePlace (relabel)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
variable {P : ℕ → Prop} {n m a p b G T R : ℕ} {x : Circuit n}

theorem wire_closed (D : ∀ z, Circuit (w z)) (T R : ℕ) :
    Query.Wire.closesUnderWires (library D T R) := by sorry

theorem Account.relabel (h : Account D T R P G x) (e : Equiv.Perm (Fin n)) :
    Account D T R P G (PulseRoutePlace.relabel e x) := by sorry

theorem play (hn : 0 < n) (i : Fin p) {U : Circuit (n+a)} (h : Account D T R P G U) :
    Account D T R P (14*n+G) (Select.play hn a i U) := by sorry

theorem scan (hn : 0 < n) {U : Fin (b+1+2) → Circuit (n+a)}
    (hu : ∀ i, Account D T R P G (U i)) (is : List (Fin (b+1+2))) :
    Account D T R P (is.length*(14*n+G)) (Query.scan (b:=b) hn a U is) := by sorry

theorem drive (hb : b ≤ m) (hn : 0 < n) {U : Fin (m+2) → Circuit (n+a)}
    (hu : ∀ i, Account D T R P G (U i)) :
    Account D T R P ((b+3)*(14*n+G)) (Query.drive hb hn a U) := by sorry

theorem fork (hn : 0 < n) {U : Bool → Circuit (n+a)}
    (hu : ∀ i, Account D T R P G (U i)) :
    Account D T R P (2*(14*n+G+1)) (Query.fork hn a U) := by sorry

theorem duplex (hn : 0 < n) {M : Bool → ℕ} {U : ∀ i, Circuit (M i)}
    (hu : ∀ i, Account D T R P G (U i)) :
    Account D T R P (2*(14*n+G+1)) (Query.duplex hn M U) := by sorry

theorem combine (hb : b ≤ m) (hn : 0 < n) {M : Bool → ℕ}
    {U : ∀ i, Fin (m+2) → Circuit (n+M i)}
    (hu : ∀ i j, Account D T R P G (U i j)) :
    Account D T R P (Query.fee b n G) (Query.combine hb hn M U) := by sorry

end FourierSchur.MainSwap.Native

end
end

-- Exterior Join Native Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From a segment on the retained hot design register to a payload
packet. The trigger mask and both design flights are ordinary gates.
All inner exchanges have the same clock keys and control depths. -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 7700
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1650
noncomputable section
namespace FourierSchur.MainSwap.Packet
open Model Model.Generation Control EffectiveLibraryBits
open PulseSlot.Variable PulseSlot.Variable.Physical
open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.ActiveKeys (Stamp)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.GridPrinter (fadd fmul)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
open TMAdjoint (uniform_append uniform_dagger)
open SmallEraseTM (parameters)
open Native (Account)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K p w L D n m : ℕ} {a y δ : ℝ}

abbrev space (K p w n m : ℕ) := Masked.total K p w + (Prepare.effort (p+w) n + m)

theorem spare {K p w n m : ℕ} (h : 0 < Prepare.seed (p+w) n) :
    Masked.total K p w + 1 ≤ space K p w n m := by sorry

def prepared (nk : 0 < K) (h : 0 < Prepare.seed (p+w) n) (dual : Bool)
    (U : Circuit (space K p w n m)) : Circuit (space K p w n m + extent K p w) :=
  (check nk (spare h)).protect (install n h dual U)

theorem prepared_pos (nk : 0 < K) (h : 0 < Prepare.seed (p+w) n) (dual : Bool)
    (U : Circuit (space K p w n m)) : 0 < (prepared nk h dual U).length := by sorry

theorem prepared_error (nk : 0 < K)
    (he : bits L countPower D = p+w) (e : 2^p*2^w = 2^bits L countPower D)
    (hL : 240 ≤ L) (ha : 0 ≤ a) (dual : Bool) (hδ : 0 ≤ δ)
    {U : Circuit (frameSize L D K p w a m)}
    (hs : ∀ i : Sectors p w K, Steps he e hL dual (Stamp.entry i) (Stamp.exitWord i) y δ U)
    (x : inputs p w K) :
    let Z := prepared nk (Prepare.positive he hL ha) dual U
    let h₀ := ((fit K p w).trans (Nat.le_add_right _ (keySize L D p w a + m))).trans
      (Nat.le_add_right _ (extent K p w))
    let t := evolveAt dual y x
    ‖defect Z h₀ (state x) (state t)‖ ≤ ‖x‖*δ ∧
      ‖defect (dagger Z) h₀ (state t) (state x)‖ ≤ ‖x‖*δ := by sorry

section Printing
variable {F P W N M : ℕ → ℕ} {Z : ℕ → Bool}

theorem prepared_uniform (hk : Fast F) (hp : Fast P) (hw : Fast W)
    (hn : Fast N) (hm : Fast M) (hd : Fast Z)
    (nk : ∀ z, 0 < F z) (h : ∀ z, 0 < Prepare.seed (P z+W z) (N z))
    {U : ∀ z, Circuit (space (F z) (P z) (W z) (N z) (M z))}
    (hu : Uniform parameters _ U) :
    let R := fun z => space (F z) (P z) (W z) (N z) (M z) + extent (F z) (P z) (W z)
    let C := fun z => prepared (nk z) (h z) (Z z) (U z)
    Fast R ∧ Uniform parameters R C ∧ Uniform parameters R (fun z => dagger (C z)) := by sorry

end Printing

def seedFee (a : ℝ) : Polynomial ℕ :=
  94*Vacua.Print.seedRule a + 24*(Polynomial.C (designCoefficient a)*Polynomial.X+2)+12

theorem seedFee_eval (a : ℝ) (L : ℕ) :
    (seedFee a).eval L =
      94*(Vacua.Print.seedRule a).eval L + 24*(designCoefficient a*L+2)+12 := by sorry

theorem prepared_cost {N : ℕ → ℕ} {S : ∀ z, Circuit (N z)} {T R G : ℕ} {P : ℕ → Prop}
    (nk : 0 < K) (he : bits L countPower D = p+w) (hL : 240 ≤ L)
    (ha : (power countPower:ℝ) ≤ a) (hd : (D:ℝ) ≤ Real.exp (a*L)) (dual : Bool)
    {U : Circuit (frameSize L D K p w a m)} (hu : Account S T R P G U) :
    Account S T R P (G + K*(seedFee a).eval L)
      (prepared nk (Prepare.positive he hL ((Nat.cast_nonneg _).trans ha)) dual U) := by sorry

end FourierSchur.MainSwap.Packet

end
end

-- Main Swap Outer Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two conjugating threshold circuits are ordinary gates. Charges for
the repeated incident exchange circuits are carried through the true gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.MainSwap.Rows
open Model Native PulseGrid OriginalAlphabet
open PulseSlot.Variable PulseSlot.Variable.Physical
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open scoped Classical

variable {K p w n j L d T R G : ℕ} {P : ℕ → Prop} {A a : ℝ}
    {W : ℕ → ℕ} {D : ∀ z, Circuit (W z)}

theorem protect_cost (hp : 1 ≤ p+w) (e : dataWidth K p w ≤ n)
    (j : ℕ) (s : Bool) {U : Circuit n} (h : Account D T R P G U) :
    Account D T R P (2*Restrict.fee K p w + G) (row j e s U) := by sorry

theorem series (hp : 1 ≤ p+w) (e : dataWidth K p w ≤ n)
    (j : ℕ) (s : ℕ → Bool) (U : ℕ → Circuit n) (u : List ℕ)
    (h : ∀ i ∈ u, Account D T R P G (U i)) :
    Account D T R P (u.length*(2*Restrict.fee K p w + G)) (runRows j e s U u) := by sorry

theorem ledger (hp : 1 ≤ p+w) (e : dataWidth K p w ≤ n) (j : ℕ)
    (b : Bool) (U : ℕ → Circuit n)
    (h : ∀ i < outer L A a b, Account D T R P G (U i)) :
    Account D T R P (outer L A a b*(2*Restrict.fee K p w + G)) (rowList j e L A a b U) := by sorry

theorem rounds (hL : 240 ≤ L) (hd : 1 ≤ d)
    (hs : 2^p*2^w = 2^bits L countPower d)
    (A a : ℝ) (b : Bool) :
    outer L A a b ≤ L^bill A a := by sorry

theorem digit_bound (hL : 240 ≤ L) (hu : (power countPower:ℝ) ≤ a)
    (hd : (d:ℝ) ≤ Real.exp (a*L)) (hw : bits L countPower d = p+w)
    (hc : designCoefficient a+1 ≤ L) : p+w+1 ≤ L^2 := by sorry

theorem guard_cost (K : ℕ) (hL : 240 ≤ L) (hw : p+w+1 ≤ L^2) :
    2*Restrict.fee K p w ≤ K*L^11 := by sorry

theorem account (hp : 1 ≤ p+w) (e : dataWidth K p w ≤ n) (j : ℕ)
    (b : Bool) (U : ℕ → Circuit n) (c : ℕ)
    (h : ∀ i < outer L A a b, Account D T R P (K*L^c) (U i))
    (hL : 240 ≤ L) (hd : 1 ≤ d) (hs : 2^p*2^w = 2^bits L countPower d)
    (hw : p+w+1 ≤ L^2) :
    Account D T R P (K*L^(bill A a+c+12)) (rowList j e L A a b U) := by sorry

end FourierSchur.MainSwap.Rows

end
end

-- Main Swap Applied
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply the swap price to the actual output. A gate interval under
the adjoint or wire embeddings still refers to the original call. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open EffectiveLibraryBits
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock width valid entries eps)
open TransformReduction (Machine)
open SmallUniform (targetCost)
open PulseSlot.Visit (parts)
open ExteriorJoin (SwapAction)
open SmallEraseTM (parameters)
open Recursion (weight)
variable {n a L t K r e s d : ℕ} {p C J c : ℝ} {F : Circuit n}
  {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {V T : Machine} {x : Instance}

/-- The original swap matrix, the exact guarded and placed word, and
its physical interval in F. In particular a=1 is admissible. -/
def Occurs (D : ∀ z, Circuit (w z)) (L r a : ℕ) (F : Circuit n) :=
  ∃ t ≤ L^3, 1 ≤ t ∧ 1 ≤ a ∧ (a:ℝ) ≤ Real.exp t ∧
    SwapAction (D (Nat.pair a t)) (32*t) (a^2) a (Real.exp (-(t:ℝ))) ∧
    ∃ j ≤ r, ∃ m : ℕ, ∃ U : Circuit m,
      parts (D (Nat.pair a t)) a j m a U ∧
      U.length ≤ 22^j * (D (Nat.pair a t)).length ∧ Inside F U

theorem actual_cell (hD : Whole p C d D) {g : ℕ} {l : List ℕ}
    (h : Billed (Extended (library D (L^3) r)) F g l) (ha : a ∈ l) :
    Occurs D L r a F := by sorry

def Fourier (D : ∀ z, Circuit (w z)) (K r e : ℕ)
    (cost : ℕ → ℕ → ℝ) (J c : ℝ) (x : Instance) :=
  let L := clock K x
  let Q := GateBounds.narrow Main.data x.1 x.2.1
  ∃ b : ℕ, ∃ U : Circuit (Q.wires+b), ∃ g : ℕ, ∃ l : List ℕ,
    RowHalvingScale.Bounded (2*L^6*x.1*((L^2)^e))
      (Recursion.radius x.1 (width x)*((L^2)^e:ℕ)) l ∧
    (∃ f, Outline (library D (L^3) r) U g l f) ∧
    (∃ f, Outline (library D (L^3) r) (dagger U) g l.reverse f) ∧
    (∀ a ∈ l, Occurs D L r a U ∧ Occurs D L r a (dagger U)) ∧
    x.1 ≤ U.length ∧ (U.length:ℝ) ≤ targetCost cost J c x ∧
    ∀ y z, Q.valid y z → ‖y‖ = 1 →
      ‖run U (clean Q.wires b y) - clean Q.wires b z‖ ≤ eps x ∧
      ‖run (dagger U) (clean Q.wires b z) - clean Q.wires b y‖ ≤ eps x

theorem Product.fourier (hD : Whole p C d D) (hx : valid x)
    (h : Product V T (fun l => library D (l^3) r) K t e (p-2) J c x) :
    Fourier D K r e (weight (p-2)) J c x := by sorry

theorem recursive (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (ht : 2 ≤ t) (native : Native V D r t K) :
    ∃ (H e : ℕ) (T : Machine) (J c : ℝ),
      0 < J ∧ 0 < c ∧ floorClock K r C ≤ H ∧ Fast (fun q => (T q).1) ∧
      InteractionLayerNext.Layer61 V T t H e ∧ InteractionLayerNext.Rows52 V T t H e ∧
      Public H ∧ ∀ x : Instance, valid x →
        Product V T (fun l => library D (l^3) r) H t e (p-2) J c x ∧
        Fourier D H r e (weight (p-2)) J c x := by sorry

theorem endpoint (hC : 0 < C) (hD : Whole 2 C d D)
    (ht : 2 ≤ t) (native : Native V D r t K) :
    ∃ (H e : ℕ) (J c : ℝ),
      0 < J ∧ 0 < c ∧ Public H ∧ ∀ x : Instance, valid x →
        Fourier D H r e (fun n _ => (n:ℝ)) J c x := by sorry

/-- Both gate directions use one binary time index on the full alphabet
domain, including the one-letter phase. -/
theorem scheduled (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
      0 < C ∧ Fast w ∧ (∀ z, 1 ≤ w z) ∧ Generation.Uniform parameters w D ∧
      Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D ∧
      ∀ b : Raw → ℕ, Fast b →
        Fast (fun q => w (send b q)) ∧
        Generation.Uniform parameters (fun q => w (send b q)) (fun q => D (send b q)) ∧
        Generation.Uniform parameters (fun q => w (send b q))
          (fun q => dagger (D (send b q))) ∧
        ∀ L u j B : ℕ, 1 ≤ L →
          let a := b (L,u,j,B)
          1 ≤ a → (a:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ) →
          let F := D (send b (rawKey L u j B))
          (F.length:ℝ) ≤ (a:ℝ)^p * (C*(L:ℝ)^(3*d)) ∧
          SwapAction F (32*L^3) (a*a) a (Real.exp (-((L^3:ℕ):ℝ))) := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Join Native Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The retained physical pulse in native order. The routing proof
uses the unrestricted ordinary length only to establish the metric
estimate. Its independent exchange account follows the two actual
gate permutations, and the inverse traverses that account backwards. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model Model.Generation EffectiveLibraryBits
open PulseSlot (allSizes)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (high low sites ambient cutoff height sizeAt precision supplyBits
  budget fanAccuracy cutoff_fits ambient_fits sites_pos precision_lt output nativeOrder
  nativeWorks)
open SmallEraseTM (parameters)
open SmallUniform (indexed)
open PulseCompact (defect)
open OriginalAlphabet.Retained (weight)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits

abbrev Rows (U : Bool → ℕ → ℕ) :=
  ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (Query.Wire.low z)+U i z)

def span (A : ℝ) (r : ℕ) (U : Bool → ℕ → ℕ) (z : ℕ) :=
  sizeAt (Query.Wire.precision A r z) (sites z) (high z) (Query.Wire.low z) (fun i => U i z)

theorem fits (A : ℝ) (r : ℕ) (U : Bool → ℕ → ℕ) (z : ℕ) :
    Query.Wire.size (Query.Wire.precision A r z) (sites z) (Nat.clog 2 (cutoff z)) ≤ span A r U z := by sorry

variable {A : ℝ} {r z : ℕ} {U : Bool → ℕ → ℕ}
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
variable {P : ℕ → Prop} {G T R : ℕ}

def emit (hA : 0 ≤ A) (r : ℕ) (U : Bool → ℕ → ℕ) (V : Rows U) (z : ℕ) :
    Circuit (span A r U z) :=
  nativeOrder (j:=cutoff z) (fits A r U z) (output (U:=U) hA r V z)

theorem span_fast (A : ℝ) (r : ℕ) (hu : ∀ i, Fast (U i)) : Fast (span A r U) := by sorry

theorem emit_uniform (hA : 0 ≤ A) (r : ℕ) {V : Rows U} (hu : ∀ i, Fast (U i))
    (hv : ∀ i, Uniform parameters _ (indexed (V i))) :
    Fast (span A r U) ∧ Uniform parameters (span A r U) (emit hA r U V) ∧
      Uniform parameters (span A r U) (fun z => dagger (emit hA r U V z)) := by sorry

def Works (A : ℝ) (r z : ℕ) (V : Rows U) : Prop :=
  ∀ i (j : Fin (supplyBits A r z+2)),
    ∀ hc : Restrict.Fits (high z) (Query.Wire.low z) (sites z) (cutoff z) (ambient z), ∀ v,
    let E := packet (cutoff_fits z) (ambient_fits z) hc
    ‖defect (V i z j.val) (Nat.le_add_right _ (U i z)) (E v)
      (E (Restrict.act i (weight (supplyBits A r z) j) v))‖ ≤
      ‖v‖*Real.exp (-(fanAccuracy A r)*height z)

theorem emit_correct (hA : 0 ≤ A) (hL : allSizes (budget A r) 1 ≤ height z)
    {V : Rows U} (hv : Works A r z V) :
    nativeWorks (emit hA r U V z) (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
      (Real.exp (-(budget A r)*height z)) := by sorry

theorem emit_account (hA : 0 ≤ A) {V : Rows U}
    (hv : ∀ i (j : Fin (supplyBits A r z+2)), Account D T R P G (V i z j.val)) :
    Account D T R P (Query.fee (Query.Wire.precision A r z) (dataWidth (sites z) (high z) (Query.Wire.low z)) G)
      (emit hA r U V z) := by sorry

end FourierSchur.MainSwap.Native

end
end

-- Exterior Join Native Paid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cost of the two orientations and the addressed signed clock.
An exchange can keep any admissible dimension predicate through the
driver. No common dimension for separate calls is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1650
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model
open PulseSlot (allSizes)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (high low sites ambient cutoff height sizeAt precision supplyBits
  budget sites_pos precision_lt nativeWorks payload_limit clock_size)
open PaddedPhysical (countPower)
open scoped Classical
variable {A a : ℝ} {r z e : ℕ} {U : Bool → ℕ → ℕ}
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
variable {P : ℕ → Prop} {T R : ℕ}

theorem driver_bounds {K n L b : ℕ} (hK : 0 < K) (hl : 240 ≤ L)
    (hb : 2*b+4 ≤ 2*L^2) (hn : n ≤ K*(2*(L^2+2))) (e : ℕ) :
    Query.fee b n (K*L^e) ≤ K*L^(e+8) ∧
    ∀ u : Bool → ℕ, (∀ i, u i ≤ K*L^e) → Query.Size b n u ≤ K*L^(e+8) := by sorry

theorem public_bounds (hA : 0 ≤ A) (hL : allSizes (budget A r) 1 ≤ height z)
    (hl : 240 ≤ height z) (ha : (HaarFinalParam.power countPower:ℝ) ≤ a)
    (ht : 80*(a+1)+1 ≤ height z) (hd : (ambient z:ℝ) ≤ Real.exp (a*height z)) (e : ℕ) :
    Query.fee (Query.Wire.precision A r z) (dataWidth (sites z) (high z) (Query.Wire.low z))
        (sites z*height z^e) ≤ sites z*height z^(e+8) ∧
    ∀ U : Bool → ℕ → ℕ, (∀ i, U i z ≤ sites z*height z^e) →
      span A r U z ≤ sites z*height z^(e+8) := by sorry

theorem paid (hA : 0 ≤ A) (hL : allSizes (budget A r) 1 ≤ height z)
    (hl : 240 ≤ height z) (ha : (HaarFinalParam.power countPower:ℝ) ≤ a)
    (ht : 80*(a+1)+1 ≤ height z) (hd : (ambient z:ℝ) ≤ Real.exp (a*height z))
    {V : Rows U} (hv : Works A r z V)
    (hh : ∀ i (j : Fin (supplyBits A r z+2)),
      Account D T R P (sites z*height z^e) (V i z j.val)) :
    nativeWorks (emit hA r U V z) (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
      (Real.exp (-(budget A r)*height z)) ∧
      Receipt D T R P (sites z*height z^(e+8)) (emit hA r U V z) := by sorry

end FourierSchur.MainSwap.Native

end
end
